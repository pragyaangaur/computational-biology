#include "incremental.hpp"

// Replace all conjunctions in a specified subset of rows, retaining the
// remaining rows exactly. The fixed-point and cycle constraints are exact.
void initialize(Solver& s, const Network& seed, Mask freeRows) {
    const int n = seed.n;
    s.variables = 1 + 2 * n * n;
    s.add({1});
    for (int i = 0; i < n; ++i) {
        std::vector<int> incoming;
        for (int j = 0; j < n; ++j) {
            const int p = s.p(i, j), m = s.m(i, j);
            if (!(freeRows & (1u << i))) {
                s.add({seed.p[i] & (1u << j) ? p : -p});
                s.add({seed.m[i] & (1u << j) ? m : -m});
            } else {
                s.add({-p, -m});
                if (i == j) {
                    s.add({-p});
                    s.add({-m});
                }
            }
            incoming.push_back(p);
            incoming.push_back(m);
        }
        s.add(incoming);
    }
    for (int j = 0; j < n; ++j) {
        std::vector<int> negative;
        for (int i = 0; i < n; ++i) negative.push_back(s.m(i, j));
        s.add(negative);
    }
    for (Mask x = 0; x < (1u << n); ++x) {
        bool viable = true;
        for (int i = 0; i < n; ++i) {
            if (freeRows & (1u << i)) continue;
            bool y = (x & seed.p[i]) == seed.p[i] && !(x & seed.m[i]);
            if (y != bool(x & (1u << i))) {
                viable = false;
                break;
            }
        }
        if (!viable) continue;
        std::vector<int> mismatch;
        for (int i = 0; i < n; ++i) {
            if (!(freeRows & (1u << i))) continue;
            std::vector<int> factors;
            for (int j = 0; j < n; ++j)
                factors.push_back(x & (1u << j) ? -s.m(i,j) : -s.p(i,j));
            int value = s.both(factors);
            mismatch.push_back(x & (1u << i) ? -value : value);
        }
        s.add(mismatch);
    }
}

// Search all row subsets of an exact distance in one formula so learned
// clauses survive when the solver changes which rows are replaced.
void constrain_row_distance(Solver& solver, const Network& seed, int width) {
    std::vector<int> thresholds(width + 2, -solver.truth);
    thresholds[0] = solver.truth;
    for (int i = 0; i < seed.n; ++i) {
        std::vector<int> differences;
        for (int j = 0; j < seed.n; ++j) {
            const Mask bit = 1u << j;
            differences.push_back(seed.p[i] & bit ? -solver.p(i,j) : solver.p(i,j));
            differences.push_back(seed.m[i] & bit ? -solver.m(i,j) : solver.m(i,j));
        }
        const int changed = solver.either(differences);
        for (int k = width + 1; k >= 1; --k)
            thresholds[k] = solver.either({thresholds[k], solver.both({thresholds[k-1],changed})});
    }
    solver.add({thresholds[width]});
    solver.add({-thresholds[width+1]});
}

int solve_repair(Solver& solver, const Network& seed, const std::vector<std::vector<int>>& initialCycles,
                 int seconds, const std::string& output, const std::string& label, int exactWidth) {
    for (const auto& cycle : initialCycles) solver.cycle(cycle);
    Timeout timer;
    timer.end = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
    solver.sat.connect_terminator(&timer);
    int rounds = 0;
    int status;
    while ((status = solver.sat.solve()) == 10) {
        Network candidate = solver.model();
        if (exactWidth >= 0) {
            int changedRows = 0;
            for (int i = 0; i < seed.n; ++i)
                if (candidate.p[i] != seed.p[i] || candidate.m[i] != seed.m[i]) ++changedRows;
            if (changedRows != exactWidth) {
                std::cerr << "Invalid exact row distance" << std::endl;
                solver.sat.disconnect_terminator();
                return 2;
            }
        }
        Scorer scorer(candidate);
        if (!scorer.fixed_states().empty()) {
            std::cerr << "Invalid fixed point constraint" << std::endl;
            solver.sat.disconnect_terminator();
            return 2;
        }
        if (!scorer.bad_cycles()) {
            write(candidate, output);
            std::cout << "Witness found; " << label << " rounds=" << rounds << std::endl;
            solver.sat.disconnect_terminator();
            return 0;
        }
        bool changed = false;
        for (const auto& cycle : scorer.paths) changed |= solver.cycle(cycle);
        if (!changed) {
            solver.sat.disconnect_terminator();
            return 2;
        }
        ++rounds;
    }
    std::cout << label << " status=" << status << " rounds=" << rounds
              << " cycles=" << solver.cycles.size() << std::endl;
    solver.sat.disconnect_terminator();
    return 1;
}

int main(int argc, char** argv) {
    if (argc != 6 && argc != 9 && argc != 10) return 2;
    Network seed{};
    std::ifstream in(argv[1]);
    if (!(in >> seed.n) || seed.n < 1 || seed.n > 12) return 2;
    for (int i = 0; i < seed.n; ++i) in >> seed.p[i] >> seed.m[i];
    if (!in) return 2;
    const int width = std::stoi(argv[2]);
    const int seconds = std::stoi(argv[3]);
    const int randomSeed = std::stoi(argv[4]);
    std::string output = argv[5];
    const int shardIndex = argc >= 9 ? std::stoi(argv[6]) : 0;
    const int shardCount = argc >= 9 ? std::stoi(argv[7]) : 1;
    const bool minimumClosure = argc >= 9 && std::string(argv[8]) == "minimum-closure";
    if (shardCount < 1 || shardIndex < 0 || shardIndex >= shardCount) return 2;
    if (argc >= 9 && !minimumClosure && std::string(argv[8]) != "plain") return 2;
    const bool entireDistance = argc == 10 && std::string(argv[9]) == "distance";
    if (argc == 10 && !entireDistance) return 2;
    if (width < 1 || width > seed.n || seconds < 1) return 2;
    std::vector<Mask> subsets;
    Scorer original(seed);
    original.bad_cycles();
    if (entireDistance) {
        Solver solver(seed.n);
        solver.sat.set("seed", randomSeed + shardIndex);
        initialize(solver, seed, (1u << seed.n) - 1);
        constrain_row_distance(solver, seed, width);
        if (minimumClosure) {
            add_minimum_closure(solver);
            add_minimum_source_constraints(solver);
        }
        return solve_repair(solver, seed, original.paths, seconds, output,
                            "ExactChangedRows=" + std::to_string(width), width);
    }
    for (Mask rows = 1; rows < (1u << seed.n); ++rows) {
        if (std::popcount(rows) != width) continue;
        bool hitsAll = true;
        for (const auto& cycle : original.paths) {
            Mask members = 0;
            for (int i : cycle) members |= 1u << i;
            if (!(rows & members)) { hitsAll = false; break; }
        }
        if (hitsAll) subsets.push_back(rows);
    }
    std::mt19937 rng(randomSeed);
    std::shuffle(subsets.begin(), subsets.end(), rng);
    std::cout << "Eligible subsets=" << subsets.size() << " shard=" << shardIndex
              << "/" << shardCount << " minimum-closure=" << minimumClosure << std::endl;
    for (std::size_t index = shardIndex; index < subsets.size(); index += shardCount) {
        const Mask rows = subsets[index];
        Solver s(seed.n);
        s.sat.set("seed", randomSeed);
        initialize(s, seed, rows);
        if (minimumClosure) {
            add_minimum_closure(s);
            add_minimum_source_constraints(s);
        }
        const int result = solve_repair(s, seed, original.paths, seconds, output,
                                        "Rows=" + std::to_string(rows), -1);
        if (result != 1) return result;
    }
    return 1;
}
