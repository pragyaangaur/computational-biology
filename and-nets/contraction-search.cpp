#include "incremental.hpp"

// Identify two coordinates of an existing network. Retain the signed arcs
// between all unaffected vertices, but allow arbitrary literals in the merged
// row and arbitrary dependencies on the merged coordinate.
Network contract_seed(const Network& original, int retained, int removed) {
    Network result{original.n - 1};
    auto old = [removed](int i) { return i < removed ? i : i + 1; };
    for (int i = 0; i < result.n; ++i) {
        for (int j = 0; j < result.n; ++j) {
            if (i == retained || j == retained) continue;
            int source = old(j), target = old(i);
            if (original.p[target] & (1u << source)) result.p[i] |= 1u << j;
            if (original.m[target] & (1u << source)) result.m[i] |= 1u << j;
        }
    }
    return result;
}

void initialize(Solver& solver, const Network& seed, int merged, int extraRow) {
    const int n = seed.n;
    solver.variables = 1 + 2 * n * n;
    solver.add({1});
    for (int i = 0; i < n; ++i) {
        std::vector<int> incoming;
        for (int j = 0; j < n; ++j) {
            const int positive = solver.p(i, j), negative = solver.m(i, j);
            const bool free = i == merged || j == merged || i == extraRow;
            if (i == j) {
                solver.add({-positive});
                solver.add({-negative});
            } else if (!free) {
                solver.add({seed.p[i] & (1u << j) ? positive : -positive});
                solver.add({seed.m[i] & (1u << j) ? negative : -negative});
            } else {
                solver.add({-positive, -negative});
            }
            incoming.push_back(positive);
            incoming.push_back(negative);
        }
        solver.add(incoming);
    }
    for (int j = 0; j < n; ++j) {
        std::vector<int> outgoing;
        for (int i = 0; i < n; ++i) outgoing.push_back(solver.m(i, j));
        solver.add(outgoing);
    }
    for (Mask x = 0; x < (1u << n); ++x) {
        std::vector<int> mismatch;
        for (int i = 0; i < n; ++i) {
            const bool freeRow = i == merged || i == extraRow;
            int output;
            if (freeRow) {
                std::vector<int> factors;
                for (int j = 0; j < n; ++j)
                    factors.push_back(x & (1u << j) ? -solver.m(i, j) : -solver.p(i, j));
                output = solver.both(factors);
            } else {
                const bool fixedFactors = (x & seed.p[i]) == seed.p[i] && !(x & seed.m[i]);
                output = fixedFactors
                    ? (x & (1u << merged) ? -solver.m(i, merged) : -solver.p(i, merged))
                    : -solver.truth;
            }
            mismatch.push_back(x & (1u << i) ? -output : output);
        }
        solver.add(mismatch);
    }
}

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) return 2;
    Network original{};
    std::ifstream in(argv[1]);
    if (!(in >> original.n) || original.n < 2 || original.n > 12) return 2;
    for (int i = 0; i < original.n; ++i) in >> original.p[i] >> original.m[i];
    if (!in) return 2;
    const int seconds = std::stoi(argv[2]), randomSeed = std::stoi(argv[3]);
    const std::string output = argv[4];
    const bool extra = argc == 6 && std::string(argv[5]) == "extra-row";
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < original.n; ++a)
        for (int b = a + 1; b < original.n; ++b)
            pairs.push_back({a, b});
    std::mt19937 rng(randomSeed);
    std::shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [a, b] : pairs) {
        Network seed = contract_seed(original, a, b);
        for (int row = -1; row < (extra ? seed.n : 0); ++row) {
            if (row == a || (extra && row < 0)) continue;
            Solver solver(seed.n);
            solver.sat.set("seed", randomSeed);
            initialize(solver, seed, a, row);
            Timeout timer;
            timer.end = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
            solver.sat.connect_terminator(&timer);
            int status, rounds = 0;
            while ((status = solver.sat.solve()) == 10) {
                Network candidate = solver.model();
                Scorer scorer(candidate);
                if (!scorer.fixed_states().empty()) return 2;
                if (!scorer.bad_cycles()) {
                    write(candidate, output);
                    std::cout << "Witness found: merged " << a << ',' << b
                              << " additional row " << row << std::endl;
                    return 0;
                }
                bool changed = false;
                for (const auto& cycle : scorer.paths) changed |= solver.cycle(cycle);
                if (!changed) return 2;
                ++rounds;
            }
            std::cout << "Merged=" << a << ',' << b << " extra=" << row
                      << " status=" << status << " rounds=" << rounds
                      << " cycles=" << solver.cycles.size() << std::endl;
        }
    }
    return 1;
}
