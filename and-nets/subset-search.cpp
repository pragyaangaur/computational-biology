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

int main(int argc, char** argv) {
    if (argc != 6 && argc != 9) return 2;
    Network seed{};
    std::ifstream in(argv[1]);
    if (!(in >> seed.n) || seed.n < 1 || seed.n > 12) return 2;
    for (int i = 0; i < seed.n; ++i) in >> seed.p[i] >> seed.m[i];
    if (!in) return 2;
    const int width = std::stoi(argv[2]);
    const int seconds = std::stoi(argv[3]);
    const int randomSeed = std::stoi(argv[4]);
    std::string output = argv[5];
    const int shardIndex = argc == 9 ? std::stoi(argv[6]) : 0;
    const int shardCount = argc == 9 ? std::stoi(argv[7]) : 1;
    const bool minimumClosure = argc == 9 && std::string(argv[8]) == "minimum-closure";
    if (shardCount < 1 || shardIndex < 0 || shardIndex >= shardCount) return 2;
    if (argc == 9 && !minimumClosure && std::string(argv[8]) != "plain") return 2;
    std::vector<Mask> subsets;
    Scorer original(seed);
    original.bad_cycles();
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
        for (const auto& cycle : original.paths) s.cycle(cycle);
        Timeout timer;
        timer.end = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
        s.sat.connect_terminator(&timer);
        int rounds = 0;
        int status;
        while ((status = s.sat.solve()) == 10) {
            Network candidate = s.model();
            Scorer scorer(candidate);
            if (!scorer.fixed_states().empty()) {
                std::cerr << "Invalid fixed point constraint" << std::endl;
                return 2;
            }
            if (!scorer.bad_cycles()) {
                write(candidate, output);
                std::cout << "Witness found; rows=" << rows << " rounds=" << rounds << std::endl;
                return 0;
            }
            bool changed = false;
            for (const auto& cycle : scorer.paths) changed |= s.cycle(cycle);
            if (!changed) return 2;
            ++rounds;
        }
        std::cout << "Rows=" << rows << " status=" << status
                  << " rounds=" << rounds << " cycles=" << s.cycles.size() << std::endl;
    }
    return 1;
}
