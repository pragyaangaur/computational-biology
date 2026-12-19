#include "incremental.hpp"

// The two positive-input targets are rows zero and one. The other rows
// fall into four groups according to which targets they feed positively.
Network positive_template(int n, int first, int second, int third) {
    Network g{n};
    for (int j = first; j < second; ++j) g.p[0] |= 1u << j;
    for (int j = second; j < third; ++j) g.p[1] |= 1u << j;
    for (int j = third; j < n; ++j) {
        g.p[0] |= 1u << j;
        g.p[1] |= 1u << j;
    }
    return g;
}

void fixed_positive_constraints(Solver& solver, const Network& pattern) {
    const int n = pattern.n;
    solver.variables = 1 + 2*n*n;
    solver.add({solver.truth});
    for (int i = 0; i < n; ++i) {
        std::vector<int> negativeInputs;
        for (int j = 0; j < n; ++j) {
            const bool positive = bool(pattern.p[i] & (1u << j));
            solver.add({positive ? solver.p(i,j) : -solver.p(i,j)});
            if (i == j || positive) solver.add({-solver.m(i,j)});
            else negativeInputs.push_back(solver.m(i,j));
        }
        if (!pattern.p[i]) solver.add(negativeInputs);
    }
    for (int j = 0; j < n; ++j) {
        std::vector<int> outgoing;
        for (int i = 0; i < n; ++i)
            if (i != j && !(pattern.p[i] & (1u << j))) outgoing.push_back(solver.m(i,j));
        solver.add(outgoing);
    }
    // There are no positive chains of length two in this template. Its
    // inclusive ancestor sets are therefore the row and its positive inputs.
    for (int i = 0; i < n; ++i) {
        const Mask ancestors = pattern.p[i] | (1u << i);
        for (int j = 0; j < n; ++j) if (ancestors & (1u << j))
            for (int k = 0; k < n; ++k) if (ancestors & (1u << k))
                solver.add({-solver.m(k,j)});
    }
    // Any nonempty proper set has an outgoing edge in a minimum network.
    const Mask full = (1u << n) - 1;
    for (Mask subset = 1; subset < full; ++subset) {
        bool positiveAcross = false;
        for (int i = 0; i < n; ++i)
            if (!(subset & (1u << i)) && (pattern.p[i] & subset)) positiveAcross = true;
        if (positiveAcross) continue;
        std::vector<int> outgoing;
        for (int i = 0; i < n; ++i) if (!(subset & (1u << i)))
            for (int j = 0; j < n; ++j) if (subset & (1u << j))
                outgoing.push_back(solver.m(i,j));
        solver.add(outgoing);
    }
}

std::vector<std::vector<int>> fixed_point_constraints(Solver& solver, const Network& pattern) {
    const int n = pattern.n;
    std::vector<std::vector<int>> mismatch(1u << n, std::vector<int>(n));
    for (Mask x = 0; x < (1u << n); ++x) {
        std::vector<int> clause;
        bool mismatchCertain = false;
        for (int i = 0; i < n; ++i) {
            int value = -solver.truth;
            if ((x & pattern.p[i]) == pattern.p[i]) {
                std::vector<int> requirements;
                const Mask possible = x & ~pattern.p[i] & ~(1u << i);
                for (int j = 0; j < n; ++j)
                    if (possible & (1u << j)) requirements.push_back(-solver.m(i,j));
                value = solver.both(requirements);
            }
            const int difference = x & (1u << i) ? -value : value;
            mismatch[x][i] = difference;
            if (difference == solver.truth) mismatchCertain = true;
            else if (difference != -solver.truth) clause.push_back(difference);
        }
        if (!mismatchCertain) solver.add(clause);
    }
    return mismatch;
}

// In every proper clamped face, a minimum counterexample has a state whose
// free coordinate equations agree. Reuse the exact output gates above.
void proper_face_constraints(Solver& solver, const std::vector<std::vector<int>>& mismatch, int depth) {
    const int n = solver.n;
    const Mask full = (1u << n) - 1;
    for (Mask fixed = 1; fixed < full; ++fixed) {
        if (std::popcount(fixed) > depth) continue;
        const Mask free = full ^ fixed;
        for (Mask values = fixed;; values = (values - 1) & fixed) {
            std::vector<int> choices;
            bool existsCertain = false;
            for (Mask other = free;; other = (other - 1) & free) {
                const Mask x = values | other;
                std::vector<int> requirements;
                bool viable = true;
                for (int i = 0; i < n; ++i) if (free & (1u << i)) {
                    const int satisfied = -mismatch[x][i];
                    if (satisfied == -solver.truth) { viable = false; break; }
                    if (satisfied != solver.truth) requirements.push_back(satisfied);
                }
                if (viable) {
                    if (requirements.empty()) { existsCertain = true; break; }
                    choices.push_back(solver.both(requirements));
                }
                if (!other) break;
            }
            if (!existsCertain) solver.add(choices);
            if (!values) break;
        }
    }
}

std::set<Mask> activation_states(const Network& pattern) {
    std::set<Mask> states{0};
    std::array<std::vector<Mask>,2> activations;
    for (int i = 0; i < 2; ++i) {
        activations[i].push_back(pattern.p[i]);
        for (int j = 0; j < pattern.n; ++j)
            if (pattern.p[i] & (1u << j)) activations[i].push_back(pattern.p[i] & ~(1u << j));
        states.insert(activations[i].begin(), activations[i].end());
    }
    for (Mask first : activations[0])
        for (Mask second : activations[1]) states.insert(first | second);
    return states;
}

int search_template(const Network& pattern, int seconds, int seed, int depth,
                    const std::string& label, const std::string& output) {
    Solver solver(pattern.n);
    solver.sat.set("seed", seed);
    fixed_positive_constraints(solver, pattern);
    const auto mismatch = fixed_point_constraints(solver, pattern);
    proper_face_constraints(solver, mismatch, depth);
    const auto states = activation_states(pattern);
    for (Mask state : states) solver.state(state);
    Timeout timer;
    timer.end = std::chrono::steady_clock::now() + std::chrono::seconds(seconds);
    solver.sat.connect_terminator(&timer);
    int rounds = 0;
    int status;
    while ((status = solver.sat.solve()) == 10) {
        const Network candidate = solver.model();
        Scorer scorer(candidate);
        if (candidate.p != pattern.p || !scorer.fixed_states().empty()) {
            solver.sat.disconnect_terminator();
            std::cerr << "Invalid fixed-positive template model" << std::endl;
            return 2;
        }
        if (!scorer.bad_cycles()) {
            write(candidate, output);
            solver.sat.disconnect_terminator();
            std::cout << "Witness found " << label << " rounds=" << rounds << std::endl;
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
    solver.sat.disconnect_terminator();
    std::cout << label << " status=" << status << " activation-states=" << states.size()
              << " refinement-rounds=" << rounds << std::endl;
    return 1;
}

int main(int argc, char** argv) {
    if (argc != 8) return 2;
    const int n = std::stoi(argv[1]), seconds = std::stoi(argv[2]), seed = std::stoi(argv[3]);
    const int shard = std::stoi(argv[4]), shards = std::stoi(argv[5]), depth = std::stoi(argv[6]);
    if (n < 6 || n > 12 || seconds < 1 || shards < 1 || shard < 0 || shard >= shards || depth < 0 || depth > 2) return 2;
    std::vector<std::array<int,3>> templates;
    for (int first = 2; first <= n; ++first)
        for (int second = first+2; second <= n; ++second)
            for (int third = second+2; third <= n; ++third) templates.push_back({first,second,third});
    std::mt19937 rng(seed);
    std::shuffle(templates.begin(), templates.end(), rng);
    for (std::size_t index = shard; index < templates.size(); index += shards) {
        const auto [first,second,third] = templates[index];
        const std::string label = "Template=" + std::to_string(first) + "," + std::to_string(second) + "," + std::to_string(third);
        const int result = search_template(positive_template(n,first,second,third), seconds, seed, depth, label, argv[7]);
        if (result != 1) return result;
    }
    return 1;
}
