#include <algorithm>
#include <chrono>
#include <iostream>
#include <random>
#include <unordered_set>
#include "network.hpp"

using Clock = std::chrono::steady_clock;

struct Row {
    Mask positive, negative;
};

std::vector<Row> possible_rows(int n, int target) {
    std::vector<Row> rows{{0, 0}};
    for (int source = 0; source < n; ++source) {
        if (source == target) continue;
        const auto size = rows.size();
        for (size_t i = 0; i < size; ++i) {
            rows.push_back({rows[i].positive | (1u << source), rows[i].negative});
            rows.push_back({rows[i].positive, rows[i].negative | (1u << source)});
        }
    }
    return rows;
}

// Only states satisfying all the unchanged equations could become fixed.
std::vector<Mask> partial_fixed_states(const Network& g, int target) {
    std::vector<Mask> states;
    for (Mask x = 0; x < (1u << g.n); ++x) {
        bool partial = true;
        for (int i = 0; i < g.n; ++i) {
            if (i == target) continue;
            const bool value = (x & g.p[i]) == g.p[i] && !(x & g.m[i]);
            if (value != bool(x & (1u << i))) {
                partial = false;
                break;
            }
        }
        if (partial) states.push_back(x);
    }
    return states;
}

int fixed_count(const Row& row, int target, const std::vector<Mask>& states) {
    int count = 0;
    for (Mask x : states) {
        const bool value = (x & row.positive) == row.positive && !(x & row.negative);
        if (value == bool(x & (1u << target))) ++count;
    }
    return count;
}

// In a minimum witness every source has a negative outgoing arc and every
// row has at least one input.
bool admissible(const Network& g) {
    Mask negativeOutgoing = 0;
    for (int i = 0; i < g.n; ++i) {
        if (!(g.p[i] | g.m[i])) return false;
        negativeOutgoing |= g.m[i];
    }
    return negativeOutgoing == (1u << g.n) - 1;
}

std::string network_key(const Network& g) {
    std::string key;
    key.reserve(4 * g.n);
    for (int i = 0; i < g.n; ++i) {
        for (Mask row : {g.p[i], g.m[i]}) {
            key.push_back(char(row & 255));
            key.push_back(char(row >> 8));
        }
    }
    return key;
}

// Duplicating a source preserves its equality with the original at fixed
// points. If it has opposite-signed dependencies into a cycle, duplication
// can destroy the simultaneous literal requirements for that cycle.
bool expand_one_source(const Network& g, const Scorer& scorer, const std::string& output) {
    if (g.n != 10 || scorer.cycles != 1) return false;
    const auto& cycle = scorer.paths[0];
    for (unsigned k = 0; k < cycle.size(); ++k) {
        const int source = cycle[k], successor = cycle[(k+1) % cycle.size()];
        const Mask bit = 1u << source;
        const bool negative = bool(g.m[successor] & bit);
        bool oppositeChord = false;
        for (int target : cycle) {
            if (target == source || target == successor) continue;
            if (negative ? (g.p[target] & bit) : (g.m[target] & bit)) oppositeChord = true;
        }
        if (!oppositeChord) continue;
        Network candidate = g;
        const int copy = candidate.n++;
        candidate.p[copy] = bit;
        for (int i = 0; i < g.n; ++i) {
            if (g.p[i] & bit) candidate.p[i] |= 1u << copy;
            if (g.m[i] & bit) candidate.m[i] |= 1u << copy;
        }
        Scorer check(candidate);
        if (check.fixed_states().empty() && check.bad_cycles() == 0) {
            write(candidate, output);
            return true;
        }
    }
    return false;
}

int unrepairable_cycles(const Network& g, const Scorer& scorer) {
    int count = 0;
    for (const auto& cycle : scorer.paths) {
        bool opposite = false;
        for (unsigned k = 0; k < cycle.size(); ++k) {
            const int source = cycle[k], successor = cycle[(k+1) % cycle.size()];
            const Mask bit = 1u << source;
            const bool negative = bool(g.m[successor] & bit);
            for (int target : cycle) {
                if (target == source || target == successor) continue;
                if (negative ? (g.p[target] & bit) : (g.m[target] & bit)) opposite = true;
            }
        }
        if (!opposite) ++count;
    }
    return count;
}

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) return 2;
    const std::string mode = argc == 6 ? argv[5] : "fixed-free";
    const bool dual = mode == "dual";
    const bool expansion = mode == "expansion";
    const bool sparse = mode == "sparse" || expansion;
    if (!dual && !sparse && mode != "fixed-free") return 2;
    Network g{};
    std::ifstream in(argv[1]);
    if (!(in >> g.n) || g.n < 1 || g.n > 12) return 2;
    for (int i = 0; i < g.n; ++i) in >> g.p[i] >> g.m[i];
    if (!in || (!dual && !Scorer(g).fixed_states().empty())) return 2;
    const auto deadline = Clock::now() + std::chrono::seconds(std::stoi(argv[2]));
    std::mt19937 rng(std::stoi(argv[3]));
    std::string output = argv[4];
    std::vector<std::vector<Row>> rows;
    for (int i = 0; i < g.n; ++i) rows.push_back(possible_rows(g.n, i));

    auto measure = [&](const Network& candidate) {
        Scorer score(candidate);
        const int cycles = score.bad_cycles();
        const int fixed = int(score.fixed_states().size());
        int edges = 0;
        if (sparse) for (int i = 0; i < candidate.n; ++i)
            edges += std::popcount(candidate.p[i] | candidate.m[i]);
        return dual ? 100 * cycles + fixed : sparse ? 200 * cycles + edges + (expansion ? 80 * unrepairable_cycles(candidate, score) : 0) : cycles;
    };
    int globalBest = measure(g);
    Network best = g;
    std::uint64_t examined = 0;
    std::unordered_set<std::string> visited{network_key(g)};
    for (unsigned round = 0; Clock::now() < deadline; ++round) {
        Scorer current(g);
        current.bad_cycles();
        const int bound = measure(g);
        int target = rng() % g.n;
        if (round % 4 != 3 && !current.paths.empty()) {
            const auto& path = current.paths[rng() % current.paths.size()];
            target = path[rng() % path.size()];
        }
        const auto fixed = partial_fixed_states(g, target);
        std::shuffle(rows[target].begin(), rows[target].end(), rng);
        Network selected = g;
        int selectedBad = bound + (sparse ? 200 : dual ? 100 : 1);
        unsigned tied = 0;
        for (const Row& row : rows[target]) {
            if (Clock::now() >= deadline) break;
            if (row.positive == g.p[target] && row.negative == g.m[target]) continue;
            int fixedPoints = fixed_count(row, target, fixed);
            if ((!dual && fixedPoints) || (dual && fixedPoints > 3)) continue;
            Network candidate = g;
            candidate.p[target] = row.positive;
            candidate.m[target] = row.negative;
            if (!admissible(candidate)) continue;
            ++examined;
            Scorer scorer(candidate);
            const int bad = scorer.bad_cycles();
            if (expansion && bad == 1 && expand_one_source(candidate, scorer, output)) {
                std::cout << "Expanded to a witness after " << examined << " rows" << std::endl;
                return 0;
            }
            if (bad == 0 && fixedPoints == 0) {
                write(candidate, output);
                std::cout << "Witness found after " << examined << " rows" << std::endl;
                return 0;
            }
            int edgeCount = 0;
            if (sparse) for (int i = 0; i < candidate.n; ++i)
                edgeCount += std::popcount(candidate.p[i] | candidate.m[i]);
            const int objective = dual ? 100 * bad + fixedPoints : sparse ? 200 * bad + edgeCount + (expansion ? 80 * unrepairable_cycles(candidate, scorer) : 0) : bad;
            if (objective > selectedBad || visited.contains(network_key(candidate))) continue;
            if (objective < selectedBad) {
                selectedBad = objective;
                selected = candidate;
                tied = 1;
            } else if (objective == selectedBad && rng() % ++tied == 0) {
                selected = candidate;
            }
        }
        int allowance = round % 5 == 4 ? (sparse ? 8 : dual ? 100 : 1) : 0;
        if (tied && selectedBad <= bound + allowance) {
            g = selected;
            visited.insert(network_key(g));
        }
        if (selectedBad < globalBest) {
            globalBest = selectedBad;
            best = selected;
            write(best, output + ".best");
            Scorer report(best);
            std::cout << "Best objective=" << globalBest << " fixed=" << report.fixed_states().size()
                      << " cycles=" << report.bad_cycles() << " after " << examined << " rows" << std::endl;
        }
        if (round % 50 == 49) g = best;
        if (round % 10 == 0)
            std::cout << "Round=" << round << " current=" << measure(g)
                      << " best=" << globalBest << " rows=" << examined << std::endl;
    }
    return 1;
}
