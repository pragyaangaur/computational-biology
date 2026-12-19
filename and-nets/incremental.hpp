#pragma once
#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#include <cadical.hpp>
#include "network.hpp"

struct Timeout : CaDiCaL::Terminator {
    std::chrono::steady_clock::time_point end;
    bool terminate() override { return std::chrono::steady_clock::now()>=end; }
};

struct Solver {
    CaDiCaL::Solver sat;
    int n, variables=0, truth=1;
    std::vector<int> positiveIds, negativeIds;
    std::map<std::vector<int>,int> gates;
    std::set<std::vector<int>> cycles;
    std::set<Mask> states;
    std::set<std::vector<int>> direct_clauses;
    explicit Solver(int dimension):n(dimension) {sat.set("quiet",1);}
    int p(int i,int j) const {return positiveIds.empty() ? 2+i*n+j : positiveIds[i*n+j];}
    int m(int i,int j) const {return negativeIds.empty() ? 2+n*n+i*n+j : negativeIds[i*n+j];}
    bool readInputMap(const std::string& filename) {
        std::ifstream stream(filename);
        int dimension;
        if (!(stream >> dimension) || dimension != n) return false;
        positiveIds.resize(n*n);
        negativeIds.resize(n*n);
        std::set<int> seen;
        for (int index=0; index<n*n; ++index) {
            int positive,negative;
            if (!(stream >> positive >> negative) || positive <= 0 || negative <= 0 ||
                positive > variables || negative > variables || !seen.insert(positive).second ||
                !seen.insert(negative).second) return false;
            positiveIds[index]=positive;
            negativeIds[index]=negative;
        }
        truth=++variables;
        add({truth});
        return true;
    }
    void add(const std::vector<int>& clause) {for(int v:clause)sat.add(v); sat.add(0);}
    int either(std::vector<int> literals) {
        std::sort(literals.begin(),literals.end());
        literals.erase(std::unique(literals.begin(),literals.end()),literals.end());
        if(literals.empty())return -truth;
        if(literals.size()==1)return literals.front();
        auto it=gates.find(literals);
        if(it!=gates.end())return it->second;
        int v=++variables;
        gates[literals]=v;
        for(int x:literals)add({-x,v});
        literals.push_back(-v); add(literals);
        return v;
    }
    int both(std::vector<int> literals) {for(int& v:literals)v=-v;return -either(literals);}
    int parity(int a,int b) {return either({both({a,-b}),both({-a,b})});}
    void read(const std::string& filename) {
        std::ifstream f(filename);
        std::string line;
        while(std::getline(f,line)) {
            std::istringstream in(line);
            if(line.empty() || line.front()=='c')continue;
            if(line.front()=='p'){std::string p,cnf;int clauses;in>>p>>cnf>>variables>>clauses;continue;}
            std::vector<int> clause;int lit;
            while(in>>lit && lit)clause.push_back(lit);
            add(clause);
        }
    }
    bool cycle(const std::vector<int>& c) {
        if(!cycles.insert(c).second)return false;
        std::vector<int> pred(n,-1),clause;
        int odd=-truth;
        for(unsigned k=0;k<c.size();++k) {
            int j=c[k],i=c[(k+1)%c.size()];
            pred[i]=j;
            clause.push_back(-either({p(i,j),m(i,j)}));
            odd=parity(odd,m(i,j));
        }
        clause.push_back(-odd);
        for(int j=0;j<n;++j) {
            std::vector<int> positive,negative;
            for(int i:c)if(pred[i]!=j){positive.push_back(p(i,j));negative.push_back(m(i,j));}
            if(positive.size()>1)clause.push_back(both({either(positive),either(negative)}));
        }
        add(clause);return true;
    }
    bool direct_cycle(const std::vector<int>& c,const Network& g) {
        cycles.insert(c);
        Mask require1=0,require0=0;
        std::vector<int> signs;
        for(unsigned index=0;index<c.size();++index) {
            int j=c[index],i=c[(index+1)%c.size()];
            signs.push_back(-(g.m[i]&(1u<<j)?m(i,j):p(i,j)));
            require1|=g.p[i]&~(1u<<j);
            require0|=g.m[i]&~(1u<<j);
        }
        bool changed=false;
        for(Mask x=0;x<(1u<<n);++x) {
            if((x&require1)!=require1 || (x&require0))continue;
            auto clause=signs;
            for(unsigned index=0;index<c.size();++index) {
                int j=c[index],i=c[(index+1)%c.size()];
                for(int k=0;k<n;++k)if(k!=j)clause.push_back((x&(1u<<k))?m(i,k):p(i,k));
            }
            std::sort(clause.begin(),clause.end());
            clause.erase(std::unique(clause.begin(),clause.end()),clause.end());
            if(direct_clauses.insert(clause).second){add(clause);changed=true;}
        }
        return changed;
    }
    bool state(Mask x) {
        if(!states.insert(x).second)return false;
        int width=std::bit_width(unsigned(n-1));
        std::vector<std::vector<int>> ranks(n,std::vector<int>(width));
        std::vector<int> color(n);
        for(int i=0;i<n;++i){for(int k=0;k<width;++k)ranks[i][k]=++variables;color[i]=++variables;}
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            if(i==j)continue;
            std::vector<int> conditions{either({p(i,j),m(i,j)})};
            for(int k=0;k<n;++k)if(k!=j)conditions.push_back((x&(1u<<k))?-m(i,k):-p(i,k));
            int active=both(conditions),same=truth,le=truth;
            for(int k=0;k<width;++k){int a=ranks[j][k],b=ranks[i][k],eq=-parity(a,b);
                same=both({same,eq});le=either({both({-a,b}),both({eq,le})});}
            add({-active,le});int odd=parity(color[i],color[j]);
            add({-active,-same,-m(i,j),odd});add({-active,-same,-p(i,j),-odd});
        }
        return true;
    }
    void write_refinement(const std::string& filename) const {
        std::ofstream out(filename);
        out << "{\n  \"cycles\": [";
        bool firstCycle=true;
        for(const auto& cycle:cycles) {
            if(!firstCycle)out << ", ";
            firstCycle=false;
            out << '[';
            for(unsigned i=0;i<cycle.size();++i) {
                if(i)out << ", ";
                out << cycle[i];
            }
            out << ']';
        }
        out << "],\n  \"states\": [";
        bool firstState=true;
        for(Mask state:states) {
            if(!firstState)out << ", ";
            firstState=false;
            out << state;
        }
        out << "]\n}\n";
    }
    Network model() {
        Network g{n};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            if(sat.val(p(i,j))>0)g.p[i]|=1u<<j;
            if(sat.val(m(i,j))>0)g.m[i]|=1u<<j;
        }
        return g;
    }
};


// Necessary for any minimum counterexample: the positive graph is acyclic
// and two vertices with a common positive descendant cannot have a negative arc.
inline void add_minimum_closure(Solver& solver) {
    const int n = solver.n;
    std::vector<std::vector<int>> reachable(n, std::vector<int>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            reachable[i][j] = ++solver.variables;
    for (int i = 0; i < n; ++i) {
        solver.add({reachable[i][i]});
        for (int j = 0; j < n; ++j) {
            if (i != j) {
                solver.add({-solver.p(j, i), reachable[i][j]});
                solver.add({-reachable[i][j], -reachable[j][i]});
            }
            for (int k = 0; k < n; ++k) {
                solver.add({-reachable[i][j], -reachable[j][k], reachable[i][k]});
                solver.add({-reachable[i][j], -reachable[k][j], -solver.m(k, i)});
            }
        }
    }
}

// Require at least two true literals by excluding each possible singleton.
inline void require_two(Solver& solver, const std::vector<int>& literals) {
    for (std::size_t excluded = 0; excluded < literals.size(); ++excluded) {
        std::vector<int> other;
        for (std::size_t i = 0; i < literals.size(); ++i)
            if (i != excluded) other.push_back(literals[i]);
        solver.add(other);
    }
}

// The verified positive-sink and omitted-source theorems apply to every
// minimum counterexample, including one in a restricted repair neighborhood.
inline void add_minimum_source_constraints(Solver& solver) {
    const int n = solver.n;
    std::vector<int> sources, sinks;
    for (int j = 0; j < n; ++j) {
        std::vector<int> outgoing, incoming;
        for (int i = 0; i < n; ++i) {
            outgoing.push_back(solver.p(i, j));
            incoming.push_back(solver.p(j, i));
        }
        const int source = solver.either(outgoing);
        sources.push_back(source);
        sinks.push_back(solver.both({solver.either(incoming), -source}));
    }
    require_two(solver, sinks);
    for (int v = 0; v < n; ++v) {
        std::vector<int> omitted;
        for (int j = 0; j < n; ++j)
            omitted.push_back(solver.both({sources[j], -solver.p(v, j)}));
        require_two(solver, omitted);
    }
}
