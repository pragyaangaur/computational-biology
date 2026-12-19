#include "incremental.hpp"

int main(int argc,char** argv) {
    if(argc!=6 && argc!=7 && argc!=8)return 2;
    std::string mode=argc>=7?argv[6]:"cycle";
    bool hybrid=mode=="hybrid",direct=mode=="direct",batch=mode=="state-batch";
    if(mode!="cycle" && !hybrid && !direct && !batch)return 2;
    int n=std::stoi(argv[1]), seconds=std::stoi(argv[3]), seed=std::stoi(argv[4]);
    Solver s(n); s.sat.set("seed",seed); s.read(argv[2]);
    if(argc==8 && !s.readInputMap(argv[7])) {std::cerr<<"Invalid input map"<<std::endl;return 2;}
    Timeout timer;timer.end=std::chrono::steady_clock::now()+std::chrono::seconds(seconds);
    s.sat.connect_terminator(&timer);
    int best=1<<30;
    for(int round=0;;++round){
        int status=s.sat.solve();
        if(status!=10){s.write_refinement(std::string(argv[5])+".refinement.json");std::cout<<"status="<<status<<" rounds="<<round<<" cycles="<<s.cycles.size()<<" direct="<<s.direct_clauses.size()<<std::endl;return status==20?20:1;}
        Network g=s.model();Scorer score(g);auto fixed=score.fixed_states();int count=score.bad_cycles();
        if(!fixed.empty()){std::cerr<<"Invalid fixed point constraint"<<std::endl;return 2;}
        if(count<best){best=count;write(g,std::string(argv[5])+".best");std::cout<<"best="<<best<<" round="<<round<<std::endl;}
        if(count==0){s.write_refinement(std::string(argv[5])+".refinement.json");write(g,argv[5]);std::cout<<"Witness found, rounds="<<round<<std::endl;return 0;}
        bool changed=false;
        for(const auto& c:score.paths){
            changed |= direct?s.direct_cycle(c,g):s.cycle(c);
            if(hybrid || batch) {
                Mask requiredOne=0,requiredZero=0;
                for(unsigned k=0;k<c.size();++k) {
                    int j=c[k],i=c[(k+1)%c.size()];
                    requiredOne|=g.p[i]&~(1u<<j);
                    requiredZero|=g.m[i]&~(1u<<j);
                }
                s.state(requiredOne);
                if(batch) {
                    Mask free=((1u<<n)-1)&~(requiredOne|requiredZero);
                    // Each state is a simultaneous localization of this cycle.
                    // Rank/color constraints also exclude other negative cycles
                    // that could become active at the same state.
                    s.state(requiredOne|free);
                    s.state(requiredOne|(free&0x5555u));
                    s.state(requiredOne|(free&0xaaaau));
                }
            }
        }
        if(!changed){std::cerr<<"Cycle encoding mismatch"<<std::endl;return 2;}
        if(round%100==0)std::cout<<"round="<<round<<" cycles="<<s.cycles.size()<<" direct="<<s.direct_clauses.size()<<" states="<<s.states.size()<<" variables="<<s.variables<<std::endl;
    }
}
