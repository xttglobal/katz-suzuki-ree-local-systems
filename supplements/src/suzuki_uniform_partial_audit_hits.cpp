// Exact distribution of cyclic pattern counts in H, independent of field sums.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using u64=uint64_t;
int main(int argc,char**argv){
    if(argc!=3)throw runtime_error("usage: degree output.tsv");
    int m=stoi(argv[1]);if(m<11||m>35)throw runtime_error("degree");
    constexpr int width=10,states=1<<width,hs=36;
    vector<u64>before(states*hs),after(states*hs);
    array<u64,hs>answer{};
    // Initial window encodes t0,...,t9 from high to low bit.
    // t0=t1=t4=1 are the first three constraints defining H.
    constexpr int required=(1<<9)|(1<<8)|(1<<5);
    for(int initial=0;initial<states;initial++){
        if((initial&required)!=required)continue;
        fill(before.begin(),before.end(),0);
        before[initial*hs]=1;
        for(int pos=10;pos<m;pos++){
            fill(after.begin(),after.end(),0);
            for(int state=0;state<states;state++){
                int event=((state&required)==required);
                for(int h=0;h<=pos-10;h++){
                    u64 count=before[state*hs+h];
                    if(!count)continue;
                    if(pos!=10)after[((state<<1)&(states-1))*hs+h]+=count;
                    // t10=1 supplies the final constraint defining H.
                    after[(((state<<1)|1)&(states-1))*hs+h+event]+=count;
                }
            }
            before.swap(after);
        }
        for(int state=0;state<states;state++){
            int wrapped=state,extra=0;
            // Append the same first ten bits to close the circle.
            for(int j=9;j>=0;j--){
                int bit=(initial>>j)&1;
                extra+=bit&&((wrapped&required)==required);
                wrapped=((wrapped<<1)|bit)&(states-1);
            }
            if(wrapped!=initial)throw runtime_error("cyclic boundary");
            for(int h=0;h<=m-10;h++)answer[h+extra]+=before[state*hs+h];
        }
    }
    u64 count=0;for(auto v:answer)count+=v;
    if(count!=(u64(1)<<(m-4))||answer[0])throw runtime_error("coverage");
    ofstream output(argv[2]);output<<"hits\tcount\n";
    for(int h=1;h<=m;h++)if(answer[h])output<<h<<'\t'<<answer[h]<<'\n';
    cerr<<"counted "<<count<<" words by exact cyclic-window DP"<<endl;
}
