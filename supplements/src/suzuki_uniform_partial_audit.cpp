// Independent direct sums. No transform, no input normal basis, no Gray order.
// Enumerate the nonzero field as x=z^j, y=z^(e*j); z is proved primitive
// by suzuki_uniform_partial_audit_config.py, using bitwise polynomial arithmetic.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
int m;
u64 field_modulus, fieldsize;
u64 mul(u64 a,u64 b){
    u64 answer=0;
    while(b){if(b&1)answer^=a;b>>=1;a<<=1;if(a&fieldsize)a^=field_modulus;}
    return answer;
}
int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: config.txt output.tsv [benchmark_count=0]\n";return 2;}
    int n;u64 multiplier;
    ifstream input(argv[1]);input>>m>>n>>field_modulus>>multiplier;
    if(!input||m<15||m>35)throw runtime_error("invalid input");
    fieldsize=u64(1)<<m;
    vector<int>diagonal(m);vector<u64>polar(m);array<u64,7>linear{};
    for(auto&v:diagonal)input>>v;
    for(auto&v:polar)input>>v;
    for(auto&v:linear)input>>v;
    if(!input)throw runtime_error("incomplete input");
    auto begin=chrono::steady_clock::now();
    // Balanced quadratic tables; built by highest-bit removal independently.
    int low=m/2,high=m-low;
    u64 lowmask=(u64(1)<<low)-1;
    vector<uint8_t>phase_low(u64(1)<<low),phase_high(u64(1)<<high);
    vector<uint32_t>coupling(u64(1)<<low);
    for(u64 word=1;word<phase_low.size();word++){
        int p=63-countl_zero(word);u64 rest=word^(u64(1)<<p);
        phase_low[word]=(phase_low[rest]+diagonal[p]+2*(popcount(rest&polar[p])&1))%4;
        coupling[word]=coupling[rest]^uint32_t(polar[p]>>low);
    }
    for(u64 word=1;word<phase_high.size();word++){
        int p=63-countl_zero(word);u64 rest=word^(u64(1)<<p);
        phase_high[word]=(phase_high[rest]+diagonal[low+p]+
                         2*(popcount((rest<<low)&polar[low+p])&1))%4;
    }
    // Four 9-bit lookup maps implement multiplication by z^e linearly.
    array<array<u64,512>,4>next_y{};
    for(int part=0;part<4;part++)for(int word=0;word<512;word++)
        next_y[part][word]=mul(u64(word)<<(9*part),multiplier);
    // Entries past degree m are unused; all used entries represent field inputs.
    auto phase=[&](u64 y){u64 a=y&lowmask,b=y>>low;
        return (phase_low[a]+phase_high[b]+2*(popcount(b&coupling[a])&1))%4;};
    u64 count=fieldsize-1,benchmark=argc>3?stoull(argv[3]):0;
    if(benchmark)count=min(count,benchmark);
    array<int64_t,7>real{},imag{};
    real.fill(1); // x=0 has phase 1 and all additive characters are 1.
    u64 x=1,y=1;
    for(u64 j=0;j<count;j++){
        int a=phase(y);
        int sign=(a&2)?-1:1;
        if(a&1){
            for(int k=0;k<7;k++)imag[k]+=((popcount(x&linear[k])&1)?-sign:sign);
        }else{
            for(int k=0;k<7;k++)real[k]+=((popcount(x&linear[k])&1)?-sign:sign);
        }
        x<<=1;if(x&fieldsize)x^=field_modulus;
        y=next_y[0][y&511]^next_y[1][(y>>9)&511]^
          next_y[2][(y>>18)&511]^next_y[3][y>>27];
    }
    double seconds=chrono::duration<double>(chrono::steady_clock::now()-begin).count();
    cerr<<"direct inputs "<<count<<" seconds "<<seconds<<endl;
    if(!benchmark && (x!=1||y!=1))throw runtime_error("multiplicative cycle did not close");
    ofstream out(argv[2]);out<<"parameter_number\treal\timag\n";
    for(int k=0;k<7;k++)out<<k<<'\t'<<real[k]<<'\t'<<imag[k]<<'\n';
    if(benchmark)cerr<<"BENCHMARK ONLY: sums are incomplete"<<endl;
}
