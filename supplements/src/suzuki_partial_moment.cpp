// Exact restricted Fourier transform, followed by Frobenius orbit saturation.
// Compile with: g++ -O3 -march=native -fopenmp -std=c++20 ...
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <immintrin.h>
#include <omp.h>
using namespace std;
using u64=uint64_t;
using u128=unsigned __int128;
#ifndef FIELDDEG
#define FIELDDEG 0
#endif
#ifndef PARAMETERN
#define PARAMETERN 0
#endif
int degree;
u64 fieldmod,fieldmask,reduction;
inline u128 carryless(u64 a,u64 b){
    __m128i c=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
    return u128(uint64_t(_mm_cvtsi128_si64(c))) | (u128(uint64_t(_mm_extract_epi64(c,1)))<<64);
}
inline u64 multiply(u64 a,u64 b){
    const int m=FIELDDEG?FIELDDEG:degree;
    const u64 mask=FIELDDEG?((u64(1)<<FIELDDEG)-1):fieldmask;
    u128 p=carryless(a,b);
    u64 folded=u64(p)&mask;
    folded^=u64(carryless(u64(p>>m),reduction));
    return ((folded&mask)^u64(carryless(folded>>m,reduction)));
}
struct Value{int32_t r,i;};
struct Key{int32_t r,i; int h; bool operator==(const Key&o)const{return r==o.r&&i==o.i&&h==o.h;}};
struct Hash{size_t operator()(const Key&k)const{return (uint64_t(uint32_t(k.r))*0x9e3779b97f4a7c15ULL)^(uint64_t(uint32_t(k.i))<<17)^k.h;}};

int main(int argc,char**argv){
    if(argc<3){cerr<<"usage: field.txt output_prefix [threads=2] [bucket_limit=0]\n";return 2;}
    auto begin=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-begin).count();};
    int n;
    ifstream input(argv[1]);input>>degree>>n>>fieldmod;
    if(!input||degree>35||degree<12||n>3)throw runtime_error("unsupported field");
    if(FIELDDEG && degree!=FIELDDEG)throw runtime_error("compiled field mismatch");
    if(PARAMETERN && n!=PARAMETERN)throw runtime_error("compiled Suzuki parameter mismatch");
    if(PARAMETERN)n=PARAMETERN;
    fieldmask=(u64(1)<<degree)-1;reduction=fieldmod^(u64(1)<<degree);
    if(2*(63-countl_zero(reduction))>=degree)throw runtime_error("two-fold reduction insufficient");
    vector<u64> normal(degree),polar(degree);vector<int>diag(degree);
    for(auto&v:normal)input>>v;for(auto&v:diag)input>>v;for(auto&v:polar)input>>v;
    if(!input)throw runtime_error("truncated field input");
    int threads=argc>3?stoi(argv[3]):2;omp_set_num_threads(threads);
    array<int,4>selected={0,1,4,10};
    vector<int>freebits;u64 selectedmask=0;
    for(int b:selected)selectedmask|=u64(1)<<b;
    for(int b=0;b<degree;b++)if(!(selectedmask>>b&1))freebits.push_back(b);
    u64 buckets=u64(1)<<(degree-4),limit=argc>4?stoull(argv[4]):0;
    if(limit) buckets=min(buckets,limit);
    int low=degree/2;u64 lomask=(u64(1)<<low)-1;
    vector<uint8_t>ql(u64(1)<<low),qh(u64(1)<<(degree-low));
    vector<uint32_t>cross(u64(1)<<low);
    for(u64 a=1;a<ql.size();a++){
        int b=countr_zero(a);u64 rest=a^(u64(1)<<b);
        ql[a]=(ql[rest]+diag[b]+2*(popcount(rest&polar[b])&1))&3;
        cross[a]=cross[rest]^(polar[b]>>low);
    }
    for(u64 a=1;a<qh.size();a++){
        int b=countr_zero(a);u64 rest=a^(u64(1)<<b);
        qh[a]=(qh[rest]+diag[b+low]+2*(popcount((rest<<low)&polar[b+low])&1))&3;
    }
    auto quadratic=[&](u64 y){u64 a=y&lomask,b=y>>low;return (ql[a]+qh[b]+2*(popcount(b&cross[a])&1))&3;};
    array<array<u64,4>,35>basis{};
    for(int b=0;b<degree;b++){
        basis[b][0]=normal[b];u64 y=normal[b];
        for(int j=1;j<=2*n;j++){y=multiply(y,y);if(j>=n+1)basis[b][j-n]=y;}
        if(multiply(normal[b],normal[b])!=normal[(b+1)%degree])throw runtime_error("normal basis Frobenius");
    }
    unique_ptr<Value[]> values(new Value[buckets]);
    cerr<<"allocated "<<buckets*sizeof(Value)<<" bytes; phase begins; seconds "<<elapsed()<<endl;
    #pragma omp parallel
    {
        int tid=omp_get_thread_num(),nt=omp_get_num_threads();
        u64 start=buckets*tid/nt,end=buckets*(tid+1)/nt;
        array<u64,4>powers{};
        u64 gray=start^(start>>1);
        for(int j=0;j<degree-4;j++)if(gray>>j&1)for(int a=0;a<=n;a++)powers[a]^=basis[freebits[j]][a];
        for(u64 index=start;index<end;index++){
            int sr=0,si=0;
            for(int j=0;j<16;j++){
                if(j)for(int a=0;a<=n;a++)powers[a]^=basis[selected[countr_zero(unsigned(j))]][a];
                u64 y=powers[0];
                if(n==3)y=multiply(multiply(powers[0],powers[1]),multiply(powers[2],powers[3]));
                else for(int a=1;a<=n;a++)y=multiply(y,powers[a]);
                int phase=(quadratic(y)+2*(j&1))&3;
                sr+=phase==0?1:phase==2?-1:0;
                si+=phase==1?1:phase==3?-1:0;
            }
            // Gray(15)=8; return the selected input coordinates to zero.
            for(int a=0;a<=n;a++)powers[a]^=basis[selected[3]][a];
            u64 dest=index^(index>>1);
            if(limit)dest=index; // benchmark writes no mathematically indexed table
            values[dest]={sr,si};
            if(index+1<end)for(int a=0;a<=n;a++)powers[a]^=basis[freebits[countr_zero(index+1)]][a];
        }
    }
    cerr<<"phase complete; inputs "<<16*buckets<<"; seconds "<<elapsed()<<endl;
    if(limit)return 0;
    for(u64 h=1;h<buckets;h*=2){
        int failed=0;int64_t maximum=0;
        #pragma omp parallel for reduction(|:failed) reduction(max:maximum) schedule(static)
        for(u64 start=0;start<buckets;start+=2*h)for(u64 j=0;j<h;j++){
            Value a=values[start+j],b=values[start+j+h];
            int64_t r1=int64_t(a.r)+b.r,r2=int64_t(a.r)-b.r;
            int64_t i1=int64_t(a.i)+b.i,i2=int64_t(a.i)-b.i;
            maximum=max({maximum,abs(r1),abs(r2),abs(i1),abs(i2)});
            if(maximum>numeric_limits<int32_t>::max())failed=1;
            values[start+j]={int32_t(r1),int32_t(i1)};
            values[start+j+h]={int32_t(r2),int32_t(i2)};
        }
        if(failed)throw runtime_error("int32 overflow: result discarded");
        cerr<<"stage "<<countr_zero(h)+1<<" max "<<maximum<<" seconds "<<elapsed()<<endl;
    }
    vector<unordered_map<Key,u64,Hash>>localhist(threads);
    #pragma omp parallel
    {
        auto &hist=localhist[omp_get_thread_num()];
        #pragma omp for schedule(static)
        for(u64 index=0;index<buckets;index++){
            u64 t=selectedmask;
            for(int j=0;j<degree-4;j++)t|=((index>>j)&1)<<freebits[j];
            u64 intersect=fieldmask;
            for(int b:selected)intersect&=((t>>b)|(t<<(degree-b)))&fieldmask;
            int hits=popcount(intersect);if(!hits)abort();
            hist[{values[index].r,values[index].i,hits}]++;
        }
    }
    unordered_map<Key,u64,Hash>hist;
    for(auto&h:localhist)for(auto&[k,c]:h)hist[k]+=c;
    vector<pair<Key,u64>>ordered(hist.begin(),hist.end());
    sort(ordered.begin(),ordered.end(),[](auto&a,auto&b){return tie(a.first.r,a.first.i,a.first.h)<tie(b.first.r,b.first.i,b.first.h);});
    ofstream out(string(argv[2])+"_spectrum.tsv");out<<"real\timag\thits\tcount\n";
    for(auto&[k,c]:ordered)out<<k.r<<'\t'<<k.i<<'\t'<<k.h<<'\t'<<c<<'\n';
    ofstream entries(string(argv[2])+"_entries.tsv");entries<<"free_index\treal\timag\n";
    for(u64 t:vector<u64>{0,1,19,314159%buckets,buckets/3,buckets/2,buckets-1})entries<<t<<'\t'<<values[t].r<<'\t'<<values[t].i<<'\n';
    cerr<<"histogram "<<hist.size()<<" bins; complete seconds "<<elapsed()<<endl;
}
