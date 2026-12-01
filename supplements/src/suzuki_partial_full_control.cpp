#include <tuple>
// A single complete degree-25 trace table for Katz's Sz(32) candidate.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
uint32_t mul(uint32_t a,uint32_t b){uint32_t out=0;
    while(b){if(b&1)out^=a;b>>=1;a<<=1;if(a&(1u<<25))a^=33554757;}return out;}
int main(){
    constexpr int n=25,q=1<<n,order=q-1;
    array<int,n> basis{};array<uint32_t,n> pairmask{};uint32_t trace_mask=0;
    for(int i=0;i<n;i++){
        uint32_t a=0,b=0,x=1u<<i;
        for(int j=0;j<n;j++){b^=mul(a,x);a^=x;x=mul(x,x);}
        if(a>1||b>1)throw runtime_error("Witt trace");
        basis[i]=a+2*b;trace_mask|=a<<i;
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        pairmask[i]|=uint32_t(popcount(mul(1u<<i,1u<<j)&trace_mask)&1)<<j;
    vector<uint8_t> trace4(q);
    for(int x=1;x<q;x++){
        int i=countr_zero(uint32_t(x)),rest=x^(1<<i);
        trace4[x]=(trace4[rest]+basis[i]+2*(popcount(uint32_t(rest)&pairmask[i])&1))&3;
    }
    cerr<<"trace4 complete"<<endl;
    vector<uint32_t> exp(order),logs(q,UINT32_MAX);uint32_t cur=1;
    for(int j=0;j<order;j++){
        if(logs[cur]!=UINT32_MAX)throw runtime_error("nonprimitive field model");
        exp[j]=cur;logs[cur]=j;cur<<=1;if(cur&uint32_t(q))cur^=33554757;
    }
    if(cur!=1)throw runtime_error("multiplicative group");
    cerr<<"field tables complete"<<endl;
    vector<int32_t> real(q),imag(q);real[0]=1;
    for(int x=1;x<q;x++){
        int a=trace4[exp[(uint64_t(logs[x])*25)%order]];
        int b=popcount(exp[(uint64_t(logs[x])*75)%order]&trace_mask)&1;
        b^=popcount(exp[(uint64_t(logs[x])*125)%order]&trace_mask)&1;
        int phase=a^(2*b);
        real[x]=phase==0?1:phase==2?-1:0;
        imag[x]=phase==1?1:phase==3?-1:0;
    }
    exp.clear();exp.shrink_to_fit();logs.clear();logs.shrink_to_fit();
    trace4.clear();trace4.shrink_to_fit();cerr<<"phase complete"<<endl;
    for(int h=1;h<q;h*=2){
        for(int start=0;start<q;start+=2*h)for(int j=0;j<h;j++){
            int a=real[start+j],b=real[start+j+h];real[start+j]=a+b;real[start+j+h]=a-b;
            a=imag[start+j];b=imag[start+j+h];imag[start+j]=a+b;imag[start+j+h]=a-b;
        }
        cerr<<"transform stage "<<countr_zero(uint32_t(h))+1<<endl;
    }

    ifstream cfg("data/suzuki_partial_field_25.txt");
    uint64_t mm,nn,mod;cfg>>mm>>nn>>mod;
    vector<uint64_t> normal(n);for(auto&b:normal)cfg>>b;
    array<int,4> selected={0,1,4,10};
    map<tuple<int,int,int>,uint64_t> histogram;
    for(uint32_t s=0;s<uint32_t(q);s++){
        bool inside=true;for(int j:selected)if(!(popcount(s&normal[j])&1)){inside=false;break;}
        if(!inside)continue;
        uint32_t t=0;for(int j=0;j<n;j++)t|=(popcount(s&normal[j])&1)<<j;
        uint32_t hitsmask=q-1;
        for(int j:selected)hitsmask&=((uint64_t(t)>>j)|(uint64_t(t)<<(n-j)))&(q-1);
        histogram[{real[s],imag[s],popcount(hitsmask)}]++;
    }
    ofstream out("results/suzuki32_partial25_independent.tsv");
    out<<"real\timag\thits\tcount\n";
    for(auto [value,count]:histogram)out<<get<0>(value)<<'\t'<<get<1>(value)<<'\t'<<get<2>(value)<<'\t'<<count<<'\n';
    cerr<<"independent full-table restriction complete"<<endl;
}
