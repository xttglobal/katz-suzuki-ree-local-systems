// Exhaustive basis-pair audit of the producer's bilinear multiplication map.
#define main producer_main_unused
#include "suzuki_partial_moment.cpp"
#undef main
u64 independent_multiply(u64 a,u64 b){
    u64 out=0;
    while(b){if(b&1)out^=a;b>>=1;a<<=1;if(a&(u64(1)<<degree))a^=fieldmod;}
    return out;
}
int main(){
    ifstream in("data/suzuki_partial_field_35.txt");int n;
    in>>degree>>n>>fieldmod;
    if(!in||degree!=35)throw runtime_error("input");
    fieldmask=(u64(1)<<degree)-1;reduction=fieldmod^(u64(1)<<degree);
    int checked=0;
    for(int i=0;i<degree;i++)for(int j=0;j<degree;j++){
        if(multiply(u64(1)<<i,u64(1)<<j)!=independent_multiply(u64(1)<<i,u64(1)<<j))
            throw runtime_error("basis multiplication mismatch");
        checked++;
    }
    cout<<"Verified "<<checked<<" basis pairs of the producer's bilinear map."<<endl;
}
