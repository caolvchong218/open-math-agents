// Exact dyadic residue count for k=n/2 +/- h. See the integer identities in periodic.md.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using u64=std::uint64_t;
using i64=std::int64_t;
using u128=unsigned __int128;

template<class T> int length(T a, T b){
    int j=0;
    while(b){const T r=a%b; a=b; b=r; ++j;}
    return j;
}

u64 inverseOdd(u64 a,u64 w){
    u64 x=1;
    for(int i=0;i<6;++i)x*=2-a*x;
    return x&(w-1);
}

struct Tail { int target; u64 offset; };
Tail tail(u64 m,u64 h,int eps){
    const u64 w=8*h, C=h*h/4;
    const i64 signedH=eps*static_cast<i64>(h);
    const u64 s=(static_cast<i64>(m)-3*signedH/2)&(w-1);
    const u64 p=(-inverseOdd(s,w))&(w-1);
    int e=length(w,s);
    if(e%2)e++;
    // Unsigned modular differences are used only with a power-of-two mask.
    const u64 k=static_cast<i64>(m)-signedH;
    const u64 offset=signedH/2+static_cast<i64>(p*C);
    const int threshold=(eps==1?1:2)+2*length(2*h,k%(2*h))-e;
    return {threshold,offset};
}

u64 isGood(u64 m,u64 D,const Tail& a){
    return length(D,(m-a.offset)&(D-1))==a.target;
}

int main(int argc,char**argv){
    const unsigned max_exp=argc>=2 ? unsigned(std::atoi(argv[1])) : 9;
    std::vector<u64> covered;
    u64 previous=0;
    std::cout<<"h,period_n,residues,new,union,plus_only,minus_only,both,seconds"<<std::endl;
    for(unsigned j=2;j<=max_exp;++j){
        const u64 h=u64(1)<<j, w=8*h, D=2*h*h*h, count=D/16;
        std::vector<Tail> plus(w/16),minus(w/16);
        for(u64 t=0;t<w/16;++t){
            plus[t]=tail(3+16*t,h,1);
            minus[t]=tail(3+16*t,h,-1);
        }
        std::vector<u64> out((count+63)/64);
        std::array<u64,8> misses{};
        u64 united=0, new_count=0,singles1=0,singles2=0,overlap=0;
        const auto start=std::chrono::steady_clock::now();
        for(u64 t=0;t<count;++t){
            const u64 m=3+16*t,z=t%(w/16);
            const bool a=isGood(m,D,plus[z]), b=isGood(m,D,minus[z]);
            if(t%std::max<u64>(1,count/2000)==0 && j<=10){
                const u64 n=2*m+32*h*h*h, xplus=n/2-h, xminus=n/2+h;
                auto check=[&](u64 k){
                    return std::gcd(n,k)==1 && length(u128(n)*n,u128(k)*k)==2*length(n,k);
                };
                if(a!=check(xplus)||b!=check(xminus)){
                    std::cerr<<"formula mismatch h="<<h<<" t="<<t<<"\n";return 2;
                }
            }
            if(a&&b)overlap++; else if(a)singles1++;else if(b)singles2++;
            const u64 old_t=previous ? t%previous:0;
            const bool old=previous && ((covered[old_t/64]>>(old_t%64))&1);
            if(a||b||old){
                out[t/64]|=u64(1)<<(t%64);
                united++;
                if(!old)new_count++;
            } else misses[t % 8]++;
        }
        covered.swap(out);previous=count;
        for(unsigned i=0;i<8;i++)std::cerr<<h<<','<<3+16*i<<','<<count/8<<','<<misses[i]<<std::endl;
        const double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout<<h<<','<<2*D<<','<<count<<','<<new_count<<','<<united<<','
                 <<singles1<<','<<singles2<<','<<overlap<<','<<sec<<std::endl;
    }
}
