// Count the joint residue tests for k=p and k=n/2 +/- 4p in n=6 mod 32.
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

template<class T> int len(T a,T b){
    int s=0;
    while(b){const T r=a%b; a=b;b=r;s++;}
    return s;
}
i64 positiveMod(i64 a,i64 b){
    a%=b;
    return a<0?a+b:a;
}
i64 inverse(i64 a,i64 m){
    i64 x=1,y=0,b=m;
    while(b){i64 q=a/b,r=a-q*b,z=x-q*y;a=b;b=r;x=y;y=z;}
    return positiveMod(x,m);
}
struct Tail {int target; i64 offset;};
Tail computeTail(i64 m,i64 h,int eps){
    const i64 w=8*h,C=h*h/4,sh=eps*h,s=positiveMod(m-3*sh/2,w);
    if(std::gcd(s,w)!=1)return {-1,0};
    const i64 prev=positiveMod(-inverse(s,w),w), rem=positiveMod(m-sh,2*h);
    const int basic=len(w,s);
    return {(eps>0?1:2)+2*len(2*h,rem)-(basic+(basic%2)),sh/2+prev*C};
}
bool isPrime(int p){for(int d=2;d*d<=p;d++)if(p%d==0)return false;return p>1;}

int main(int argc,char**argv){
    int maxp=argc>=2?std::atoi(argv[1]):97;
    std::cout<<"p,m_mod_128,p3,fixed_miss,joint_miss,newly_covered"<<std::endl;
    for(i64 p=3;p<=maxp;p+=2){
        if(!isPrime(p))continue;
        const i64 p2=p*p,p3=p*p*p,h=4*p,w=8*h,D=2*h*h*h;
        std::vector<bool> fixed(p2);
        for(i64 r=0;r<p2;++r){
            fixed[r]=r%p && 1+len(p2,r*r%p2)==2*(1+len(p,r%p));
        }
        std::vector<Tail> plus(2*p),minus(2*p);
        for(i64 z=0;z<2*p;z++){
            plus[z]=computeTail(3+16*z,h,1);
            minus[z]=computeTail(3+16*z,h,-1);
        }
        std::array<u64,8> missed{},remain{};
        for(i64 t=0;t<8*p3;t++){
            const i64 m=3+16*t;
            if(fixed[2*m%p2])continue;
            const int c=t%8;
            missed[c]++;
            const i64 i=t%(2*p);
            auto pass=[&](Tail a){return a.target>=0&&len(D,positiveMod(m-a.offset,D))==a.target;};
            const bool a=pass(plus[i]),b=pass(minus[i]);
            if(!a&&!b)remain[c]++;
            if(p<=23 || t%std::max<i64>(1,p3/400)==0){
                const u64 n=2*m+32*h*h*h;
                for(int eps:{1,-1}){
                    const u64 k=n/2-eps*h;
                    const bool direct=std::gcd(n,k)==1&&len(u128(n)*n,u128(k)*k)==2*len(n,k);
                    if(direct!=(eps==1?a:b)){
                        std::cerr<<"Mismatch p="<<p<<" m="<<m<<" sign="<<eps<<std::endl;return 2;
                    }
                }
            }
        }
        for(int c=0;c<8;c++){
            std::cout<<p<<','<<3+16*c<<','<<p3<<','<<missed[c]<<','<<remain[c]<<','<<(missed[c]-remain[c])<<'\n';
        }
        std::cout.flush();
    }
}
