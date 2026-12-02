// Exact U(1,2) prefix by a modular phase filter. GCC, C++17.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U Q=U(1)<<48, mask=Q-1;
U mult=115196049354017ULL;
U phase(unsigned x){U t=(x*mult)&mask;return min(t,Q-t);}
int bucket(U v){
  int64_t x=int64_t(3*v)-int64_t(Q);
  if(!x)return 50;
  int j=64-__builtin_clzll(llabs(x));
  return x>0?50+j:50-j;
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 int N=atoi(argv[1]);
 if(N<10||N>1000000000)return 1;
 if(argc>2)mult=strtoull(argv[2],nullptr,10)&mask;
 vector<unsigned char> hit(N+1); vector<unsigned short> early(65536);vector<int> bins[100],seq;
 int first=100, lastA=0,lastB=0,lastN=0;
 for(int n=1;n<=N;n++){
   // F(a)+F(b)+F(n) <= Q whenever a+b=n, where F is distance to 0.
   int a0=0,b0=0,c=early[n%65536]>=2?2:0;
   early[n%65536]=0;
   U cut=(Q-phase(n))/2;
   int bound=bucket(cut);
   for(int j=first;j<=bound&&c<2;j++){
     for(int a:bins[j]){
       int b=n-a;
       if(!hit[b]||a==b)continue;
       U u=phase(a),v=phase(b);
       if(u>v || (u==v&&a>b))continue;
       a0=min(a,b);b0=max(a,b);
       if(++c==2)break;
     }
   }
   if(n<=20000){
      int slow=0;for(int a:seq){if(a>=n-a)break;slow+=hit[n-a];}
      if(c!=min(2,slow))return 2;
   }
   if(n<3||c==1){
      if(n>2 && !(n&1) && hit[n/2])a0=b0=n/2;
      if(a0>lastA){lastA=a0;lastB=b0;lastN=n;}
      for(int j=0;j<min(1024,int(seq.size()))&&n+seq[j]<=N;j++){assert(seq[j]<65536);early[(n+seq[j])%65536]++;}
      hit[n]=1;seq.push_back(n);
      int j=bucket(phase(n));first=min(first,j);bins[j].push_back(n);
   }
   if((n==10000000&&seq.size()!=740368)||(n==100000000&&seq.size()!=7399353)||(n==1000000000&&seq.size()!=73976842))return 3;
   if(n%10000000==0)fprintf(stderr,"checked %d\n",n);
 }
 auto ix=[&](int a){return lower_bound(seq.begin(),seq.end(),a)-seq.begin()+1;};
 printf("N %d count %zu late triple %d+%d=%d indices %lld %lld %lld\n",
 N,seq.size(),lastA,lastB,lastN,(long long)ix(lastA),(long long)ix(lastB),(long long)ix(lastN));
 int fail=0;
 for(int T=1;T<=min(10000000,N/2);T++){
   int c=0;for(int a=T;a<=N && c<2;a+=T)c+=hit[a];
   if(c<2&&++fail<=8)printf("first unresolved %d multiples %d\n",T,c);
   if(T==1000||T==10000||T==100000||T==1000000||T==10000000)printf("through %d unresolved %d\n",T,fail);
 }
}


