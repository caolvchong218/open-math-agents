// Fixed-cardinality search for Erdos 307 with a larger reference set.
// C++17, no external libraries. All pruning decisions use integers.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using W=int64_t;
constexpr W scale=10000000000LL;
W weight(int p){return (scale+p-1)/p;}
struct Item {U sign,ignore; W w;};
int Y,n,m,k; unsigned mask;
W slack;
U full,records,queries,matched,passed;
vector<int> primes;
vector<Item> omit,add;
U signature(int p){
    U result = (p%4==1);
    for(int j=1;j<min(m,64);j++){
        int q=primes[j], v=1, a=p%q;
        for(int h=(q-1)/2;h;h>>=1){
            if(h&1)v=(v*a)%q;
            a=(a*a)%q;
        }
        if(v==q-1) result|=U(1)<<j;
    }
    return result;
}
template<class Fn>
void subsets(const vector<Item>&list,int first,int left,Item x,W ceiling,Fn& fn){
    if(left==0){if(x.w<=ceiling)fn(x);return;}
    for(int j=first;j+left<=int(list.size());j++){
        const Item &a=list[j];
        if(x.w+left*a.w>ceiling)break;
        Item y={x.sign^a.sign,x.ignore|a.ignore,x.w+a.w};
        if(left==1)fn(y);
        else subsets(list,j+1,left-1,y,ceiling,fn);
    }
}
W cheapest(const vector<Item>&l,int size){
    if(size>int(l.size()))return 100*scale;
    W s=0;for(int j=0;j<size;j++)s+=l[j].w;
    return s;
}
bool search(int h){
    int g=h+m-n;
    W low=cheapest(omit,g), high=cheapest(add,h);
    if(low+high>slack)return false;
    vector<Item> data;
    auto save=[&](Item x){data.push_back(x);};
    subsets(omit,0,g,{0,0,0},slack-high,save);
    records+=data.size();
    assert(data.size()<2000000000u);
    sort(data.begin(),data.end(),[](const Item& a,const Item& b){
        U x=a.sign&mask,y=b.sign&mask;
        return x<y || (x==y && a.w<b.w);
    });
    vector<W> cap(mask+1,-1);
    vector<int> start(mask+1,-1);
    for(int i=int(data.size())-1;i>=0;i--){
        unsigned key=unsigned(data[i].sign)&mask;
        assert(!(data[i].ignore&mask));
        cap[key]=slack-data[i].w;
        start[key]=i;
    }
    auto check=[&](Item a){
        queries++;
        U target=full^a.sign;
        unsigned key=unsigned(target)&mask;
        if(cap[key]<a.w)return;
        for(int j=start[key];j<int(data.size());j++){
            const Item &b=data[j];
            if((b.sign&mask)!=key||a.w+b.w>slack)break;
            matched++;
            if(!((target^b.sign)&~b.ignore))passed++;
        }
    };
    subsets(add,0,h,{0,0,0},slack-low,check);
    return true;
}
int main(int argc,char**argv){
    if(argc!=2&&argc!=6){
        cerr<<"usage: Sieve62 Y [size reference_size threshold_scaled hashbits]\n";
        return 1;
    }
    Y=atoi(argv[1]);
    n=argc==6?atoi(argv[2]):62;m=argc==6?atoi(argv[3]):65;
    W threshold=argc==6?atoll(argv[4]):2*scale;
    k=argc==6?atoi(argv[5]):18;
    if(n<2||m<n||m>70||k<0||k>22||threshold<1||threshold>2*scale||Y<3||Y>10000)return 1;
    auto clock=chrono::steady_clock::now();
    for(int p=2;p<=Y;p++){
        bool good=true;
        for(int j=2;j*j<=p;j++)if(p%j==0){good=false;break;}
        if(good)primes.push_back(p);
    }
    if(int(primes.size())<max(n+1,m))return 1;
    W best=0;for(int j=0;j<n+1;j++)best+=weight(primes[j]);
    if(threshold==2*scale&&best-weight(2)>=threshold)return 2;
    // Toy tests are explicitly restricted to sets containing 2.
    int mandatory=1;
    while(mandatory<n&&best-weight(primes[mandatory])<threshold)mandatory++;
    k=min(k,mandatory);mask=(1u<<k)-1;
    W base=weight(primes[m-1]);
    slack=-threshold-(m-n)*base;
    for(int i=0;i<m;i++){slack+=weight(primes[i]);full^=signature(primes[i]);}
    for(int i=m-1;i>=mandatory;i--)
        omit.push_back({signature(primes[i]), i<64?U(1)<<i:0, weight(primes[i])-base});
    for(int i=m;i<int(primes.size());i++)
        add.push_back({signature(primes[i]),0,base-weight(primes[i])});
    cout<<"Y="<<Y<<" n="<<n<<" m="<<m<<" k="<<k<<" mandatory="<<mandatory
        <<" slack="<<slack<<" threshold="<<threshold<<endl;
    for(int h=0;h<n;h++){
        if(!search(h))break;
        cout<<"h="<<h<<" records="<<records<<" queries="<<queries
            <<" matched="<<matched<<" survivors="<<passed
            <<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-clock).count()<<endl;
    }
    cout<<"total="<<passed<<endl;
}
