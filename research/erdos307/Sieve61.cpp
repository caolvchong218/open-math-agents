// Erdős 307, search for viable 61-prime unions up to a fixed cutoff.
// Finite integer overestimate of reciprocal mass and Legendre tests
// on selected primes from the initial reference set only.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
using W = int64_t;
constexpr W scale=10000000000LL;
W weight(int p){return (scale+p-1)/p;}
struct Item{ W cost; U signature, ignore; };
Item join(Item a,Item b){
    return {a.cost+b.cost,a.signature^b.signature,a.ignore|b.ignore};
}
const Item zero={0,0,0};
int m,split,Y,K;
W threshold,slack,base,reserve;
vector<int> primes;
vector<Item> omit,add,big;
U reference=0;
U queries[3]={},hits[3]={},passed[3]={},records[3]={};
int nonresidue(int q,int p){
    q%=p;
    int v=1;
    for(int a=(p-1)/2;a;a>>=1){
        if(a&1)v=v*q%p;
        q=q*q%p;
    }
    return v==p-1;
}
U sign_for(int q){
    U t=(q%4==1);
    for(int j=1;j<m;j++)
        if(nonresidue(q,primes[j]))t|=U(1)<<j;
    return t;
}
// Enumerate subsets of h costs in increasing order. Each cost not yet
// chosen must be at least the present one, so failed tests end the loop.
template<class Fn>
void enumerate(const vector<Item> &list, int next,int h,Item sofar,W budget,Fn& fn){
    if(h==0){ if(sofar.cost<=budget)fn(sofar);return; }
    for(int j=next;j+h<=int(list.size());j++){
        if(sofar.cost+list[j].cost*h>budget)break;
        enumerate(list,j+1,h-1,join(sofar,list[j]),budget,fn);
    }
}
W mincost(const vector<Item> &list,int h){
    if(h>int(list.size()))return scale*100;
    W w=0;for(int j=0;j<h;j++)w+=list[j].cost;
    return w;
}
// Fixed hash coordinates represent selected reference rows common to
// every mass-feasible support. No other bits are assumed mandatory.
struct Table {
    unsigned mask;
    vector<int> head, next;
    vector<Item> data;
    Table():mask((1u<<K)-1),head(1u<<K,-1){}
    void insert(Item a,int kind){
        unsigned key=unsigned(a.signature)&mask;
        assert(!(a.ignore&mask) && data.size()<2000000000u);
        next.push_back(head[key]);head[key]=int(data.size());data.push_back(a);
        records[kind]++;
    }
    void check(Item b,int kind)const{
        queries[kind]++;
        assert(!(b.ignore&mask));
        U desired=reference^b.signature;
        unsigned key=unsigned(desired)&mask;
        for(int i=head[key];i>=0;i=next[i]){
            hits[kind]++;
            const Item &a=data[i];
            if (a.cost+b.cost<=slack &&
                !((a.signature^desired)&~(a.ignore|b.ignore))){
                if(++passed[kind]<=10)
                    cout<<"match kind="<<kind<<" a="<<a.cost<<','<<a.signature<<','<<a.ignore
                        <<" b="<<b.cost<<','<<b.signature<<','<<b.ignore<<endl;
            }
        }
    }
};
void no_big(){
    for(int h=0;h<m;h++){
        W o=mincost(omit,h), a=mincost(add,h);
        if(o+a>slack)break;
        Table t;
        auto insert=[&](Item x){t.insert(x,0);};
        enumerate(omit,0,h,zero,slack-a,insert);
        auto query=[&](Item x){t.check(x,0);};
        enumerate(add,0,h,zero,slack-o,query);
    }
}
template<class Fn>
void every_core(int count,Fn& fn){
    W bound=slack-count*reserve;
    for(int h=count;h<m;h++){
        W o=mincost(omit,h), a=mincost(add,h-count);
        if(o+a>bound)break;
        auto fill=[&](Item x){enumerate(add,0,h-count,x,bound,fn);};
        enumerate(omit,0,h,zero,bound-a,fill);
    }
}
void one_big(){
    Table t;
    for(Item x:big)t.insert(x,1);
    auto query=[&](Item x){t.check(x,1);};
    every_core(1,query);
}
void two_big(){
    Table t;
    auto insert=[&](Item x){t.insert(x,2);};
    every_core(2,insert);
    for(size_t j=0;j<big.size();j++)
        for(size_t i=0;i<j;i++)t.check(join(big[i],big[j]),2);
}
// Optional transposed two-tail search. Instead of looking up a core
// for each pair of large primes, look up the larger prime for each
// combination of a core and the smaller prime.
void inverted_pairs(){
    int fixed=1;
    while(fixed<m&&weight(primes[fixed])-base>slack-2*reserve)fixed++;
    K=min(24,fixed);
    Table t;
    vector<U> occupied(((1u<<K)+63)/64,0);
    for(Item x:big){
        t.insert(x,2);
        unsigned i=unsigned(x.signature)&t.mask;
        occupied[i>>6]|=U(1)<<(i%64);
    }
    auto query=[&](Item x){
        assert(!(x.ignore&t.mask));
        U desired=reference^x.signature;
        W left=slack-x.cost;
        for(int i=0;i+1<int(big.size());i++){
            if(big[i].cost+big[i+1].cost>left)break;
            queries[2]++;
            U target=desired^big[i].signature;
            unsigned key=unsigned(target)&t.mask;
            if(!((occupied[key>>6]>>(key%64))&1))continue;
            // The table inserts all big primes in vector order.
            // Its chains therefore visit indices in decreasing order.
            for(int j=t.head[key];j>i;j=t.next[j]){
                hits[2]++;
                if(big[i].cost+big[j].cost<=left &&
                    !((big[j].signature^target)&~x.ignore)){
                    if(++passed[2]<=10)
                        cout<<"match kind=2 x="<<x.cost<<','<<x.signature<<','<<x.ignore
                            <<" tails="<<primes[m+add.size()+i]<<','<<primes[m+add.size()+j]<<endl;
                }
            }
        }
    };
    cout<<"inverted bits="<<K<<endl;
    every_core(2,query);
}

int main(int argc,char**argv){
    if(argc!=2&&argc!=5&&argc!=6){
        cerr<<"usage: Sieve61 Y [m split minmass_scaled [hashbits]]\n";return 1;
    }
    Y=atoi(argv[1]);m=argc>=5?atoi(argv[2]):61;
    split=argc>=5?atoi(argv[3]):2500;
    threshold=argc>=5?atoll(argv[4]):2*scale;
    int maxK=argc==6?atoi(argv[5]):21;
    if(Y<3||Y>10000000||m<3||m>61||split<3||threshold<1||
        threshold>2*scale||maxK<0||maxK>24)return 1;
    auto start=chrono::steady_clock::now();
    vector<bool> composite(Y+1);
    for(int p=2;p<=Y;p++)if(!composite[p]){
        primes.push_back(p);
        if(p<=Y/p)
            for(int j=p*p;j<=Y;j+=p)composite[j]=true;
    }
    if(int(primes.size())<m||primes[m-1]>=split)return 1;
    base=weight(primes[m-1]);slack=-threshold;
    for(int j=0;j<m;j++){
        slack+=weight(primes[j]);
        reference^=sign_for(primes[j]);
    }
    reserve=base-weight(split);
    if(threshold==2*scale){
        // Force 2 and make three large primes impossible.
        if(weight(2)-base<=slack||3*reserve+weight(primes[m-2])+weight(primes[m-3])-2*base<=slack)return 2;
    }
    // Relaxed regression runs count only unions with 2 and at most
    // two large primes, even when not forced by the lower threshold.
    int mandatory=1;
    while(mandatory<m&&weight(primes[mandatory])-base>slack)mandatory++;
    K=min(maxK,mandatory);
    for(int j=m-1;j>=mandatory;j--)
        omit.push_back({weight(primes[j])-base,sign_for(primes[j]),U(1)<<j});
    for(int j=m;j<int(primes.size());j++){
        int q=primes[j];
        (q<split?add:big).push_back({base-weight(q),sign_for(q),0});
    }
    cout<<"m="<<m<<" Y="<<Y<<" split="<<split<<" threshold="<<threshold
        <<" slack="<<slack<<" reserve="<<reserve<<" mandatory="<<mandatory
        <<" bits="<<K<<" smalladd="<<add.size()<<" large="<<big.size()<<endl;
    for(int i=0;i<=2;i++){
        if(i==0)no_big();
        if(i==1)one_big();
#ifdef INVERT_PAIRS
        if(i==2)inverted_pairs();
#else
        if(i==2)two_big();
#endif
        cout<<"large="<<i<<" records="<<records[i]<<" queries="<<queries[i]
            <<" hashmatches="<<hits[i]<<" passed="<<passed[i]
            <<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
