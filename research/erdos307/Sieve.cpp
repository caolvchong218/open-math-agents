// Erdős 307. Exhaustive search with exact necessary tests.
// GCC, C++17. No threads, libraries, or external data files.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;
using bits=unsigned __int128;
using U=uint64_t;
const int SCALE=100000000;
int N,K,M,cut,dpstart;
int primes[127],weight[127];  // prime index 0 represents 2
bits A[127], basis[127],extra;
unsigned col[127]; vector<int> table;
U visits=0,pruned=0,leaves=0,candidates=0;
bits bit(int i){return bits(1)<<i;}
int parity(bits x){return __builtin_parityll(U(x)^U(x>>64));}
int top(bits x){return U(x>>64)? 127-__builtin_clzll(U(x>>64)) :63-__builtin_clzll(U(x));}
int legendre(int a,int p){
    // Euler's criterion (here p < 800).
    int r=1;
    for(int h=(p-1)/2;h;h>>=1){
        if(h&1) r=(r*a)%p;
        a=(a*a)%p;
    }
    return (r==p-1);
}
// All equations are homogeneous on x, the vector of selected primes.
// Highest-index pivots. Coordinates <i are already assigned in prefix.
// Insert the new equation, or verify it on the prefix if redundant.
int put(bits row,int i,bits prefix){
    while(row>>i){
        int j=top(row);
        if(!basis[j]) {basis[j]=row;return j;}
        row^=basis[j];
    }
    return parity(row&prefix)?-2:-1;
}
void init_table(){
    if(!K)return;
    const unsigned size=1u<<K;
    table.assign(size,300000000); table[0]=0;
    for(int j=N-1;j>=dpstart;--j){
        unsigned c=col[j];
        for(unsigned a=0;a<size;a++){
            unsigned b=a^c;
            // Each pair is updated only once. Updating from an already
            // lowered value never helps the second coordinate.
            if(a<b){
                table[a]=min(table[a],table[b]+weight[j]);
                table[b]=min(table[b],table[a]+weight[j]);
            }
        }
    }
}
// syndrome = low rows evaluated with every unassigned prime included.
// Omit more primes to achieve zero in each required coordinate.
// The table also permits re-omitting already assigned tail primes,
// a relaxation which only lowers its minimum cost.
bool feasible(unsigned syndrome,unsigned ignore,int budget){
    unsigned t=ignore;
    do{
        if(table[syndrome^t]<=budget)return true;
        if(t==0)break;
        t=(t-1)&ignore;
    }while(true);
    return false;
}
void dfs(int i,bits prefix,int budget,unsigned syndrome,unsigned ignore,int freevars){
    visits++;
    if(K && i>=dpstart && budget < cut && !feasible(syndrome,ignore,budget)){
        pruned++;return;
    }
    if(freevars==0){
        leaves++;
        for(int j=i;j<N;j++){
            assert(basis[j]);
            if(parity(basis[j]&prefix))prefix|=bit(j);
            else if((budget-=weight[j])<0)return;
        }
        for(int j=i;j<N;j++)
            if((prefix&bit(j))&&parity(A[j]&prefix))return;
        candidates++;
        if(candidates<4){
            cout<<"candidate ";for(int j=0;j<N;j++)if(prefix&bit(j))cout<<primes[j]<<" ";cout<<endl;
        }
        return;
    }
    int val=basis[i]?parity(basis[i]&prefix):-1;
    int remaining=freevars-int(val==-1);
    if(val!=0){
        bits here=prefix|bit(i);
        int p=put(A[i],i+1,here);
        if(p>=-1){
            dfs(i+1,here,budget,syndrome,ignore,remaining-int(p>=0));
            if(p>=0)basis[p]=0;
        }
    }
    if(i!=0&&val!=1&&budget>=weight[i]){
        unsigned mask=ignore;
        if(i<K)mask|=1u<<i;
        dfs(i+1,prefix,budget-weight[i],syndrome^col[i],mask,remaining);
    }
}
int main(int argc,char**argv){
    if(argc<2||argc>5){cerr<<"usage: Sieve maxprime [dpbits=20 [start=33 [minmass_scaled=200000000]]]\n";return 1;}
    int bound=atoi(argv[1]); if(bound<2||bound>691)return 1;
    K=argc>=3?atoi(argv[2]):20;dpstart=argc>=4?atoi(argv[3]):33;
    M=argc>=5?atoi(argv[4]):2*SCALE;
    if(K<0||K>24||dpstart<K||M<=0||M>2*SCALE)return 1;
    auto start=chrono::steady_clock::now();
    int budget=-M;
    for(int p=2;p<=bound;p++){
        bool prime=true;
        for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;
        if(!prime)continue;
        primes[N]=p;weight[N]=(SCALE+p-1)/p;budget+=weight[N];
        if(p%4==1)extra|=bit(N);
        N++;
    }
    assert(N<127);
    // The default mass bound forces 2 to be selected. For low thresholds
    // used in regression tests, restrict the search explicitly to sets with 2.
    if(M==2*SCALE&&budget>=weight[0])return 2;
    K=min(K,N);dpstart=min(dpstart,N);
    for(int i=1;i<N;i++)for(int j=0;j<N;j++)
        if(i!=j&&legendre(primes[j],primes[i]))A[i]|=bit(j);
    // Additional parity follows immediately by reducing (A+B)^2 mod 4.
    A[0]=extra;
    unsigned syndrome=0;
    for(int j=0;j<N;j++){
        for(int i=0;i<K;i++)if(A[i]&bit(j))col[j]|=1u<<i;
        syndrome^=col[j];
    }
    init_table();
    cut=K?*max_element(table.begin(),table.end()):0;
    if(budget>=0)dfs(0,0,budget,syndrome,0,N);
    cout<<"N="<<N<<" P="<<primes[N-1]<<" bits="<<K<<" start="<<dpstart<<" minmass="<<M
        <<" visits="<<visits<<" pruned="<<pruned<<" leaves="<<leaves<<" candidates="<<candidates
        <<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
