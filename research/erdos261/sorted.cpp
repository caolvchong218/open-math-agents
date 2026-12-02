#include <iostream>
#include <vector>
#include <unordered_set>
#include <algorithm>
#include <cstdlib>
#include <cstdint>
using namespace std;
// Coalesce equal greedy residuals. The proof for n=1 is the one for n=2.
int main(int argc,char **argv){
  if(argc!=3)return 2;
  long long N=atoll(argv[1]), cap=atoll(argv[2]);
  if(N<2 || cap<N || cap>100000000000LL || N>100000000)return 2;
  vector<int> r;

  int peak=0;
  uint64_t work=0;
  for(int m=2;m<=min(1000000000LL,cap);m++){
    work+=r.size();
    for(auto &x:r) x+=x-m*(x>=((m+1)/2));
    if(m<=N) r.push_back(m);
    // At multiples of 2048 discard duplicates and zeros (0 is absorbing).
    if(m%2048==0 || m==min(1000000000LL,cap)){
      std::sort(r.begin(),r.end());
      r.erase(unique(r.begin(),r.end()),r.end());
      if(!r.empty() && r[0]==0) r.erase(r.begin());
      int j=r.size();
      peak=max(peak,j);
      if(m>=N && j==0){ cout<<"PASS N="<<N<<" bound="<<m<<" updates="<<work<<" peak_checkpoint="<<peak<<endl;return 0; }
      if((m&(m-1))==0) cerr<<"m="<<m<<" states="<<j<<endl;
    }
  }
  // Finish any remaining trajectories individually with 64-bit integers.
  long long high=1000000000, missing=0;
  for(long long y:r) {
    long long x=y, m=1000000000;
    cerr<<"Tail from "<<y<<endl;
    while(m<cap && x){++m; x+=x-m*(x>=((m+1)/2));}
    cerr<<"Last m="<<m<<", residual="<<x<<endl;
    if(x) ++missing;
    high=max(high,m);
  }
  if(!missing){cout<<"PASS N="<<N<<" bound="<<high<<" prefix_updates="<<work<<" peak_checkpoint="<<peak<<endl;return 0;}
  cout<<"INCOMPLETE states="<<missing<<endl;return 1;
}


