#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using U=unsigned __int128;
U mask;
long long nodes,counts[10001];
int tail[10001],sz;
int chosen[10001];
int p,q,best,mx;
void dfs(U w,int depth,int score){
    if(++nodes>3000000000LL ||depth>10000){
        cout<<"limit "<<nodes<<" depth "<<mx<<" score "<<best<<endl;for(int i=0;i<10000;i+=100){long long s=0;for(int j=i;j<i+100;j++)s+=counts[j];cout<<i<<" "<<s<<endl;}exit(2);
    }
    best=max(best,score);mx=max(mx,depth);counts[depth]++;
    U h=w&mask;
    if(!(h&(h-1))){
        int c=int(h!=0);
        for(int i=0;i<sz&&tail[i]<=depth&&c<2;i++)c+=chosen[depth-tail[i]];
        if(c<2){
            chosen[depth]=1;
            dfs(2*w+1,depth+1,score+p-q);
        }
    }
    chosen[depth]=0;
    if(score>q)dfs(2*w,depth+1,score-q);
}
int main(int argc,char**argv){
    if(argc!=4)return 1;int K=atoi(argv[1]);p=atoi(argv[2]);q=atoi(argv[3]);if(K>10000||K<2||q>=p||q<1||p>10000)return 1;
    bool u[10001]={};u[1]=u[2]=1;
    for(int j=3;j<=K;j++){int c=0;for(int x=1;2*x<j;x++)c+=u[x]&&u[j-x];u[j]=c==1;}
    for(int j=1;j<=K;j++)if(u[j]){if(j<=128)mask|=U(1)<<(j-1);else tail[sz++]=j;}
    dfs(0,0,0);
    cout<<"K="<<K<<" target "<<q<<"/"<<p<<" nodes="<<nodes<<" depth="<<mx<<" score="<<best<<endl;
}

