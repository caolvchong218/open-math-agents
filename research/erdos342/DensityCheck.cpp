// Upper Banach density of the classical Ulam sequence. C++17.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
vector<int> prefix;
int u[5005],word[2900],best,longest;
uint64_t nodes;
void visit(int l,int x){
    if(l>2895 || x>123){cerr<<"certificate failure\n";exit(1);}
    nodes++;
    best=max(best,x);
    longest=max(longest,l);
    // Append zero if the score stays strictly positive.
    if(x>7){
        word[l]=0;
        visit(l+1,x-7);
    }
    // Append one if at most one earlier one has a prefix distance.
    int c=0;
    for(int d:prefix){
        if(d>l) break;
        c+=word[l-d];
        if(c>1)return;
    }
    word[l]=1;
    visit(l+1,x+22);
}
int main(){
    int score=0,minscore=0,early=0,at18=0;
    for(int j=1;j<=5004;j++){
        int c=0;
        for(int d=1;2*d<j;d++)c+=u[d]*u[j-d];
        u[j]=(j<=2 || c==1);
        if(j<=2500 && u[j])prefix.push_back(j);
        score+=29*u[j]-7;
        minscore=min(minscore,score);
        early=max(early,score-minscore);
        if(j==18)at18=score;
    }
    if(score!=minscore || early!=164 || at18!=164)return 2;
    visit(0,0);
    cout<<nodes<<' '<<longest<<' '<<best<<' '<<early<<endl;
    if(nodes!=169516251 || longest!=2895 || best!=123)return 3;
}
