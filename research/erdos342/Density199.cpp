// Upper Banach density of the classical Ulam sequence. C++17.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
vector<int> prefix;
int u[7213],word[3610],best,longest;
uint64_t nodes;
void visit(int l,int x){
    if(l>3606 || x>846){cerr<<"certificate failure\n";exit(1);}
    nodes++;
    best=max(best,x);
    longest=max(longest,l);
    // Append zero if the score stays strictly positive.
    if(x>48){
        word[l]=0;
        visit(l+1,x-48);
    }
    // Append one if at most one earlier one has a prefix distance.
    int c=0;
    for(int d:prefix){
        if(d>l) break;
        c+=word[l-d];
        if(c>1)return;
    }
    word[l]=1;
    visit(l+1,x+151);
}
int main(){
    int score=0,minscore=0,early=0,at18=0;
    for(int j=1;j<=7212;j++){
        int c=0;
        for(int d=1;2*d<j;d++)c+=u[d]*u[j-d];
        u[j]=(j<=2 || c==1);
        if(j<=3606 && u[j])prefix.push_back(j);
        score+=199*u[j]-48;
        minscore=min(minscore,score);
        early=max(early,score-minscore);
        if(j==18)at18=score;
    }
    if(score!=minscore || early!=1126 || at18!=1126)return 2;
    visit(0,0);
    cout<<nodes<<' '<<longest<<' '<<best<<' '<<early<<endl;
    if(nodes!=2310461545ULL || longest!=3606 || best!=846)return 3;
}

