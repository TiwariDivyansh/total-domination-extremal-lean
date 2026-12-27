// Independently enumerate labelled graphs with no triangle or four-cycle via vertex extension.
// Every such graph has exactly one generation history in the fixed label order.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
constexpr int N=9; int a[N];
long long generated[N+1]={}, connected[N+1]={}, s1cases[N+1]={}, failures=0;
int pop(int x){return __builtin_popcount((unsigned)x);}
int tz(int x){return __builtin_ctz((unsigned)x);}
vector<int> bfs(int n,int root){vector<int>d(n,-1);d[root]=0;int f=1<<root,seen=f,l=0;while(f){int q=0;while(f){int v=tz(f); f&=f-1;q|=a[v];}q&=~seen; f=q;seen|=f;++l;while(q){int v=tz(q);q&=q-1;d[v]=l;}}return d;}
void check(int n){++generated[n]; if(n<2)return;auto d=bfs(n,0);if(*min_element(d.begin(),d.end())<0)return;++connected[n];
 int t=n+1; for(int S=1;S<(1<<n);++S){int c=pop(S);if(c>=t)continue;int ok=1;for(int i=0;i<n;i++)if(!(a[i]&S)){ok=0;break;}if(ok)t=c;}
 int delta=n;for(int i=0;i<n;++i)delta=min(delta,pop(a[i]));int root=0,best=-1;
 for(int i=0;i<n;i++)if(pop(a[i])==delta){auto v=bfs(n,i);int z=0;for(auto x:v)z+=x;if(z>best){best=z;root=i;d=v;}}
 int e=*max_element(d.begin(),d.end());assert(e+1<=2*t);if(2*t-e-1!=2 || e<3)return;
 // Check classification consequences for a graph with no leaf other than the selected root.
 for(int i=0;i<n;i++)if(i!=root&&pop(a[i])==1)return;
 ++s1cases[n]; int k=n-e-1,D=n*e-best-e*(e+1)/2;
 // For odd k: either D >= k-1, or e == 3 mod 4 and 2D >= k+5.
 // For even k: either D >= (k-2)/2, or e == 3 mod 4 and D >= 1.
 bool ok=k%2 ? (D>=k-1 || (e%4==3&&2*D>=k+5)) : (2*D>=k-2 || (e%4==3&&D>=1));
 if(!ok){++failures;cerr<<"failure n="<<n<<" e="<<e<<" k="<<k<<" D="<<D<<"\n";for(int i=0;i<n;i++)cerr<<a[i]<<" ";cerr<<"\n"; exit(1);}
}
void gen(int n,int limit){if(n>0)check(n);if(n==limit)return;int forbidden[N]={};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&((a[i]>>j&1)||(a[i]&a[j])))forbidden[i]|=1<<j;
 for(int S=0;S<(1<<n);++S){bool valid=true;int q=S;while(q){int i=tz(q);q&=q-1;if(forbidden[i]&q){valid=false;break;}}if(!valid)continue;a[n]=S;for(int j=0;j<n;j++)if(S>>j&1)a[j]|=1<<n;gen(n+1,limit);for(int j=0;j<n;j++)a[j]&=~(1<<n);a[n]=0;}}
int main(int argc,char**argv){int limit=argc>1?atoi(argv[1]):8;assert(limit<=N);gen(0,limit);cout<<"order,generated,connected,leaf_free_s1_cases\n";for(int n=2;n<=limit;n++)cout<<n<<","<<generated[n]<<","<<connected[n]<<","<<s1cases[n]<<"\n";cout<<"failures,"<<failures<<"\n";}
