// A402167. State: sums set s (bits 0..c), parts decided in increasing order; once parts<=p decided, sums<=p are final.
#include <bits/stdc++.h>
#include <atomic>
#include <thread>
#include <mutex>
using namespace std;
typedef bitset<256> B; typedef unsigned long long u64;
struct Bs{ u64 w[16]; };
static inline Bs shl(const Bs&a,int k){Bs r;int q=k>>6,b=k&63;for(int i=15;i>=0;i--){u64 v=0;if(i-q>=0){v=a.w[i-q]<<b;if(b&&i-q-1>=0)v|=a.w[i-q-1]>>(64-b);}r.w[i]=v;}return r;}
#define OP(o) static inline Bs operator o(const Bs&a,const Bs&b){Bs r;for(int i=0;i<16;i++)r.w[i]=a.w[i] o b.w[i];return r;}
OP(|) OP(&) OP(^)
static inline bool anyb(const Bs&a){u64 r=0;for(int i=0;i<16;i++)r|=a.w[i];return r;}
static inline bool tst(const Bs&a,int i){return a.w[i>>6]>>(i&63)&1;}
static inline void st(Bs&a,int i){a.w[i>>6]|=1ull<<(i&63);}
static inline bool eq(const Bs&a,const Bs&b){return !anyb(a^b);}
struct K{Bs s;int p;bool operator==(const K&o)const{return p==o.p&&eq(s,o.s);}};
struct H{size_t operator()(const K&k)const{u64 h=k.p;for(int i=0;i<16;i++){h^=k.s.w[i];h*=0x9E3779B97F4A7C15ull;h^=h>>29;}return h;}};
struct Solver{
  Bs need,bad,full;int mx;struct K2{Bs s,f;bool operator==(const K2&o)const{return eq(s,o.s)&&eq(f,o.f);}};
  struct H2{size_t operator()(const K2&k)const{u64 h=7;for(int i=0;i<16;i++){h^=k.s.w[i];h*=0x9E3779B97F4A7C15ull;h^=h>>29;h^=k.f.w[i];h*=0xD6E8FEB86659FD93ull;h^=h>>32;}return h;}};
  unordered_set<K2,H2> seen;vector<int> parts;u64 nodes=0,start=0,cap=~0ull;bool capped=false;mt19937 rng{1};int mode=0;
  bool go(Bs s,Bs forb){ // forb: part values that may not be added any more
    Bs m=need;for(int i=0;i<16;i++)m.w[i]&=~s.w[i];
    if(!anyb(m))return true;
    if(capped)return false;
    if(nodes-start>cap){capped=true;return false;}
    Bs u=s,al{};
    for(int e=1;e<=mx;e++){if(tst(forb,e))continue;Bs t=(s|shl(s,e))&full;
      if(anyb(t&bad)||eq(t,s)){st(forb,e);continue;}
      st(al,e);for(int k=e;k<=mx;k<<=1)u=u|shl(u,k);}
    for(int i=0;i<16;i++)if(m.w[i]&~u.w[i])return false;
    if(!seen.insert({s,forb}).second)return false;
    nodes++;
    int br=0,bc=1<<30;
    for(int r=1;r<=mx;r++)if(tst(m,r)){int n=0;for(int e=1;e<=r&&n<bc;e++)if(tst(al,e)&&tst(u,r-e))n++;if(n<bc){bc=n;br=r;}}
    int ev[1100],k=0;for(int e=br;e>=1;e--)if(tst(al,e)&&tst(u,br-e))ev[k++]=e;
    if(mode==1)reverse(ev,ev+k);else if(mode==2)shuffle(ev,ev+k,rng);
    for(int i=0;i<k;i++){int e=ev[i];parts.push_back(e);if(go((s|shl(s,e))&full,forb))return true;parts.pop_back();if(capped)return false;st(forb,e);}
    return false;
  }
  bool solve(const vector<int>&A,u64 S,int c,u64 cp=~0ull,int md=0){ // if capped is set, "false" means undecided
    need=bad=full=Bs{};mx=0;for(size_t i=0;i<A.size();i++)if(S>>i&1){st(need,A[i]);mx=A[i];}else st(bad,A[i]);
    st(bad,c);for(int i=0;i<=c;i++)st(full,i);seen.clear();parts.clear();capped=false;cap=cp;mode=md;start=nodes;Bs s{};s.w[0]=1;return go(s,Bs{});
  }
};
int main(int ac,char**av){
  int N=atoi(av[1]),T=atoi(av[2]);vector<int>A;
  vector<Bs> W(1);W[0]=Bs{};W[0].w[0]=1; vector<vector<unsigned short>> P(1);
  vector<u64> killers; FILE*lg=fopen("log2.txt","w");
  if(ac>5){ // resume: A list, witness file
    stringstream a(av[4]);string t;while(getline(a,t,','))A.push_back(stoi(t));
    W.clear();P.clear();ifstream f(av[5]);while(getline(f,t)){stringstream l(t);int x;Bs s{};s.w[0]=1;vector<unsigned short>v;while(l>>x){s=s|shl(s,x);v.push_back(x);}W.push_back(s);P.push_back(v);}
    if(W.size()!=1ull<<A.size()){puts("bad resume");return 1;}
    for(u64 S=0;S<W.size();S++)for(size_t i=0;i<A.size();i++)if(tst(W[S],A[i])!=(S>>i&1)){puts("bad witness");return 1;}
    puts("resumed");fflush(stdout);
  }
  while((int)A.size()<N){int c=A.empty()?1:A.back()+1;
    for(;;c++){auto t0=chrono::steady_clock::now();if(c>1000){puts("overflow");return 0;}
      int n=A.size();u64 kill=~0ull;Solver q;vector<u64> kk=killers;
      // kill index refers to forbidden elements relative to full A: store S directly
      for(size_t i=0;i<kk.size();i++){u64 S=kk[i];if(!tst(W[S],c))continue;
        if(!q.solve(A,S,c)){kill=S;killers.erase(killers.begin()+i);killers.insert(killers.begin(),S);break;}}
      u64 cnt=0,nodes=0;atomic<bool> stop{kill!=~0ull};mutex mu;
      vector<u64> todo;if(!stop)for(u64 S=0;S<1ull<<n;S++)if(tst(W[S],c))todo.push_back(S);
      cnt=todo.size();int round=0;u64 cp=300;
      while(!stop&&!todo.empty()){
        vector<u64> hard;atomic<u64> nx{0};
        auto wk=[&](int id){Solver z;z.rng.seed(round*100+id);while(!stop){u64 i=nx+=16;i-=16;if(i>=todo.size())break;
          for(u64 j=i;j<min<u64>(i+16,todo.size())&&!stop;j++){u64 S=todo[j];
            bool ok=z.solve(A,S,c,cp,round==0?0:round==1?1:2);
            if(ok){Bs s{};s.w[0]=1;vector<unsigned short>v;for(int p:z.parts){s=s|shl(s,p);v.push_back(p);}W[S]=s;P[S]=v;}
            else{lock_guard<mutex>g(mu);if(z.capped)hard.push_back(S);else{kill=S;stop=true;killers.insert(killers.begin(),S);}}}}
          lock_guard<mutex>g(mu);nodes+=z.nodes;};
        vector<thread>th;for(int i=0;i<T;i++)th.emplace_back(wk,i);for(auto&x:th)x.join();
        double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        fprintf(lg,"# c=%d round=%d cap=%llu todo=%zu hard=%zu t=%.1f\n",c,round,cp,todo.size(),hard.size(),dt);fflush(lg);
        todo=hard;round++;cp=cp*3;}
      if(killers.size()>5000)killers.resize(5000);
      double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
      if(kill!=~0ull){fprintf(lg,"reject n=%d c=%d S=",n+1,c);for(int i=0;i<n;i++)if(kill>>i&1)fprintf(lg,"%d,",A[i]);fprintf(lg," t=%.2f\n",dt);fflush(lg);continue;}
      u64 m=1ull<<n;W.resize(2*m);P.resize(2*m);
      for(u64 S=0;S<m;S++){W[S|m]=W[S]|shl(W[S],c);P[S|m]=P[S];P[S|m].push_back(c);}
      A.push_back(c);printf("a(%d)=%d  t=%.2f solved=%llu nodes=%llu\n",n+1,c,dt,(u64)cnt,(u64)nodes);fflush(stdout);
      if(ac>3){FILE*f=fopen(av[3],"w");for(u64 S=0;S<2*m;S++){for(int x:P[S])fprintf(f,"%d ",x);fputc('\n',f);}fclose(f);}
      break;}
  }
}
