/* The core's reverse reader itself, run on every closed tour from START, at every prefix.
   Second method beside a written proof: no lemma of that proof is used. The reader below is the core's
   reverse_read (bformation/reading.py): an arc between two present dots counts as drawn if each of its 25 sample
   points lies on some drawn arc (_on_arc, tolerance 1e-6); then a walk from the start dot, one unused neighbour at a
   time. The geometry (which sample lies on which arc) is computed once, in floating point, with the core's formulas;
   after that every picture is read with bit masks.
   usage: rr_all <first turn 0..5> <rule 1|0|2>   (2 = no rule, only the full picture k = 24 is read)
          rr_all -1 (geometry report)   rr_all -2 < lines of 23 turn indices (sample mode)
   prints: tours  prefixes  misreads(count != k)  order_errors  forks  full_reads(k = 24)  all_prefixes_read */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static const int TA[6]={0,0,1,1,2,2}, TS[6]={1,-1,1,-1,1,-1};
static double DOT[24][3]; static int SD[24][3], SB[24][3], nb[24][6], npos=0;
typedef struct { uint64_t w[3]; } MK;                       /* a set of directed arcs: arc id = dot*6 + turn */
static MK need[144][25]; static int nneed[144];             /* distinct sample masks of each arc */
static int aff[144][144], naff[144];                        /* arcs whose coverage can change when arc d is drawn */
static void rot(const int *v,int a,int s,int *o){ int x=v[0],y=v[1],z=v[2];
  if(a==0){o[0]=x;o[1]=-s*z;o[2]=s*y;} else if(a==1){o[0]=s*z;o[1]=y;o[2]=-s*x;} else {o[0]=-s*y;o[1]=s*x;o[2]=z;} }
static void rot_angle(const double *v,int a,double t,double *o){ double x=v[0],y=v[1],z=v[2],c=cos(t),s=sin(t);
  if(a==0){o[0]=x;o[1]=y*c-z*s;o[2]=y*s+z*c;} else if(a==1){o[0]=x*c+z*s;o[1]=y;o[2]=-x*s+z*c;} else {o[0]=x*c-y*s;o[1]=x*s+y*c;o[2]=z;} }
static double pymod(double a,double b){ double r=fmod(a,b); if(r<0) r+=b; return r; }
static int on_arc(const double *q,const double *P,int axis,int sign){ const double tol=1e-6; int i=(axis+1)%3,j=(axis+2)%3;
  if(fabs(q[axis]-P[axis])>tol) return 0;
  double r1=hypot(P[i],P[j]), r2=hypot(q[i],q[j]); if(fabs(r1-r2)>tol||r1<tol) return 0;
  double d=pymod((atan2(q[j],q[i])-atan2(P[j],P[i]))*sign,2*M_PI);
  return d<=M_PI/2+tol || d>2*M_PI-tol; }
static int find(const int *d,const int *b){ for(int i=0;i<npos;i++) if(!memcmp(SD[i],d,12)&&!memcmp(SB[i],b,12)) return i; return -1; }
static long long ntours=0,nprefix=0,nmis=0,nord=0,nfork=0,nfull=0,nallpre=0;
static int rule, fullonly=0, seqp[24], seqt[24], used[24];
static inline int hit(const MK *m,const MK *d){ return (m->w[0]&d->w[0])||(m->w[1]&d->w[1])||(m->w[2]&d->w[2]); }
static void tour(void){
  ntours++;
  MK drawn={{0,0,0}}; unsigned char cov[144]; memset(cov,0,sizeof cov);
  uint32_t present=0, adj[24]; memset(adj,0,sizeof adj);
  int allok=1, fullok=0;
  for(int k=1;k<=24;k++){
    int newdot=seqp[k-1];
    if(k>=2){ int d=seqp[k-2]*6+seqt[k-2]; drawn.w[d>>6]|=1ULL<<(d&63);
      for(int x=0;x<naff[d];x++){ int e=aff[d][x]; if(cov[e]) continue; int ok=1; for(int m=0;m<nneed[e]&&ok;m++) if(!hit(&need[e][m],&drawn)) ok=0;
        if(ok){ cov[e]=1; int P=e/6,Q=nb[P][e%6]; if((present>>P&1)&&(present>>Q&1)){ adj[P]|=1u<<Q; adj[Q]|=1u<<P; } } } }
    present|=1u<<newdot;
    for(int t=0;t<6;t++){ int Q=nb[newdot][t]; if(!(present>>Q&1)) continue;
      if(cov[newdot*6+t]){ adj[newdot]|=1u<<Q; adj[Q]|=1u<<newdot; }
      int back=-1; for(int u=0;u<6;u++) if(nb[Q][u]==newdot && TA[u]==TA[t]) back=u;
      if(cov[Q*6+back]){ adj[newdot]|=1u<<Q; adj[Q]|=1u<<newdot; } }
    if(fullonly && k<24) continue;
    /* the walk */
    int cur=0, len=1, fork=0, ordok=1; uint32_t usedm=1u;
    for(;;){ uint32_t nx=adj[cur]&~usedm; int c=__builtin_popcount(nx); if(c!=1){ fork=c>1; break; }
      cur=__builtin_ctz(nx); if(len<k && cur!=seqp[len]) ordok=0; usedm|=1u<<cur; len++; }
    nprefix++; int ok=(len==k)&&ordok&&!fork;
    if(len!=k) nmis++; if(!ordok) nord++; if(fork) nfork++;
    if(!ok) allok=0; if(k==24) fullok=ok;
  }
  nfull+=fullok; nallpre+=allok;
}
static void dfs(int depth){                                  /* seqp[0..depth-1] placed */
  int p=seqp[depth-1];
  if(depth==24){ for(int t=0;t<6;t++){ if(nb[p][t]!=0) continue; if(rule&&(TA[t]==TA[seqt[22]]||TA[t]==TA[seqt[0]])) continue; tour(); } return; }
  for(int t=0;t<6;t++){ if(rule&&depth>=2&&TA[t]==TA[seqt[depth-2]]) continue; int q=nb[p][t]; if(used[q]) continue;
    used[q]=1; seqp[depth]=q; seqt[depth-1]=t; dfs(depth+1); used[q]=0; }
}
int main(int argc,char **argv){
  int first=argc>1?atoi(argv[1]):0; rule=argc>2?atoi(argv[2]):1; if(rule==2){ rule=0; fullonly=1; }   /* 2 = no rule, read the full picture only */
  int d0[3]={0,1,0}, b0[3]={1,0,0}; memcpy(SD[0],d0,12); memcpy(SB[0],b0,12); npos=1;
  for(int i=0;i<npos;i++) for(int t=0;t<6;t++){ int d[3],b[3]; rot(SD[i],TA[t],TS[t],d); rot(SB[i],TA[t],TS[t],b); if(find(d,b)<0){ memcpy(SD[npos],d,12); memcpy(SB[npos],b,12); npos++; } }
  if(npos!=24) return 1;
  for(int i=0;i<24;i++){ for(int c=0;c<3;c++) DOT[i][c]=1.5*SD[i][c]+0.5*SB[i][c];
    for(int t=0;t<6;t++){ int d[3],b[3]; rot(SD[i],TA[t],TS[t],d); rot(SB[i],TA[t],TS[t],b); nb[i][t]=find(d,b); } }
  for(int e=0;e<144;e++){ nneed[e]=0;
    for(int j=0;j<25;j++){ double q[3]; rot_angle(DOT[e/6],TA[e%6],TS[e%6]*j/24.0*M_PI/2,q); MK m={{0,0,0}};
      for(int d=0;d<144;d++) if(on_arc(q,DOT[d/6],TA[d%6],TS[d%6])) m.w[d>>6]|=1ULL<<(d&63);
      int dup=0; for(int x=0;x<nneed[e];x++) if(!memcmp(&need[e][x],&m,sizeof m)) dup=1; if(!dup) need[e][nneed[e]++]=m; } }
  for(int d=0;d<144;d++){ naff[d]=0; for(int e=0;e<144;e++){ int in=0; for(int m=0;m<nneed[e];m++) if(need[e][m].w[d>>6]>>(d&63)&1) in=1; if(in) aff[d][naff[d]++]=e; } }
  if(first==-1){ /* geometry report */
    int hist[30]={0}; for(int e=0;e<144;e++) hist[nneed[e]]++; printf("distinct sample masks per arc:"); for(int i=0;i<30;i++) if(hist[i]) printf(" %d:%d",i,hist[i]); printf("\n"); return 0; }
  if(first==-2){ /* sample mode: lines of 23 turn indices on stdin; print the walk's count at every prefix */
    char buf[256]; while(fgets(buf,sizeof buf,stdin)){ int t[23],n=0; char *p=buf; while(n<23){ t[n++]=strtol(p,&p,10); }
      seqp[0]=0; for(int i=0;i<23;i++){ seqt[i]=t[i]; seqp[i+1]=nb[seqp[i]][t[i]]; }
      long long m0=nmis,o0=nord; (void)m0; (void)o0;
      /* rerun the reader prefix by prefix and print counts */
      MK drawn={{0,0,0}}; unsigned char cov[144]; memset(cov,0,sizeof cov); uint32_t present=0, adj[24]; memset(adj,0,sizeof adj);
      for(int k=1;k<=24;k++){ int newdot=seqp[k-1];
        if(k>=2){ int d=seqp[k-2]*6+seqt[k-2]; drawn.w[d>>6]|=1ULL<<(d&63);
          for(int x=0;x<naff[d];x++){ int e=aff[d][x]; if(cov[e]) continue; int ok=1; for(int m=0;m<nneed[e]&&ok;m++) if(!hit(&need[e][m],&drawn)) ok=0;
            if(ok){ cov[e]=1; int P=e/6,Q=nb[P][e%6]; if((present>>P&1)&&(present>>Q&1)){ adj[P]|=1u<<Q; adj[Q]|=1u<<P; } } } }
        present|=1u<<newdot;
        for(int tt=0;tt<6;tt++){ int Q=nb[newdot][tt]; if(!(present>>Q&1)) continue;
          if(cov[newdot*6+tt]){ adj[newdot]|=1u<<Q; adj[Q]|=1u<<newdot; }
          int back=-1; for(int u=0;u<6;u++) if(nb[Q][u]==newdot && TA[u]==TA[tt]) back=u;
          if(cov[Q*6+back]){ adj[newdot]|=1u<<Q; adj[Q]|=1u<<newdot; } }
        int cur=0,len=1,fork=0; uint32_t usedm=1u;
        for(;;){ uint32_t nx=adj[cur]&~usedm; int c=__builtin_popcount(nx); if(c!=1){ fork=c>1; break; } cur=__builtin_ctz(nx); usedm|=1u<<cur; len++; }
        printf("%d%s ",len,fork?"f":""); }
      printf("\n"); }
    return 0; }
  seqp[0]=0; used[0]=1; int q=nb[0][first]; used[q]=1; seqp[1]=q; seqt[0]=first; dfs(2);
  printf("%lld %lld %lld %lld %lld %lld %lld\n",ntours,nprefix,nmis,nord,nfork,nfull,nallpre);
  return 0; }
