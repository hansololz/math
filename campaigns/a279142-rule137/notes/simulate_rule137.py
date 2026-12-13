code=137;T=80;R=T+3;N=2*R+1
g=[[0]*N for _ in range(N)];g[R][R]=1;bg=0;H=[g]
for t in range(T):
    ng=[[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            v=lambda a,b: g[a][b] if 0<=a<N and 0<=b<N else bg
            s=v(i+1,j)+v(i-1,j)+v(i,j+1)+v(i,j-1)
            ng[i][j]=(code>>(g[i][j]+2*s))&1
    bg=(code>>(9*bg))&1;g=ng;H.append(g)
ax=lambda t,x:H[t][R+x][R]
# test: front shift: ax(t+p, x+p) == ax(t,x) for x in [x0, t]
for p in (6,12):
  for x0 in range(0,20):
    ok=all(ax(t+p,x+p)==ax(t,x) for t in range(14,T-p+1) for x in range(x0,t+1))
    if ok: print('front shift p',p,'holds for x>=',x0);break
# center: ax(t+6,x)==ax(t,x)
for p in (6,12):
  bad=[(t,x) for t in range(13,T-p+1) for x in range(0,t+1) if ax(t+p,x)!=ax(t,x)]
  print('center p',p,'first failures x',sorted(set(x for t,x in bad))[:10])
# combined: piecewise: ax(t+6,x)=ax(t,x) for x<=t-?; test lag d = t - x
for d0 in range(0,20):
  ok=all(ax(t+6,x)==ax(t,x) for t in range(13,T-5) for x in range(0,t+1) if t-x>=d0)
  if ok: print('center period 6 holds when t-x >=',d0);break
for m in (2,4,6,12):
  ok=all(ax(t,x)==ax(t+m,x+m) for t in range(4,T-m+1) for x in range(0,t+1) if t-x<10)
  print('front: depends on (t-x, t mod',m,')',ok)
# full 2D check: period 6 behind front in 2D (L1 / Linf distance?)
def c(t,i,j): return H[t][R+i][R+j]
for d0 in range(0,20):
  ok=all(c(t+6,i,j)==c(t,i,j) for t in range(13,T-5) for i in range(-t,t+1) for j in range(-t,t+1) if t-abs(i)-abs(j)>=d0)
  if ok: print('2D period-6 for L1 depth >=',d0);break
else: print('no L1 depth')
for d0 in range(0,20):
  ok=all(c(t+6,i,j)==c(t,i,j) for t in range(13,T-5) for i in range(-t,t+1) for j in range(-t,t+1) if t-max(abs(i),abs(j))>=d0)
  if ok: print('2D period-6 for Linf depth >=',d0);break
else: print('no Linf depth')
