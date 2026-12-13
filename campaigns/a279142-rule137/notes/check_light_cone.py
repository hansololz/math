code=137;T=30;R=T+3;N=2*R+1
g=[[0]*N for _ in range(N)];g[R][R]=1;bg=0;H=[g];B=[0]
for t in range(T):
    ng=[[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            v=lambda a,b: g[a][b] if 0<=a<N and 0<=b<N else bg
            s=v(i+1,j)+v(i-1,j)+v(i,j+1)+v(i,j-1)
            ng[i][j]=(code>>(g[i][j]+2*s))&1
    bg=(code>>(9*bg))&1;g=ng;H.append(g);B.append(bg)
print(all(H[t][R+i][R+j]==t%2 for t in range(T+1) for i in range(-R,R+1) for j in range(-R,R+1) if abs(i)+abs(j)>t))
print('a(n) n=0..20:',[int(''.join(str(H[n][R+k][R]) for k in range(n+1))) for n in range(21)])
