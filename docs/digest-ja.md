# 一般化 Gog–Magog 台形の等数性

[English](digest-en.md) · [README](../README.ja.md) · [詳細証明](gog-magog-proof-ja.pdf)

## 1. 主定理（T0）

$m\ge0,\ 1\le k\le n$ とする。Gog 台形 $a_{ij}$ は $1\le i\le n,\ 1\le j\le\min(k,n+1-i)$ に正整数を持ち、Magog 台形 $b_{ij}$ は $1\le i\le k,\ 1\le j\le n+1-i$ に正整数を持つ。各比較は比較するセルが存在する場合に課す。


```math
\begin{aligned}
 \mathrm{Gog}:\quad &a_{ij}\lt a_{i,j+1},\quad a_{ij}\le a_{i+1,j}\le a_{i,j+1},\quad a_{ik}\le m+i+k-1,\\
 \mathrm{Magog}:\quad &b_{ij}\le b_{i,j+1},\quad b_{i+1,j}\le b_{ij},\quad b_{1j}\le m+j .
\end{aligned}
```


統計を


```math
\begin{aligned}
 s_G(a)&=\lvert\{i:a_{i1}=1\}\rvert,&t_G(a)&=\lvert\{i:a_{ik}=m+i+k-1\}\rvert,\\
 s_M(b)&=\lvert\{j:b_{1j}=m+j\}\rvert,&t_M(b)&=\lvert\{j:b_{kj}=1\}\rvert
\end{aligned}
```


とし、$G_m=\sum_a P^{s_G(a)}Q^{t_G(a)}$、$M_m=\sum_b P^{s_M(b)}Q^{t_M(b)}$（$n,k$ 固定）とする。


```math
\boxed{\forall m\ge0,\quad G_m(P,Q)=M_m(P,Q).}
```


## 2. 幅1（W1）と欠けた最高次の係数の復元（W3）

幅1では両集合は $1\le x_1\le\cdots\le x_n,\ x_i\le m+i$ に帰着し、二統計の順番だけが逆である。TREE は $x$ を $m+1$ 本の二分木の森 $(T_0,\ldots,T_m)$ に写し、二統計を $(L(T_0),R(T_m))$（最初の木の左端、最後の木の右端の長さ）に移す。左右反転 $\mu$ と森の逆順


```math
(T_0,\ldots,T_m)\longmapsto(\mu(T_m),\ldots,\mu(T_0))
```


は二統計を交換する対合となる。

幅2以上では $h=n-k$、$J_{ab}=[\delta^b][\eta^a]$（$P=1+\eta,Q=1+\delta$ を代入）とする。$\deg_Q G_m,\deg_Q M_m\le h+1$。W2 が


```math
J_{ab}(G_m-M_m)=0\qquad(m,a\ge0,\ 0\le b\le h)
```


を与えるので、$D_m=G_m-M_m=C_m(P)(Q-1)^{h+1}$。

ZERO の低い壁への全単射（Gog は恒等写像、Magog は全成分から1を引く）により $D_m(P,0)=D_{m-1}(P,1)=0$ ($m>0$)。$m=0$ でも各台形 $t\ge1$ より $D_0(P,0)=0$。


```math
(-1)^{h+1}C_m(P)=D_m(P,0)=0\quad\Longrightarrow\quad G_m=M_m.
```


従って、低次モーメントの一致 W2 を証明すればよい。

## 3. 二つの留数表示（E1、E2）

$\ell=m+k,e=\binom{k}{2}$、$u_i=1-z_i,v_i=z_i u_i,\Lambda=\prod_i v_i^{-1}$、$\Delta(z)=\prod_{i\lt j}(z_j-z_i)$。$R_i$ は $z_i\mapsto1-z_i$、$\mathcal R=\prod_i(1-R_i)$。


```math
\begin{aligned}
 D(x,y)&=1-x+xy,&E(x,y)&=1-xy,&S(x,y)&=x+y-xy,\\
 C(x,y)&=E(x,y)S(x,y),&b_P(v)&=1-P+P^2v=(1-Pz)(1-P(1-z)).
\end{aligned}
```



```math
\begin{aligned}
 Z_\ell&=\mathcal R\left[\Delta(z)\prod_i z_i^{2-\ell}(1-Pz_i)(1-Qz_i)\right],
 &I&=\frac{\Lambda^{n-1}Z_\ell}{\prod_i b_Q(v_i)},\\
 g_j(z)&=[r^j]\frac1{(1-z-zr)(1+(1-z)r)},&
 K_G&=\frac{\det[g_{j-1}(z_i)]\prod_i v_i^{k-2}(1-Qu_i)}
 {\prod_{i\lt j}E_{ij}D_{ij}D_{ji}},\\
 K_M&=\frac{\Delta(z)}{\prod_{i\lt j}E_{ij}}\prod_i\frac1{z_i(1-Pz_i)u_i^2}.
\end{aligned}
```


以下、$E_{ij}=E(z_i,z_j)$ 等と略記する。添字のない一変数・二変数の積はそれぞれ $1\le i\le k$、$1\le i\lt j\le k$ の範囲。

$K_{ij}=(z_j-z_i)/C_{ij}$、$d_i=Pu_i/(1-Pu_i)\cdot\prod_{j\ne i}D_{ij}/S_{ij}$。


```math
F_P=\frac{\prod_{i\lt j}C_{ij}}{\Delta(z)\prod_i(1-Pz_i)}
 \begin{cases}\operatorname{Pf}[K_{ij}+d_i-d_j]& k\text{ 偶数},\\
 \operatorname{Pf}[K;1+d_i]&k\text{ 奇数} .\end{cases}
```


奇数幅では末尾に新たな行・列を加え、境界成分を $1+d_i$ とする。$\operatorname{Res}_\varepsilon$ は $z_1,\ldots,z_k$ の順に $z_i=\varepsilon_i$ で留数を取る。E1（行遷移と終端三角形の計数）と E2（非交差格子路の計数）は


```math
(-1)^e k! J_{ab}G_m=\operatorname{Res}_0J_{ab}(IF_PK_G),
 \quad
 (-1)^e k! J_{ab}M_m=\operatorname{Res}_0J_{ab}(IK_M).
```


を与える。

## 4. 反射核の恒等式（K1）

$V(x,y)=x+y-3xy+x^2y^2$、$t=P(P-1)$、$L_{ij}=(v_i-v_j)(1+tv_iv_j)/V(v_i,v_j)$、$N_P=F_P\prod_i b_P(v_i)$。$F_0$ は $P=0$ の特殊化。KDET より $F_P$ は全 $R_i$ に不変。K2,K3,K4 は順に


```math
\begin{aligned}
 \mathcal RK_M&=\left(\prod_i\frac{2z_i-1}{v_i^2 b_P(v_i)}\right)\operatorname{Pf}[L;1],\\
 \mathcal RK_G&=\left(\prod_i\frac{2z_i-1}{v_i^2}\right)
 \frac{(-1)^e\Delta(v)F_0}{\prod_{i\lt j}V(v_i,v_j)},\\
 F_0N_P&=(-1)^e\frac{\prod_{i\lt j}V(v_i,v_j)}{\Delta(v)}\operatorname{Pf}[L;1].
\end{aligned}
```


を与える。従って $\mathcal R(F_PK_G)=\mathcal R K_M$。

## 5. 反復留数の中心変更（R1、R2）

$W_G=J_{ab}(IF_PK_G)$、$W_M=J_{ab}(IK_M)$。$b\le h$ の場合、両辺で


```math
(-1)^{|\varepsilon|}\operatorname{Res}_\varepsilon W_F=\operatorname{Res}_0W_F\qquad(F=G,M).
```


が成り立つ。

**Gog 側。** $B(x,y)=(1-xy)(1-x+xy)(1-y+xy)$。$\operatorname{Pole}_x W_G\subseteq\{0,1,T_c(y):y\ne x,\ c=1,2,3\}$、$T_1(y)=1/y,T_2(y)=1-1/y,T_3(y)=1/(1-y)$。R8,R9,R12 により


```math
\operatorname{res}_{x=T_c(y)}W_G=\partial_y H_c(y),\qquad\operatorname{res}_{x=\infty}W_G=0.
```


ここで $H_c$ は有理関数。R10,R11 の完全微分消去


```math
\frac{\partial_yH}{x-T(y)}=\partial_y\frac{H}{x-T(y)}
 +\partial_x\frac{HT'(y)}{x-T(y)},\qquad
 \operatorname{Res}_\varepsilon(\partial_iF)=0
```


を使い、$W_G-R_iW_G$ の反復留数が零となる。各中心変更の符号は $\operatorname{res}_0f(1-z)=-\operatorname{res}_1 f(z)$。

**Magog 側。** R6 は $W_M$ を互いに素な一変数・二変数の因子の積の有限和にする。$M_u(z)=z^u(1-z)^{T-u},T=-m-2n-1$ とし、辺は $M_u(x)M_v(y)(y-x)/(1-xy)$。R7 は各辺の四中心で


```math
r_{00}=-r_{01}=-r_{10}=r_{11}
 \quad\left(r_{cd}=\operatorname{res}_{y=d}\operatorname{res}_{x=c}
 M_u(x)M_v(y)\frac{y-x}{1-xy}\right)
```


を示す。R15 の移動極 $x=1/y$ の消去・R16 の一回留数の次数評価から従う。単独頂点も二中心が逆符号。各項の変数集合が独立なので積を取れる。

## 6. 低次の係数一致（W2）

$H_G=F_PK_G,H_M=K_M$、$L=\operatorname{Res}_0J_{ab}$ とおく。$R_JI=(-1)^{|J|}I$、中心不変性から


```math
\begin{aligned}
 2^k(-1)^ek!J_{ab}G_m
 &=\sum_{J\subseteq[k]}L(R_J(IH_G))=L(I\mathcal R H_G)\\
 &=L(I\mathcal R H_M)=\sum_{J\subseteq[k]}L(R_J(IH_M))
 =2^k(-1)^ek!J_{ab}M_m .
 \end{aligned}
```


$2^k(-1)^e k!\ne0$。従って W2 が成り立ち、W3 により主定理が従う。□

詳細な定義、局所計算、補題の依存関係は[詳細版](gog-magog-proof-ja.pdf)を参照。Lean コードは変更していない。
