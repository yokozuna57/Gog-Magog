# Enumeration of generalized Gog–Magog trapezoids

[日本語](digest-ja.md) · [README](../README.md) · [Detailed proof](proof-en.pdf)

## 1. Main theorem (T0)

Let $m\ge0$ and $1\le k\le n$. A Gog trapezoid has positive integers $a_{ij}$ for $1\le i\le n$, $1\le j\le\min(k,n+1-i)$; a Magog trapezoid has positive integers $b_{ij}$ for $1\le i\le k$, $1\le j\le n+1-i$. Each individual comparison is imposed whenever its cells exist.


```math
\begin{aligned}
 \mathrm{Gog}:\quad &a_{ij}\lt a_{i,j+1},\quad a_{ij}\le a_{i+1,j}\le a_{i,j+1},\quad a_{ik}\le m+i+k-1,\\
 \mathrm{Magog}:\quad &b_{ij}\le b_{i,j+1},\quad b_{i+1,j}\le b_{ij},\quad b_{1j}\le m+j .
\end{aligned}
```


Define the boundary statistics


```math
\begin{aligned}
 s_G(a)&=\lvert\{i:a_{i1}=1\}\rvert,&t_G(a)&=\lvert\{i:a_{ik}=m+i+k-1\}\rvert,\\
 s_M(b)&=\lvert\{j:b_{1j}=m+j\}\rvert,&t_M(b)&=\lvert\{j:b_{kj}=1\}\rvert
\end{aligned}
```


and put $G_m=\sum_a P^{s_G(a)}Q^{t_G(a)}$ and $M_m=\sum_b P^{s_M(b)}Q^{t_M(b)}$, with $n,k$ fixed.


```math
\boxed{\forall m\ge0,\quad G_m(P,Q)=M_m(P,Q).}
```


## 2. Width one (W1) and recovery of the highest coefficient (W3)

At width one, both sets reduce to sequences $1\le x_1\le\cdots\le x_n$, $x_i\le m+i$, but the order of the statistics is reversed. TREE sends $x$ to an ordered forest $(T_0,\ldots,T_m)$ of $m+1$ binary trees, transferring the two counts to $(L(T_0),R(T_m))$, the lengths of the first left spine and the last right spine. Mirror reflection $\mu$ and reversal of the forest,


```math
(T_0,\ldots,T_m)\longmapsto(\mu(T_m),\ldots,\mu(T_0))
```


give an involution exchanging the statistics.

For width at least two, write $h=n-k$ and let $J_{ab}=[\delta^b][\eta^a]$ after substitution $P=1+\eta,Q=1+\delta$. Since $\deg_Q G_m,\deg_Q M_m\le h+1$, W2 gives


```math
J_{ab}(G_m-M_m)=0\qquad(m,a\ge0,\ 0\le b\le h)
```


and hence $D_m=G_m-M_m=C_m(P)(Q-1)^{h+1}$.

By the wall-lowering bijections of ZERO (identity for Gog, subtraction of one from every entry for Magog), $D_m(P,0)=D_{m-1}(P,1)=0$ for $m>0$. At $m=0$, every trapezoid has $t\ge1$, so $D_0(P,0)=0$ as well.


```math
(-1)^{h+1}C_m(P)=D_m(P,0)=0\quad\Longrightarrow\quad G_m=M_m.
```


It therefore remains to establish W2, the lower marked moments.

## 3. The two residue formulas (E1, E2)

Put $\ell=m+k,e=\binom{k}{2}$, $u_i=1-z_i,v_i=z_i u_i,\Lambda=\prod_i v_i^{-1}$ and $\Delta(z)=\prod_{i\lt j}(z_j-z_i)$. Let $R_i$ reflect $z_i\mapsto1-z_i$ and $\mathcal R=\prod_i(1-R_i)$.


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


Set Write $E_{ij}=E(z_i,z_j)$ and similarly for the other pair factors. Single-index products run from $1$ to $k$, and pair products over $i\lt j$.

$K_{ij}=(z_j-z_i)/C_{ij}$ and $d_i=Pu_i/(1-Pu_i)\cdot\prod_{j\ne i}D_{ij}/S_{ij}$.


```math
F_P=\frac{\prod_{i\lt j}C_{ij}}{\Delta(z)\prod_i(1-Pz_i)}
 \begin{cases}\operatorname{Pf}[K_{ij}+d_i-d_j]& k\text{ even},\\
 \operatorname{Pf}[K;1+d_i]&k\text{ odd} .\end{cases}
```


For odd width, append a final row and column with border entries $1+d_i$ (and their negatives). Let $\operatorname{Res}_\varepsilon$ take residues successively in $z_1,\ldots,z_k$ at $z_i=\varepsilon_i$. E1 (row growth and terminal-triangle enumeration) and E2 (nonintersecting lattice-path enumeration) yield


```math
(-1)^e k! J_{ab}G_m=\operatorname{Res}_0J_{ab}(IF_PK_G),
 \quad
 (-1)^e k! J_{ab}M_m=\operatorname{Res}_0J_{ab}(IK_M).
```


## 4. The reflection-kernel identity (K1)

Put $V(x,y)=x+y-3xy+x^2y^2$, $t=P(P-1)$, $L_{ij}=(v_i-v_j)(1+tv_iv_j)/V(v_i,v_j)$, and $N_P=F_P\prod_i b_P(v_i)$. Here $F_0$ denotes specialization at $P=0$. By KDET, $F_P$ is invariant under every $R_i$. K2, K3 and K4 give, respectively,


```math
\begin{aligned}
 \mathcal RK_M&=\left(\prod_i\frac{2z_i-1}{v_i^2 b_P(v_i)}\right)\operatorname{Pf}[L;1],\\
 \mathcal RK_G&=\left(\prod_i\frac{2z_i-1}{v_i^2}\right)
 \frac{(-1)^e\Delta(v)F_0}{\prod_{i\lt j}V(v_i,v_j)},\\
 F_0N_P&=(-1)^e\frac{\prod_{i\lt j}V(v_i,v_j)}{\Delta(v)}\operatorname{Pf}[L;1].
\end{aligned}
```


Consequently $\mathcal R(F_PK_G)=\mathcal R K_M$.

## 5. Changing the iterated residue centers (R1, R2)

Write $W_G=J_{ab}(IF_PK_G)$ and $W_M=J_{ab}(IK_M)$. For $b\le h$, on both sides


```math
(-1)^{|\varepsilon|}\operatorname{Res}_\varepsilon W_F=\operatorname{Res}_0W_F\qquad(F=G,M).
```


**Gog side.** Let $B(x,y)=(1-xy)(1-x+xy)(1-y+xy)$. Then $\operatorname{Pole}_x W_G\subseteq\{0,1,T_c(y):y\ne x,\ c=1,2,3\}$, where $T_1(y)=1/y,T_2(y)=1-1/y,T_3(y)=1/(1-y)$. By R8, R9 and R12,


```math
\operatorname{res}_{x=T_c(y)}W_G=\partial_y H_c(y),\qquad\operatorname{res}_{x=\infty}W_G=0.
```


where $H_c$ is rational. The exact-derivative cancellation of R10 and R11,


```math
\frac{\partial_yH}{x-T(y)}=\partial_y\frac{H}{x-T(y)}
 +\partial_x\frac{HT'(y)}{x-T(y)},\qquad
 \operatorname{Res}_\varepsilon(\partial_iF)=0
```


implies that the iterated residues of $W_G-R_iW_G$ vanish. The sign for each change of center follows from $\operatorname{res}_0f(1-z)=-\operatorname{res}_1 f(z)$.

**Magog side.** R6 expresses $W_M$ as a finite sum of products of one-variable and two-variable factors on disjoint variable sets. With $M_u(z)=z^u(1-z)^{T-u}$ and $T=-m-2n-1$, an edge factor is $M_u(x)M_v(y)(y-x)/(1-xy)$. R7 proves the four-center identity


```math
r_{00}=-r_{01}=-r_{10}=r_{11}
 \quad\left(r_{cd}=\operatorname{res}_{y=d}\operatorname{res}_{x=c}
 M_u(x)M_v(y)\frac{y-x}{1-xy}\right)
```


for each edge, using the elimination of the moving pole $x=1/y$ in R15 and the degree bound after one residue in R16. For isolated vertices the two centers also have opposite signs. The variable sets of the factors in each term are independent, so the identities multiply.

## 6. Equality of lower marked moments (W2)

Put $H_G=F_PK_G,H_M=K_M$ and $L=\operatorname{Res}_0J_{ab}$. Since $R_JI=(-1)^{|J|}I$, the center invariance gives


```math
\begin{aligned}
 2^k(-1)^ek!J_{ab}G_m
 &=\sum_{J\subseteq[k]}L(R_J(IH_G))=L(I\mathcal R H_G)\\
 &=L(I\mathcal R H_M)=\sum_{J\subseteq[k]}L(R_J(IH_M))
 =2^k(-1)^ek!J_{ab}M_m .
 \end{aligned}
```


As $2^k(-1)^e k!\ne0$, this proves W2, and W3 completes the proof. □

See the [detailed proof](proof-en.pdf) for definitions, local calculations, and dependencies. The original Lean code is unchanged.
