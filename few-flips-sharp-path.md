# 预先指定的路径定向与翻转次数

取一条已有固定定向的 $n$ 边路径。若其 $r$ 个内部源或汇满足 $n\ge5r+1$，则该定向是锦标赛反 Sidorenko 的。在 Chen 与 Lin 的记号下，

$$\frac15\le\liminf_n\frac{f(n)}n\le\limsup_n\frac{f(n)}n
\le\frac{1-4/\pi^2}{2}<0.298.$$

Chen 与 Lin 定理 1.3 给出的充分条件为 $n\ge1665r+1454$。本笔记记录本项目的早期部分界。Chen 和 Lin 解出 6.2 时就已完成 Lean 证明。本项目在不知情时独立得到同一精确值，另行编写了 Lean 证明。[完整推导](flip-limit-exact.md)另一个公开项目给出了极限存在的反射放大论证。[Chen–Lin 原文](https://arxiv.org/html/2609.14655v1#S6) · [反射放大与收敛](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/ExtremalDensity/ChenLinFlipLimit.html)

写 $K=J+A$，$B=PAP$，$d=A1$，$q=\int d^2$，$P=I-J$。令 $\alpha_j=\int K^j1$。以下 $R$ 为当前偏差区间上的几何衰减底，$\alpha_j\le R^{j-1}$。

## 高偏差

若 $q\ge47/200$，可取 $R=7937/10000$。对 $47/200\le q\le1/4$，在[路径几何主界](path-geometric-majorant.md)的生成函数比较中令 $c=(1-R)/q$、$\beta=1/2-q$。有 $c\in(0,1)$ 且要求的余项常数正比于 $R^3-R^2+(q+\beta)R-\beta$，此式在左端点为正，之后随 $q$ 递增。对 $q\ge1/4$，用[38 个闭盒的有理核验](verify_five_flip_tail.py)。沿用同一主界中令 $\mu=\int y\,d\nu$ 的二阶恒等式，取 $J_h=\int(y-\mu)^2y^h\,d\nu$，有 $0\le J_h\le\mu(\beta-\mu)\beta^h$。将该恒等式按次比较得到实际均值的逐项区间，$D_\mu/(1+\mu z^2)^2$ 与 $D_\nu/(1+yz^2)$ 的已证非负前缀还可用来收紧到单原子模型的上界。只需到第 42 项，按各盒选择长度至多 43 的截断块，归纳推广到任意长度。单原子模型的中点递推使用整数精确求值。

删去每次翻转后的第一弧，原路径分为至多 $r+1$ 个一致方向的段，允许空段，各段长度之和 $n-r$。每条删去弧的核至多 2，故完整均值至多 $2^r R^{n-2r-1}$。因 $2R^3<1$，条件 $n\ge5r+1$ 使其至多 1。

## 中小偏差

先设 $0<q\le47/200$。令 $\rho=\min(.637,\sqrt{1/2-q})$、$g=(1+\sqrt{1-4q})/2$、$H=g^{-1}\sqrt{1+\rho^2/g^2}$。在覆盖 $q$ 的有理区间上选取一个常数 $c\ge.711$，置 $R=1-cq$。核验 $1-c-c\rho^2+cq(2c-1-c^2q)\ge0$，由前述生成函数比较即有 $\alpha_j\le R^{j-1}$。已知 $\alpha_{j+1}/\alpha_j\ge g$、$\rho^2\le g^2$。一致路径的归一化中心消息满足

$$\|P K^t1\|_2\le \alpha_t H\sqrt q,$$

伴随版本相同。事实上，其谱多项式为 $\sum_{j<t}(\alpha_{t-1-j}/\alpha_t)(i\omega)^j$；实部和虚部各是绝对值不增的交错和，绝对值分别至多 $1/g$ 和 $\rho/g^2$。

对于算子 $K^t$ 或 $(K^*)^t$，用输入的两个非负坐标 $|\int f|,\|Pf\|_2$ 控制对应的输出坐标。第一坐标由上述对偶估计界定；第二坐标来自常数输入的贡献也用上述式。对中心化单位输入 $h$ 还有

$$P K^t h=B^t h+\sum_{j=1}^{t-1} B^{t-1-j}d\,\int K^j h .$$

由于 $|\int K^j h|\le H\sqrt q R^{j-1}$，除以 $R^{t-1}$ 后，这一项的算子范数至多

$$\rho (\rho/R)^{t-1}+\frac{Hq}{R-\rho}\left[1-(\rho/R)^{t-1}\right].$$

于是每段算子除以 $R^{t-1}$ 后，两个坐标分别受到以下实对称非负矩阵逐项支配。$t=1$ 时用 $M_1$，$t\ge2$ 时用 $M_2$：

$$
M_1=\begin{pmatrix}1&\sqrt q\\\sqrt q&\max(\rho,q)\end{pmatrix},\qquad
M_2=\begin{pmatrix}1&H\sqrt q\\H\sqrt q&D\end{pmatrix},
$$

$$
D=\max\left(\frac{\rho^2+Hq}{R},\frac{Hq}{R-\rho},H^2q\right).
$$

对 $t\ge2$，前述线性插值的最大值在 $t=2$ 或 $t\to\infty$ 其中之一取到。最后一项使矩阵为正半定。两矩阵的算子范数均至多 $R^{-4}$。[一千个有理区间](verify_few_flips.py)直接检查 $R^{-4}\ge D$ 及 $(R^{-4}-1)(R^{-4}-D)\ge H^2q$，并检查单边相应不等式。为覆盖 $q=0$ 端点，先除掉两个端点都含的 $q$，用 $(R^{-4}-1)/q=c(1+R+R^2+R^3)/R^4$。

现在有 $k=r+1$ 段，总归一化因子为 $R^{n-k}$，端点坐标均为 $e_1=(1,0)$。若 $k=1$ 直接用路径均值界。否则先在两端用 $\|M_i e_1\|^2\le\|M_i\|\,e_1^TM_i e_1\le R^{-4}$，这一步用了正半定和两种矩阵左上角均为 1。内部 $k-2$ 段各取算子范数。于是总均值至多

$$R^{n-k}(R^{-4})^{k-1}=R^{n-5r-1}\le1.$$

$q=0$ 时一切树的剖面恒为 1。

## 长交替段与长一致段的上界

取路径主界的最优性构造，其中 $PAP=bC$，$d=\epsilon h$，$-B^2 h=yh$、$y=4b^2/\pi^2$、$q=\epsilon^2$。对边符号 $\sigma_1,\ldots,\sigma_n$，置 $\tau_0=1,\ \tau_j=\prod_{i=1}^j\sigma_i$。固定路径，对 $q$ 在 0 展开其归一密度。一次项来自唯一一次离开常数子空间后又返回，中间只能用带符号的 $B$；奇数个 $B$ 的内积为零。一次系数是

$$
Q_n=\sum_{k=1}^{\lfloor n/2\rfloor}(-1)^k y^{k-1}
\sum_{j=0}^{n-2k}\tau_j\tau_{j+2k}.
$$

取一段长度 $\lfloor\delta n\rfloor$ 的交替定向，再接一段一致定向，边界处至多多一次翻转。对于每个固定 $k$，第二和除以 $n$ 趋近于 $(1-\delta)+\delta(-1)^k$。由绝对可和几何上界，$Q_n/n\to-(1-\delta)/(1+y)+\delta/(1-y)$。若 $\delta>(1-y)/2$，每个充分大的 $n$ 均有 $Q_n>0$。对每个这样的有限路径再取足够小的 $\epsilon>0$ 即得到真正密度超过 1，随后可用有限锦标赛近似保留严格不等式。令 $b\uparrow1$，即得上极限界。

在这一类一次扰动中，该渐近临界是最优的。将 $(\tau_0,\ldots,\tau_n)$ 分成偶、奇两列，作各自有限 Fourier 多项式，其模平方在圆周的归一测度之和除以 $n+1$ 后成为概率测度。相应 $k$ 阶余弦矩就是 $\sum\tau_j\tau_{j+2k}/(n+1)$。因此 $Q_n/(n+1)$ 是函数 $-(x+y)/(1+2yx+y^2)$ 对 $x=\cos\theta$ 的积分。这个函数凸，故被两端点的连线从上控制。第一余弦矩为 $(n-1-2r)/(n+1)$，因为一处翻转当且仅当 $\tau_j\tau_{j+2}=-1$。在 $r/n\to\delta$ 时，此法给出的最大渐近值恰为上述两长段取得的数。

## 任意趋近正规的宿主列在锐临界以下均成立

写 $a=4/\pi^2$、$\delta=(r+1)/(n+1)$。有 $0<q\le1/125$ 时，对一切宿主与定向，

$$\log Z_n\le (n+1)q\frac{2\delta-1+a}{1-a^2}+
             \frac{8nq^2}{(49/64-a)^2}.$$

证明使用 Chen–Lin 推论 3.5 的绝对余项。其单区间权的总和为前一节的 $Q_n(y)$ 对谱参数作 $q$ 倍平均，这次谱测度是 $d$ 在 $-A^2$ 上的测度；确切地，原文的 $d_k=q\int y^{k-1}d\nu_A(y)$。上述 Fourier 凸弦给 $Q_n(y)/(n+1)\le(2\delta-1+y)/(1-y^2)$，后式随 $y\in[0,a]$ 增加，因为导数分子为 $(1-y)^2+4\delta y\ge0$。放到 $a$ 即得。[Chen–Lin 推论 3.5](https://arxiv.org/html/2609.14655v1#S3)

因此每一列 $n\to\infty$、宿主 $q\to0$ 的严格反例，必有 $\liminf r/n\ge(1-a)/2$。两长段的构造达到这一临界的极限。若全局的翻转临界更低，必须有一列反例，其宿主度方差一致远离零。
