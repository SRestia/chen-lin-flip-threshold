# Chen–Lin 路径翻转临界的精确值

Hao Chen 和 Yupeng Lin 求出问题 6.2 的精确值时，就已经完成了自己的 Lean 4 证明。数学解答与 Lean 形式化均由两位原作者在先完成。本项目在不知道他们这两项工作的情况下独立得到同一结果，并自行编写和核验了另一份 Lean 4 证明。2026 年 12 月 3 日，Hao Chen 公开上传了作者自己的 Lean 4 证明和论文草稿。 [作者的公开提交](https://github.com/mathsch1997/Mathematics-proofs-leans/commit/1ecbe948292030678eedc4f56d781ca6c966455e)

设 $f(n)$ 是使得每条少于 $f(n)$ 次翻转的 $n$ 边定向路径均为锦标赛反 Sidorenko 的最大整数，翻转是内部源或汇。记

$$ a=\frac4{\pi^2},\qquad P=\frac2{1-a},\qquad c=\frac1{1+a}.$$

下文给出 $\lim f(n)/n=(1-a)/2$ 的论证及有限检查。上界已由[长交替段接长一致段的严格反例](few-flips-sharp-path.md)得到。下界的充分条件是每个宿主均有 $0<S\le1$，使所有一致有向段满足

$$\|K^t\|_{2\to2}\le S^{t-P}\qquad(t\ge1). \tag{1}$$

事实上，一条 $r$ 次翻转的路径的 $r+1$ 段算子是 $K^t$ 或其伴随，两个端点均为单位常数。因此其归一化均值至多 $S^{n-P(r+1)}$。当 $n\ge P(r+1)$ 即为 TAS，故 $\liminf f(n)/n\ge1/P$。$q=0$ 时所有有向树剖面恒为 1，可直接略去。上界还可用[有限奇数阶循环宿主的独立证明](flip-upper-independent.md)验证。这个数值解直接回答 Chen 和 Lin 的问题 6.2，并给出问题 6.1 的极限存在。[原题](https://arxiv.org/html/2609.14655v1#S6)

## 短段的精确常数

在 $0<q\le23/100$ 取 $S=1-cq+q^2/5$。记 $d=A1$，$B=P_0 A P_0$，其中 $P_0=I-J$，用 $\|B\|^2\le a$。常数空间及零均值空间上的块表示为

$$K=\begin{pmatrix}1&-d^*\\ d&B\end{pmatrix}.$$

$t=1$ 时 $K^*K$ 的左上角为 $1+q$，混合列的二范数平方至多 $(1+a)q$（$d$ 与 $Bd$ 正交），右下块范数至多 $a+q$。置 $A_1=2/(1-a)$。有

$$(A_1-1)[1-a+(A_1-1)q]\ge1+a,$$

所以 $\|K\|^2\le1+A_1q$。对 $E=2(P-1)$，Taylor 展开给

$$S^{-E}\ge 1+Ecq+q^2[E(E+1)(c-(23/100)/5)^2/2-E/5].$$

方括号为正，$Ec=A_1$，证明第一段长度。

$t=2$ 写 $G=(K^2)^*K^2$。其左上角为 $1-(1-\mu)q+q^2$，$\mu=\|Bd\|^2/q\le a$。混合向量为 $-d+(1-q)Bd+B^2d+B^3d$。其平方除以 $q$，是 $(1+y)^2+y(1-q-y)^2$ 对 $d$ 在 $-B^2$ 上的概率谱测度的积分。对 $0\le y\le a,\ q\le23/100$，被积函数递增；其导数为 $2(1+y)+(1-q-y)(1-q-3y)>0$。右下块范数至多 $(a+q)^2+q(1+a)$，因为 $P_0K^2P_0=B^2-dd^*$。令 $E=2(P-2)$，$A_2=Ec=4a/(1-a^2)$，$B_2=E(E+1)(c-(23/100)/5)^2/2-E/5$。只需核验 $X=1+A_2q+B_2q^2$ 是 $G$ 的上界。令 $x=A_2+1-a,\ b=B_2-1,\ u=1-a^2,\ v=A_2-1-3a$。二乘二行列式除以 $q$ 后的充分条件为

$$ (x+bq)(u+vq+bq^2)\ge(1+a)^2+a(1-q-a)^2.$$

常数项相等。其余三个差系数 $xv+bu+2a(1-a),\ xb+bv-a,\ b^2$ 均为正，$x+bq>0$。这些严格符号可仅用 $.40528<a<.40529$ 验证。由 $S^{-E}\ge X$，第二段长度成立。

## 中小偏差的长段

当 $q\le23/100$ 时令 $\rho\le\min(.637,\sqrt{1/2-q})$ 是对 $\|B\|$ 的统一上界，$g=(1+\sqrt{1-4q})/2$，$H^2=(1+\rho^2/g^2)/g^2$。此处写 $\rho=\min(.637,\sqrt{1/2-q})$ 即可。这些量与[两个坐标的证明](few-flips-sharp-path.md)相同。给 $\alpha_t$ 选择几何上界 $R^{t-1}$。$q\le1/100$ 时用 $R=1-cq$，在 $1/100\le q\le23/100$ 时用逐盒三次式给出的 $R=1-c_0q\le S$。

对 $t\ge4$，归一纯路径的二范数界 $H\sqrt q$ 可以换成 $H_{\rm long}\sqrt q$，其中

$$H_{\rm long}^2=\frac1{g^2}\max_{0\le y\le\rho^2}(1+y/g^2)(1-y+y^2/g^2)^2.$$

其谱多项式的实虚部分分别取首项后，余下沿偶次或奇次项形成交错和。第一被减项至少为首项的 $y$ 倍，再下一正项至多为该被减项的 $y/g^2$ 倍，后面项交错递减。若最后一个正项缺失，上界仍成立。故两部分均可乘 $1-y+y^2/g^2$。可同时保留原 $H$ 上界。

给定 $k\ge4$，令 $U_\infty=qH/(R-\rho)$。对任意 $t\ge k$，$\|K^t\|/R^{t-1}$ 逐坐标受对称阵控制，其左上角为 1、非对角为 $H_{\rm long}\sqrt q$，右下角可取

$$D=\max\big(U_\infty+(\rho/R)^{k-1}(\rho-U_\infty)_+,\ qH_{\rm long}^2\big).$$

这是前述长路径内部零均值传输的几何和。取 $P_0'=84/25<P$。若 $q\le1/100$，检验这个矩阵的范数至多 $R^{-(P_0'-1)}$，即得所有 $t\ge k$ 的 (1)。否则给

$$L=S^{k-P_0'}/R^{k-1}$$

作下界 $L_0$；检验 $L_0\ge D$ 且 $(L_0-1)(L_0-D)\ge qH_{\rm long}^2$。因 $S\ge R$，$t=k$ 的标量条件也能控制所有 $t\ge k$。

具体地，对 $q\in[l,h]$，置 $w=.712-l/5$，有 $S\ge1-wq$。取

$$u=w+\frac{w^2h}{2(1-wh)},\quad
e=(k-1)(c_0+c_0^2 l/2)-(k-P_0')u.$$

由对数幂级数 $\log L\ge eq$。当 $e>0$，可取 $L_0=1+q(e+e^2l/2)$。极小偏差情形直接在相同检验中用 $e=(P_0'-1)\cdot .711$ 界住 $R^{-(P_0'-1)}$。所有取值均为有理外包。每盒令 $k$ 从 4 开始增加，直至上述检验成立。

## 其余有限段的 Gram 矩阵

当 $q\ge23/100$，取 $S=87/100$。取 $r=798/1000$。在 $23/100\le q\le1/4$，三次式于左端的值为 $0.000365592>0$，之后递增；在 $q\ge1/4$ 用[高偏差路径界](few-flips-sharp-path.md)。故纯路径均值满足 $\alpha_t\le r^{t-1}$。行和与列和上界都为 $2\alpha_{t-1}$，Schur 检验给 $\|K^t\|\le2r^{t-2}$。因 $2r^6\le S^{8-84/25}$ 且 $r<S$，所有 $t\ge8$ 均已覆盖。高偏差仅保留 $1\le t\le7$，中小偏差保留 $3\le t<k$。

设 $m_h=\int y^h\,d\nu(y)$，$\nu$ 是 $d$ 在 $-B^2$ 上的概率谱测度。任意有限方向词的剖面记为 $\alpha+p(B)d$、$\alpha=1-q\ell$。递归施以符号 $s$ 的边时

$$\ell'=\ell+s\sum_h(-1)^hp_{2h}m_h,\qquad p'(z)=s(\alpha+zp(z)).$$

用此式得到 $K^t1$ 的中心多项式 $p$。再施以反向的 $t$ 步，得到 $G1=(K^t)^*K^t1$ 的 $\ell_G,p_G$。记 $V(p)=\int|p(i\sqrt y)|^2d\nu(y)$，则 $G$ 的左上角、交叉列平方分别为 $1-q\ell_G,\ qV(p_G)$。右下块范数至多 $\|T\|^2+qV(p)$，这里 $T=P_0K^tP_0$，且 $(K^*)^t1$ 和 $K^t1$ 的中心部分有相同二范数。

写 $T=B^t-C$，其中

$$C=\sum_{i+j\le t-2}\alpha_{t-2-i-j}\, B^i d\,d^* B^j.$$

由三角不等式可先取 $\|T\|\le\rho^t+q\sum_{j\le t-2}(j+1)\alpha_{t-2-j}\rho^j$。进一步计算 $\|C\|_{\rm HS}^2/q^2$：对两项 $(i,j),(k,l)$，若两个行指标或两个列指标奇偶相反则交叉项为零，其余项为对应两个均值系数之积乘

$$(-1)^{(i-k+j-l)/2}m_{(i+k)/2}m_{(j+l)/2}.$$

另外 $\operatorname{tr}((B^*)^tC)/q$ 等于对 $j\equiv t\bmod2$ 的 $(j+1)(-1)^{t+(t+j)/2}\alpha_{t-2-j}m_{(t+j)/2}$ 求和。由 $\|B^t\|_{\rm HS}^2\le(1-2q)\rho^{2t-2}$ 即可同时使用 $\|T\|\le\rho^t+\|C\|_{\rm HS}$ 和准确交叉项所得的 Hilbert–Schmidt 上界。

令 $U=S^{2(t-84/25)}$。用上述上界 $D_0\ge\|T\|^2+qV(p)$，只需

$$ U\ge D_0,\qquad (U-1)/q+\ell_G\ge0,\qquad
[(U-1)/q+\ell_G](U-D_0)\ge V(p_G).$$

这正是对 $UI-G$ 的两坐标正半定检验。实际矩用 $m_0=1,m_1=\mu$、$\mu m_j\le m_{j+1}\le \rho^2m_j$；细分时还使用 $m_2/m_1$ 并由矩的对数凸性给更高次的相邻比下界。参数区间脚本同时覆盖所有候选宿主。[完整核验入口](verify_flip_limit.py)

## 复算

在本目录运行下面两行。第一条以 $38$ 个闭盒验证高偏差一致路径的加强界。第二条包含符号检查、每盒长尾检查和剩余有限段的所有 Gram 检查，使用 Python 标准库，无随机抽样。整数区间均向外舍入。为控制 $(U-1)/q$ 的原点，对固定幂指数按函数 $q\mapsto(1-bq)^e$ 的凸凹性取割线端点，原点取准确导数。中小偏差的 $S$ 用 $1-(.712-l/5)q$ 和 $1-(.711-h/5)q$ 从两侧包围。

~~~powershell
python verify_five_flip_tail.py
python verify_flip_limit.py
~~~

完整运行退出码均为 0。三个方差区分别进行了 $32$, $7326$, $722$ 次闭盒检验，共 $8080$ 次。第一段的 32 个 $q$ 盒均以 $k=4$ 开始长尾。中段 600 个初始 $q$ 盒中，按 $k=4,5,6,7,8,9,10$ 分组的盒数依次为 $295,34,36,49,69,75,42$；每个这些盒再按第一、第二谱矩作需要的细分。高段有 100 个初始 $q$ 盒，均在 $k=8$ 开始使用长尾。原模板的中高偏差分界现在为 $23/100$；在 $[23/100,1/4]$ 的三次式 $r^3-r^2+(q+\beta)r-\beta$ 中，$\beta=1/2-q$，故其关于 $q$ 的斜率恰为 1。

## 端点加强与有限长度的加法误差

同一宿主的端段有 $\|K^t1\|_2=\|(K^*)^t1\|_2\le S^{t-(P+1)/2}$。在前述正半定两坐标阵 $M$ 上，$\|M e_1\|^2\le\|M\|e_1^TM e_1=\|M\|$。对 $t\ge k$ 使用 $\|M\|\le S^{k-P_0'}/R^{k-1}$，继而用 $R\le S$，即可得

$$\|K^t1\|_2^2\le R^{2t-k-1}S^{k-P_0'}\le S^{2t-1-P}.$$

极小偏差段的更强界 $\|M\|\le R^{-(P_0'-1)}$ 亦足够。为缩短剩余有限计算，还能对 $4\le t<k$ 使用

$$\|K^t1\|_2^2\le R^{2t-2}(1+H_{\rm long}^2q).$$

只要 $S^{2t-1-P_0'}/R^{2t-2}\ge1+H_{\rm long}^2q$，同一判据覆盖所有更大 $t$。这与上面的长段检验使用同一对数下界，仅须将 $k-1,k-P_0'$ 替为 $2t-2,2t-1-P_0'$。大偏差用 $\|K^t1\|_2^2\le2r^{2t-3}$；$2r^7\le S^{9-P_0'}$ 保证 $t\ge5$ 成立。其余端段只需前述 Gram 左上角项 $1-q\ell_G$ 与 $S^{2t-1-P_0'}$ 比较。[端段核验](verify_flip_limit_endpoints.py)分别检查 $32$, $600$, $100$ 个有理盒，全部通过。

有至少一次翻转时，把两个端段各收 $(P+1)/2$，内部每段收 $P$。从而

$$n\ge Pr+1\quad\Longrightarrow\quad \text{每一对应定向均为 TAS},\qquad
f(n)\ge\lfloor(n-1)/P\rfloor+1.$$

无翻转另用一致有向路径界。反例一侧也能保留有界的加法误差。取长 $m$ 的交替段接长 $L=n-m$ 的一致段，跨界不翻转，共 $r=m-1$ 次翻转。对 $2k\le\min(m,L)$，全部 $2k$ 弧窗口的符号乘积之和恰为 $(-1)^k(m-2k)+(L-2k+1)$。其中横跨分界的窗口，按交替段内所含弧数 $j=1,\dots,2k-1$ 排列，总贡献为 $\sum_j(-1)^{\lfloor j/2\rfloor}=(-1)^{k+1}$。由[圆核反例](few-flips-sharp-path.md)的符号公式，对固定 $0<y\le a$，$q$ 的一次系数为

$$Q_n(y)=\frac m{1-y}-\frac L{1+y}
-\frac2{(1-y)^2}+\frac2{(1+y)^2}-\frac1{1+y}
+O\!\left(n\,a^{\lfloor\min(m,L)/2\rfloor}\right).$$

尾界来自每项计数至多 $n$ 及几何级数。先在 $y=a$ 比较；若 $Q_n(a)>0$，由连续性可在可实现的 $y<a$ 保留严格正号。设 $\delta=1/P$、$b_*=4a/(1-a^2)+\delta-1$。对每个 $\eta>0$，所有充分大的 $n$ 均有

$$\lfloor\delta n-\delta\rfloor+1\le f(n)
\le\lfloor\delta n+b_*+\eta\rfloor+1.$$

确实，取右边那个整数为翻转数，交替段和一致段长度都正比于 $n$，上面的一次系数为正。因此 $f(n)=\delta n+O(1)$。

可将充分大 $n$ 的候选值压至相邻两个整数。对累计相位 $\tau_0,\dots,\tau_n$，令相邻两步的乘积 $\tau_j\tau_{j+2}$ 仅在 $j=0,2,\dots,2r-2$ 为负，其余均正。初始 $\tau_0,\tau_1$ 可任取，再按此递推，得到恰有 $r$ 次翻转的定向。偶子列的前 $r$ 个相邻乘积为负，后面为正，奇子列全部为正。若 $k$ 不超过这两段及另一子列的长度，对 $C_{2k}=\sum_{j=0}^{n-2k}\tau_j\tau_{j+2k}$，奇数 $k$ 时负窗数为 $r-k+1+(k-1)/2$，偶数 $k$ 时为 $k/2$。于是

$$
C_{2k}=\begin{cases}n-2r-k,&k\text{ 奇},\\ n-3k+1,&k\text{ 偶}.\end{cases}
$$

设 $r/n\to\delta$，各段均有线性长度。对 $(-1)^k y^{k-1}C_{2k}$ 求和，得到

$$Q_n(y)=\frac{2r}{1-y^2}-\frac{n}{1+y}
+\frac{1+y^2-5y-y^3}{(1-y^2)^2}+O(n a^{c_0 n}),$$

其中 $c_0>0$。在 $y=a$ 比较后用连续性。置

$$b_0=\frac{-1+5a-a^2+a^3}{2(1-a^2)}.$$

则右侧的有限上界可换为 $\lfloor\delta n+b_0+\eta\rfloor+1$。由于 $b_0+\delta<.86$，取 $\eta=1/10$ 时，这个整数与先前下界 $\lfloor\delta n-\delta\rfloor+1$ 的差至多 1。

## 所有有限长度的两个候选值

对每个 $n\ge2$，取 $h=\lfloor n/6\rfloor$，令 $e_n=0$ 当 $n<100$，$e_n=(15h+17)2^{-h}$ 当 $n\ge100$。则

$$
\lfloor\delta n-\delta\rfloor+1\ \le\ f(n)\
\le\ \lfloor\delta n+b_0+e_n\rfloor+1 .
$$

当 $n\ge100$，取右端整数为 $r$，在偶子列前 $r$ 个位置翻转。因 $.29<\delta<.30$、$.5<b_0<.6$、$e_n<.01$，有 $M=\min(r,\lfloor n/2\rfloor-r)\ge h$，奇子列也有至少 $h$ 项。在 $k\le h$ 时，上面的窗口公式精确。对 $k>h$，真实 $C_{2k}$ 的绝对值至多 $n$，超过路径长度后取零。理想的两种线性表达式的绝对值都至多 $n+3k+1$。在 $y=a<1/2$ 将窗口公式延伸到全体 $k$ 所致误差至多

$$
\sum_{k>h}(2n+3k+1)2^{1-k}
=(2n+3h+7)2^{1-h}
\le(15h+17)2^{1-h}=2e_n.
$$

这里 $n\le6h+5$，且右端在 $h\ge16$ 递减。无限求和的值为 $2(r-\delta n-b_0)/(1-a^2)>2e_n$，因此真实 $Q_n(a)>0$。连续性给出某个有限循环宿主可实现的频率 $y<a$。

当 $2\le n<100$，[有限长度核验](check_flip_finite_band.py)用有理频率平方 $y=40528/100000<a$ 直接计算 $Q_n(y)$。它在 $n=3,8$ 分别取翻转位置 $\{0,1\}$ 与 $\{1,3,5\}$，其他长度从最前方的偶位置依次翻转。在全部 98 个长度中，翻转数均不超过 $\lfloor\delta n+b_0\rfloor+1$，二阶系数均大于 $1/100$。由 $b_0+\delta<.86$ 与 $e_n<.01$，上述两端的差对每个 $n\ge2$ 都至多为 1。

还能确定这个区间何时只给出一个整数。由于 $\delta$ 无理，$\{\delta n-\delta\}$ 在 $[0,1]$ 等分布，且 $e_n\to0$。因此两端相等的长度集合有自然密度 $1-b_0-\delta=0.1470069241\ldots$。在该集合上，精确值为 $\lfloor\delta(n-1)\rfloor+1$。

## 单文件复算

在本目录执行以下命令即可复核主证明用到的有限有理不等式。该程序仅依赖 Python 标准库。

~~~text
python -I -S chen_lin_flip_threshold_certificate.py
python -I -S check_flip_finite_band.py
~~~

[主证书](chen_lin_flip_threshold_certificate.py)在只含这一份文件的临时目录以 Python 3.13.9 完整运行通过。其 SHA256 为 7a8f53946f0322e4b6c864539a3f257261986ef07409c484d1fd6314bf491ea0。高偏差路径检查有 75 个节点、38 个叶盒。三个参数区间的主证书分别访问 32、7326、722 个盒，端点核验分别访问 32、600、100 个盒。两个有理频率下，全部 8190 个不超过 12 条边的定向词均通过二阶系数对照。[原始运行收据](chen-lin-flip-certificate-receipt.txt)和[独立下界审计](flip-lower-independent.md)附后。

## 任意翻转词的 Lean 核验

令 $u,x,z$ 分别是常量与两个 Fourier 坐标。添一条符号为 $s$ 的弧时，它们变成 $(u-s\epsilon x,\ s(\epsilon u-\omega z),\ s\omega x)$。从 $(1,0,0)$ 出发，三个末态坐标都是关于 $\epsilon$ 的实多项式。对任意有限符号词和任意实数 $\omega$，[Lean 模块](FlipWindowCoefficient.lean)中的 second_coefficient_eq_phase_windows 证明 $[\epsilon^2]u$ 等于所有连续窗口的端点累计相位乘积乘以相应权重之和。windowWeight_closed 证明奇长度的权重为零，长度 $2k+2$ 的权重为 $-(-\omega^2)^k$。positive_window_strict_perturbation 进一步证明，若窗口和为正，则所有充分小的非零实数 $\epsilon$ 都满足 $u(\epsilon)>1$。

在工作区根目录执行以下 PowerShell 命令可复核。

~~~powershell
& '.oma/lake.ps1' env lean (Resolve-Path 'gold-research/tournaments/FlipWindowCoefficient.lean')
~~~

Lean 4.33.1 内核接受以上定理，每项仅依赖标准公理 propext、Classical.choice 和 Quot.sound。有限循环核产生该三维算子的 Fourier 计算、有限锦标赛的随机吹胀以及下界中的统一谱估计目前由数学稿与有理证书承担。[Lean 核验收据](flip-window-lean-audit.txt)
