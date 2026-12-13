# Chen–Lin 问题 6.2 · 证明与复核

Hao Chen 和 Yupeng Lin 求出问题 6.2 的精确值时，就已经完成了自己的 Lean 4 证明。数学解答与 Lean 形式化均由两位原作者在先完成。本项目在不知道他们这两项工作的情况下独立得到同一结果，并自行编写和核验了另一份 Lean 4 证明。2026 年 12 月 3 日，Hao Chen 公开上传了作者自己的 Lean 4 证明和论文草稿。 [作者的公开提交](https://github.com/mathsch1997/Mathematics-proofs-leans/commit/1ecbe948292030678eedc4f56d781ca6c966455e)

给一条有 \(n\) 条边的路径定向。相邻两条边在路径上的方向不同就算一次翻转。令 \(f(n)\) 是最大的整数 \(m\in[0,n]\)，使每一种少于 \(m\) 次翻转的定向在每个有限锦标赛中的同态密度都至多为 \(2^{-n}\)。本稿证明

\[
 f(n)=\frac{1-4/\pi^2}{2}\,n+O(1).
\]

因此原文问题 6.2 所问的下极限为 \(0.297357632715\ldots\)，且极限存在。对每个 \(n\ge2\)，证明还将 \(f(n)\) 限制在至多两个相邻整数内。全部来源和量词见 [Chen–Lin 原文第 6 节](https://arxiv.org/html/2609.14655v1#S6)。问题 6.1 所问的极限存在性已有两份证明。[trureturing 的形式化](https://www.trureturing.org/research/chen-lin-2026-question-6-1-flip-threshold-limit/) · [Ma 与 Zhang 的 Zenodo 笔记](https://doi.org/10.5281/zenodo.24485687)

## 阅读

- [英文证明稿](chen-lin-flip-threshold.pdf) 给出上下界、对所有宿主与所有长度的归约和有限计算的判据。[可编辑 TeX 稿](chen-lin-flip-threshold.tex)
- [中文推导](flip-limit-exact.md) 给出短段、长尾、两个端点和有限长度误差的细节。上界通过有限循环宿主构造反例，下界控制任意同向路径段的算子范数。
- [上界的另一种构造与核对](flip-upper-independent.md) 和[下界的独立复核](flip-lower-independent.md) 记录了重新推导和重新编程的范围。

## 复算

解压 ZIP，在本目录用 Python 3.13 运行以下命令。四个入口各自只依赖 Python 标准库。程序使用有理数区间并打开断言。

~~~text
python -I -S chen_lin_flip_threshold_certificate.py
python -I -S check_flip_finite_band.py
python -I -S check_flip_upper.py
python -I -S verify_flip_lower_independent.py
~~~

第一条校验 38 个高方差闭盒，对有限长度和长尾的主比较共执行 8080 次区间检查，另检验 732 个端点区间，并在两个有理频率上逐一核对长度 1 至 12 的 8190 个方向词。最后一行为 `All certificate assertions passed.`。[主程序运行回执](chen-lin-flip-certificate-receipt.txt)

第二条补验 \(2\le n\le99\) 的全部 98 个反例见证；\(n\ge100\) 的构造用正文中的统一误差界。第三条用有限维多项式递推直接计算上界的二阶系数。第四条独立实现了下界的高方差比较与全部 632 个小中方差区间的无限长尾阈值。有限 Gram 矩阵部分复核了推导并重跑原实现。

上界中的任意有限方向词公式、奇偶窗口系数，以及正二阶系数推出足够小的非零实扰动均违反上界，已由 Lean 4.33.1 核验。在匹配的 Mathlib 工程执行 `lake env lean FlipWindowCoefficient.lean`。精确下极限的完整形式证明可由[独立单文件及内核回执](https://github.com/SRestia/chen-lin-flip-threshold/blob/main/submission/REBUILD.md)复建。[Lean 源码](FlipWindowCoefficient.lean) · [内核回执](flip-window-lean-audit.txt)

SRestia 曾提交建题提案 #185716，后主动撤回，提案关闭且未合并。记录中有草案陈述、两种翻转定义的等价证明，以及上游检查器在本地提案分支接受该草案证明的回执。[已撤回的提案](https://github.com/lefttosolve2/open-math-agents/pull/185716) · [草案与检查回执](submission/review/README.md)

这是用于外部审读的本地研究稿。清单中另有一道询问每一棵无向树是否都存在合适定向的猜想，其一般情形仍然开放。ZIP 内的 `SHA256SUMS.txt` 可核对每个归档文件的内容。

## 本项目中的难度评级

在我们的项目中，这道题评为 **58/120，第 3-high 层**。原作者在先解决，我们的工作是独立再发现。

**评分方法。** 分数评的是题目本身的难度，按题目被解决之前的状态估计，不因后来出现的新工具（包括我们自己的方法）或我们解题的快慢而降低；属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |
