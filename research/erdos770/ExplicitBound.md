# Erdős 770 第三问的显式常数

记 $P(n)$ 为使 $p-1\mid n$ 的最大素数 $p$，并记 $h(n)$ 为使 $2^n-1,\ldots,m^n-1$ 的最大公约数等于 $1$ 的最小整数 $m>2$。对数均为自然对数。

**命题。** 采用 Lamzouri、Li、Soundararajan 的定理 1.1(2) 对素数模数的结论，则每个整数 $n\ge2$ 都满足
\[
P(n)\le h(n)\le\max\{P(n),\lfloor 4\log^2 n\rfloor\}.
\]
这个论证采用的解析输入原本以 Dirichlet GRH 为前提。显式常数 $4$ 的下述证明尚未在 Lean 中形式化。

## 一 反例必须满足的条件

下界由费马小定理给出。设 $M=\max\{P(n),\lfloor4\log^2 n\rfloor\}$，则 $M\ge3$。事实上 $P(2)=3$，而 $n\ge3$ 时 $4\log^2 n>4$。假定 $h(n)>M$。取一个整除上述 $M-1$ 个数的素数 $q$，则 $q>M$，否则取底数 $q$ 便矛盾。因为 $q>P(n)$，所以 $q-1\nmid n$。模 $q$ 的 $n$ 次单位根构成真子群 $H$，含有 $1,\ldots,M$，且 $|H|\le n$。

用已证明的初等界 $q>M^2$ 和 $M^2<2n$。简述如下。若 $q\le M^2$，取最小的正整数 $r<q$ 使其不属于 $H$。于是 $r>M$。写 $q=ar-b$，其中 $a=\lceil q/r\rceil\le M$，$0<b<r$。于是 $r=b/a$ 在模 $q$ 意义下属于 $H$，矛盾。在 $q>M^2$ 时，分子、分母均在 $[1,M]$ 内的既约分数都给出不同的群元素。非互素的有序对数严格小于
\[
M^2\left(\frac14+\sum_{j\ge1}\frac1{4j(j+1)}\right)=M^2/2,
\]
因为可按共同因子 $2$ 或 $2j+1$ 求和，并用 $(2j+1)^2>4j(j+1)$。因此 $M^2<2|H|\le2n$。

若 $3\le M\le512$，则
\[
\sqrt{M+1}>2\log n>4\log M-2\log 2.
\]
但 $4\log u-2\log2-\sqrt{u+1}$ 在这个区间两端皆为正，且导数 $4/u-1/(2\sqrt{u+1})$ 仅能从正变负。故 $M>512$。

因此 $q>3000$。因 $q$ 为素数且 $\log^2 q\le q$，LLS 定理给出不在 $H$ 中的素数 $\ell\le\log^2 q$。于是
\[
M<\log^2 q.
\]

## 二 用素数乘积的比值计数

令
\[
y=\tfrac12\log M,\quad x=e^y/(2y),\quad d=\lfloor x\rfloor,\quad
a=\lfloor d/2\rfloor,\quad b=d-a,\quad A=\pi(M).
\]
则 $y>3$，$x>3$。从不超过 $M$ 的素数中选出两个不交集合，大小分别为 $a,b$。把第一组的乘积除以第二组的乘积，所得模 $q$ 的元素属于 $H$。任意两个比值的交叉乘积均不超过
\[
M^d\le\exp(\sqrt M)<q.
\]
故模 $q$ 相等就意味着有理数相等。由于两组不交，唯一分解保证原来两个集合分别相等。这样
\[
n\ge |H|\ge\frac{A(A-1)\cdots(A-d+1)}{a!\,b!}.
\]
Rosser、Schoenfeld 的界 $\pi(u)>u/\log u$ 对 $u\ge17$ 成立，因此 $A>xe^y$，以上乘积中每个因子均大于 $x(e^y-1)$。利用 $\log(1-z)\ge-z/(1-z)$，得到
\[
\log n-\tfrac12\sqrt M
>d\log x-(x-d)y-\log(a!\,b!)-\frac d{e^y-1}.
\]
因 $e^y=\sqrt M>22$ 且 $y>3$，最后一项的绝对值不超过 $1/[2y(1-e^{-y})]<11/63$。

## 三 控制向下取整的损失

记 $Y(v)$ 为函数 $y\mapsto e^y/(2y)$ 在 $y>1$ 上的反函数。固定 $d$，当 $v$ 从 $x$ 增至 $d+1$ 时，
\[
\frac{d}{dv}\bigl(d\log v-(v-d)Y(v)\bigr)
=d/v-Y(v)-(v-d)Y'(v)<0.
\]
故上节的下界大于 $B_d-11/63$，其中
\[
B_d=d\log(d+1)-\log(\lfloor d/2\rfloor!\,\lceil d/2\rceil!)-Y(d+1).
\]
从 $d$ 增至 $d+1$ 时，阶乘之积增加的倍数为 $\lfloor d/2\rfloor+1\le(d+2)/2$。而
\[
Y'(v)=\frac{Y(v)}{v(Y(v)-1)}\le\frac{3}{2v}\quad(v\ge4).
\]
所以 $B_{d+1}-B_d\ge\log2-3/(2(d+1))>0$。

由 $Y(4)<3.27$ 和 $\log 2>0.693$，
\[
B_d-11/63\ge B_3-11/63
=5\log 2-Y(4)-11/63>1/50.
\]
另一方面
\[
\frac{\sqrt{M+1}-\sqrt M}{2}<\frac1{4\sqrt M}<1/88.
\]
因此 $\log n>\sqrt{M+1}/2$，与 $M\ge\lfloor4\log^2 n\rfloor$ 矛盾。证毕。

## 文献与核验范围

- [Lamzouri、Li、Soundararajan，定理 1.1(2)](https://arxiv.org/pdf/1309.3595) 提供真子群之外的素数界。此处未使用关于子群指数的渐近估计。
- [Rosser、Schoenfeld，1962](https://doi.org/10.1215/ijm/1255631807) 第 69 页推论 1 的式 (3.5) 提供素数计数下界。
- [senamakel 的 Erdős 770 项目](https://github.com/senamakel/erdos-770) 给出显式常数 $200$ 和 $420$，并将素数子集的乘积用于计数。本文使用两组素数乘积的比值，保留了 $\binom d a$ 倍的计数余量。
- [LLS 的外部形式化](https://github.com/senamakel/lls-grh/tree/649ccd812871bba1c41e7a9783ac267d4bdce574)。本地没有重建其解析证明，也未断言以上显式常数具有优先权。

数值界只需以下有理运算。由反双曲正切的级数，
\[
0.693<2\sum_{j=0}^4\frac{3^{-2j-1}}{2j+1}<\log 2
<2\sum_{j=0}^4\frac{3^{-2j-1}}{2j+1}+\frac{2\cdot 3^{-11}}{1-1/9}<0.7 .
\]
又有 $\sum_{k=0}^{10}(327/100)^k/k!>8(327/100)$，故 $Y(4)<3.27$。最终余量的下界满足 $5\cdot0.693-3.27-11/63-1/50=1/2520$。
