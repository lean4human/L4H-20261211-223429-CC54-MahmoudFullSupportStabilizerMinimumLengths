# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum lengths of full-support stabilizer counterexamples

## Original statement

    For every prime power $q$, determine the following two minimum positive lengths for full-support stabilizer codes over the alphabet $A_q=\mathbb F_q^2$.
    
    1. The least $n$ for which there are full-support, trace-symplectically self-orthogonal additive codes $C,D\le A_q^n$ and a Hamming-weight-preserving additive bijection $f:C\to D$ that extends to no monomial transformation of $A_q^n$.
    2. The least $n$ for which there are full-support, trace-symplectically self-orthogonal additive codes $C,D\le A_q^n$ that admit a Hamming-weight-preserving additive bijection and for which no monomial transformation of $A_q^n$ maps $C$ onto $D$.
    
    Give a uniform rule, such as an explicit formula or a terminating algorithm, that takes $q$ and returns both lengths. For each output, prove that a witness exists at that length and that every smaller positive length lacks the corresponding witness.

## Source or original work

    Ali Assem Mahmoud. Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes. arXiv version one, 2026. Page Twelve, Section Six dot Two, item Two, final sentence. The definitions are on pages Five and Six, and the binary results are in Theorem Five dot Three.

## Definitions and assumptions

    Write $q=p^r$ with $p$ prime and $r\ge 1$. The codes and the bijection are additive, equivalently $\mathbb F_p$-linear. A code is full-support if for every coordinate $i$ it contains a word $u$ with $u_i\ne 0$. Both codes must satisfy this condition. The Hamming weight of $u$ is the number of its nonzero coordinates, and the bijection preserves this weight for every codeword.
    
    For words $u=((a_i,b_i))_{i=1}^n$ and $v=((a'_i,b'_i))_{i=1}^n$, the trace-symplectic pairing is
    $$
    \langle u,v\rangle=\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}
    \left(\sum_{i=1}^n(a_i b'_i-a'_i b_i)\right).
    $$
    Self-orthogonality requires this pairing to vanish on all pairs of words in each code. A monomial transformation sends $u$ to $(\tau_i(u_{\pi^{-1}(i)}))_{i=1}^n$, where $\pi\in S_n$ and $\tau_i\in\operatorname{Sp}(2,q)=\operatorname{SL}(2,q)$.
    
    For $q=2$, part one of Theorem Five dot Three establishes that the minimum length of a non-extendable isometry, taken over full-support codes with no restriction on stabilizer dimension, is $4$. Its value $5$ for the second minimum applies to stabilizer dimension $\dim_{\mathbb F_2} C\le 3$. The general question ranges over all stabilizer dimensions.

## Source attribution

Authors: Ali Assem Mahmoud

Location: Page Twelve, Section Six dot Two, item Two, final sentence

Ali Assem Mahmoud posed the general full-support question. In Theorem Five dot Three he determined the binary minimum for a non-extendable isometry over all stabilizer dimensions and the binary minimum for a monomially inequivalent pair within stabilizer dimension at most three.

Previous manuscript commit: `1116c994ff2de3d9aa93981319d9e19133e3a68e`

## 中文题面

对每个素数幂 $q$，以 $A_q=\mathbb F_q^2$ 为字母表，确定全支撑稳定子码的下列两个最小正长度。

1. 求最小的 $n$，使得存在两个全支撑且关于迹辛型自正交的加性码 $C,D\le A_q^n$，以及保持汉明重量的加性双射 $f:C\to D$，且 $f$ 无法扩张为 $A_q^n$ 的单项变换。
2. 求最小的 $n$，使得存在两个全支撑且关于迹辛型自正交的加性码 $C,D\le A_q^n$，两者之间有保持汉明重量的加性双射，并且 $A_q^n$ 的任何单项变换都无法将 $C$ 映为 $D$。

给出一条以 $q$ 为输入并返回这两个长度的统一规则，例如显式公式或停机算法。对每个输出，证明该长度有相应的见证，且所有更小的正长度均无相应的见证。

## 中文假设

写 $q=p^r$，其中 $p$ 为素数，$r\ge 1$。码与双射都要求加性，等价于 $\mathbb F_p$-线性。全支撑指每个坐标 $i$ 都有一个码字 $u$ 满足 $u_i\ne 0$，两侧的码都须满足此条件。码字 $u$ 的汉明重量为其非零坐标数，双射应保持每个码字的重量。

对码字 $u=((a_i,b_i))_{i=1}^n$ 和 $v=((a'_i,b'_i))_{i=1}^n$，迹辛配对定义为
$$
\langle u,v\rangle=\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}
\left(\sum_{i=1}^n(a_i b'_i-a'_i b_i)\right).
$$
自正交指同一码内任意两个码字的配对均为零。单项变换将 $u$ 映为 $(\tau_i(u_{\pi^{-1}(i)}))_{i=1}^n$，其中 $\pi\in S_n$，$\tau_i\in\operatorname{Sp}(2,q)=\operatorname{SL}(2,q)$。

定理五点三第一部分证明，当 $q=2$ 时，在不限制稳定子维数的全支撑码中取最小值，不可扩张等距映射的最小长度为 $4$。定理给出的第二个最小长度 $5$ 适用于稳定子维数 $\dim_{\mathbb F_2} C\le 3$ 的情形。一般问题涵盖所有稳定子维数。
