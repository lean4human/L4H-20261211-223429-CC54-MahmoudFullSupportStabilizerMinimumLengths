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
    
    Theorem Five dot Three establishes the first minimum as $4$ for $q=2$ in all stabilizer dimensions. Its value $5$ for the second minimum applies to stabilizer dimension $\dim_{\mathbb F_2} C\le 3$. The general question ranges over all stabilizer dimensions.
