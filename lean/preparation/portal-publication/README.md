# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Verhagen–Tomamichel–Haapasalo’s monotonicity question for endpoint homomorphisms of everywhere-overlapping flat pairs

## Original statement

    On an everywhere-overlapping flat pair $x$, let $p_i=\|u_i\|^2$ and $q_i=\|v_i\|^2$. For each nonzero block put $r_i=|\langle u_i,v_i\rangle|^2/(p_iq_i)$. Consider the homomorphisms of the forms in Eqs. (84) and (85)
    $$
    \Phi_{\alpha,z}(x)=\sum_{i:\,p_iq_i>0} p_i^\alpha q_i^{1-\alpha}r_i^z,
    \qquad
    \Phi_z^{\mathbb{T}}(x)=\max_{i:\,p_iq_i>0} r_i^z.
    $$
    A zero block contributes zero, and the tropical maximum is zero when there are no nonzero blocks.
    
    Remark 15 asks about the monotonicity of these maps under the channel preorder. The authors propose that all of the following failures occur.
    
    1. For every $\alpha\in\{0,1\}$ and every real $z<1$ with $z\ne 0$, $\Phi_{\alpha,z}$ fails monotonicity both into $\mathbb{R}_+$ and into $\mathbb{R}_+^{\mathrm{op}}$.
    2. For every real $z<0$, $\Phi_z^{\mathbb{T}}$ fails monotonicity into $\mathbb{T}\mathbb{R}_+$ with its usual order.
    
    At $z=0$ the two real endpoint formulas give $\operatorname{tr} B$ and $\operatorname{tr} A$, respectively. A trace-preserving channel leaves these values equal on the input and output.

## Source or original work

    Frits Verhagen, Marco Tomamichel and Erkka Haapasalo, Conditions for Large-Sample Majorization of Pairs of Flat States in Terms of α-z Relative Entropies, arXiv:2507.07520v3 (23 April 2026). §4.3, Remark 15, pp. 21–22, especially the first paragraph on p. 21. The domain and preorder are in §4.1, pp. 9–10, Eqs. (30)–(37). The map formulas are in Eqs. (84)–(85), pp. 16–17, with the zero-block convention in Remark 14.

## Definitions and assumptions

    Write $x=(A,B)$ for a pair of positive semidefinite matrices on a finite-dimensional complex Hilbert space $\bigoplus_i H_i$, with $A=\bigoplus_i u_i u_i^*$ and $B=\bigoplus_i v_i v_i^*$. The pair is everywhere overlapping if in each block $\langle u_i,v_i\rangle\ne 0$ or $u_i=v_i=0$. Both input and output pairs must satisfy this condition. Their dimensions and block decompositions may vary, and their traces need not be one.
    
    For $y=(C,D)$, write $x\succeq y$ if one completely positive trace-preserving linear map $E$ satisfies $E(A)=C$ and $E(B)=D$. Monotonicity in the usual order means $\Phi(y)\le\Phi(x)$ whenever $x\succeq y$. In the opposite order it means $\Phi(x)\le\Phi(y)$.
    
    These block decompositions are representatives of $\mathcal{S}_{\mathrm{e.o.}}$ under the equivalence in Eq. (36). An empty decomposition also represents the zero pair.
