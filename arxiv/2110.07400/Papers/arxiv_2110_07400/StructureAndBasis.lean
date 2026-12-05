module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On the sum of the values of a
   polynomial at natural numbers which form a decreasing arithmetic progression",
   arXiv:2110.07400 (v1), https://arxiv.org/abs/2110.07400. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2110_07400.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Structure, Explicit Basis, Complement Subspace, and the Ibn al-Banna Method

This module formalizes the structural results on the polynomial progression-sum subspaces
$\mathscr{E}_d \subseteq \mathbb{R}[X]$ from Section 2 of Bakir Farhi, *"On the sum of the values
of a polynomial at natural numbers which form a decreasing arithmetic progression"*
(`arXiv:2110.07400v1`), together with the generalizability of the Ibn al-Banna method. All results
are proved under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2110.07400».progBasisElem`: the polynomial family
  $\binom{X + d}{d} (X + d)^k - \binom{X}{d} X^k \in \mathbb{R}[X]$ indexed by $k \in \mathbb{N}$.
* `Papers.«arxiv-2110.07400».progPolySubspaceLinearEquiv` and
  `Papers.«arxiv-2110.07400».progPolyBasis`: the linear isomorphism
  $\mathbb{R}[X] \simeq_{\mathbb{R}} \mathscr{E}_d$ and the explicit $\mathbb{R}$-linear basis of
  $\mathscr{E}_d$ ($d > 0$) formed by `progBasisElem d`.
* `Papers.«arxiv-2110.07400».stepTwoBasisElem`: the step-$2$ basis polynomials
  $e_k(X) = \binom{X + 2}{2} (X + 2)^k - \binom{X}{2} X^k$.

## Main Results

* Characterization of $\mathscr{E}_d$ ($d > 0$) as the image of `binomShiftDiff d`, together with
  the closed-form formulas $\sum_{k=1}^{\lfloor n/d \rfloor} P(n - k d) = \binom{n}{d} f(n)$ and
  $S_{P, d}(n) = \binom{n + d}{d} f(n + d)$:
  `shiftedProgSum_binomShiftDiff`, `progSum_binomShiftDiff`,
  `mem_progPolySubspace_iff_exists_binomShiftDiff`, `progPolySubspace_structure_and_tail_sum`.
* Exact degree formula $\deg P = d + \deg f - 1$ for $P = \binom{X + d}{d} f(X + d) -
  \binom{X}{d} f(X)$ ($d > 0$, $f \neq 0$), constancy of shift-periodic polynomials, and
  injectivity of `binomShiftDiffLinearMap d`:
  `natDegree_eq_zero_of_comp_X_add_C_eq_self`, `natDegree_binomShiftDiff`,
  `degree_binomShiftDiff`, `binomShiftDiffLinearMap_injective`.
* Explicit $\mathbb{R}$-basis of $\mathscr{E}_d$ ($d > 0$) and explicit step-$2$ computations for
  $e_0, e_1, e_2$, $X^2$, and $X^3 - \frac{1}{4}$:
  `linearIndependent_progBasisElem`, `span_range_progBasisElem`, `progPolyBasis`,
  `stepTwoBasisElem_zero`, `stepTwoBasisElem_one`, `stepTwoBasisElem_two`,
  `X_sq_eq_stepTwoBasisElem`, `X_cube_sub_quarter_eq_stepTwoBasisElem`,
  `X_cube_sub_quarter_mem_progPolySubspace_two`.
* Direct-sum complement $\mathscr{E}_d \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ and
  codimension $\mathrm{codim}_{\mathbb{R}[X]} \mathscr{E}_d = d - 1$:
  `isCompl_progPolySubspace_degreeLT`, `isCompl_progPolySubspace_degreeLE`,
  `finiteDimensional_quotient_progPolySubspace`, `codim_progPolySubspace`,
  `rank_quotient_progPolySubspace`.
* Generalizability of the Ibn al-Banna method for $d \ge 2$:
  `mem_progPolySubspace_iff_ibnAlBanna`, `progSum_eq_sum_range_of_ibnAlBanna`.
-/

public section

namespace Papers.arxiv_2110_07400

open Polynomial Finset

/-! ### Telescopic evaluation and characterization of $\mathscr{E}_d$ -/

/-- Partial telescopic sum along a decreasing arithmetic progression for
$P(X) = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$: when $q d \le n$,
$\sum_{k=1}^{q} P(n - k d) = \binom{n}{d} f(n) - \binom{n - q d}{d} f(n - q d)$. -/
private theorem sum_Icc_binomShiftDiff_nat (d : ℕ) (f : ℝ[X]) {n q : ℕ} (hq : q * d ≤ n) :
    (∑ k ∈ Icc 1 q, (binomShiftDiff d f).eval (((n - k * d : ℕ) : ℝ))) =
      (Nat.choose n d : ℝ) * f.eval (n : ℝ) -
        (Nat.choose (n - q * d) d : ℝ) * f.eval (((n - q * d : ℕ) : ℝ)) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hq' : q * d ≤ n := by
      calc
        q * d ≤ (q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ q)
        _ ≤ n := hq
    rw [sum_Icc_succ_top (Nat.succ_pos q), ih hq']
    have hstep : n - (q + 1) * d + d = n - q * d := by
      rw [Nat.succ_mul] at hq ⊢
      omega
    have heval := eval_binomShiftDiff_nat d f (n - (q + 1) * d)
    rw [hstep] at heval
    linarith

/-- Closed form for the strict tail progression sum of
$P(X) = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ in terms of `binomPoly d`:
$P(n - d) + P(n - 2d) + \dots = \binom{n}{d} f(n)$ for all $d > 0$ and $n \in \mathbb{N}$. -/
theorem shiftedProgSum_binomShiftDiff {d : ℕ} (hd : 0 < d) (f : ℝ[X]) (n : ℕ) :
    shiftedProgSum (binomShiftDiff d f) d n =
      (binomPoly d).eval (n : ℝ) * f.eval (n : ℝ) := by
  rw [shiftedProgSum_def, sum_Icc_binomShiftDiff_nat d f (Nat.div_mul_le_self n d)]
  have hr : n - n / d * d < d := by
    rw [Nat.mul_comm, ← Nat.mod_def]
    exact Nat.mod_lt n hd
  rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, sub_zero, eval_binomPoly_nat]

/-- Natural-number binomial coefficient version of `shiftedProgSum_binomShiftDiff`. -/
theorem shiftedProgSum_binomShiftDiff_eq_choose {d : ℕ} (hd : 0 < d) (f : ℝ[X]) (n : ℕ) :
    shiftedProgSum (binomShiftDiff d f) d n = (Nat.choose n d : ℝ) * f.eval (n : ℝ) := by
  rw [shiftedProgSum_binomShiftDiff hd, eval_binomPoly_nat]

/-- Closed form for the full decreasing arithmetic progression sum of
$P(X) = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$:
$S_{P, d}(n) = \binom{n + d}{d} f(n + d)$ for all $d > 0$ and $n \in \mathbb{N}$. -/
theorem progSum_binomShiftDiff {d : ℕ} (hd : 0 < d) (f : ℝ[X]) (n : ℕ) :
    progSum (binomShiftDiff d f) d n =
      (binomPoly d).eval (((n + d : ℕ) : ℝ)) * f.eval (((n + d : ℕ) : ℝ)) := by
  rw [← shiftedProgSum_add_step hd, shiftedProgSum_binomShiftDiff hd]

/-- Natural-number binomial coefficient version of `progSum_binomShiftDiff`. -/
theorem progSum_binomShiftDiff_eq_choose {d : ℕ} (hd : 0 < d) (f : ℝ[X]) (n : ℕ) :
    progSum (binomShiftDiff d f) d n =
      (Nat.choose (n + d) d : ℝ) * f.eval (((n + d : ℕ) : ℝ)) := by
  rw [progSum_binomShiftDiff hd, eval_binomPoly_nat]

/-- Every polynomial of the form $\binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ belongs to
$\mathscr{E}_d$ ($d > 0$). -/
theorem binomShiftDiff_mem_progPolySubspace {d : ℕ} (hd : 0 < d) (f : ℝ[X]) :
    binomShiftDiff d f ∈ progPolySubspace d := by
  rw [mem_progPolySubspace_iff]
  refine ⟨(binomPoly d).comp (X + C (d : ℝ)) * f.comp (X + C (d : ℝ)), fun n ↦ ?_⟩
  rw [progSum_binomShiftDiff hd]
  simp [eval_comp, Nat.cast_add]

/-- A real polynomial vanishing at $0, 1, \dots, d - 1$ is divisible by `descPochhammer ℝ d`. -/
private theorem descPochhammer_dvd_of_eval_eq_zero :
    ∀ {d : ℕ} {Q : ℝ[X]}, (∀ r : ℕ, r < d → Q.eval (r : ℝ) = 0) → descPochhammer ℝ d ∣ Q
  | 0, Q, _ => by
    rw [descPochhammer_zero]
    exact one_dvd Q
  | d + 1, Q, hQ => by
    obtain ⟨Q₀, hQ₀⟩ :=
      descPochhammer_dvd_of_eval_eq_zero (d := d) (Q := Q) fun r hr ↦ hQ r (Nat.lt_succ_of_lt hr)
    have hd : Q.eval (d : ℝ) = 0 := hQ d (Nat.lt_succ_self d)
    rw [hQ₀, eval_mul] at hd
    have hne : (descPochhammer ℝ d).eval (d : ℝ) ≠ 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hroot : Q₀.IsRoot (d : ℝ) := (mul_eq_zero.mp hd).resolve_left hne
    obtain ⟨f₀, hf₀⟩ := dvd_iff_isRoot.mpr hroot
    refine ⟨f₀, ?_⟩
    rw [descPochhammer_succ_right, hQ₀, hf₀]
    simp [mul_assoc]

/-- Structural characterization of $\mathscr{E}_d$ ($d > 0$): a real polynomial
$P \in \mathbb{R}[X]$ belongs to $\mathscr{E}_d$ if and only if
$P(X) = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ for some $f \in \mathbb{R}[X]$. -/
theorem mem_progPolySubspace_iff_exists_binomShiftDiff {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    P ∈ progPolySubspace d ↔ ∃ f : ℝ[X], P = binomShiftDiff d f := by
  constructor
  · intro hP
    obtain ⟨S, hS⟩ := mem_progPolySubspace_iff.mp hP
    have hvanish : ∀ r : ℕ, r < d → (S - P).eval (r : ℝ) = 0 := by
      intro r hr
      rw [eval_sub, ← hS r, progSum_of_lt hr, sub_self]
    obtain ⟨f₀, hf₀⟩ := descPochhammer_dvd_of_eval_eq_zero hvanish
    let f : ℝ[X] := (d.factorial : ℝ) • f₀
    have hSP : S - P = binomPoly d * f := by
      rw [hf₀, ← factorial_smul_binomPoly d]
      simp [f, smul_eq_C_mul, mul_assoc, mul_left_comm]
    have htail : ∀ n : ℕ, shiftedProgSum P d n = (binomPoly d).eval (n : ℝ) * f.eval (n : ℝ) := by
      intro n
      have h1 := progSum_eq_eval_add_shiftedProgSum P d n
      have h2 := hS n
      have h3 := congrArg (Polynomial.eval (n : ℝ)) hSP
      rw [eval_sub, eval_mul] at h3
      linarith
    have hfull : ∀ n : ℕ,
        progSum P d n =
          (binomPoly d).eval (((n + d : ℕ) : ℝ)) * f.eval (((n + d : ℕ) : ℝ)) := by
      intro n
      rw [← shiftedProgSum_add_step hd, htail (n + d)]
    refine ⟨f, eq_of_forall_nat_eval_eq fun n ↦ ?_⟩
    have h1 := progSum_eq_eval_add_shiftedProgSum P d n
    have h2 := htail n
    have h3 := hfull n
    rw [eval_binomShiftDiff]
    have hcast : ((n + d : ℕ) : ℝ) = (n : ℝ) + (d : ℝ) := Nat.cast_add n d
    rw [hcast] at h3
    linarith
  · rintro ⟨f, rfl⟩
    exact binomShiftDiff_mem_progPolySubspace hd f

/-- Submodule equality $\mathscr{E}_d = \mathrm{range}(\text{`binomShiftDiffLinearMap`} \; d)$ for
every positive integer $d$. -/
theorem progPolySubspace_eq_range_binomShiftDiffLinearMap {d : ℕ} (hd : 0 < d) :
    progPolySubspace d = LinearMap.range (binomShiftDiffLinearMap d) := by
  ext P
  rw [mem_progPolySubspace_iff_exists_binomShiftDiff hd, LinearMap.mem_range]
  simp only [binomShiftDiffLinearMap_apply, eq_comm]

/-- Combined statement of the main structural theorem for $\mathscr{E}_d$ ($d > 0$):
$P \in \mathscr{E}_d$ if and only if $P = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ for some
$f \in \mathbb{R}[X]$, and whenever this identity holds,
$\sum_{k=1}^{\lfloor n/d \rfloor} P(n - k d) = \binom{n}{d} f(n)$ for all $n \in \mathbb{N}$. -/
theorem progPolySubspace_structure_and_tail_sum {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    (P ∈ progPolySubspace d ↔ ∃ f : ℝ[X], P = binomShiftDiff d f) ∧
      (∀ f : ℝ[X], P = binomShiftDiff d f →
        ∀ n : ℕ, shiftedProgSum P d n = (binomPoly d).eval (n : ℝ) * f.eval (n : ℝ)) := by
  refine ⟨mem_progPolySubspace_iff_exists_binomShiftDiff hd P, ?_⟩
  rintro f rfl n
  exact shiftedProgSum_binomShiftDiff hd f n

/-! ### Exact degree of shifted differences and injectivity -/

/-- Exact degree of $Q(X + c) - Q(X)$ for a nonconstant polynomial $Q \in \mathbb{R}[X]$ and a
nonzero shift $c \in \mathbb{R}$:
$\mathrm{natDegree}(Q(X + c) - Q(X)) = \mathrm{natDegree}\, Q - 1$ and $Q(X + c) - Q(X) \neq 0$. -/
private theorem natDegree_comp_X_add_C_sub_self {Q : ℝ[X]} {c : ℝ}
    (hQ : 1 ≤ Q.natDegree) (hc : c ≠ 0) :
    Q.comp (X + C c) - Q ≠ 0 ∧ (Q.comp (X + C c) - Q).natDegree = Q.natDegree - 1 := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  set M := Q.natDegree
  have hdiff_eq : Q.comp (X + C c) - Q = taylor c Q - Q := by
    rw [taylor_apply]
  have hhigh : ∀ n : ℕ, M ≤ n → (Q.comp (X + C c) - Q).coeff n = 0 := by
    intro n hn
    rw [hdiff_eq, coeff_sub]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [coeff_taylor_natDegree, coeff_natDegree, sub_self]
    · have hgt' : (taylor c Q).natDegree < n := by rwa [natDegree_taylor]
      rw [coeff_eq_zero_of_natDegree_lt hgt', coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  have htop : (Q.comp (X + C c) - Q).coeff (M - 1) ≠ 0 := by
    rw [hdiff_eq, coeff_sub, taylor_coeff]
    set H : ℝ[X] := hasseDeriv (M - 1) Q
    have hH_deg : H.natDegree ≤ 1 := by
      have hle := natDegree_hasseDeriv_le Q (M - 1)
      change H.natDegree ≤ M - (M - 1) at hle
      omega
    have hH_eq : H = C (H.coeff 0) + C (H.coeff 1) * X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have hlt : H.natDegree < i + 1 + 1 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hlt]
    have hH0 : H.coeff 0 = Q.coeff (M - 1) := by
      simp [H, hasseDeriv_coeff]
    have hH1 : H.coeff 1 = (M : ℝ) * Q.coeff M := by
      have hm1 : 1 + (M - 1) = M := by omega
      have hsub1 : M - (M - 1) = 1 := by omega
      have hchooseM : M.choose (M - 1) = M := by
        rw [(Nat.choose_symm (Nat.sub_le M 1)).symm, hsub1, Nat.choose_one_right]
      have hcoeff : H.coeff 1 = ((1 + (M - 1)).choose (M - 1) : ℝ) * Q.coeff (1 + (M - 1)) :=
        hasseDeriv_coeff (k := M - 1) (f := Q) 1
      rw [hcoeff, hm1, hchooseM]
    rw [hH_eq, eval_add, eval_mul, eval_C, eval_C, eval_X, hH0, hH1, add_sub_cancel_left]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlc : Q.coeff M ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
    exact mul_ne_zero (mul_ne_zero hM0 hlc) hc
  have hne : Q.comp (X + C c) - Q ≠ 0 := by
    intro h0
    exact htop (by simp [h0])
  refine ⟨hne, le_antisymm ?_ (le_natDegree_of_ne_zero htop)⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  exact hhigh n (by omega)

/-- Any polynomial $Q \in \mathbb{R}[X]$ invariant under a nonzero translation $X \mapsto X + c$
is constant (`Q.natDegree = 0`). -/
theorem natDegree_eq_zero_of_comp_X_add_C_eq_self {Q : ℝ[X]} {c : ℝ}
    (hc : c ≠ 0) (h : Q.comp (X + C c) = Q) :
    Q.natDegree = 0 := by
  by_contra hpos
  have h1 : 1 ≤ Q.natDegree := by omega
  exact (natDegree_comp_X_add_C_sub_self h1 hc).1 (sub_eq_zero.mpr h)

/-- Degree bound $\deg(r(X + c) - r(X)) < n - 1$ whenever $n > 0$ and $\deg r < n$. -/
private theorem degree_comp_X_add_C_sub_lt {r : ℝ[X]} {n : ℕ} (hn : 0 < n) (c : ℝ)
    (hr : r ∈ Polynomial.degreeLT ℝ n) :
    r.comp (X + C c) - r ∈ Polynomial.degreeLT ℝ (n - 1) := by
  rw [Polynomial.mem_degreeLT] at hr ⊢
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hr1 : 1 ≤ r.natDegree
    · have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hr1
      have hrdeg : r.natDegree < n := (natDegree_lt_iff_degree_lt hr0).mpr hr
      obtain ⟨hne, hnd⟩ := natDegree_comp_X_add_C_sub_self hr1 hc
      have hlt_nat : r.natDegree - 1 < n - 1 := by omega
      rw [degree_eq_natDegree hne, hnd]
      exact WithBot.coe_lt_coe.mpr hlt_nat
    · have hr0 : r.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hr0]
      simp

/-- For $d > 0$ and $f \neq 0$, `binomShiftDiff d f` is nonzero. -/
theorem binomShiftDiff_ne_zero {d : ℕ} (hd : 0 < d) {f : ℝ[X]} (hf : f ≠ 0) :
    binomShiftDiff d f ≠ 0 := by
  set Q : ℝ[X] := binomPoly d * f
  have hQ_eq : binomShiftDiff d f = Q.comp (X + C (d : ℝ)) - Q := by
    simp [Q, binomShiftDiff_def, mul_comp]
  have hQ_deg : 1 ≤ Q.natDegree := by
    rw [natDegree_mul (binomPoly_ne_zero d) hf, natDegree_binomPoly]
    omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hQ_eq]
  exact (natDegree_comp_X_add_C_sub_self hQ_deg hd_ne).1

/-- Exact `natDegree` formula for `binomShiftDiff d f` when $d > 0$ and $f \neq 0$:
$\deg\left(\binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)\right) = d + \deg f - 1$. -/
theorem natDegree_binomShiftDiff {d : ℕ} (hd : 0 < d) {f : ℝ[X]} (hf : f ≠ 0) :
    (binomShiftDiff d f).natDegree = d + f.natDegree - 1 := by
  set Q : ℝ[X] := binomPoly d * f
  have hQ_eq : binomShiftDiff d f = Q.comp (X + C (d : ℝ)) - Q := by
    simp [Q, binomShiftDiff_def, mul_comp]
  have hQ_nd : Q.natDegree = d + f.natDegree := by
    rw [natDegree_mul (binomPoly_ne_zero d) hf, natDegree_binomPoly]
  have hQ_deg : 1 ≤ Q.natDegree := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hQ_eq, (natDegree_comp_X_add_C_sub_self hQ_deg hd_ne).2, hQ_nd]

/-- Exact `WithBot ℕ` degree formula for `binomShiftDiff d f` when $d > 0$ and $f \neq 0$. -/
theorem degree_binomShiftDiff {d : ℕ} (hd : 0 < d) {f : ℝ[X]} (hf : f ≠ 0) :
    (binomShiftDiff d f).degree = ((d + f.natDegree - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (binomShiftDiff_ne_zero hd hf), natDegree_binomShiftDiff hd hf]

/-- For every positive integer $d$, `binomShiftDiff d f = 0` holds if and only if $f = 0$. -/
@[simp]
theorem binomShiftDiff_eq_zero_iff {d : ℕ} (hd : 0 < d) {f : ℝ[X]} :
    binomShiftDiff d f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hf
  exact binomShiftDiff_ne_zero hd hf h

/-- The linear operator `binomShiftDiffLinearMap d` is injective for every $d > 0$. -/
theorem binomShiftDiffLinearMap_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (binomShiftDiffLinearMap d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, binomShiftDiffLinearMap_apply] at hf
  exact (binomShiftDiff_eq_zero_iff hd).mp hf

/-! ### Explicit basis of $\mathscr{E}_d$ and the step-$2$ example -/

/-- Explicit basis polynomial
$\binom{X + d}{d} (X + d)^k - \binom{X}{d} X^k \in \mathbb{R}[X]$ for $\mathscr{E}_d$. -/
noncomputable def progBasisElem (d k : ℕ) : ℝ[X] :=
  binomShiftDiff d (X ^ k)

/-- Unapplied unfolding equation for `progBasisElem`. -/
theorem progBasisElem_def (d k : ℕ) :
    progBasisElem d k = binomShiftDiff d (X ^ k) := by
  rfl

/-- Explicit polynomial expansion
`progBasisElem d k = (binomPoly d).comp (X + C d) * (X + C d) ^ k - binomPoly d * X ^ k`. -/
theorem progBasisElem_eq_sub (d k : ℕ) :
    progBasisElem d k =
      (binomPoly d).comp (X + C (d : ℝ)) * (X + C (d : ℝ)) ^ k - binomPoly d * X ^ k := by
  simp [progBasisElem, binomShiftDiff_def]

/-- Every basis polynomial `progBasisElem d k` belongs to $\mathscr{E}_d$ ($d > 0$). -/
theorem progBasisElem_mem_progPolySubspace {d : ℕ} (hd : 0 < d) (k : ℕ) :
    progBasisElem d k ∈ progPolySubspace d :=
  binomShiftDiff_mem_progPolySubspace hd (X ^ k)

/-- Exact degree of `progBasisElem d k` for $d > 0$:
$\deg(\text{`progBasisElem`} \; d \; k) = d + k - 1$. -/
@[simp]
theorem natDegree_progBasisElem {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (progBasisElem d k).natDegree = d + k - 1 := by
  rw [progBasisElem_def, natDegree_binomShiftDiff hd (pow_ne_zero k X_ne_zero), natDegree_X_pow]

/-- The family $(\binom{X + d}{d} (X + d)^k - \binom{X}{d} X^k)_{k \in \mathbb{N}}$ is
$\mathbb{R}$-linearly independent for every positive integer $d$. -/
theorem linearIndependent_progBasisElem {d : ℕ} (hd : 0 < d) :
    LinearIndependent ℝ (progBasisElem d) := by
  have hbas : LinearIndependent ℝ (fun k : ℕ ↦ (X ^ k : ℝ[X])) := by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (Polynomial.basisMonomials ℝ).linearIndependent
  have hcomp :
      progBasisElem d = (binomShiftDiffLinearMap d) ∘ (fun k : ℕ ↦ (X ^ k : ℝ[X])) := by
    funext k
    simp [progBasisElem_def]
  rw [hcomp]
  exact hbas.map' (binomShiftDiffLinearMap d)
    (LinearMap.ker_eq_bot.mpr (binomShiftDiffLinearMap_injective hd))

/-- The family $(\binom{X + d}{d} (X + d)^k - \binom{X}{d} X^k)_{k \in \mathbb{N}}$ spans
$\mathscr{E}_d$ over $\mathbb{R}$ for every positive integer $d$. -/
theorem span_range_progBasisElem {d : ℕ} (hd : 0 < d) :
    Submodule.span ℝ (Set.range (progBasisElem d)) = progPolySubspace d := by
  have hcomp :
      progBasisElem d = (binomShiftDiffLinearMap d) ∘ (fun k : ℕ ↦ (X ^ k : ℝ[X])) := by
    funext k
    simp [progBasisElem_def]
  have hrange :
      Set.range (progBasisElem d) =
        (binomShiftDiffLinearMap d) '' Set.range (fun k : ℕ ↦ (X ^ k : ℝ[X])) := by
    rw [hcomp, Set.range_comp]
  have hspanX : Submodule.span ℝ (Set.range (fun k : ℕ ↦ (X ^ k : ℝ[X]))) = ⊤ := by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (Polynomial.basisMonomials ℝ).span_eq
  rw [hrange, ← Submodule.map_span, hspanX, Submodule.map_top,
    progPolySubspace_eq_range_binomShiftDiffLinearMap hd]

/-- Linear equivalence $\mathbb{R}[X] \simeq_{\mathbb{R}} \mathscr{E}_d$ induced by
`binomShiftDiffLinearMap d` for $d > 0$. -/
noncomputable def progPolySubspaceLinearEquiv {d : ℕ} (hd : 0 < d) :
    ℝ[X] ≃ₗ[ℝ] progPolySubspace d :=
  (LinearEquiv.ofInjective (binomShiftDiffLinearMap d)
    (binomShiftDiffLinearMap_injective hd)).trans
    (LinearEquiv.ofEq _ _ (progPolySubspace_eq_range_binomShiftDiffLinearMap hd).symm)

/-- Unapplied unfolding equation for `progPolySubspaceLinearEquiv`. -/
theorem progPolySubspaceLinearEquiv_def {d : ℕ} (hd : 0 < d) :
    progPolySubspaceLinearEquiv hd =
      (LinearEquiv.ofInjective (binomShiftDiffLinearMap d)
        (binomShiftDiffLinearMap_injective hd)).trans
        (LinearEquiv.ofEq _ _ (progPolySubspace_eq_range_binomShiftDiffLinearMap hd).symm) := by
  rfl

@[simp, grind =]
theorem coe_progPolySubspaceLinearEquiv_apply {d : ℕ} (hd : 0 < d) (f : ℝ[X]) :
    (progPolySubspaceLinearEquiv hd f : ℝ[X]) = binomShiftDiff d f := by
  simp [progPolySubspaceLinearEquiv]

/-- Explicit $\mathbb{R}$-basis
$(\binom{X + d}{d} (X + d)^k - \binom{X}{d} X^k)_{k \in \mathbb{N}}$ for the subspace
$\mathscr{E}_d$ ($d > 0$). -/
noncomputable def progPolyBasis {d : ℕ} (hd : 0 < d) :
    Module.Basis ℕ ℝ (progPolySubspace d) :=
  (Polynomial.basisMonomials ℝ).map (progPolySubspaceLinearEquiv hd)

/-- Unapplied unfolding equation for `progPolyBasis`. -/
theorem progPolyBasis_def {d : ℕ} (hd : 0 < d) :
    progPolyBasis hd = (Polynomial.basisMonomials ℝ).map (progPolySubspaceLinearEquiv hd) := by
  rfl

@[simp, grind =]
theorem coe_progPolyBasis_apply {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (progPolyBasis hd k : ℝ[X]) = progBasisElem d k := by
  simp [progPolyBasis, coe_basisMonomials, monomial_one_right_eq_X_pow, progBasisElem_def]

/-- Step-$2$ basis polynomial $e_k(X) := \binom{X + 2}{2} (X + 2)^k - \binom{X}{2} X^k$. -/
noncomputable def stepTwoBasisElem (k : ℕ) : ℝ[X] :=
  progBasisElem 2 k

/-- Unapplied unfolding equation for `stepTwoBasisElem`. -/
theorem stepTwoBasisElem_def (k : ℕ) :
    stepTwoBasisElem k = progBasisElem 2 k := by
  rfl

/-- Explicit formula $\binom{X}{2} = \frac{1}{2} X (X - 1)$ in $\mathbb{R}[X]$. -/
private theorem binomPoly_two :
    binomPoly 2 = C (1 / 2 : ℝ) * X * (X - 1) := by
  rw [binomPoly_eq_inv_factorial_smul_descPochhammer, descPochhammer_succ_right,
    descPochhammer_one, smul_eq_C_mul]
  norm_num [Nat.factorial]
  ring

/-- Explicit computation $e_0(X) = 2 X + 1$. -/
theorem stepTwoBasisElem_zero :
    stepTwoBasisElem 0 = 2 * X + 1 := by
  rw [stepTwoBasisElem_def, progBasisElem_eq_sub, binomPoly_two]
  refine eq_of_forall_nat_eval_eq fun n ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X, eval_one,
    eval_ofNat, Nat.cast_ofNat]
  ring

/-- Explicit computation $e_1(X) = 3 X^2 + 4 X + 2$. -/
theorem stepTwoBasisElem_one :
    stepTwoBasisElem 1 = 3 * X ^ 2 + 4 * X + 2 := by
  rw [stepTwoBasisElem_def, progBasisElem_eq_sub, binomPoly_two]
  refine eq_of_forall_nat_eval_eq fun n ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X, eval_one,
    eval_ofNat, Nat.cast_ofNat]
  ring

/-- Explicit computation $e_2(X) = 4 X^3 + 9 X^2 + 10 X + 4$. -/
theorem stepTwoBasisElem_two :
    stepTwoBasisElem 2 = 4 * X ^ 3 + 9 * X ^ 2 + 10 * X + 4 := by
  rw [stepTwoBasisElem_def, progBasisElem_eq_sub, binomPoly_two]
  refine eq_of_forall_nat_eval_eq fun n ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X, eval_one,
    eval_ofNat, Nat.cast_ofNat]
  ring

/-- Decomposition $X^2 = \frac{1}{3}(e_1 - 2 e_0)$ in the step-$2$ basis. -/
theorem X_sq_eq_stepTwoBasisElem :
    (X ^ 2 : ℝ[X]) = (1 / 3 : ℝ) • (stepTwoBasisElem 1 - 2 • stepTwoBasisElem 0) := by
  rw [stepTwoBasisElem_one, stepTwoBasisElem_zero]
  refine eq_of_forall_nat_eval_eq fun n ↦ ?_
  simp only [eval_smul, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Decomposition $X^3 - \frac{1}{4} = \frac{1}{4}(e_2 - 3 e_1 + e_0)$ in the step-$2$ basis. -/
theorem X_cube_sub_quarter_eq_stepTwoBasisElem :
    (X ^ 3 - C (1 / 4 : ℝ) : ℝ[X]) =
      (1 / 4 : ℝ) • (stepTwoBasisElem 2 - 3 • stepTwoBasisElem 1 + stepTwoBasisElem 0) := by
  rw [stepTwoBasisElem_two, stepTwoBasisElem_one, stepTwoBasisElem_zero]
  refine eq_of_forall_nat_eval_eq fun n ↦ ?_
  simp only [eval_smul, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Membership $X^3 - \frac{1}{4} \in \mathscr{E}_2$ deduced from its expansion in
$(e_k)_{k \ge 0}$. -/
theorem X_cube_sub_quarter_mem_progPolySubspace_two :
    (X ^ 3 - C (1 / 4 : ℝ) : ℝ[X]) ∈ progPolySubspace 2 := by
  rw [X_cube_sub_quarter_eq_stepTwoBasisElem, ← Nat.cast_smul_eq_nsmul ℝ]
  have hd : 0 < 2 := by decide
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
  · exact progBasisElem_mem_progPolySubspace hd 2
  · exact Submodule.smul_mem _ _ (progBasisElem_mem_progPolySubspace hd 1)
  · exact progBasisElem_mem_progPolySubspace hd 0

/-! ### Complement subspace $\mathbb{R}_{d - 2}[X]$ and codimension of $\mathscr{E}_d$ -/

/-- Scaling $X \mapsto c X$ preserves membership in `Polynomial.degreeLT ℝ n`. -/
private theorem comp_C_mul_X_mem_degreeLT {r : ℝ[X]} {n : ℕ} (c : ℝ)
    (hr : r ∈ Polynomial.degreeLT ℝ n) :
    r.comp (C c * X) ∈ Polynomial.degreeLT ℝ n := by
  rw [Polynomial.mem_degreeLT] at hr ⊢
  by_cases h0 : r.comp (C c * X) = 0
  · simp [h0]
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact h0 (by simp)
    have hle_CX : (C c * X : ℝ[X]).natDegree ≤ 1 := by
      calc
        (C c * X : ℝ[X]).natDegree ≤ (C c).natDegree + (X : ℝ[X]).natDegree := natDegree_mul_le
        _ = 1 := by simp
    have hnd : (r.comp (C c * X)).natDegree ≤ r.natDegree := by
      calc
        (r.comp (C c * X)).natDegree ≤ r.natDegree * (C c * X).natDegree := natDegree_comp_le
        _ ≤ r.natDegree * 1 := Nat.mul_le_mul_left r.natDegree hle_CX
        _ = r.natDegree := Nat.mul_one r.natDegree
    have hdeg : (r.comp (C c * X)).degree ≤ r.degree := by
      rw [degree_eq_natDegree h0, degree_eq_natDegree hr0]
      exact WithBot.coe_le_coe.mpr hnd
    exact hdeg.trans_lt hr

/-- Disjointness $\mathscr{E}_d \cap \mathbb{R}_{d - 2}[X] = \{0\}$ for every positive integer $d$.
-/
theorem disjoint_progPolySubspace_degreeLT {d : ℕ} (hd : 0 < d) :
    Disjoint (progPolySubspace d) (Polynomial.degreeLT ℝ (d - 1)) := by
  rw [Submodule.disjoint_def]
  intro P hP hdeg
  obtain ⟨f, rfl⟩ := (mem_progPolySubspace_iff_exists_binomShiftDiff hd P).mp hP
  by_contra hne
  have hf : f ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  rw [Polynomial.mem_degreeLT, degree_binomShiftDiff hd hf] at hdeg
  have hlt : d + f.natDegree - 1 < d - 1 := WithBot.coe_lt_coe.mp hdeg
  omega

/-- Spanning $\mathscr{E}_d + \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ for every positive integer $d$,
proved via Euclidean division of an antidifference of $P(d X)$ by $\binom{d X}{d}$. -/
theorem codisjoint_progPolySubspace_degreeLT {d : ℕ} (hd : 0 < d) :
    Codisjoint (progPolySubspace d) (Polynomial.degreeLT ℝ (d - 1)) := by
  rw [codisjoint_iff, eq_top_iff]
  intro P _
  rw [Submodule.mem_sup]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨Pstar, hPstar⟩ := exists_comp_X_add_one_sub_eq (P.comp (C (d : ℝ) * X))
  let B : ℝ[X] := (binomPoly d).comp (C (d : ℝ) * X)
  have hB_def : B = (binomPoly d).comp (C (d : ℝ) * X) := rfl
  have hB_deg : B.degree = d := by
    have hCX_deg : (C (d : ℝ) * X).degree = 1 := by
      rw [degree_C_mul hd_ne, degree_X]
    have hCX_pos : (0 : WithBot ℕ) < (C (d : ℝ) * X).degree := by
      rw [hCX_deg]
      decide
    rw [hB_def, degree_comp hCX_pos, degree_binomPoly, hCX_deg, mul_one]
  have hB_ne : B ≠ 0 := by
    rw [← degree_ne_bot, hB_deg]
    exact WithBot.coe_ne_bot
  let q : ℝ[X] := Pstar / B
  let r : ℝ[X] := Pstar % B
  have hdiv : B * q + r = Pstar := EuclideanDomain.div_add_mod Pstar B
  have hr_deg : r ∈ Polynomial.degreeLT ℝ d := by
    rw [Polynomial.mem_degreeLT, ← hB_deg]
    exact Polynomial.degree_mod_lt Pstar hB_ne
  let invX : ℝ[X] := C ((d : ℝ)⁻¹) * X
  let f : ℝ[X] := q.comp invX
  have hf_def : f = q.comp invX := rfl
  let rScaled : ℝ[X] := r.comp invX
  have hrScaled_def : rScaled = r.comp invX := rfl
  let Q : ℝ[X] := binomShiftDiff d f
  let R : ℝ[X] := rScaled.comp (X + C (d : ℝ)) - rScaled
  refine ⟨Q, binomShiftDiff_mem_progPolySubspace hd f, R, ?_, ?_⟩
  · exact degree_comp_X_add_C_sub_lt hd (d : ℝ) (comp_C_mul_X_mem_degreeLT ((d : ℝ)⁻¹) hr_deg)
  · have hmul_inv : (C (d : ℝ) * X).comp invX = X := by
      simp only [invX, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hd_ne, C_1, one_mul]
    have hshift_inv : (X + 1 : ℝ[X]).comp invX = invX.comp (X + C (d : ℝ)) := by
      simp only [invX, add_comp, mul_comp, C_comp, X_comp, one_comp, mul_add,
        ← C_mul, inv_mul_cancel₀ hd_ne, C_1]
    have hB_inv : B.comp invX = binomPoly d := by
      rw [hB_def, comp_assoc, hmul_inv, comp_X]
    have hB_shift_inv : (B.comp (X + 1)).comp invX = (binomPoly d).comp (X + C (d : ℝ)) := by
      rw [comp_assoc, hshift_inv, ← comp_assoc, hB_inv]
    have hq_shift_inv : (q.comp (X + 1)).comp invX = f.comp (X + C (d : ℝ)) := by
      rw [hf_def, comp_assoc, hshift_inv, ← comp_assoc]
    have hr_shift_inv : (r.comp (X + 1)).comp invX = rScaled.comp (X + C (d : ℝ)) := by
      rw [hrScaled_def, comp_assoc, hshift_inv, ← comp_assoc]
    have hPdX :
        P.comp (C (d : ℝ) * X) =
          (B.comp (X + 1) * q.comp (X + 1) - B * q) + (r.comp (X + 1) - r) := by
      rw [← hPstar, ← hdiv]
      simp only [add_comp, mul_comp]
      ring
    have hP_eq := congrArg (fun S : ℝ[X] ↦ S.comp invX) hPdX
    rw [comp_assoc, hmul_inv, comp_X] at hP_eq
    simpa [Q, R, binomShiftDiff_def, add_comp, sub_comp, mul_comp, hB_inv, hB_shift_inv,
      hq_shift_inv, hr_shift_inv] using hP_eq.symm

/-- For every positive integer $d$, $\mathbb{R}_{d - 2}[X]$ (represented uniformly as
`Polynomial.degreeLT ℝ (d - 1)`, with $\mathbb{R}_{-1}[X] = \{0\}$ at $d = 1$) is a direct-sum
complement of $\mathscr{E}_d$ in $\mathbb{R}[X]$:
$\mathscr{E}_d \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$. -/
theorem isCompl_progPolySubspace_degreeLT {d : ℕ} (hd : 0 < d) :
    IsCompl (progPolySubspace d) (Polynomial.degreeLT ℝ (d - 1)) :=
  ⟨disjoint_progPolySubspace_degreeLT hd, codisjoint_progPolySubspace_degreeLT hd⟩

/-- Explicit `Polynomial.degreeLE ℝ (d - 2)` formulation of
$\mathscr{E}_d \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ for every integer $d \ge 2$. -/
theorem isCompl_progPolySubspace_degreeLE {d : ℕ} (hd : 2 ≤ d) :
    IsCompl (progPolySubspace d) (Polynomial.degreeLE ℝ ((d - 2 : ℕ) : WithBot ℕ)) := by
  rw [← degreeLT_pred_eq_degreeLE hd]
  exact isCompl_progPolySubspace_degreeLT (by omega)

/-- The quotient space $\mathbb{R}[X] / \mathscr{E}_d$ is finite-dimensional over $\mathbb{R}$ for
every positive integer $d$. -/
theorem finiteDimensional_quotient_progPolySubspace {d : ℕ} (hd : 0 < d) :
    FiniteDimensional ℝ (ℝ[X] ⧸ progPolySubspace d) :=
  finiteDimensional_quotient_of_isCompl_degreeLT (isCompl_progPolySubspace_degreeLT hd)

/-- The codimension of $\mathscr{E}_d$ in $\mathbb{R}[X]$ is $d - 1$ for every positive integer $d$.
-/
theorem codim_progPolySubspace {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (ℝ[X] ⧸ progPolySubspace d) = d - 1 :=
  finrank_quotient_of_isCompl_degreeLT (isCompl_progPolySubspace_degreeLT hd)

/-- Cardinal rank formulation of $\mathrm{codim}_{\mathbb{R}[X]} \mathscr{E}_d = d - 1$ for $d > 0$.
-/
theorem rank_quotient_progPolySubspace {d : ℕ} (hd : 0 < d) :
    Module.rank ℝ (ℝ[X] ⧸ progPolySubspace d) = (d - 1 : ℕ) :=
  rank_quotient_of_isCompl_degreeLT (isCompl_progPolySubspace_degreeLT hd)

/-! ### Generalizability of the Ibn al-Banna method -/

/-- Closed-form reduction of $S_{P, d}(n)$ when $P$ admits an Ibn al-Banna decomposition
$P(X) = \sum_{k=0}^{d-1} \alpha(X - k)$ with $\alpha(-1) = \dots = \alpha(-(d - 1)) = 0$:
$S_{P, d}(n) = \sum_{k=0}^{n} \alpha(k)$ for all $n \in \mathbb{N}$. -/
theorem progSum_eq_sum_range_of_ibnAlBanna {d : ℕ} (hd : 0 < d) {P α : ℝ[X]}
    (hvanish : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → α.eval (-(k : ℝ)) = 0)
    (hdecomp : P = ∑ k ∈ range d, α.comp (X - C (k : ℝ))) (n : ℕ) :
    progSum P d n = ∑ k ∈ range (n + 1), α.eval (k : ℝ) := by
  refine progSum_eq_sum_range_of_vanish_neg (α := fun x : ℝ ↦ α.eval x) hd
    (fun x ↦ ?_) (fun j hj1 hj2 ↦ ?_) n
  · rw [hdecomp]
    change (evalRingHom x) (∑ k ∈ range d, α.comp (X - C (k : ℝ))) = _
    rw [map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [eval_comp]
  · exact hvanish j hj1 (by omega)

/-- Generalizability of the Ibn al-Banna method for every positive integer $d$:
$P \in \mathscr{E}_d$ if and only if there exists $\alpha \in \mathbb{R}[X]$ satisfying
$\alpha(-1) = \alpha(-2) = \dots = \alpha(-d + 1) = 0$ and
$P(X) = \sum_{k=0}^{d-1} \alpha(X - k)$. -/
theorem mem_progPolySubspace_iff_ibnAlBanna_of_pos {d : ℕ} (hd : 0 < d) (P : ℝ[X]) :
    P ∈ progPolySubspace d ↔
      ∃ α : ℝ[X],
        (∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → α.eval (-(k : ℝ)) = 0) ∧
          P = ∑ k ∈ range d, α.comp (X - C (k : ℝ)) := by
  constructor
  · intro hP
    obtain ⟨f, rfl⟩ := (mem_progPolySubspace_iff_exists_binomShiftDiff hd P).mp hP
    set Q : ℝ[X] := binomPoly d * f
    let α : ℝ[X] := Q.comp (X + C (d : ℝ)) - Q.comp (X + C ((d : ℝ) - 1))
    refine ⟨α, ?_, ?_⟩
    · intro k hk1 hk2
      have hk_lt : k < d := by omega
      have h1 : (-(k : ℝ)) + (d : ℝ) = ((d - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hk_lt)]
        ring
      have h2 : (-(k : ℝ)) + ((d : ℝ) - 1) = ((d - 1 - k : ℕ) : ℝ) := by
        have hle1 : 1 ≤ d := hd
        rw [Nat.cast_sub hk2, Nat.cast_sub hle1, Nat.cast_one]
        ring
      have hlt1 : d - k < d := by omega
      have hlt2 : d - 1 - k < d := by omega
      have hQ1 : Q.eval (((d - k : ℕ) : ℝ)) = 0 := by
        simp [Q, eval_binomPoly_of_lt hlt1]
      have hQ2 : Q.eval (((d - 1 - k : ℕ) : ℝ)) = 0 := by
        simp [Q, eval_binomPoly_of_lt hlt2]
      simp [α, eval_comp, h1, h2, hQ1, hQ2]
    · have hshift : ∀ a b : ℝ, X - C a + C b = X + C (b - a) := fun a b ↦ by
        rw [sub_eq_add_neg, add_assoc, ← C_neg, ← C_add]
        congr 2
        ring
      have hterm : ∀ k : ℕ,
          α.comp (X - C (k : ℝ)) =
            Q.comp (X + C ((d : ℝ) - (k : ℝ))) -
              Q.comp (X + C ((d : ℝ) - (((k + 1 : ℕ) : ℝ)))) := by
        intro k
        simp only [α, sub_comp, comp_assoc, add_comp, X_comp, C_comp, hshift, Nat.cast_add,
          Nat.cast_one]
        have hsub_eq : (d : ℝ) - 1 - (k : ℝ) = (d : ℝ) - ((k : ℝ) + 1) := by ring
        rw [hsub_eq]
      have htel : ∀ m : ℕ,
          (∑ k ∈ range m, α.comp (X - C (k : ℝ))) =
            Q.comp (X + C (d : ℝ)) - Q.comp (X + C ((d : ℝ) - (m : ℝ))) := by
        intro m
        induction m with
        | zero =>
          simp
        | succ m ih =>
          rw [sum_range_succ, ih, hterm m]
          ring
      rw [htel d, sub_self, C_0, add_zero, comp_X]
      simp [Q, binomShiftDiff_def, mul_comp]
  · rintro ⟨α, hvanish, hdecomp⟩
    rw [mem_progPolySubspace_iff]
    obtain ⟨S, hS⟩ := exists_eval_eq_sum_range_succ α
    exact ⟨S, fun n ↦ (progSum_eq_sum_range_of_ibnAlBanna hd hvanish hdecomp n).trans (hS n)⟩

/-- Generalizability of the Ibn al-Banna method: for every integer $d \ge 2$, a real polynomial
$P \in \mathbb{R}[X]$ belongs to $\mathscr{E}_d$ if and only if there exists
$\alpha \in \mathbb{R}[X]$ vanishing at $-1, -2, \dots, -(d - 1)$ such that
$P(X) = \alpha(X) + \alpha(X - 1) + \dots + \alpha(X - d + 1)$. -/
theorem mem_progPolySubspace_iff_ibnAlBanna {d : ℕ} (hd : 2 ≤ d) (P : ℝ[X]) :
    P ∈ progPolySubspace d ↔
      ∃ α : ℝ[X],
        (∀ k : ℕ, 1 ≤ k → k ≤ d - 1 → α.eval (-(k : ℝ)) = 0) ∧
          P = ∑ k ∈ range d, α.comp (X - C (k : ℝ)) :=
  mem_progPolySubspace_iff_ibnAlBanna_of_pos (by omega) P

end Papers.arxiv_2110_07400
