module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_04059.RationalDarboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Generalized Crum Formula, Nonvanishing Wronskians, and Permutation Invariance

This module proves the generalized Crum Wronskian formula (`Section 2`, Theorem 2.7,
Lemmas 2.9–2.10, and Remarks 2.8 & 2.12 of `arxiv-xgegen.tex`)
for multi-step rational Darboux transformations with arbitrary nonvanishing rational factorization
gauges, together with a complete Legendre 2-step rational Darboux witness.

## Main declarations

- `riccati_eq_C_of_evalAnalytic_eq`: Riccati equation for a quasi-rational eigenfunction
  of a general second-order operator $p D^2 + q_0 D + r_0$.
- `wronskianRatDet_ne_zero_of_distinct_eigenvalues`,
  `wronskianRatDet_prefix_ne_zero_of_distinct_eigenvalues`: nonvanishing of all prefix
  rational Wronskians for distinct-eigenvalue quasi-rational eigenfunctions.
- `evalAnalytic_descendingOpProd_crumUnitIntertwiner`: Lemma 2.9.
- `isDarbouxChainWith_crumUnitOp_of_distinct_eigenvalues`:
  Lemma 2.10.
- `isDarbouxChainWith_crumOp_of_distinct_eigenvalues`: Theorem 2.7.
- `crumOp_schrodinger_last`, `evalAnalytic_crumOp_schrodinger`: Remark 2.8
  (reduction to the classical Schrödinger Crum potential).
- `crumOp_last_comp_perm`, `crumOp_last_eq_of_prod_eq`: Remark 2.12
  (permutation invariance of the terminal operator $T_n$ and dependence only on the gauge product
  $s_n = b_1 \cdots b_n$).
- `legendreTwoStepDarboux_witness`: explicit non-vacuous 2-step rational Darboux chain
  for the Legendre operator $(1 - X^2) D^2 - 2 X D$ with seed polynomials $P_1 = X$ and
  $P_2 = (3 X^2 - 1) / 2$ and nontrivial gauges.

## Source correspondence

Formalizes Theorem 2.7, Remark 2.8, Lemma 2.9,
Lemma 2.10, and Remark 2.12 of
`arxiv-xgegen.tex` (`arXiv:2110.04059v1`).

## Formalization Notes

None (all results hold; see `Papers.arxiv_2110_04059.RationalDarboux` for the gauge-conjugation
remark on line 824).
-/

public section

open Filter Set
open scoped ContDiff Matrix Polynomial Topology Papers.arxiv_2110_04059

namespace Papers.arxiv_2110_04059

section CrumLemmas

/-- Any finite family of nonzero polynomials over `ℝ` avoids zeros simultaneously on a nonempty
open subinterval `(c, d) ⊆ (a, b)`. -/
private lemma exists_subinterval_Ioo_forall_ne_zero {a b : ℝ} (hab : a < b)
    {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (hP : ∀ i ∈ s, P i ≠ 0) :
    ∃ c d : ℝ, c < d ∧ a ≤ c ∧ d ≤ b ∧ ∀ i ∈ s, ∀ x ∈ Set.Ioo c d, (P i).eval x ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => exact ⟨a, b, hab, le_rfl, le_rfl, fun _ hi ↦ by simp at hi⟩
  | insert i s hi ih =>
    have hPi : P i ≠ 0 := hP i (Finset.mem_insert_self i s)
    have hPs : ∀ j ∈ s, P j ≠ 0 := fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)
    obtain ⟨c₁, d₁, hc₁d₁, hac₁, hd₁b, hsub₁⟩ := ih hab hPs
    let roots := ((P i).roots.toFinset.filter (fun x ↦ c₁ < x ∧ x < d₁))
    by_cases hne : roots.Nonempty
    · let m := roots.min' hne
      have hm_mem : m ∈ roots := Finset.min'_mem roots hne
      have hm_lt : c₁ < m ∧ m < d₁ := (Finset.mem_filter.mp hm_mem).2
      refine ⟨c₁, m, hm_lt.1, hac₁, hm_lt.2.le.trans hd₁b, fun j hj x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · intro h0
        have hxr : x ∈ roots := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPi).mpr h0), hx.1,
            hx.2.trans hm_lt.2⟩
        have := Finset.min'_le roots x hxr
        linarith [hx.2]
      · exact hsub₁ j hjs x ⟨hx.1, hx.2.trans hm_lt.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨c₁, d₁, hc₁d₁, hac₁, hd₁b, fun j hj x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · intro h0
        have hxr : x ∈ roots := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPi).mpr h0), hx.1, hx.2⟩
        rw [hne] at hxr
        simp at hxr
      · exact hsub₁ j hjs x hx

/-- For a second-order operator `T₀ = p D^2 + q₀ D + r₀` (`p ≠ 0`) and a quasi-rational
eigenfunction `φ` on `(a, b)` with logarithmic derivative `u = φ' / φ` and eigenvalue `λ`,
`u` satisfies the Riccati equation `p (u' + u^2) + q₀ u + r₀ = C λ` in `ℝ(X)`. -/
theorem riccati_eq_C_of_evalAnalytic_eq {a b : ℝ} {p q₀ r₀ u : RatFunc ℝ}
    {φ : ℝ → ℝ} {lam : ℝ} (hqr : IsQuasiRationalOn a b φ)
    (hu : ∀ x ∈ Set.Ioo a b, u.denom.eval x ≠ 0 → _root_.deriv φ x / φ x = evalReal u x)
    (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
    (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
    (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (heig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x) :
    p * (RatFunc.deriv u + u ^ 2) + q₀ * u + r₀ = RatFunc.C lam := by
  have hu_eq : u = quasiRationalLogDeriv a b φ :=
    (quasiRationalLogDeriv_eq_of_eqOn hqr hu).symm
  have hu_den : ∀ x ∈ Set.Ioo a b, u.denom.eval x ≠ 0 := fun x hx ↦ by
    rw [hu_eq]
    exact (quasiRationalLogDeriv_spec hqr x hx).1
  have hu_eval : ∀ x ∈ Set.Ioo a b, _root_.deriv φ x / φ x = evalReal u x := fun x hx ↦ by
    rw [hu_eq]
    exact (quasiRationalLogDeriv_spec hqr x hx).2
  refine eq_of_evalReal_eqOn_Ioo hqr.1 fun x hx _ _ ↦ ?_
  have hφ_cd : ContDiffAt ℝ ∞ φ x := (hqr.2.1 x hx).1
  have hφ_nz : φ x ≠ 0 := (hqr.2.1 x hx).2
  have hev : ∀ᶠ t in 𝓝 x, _root_.deriv φ t / φ t = evalReal u t :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ hu_eval t ht
  have hd1 : _root_.deriv^[1] φ x = evalReal (bellDiffPoly u 1) x * φ x :=
    iterate_deriv_eq_bellDiffPoly_mul 1 (hφ_cd.of_le (by simp)) hφ_nz (hu_den x hx) hev
  have hd2 : _root_.deriv^[2] φ x = evalReal (bellDiffPoly u 2) x * φ x :=
    iterate_deriv_eq_bellDiffPoly_mul 2 (hφ_cd.of_le (by simp)) hφ_nz (hu_den x hx) hev
  simp only [bellDiffPoly_one, bellDiffPoly_two] at hd1 hd2
  have heig_x := heig x hx
  rw [DiffOp.evalAnalytic_secondOrderOp] at heig_x
  change evalReal p x * _root_.deriv^[2] φ x + evalReal q₀ x * _root_.deriv^[1] φ x +
    evalReal r₀ x * φ x = lam * φ x at heig_x
  rw [hd1, hd2] at heig_x
  have hdiv : evalReal p x * evalReal (RatFunc.deriv u + u ^ 2) x +
      evalReal q₀ x * evalReal u x + evalReal r₀ x = lam := by
    have heq : (evalReal p x * evalReal (RatFunc.deriv u + u ^ 2) x +
        evalReal q₀ x * evalReal u x + evalReal r₀ x) * φ x = lam * φ x := by
      calc
        (evalReal p x * evalReal (RatFunc.deriv u + u ^ 2) x +
            evalReal q₀ x * evalReal u x + evalReal r₀ x) * φ x
            = evalReal p x * (evalReal (RatFunc.deriv u + u ^ 2) x * φ x) +
                evalReal q₀ x * (evalReal u x * φ x) + evalReal r₀ x * φ x := by ring
        _ = lam * φ x := heig_x
    exact mul_right_cancel₀ hφ_nz heq
  have hden1 : (RatFunc.deriv u + u ^ 2).denom.eval x ≠ 0 :=
    denom_add_eval_ne_zero (denom_deriv_eval_ne_zero (hu_den x hx))
      (denom_pow_eval_ne_zero (hu_den x hx) 2)
  rw [evalReal_add (denom_add_eval_ne_zero (denom_mul_eval_ne_zero (hp_reg x hx) hden1)
      (denom_mul_eval_ne_zero (hq_reg x hx) (hu_den x hx))) (hr_reg x hx),
    evalReal_add (denom_mul_eval_ne_zero (hp_reg x hx) hden1)
      (denom_mul_eval_ne_zero (hq_reg x hx) (hu_den x hx)),
    evalReal_mul (hp_reg x hx) hden1, evalReal_mul (hq_reg x hx) (hu_den x hx), evalReal_C]
  exact hdiv

/-- Algebraic 1-step Darboux intertwining identity in `DiffOp K` when `u` satisfies the Riccati
equation `p (u' + u^2) + q₀ u + r₀ = C lam`:
`(D - u) (p D^2 + q₀ D + r₀) = (p D^2 + (q₀ + p') D + (r₀ + q₀' + u p' + 2 u' p)) (D - u)`. -/
private theorem firstOrderOp_one_mul_secondOrderOp_eq {K : Type*} [Field K]
    {p q₀ r₀ u : RatFunc K} {lam : K}
    (hric : p * (RatFunc.deriv u + u ^ 2) + q₀ * u + r₀ = RatFunc.C lam) :
    firstOrderOp 1 u * secondOrderOp p q₀ r₀ =
      secondOrderOp p (q₀ + RatFunc.deriv p)
        (r₀ + RatFunc.deriv q₀ + u * RatFunc.deriv p + 2 * RatFunc.deriv u * p) *
        firstOrderOp 1 u := by
  have hL : firstOrderOp 1 u * secondOrderOp p q₀ r₀ =
      DiffOp.C p * DiffOp.D ^ 3 +
        DiffOp.C (q₀ - p * u + RatFunc.deriv p) * DiffOp.D ^ 2 +
        DiffOp.C (r₀ - q₀ * u + RatFunc.deriv q₀) * DiffOp.D +
        DiffOp.C (RatFunc.deriv r₀ - u * r₀) := by
    rw [firstOrderOp_def, secondOrderOp_def, DiffOp.C_one, one_mul, sub_mul,
      mul_add, mul_add, mul_add, mul_add]
    have hDp : DiffOp.D * DiffOp.C p = DiffOp.C p * DiffOp.D + DiffOp.C (RatFunc.deriv p) :=
      DiffOp.D_mul_C p
    have hDq : DiffOp.D * DiffOp.C q₀ = DiffOp.C q₀ * DiffOp.D + DiffOp.C (RatFunc.deriv q₀) :=
      DiffOp.D_mul_C q₀
    have hDr : DiffOp.D * DiffOp.C r₀ = DiffOp.C r₀ * DiffOp.D + DiffOp.C (RatFunc.deriv r₀) :=
      DiffOp.D_mul_C r₀
    have hD3 : DiffOp.D * DiffOp.C p * DiffOp.D ^ 2 =
        DiffOp.C p * DiffOp.D ^ 3 + DiffOp.C (RatFunc.deriv p) * DiffOp.D ^ 2 := by
      rw [hDp, add_mul, mul_assoc, show DiffOp.D * DiffOp.D ^ 2 = DiffOp.D ^ 3 by noncomm_ring]
    have hD2 : DiffOp.D * DiffOp.C q₀ * DiffOp.D =
        DiffOp.C q₀ * DiffOp.D ^ 2 + DiffOp.C (RatFunc.deriv q₀) * DiffOp.D := by
      rw [hDq, add_mul, mul_assoc, sq]
    have hup : DiffOp.C u * DiffOp.C p = DiffOp.C (p * u) := by
      rw [← DiffOp.C_mul, mul_comm]
    have huq : DiffOp.C u * DiffOp.C q₀ = DiffOp.C (q₀ * u) := by
      rw [← DiffOp.C_mul, mul_comm]
    have hur : DiffOp.C u * DiffOp.C r₀ = DiffOp.C (u * r₀) := by rw [← DiffOp.C_mul]
    rw [← mul_assoc DiffOp.D (DiffOp.C p), hD3,
      ← mul_assoc DiffOp.D (DiffOp.C q₀), hD2,
      ← mul_assoc (DiffOp.C u) (DiffOp.C p), hup,
      ← mul_assoc (DiffOp.C u) (DiffOp.C q₀), huq,
      hur, hDr, DiffOp.C_add, DiffOp.C_sub, DiffOp.C_sub, DiffOp.C_add, DiffOp.C_sub]
    noncomm_ring
  have hR : secondOrderOp p (q₀ + RatFunc.deriv p)
        (r₀ + RatFunc.deriv q₀ + u * RatFunc.deriv p + 2 * RatFunc.deriv u * p) *
        firstOrderOp 1 u =
      DiffOp.C p * DiffOp.D ^ 3 +
        DiffOp.C (q₀ - p * u + RatFunc.deriv p) * DiffOp.D ^ 2 +
        DiffOp.C (r₀ - q₀ * u + RatFunc.deriv q₀) * DiffOp.D +
        DiffOp.C (-(r₀ + RatFunc.deriv q₀ + u * RatFunc.deriv p + 2 * RatFunc.deriv u * p) * u -
          (q₀ + RatFunc.deriv p) * RatFunc.deriv u - p * RatFunc.deriv (RatFunc.deriv u)) := by
    set q₁ := q₀ + RatFunc.deriv p
    set r₁ := r₀ + RatFunc.deriv q₀ + u * RatFunc.deriv p + 2 * RatFunc.deriv u * p
    rw [firstOrderOp_def, secondOrderOp_def, DiffOp.C_one, one_mul, add_mul, add_mul, mul_sub,
      mul_sub, mul_sub]
    have h2u : DiffOp.D ^ 2 * DiffOp.C u =
        DiffOp.C u * DiffOp.D ^ 2 + DiffOp.C (2 * RatFunc.deriv u) * DiffOp.D +
          DiffOp.C (RatFunc.deriv (RatFunc.deriv u)) := DiffOp.D_sq_mul_C u
    have h1u : DiffOp.D * DiffOp.C u = DiffOp.C u * DiffOp.D + DiffOp.C (RatFunc.deriv u) :=
      DiffOp.D_mul_C u
    rw [mul_assoc (DiffOp.C p) (DiffOp.D ^ 2) (DiffOp.C u), h2u,
      mul_assoc (DiffOp.C q₁) DiffOp.D (DiffOp.C u), h1u]
    have hpD3 : DiffOp.C p * DiffOp.D ^ 2 * DiffOp.D = DiffOp.C p * DiffOp.D ^ 3 := by
      rw [mul_assoc, show DiffOp.D ^ 2 * DiffOp.D = DiffOp.D ^ 3 by noncomm_ring]
    have hqD2 : DiffOp.C q₁ * DiffOp.D * DiffOp.D = DiffOp.C q₁ * DiffOp.D ^ 2 := by
      rw [mul_assoc, ← sq]
    have hpu : DiffOp.C p * DiffOp.C u = DiffOp.C (p * u) := (DiffOp.C_mul p u).symm
    have hp2u : DiffOp.C p * DiffOp.C (2 * RatFunc.deriv u) =
        DiffOp.C (2 * RatFunc.deriv u * p) := by
      rw [← DiffOp.C_mul]; congr 1; ring
    have hpuu : DiffOp.C p * DiffOp.C (RatFunc.deriv (RatFunc.deriv u)) =
        DiffOp.C (p * RatFunc.deriv (RatFunc.deriv u)) := (DiffOp.C_mul _ _).symm
    have hq1u : DiffOp.C q₁ * DiffOp.C u = DiffOp.C (q₀ * u + u * RatFunc.deriv p) := by
      rw [← DiffOp.C_mul]; congr 1; simp only [q₁]; ring
    have hq1du : DiffOp.C q₁ * DiffOp.C (RatFunc.deriv u) =
        DiffOp.C (q₁ * RatFunc.deriv u) := (DiffOp.C_mul _ _).symm
    have hr1u : DiffOp.C r₁ * DiffOp.C u = DiffOp.C (r₁ * u) := (DiffOp.C_mul _ _).symm
    rw [hpD3, hqD2, mul_add, mul_add, mul_add,
      ← mul_assoc (DiffOp.C p) (DiffOp.C u), hpu,
      ← mul_assoc (DiffOp.C p) (DiffOp.C (2 * RatFunc.deriv u)), hp2u, hpuu,
      ← mul_assoc (DiffOp.C q₁) (DiffOp.C u), hq1u, hq1du, hr1u]
    have hC2 : DiffOp.C (q₀ - p * u + RatFunc.deriv p) =
        DiffOp.C q₁ - DiffOp.C (p * u) := by
      simp only [q₁, ← DiffOp.C_sub]; congr 1; ring
    have hC1 : DiffOp.C (r₀ - q₀ * u + RatFunc.deriv q₀) =
        DiffOp.C r₁ - DiffOp.C (2 * RatFunc.deriv u * p) -
          DiffOp.C (q₀ * u + u * RatFunc.deriv p) := by
      simp only [r₁, ← DiffOp.C_sub]; congr 1; ring
    have hC0 : DiffOp.C (-r₁ * u - q₁ * RatFunc.deriv u - p * RatFunc.deriv (RatFunc.deriv u)) =
        -(DiffOp.C (p * RatFunc.deriv (RatFunc.deriv u)) + DiffOp.C (q₁ * RatFunc.deriv u)) -
          DiffOp.C (r₁ * u) := by
      simp only [← DiffOp.C_add, ← DiffOp.C_neg, ← DiffOp.C_sub]; congr 1; ring
    rw [hC2, hC1, hC0]
    noncomm_ring
  have hdiff : RatFunc.deriv r₀ - u * r₀ =
      -(r₀ + RatFunc.deriv q₀ + u * RatFunc.deriv p + 2 * RatFunc.deriv u * p) * u -
        (q₀ + RatFunc.deriv p) * RatFunc.deriv u - p * RatFunc.deriv (RatFunc.deriv u) := by
    have hder := congrArg RatFunc.deriv hric
    simp only [RatFunc.deriv_add, RatFunc.deriv_mul, RatFunc.deriv_C,
      show RatFunc.deriv (u ^ 2) = 2 * u * RatFunc.deriv u by
        rw [sq, RatFunc.deriv_mul]; ring] at hder
    have h0 : RatFunc.deriv r₀ =
        -(RatFunc.deriv p * (RatFunc.deriv u + u ^ 2) +
            p * (RatFunc.deriv (RatFunc.deriv u) + 2 * u * RatFunc.deriv u) +
            (RatFunc.deriv q₀ * u + q₀ * RatFunc.deriv u)) :=
      eq_neg_of_add_eq_zero_right hder
    rw [h0]
    ring
  rw [hL, hR, hdiff]

/-- **Linear independence / nonvanishing of Crum Wronskians for distinct eigenvalues**:
if `T₀ = p D^2 + q₀ D + r₀` (`p ≠ 0`) has `k` quasi-rational eigenfunctions `φ : Fin k → ℝ → ℝ`
on `(a, b)` with distinct eigenvalues `λ : Fin k → ℝ` and rational logarithmic derivatives
`u : Fin k → ℝ(X)`, then `wronskianRatDet u ≠ 0` in `ℝ(X)`. -/
theorem wronskianRatDet_ne_zero_of_distinct_eigenvalues :
    ∀ {k : ℕ} {a b : ℝ} {p q₀ r₀ : RatFunc ℝ} {φ : Fin k → ℝ → ℝ}
      {u : Fin k → RatFunc ℝ} {lam : Fin k → ℝ},
      p ≠ 0 →
      (∀ j : Fin k, IsQuasiRationalOn a b (φ j)) →
      (∀ j : Fin k, ∀ x ∈ Set.Ioo a b,
        (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x) →
      (∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).IsRegularAt x) →
      (∀ j : Fin k, ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic (φ j) x =
        lam j * φ j x) →
      Function.Injective lam →
      wronskianRatDet u ≠ 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 2, a, b, p, q₀, r₀, φ, u, lam, hp, hqr, hu_eq, hreg, heig, hlam_inj => by
    have hab : a < b := (hqr 0).1
    have hu_spec : ∀ j : Fin (k + 2), u j = quasiRationalLogDeriv a b (φ j) := fun j ↦
      (quasiRationalLogDeriv_eq_of_eqOn (hqr j) (hu_eq j)).symm
    have hu_den_ab : ∀ j : Fin (k + 2), ∀ x ∈ Set.Ioo a b, (u j).denom.eval x ≠ 0 :=
      fun j x hx ↦ by
        rw [hu_spec j]
        exact (quasiRationalLogDeriv_spec (hqr j) x hx).1
    have hu_eval_ab : ∀ j : Fin (k + 2), ∀ x ∈ Set.Ioo a b,
        _root_.deriv (φ j) x / φ j x = evalReal (u j) x := fun j x hx ↦ by
      rw [hu_spec j]
      exact (quasiRationalLogDeriv_spec (hqr j) x hx).2
    have hreg_p : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0 := fun x hx ↦ by
      simpa [coeff_secondOrderOp] using hreg x hx 2
    have hreg_q : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0 := fun x hx ↦ by
      simpa [coeff_secondOrderOp] using hreg x hx 1
    have hreg_r : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0 := fun x hx ↦ by
      simpa [coeff_secondOrderOp] using hreg x hx 0
    have hric0 : p * (RatFunc.deriv (u 0) + u 0 ^ 2) + q₀ * u 0 + r₀ = RatFunc.C (lam 0) :=
      riccati_eq_C_of_evalAnalytic_eq (hqr 0) (hu_eq 0) hreg_p hreg_q hreg_r (heig 0)
    have hu_diff_ne : ∀ j : Fin (k + 1), u j.succ ≠ u 0 := fun j hsame ↦ by
      have hric_j : p * (RatFunc.deriv (u j.succ) + u j.succ ^ 2) + q₀ * u j.succ + r₀ =
          RatFunc.C (lam j.succ) :=
        riccati_eq_C_of_evalAnalytic_eq (hqr j.succ) (hu_eq j.succ) hreg_p hreg_q hreg_r
          (heig j.succ)
      rw [hsame, hric0] at hric_j
      exact Fin.succ_ne_zero j (hlam_inj (RatFunc.C_injective hric_j.symm))
    set A₀ : DiffOp ℝ := firstOrderOp 1 (u 0)
    set q₁ : RatFunc ℝ := q₀ + RatFunc.deriv p
    set r₁ : RatFunc ℝ :=
      r₀ + RatFunc.deriv q₀ + u 0 * RatFunc.deriv p + 2 * RatFunc.deriv (u 0) * p
    set T₁ : DiffOp ℝ := secondOrderOp p q₁ r₁
    have hint0 : A₀ * secondOrderOp p q₀ r₀ = T₁ * A₀ :=
      firstOrderOp_one_mul_secondOrderOp_eq hric0
    let P : Fin (k + 1) → ℝ[X] := fun j ↦ (u j.succ - u 0).num * (u j.succ - u 0).denom
    have hP : ∀ j ∈ Finset.univ, P j ≠ 0 := fun j _ ↦
      mul_ne_zero (RatFunc.num_ne_zero (sub_ne_zero.mpr (hu_diff_ne j)))
        (u j.succ - u 0).denom_ne_zero
    obtain ⟨c, d, hcd, hac, hdb, hP_ne⟩ :=
      exists_subinterval_Ioo_forall_ne_zero hab Finset.univ P hP
    have hsub_ab : Set.Ioo c d ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hac hdb
    have hdiff_den : ∀ j : Fin (k + 1), ∀ x ∈ Set.Ioo c d, (u j.succ - u 0).denom.eval x ≠ 0 :=
      fun j x hx ↦ right_ne_zero_of_mul (by
        have hne := hP_ne j (Finset.mem_univ j) x hx
        simpa [P, Polynomial.eval_mul] using hne)
    have hdiff_num : ∀ j : Fin (k + 1), ∀ x ∈ Set.Ioo c d, (u j.succ - u 0).num.eval x ≠ 0 :=
      fun j x hx ↦ left_ne_zero_of_mul (by
        have hne := hP_ne j (Finset.mem_univ j) x hx
        simpa [P, Polynomial.eval_mul] using hne)
    let ψ : Fin (k + 1) → ℝ → ℝ := fun j x ↦ ODE.darbouxTransform (φ 0) (φ j.succ) x
    let v : Fin (k + 1) → RatFunc ℝ := fun j ↦
      RatFunc.deriv (u j.succ - u 0) / (u j.succ - u 0) + u j.succ
    have hψ_eq_mul : ∀ j : Fin (k + 1), ∀ x ∈ Set.Ioo c d,
        ψ j x = evalReal (u j.succ - u 0) x * φ j.succ x := fun j x hx ↦ by
      have hx_ab := hsub_ab hx
      have h0_nz := (hqr 0).2.1 x hx_ab |>.2
      have hj_nz := (hqr j.succ).2.1 x hx_ab |>.2
      rw [show ψ j x = ODE.darbouxTransform (φ 0) (φ j.succ) x from rfl,
        ODE.darbouxTransform_eq_sub h0_nz,
        evalReal_sub (hu_den_ab j.succ x hx_ab) (hu_den_ab 0 x hx_ab),
        ← hu_eval_ab 0 x hx_ab, ← hu_eval_ab j.succ x hx_ab]
      field_simp
    have hψ_qr_and_v : ∀ j : Fin (k + 1), IsQuasiRationalOn c d (ψ j) ∧
        (∀ x ∈ Set.Ioo c d, (v j).denom.eval x ≠ 0 →
          _root_.deriv (ψ j) x / ψ j x = evalReal (v j) x) := fun j ↦ by
      have hqr_rat := IsQuasiRationalOn.evalReal hcd (u j.succ - u 0)
        (hdiff_den j) (hdiff_num j)
      have hqr_mul := hqr_rat.mul ((hqr j.succ).mono hcd hac hdb)
      have hev_eq : ∀ x ∈ Set.Ioo c d, ψ j x = evalReal (u j.succ - u 0) x * φ j.succ x :=
        hψ_eq_mul j
      have hmul_ld : quasiRationalLogDeriv c d
          (fun t ↦ evalReal (u j.succ - u 0) t * φ j.succ t) = v j := by
        refine quasiRationalLogDeriv_eq_of_eqOn hqr_mul fun t ht _ ↦ ?_
        have h1 := ((hqr_rat.2.1 t ht).1.differentiableAt (by simp)).hasDerivAt
        have h2 := (((hqr j.succ).mono hcd hac hdb).2.1 t ht).1.differentiableAt
          (by simp) |>.hasDerivAt
        have hnz1 : evalReal (u j.succ - u 0) t ≠ 0 := (hqr_rat.2.1 t ht).2
        have hnz2 : φ j.succ t ≠ 0 := (((hqr j.succ).mono hcd hac hdb).2.1 t ht).2
        have hd_φj : _root_.deriv (φ j.succ) t = evalReal (u j.succ) t * φ j.succ t := by
          rw [← hu_eval_ab j.succ t (hsub_ab ht), div_mul_cancel₀ _ hnz2]
        rw [(h1.fun_mul h2).deriv, deriv_evalReal (hdiff_den j t ht), hd_φj]
        simp only [v]
        rw [evalReal_add (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero (hdiff_den j t ht))
            hnz1) (hu_den_ab j.succ t (hsub_ab ht)),
          evalReal_div (denom_deriv_eval_ne_zero (hdiff_den j t ht)) (hdiff_den j t ht) hnz1]
        field_simp
      have hψ_qr_j : IsQuasiRationalOn c d (ψ j) := by
        refine ⟨hcd, fun x hx ↦ ?_, ⟨v j, fun x hx ↦ ?_⟩⟩
        · have hfev : (fun t ↦ evalReal (u j.succ - u 0) t * φ j.succ t) =ᶠ[𝓝 x] ψ j :=
            (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hev_eq t ht).symm
          exact ⟨(hqr_mul.2.1 x hx).1.congr_of_eventuallyEq hfev.symm,
            by rw [hev_eq x hx]; exact (hqr_mul.2.1 x hx).2⟩
        · have hspec := quasiRationalLogDeriv_spec hqr_mul x hx
          rw [hmul_ld] at hspec
          have hfev : ψ j =ᶠ[𝓝 x] fun t ↦ evalReal (u j.succ - u 0) t * φ j.succ t :=
            (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ hev_eq t ht
          exact ⟨hspec.1, by rw [hfev.deriv_eq, hev_eq x hx]; exact hspec.2⟩
      refine ⟨hψ_qr_j, fun x hx _ ↦ ?_⟩
      have hspec := quasiRationalLogDeriv_spec hqr_mul x hx
      rw [hmul_ld] at hspec
      have hfev : ψ j =ᶠ[𝓝 x] fun t ↦ evalReal (u j.succ - u 0) t * φ j.succ t :=
        (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ hev_eq t ht
      rw [hfev.deriv_eq, hev_eq x hx]
      exact hspec.2
    have hψ_qr : ∀ j : Fin (k + 1), IsQuasiRationalOn c d (ψ j) := fun j ↦ (hψ_qr_and_v j).1
    have hv_eq : ∀ j : Fin (k + 1), ∀ x ∈ Set.Ioo c d,
        (v j).denom.eval x ≠ 0 → _root_.deriv (ψ j) x / ψ j x = evalReal (v j) x :=
      fun j ↦ (hψ_qr_and_v j).2
    have hT₁_reg : ∀ x ∈ Set.Ioo c d, T₁.IsRegularAt x := fun x hx ↦ by
      have hx_ab := hsub_ab hx
      have hC2 : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
      refine DiffOp.isRegularAt_secondOrderOp (hreg_p x hx_ab) ?_ ?_
      · exact denom_add_eval_ne_zero (hreg_q x hx_ab) (denom_deriv_eval_ne_zero (hreg_p x hx_ab))
      · exact denom_add_eval_ne_zero
          (denom_add_eval_ne_zero
            (denom_add_eval_ne_zero (hreg_r x hx_ab) (denom_deriv_eval_ne_zero (hreg_q x hx_ab)))
            (denom_mul_eval_ne_zero (hu_den_ab 0 x hx_ab)
              (denom_deriv_eval_ne_zero (hreg_p x hx_ab))))
          (denom_mul_eval_ne_zero
            (denom_mul_eval_ne_zero (by rw [hC2]; exact denom_C_eval_ne_zero _ _)
              (denom_deriv_eval_ne_zero (hu_den_ab 0 x hx_ab)))
            (hreg_p x hx_ab))
    have hψ_eig : ∀ j : Fin (k + 1), ∀ x ∈ Set.Ioo c d,
        T₁.evalAnalytic (ψ j) x = lam j.succ * ψ j x := fun j x hx ↦ by
      have hx_ab := hsub_ab hx
      have hA₀_reg : A₀.IsRegularAt x :=
        DiffOp.isRegularAt_firstOrderOp (by simp) (hu_den_ab 0 x hx_ab)
      have hT₀_reg : (secondOrderOp p q₀ r₀).IsRegularAt x := hreg x hx_ab
      have hφ_cd : ContDiffAt ℝ ∞ (φ j.succ) x := (hqr j.succ).2.1 x hx_ab |>.1
      have hψ_ev : ψ j =ᶠ[𝓝 x] fun t ↦ A₀.evalAnalytic (φ j.succ) t :=
        (isOpen_Ioo.eventually_mem hx_ab).mono fun t ht ↦ by
          dsimp only [ψ, A₀]
          rw [DiffOp.evalAnalytic_firstOrderOp 1 (u 0) (φ j.succ) t (by simp) (hu_den_ab 0 t ht),
            evalReal_one, one_mul, ← hu_eval_ab 0 t ht,
            ODE.darbouxTransform_eq_sub ((hqr 0).2.1 t ht).2]
      have hT₀_ev : (secondOrderOp p q₀ r₀).evalAnalytic (φ j.succ) =ᶠ[𝓝 x]
          fun t ↦ lam j.succ * φ j.succ t :=
        (isOpen_Ioo.eventually_mem hx_ab).mono fun t ht ↦ heig j.succ t ht
      rw [DiffOp.evalAnalytic_congr hψ_ev,
        ← DiffOp.evalAnalytic_mul_of_contDiffAt_infty (hT₁_reg x hx) hA₀_reg hφ_cd,
        ← hint0,
        DiffOp.evalAnalytic_mul_of_contDiffAt_infty hA₀_reg hT₀_reg hφ_cd,
        DiffOp.evalAnalytic_congr hT₀_ev,
        DiffOp.evalAnalytic_firstOrderOp 1 (u 0) _ x (by simp) (hu_den_ab 0 x hx_ab),
        evalReal_one, one_mul, deriv_const_mul_field]
      have hψ_x : ψ j x = _root_.deriv (φ j.succ) x - evalReal (u 0) x * φ j.succ x := by
        dsimp only [ψ]
        rw [← hu_eval_ab 0 x hx_ab, ODE.darbouxTransform_eq_sub ((hqr 0).2.1 x hx_ab).2]
      rw [hψ_x]
      ring
    have hv_det_ne : wronskianRatDet v ≠ 0 :=
      wronskianRatDet_ne_zero_of_distinct_eigenvalues (k := k + 1) (a := c) (b := d)
        (p := p) (q₀ := q₁) (r₀ := r₁) (φ := ψ) (u := v) (lam := fun j ↦ lam j.succ)
        hp hψ_qr hv_eq hT₁_reg hψ_eig (hlam_inj.comp (Fin.succ_injective (k + 1)))
    let P_v := (wronskianRatDet v).num * (wronskianRatDet v).denom
    have hP_v : P_v ≠ 0 :=
      mul_ne_zero (RatFunc.num_ne_zero hv_det_ne) (wronskianRatDet v).denom_ne_zero
    obtain ⟨c', d', hc'd', hcc', hd'd, hPv_ne⟩ :=
      exists_subinterval_Ioo_forall_ne_zero hcd Finset.univ (fun _ : Unit ↦ P_v) (fun _ _ ↦ hP_v)
    let x₀ := (c' + d') / 2
    have hx₀_cd' : x₀ ∈ Set.Ioo c' d' :=
      ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
    have hx₀_cd : x₀ ∈ Set.Ioo c d := Set.Ioo_subset_Ioo hcc' hd'd hx₀_cd'
    have hx₀_ab : x₀ ∈ Set.Ioo a b := hsub_ab hx₀_cd
    have hv_x₀_num : (wronskianRatDet v).num.eval x₀ ≠ 0 :=
      left_ne_zero_of_mul (by
        have h := hPv_ne PUnit.unit (Finset.mem_univ PUnit.unit) x₀ hx₀_cd'
        simpa [P_v, Polynomial.eval_mul] using h)
    have hv_x₀_den : (wronskianRatDet v).denom.eval x₀ ≠ 0 :=
      right_ne_zero_of_mul (by
        have h := hPv_ne PUnit.unit (Finset.mem_univ PUnit.unit) x₀ hx₀_cd'
        simpa [P_v, Polynomial.eval_mul] using h)
    have hv_eval_ne : evalReal (wronskianRatDet v) x₀ ≠ 0 := by
      simp [evalReal_def, hv_x₀_num, hv_x₀_den]
    have hW_ψ_ne : ODE.analyticWronskian ψ x₀ ≠ 0 := by
      have hv_spec : ∀ j : Fin (k + 1), v j = quasiRationalLogDeriv c d (ψ j) := fun j ↦
        (quasiRationalLogDeriv_eq_of_eqOn (hψ_qr j) (hv_eq j)).symm
      have hv_den : ∀ j : Fin (k + 1), (v j).denom.eval x₀ ≠ 0 := fun j ↦ by
        rw [hv_spec j]
        exact (quasiRationalLogDeriv_spec (hψ_qr j) x₀ hx₀_cd).1
      have hbr := analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet (φ := ψ) (u := v)
        (x := x₀)
        (fun j ↦ ((hψ_qr j).2.1 x₀ hx₀_cd).1.of_le (by simp))
        (fun j ↦ ((hψ_qr j).2.1 x₀ hx₀_cd).2)
        hv_den
        (fun j ↦ (isOpen_Ioo.eventually_mem hx₀_cd).mono fun t ht ↦ by
          rw [hv_spec j]
          exact (quasiRationalLogDeriv_spec (hψ_qr j) t ht).2)
      rw [hbr]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ((hψ_qr j).2.1 x₀ hx₀_cd).2)
        hv_eval_ne
    have hW_φ_ne : ODE.analyticWronskian φ x₀ ≠ 0 := by
      have hcons := ODE.analyticWronskian_cons_eq_mul_darbouxTransform
        (m := k + 1) (φ₀ := φ 0) (ψ := fun j : Fin (k + 1) ↦ φ j.succ)
        ((hqr 0).2.1 x₀ hx₀_ab).2
        (((hqr 0).2.1 x₀ hx₀_ab).1.of_le (by simp))
        (fun j ↦ ((hqr j.succ).2.1 x₀ hx₀_ab).1.of_le (by simp))
      rw [show Fin.cons (φ 0) (fun j : Fin (k + 1) ↦ φ j.succ) = φ from Fin.cons_self_tail φ]
        at hcons
      rw [hcons]
      exact mul_ne_zero ((hqr 0).2.1 x₀ hx₀_ab).2 hW_ψ_ne
    have hW_φ_eq := analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet (φ := φ) (u := u)
      (x := x₀)
      (fun j ↦ ((hqr j).2.1 x₀ hx₀_ab).1.of_le (by simp))
      (fun j ↦ ((hqr j).2.1 x₀ hx₀_ab).2)
      (fun j ↦ hu_den_ab j x₀ hx₀_ab)
      (fun j ↦ (isOpen_Ioo.eventually_mem hx₀_ab).mono fun t ht ↦ hu_eval_ab j t ht)
    intro hu_zero
    rw [hu_zero, evalReal_zero, mul_zero] at hW_φ_eq
    exact hW_φ_ne hW_φ_eq

theorem wronskianRatDet_prefix_ne_zero_of_distinct_eigenvalues {n : ℕ} {a b : ℝ}
    {p q₀ r₀ : RatFunc ℝ} {φ : Fin n → ℝ → ℝ} {u : Fin n → RatFunc ℝ} {lam : Fin n → ℝ}
    (hp : p ≠ 0)
    (hqr : ∀ j : Fin n, IsQuasiRationalOn a b (φ j))
    (hu : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b,
      (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x)
    (hreg : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).IsRegularAt x)
    (heig : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic (φ j) x =
      lam j * φ j x)
    (hlam_inj : Function.Injective lam)
    (k : ℕ) (hk : k ≤ n) :
    wronskianRatDet (fun j : Fin k ↦ u (Fin.castLE hk j)) ≠ 0 :=
  wronskianRatDet_ne_zero_of_distinct_eigenvalues hp
    (fun j ↦ hqr (Fin.castLE hk j))
    (fun j ↦ hu (Fin.castLE hk j))
    hreg
    (fun j ↦ heig (Fin.castLE hk j))
    (hlam_inj.comp (Fin.castLE_injective hk))

private theorem deriv_analyticWronskian_div_eq_crumWronskianLogDeriv {n : ℕ} {a b : ℝ}
    {φ : Fin n → ℝ → ℝ} {u : Fin n → RatFunc ℝ}
    (hqr : ∀ i : Fin n, IsQuasiRationalOn a b (φ i))
    (hu_den : ∀ i : Fin n, ∀ t ∈ Set.Ioo a b, (u i).denom.eval t ≠ 0)
    (hu_val : ∀ i : Fin n, ∀ t ∈ Set.Ioo a b, _root_.deriv (φ i) t / φ i t = evalReal (u i) t)
    (hdet : ∀ (r : ℕ) (hr : r ≤ n), ∀ t ∈ Set.Ioo a b,
      (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))).denom.eval t ≠ 0 ∧
      evalReal (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))) t ≠ 0)
    (r : ℕ) (hr : r ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    (crumWronskianLogDeriv u r hr).denom.eval t ≠ 0 ∧
    _root_.deriv (ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i))) t /
      ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) t =
      evalReal (crumWronskianLogDeriv u r hr) t := by
  let Wrat := wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))
  have hWrat_den := (hdet r hr t ht).1
  have hWrat_nz := (hdet r hr t ht).2
  have hden_υ : (crumWronskianLogDeriv u r hr).denom.eval t ≠ 0 := by
    rw [crumWronskianLogDeriv_def]
    exact denom_add_eval_ne_zero
      (denom_sum_eval_ne_zero Finset.univ fun i _ ↦ hu_den (Fin.castLE hr i) t ht)
      (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero hWrat_den) hWrat_nz)
  refine ⟨hden_υ, ?_⟩
  have hev_W : ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) =ᶠ[𝓝 t]
      fun s ↦ (∏ i : Fin r, φ (Fin.castLE hr i) s) * evalReal Wrat s :=
    (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦
      analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet
        (fun i ↦ ((hqr _).2.1 s hs).1.of_le (by simp))
        (fun i ↦ ((hqr _).2.1 s hs).2) (fun i ↦ hu_den _ s hs)
        (fun i ↦ (isOpen_Ioo.eventually_mem hs).mono fun y hy ↦ hu_val _ y hy)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      HasDerivAt (fun s ↦ φ (Fin.castLE hr i) s)
        (evalReal (u (Fin.castLE hr i)) t * φ (Fin.castLE hr i) t) t := fun i _ ↦ by
    have hd0 := (((hqr (Fin.castLE hr i)).2.1 t ht).1.differentiableAt (by simp)).hasDerivAt
    have heq1 : _root_.deriv (φ (Fin.castLE hr i)) t =
        evalReal (u (Fin.castLE hr i)) t * φ (Fin.castLE hr i) t := by
      rw [← hu_val (Fin.castLE hr i) t ht, div_mul_cancel₀ _ ((hqr _).2.1 t ht).2]
    exact heq1 ▸ hd0
  have hd_prod : HasDerivAt (fun s ↦ ∏ i : Fin r, φ (Fin.castLE hr i) s)
      ((∑ i : Fin r, evalReal (u (Fin.castLE hr i)) t) *
        ∏ i : Fin r, φ (Fin.castLE hr i) t) t := by
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ) hterm).congr_deriv ?_
    calc
      ∑ i : Fin r, (Finset.univ.erase i).prod (fun k ↦ φ (Fin.castLE hr k) t) *
          (evalReal (u (Fin.castLE hr i)) t * φ (Fin.castLE hr i) t)
          = ∑ i : Fin r, evalReal (u (Fin.castLE hr i)) t *
              (φ (Fin.castLE hr i) t *
                (Finset.univ.erase i).prod (fun k ↦ φ (Fin.castLE hr k) t)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin r, evalReal (u (Fin.castLE hr i)) t * ∏ k : Fin r, φ (Fin.castLE hr k) t :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_prod_erase Finset.univ (fun k ↦ φ (Fin.castLE hr k) t)
                (Finset.mem_univ i)]
      _ = _ := by rw [Finset.sum_mul]
  have hd_Wrat := hasDerivAt_evalReal hWrat_den
  have hW_eq_t := hev_W.self_of_nhds
  rw [hev_W.deriv_eq, (HasDerivAt.fun_mul hd_prod hd_Wrat).deriv, hW_eq_t,
    crumWronskianLogDeriv_def,
    evalReal_add (denom_sum_eval_ne_zero Finset.univ fun i _ ↦ hu_den (Fin.castLE hr i) t ht)
      (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero hWrat_den) hWrat_nz),
    evalReal_sum Finset.univ fun i _ ↦ hu_den (Fin.castLE hr i) t ht,
    evalReal_div (denom_deriv_eval_ne_zero hWrat_den) hWrat_den hWrat_nz]
  have hprod_nz : (∏ i : Fin r, φ (Fin.castLE hr i) t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((hqr _).2.1 t ht).2
  dsimp only [Wrat] at hWrat_nz ⊢
  field_simp

/-- **Lemma 2.9**: under the unit-gauge Crum chain `b = 1`, for
`m ≤ j < n`, applying the descending operator product `\tilde A_{m-1} ⋯ \tilde A_0` to `φ_j`
gives `W(φ_0, ..., φ_{m-1}, φ_j) / W(φ_0, ..., φ_{m-1})` on any pole-free subinterval where
every prefix rational Wronskian does not vanish. -/
theorem evalAnalytic_descendingOpProd_crumUnitIntertwiner {n : ℕ} {a b : ℝ}
    {φ : Fin n → ℝ → ℝ} {u : Fin n → RatFunc ℝ}
    (hqr : ∀ i : Fin n, IsQuasiRationalOn a b (φ i))
    (hu : ∀ i : Fin n, ∀ x ∈ Set.Ioo a b,
      (u i).denom.eval x ≠ 0 → _root_.deriv (φ i) x / φ i x = evalReal (u i) x)
    (hdet : ∀ (m : ℕ) (hm : m ≤ n), ∀ x ∈ Set.Ioo a b,
      (wronskianRatDet (fun i : Fin m ↦ u (Fin.castLE hm i))).denom.eval x ≠ 0 ∧
      evalReal (wronskianRatDet (fun i : Fin m ↦ u (Fin.castLE hm i))) x ≠ 0) :
    ∀ (m : ℕ) (hm : m ≤ n) (j : Fin n), m ≤ j.val → ∀ x ∈ Set.Ioo a b,
      (DiffOp.descendingOpProd
        (fun i ↦ if hi : i < n then crumUnitIntertwiner u ⟨i, hi⟩ else 1) m).evalAnalytic
        (φ j) x =
        ODE.analyticWronskian (Fin.snoc (fun i : Fin m ↦ φ (Fin.castLE hm i)) (φ j)) x /
          ODE.analyticWronskian (fun i : Fin m ↦ φ (Fin.castLE hm i)) x
  | 0, hm, j, _, x, _ => by
    have hsnoc : Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun i : Fin 0 ↦ φ (Fin.castLE hm i)) (φ j) =
        fun _ : Fin 1 ↦ φ j := by
      ext i t; fin_cases i; rfl
    rw [DiffOp.descendingOpProd_zero, ← DiffOp.C_one, DiffOp.evalAnalytic_C]
    simp [hsnoc]
  | m + 1, hm, j, hmj, x, hx => by
    have hm_le : m ≤ n := Nat.le_of_lt hm
    have hmj' : m ≤ j.val := Nat.le_of_lt hmj
    let L : ℕ → DiffOp ℝ := fun i ↦ if hi : i < n then crumUnitIntertwiner u ⟨i, hi⟩ else 1
    let ψ₀ : Fin m → ℝ → ℝ := fun i ↦ φ (Fin.castLE hm_le i)
    let ψₘ : ℝ → ℝ := φ ⟨m, hm⟩
    let φₘ : ℝ → ℝ := fun t ↦ ODE.crumTransform ψ₀ ψₘ t
    let χₘ : ℝ → ℝ := fun t ↦ ODE.crumTransform ψ₀ (φ j) t
    have hu_den : ∀ i : Fin n, ∀ t ∈ Set.Ioo a b, (u i).denom.eval t ≠ 0 := fun i t ht ↦ by
      have hi_eq := (quasiRationalLogDeriv_eq_of_eqOn (hqr i) (hu i)).symm
      rw [hi_eq]; exact (quasiRationalLogDeriv_spec (hqr i) t ht).1
    have hu_val : ∀ i : Fin n, ∀ t ∈ Set.Ioo a b,
        _root_.deriv (φ i) t / φ i t = evalReal (u i) t := fun i t ht ↦ by
      have hi_eq := (quasiRationalLogDeriv_eq_of_eqOn (hqr i) (hu i)).symm
      rw [hi_eq]; exact (quasiRationalLogDeriv_spec (hqr i) t ht).2
    have hW_ne : ∀ (r : ℕ) (hr : r ≤ n) (t : ℝ), t ∈ Set.Ioo a b →
        ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) t ≠ 0 := fun r hr t ht ↦ by
      rw [analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet
        (u := fun i : Fin r ↦ u (Fin.castLE hr i))
        (fun i ↦ ((hqr _).2.1 t ht).1.of_le (by simp))
        (fun i ↦ ((hqr _).2.1 t ht).2) (fun i ↦ hu_den _ t ht)
        (fun i ↦ (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ hu_val _ s hs)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((hqr _).2.1 t ht).2)
        (hdet r hr t ht).2
    have hW_m_ne : ∀ t ∈ Set.Ioo a b, ODE.analyticWronskian ψ₀ t ≠ 0 :=
      fun t ht ↦ hW_ne m hm_le t ht
    have hsn_m : Fin.snoc ψ₀ ψₘ = fun i : Fin (m + 1) ↦ φ (Fin.castLE hm i) := by
      ext i s; refine Fin.lastCases (by simp [ψₘ]; rfl) (fun _ ↦ by simp [ψ₀]) i
    have hW_m1_ne : ∀ t ∈ Set.Ioo a b, ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ) t ≠ 0 := fun t ht ↦ by
      rw [hsn_m]; exact hW_ne (m + 1) hm t ht
    have hυ_eq : ∀ (r : ℕ) (hr : r ≤ n) (t : ℝ), t ∈ Set.Ioo a b →
        (crumWronskianLogDeriv u r hr).denom.eval t ≠ 0 ∧
        _root_.deriv (ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i))) t /
          ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) t =
          evalReal (crumWronskianLogDeriv u r hr) t := fun r hr _ ht ↦
      deriv_analyticWronskian_div_eq_crumWronskianLogDeriv hqr hu_den hu_val hdet r hr ht
    have hLm_eq : L m = crumUnitIntertwiner u ⟨m, hm⟩ := by
      simp only [L]
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt hm)
    have hLm_reg : (L m).IsRegularAt x := by
      rw [hLm_eq, crumUnitIntertwiner_def]
      refine DiffOp.isRegularAt_firstOrderOp (by simp) ?_
      simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add]
      exact denom_sub_eval_ne_zero (hυ_eq (m + 1) hm x hx).1 (hυ_eq m hm_le x hx).1
    have hprod_reg : (DiffOp.descendingOpProd L m).IsRegularAt x := by
      clear hmj hmj' hLm_reg hW_m1_ne hW_m_ne
      have haux : ∀ (r : ℕ) (hr : r ≤ n), (DiffOp.descendingOpProd L r).IsRegularAt x := by
        intro r hr
        induction r with
        | zero =>
          simp only [DiffOp.descendingOpProd_zero]
          intro k
          have hc : ((1 : DiffOp ℝ).coeff k) = if k = 0 then 1 else 0 := by
            rw [← DiffOp.C_one]; exact DiffOp.coeff_C 1 k
          rw [hc]
          split_ifs <;> simp
        | succ r ih =>
          rw [DiffOp.descendingOpProd_succ]
          refine DiffOp.IsRegularAt.mul ?_ (ih (Nat.le_of_lt hr))
          have hLr : L r = crumUnitIntertwiner u ⟨r, hr⟩ := by
            simp only [L]
            split_ifs with hlt
            · rfl
            · exact False.elim (hlt hr)
          rw [hLr, crumUnitIntertwiner_def]
          refine DiffOp.isRegularAt_firstOrderOp (by simp) ?_
          simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add]
          exact denom_sub_eval_ne_zero (hυ_eq (r + 1) hr x hx).1
            (hυ_eq r (Nat.le_of_lt hr) x hx).1
      exact haux m hm_le
    have hev_ih : (DiffOp.descendingOpProd L m).evalAnalytic (φ j) =ᶠ[𝓝 x] χₘ :=
      (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦
        evalAnalytic_descendingOpProd_crumUnitIntertwiner hqr hu hdet m hm_le j hmj' t ht
    have hφm_eq : ∀ t ∈ Set.Ioo a b,
        _root_.deriv φₘ t / φₘ t =
          evalReal (crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm⟩) t := fun t ht ↦ by
      have hcd0 : ContDiffAt ℝ (m + 1 : ℕ) (ODE.analyticWronskian ψ₀) t :=
        ODE.contDiffAt_analyticWronskian (n := m + 1) fun i ↦
          ((hqr _).2.1 t ht).1.of_le (by simp)
      have hcd1 : ContDiffAt ℝ (m + 1 : ℕ) (ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ)) t :=
        ODE.contDiffAt_analyticWronskian (n := m + 1) fun i ↦ by
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa using ((hqr ⟨m, hm⟩).2.1 t ht).1.of_le (by simp)
          · simpa using ((hqr (Fin.castLE hm_le i')).2.1 t ht).1.of_le (by simp)
      have hd0 := (hcd0.differentiableAt (by simp)).hasDerivAt
      have hd1 := (hcd1.differentiableAt (by simp)).hasDerivAt
      have hW0_nz := hW_m_ne t ht
      have hW1_nz := hW_m1_ne t ht
      have hυ0 := (hυ_eq m hm_le t ht).2
      have hυ1 := (hυ_eq (m + 1) hm t ht).2
      rw [← hsn_m] at hυ1
      have hderiv_φm : HasDerivAt φₘ
          ((_root_.deriv (ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ)) t * ODE.analyticWronskian ψ₀ t -
            ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ) t * _root_.deriv (ODE.analyticWronskian ψ₀) t) /
            (ODE.analyticWronskian ψ₀ t) ^ 2) t :=
        HasDerivAt.fun_div hd1 hd0 hW0_nz
      rw [hderiv_φm.deriv]
      simp only [φₘ, ODE.crumTransform_def]
      rw [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add,
        evalReal_sub (hυ_eq (m + 1) hm t ht).1 (hυ_eq m hm_le t ht).1, ← hυ1, ← hυ0]
      change _ =
        (_root_.deriv (ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ)) t /
            ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ) t -
          _root_.deriv (ODE.analyticWronskian ψ₀) t / ODE.analyticWronskian ψ₀ t)
      field_simp
    have hweight_den :
        (crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm⟩).denom.eval x ≠ 0 := by
      simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add]
      exact denom_sub_eval_ne_zero (hυ_eq (m + 1) hm x hx).1 (hυ_eq m hm_le x hx).1
    have hdt_eq : ODE.darbouxTransform φₘ χₘ x =
        _root_.deriv χₘ x - (_root_.deriv φₘ x / φₘ x) * χₘ x :=
      ODE.darbouxTransform_eq_sub (div_ne_zero (hW_m1_ne x hx) (hW_m_ne x hx))
    rw [DiffOp.descendingOpProd_succ,
      DiffOp.evalAnalytic_mul_of_contDiffAt_infty hLm_reg hprod_reg ((hqr j).2.1 x hx).1,
      DiffOp.evalAnalytic_congr hev_ih, hLm_eq, crumUnitIntertwiner_def,
      DiffOp.evalAnalytic_firstOrderOp 1 _ _ x (by simp) hweight_den,
      evalReal_one, one_mul, ← hφm_eq x hx, ← hdt_eq]
    have hSJ := ODE.analyticWronskian_pair_wronskian (ψ := ψ₀) (f := ψₘ) (g := φ j) (x := x)
      (fun i ↦ ((hqr _).2.1 x hx).1.of_le (by simp))
      (((hqr _).2.1 x hx).1.of_le (by simp))
      (((hqr j).2.1 x hx).1.of_le (by simp))
    have hcdW0 : ContDiffAt ℝ (2 : ℕ) (ODE.analyticWronskian ψ₀) x :=
      ODE.contDiffAt_analyticWronskian (n := 2) fun i ↦ ((hqr _).2.1 x hx).1.of_le (by simp)
    have hcdW1 : ContDiffAt ℝ (2 : ℕ) (ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ)) x :=
      ODE.contDiffAt_analyticWronskian (n := 2) fun i ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa using ((hqr ⟨m, hm⟩).2.1 x hx).1.of_le (by simp)
        · simpa using ((hqr (Fin.castLE hm_le i')).2.1 x hx).1.of_le (by simp)
    have hcdW2 : ContDiffAt ℝ (2 : ℕ) (ODE.analyticWronskian (Fin.snoc ψ₀ (φ j))) x :=
      ODE.contDiffAt_analyticWronskian (n := 2) fun i ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa using ((hqr j).2.1 x hx).1.of_le (by simp)
        · simpa using ((hqr (Fin.castLE hm_le i')).2.1 x hx).1.of_le (by simp)
    let F : Fin 2 → ℝ → ℝ := ![fun t ↦ ODE.analyticWronskian (Fin.snoc ψ₀ ψₘ) t,
      fun t ↦ ODE.analyticWronskian (Fin.snoc ψ₀ (φ j)) t]
    have hmul : ODE.analyticWronskian ![φₘ, χₘ] x =
        (ODE.analyticWronskian ψ₀ x)⁻¹ ^ 2 * ODE.analyticWronskian F x := by
      have hrew : ![φₘ, χₘ] = fun l t ↦ (ODE.analyticWronskian ψ₀ t)⁻¹ * F l t := by
        ext l t
        fin_cases l <;> simp [F, φₘ, χₘ, ODE.crumTransform_def, div_eq_inv_mul]
      rw [hrew]
      refine ODE.analyticWronskian_mul_left (hcdW0.inv (hW_m_ne x hx)) fun l ↦ ?_
      fin_cases l <;> [exact hcdW1; exact hcdW2]
    have hsn_next : Fin.snoc (α := fun _ ↦ ℝ → ℝ) (Fin.snoc ψ₀ ψₘ) (φ j) =
        Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun i : Fin (m + 1) ↦ φ (Fin.castLE hm i)) (φ j) := by
      ext i t
      refine Fin.lastCases (by simp) (fun i' ↦ ?_) i
      refine Fin.lastCases (by simp [ψₘ]; rfl) (fun i'' ↦ ?_) i'
      simp [ψ₀]
    rw [ODE.darbouxTransform_def, hmul, hSJ, hsn_next]
    simp only [φₘ, ODE.crumTransform_def]
    have hW0_nz := hW_m_ne x hx
    have hW1_nz := hW_m1_ne x hx
    rw [← hsn_m]
    field_simp

end CrumLemmas

section MainTheorem

/-- **Algebraic reduction for Lemma 2.10**: the intertwining relation
`\tilde A_k \tilde T_k = \tilde T_{k+1} \tilde A_k` is equivalent to the Riccati equation
`p (\tilde w_k' + \tilde w_k^2) + \tilde q_k \tilde w_k + \tilde r_k = C \lambda_k`. -/
private theorem crumUnitIntertwiner_mul_crumUnitOp_of_riccati {n : ℕ} {p q₀ r₀ : RatFunc ℝ}
    (u : Fin n → RatFunc ℝ) (k : Fin n) {lam : ℝ}
    (hric : p * (RatFunc.deriv (crumIntertwinerWeight (fun _ ↦ 1) u k) +
        crumIntertwinerWeight (fun _ ↦ 1) u k ^ 2) +
      crumFirstCoeff p q₀ (fun _ ↦ 1) k.val (Nat.le_of_lt_succ k.castSucc.isLt) *
        crumIntertwinerWeight (fun _ ↦ 1) u k +
      crumZeroCoeff p q₀ r₀ (fun _ ↦ 1) u k.val (Nat.le_of_lt_succ k.castSucc.isLt) =
      RatFunc.C lam) :
    crumUnitIntertwiner u k * crumUnitOp p q₀ r₀ u k.castSucc =
      crumUnitOp p q₀ r₀ u k.succ * crumUnitIntertwiner u k := by
  have h1 := firstOrderOp_one_mul_secondOrderOp_eq hric
  rw [crumUnitIntertwiner_def, crumUnitOp_def, crumUnitOp_def]
  change firstOrderOp 1 (crumIntertwinerWeight (fun _ ↦ 1) u k) *
      secondOrderOp p (crumFirstCoeff p q₀ (fun _ ↦ 1) k.val (Nat.le_of_lt_succ k.castSucc.isLt))
        (crumZeroCoeff p q₀ r₀ (fun _ ↦ 1) u k.val (Nat.le_of_lt_succ k.castSucc.isLt)) = _
  rw [h1]
  congr 1
  rw [secondOrderOp_eq_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp [crumFirstCoeff_def]
    ring
  · simp only [crumZeroCoeff_def, crumGaugeSum_one_gauge, mul_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, RatFunc.deriv_zero, zero_add, zero_mul,
      crumIntertwinerWeight_def, crumFirstCoeff_def, Fin.val_succ]
    have h1' : ((k.val + 1 : ℕ) : RatFunc ℝ) = (k.val : RatFunc ℝ) + 1 := by push_cast; rfl
    have h2' : (((k.val + 1) * (k.val + 1 - 1) : ℕ) : RatFunc ℝ) / 2 =
        (((k.val * (k.val - 1) : ℕ) : RatFunc ℝ) / 2) + (k.val : RatFunc ℝ) := by
      cases hk : k.val with
      | zero => simp
      | succ m => push_cast; ring
    rw [h1', h2']
    simp only [RatFunc.deriv_add, RatFunc.deriv_sub, RatFunc.deriv_mul]
    have hder_k : RatFunc.deriv (k.val : RatFunc ℝ) = 0 := by
      rw [show (k.val : RatFunc ℝ) = RatFunc.C (k.val : ℝ) by simp]
      exact RatFunc.deriv_C (k.val : ℝ)
    rw [hder_k, zero_mul, zero_add]
    ring

/-- **Lemma 2.10**: for a second-order operator `T₀ = p D^2 + q₀ D + r₀`
(`p ≠ 0`) with `n` quasi-rational eigenfunctions `φ_0, ..., φ_{n-1}` having distinct eigenvalues
`λ_0, ..., λ_{n-1}`, the unit-gauge (`b = 1`) Crum operators `\tilde T_k` and intertwiners
`\tilde A_k` form an `n`-step rational Darboux chain:
`\tilde A_k \tilde T_k = \tilde T_{k+1} \tilde A_k`. -/
theorem isDarbouxChainWith_crumUnitOp_of_distinct_eigenvalues {n : ℕ} {a b : ℝ}
    {p q₀ r₀ : RatFunc ℝ} {φ : Fin n → ℝ → ℝ} {u : Fin n → RatFunc ℝ} {lam : Fin n → ℝ}
    (hp : p ≠ 0)
    (hqr : ∀ j : Fin n, IsQuasiRationalOn a b (φ j))
    (hu : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b,
      (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x)
    (hreg : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).IsRegularAt x)
    (heig : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic (φ j) x =
      lam j * φ j x)
    (hlam_inj : Function.Injective lam) :
    DiffOp.IsDarbouxChainWith (crumUnitOp p q₀ r₀ u) (crumUnitIntertwiner u) := by
  rw [DiffOp.isDarbouxChainWith_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [crumUnitOp_def, isOrder_secondOrderOp_iff]; exact hp
  · rw [crumUnitIntertwiner_def, isOrder_firstOrderOp_iff]; exact one_ne_zero
  · have hdet_ne : ∀ (r : ℕ) (hr : r ≤ n),
        wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i)) ≠ 0 :=
      fun r hr ↦ wronskianRatDet_prefix_ne_zero_of_distinct_eigenvalues
        hp hqr hu hreg heig hlam_inj r hr
    have hab : ∀ (k : Fin n), a < b := fun k ↦ (hqr k).1
    have hchain : ∀ (m : ℕ) (hm : m ≤ n),
        ∀ (k : Fin m),
          crumUnitIntertwiner u (Fin.castLE hm k) * crumUnitOp p q₀ r₀ u ⟨k.val, by omega⟩ =
            crumUnitOp p q₀ r₀ u ⟨k.val + 1, by omega⟩ *
              crumUnitIntertwiner u (Fin.castLE hm k) := by
      intro m
      induction m with
      | zero => intro _ k; exact k.elim0
      | succ m ih =>
        intro hm k
        by_cases hkm : k.val < m
        · exact ih (Nat.le_of_lt hm) ⟨k.val, hkm⟩
        · have hk_eq : k.val = m := by omega
          have hm_lt : m < n := hm
          have hprev : ∀ j : Fin m,
              crumUnitIntertwiner u (Fin.castLE (Nat.le_of_lt hm) j) *
                crumUnitOp p q₀ r₀ u ⟨j.val, by omega⟩ =
                crumUnitOp p q₀ r₀ u ⟨j.val + 1, by omega⟩ *
                  crumUnitIntertwiner u (Fin.castLE (Nat.le_of_lt hm) j) :=
            ih (Nat.le_of_lt hm)
          let T_prev : Fin (m + 1) → DiffOp ℝ := fun j ↦
            crumUnitOp p q₀ r₀ u ⟨j.val, by omega⟩
          let A_prev : Fin m → DiffOp ℝ := fun j ↦
            crumUnitIntertwiner u ⟨j.val, by omega⟩
          have hchain_prev : DiffOp.IsDarbouxChainWith T_prev A_prev := by
            rw [DiffOp.isDarbouxChainWith_def]
            refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
            · dsimp only [T_prev]; rw [crumUnitOp_def, isOrder_secondOrderOp_iff]; exact hp
            · dsimp only [A_prev]
              rw [crumUnitIntertwiner_def, isOrder_firstOrderOp_iff]; exact one_ne_zero
            · exact hprev j
          have hprod_int := DiffOp.descendingOpProd_intertwine hchain_prev m le_rfl
          have hab₀ : a < b := hab ⟨m, hm_lt⟩
          let S_W : Fin (n + 1) → ℝ[X] := fun r ↦
            let W := wronskianRatDet
              (fun i : Fin r.val ↦ u (Fin.castLE (Nat.le_of_lt_succ r.isLt) i))
            W.num * W.denom
          let S_u : Fin n → ℝ[X] := fun i ↦ (u i).denom
          let S_T : Fin 3 → ℝ[X] := fun j ↦
            match j with
            | 0 => r₀.denom
            | 1 => q₀.denom
            | 2 => p.denom
          have hSW : ∀ r ∈ Finset.univ, S_W r ≠ 0 := fun r _ ↦
            mul_ne_zero (RatFunc.num_ne_zero (hdet_ne r.val (Nat.le_of_lt_succ r.isLt)))
              (wronskianRatDet _).denom_ne_zero
          have hSu : ∀ i ∈ Finset.univ, S_u i ≠ 0 := fun i _ ↦ (u i).denom_ne_zero
          have hST : ∀ j ∈ Finset.univ, S_T j ≠ 0 := fun j _ ↦ by
            fin_cases j <;> simp [S_T, RatFunc.denom_ne_zero]
          obtain ⟨c₁, d₁, hc₁d₁, hac₁, hd₁b, hSW_ne⟩ :=
            exists_subinterval_Ioo_forall_ne_zero hab₀ Finset.univ S_W hSW
          obtain ⟨c₂, d₂, hc₂d₂, hc₁₂, hd₂₁, hSu_ne⟩ :=
            exists_subinterval_Ioo_forall_ne_zero hc₁d₁ Finset.univ S_u hSu
          obtain ⟨c, d, hcd, hc₂c, hdd₂, hST_ne⟩ :=
            exists_subinterval_Ioo_forall_ne_zero hc₂d₂ Finset.univ S_T hST
          have hcd_ab : Set.Ioo c d ⊆ Set.Ioo a b :=
            Set.Ioo_subset_Ioo (hac₁.trans (hc₁₂.trans hc₂c)) (hdd₂.trans (hd₂₁.trans hd₁b))
          have hdet_cd : ∀ (r : ℕ) (hr : r ≤ n), ∀ t ∈ Set.Ioo c d,
              (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))).denom.eval t ≠ 0 ∧
              evalReal (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))) t ≠ 0 := by
            intro r hr t ht
            have ht₁ : t ∈ Set.Ioo c₁ d₁ :=
              Set.Ioo_subset_Ioo (hc₁₂.trans hc₂c) (hdd₂.trans hd₂₁) ht
            have hne := hSW_ne ⟨r, Nat.lt_succ_of_le hr⟩ (Finset.mem_univ _) t ht₁
            have hnum : (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))).num.eval t ≠ 0 :=
              left_ne_zero_of_mul (by simpa [S_W, Polynomial.eval_mul] using hne)
            have hden : (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))).denom.eval t ≠ 0 :=
              right_ne_zero_of_mul (by simpa [S_W, Polynomial.eval_mul] using hne)
            exact ⟨hden, by simp [evalReal_def, hnum, hden]⟩
          have hu_cd : ∀ i : Fin n, ∀ t ∈ Set.Ioo c d, (u i).denom.eval t ≠ 0 := fun i t ht ↦
            hSu_ne i (Finset.mem_univ i) t (Set.Ioo_subset_Ioo hc₂c hdd₂ ht)
          have hreg_p : ∀ t ∈ Set.Ioo c d, p.denom.eval t ≠ 0 := fun t ht ↦
            hST_ne 2 (Finset.mem_univ 2) t ht
          have hreg_q : ∀ t ∈ Set.Ioo c d, q₀.denom.eval t ≠ 0 := fun t ht ↦
            hST_ne 1 (Finset.mem_univ 1) t ht
          have hreg_r : ∀ t ∈ Set.Ioo c d, r₀.denom.eval t ≠ 0 := fun t ht ↦
            hST_ne 0 (Finset.mem_univ 0) t ht
          have hu_eval_cd : ∀ i : Fin n, ∀ t ∈ Set.Ioo c d,
              _root_.deriv (φ i) t / φ i t = evalReal (u i) t := fun i t ht ↦
            hu i t (hcd_ab ht) (hu_cd i t ht)
          have hqr_cd : ∀ i : Fin n, IsQuasiRationalOn c d (φ i) := fun i ↦
            (hqr i).mono hcd (hac₁.trans (hc₁₂.trans hc₂c)) (hdd₂.trans (hd₂₁.trans hd₁b))
          have hυ_eq : ∀ (r : ℕ) (hr : r ≤ n) (t : ℝ), t ∈ Set.Ioo c d →
              (crumWronskianLogDeriv u r hr).denom.eval t ≠ 0 ∧
              _root_.deriv (ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i))) t /
                ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) t =
                evalReal (crumWronskianLogDeriv u r hr) t := fun r hr _ ht ↦
            deriv_analyticWronskian_div_eq_crumWronskianLogDeriv
              hqr_cd hu_cd hu_eval_cd hdet_cd r hr ht
          let ψ₀ : Fin m → ℝ → ℝ := fun i ↦ φ (Fin.castLE (Nat.le_of_lt hm_lt) i)
          let tψ : ℝ → ℝ := fun t ↦ ODE.crumTransform ψ₀ (φ ⟨m, hm_lt⟩) t
          have hW_nz : ∀ (r : ℕ) (hr : r ≤ n) (t : ℝ), t ∈ Set.Ioo c d →
              ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) t ≠ 0 := by
            intro r hr t ht
            rw [analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet
              (u := fun i : Fin r ↦ u (Fin.castLE hr i))
              (fun i ↦ ((hqr _).2.1 t (hcd_ab ht)).1.of_le (by simp))
              (fun i ↦ ((hqr _).2.1 t (hcd_ab ht)).2)
              (fun i ↦ hu_cd _ t ht)
              (fun i ↦ (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ hu_eval_cd _ s hs)]
            exact mul_ne_zero
              (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((hqr _).2.1 t (hcd_ab ht)).2)
              (hdet_cd r hr t ht).2
          have hsn_m1 : Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩) =
              fun i : Fin (m + 1) ↦ φ (Fin.castLE hm_lt i) := by
            ext i s; refine Fin.lastCases (by simp; rfl) (fun _ ↦ by simp [ψ₀]) i
          have hW_smooth : ∀ (r : ℕ) (hr : r ≤ n) (t : ℝ), t ∈ Set.Ioo c d →
              ContDiffAt ℝ ∞ (ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i))) t := by
            intro r hr t ht
            have hdet_fn : ODE.analyticWronskian (fun i : Fin r ↦ φ (Fin.castLE hr i)) =ᶠ[𝓝 t]
                fun s ↦ (∏ i : Fin r, φ (Fin.castLE hr i) s) *
                  evalReal (wronskianRatDet (fun i : Fin r ↦ u (Fin.castLE hr i))) s :=
              (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦
                analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet
                  (fun i ↦ ((hqr _).2.1 s (hcd_ab hs)).1.of_le (by simp))
                  (fun i ↦ ((hqr _).2.1 s (hcd_ab hs)).2)
                  (fun i ↦ hu_cd _ s hs)
                  (fun i ↦ (isOpen_Ioo.eventually_mem hs).mono fun y hy ↦ hu_eval_cd _ y hy)
            exact (ContDiffAt.mul
              (contDiffAt_prod (t := Finset.univ)
                (f := fun (i : Fin r) s ↦ φ (Fin.castLE hr i) s)
                fun i _ ↦ ((hqr _).2.1 t (hcd_ab ht)).1)
              (contDiffAt_evalReal (hdet_cd r hr t ht).1)).congr_of_eventuallyEq hdet_fn
          let L_prev : ℕ → DiffOp ℝ := fun i ↦ if hi : i < m then A_prev ⟨i, hi⟩ else 1
          have hL_congr : DiffOp.descendingOpProd L_prev m =
              DiffOp.descendingOpProd
                (fun i ↦ if hi : i < n then crumUnitIntertwiner u ⟨i, hi⟩ else 1) m := by
            refine DiffOp.descendingOpProd_congr fun i hi ↦ ?_
            have hi_n : i < n := lt_trans hi hm_lt
            dsimp only [L_prev, A_prev]
            split_ifs; rfl
          have htψ_eq : ∀ t ∈ Set.Ioo c d,
              (DiffOp.descendingOpProd L_prev m).evalAnalytic (φ ⟨m, hm_lt⟩) t = tψ t := by
            intro t ht; rw [hL_congr]
            exact evalAnalytic_descendingOpProd_crumUnitIntertwiner hqr_cd
              (fun i x hx ↦ hu i x (hcd_ab hx)) hdet_cd m (Nat.le_of_lt hm_lt) ⟨m, hm_lt⟩
              le_rfl t ht
          have htψ_qr : IsQuasiRationalOn c d tψ := by
            refine ⟨hcd, fun t ht ↦ ?_, ⟨crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm_lt⟩,
              fun t ht ↦ ?_⟩⟩
            · have hcd0 := hW_smooth m (Nat.le_of_lt hm_lt) t ht
              have hcd1 :
                  ContDiffAt ℝ ∞ (ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩))) t := by
                rw [hsn_m1]; exact hW_smooth (m + 1) hm_lt t ht
              have hW1_nz : ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩)) t ≠ 0 := by
                rw [hsn_m1]; exact hW_nz (m + 1) hm_lt t ht
              exact ⟨ContDiffAt.div hcd1 hcd0 (hW_nz m (Nat.le_of_lt hm_lt) t ht),
                div_ne_zero hW1_nz (hW_nz m (Nat.le_of_lt hm_lt) t ht)⟩
            · have hden_w : (crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm_lt⟩).denom.eval t ≠ 0 := by
                simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add]
                exact denom_sub_eval_ne_zero (hυ_eq (m + 1) hm_lt t ht).1
                  (hυ_eq m (Nat.le_of_lt hm_lt) t ht).1
              refine ⟨hden_w, ?_⟩
              have hcd0 : DifferentiableAt ℝ (ODE.analyticWronskian ψ₀) t :=
                (hW_smooth m (Nat.le_of_lt hm_lt) t ht).differentiableAt (by simp)
              have hcd1 :
                  DifferentiableAt ℝ (ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩))) t := by
                rw [hsn_m1]; exact (hW_smooth (m + 1) hm_lt t ht).differentiableAt (by simp)
              have hW0_nz : ODE.analyticWronskian ψ₀ t ≠ 0 := hW_nz m (Nat.le_of_lt hm_lt) t ht
              have hW1_nz : ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩)) t ≠ 0 := by
                rw [hsn_m1]; exact hW_nz (m + 1) hm_lt t ht
              have hυ0 : _root_.deriv (ODE.analyticWronskian ψ₀) t /
                  ODE.analyticWronskian ψ₀ t =
                  evalReal (crumWronskianLogDeriv u m (Nat.le_of_lt hm_lt)) t :=
                (hυ_eq m (Nat.le_of_lt hm_lt) t ht).2
              have hυ1 := (hυ_eq (m + 1) hm_lt t ht).2
              rw [← hsn_m1] at hυ1
              have hder_tψ : HasDerivAt tψ
                  ((_root_.deriv (ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩))) t *
                      ODE.analyticWronskian ψ₀ t -
                    ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩)) t *
                      _root_.deriv (ODE.analyticWronskian ψ₀) t) /
                    (ODE.analyticWronskian ψ₀ t) ^ 2) t :=
                HasDerivAt.fun_div hcd1.hasDerivAt hcd0.hasDerivAt hW0_nz
              rw [hder_tψ.deriv]
              simp only [tψ, ODE.crumTransform_def, crumIntertwinerWeight_def,
                crumGaugeSum_one_gauge, zero_add]
              rw [evalReal_sub (hυ_eq (m + 1) hm_lt t ht).1 (hυ_eq m (Nat.le_of_lt hm_lt) t ht).1,
                ← hυ1, ← hυ0]
              field_simp
          have hL_reg : ∀ t ∈ Set.Ioo c d, (DiffOp.descendingOpProd L_prev m).IsRegularAt t := by
            intro t ht
            have haux :
                ∀ (r : ℕ) (hr : r ≤ m), (DiffOp.descendingOpProd L_prev r).IsRegularAt t := by
              intro r hr; induction r with
              | zero =>
                simp only [DiffOp.descendingOpProd_zero]
                intro s
                have hc : ((1 : DiffOp ℝ).coeff s) = if s = 0 then 1 else 0 := by
                  rw [← DiffOp.C_one]; exact DiffOp.coeff_C 1 s
                rw [hc]; split_ifs <;> simp
              | succ r ihr =>
                rw [DiffOp.descendingOpProd_succ]
                refine DiffOp.IsRegularAt.mul ?_ (ihr (Nat.le_of_lt hr))
                have hLr : L_prev r = crumUnitIntertwiner u ⟨r, lt_of_lt_of_le hr hm_lt.le⟩ := by
                  have hr_lt : r < m := hr
                  dsimp only [L_prev, A_prev]
                  split_ifs; rfl
                rw [hLr, crumUnitIntertwiner_def]
                refine DiffOp.isRegularAt_firstOrderOp (by simp) ?_
                simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add]
                exact denom_sub_eval_ne_zero
                  (hυ_eq (r + 1) (lt_of_lt_of_le hr hm_lt.le) t ht).1
                  (hυ_eq r (Nat.le_of_lt (lt_of_lt_of_le hr hm_lt.le)) t ht).1
            exact haux m le_rfl
          have hTprev_reg : ∀ t ∈ Set.Ioo c d, (T_prev ⟨m, Nat.lt_succ_self m⟩).IsRegularAt t := by
            intro t ht; dsimp only [T_prev]; rw [crumUnitOp_def]
            have hCm : (m : RatFunc ℝ) = RatFunc.C (m : ℝ) := (map_natCast RatFunc.C m).symm
            have hC2 : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
            have hCm2 : ((m * (m - 1) : ℕ) : RatFunc ℝ) =
                RatFunc.C ((m * (m - 1) : ℕ) : ℝ) := (map_natCast RatFunc.C _).symm
            refine DiffOp.isRegularAt_secondOrderOp (hreg_p t ht) ?_ ?_
            · simp only [crumFirstCoeff_def, crumGaugeSum_one_gauge, mul_zero, sub_zero]
              exact denom_add_eval_ne_zero (hreg_q t ht) (denom_mul_eval_ne_zero
                (by rw [hCm]; exact denom_C_eval_ne_zero _ _)
                (denom_deriv_eval_ne_zero (hreg_p t ht)))
            · simp only [crumZeroCoeff_def, crumGaugeSum_one_gauge, sub_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, RatFunc.deriv_zero, zero_add,
                zero_mul]
              exact denom_add_eval_ne_zero (denom_add_eval_ne_zero (denom_add_eval_ne_zero
                (denom_add_eval_ne_zero (hreg_r t ht)
                  (denom_mul_eval_ne_zero (by rw [hCm]; exact denom_C_eval_ne_zero _ _)
                    (denom_deriv_eval_ne_zero (hreg_q t ht))))
                (denom_mul_eval_ne_zero
                  (denom_div_eval_ne_zero (by rw [hCm2]; exact denom_C_eval_ne_zero _ _)
                    (by rw [hC2, evalReal_C]; norm_num))
                  (denom_deriv_eval_ne_zero (denom_deriv_eval_ne_zero (hreg_p t ht)))))
                (denom_mul_eval_ne_zero (hυ_eq m (Nat.le_of_lt hm_lt) t ht).1
                  (denom_deriv_eval_ne_zero (hreg_p t ht))))
                (denom_mul_eval_ne_zero
                  (denom_mul_eval_ne_zero (by rw [hC2]; exact denom_C_eval_ne_zero _ _)
                    (denom_deriv_eval_ne_zero (hυ_eq m (Nat.le_of_lt hm_lt) t ht).1))
                  (hreg_p t ht))
          have hT0_reg : ∀ t ∈ Set.Ioo c d, (T_prev 0).IsRegularAt t := fun t ht ↦ by
            simpa [T_prev] using hreg t (hcd_ab ht)
          have htψ_eig : ∀ t ∈ Set.Ioo c d,
              (T_prev ⟨m, Nat.lt_succ_self m⟩).evalAnalytic tψ t =
                lam ⟨m, hm_lt⟩ * tψ t := fun t ht ↦ by
            have hL_ev :
                (DiffOp.descendingOpProd L_prev m).evalAnalytic (φ ⟨m, hm_lt⟩) =ᶠ[𝓝 t] tψ :=
              (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ htψ_eq s hs
            have hT0_ev : (T_prev 0).evalAnalytic (φ ⟨m, hm_lt⟩) =ᶠ[𝓝 t]
                fun s ↦ lam ⟨m, hm_lt⟩ * φ ⟨m, hm_lt⟩ s :=
              (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ by
                simpa [T_prev] using heig ⟨m, hm_lt⟩ s (hcd_ab hs)
            have hφm_cd : ContDiffAt ℝ ∞ (φ ⟨m, hm_lt⟩) t :=
              ((hqr ⟨m, hm_lt⟩).2.1 t (hcd_ab ht)).1
            have hsmul_L : (DiffOp.descendingOpProd L_prev m).evalAnalytic
                (fun s ↦ lam ⟨m, hm_lt⟩ * φ ⟨m, hm_lt⟩ s) t =
                lam ⟨m, hm_lt⟩ *
                  (DiffOp.descendingOpProd L_prev m).evalAnalytic (φ ⟨m, hm_lt⟩) t := by
              rw [DiffOp.evalAnalytic_def, DiffOp.evalAnalytic_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr_mem ↦ ?_
              have hder : ∀ s, _root_.deriv^[r] (fun y ↦ lam ⟨m, hm_lt⟩ * φ ⟨m, hm_lt⟩ y) s =
                  lam ⟨m, hm_lt⟩ * _root_.deriv^[r] (φ ⟨m, hm_lt⟩) s := by
                clear hL_ev hT0_ev hr_mem
                induction r with
                | zero => intro s; simp
                | succ r ihr =>
                  intro s
                  have hev_d : _root_.deriv^[r] (fun y ↦ lam ⟨m, hm_lt⟩ * φ ⟨m, hm_lt⟩ y) =
                      fun y ↦ lam ⟨m, hm_lt⟩ * _root_.deriv^[r] (φ ⟨m, hm_lt⟩) y :=
                    funext fun y ↦ ihr y
                  rw [Function.iterate_succ_apply', hev_d, deriv_const_mul_field,
                    Function.iterate_succ_apply']
              rw [hder t]; ring
            have hL0_eq :
                (T_prev ⟨m, Nat.lt_succ_self m⟩ * DiffOp.descendingOpProd L_prev m).evalAnalytic
                  (φ ⟨m, hm_lt⟩) t =
                (DiffOp.descendingOpProd L_prev m * T_prev 0).evalAnalytic (φ ⟨m, hm_lt⟩) t := by
              rw [hprod_int]
            rw [← DiffOp.evalAnalytic_congr hL_ev,
              ← DiffOp.evalAnalytic_mul_of_contDiffAt_infty (hTprev_reg t ht) (hL_reg t ht) hφm_cd,
              hL0_eq,
              DiffOp.evalAnalytic_mul_of_contDiffAt_infty (hL_reg t ht) (hT0_reg t ht) hφm_cd,
              DiffOp.evalAnalytic_congr hT0_ev, hsmul_L, htψ_eq t ht]
          have hric_m : p * (RatFunc.deriv (crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm_lt⟩) +
                  crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm_lt⟩ ^ 2) +
                crumFirstCoeff p q₀ (fun _ ↦ 1) m (Nat.le_of_lt hm_lt) *
                  crumIntertwinerWeight (fun _ ↦ 1) u ⟨m, hm_lt⟩ +
                crumZeroCoeff p q₀ r₀ (fun _ ↦ 1) u m (Nat.le_of_lt hm_lt) =
                RatFunc.C (lam ⟨m, hm_lt⟩) := by
            refine riccati_eq_C_of_evalAnalytic_eq htψ_qr ?_ hreg_p ?_ ?_ ?_
            · intro t ht _
              have hcd0 : DifferentiableAt ℝ (ODE.analyticWronskian ψ₀) t :=
                (hW_smooth m (Nat.le_of_lt hm_lt) t ht).differentiableAt (by simp)
              have hcd1 :
                  DifferentiableAt ℝ (ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩))) t := by
                rw [hsn_m1]; exact (hW_smooth (m + 1) hm_lt t ht).differentiableAt (by simp)
              have hW0_nz : ODE.analyticWronskian ψ₀ t ≠ 0 := hW_nz m (Nat.le_of_lt hm_lt) t ht
              have hW1_nz : ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩)) t ≠ 0 := by
                rw [hsn_m1]; exact hW_nz (m + 1) hm_lt t ht
              have hυ0 : _root_.deriv (ODE.analyticWronskian ψ₀) t /
                  ODE.analyticWronskian ψ₀ t =
                  evalReal (crumWronskianLogDeriv u m (Nat.le_of_lt hm_lt)) t :=
                (hυ_eq m (Nat.le_of_lt hm_lt) t ht).2
              have hυ1 := (hυ_eq (m + 1) hm_lt t ht).2
              rw [← hsn_m1] at hυ1
              have hder_tψ : HasDerivAt tψ
                  ((_root_.deriv (ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩))) t *
                      ODE.analyticWronskian ψ₀ t -
                    ODE.analyticWronskian (Fin.snoc ψ₀ (φ ⟨m, hm_lt⟩)) t *
                      _root_.deriv (ODE.analyticWronskian ψ₀) t) /
                    (ODE.analyticWronskian ψ₀ t) ^ 2) t :=
                HasDerivAt.fun_div hcd1.hasDerivAt hcd0.hasDerivAt hW0_nz
              rw [hder_tψ.deriv]
              simp only [tψ, ODE.crumTransform_def, crumIntertwinerWeight_def,
                crumGaugeSum_one_gauge, zero_add]
              rw [evalReal_sub (hυ_eq (m + 1) hm_lt t ht).1 (hυ_eq m (Nat.le_of_lt hm_lt) t ht).1,
                ← hυ1, ← hυ0]
              field_simp
            · intro t ht
              simp only [crumFirstCoeff_def, crumGaugeSum_one_gauge, mul_zero, sub_zero]
              have hCm : (m : RatFunc ℝ) = RatFunc.C (m : ℝ) := (map_natCast RatFunc.C m).symm
              exact denom_add_eval_ne_zero (hreg_q t ht) (denom_mul_eval_ne_zero
                (by rw [hCm]; exact denom_C_eval_ne_zero _ _)
                (denom_deriv_eval_ne_zero (hreg_p t ht)))
            · intro t ht
              have hregm := hTprev_reg t ht 0
              simpa [T_prev, crumUnitOp_def, coeff_secondOrderOp] using hregm
            · intro t ht
              simpa [T_prev, crumUnitOp_def] using htψ_eig t ht
          have hstep_m := crumUnitIntertwiner_mul_crumUnitOp_of_riccati u ⟨m, hm_lt⟩ hric_m
          have h_eq1 : (Fin.castLE hm k : Fin n) = ⟨m, hm_lt⟩ := Fin.ext hk_eq
          have h_eq2 : (⟨k.val, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨m, hm_lt⟩ :=
            Fin.ext hk_eq
          have h_eq3 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨m, hm_lt⟩ :=
            Fin.ext (by simp [hk_eq])
          rw [h_eq1, h_eq2, h_eq3]; exact hstep_m
    exact fun k ↦ hchain n le_rfl ⟨k.val, k.isLt⟩

/-- **Theorem 2.7**: for any second-order rational differential operator
`T₀ = p D^2 + q₀ D + r₀` (`p ≠ 0`), any `n` quasi-rational eigenfunctions `φ_0, ..., φ_{n-1}`
on `(a, b)` with distinct eigenvalues `λ_0, ..., λ_{n-1}` and rational logarithmic derivatives
`u_j = φ_j' / φ_j`, and any nonzero rational factorization gauges `b_0, ..., b_{n-1} ∈ ℝ(X)ˣ`,
the generalized Crum operators `T_k = crumOp p q₀ r₀ b u k` and `A_k = crumIntertwiner b u k` form
an `n`-step Darboux chain `A_k T_k = T_{k+1} A_k`. -/
theorem isDarbouxChainWith_crumOp_of_distinct_eigenvalues {n : ℕ} {a b₀ : ℝ}
    {p q₀ r₀ : RatFunc ℝ} {φ : Fin n → ℝ → ℝ} {b u : Fin n → RatFunc ℝ} {lam : Fin n → ℝ}
    (hp : p ≠ 0) (hb : ∀ j : Fin n, b j ≠ 0)
    (hqr : ∀ j : Fin n, IsQuasiRationalOn a b₀ (φ j))
    (hu : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b₀,
      (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x)
    (hreg : ∀ x ∈ Set.Ioo a b₀, (secondOrderOp p q₀ r₀).IsRegularAt x)
    (heig : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b₀, (secondOrderOp p q₀ r₀).evalAnalytic (φ j) x =
      lam j * φ j x)
    (hlam_inj : Function.Injective lam) :
    DiffOp.IsDarbouxChainWith (crumOp p q₀ r₀ b u) (crumIntertwiner b u) := by
  have hunit := isDarbouxChainWith_crumUnitOp_of_distinct_eigenvalues
    hp hqr hu hreg heig hlam_inj
  rw [DiffOp.isDarbouxChainWith_def] at hunit ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [crumOp_def, isOrder_secondOrderOp_iff]; exact hp
  · rw [crumIntertwiner_def, isOrder_firstOrderOp_iff]; exact hb k
  · rw [crumIntertwiner_eq_gauge_conj hb u k, crumOp_eq_gauge_conj p q₀ r₀ hb u k.castSucc,
      crumOp_eq_gauge_conj p q₀ r₀ hb u k.succ]
    set s₀ := crumGaugeProduct b k.val k.isLt.le
    set s₁ := crumGaugeProduct b (k.val + 1) k.isLt
    have hs₀ : s₀ ≠ 0 := crumGaugeProduct_ne_zero hb k.val k.isLt.le
    have hs₁ : s₁ ≠ 0 := crumGaugeProduct_ne_zero hb (k.val + 1) k.isLt
    have hinv₀ : DiffOp.C s₀⁻¹ * DiffOp.C s₀ = 1 := by
      rw [← DiffOp.C_mul, inv_mul_cancel₀ hs₀, DiffOp.C_one]
    have hinv₁ : DiffOp.C s₁⁻¹ * DiffOp.C s₁ = 1 := by
      rw [← DiffOp.C_mul, inv_mul_cancel₀ hs₁, DiffOp.C_one]
    have hcast : crumGaugeProduct b k.castSucc.val (Nat.le_of_lt_succ k.castSucc.isLt) = s₀ := rfl
    have hsucc : crumGaugeProduct b k.succ.val (Nat.le_of_lt_succ k.succ.isLt) = s₁ := rfl
    rw [hcast, hsucc]
    calc
      (DiffOp.C s₁ * crumUnitIntertwiner u k * DiffOp.C s₀⁻¹) *
          (DiffOp.C s₀ * crumUnitOp p q₀ r₀ u k.castSucc * DiffOp.C s₀⁻¹)
          = DiffOp.C s₁ * crumUnitIntertwiner u k * (DiffOp.C s₀⁻¹ * DiffOp.C s₀) *
              crumUnitOp p q₀ r₀ u k.castSucc * DiffOp.C s₀⁻¹ := by noncomm_ring
      _ = DiffOp.C s₁ * (crumUnitIntertwiner u k * crumUnitOp p q₀ r₀ u k.castSucc) *
            DiffOp.C s₀⁻¹ := by rw [hinv₀, mul_one]; noncomm_ring
      _ = DiffOp.C s₁ * (crumUnitOp p q₀ r₀ u k.succ * crumUnitIntertwiner u k) *
            DiffOp.C s₀⁻¹ := by rw [hunit.2.2 k]
      _ = DiffOp.C s₁ * crumUnitOp p q₀ r₀ u k.succ * (DiffOp.C s₁⁻¹ * DiffOp.C s₁) *
            crumUnitIntertwiner u k * DiffOp.C s₀⁻¹ := by rw [hinv₁, mul_one]; noncomm_ring
      _ = (DiffOp.C s₁ * crumUnitOp p q₀ r₀ u k.succ * DiffOp.C s₁⁻¹) *
            (DiffOp.C s₁ * crumUnitIntertwiner u k * DiffOp.C s₀⁻¹) := by noncomm_ring

/-! ### Remarks 2.8 & 2.12 and Non-Vacuity Witness -/

/-- **Remark 2.8 (Schrödinger specialization)**: when `p = -1`, `q₀ = 0`, and `b = 1`,
`crumOp (-1) 0 r₀ (fun _ ↦ 1) u (Fin.last n) = -D^2 + C (r₀ - 2 υ_n')`. -/
theorem crumOp_schrodinger_last {n : ℕ} (r₀ : RatFunc ℝ) (u : Fin n → RatFunc ℝ) :
    crumOp (-1) 0 r₀ (fun _ ↦ 1) u (Fin.last n) =
      secondOrderOp (-1) 0 (r₀ - 2 * RatFunc.deriv (crumWronskianLogDeriv u n le_rfl)) := by
  have hd1 : RatFunc.deriv (-1 : RatFunc ℝ) = 0 := by
    rw [show (-1 : RatFunc ℝ) = RatFunc.C (-1) by simp]; exact RatFunc.deriv_C (-1)
  simp only [crumOp_def, crumFirstCoeff_def, crumZeroCoeff_def, crumGaugeSum_one_gauge,
    Fin.val_last, RatFunc.deriv_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, hd1]
  congr 1; ring

/-- **Remark 2.8 (Analytic evaluation)**: on a pole-free interval `(a, b)`, the terminal
unit-gauge Schrödinger Crum operator agrees analytically with
`ODE.schrodingerOp (crumPotential (evalReal r₀) φ)`. -/
theorem evalAnalytic_crumOp_schrodinger {n : ℕ} {a b : ℝ} {r₀ : RatFunc ℝ}
    {φ : Fin n → ℝ → ℝ} {u : Fin n → RatFunc ℝ}
    (hqr : ∀ j : Fin n, IsQuasiRationalOn a b (φ j))
    (hu : ∀ j : Fin n, ∀ x ∈ Set.Ioo a b,
      (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x)
    (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (hdet : ∀ x ∈ Set.Ioo a b,
      (wronskianRatDet u).denom.eval x ≠ 0 ∧ evalReal (wronskianRatDet u) x ≠ 0)
    (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (crumOp (-1) 0 r₀ (fun _ ↦ 1) u (Fin.last n)).evalAnalytic y x =
      ODE.schrodingerOp (ODE.crumPotential (evalReal r₀) φ) y x := by
  have hu_den : ∀ j : Fin n, ∀ t ∈ Set.Ioo a b, (u j).denom.eval t ≠ 0 := fun j t ht ↦ by
    have hj_eq := (quasiRationalLogDeriv_eq_of_eqOn (hqr j) (hu j)).symm
    rw [hj_eq]; exact (quasiRationalLogDeriv_spec (hqr j) t ht).1
  have hu_val : ∀ j : Fin n, ∀ t ∈ Set.Ioo a b,
      _root_.deriv (φ j) t / φ j t = evalReal (u j) t := fun j t ht ↦ by
    have hj_eq := (quasiRationalLogDeriv_eq_of_eqOn (hqr j) (hu j)).symm
    rw [hj_eq]; exact (quasiRationalLogDeriv_spec (hqr j) t ht).2
  let υ := crumWronskianLogDeriv u n le_rfl
  have hυ_den : ∀ t ∈ Set.Ioo a b, υ.denom.eval t ≠ 0 := fun t ht ↦ by
    dsimp only [υ]; rw [crumWronskianLogDeriv_def]
    exact denom_add_eval_ne_zero
      (denom_sum_eval_ne_zero Finset.univ fun j _ ↦ hu_den j t ht)
      (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero (hdet t ht).1) (hdet t ht).2)
  have hev_log : _root_.deriv (fun t ↦ Real.log |ODE.analyticWronskian φ t|) =ᶠ[𝓝 x]
      fun t ↦ evalReal υ t := by
    refine (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ ?_
    have hev_Wt : ODE.analyticWronskian φ =ᶠ[𝓝 t]
        fun s ↦ (∏ j : Fin n, φ j s) * evalReal (wronskianRatDet u) s :=
      (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦
        analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet
          (fun j ↦ ((hqr j).2.1 s hs).1.of_le (by simp))
          (fun j ↦ ((hqr j).2.1 s hs).2) (fun j ↦ hu_den j s hs)
          (fun j ↦ (isOpen_Ioo.eventually_mem hs).mono fun y hy ↦ hu_val j y hy)
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s ↦ φ j s) (evalReal (u j) t * φ j t) t := fun j _ ↦ by
      have hd0 := (((hqr j).2.1 t ht).1.differentiableAt (by simp)).hasDerivAt
      have heq1 : _root_.deriv (φ j) t = evalReal (u j) t * φ j t := by
        rw [← hu_val j t ht, div_mul_cancel₀ _ ((hqr j).2.1 t ht).2]
      exact heq1 ▸ hd0
    have hd_prod : HasDerivAt (fun s ↦ ∏ j : Fin n, φ j s)
        ((∑ j : Fin n, evalReal (u j) t) * ∏ j : Fin n, φ j t) t := by
      refine (HasDerivAt.fun_finsetProd (u := Finset.univ) hterm).congr_deriv ?_
      calc
        ∑ i : Fin n, (Finset.univ.erase i).prod (fun k ↦ φ k t) * (evalReal (u i) t * φ i t)
            = ∑ i : Fin n, evalReal (u i) t *
                (φ i t * (Finset.univ.erase i).prod (fun k ↦ φ k t)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, evalReal (u i) t * ∏ k : Fin n, φ k t :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_prod_erase Finset.univ (fun k ↦ φ k t) (Finset.mem_univ i)]
        _ = _ := by rw [Finset.sum_mul]
    have hd_W : HasDerivAt (ODE.analyticWronskian φ)
        (((∑ j : Fin n, evalReal (u j) t) * ∏ j : Fin n, φ j t) *
          evalReal (wronskianRatDet u) t +
          (∏ j : Fin n, φ j t) * evalReal (RatFunc.deriv (wronskianRatDet u)) t) t := by
      have hm := HasDerivAt.fun_mul hd_prod (hasDerivAt_evalReal (hdet t ht).1)
      exact hm.congr_of_eventuallyEq hev_Wt
    have hW_nz : ODE.analyticWronskian φ t ≠ 0 := by
      rw [hev_Wt.self_of_nhds]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ((hqr j).2.1 t ht).2) (hdet t ht).2
    have hlog_d : HasDerivAt (fun s ↦ Real.log |ODE.analyticWronskian φ s|)
        ((_root_.deriv (ODE.analyticWronskian φ) t) / ODE.analyticWronskian φ t) t := by
      have hl := hd_W.log hW_nz; rw [hd_W.deriv]; simpa only [Real.log_abs] using hl
    dsimp only [υ]
    rw [hlog_d.deriv, hd_W.deriv, hev_Wt.self_of_nhds, crumWronskianLogDeriv_def]
    have hcast_u : (fun j : Fin n ↦ u (Fin.castLE le_rfl j)) = u := by ext j; rfl
    rw [hcast_u,
      evalReal_add (denom_sum_eval_ne_zero Finset.univ fun j _ ↦ hu_den j t ht)
        (denom_div_eval_ne_zero (denom_deriv_eval_ne_zero (hdet t ht).1) (hdet t ht).2),
      evalReal_sum Finset.univ fun j _ ↦ hu_den j t ht,
      evalReal_div (denom_deriv_eval_ne_zero (hdet t ht).1) (hdet t ht).1 (hdet t ht).2]
    have hprod_nz : (∏ j : Fin n, φ j t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ ((hqr j).2.1 t ht).2
    have hWrat_nz := (hdet t ht).2
    have hden_lhs : (∏ j : Fin n, φ j t) * evalReal (wronskianRatDet u) t ≠ 0 :=
      mul_ne_zero hprod_nz hWrat_nz
    field_simp
  have hC2 : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
  rw [crumOp_schrodinger_last, DiffOp.evalAnalytic_secondOrderOp, ODE.schrodingerOp_def,
    ODE.crumPotential_def, hev_log.deriv_eq, deriv_evalReal (hυ_den x hx),
    evalReal_sub (hr_reg x hx) (denom_mul_eval_ne_zero (by rw [hC2]; exact denom_C_eval_ne_zero _ _)
      (denom_deriv_eval_ne_zero (hυ_den x hx))),
    evalReal_mul (by rw [hC2]; exact denom_C_eval_ne_zero _ _)
      (denom_deriv_eval_ne_zero (hυ_den x hx)),
    evalReal_neg, evalReal_one, evalReal_zero, hC2, evalReal_C]
  ring

/-- **Remark 2.12 (Permutation invariance of `T_n`)**: the terminal operator
`crumOp p q₀ r₀ b u (Fin.last n)` depends on the seed eigenfunctions only as a set. -/
theorem crumOp_last_comp_perm {n : ℕ} (p q₀ r₀ : RatFunc ℝ) (b u : Fin n → RatFunc ℝ)
    (σ : Equiv.Perm (Fin n)) :
    crumOp p q₀ r₀ b (u ∘ σ) (Fin.last n) = crumOp p q₀ r₀ b u (Fin.last n) := by
  simp only [crumOp_def, crumFirstCoeff_def, crumZeroCoeff_def, Fin.val_last]
  rw [crumWronskianLogDeriv_comp_perm u σ]

/-- **Remark 2.12 (Gauge-product dependence of `T_n`)**: for nonzero gauges `b₁, b₂ : Fin n → K(X)`,
if `∏ j, b₁ j = ∏ j, b₂ j` then
`crumOp p q₀ r₀ b₁ u (Fin.last n) = crumOp p q₀ r₀ b₂ u (Fin.last n)`. -/
theorem crumOp_last_eq_of_prod_eq {K : Type*} [Field K] {n : ℕ} (p q₀ r₀ : RatFunc K)
    {b₁ b₂ : Fin n → RatFunc K} (hb₁ : ∀ j, b₁ j ≠ 0) (hb₂ : ∀ j, b₂ j ≠ 0)
    (hprod : (∏ j : Fin n, b₁ j) = ∏ j : Fin n, b₂ j) (u : Fin n → RatFunc K) :
    crumOp p q₀ r₀ b₁ u (Fin.last n) = crumOp p q₀ r₀ b₂ u (Fin.last n) := by
  have hs1 : crumGaugeProduct b₁ n le_rfl = ∏ j : Fin n, b₁ j := by simp [crumGaugeProduct_def]
  have hs2 : crumGaugeProduct b₂ n le_rfl = ∏ j : Fin n, b₂ j := by simp [crumGaugeProduct_def]
  have hs_eq : crumGaugeProduct b₁ n le_rfl = crumGaugeProduct b₂ n le_rfl :=
    hs1.trans (hprod.trans hs2.symm)
  have hσ_eq : crumGaugeSum b₁ n le_rfl = crumGaugeSum b₂ n le_rfl := by
    rw [← deriv_crumGaugeProduct_div hb₁ n le_rfl, ← deriv_crumGaugeProduct_div hb₂ n le_rfl, hs_eq]
  simp only [crumOp_def, crumFirstCoeff_def, crumZeroCoeff_def, Fin.val_last, hσ_eq]

/-- **Legendre 2-step rational Darboux witness** (`p = 1 - X^2`, `q₀ = -2 X`, `r₀ = 0`,
seeds `P₁ = X`, `P₂ = (3 X^2 - 1) / 2` with eigenvalues `λ₁ = -2`, `λ₂ = -6`, and nontrivial
gauges `b₁ = X`, `b₂ = 3 X^2 - 1`). -/
theorem legendreTwoStepDarboux_witness :
    let p : RatFunc ℝ := 1 - RatFunc.X ^ 2
    let q₀ : RatFunc ℝ := -2 * RatFunc.X
    let r₀ : RatFunc ℝ := 0
    let u : Fin 2 → RatFunc ℝ := ![1 / RatFunc.X, (6 * RatFunc.X) / (3 * RatFunc.X ^ 2 - 1)]
    let b : Fin 2 → RatFunc ℝ := ![RatFunc.X, 3 * RatFunc.X ^ 2 - 1]
    DiffOp.IsDarbouxChainWith (crumOp p q₀ r₀ b u) (crumIntertwiner b u) ∧
      wronskianRatDet u ≠ 0 ∧
      crumOp p q₀ r₀ b (u ∘ Equiv.swap 0 1) (Fin.last 2) =
        crumOp p q₀ r₀ b u (Fin.last 2) := by
  intro p q₀ r₀ u b
  let φ : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ (3 * x ^ 2 - 1) / 2]
  have hC2 : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
  have hC3 : (3 : RatFunc ℝ) = RatFunc.C 3 := (map_ofNat RatFunc.C 3).symm
  have hC6 : (6 : RatFunc ℝ) = RatFunc.C 6 := (map_ofNat RatFunc.C 6).symm
  have hp : p ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : RatFunc ℝ ↦ evalReal f 0) h0
    change evalReal (1 - RatFunc.X ^ 2) 0 = evalReal 0 0 at hev
    rw [evalReal_zero, evalReal_sub (by simp) (denom_pow_eval_ne_zero (by simp) 2),
      evalReal_one, evalReal_pow (by simp) 2, evalReal_X] at hev
    norm_num at hev
  have hb : ∀ j : Fin 2, b j ≠ 0 := fun j ↦ by
    fin_cases j
    · intro h0; have hev := congrArg (fun f : RatFunc ℝ ↦ evalReal f 1) h0; simp [b] at hev
    · intro h0
      have hev := congrArg (fun f : RatFunc ℝ ↦ evalReal f 0) h0
      change evalReal (3 * RatFunc.X ^ 2 - 1) 0 = evalReal 0 0 at hev
      rw [evalReal_zero, evalReal_sub (denom_mul_eval_ne_zero (by rw [hC3]; simp)
          (denom_pow_eval_ne_zero (by simp) 2)) (by simp),
        evalReal_mul (by rw [hC3]; simp) (denom_pow_eval_ne_zero (by simp) 2),
        evalReal_pow (by simp) 2, evalReal_X, hC3, evalReal_C, evalReal_one] at hev
      norm_num at hev
  have hX_ne : ∀ x ∈ Set.Ioo (1 : ℝ) 2, x ≠ 0 := fun x hx ↦ by linarith [hx.1]
  have hQ_ne : ∀ x ∈ Set.Ioo (1 : ℝ) 2, (3 * x ^ 2 - 1) ≠ 0 := fun x hx ↦ by nlinarith [hx.1]
  have hu1_eval : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      (3 * RatFunc.X ^ 2 - 1 : RatFunc ℝ).denom.eval x ≠ 0 ∧
      evalReal (3 * RatFunc.X ^ 2 - 1) x = 3 * x ^ 2 - 1 := fun x _ ↦ by
    refine ⟨denom_sub_eval_ne_zero (denom_mul_eval_ne_zero (by rw [hC3]; simp)
      (denom_pow_eval_ne_zero (by simp) 2)) (by simp), ?_⟩
    rw [evalReal_sub (denom_mul_eval_ne_zero (by rw [hC3]; simp)
        (denom_pow_eval_ne_zero (by simp) 2)) (by simp),
      evalReal_mul (by rw [hC3]; simp) (denom_pow_eval_ne_zero (by simp) 2),
      evalReal_pow (by simp) 2, evalReal_X, hC3, evalReal_C, evalReal_one]
  have hu1_ld : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      (u 1).denom.eval x ≠ 0 ∧ _root_.deriv (φ 1) x / φ 1 x = evalReal (u 1) x := fun x hx ↦ by
    have hg_den := (hu1_eval x hx).1
    have hg_nz : evalReal (3 * RatFunc.X ^ 2 - 1) x ≠ 0 := by
      rw [(hu1_eval x hx).2]; exact hQ_ne x hx
    have hd : HasDerivAt (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2) (3 * x) x :=
      (((HasDerivAt.const_mul (3 : ℝ) (hasDerivAt_pow 2 x)).sub_const (1 : ℝ)).div_const 2
        ).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · change ((6 * RatFunc.X) / (3 * RatFunc.X ^ 2 - 1) : RatFunc ℝ).denom.eval x ≠ 0
      exact denom_div_eval_ne_zero (denom_mul_eval_ne_zero (by rw [hC6]; simp) (by simp)) hg_nz
    · change _root_.deriv (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2) x / ((3 * x ^ 2 - 1) / 2) =
        evalReal ((6 * RatFunc.X) / (3 * RatFunc.X ^ 2 - 1)) x
      rw [hd.deriv,
        evalReal_div (denom_mul_eval_ne_zero (by rw [hC6]; simp) (by simp)) hg_den hg_nz,
        evalReal_mul (by rw [hC6]; simp) (by simp), evalReal_X, hC6, evalReal_C, (hu1_eval x hx).2]
      have hnz := hQ_ne x hx; field_simp; ring
  have hqr : ∀ j : Fin 2, IsQuasiRationalOn 1 2 (φ j) := fun j ↦ by
    fin_cases j
    · refine ⟨by norm_num, fun x hx ↦ ⟨contDiffAt_id, hX_ne x hx⟩, ⟨u 0, fun x hx ↦ ?_⟩⟩
      refine ⟨?_, ?_⟩
      · change (1 / RatFunc.X : RatFunc ℝ).denom.eval x ≠ 0
        exact denom_div_eval_ne_zero (by simp) (by simp [hX_ne x hx])
      · change _root_.deriv (fun t : ℝ ↦ t) x / x = evalReal (1 / RatFunc.X) x
        rw [deriv_id'', evalReal_div (by simp) (by simp) (by simp [hX_ne x hx]), evalReal_one,
          evalReal_X]
    · exact ⟨by norm_num, fun x hx ↦ ⟨((contDiffAt_const.mul (contDiffAt_id.pow 2)).sub
        contDiffAt_const).div_const 2, div_ne_zero (hQ_ne x hx) (by norm_num)⟩, ⟨u 1, hu1_ld⟩⟩
  have hu : ∀ j : Fin 2, ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      (u j).denom.eval x ≠ 0 → _root_.deriv (φ j) x / φ j x = evalReal (u j) x := by
    intro j x hx _; fin_cases j
    · change _root_.deriv (fun t : ℝ ↦ t) x / x = evalReal (1 / RatFunc.X) x
      rw [deriv_id'', evalReal_div (by simp) (by simp) (by simp [hX_ne x hx]), evalReal_one,
        evalReal_X]
    · exact (hu1_ld x hx).2
  have hreg : ∀ x ∈ Set.Ioo (1 : ℝ) 2, (secondOrderOp p q₀ r₀).IsRegularAt x := fun x _ ↦ by
    have hCn2 : (-2 : RatFunc ℝ) = RatFunc.C (-2) := by rw [map_neg, hC2]
    exact DiffOp.isRegularAt_secondOrderOp
      (denom_sub_eval_ne_zero (by simp) (denom_pow_eval_ne_zero (by simp) 2))
      (denom_mul_eval_ne_zero (by rw [hCn2]; exact denom_C_eval_ne_zero _ _) (by simp))
      (by simp [r₀])
  let lam : Fin 2 → ℝ := ![-2, -6]
  have heig : ∀ j : Fin 2, ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      (secondOrderOp p q₀ r₀).evalAnalytic (φ j) x = lam j * φ j x := by
    intro j x _
    have hp_ev : evalReal p x = 1 - x ^ 2 := by
      change evalReal (1 - RatFunc.X ^ 2) x = 1 - x ^ 2
      rw [evalReal_sub (by simp) (denom_pow_eval_ne_zero (by simp) 2), evalReal_one,
        evalReal_pow (by simp) 2, evalReal_X]
    have hq_ev : evalReal q₀ x = -2 * x := by
      change evalReal (-2 * RatFunc.X) x = -2 * x
      rw [evalReal_mul (by rw [show (-2 : RatFunc ℝ) = RatFunc.C (-2) by
        rw [map_neg, hC2]]; exact denom_C_eval_ne_zero _ _) (by simp),
        evalReal_neg, hC2, evalReal_C, evalReal_X]
    have hr_ev : evalReal r₀ x = 0 := evalReal_zero x
    fin_cases j
    · rw [DiffOp.evalAnalytic_secondOrderOp, hp_ev, hq_ev, hr_ev]
      change (1 - x ^ 2) * _root_.deriv (_root_.deriv (fun t : ℝ ↦ t)) x +
          -2 * x * _root_.deriv (fun t : ℝ ↦ t) x + 0 * x = -2 * x
      simp [deriv_id'']
    · have hd1 : _root_.deriv (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2) = fun t ↦ 3 * t := funext fun t ↦
        (((HasDerivAt.const_mul (3 : ℝ) (hasDerivAt_pow 2 t)).sub_const (1 : ℝ)).div_const 2
          ).deriv.trans (by ring)
      have hd2 : _root_.deriv (_root_.deriv (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2)) x = 3 := by
        rw [hd1, deriv_const_mul_field, deriv_id'', mul_one]
      rw [DiffOp.evalAnalytic_secondOrderOp, hp_ev, hq_ev, hr_ev]
      change (1 - x ^ 2) * _root_.deriv (_root_.deriv (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2)) x +
          -2 * x * _root_.deriv (fun t : ℝ ↦ (3 * t ^ 2 - 1) / 2) x + 0 * ((3 * x ^ 2 - 1) / 2) =
        -6 * ((3 * x ^ 2 - 1) / 2)
      rw [hd2, hd1]; ring
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  refine ⟨isDarbouxChainWith_crumOp_of_distinct_eigenvalues hp hb hqr hu hreg heig hlam_inj,
    wronskianRatDet_ne_zero_of_distinct_eigenvalues hp hqr hu hreg heig hlam_inj,
    crumOp_last_comp_perm p q₀ r₀ b u (Equiv.swap 0 1)⟩

end MainTheorem

end Papers.arxiv_2110_04059

