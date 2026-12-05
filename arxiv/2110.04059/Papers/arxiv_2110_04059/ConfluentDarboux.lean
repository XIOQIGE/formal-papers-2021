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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2110_04059.RationalDarboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Confluent Darboux Transformations and Generalized Eigenfunctions

Formalizes Section 3 (`\label{sec:CDT}`, lines 850–1101) of
`arxiv-xgegen.tex` (`arXiv:2110.04059v1`): confluent Darboux
transformations (2-step rational Darboux chains with repeated factorization eigenvalue), $n$-th
order generalized eigenfunctions, reduction of order and variation of parameters for $\phi^\perp$
and $\phi^{(1)}$, intertwiner images $\psi^\perp = A_1 \phi^\perp$ and $\psi_2 = A_1 \phi^{(1)}$,
the 2-step confluent Crum construction, and a non-vacuous Legendre 1-parameter deformation witness.

## Source correspondence (`arXiv:2110.04059v1`, lines 850–1101)

* **Definition 3.1 (L862–876)**: `DiffOp.IsConfluentDarbouxWith`, `DiffOp.IsConfluentDarboux`,
  `DiffOp.isConfluentDarbouxWith_iff_isDarbouxChainWith_riccati`,
  `DiffOp.isConfluentDarboux_iff_exists_isDarbouxChainWith_riccati`.
* **Definition 3.2 (L883–887)**: `DiffOp.IsGeneralizedEigenfunction`,
  `DiffOp.IsGeneralizedEigenfunctionOn`, `DiffOp.isGeneralizedEigenfunctionOn_two_of_evalAnalytic`.
* **Lemma 3.3 & Remark (L905–990)**: `cdtMu`, `cdtWeight`, `cdtPhiPerp`, `cdtRho`, `cdtHatRho`,
  `cdtPhiGen`, `cdtPhiPerp_wronskian`, `cdtPhiPerp_linearIndependent`, `evalAnalytic_cdtPhiPerp`,
  `cdtPhiGen_eq_variation_of_params`, `evalAnalytic_cdtPhiGen`,
  `isGeneralizedEigenfunctionOn_cdtPhiGen`, `cdtRho_shift_base`.
* **Intertwiner images (L992–1027)**: `evalAnalytic_firstOrderOp_cdtPhiPerp`,
  `analyticWronskian_phi_cdtPhiGen`, `analyticWronskian_pair_add_const_mul`,
  `evalAnalytic_firstOrderOp_cdtPhiGen`, `evalAnalytic_T1_psi2`, `evalAnalytic_T1_psiPerp`,
  `deriv_psiPerp_div_eq`, `darbouxPartnerOp_intertwine_inverse`.
* **Proposition 3.5, Remarks & Witness (L1030–1062)**: `cdtOp1`, `cdtOp2`, `cdtIntertwiner1`,
  `cdtIntertwiner2`, `cdtOp1_eq_crumOp`, `cdtOp2_eq_crumOp_of_wronskianLogDeriv`,
  `isConfluentDarbouxWith_cdtOp`, `isConfluentDarbouxWith_of_quasiRational_rho`,
  `isConfluentDarboux_of_quasiRational_rho`, `legendreConfluentDarboux_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Interval Matrix Polynomial Topology Papers.arxiv_2110_04059

namespace Papers.arxiv_2110_04059

/-! ### 1. Confluent Darboux Transformations and Generalized Eigenfunctions -/

namespace DiffOp

section ConfluentDefs

variable {K : Type*} [Field K]

/-- Two second-order rational differential operators `T₀, T₂` are connected by a witnessed
**confluent Darboux transformation** through `T₁` with intertwiners `A₁, A₂` at repeated
eigenvalue `lam` when `T₀ → T₁ → T₂` admits a 2-step factorization chain with `![lam, lam]`. -/
def IsConfluentDarbouxWith (T₀ T₁ T₂ A₁ A₂ : DiffOp K) (lam : K) : Prop :=
  ∃ B₁ B₂ : DiffOp K, IsFactorizationChainWith ![T₀, T₁, T₂] ![A₁, A₂] ![B₁, B₂] ![lam, lam]

theorem isConfluentDarbouxWith_def (T₀ T₁ T₂ A₁ A₂ : DiffOp K) (lam : K) :
    IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam = ∃ B₁ B₂ : DiffOp K,
      IsFactorizationChainWith ![T₀, T₁, T₂] ![A₁, A₂] ![B₁, B₂] ![lam, lam] := by rfl

theorem isConfluentDarbouxWith_iff {T₀ T₁ T₂ A₁ A₂ : DiffOp K} {lam : K} :
    IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam ↔
      T₀.IsOrder 2 ∧ T₁.IsOrder 2 ∧ T₂.IsOrder 2 ∧ A₁.IsOrder 1 ∧ A₂.IsOrder 1 ∧
        ∃ B₁ B₂ : DiffOp K, B₁.IsOrder 1 ∧ B₂.IsOrder 1 ∧
          T₀ = B₁ * A₁ + C (RatFunc.C lam) ∧ T₁ = A₁ * B₁ + C (RatFunc.C lam) ∧
          T₁ = B₂ * A₂ + C (RatFunc.C lam) ∧ T₂ = A₂ * B₂ + C (RatFunc.C lam) := by
  rw [isConfluentDarbouxWith_def]
  refine ⟨fun ⟨B₁, B₂, hfac⟩ ↦ ?_,
    fun ⟨hT₀, hT₁, hT₂, hA₁, hA₂, B₁, B₂, hB₁, hB₂, h0, h1a, h1b, h2⟩ ↦ ?_⟩
  · rw [isFactorizationChainWith_def] at hfac; rcases hfac with ⟨hT, hA, hB, hstep⟩
    exact ⟨hT 0, hT 1, hT 2, hA 0, hA 1, B₁, B₂, hB 0, hB 1,
      (hstep 0).1, (hstep 0).2, (hstep 1).1, (hstep 1).2⟩
  · refine ⟨B₁, B₂, ?_⟩; rw [isFactorizationChainWith_def]
    refine ⟨fun k ↦ by fin_cases k <;> assumption, fun k ↦ by fin_cases k <;> assumption,
      fun k ↦ by fin_cases k <;> assumption,
      fun k ↦ by fin_cases k; exacts [⟨h0, h1a⟩, ⟨h1b, h2⟩]⟩

/-- Every witnessed confluent Darboux transformation is a 2-step Darboux chain. -/
theorem IsConfluentDarbouxWith.isDarbouxChainWith {T₀ T₁ T₂ A₁ A₂ : DiffOp K} {lam : K}
    (h : IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam) :
    IsDarbouxChainWith ![T₀, T₁, T₂] ![A₁, A₂] := by
  rw [isConfluentDarbouxWith_def] at h; rcases h with ⟨B₁, B₂, hfac⟩
  rw [isFactorizationChainWith_def] at hfac; rcases hfac with ⟨hT, hA, _, hstep⟩
  rw [isDarbouxChainWith_def]; refine ⟨hT, hA, fun k ↦ ?_⟩
  rcases hstep k with ⟨h0, h1⟩; rw [h0, h1, mul_add, add_mul, mul_assoc, C_ratFuncC_comm]

/-- First intertwining relation `A₁ T₀ = T₁ A₁` of a witnessed confluent Darboux transformation. -/
theorem IsConfluentDarbouxWith.intertwine_one {T₀ T₁ T₂ A₁ A₂ : DiffOp K} {lam : K}
    (h : IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam) : A₁ * T₀ = T₁ * A₁ := by
  have hc := h.isDarbouxChainWith; rw [isDarbouxChainWith_def] at hc; exact hc.2.2 0

/-- Second intertwining relation `A₂ T₁ = T₂ A₂` of a witnessed confluent Darboux transformation. -/
theorem IsConfluentDarbouxWith.intertwine_two {T₀ T₁ T₂ A₁ A₂ : DiffOp K} {lam : K}
    (h : IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam) : A₂ * T₁ = T₂ * A₂ := by
  have hc := h.isDarbouxChainWith; rw [isDarbouxChainWith_def] at hc; exact hc.2.2 1

private lemma riccati_of_factorization {p q r b w : RatFunc K} {B : DiffOp K} {lam : K}
    (hp : p ≠ 0) (hb : b ≠ 0)
    (hfac : secondOrderOp p q r = B * firstOrderOp b w + C (RatFunc.C lam)) :
    p * (RatFunc.deriv w + w ^ 2) + q * w + r = RatFunc.C lam := by
  set B' := darbouxPartnerOp p q b w
  set Λ := p * (RatFunc.deriv w + w ^ 2) + q * w + r
  have hsub := secondOrderOp_sub_darbouxPartnerOp_mul_firstOrderOp (q₀ := q) (r₀ := r) (w := w)
    hp hb
  have hdiff : (B' - B) * firstOrderOp b w = C (RatFunc.C lam - Λ) := by
    rw [sub_mul, C_sub,
      show B' * firstOrderOp b w = secondOrderOp p q r - C Λ from
        eq_sub_of_add_eq (add_eq_of_eq_sub' hsub.symm),
      show B * firstOrderOp b w = secondOrderOp p q r - C (RatFunc.C lam) from
        eq_sub_of_add_eq (add_eq_of_eq_sub' (sub_eq_of_eq_add' hfac).symm)]
    noncomm_ring
  have hBeq : B' - B = 0 := by
    by_contra hne
    have hdeg : ((B' - B) * firstOrderOp b w).natDegree ≥ 1 := by
      rw [TauCeti.OreExtension.natDegree_mul (fun _ _ h ↦ h) hne
        (isOrder_firstOrderOp_iff.mpr hb).ne_zero, natDegree_firstOrderOp hb w]
      omega
    rw [hdiff, natDegree_C] at hdeg; omega
  exact (sub_eq_zero.mp (C_eq_zero_iff.mp (by simpa [hBeq] using hdiff.symm))).symm

/-- Over a characteristic-zero field, a witnessed confluent Darboux transformation with
intertwiners `A₁ = b₁ (D - w₁)` and `A₂ = b₂ (D - w₂)` is equivalent to a 2-step Darboux chain
whose two Riccati eigenvalues both equal `lam`. -/
theorem isConfluentDarbouxWith_iff_isDarbouxChainWith_riccati [CharZero K]
    {T₀ T₁ T₂ : DiffOp K} {b₁ w₁ b₂ w₂ : RatFunc K} {lam : K} :
    IsConfluentDarbouxWith T₀ T₁ T₂ (firstOrderOp b₁ w₁) (firstOrderOp b₂ w₂) lam ↔
      IsDarbouxChainWith ![T₀, T₁, T₂] ![firstOrderOp b₁ w₁, firstOrderOp b₂ w₂] ∧
        T₀.coeff 2 * (RatFunc.deriv w₁ + w₁ ^ 2) + T₀.coeff 1 * w₁ + T₀.coeff 0 = RatFunc.C lam ∧
        T₁.coeff 2 * (RatFunc.deriv w₂ + w₂ ^ 2) + T₁.coeff 1 * w₂ + T₁.coeff 0 =
          RatFunc.C lam := by
  constructor
  · intro h; refine ⟨h.isDarbouxChainWith, ?_, ?_⟩
    · rcases isConfluentDarbouxWith_iff.mp h with ⟨hT₀, _, _, hA₁, _, B₁, _, _, _, hfac0, _, _, _⟩
      obtain ⟨p₀, q₀, r₀, hp₀, rfl⟩ := (isOrder_two_iff_exists_secondOrderOp T₀).mp hT₀
      simpa [coeff_secondOrderOp] using
        riccati_of_factorization hp₀ (isOrder_firstOrderOp_iff.mp hA₁) hfac0
    · rcases isConfluentDarbouxWith_iff.mp h with ⟨_, hT₁, _, _, hA₂, _, B₂, _, _, _, _, hfac1, _⟩
      obtain ⟨p₁, q₁, r₁, hp₁, rfl⟩ := (isOrder_two_iff_exists_secondOrderOp T₁).mp hT₁
      simpa [coeff_secondOrderOp] using
        riccati_of_factorization hp₁ (isOrder_firstOrderOp_iff.mp hA₂) hfac1
  · rintro ⟨hchain, hric₁, hric₂⟩; rw [isDarbouxChainWith_def] at hchain
    have hb₁ := isOrder_firstOrderOp_iff.mp (hchain.2.1 0)
    have hb₂ := isOrder_firstOrderOp_iff.mp (hchain.2.1 1)
    obtain ⟨p₀, q₀, r₀, hp₀, hT₀_eq⟩ := (isOrder_two_iff_exists_secondOrderOp T₀).mp (hchain.1 0)
    obtain ⟨p₁, q₁, r₁, hp₁, hT₁_eq⟩ := (isOrder_two_iff_exists_secondOrderOp T₁).mp (hchain.1 1)
    obtain ⟨lam₁, ⟨hlam₁, hfac0, hfac1a⟩, _⟩ :=
      exists_unique_eigenvalue_and_factorization_of_intertwine hp₀ hb₁ (hchain.1 1)
        (by simpa [hT₀_eq] using hchain.2.2 0)
    obtain ⟨lam₂, ⟨hlam₂, hfac1b, hfac2⟩, _⟩ :=
      exists_unique_eigenvalue_and_factorization_of_intertwine hp₁ hb₂ (hchain.1 2)
        (by simpa [hT₁_eq] using hchain.2.2 1)
    have hlam₁_eq : lam₁ = lam := by
      rw [hT₀_eq, coeff_secondOrderOp] at hric₁
      exact RatFunc.C_injective (hlam₁.symm.trans (by simpa using hric₁))
    have hlam₂_eq : lam₂ = lam := by
      rw [hT₁_eq, coeff_secondOrderOp] at hric₂
      exact RatFunc.C_injective (hlam₂.symm.trans (by simpa using hric₂))
    rw [isConfluentDarbouxWith_iff]
    refine ⟨hchain.1 0, hchain.1 1, hchain.1 2, hchain.2.1 0, hchain.2.1 1,
      darbouxPartnerOp p₀ q₀ b₁ w₁, darbouxPartnerOp p₁ q₁ b₂ w₂,
      by rw [darbouxPartnerOp_def, isOrder_firstOrderOp_iff]; exact div_ne_zero hp₀ hb₁,
      by rw [darbouxPartnerOp_def, isOrder_firstOrderOp_iff]; exact div_ne_zero hp₁ hb₂,
      by simpa [hT₀_eq, hlam₁_eq] using hfac0, by simpa [hlam₁_eq] using hfac1a,
      by simpa [hT₁_eq, hlam₂_eq] using hfac1b, by simpa [hlam₂_eq] using hfac2⟩

/-- Two second-order rational differential operators `T₀` and `T₂` are connected by a
**confluent Darboux transformation** if there exist an intermediate operator `T₁`, first-order
intertwiners `A₁, A₂`, and a shared factorization eigenvalue `lam` witnessing
`IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam`. -/
def IsConfluentDarboux (T₀ T₂ : DiffOp K) : Prop :=
  ∃ (T₁ A₁ A₂ : DiffOp K) (lam : K), IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam

theorem isConfluentDarboux_def (T₀ T₂ : DiffOp K) : IsConfluentDarboux T₀ T₂ =
    ∃ (T₁ A₁ A₂ : DiffOp K) (lam : K), IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam := by rfl

theorem isConfluentDarboux_iff {T₀ T₂ : DiffOp K} : IsConfluentDarboux T₀ T₂ ↔
    ∃ (T₁ A₁ A₂ : DiffOp K) (lam : K), IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ lam := by rfl

/-- Over a characteristic-zero field, `T₀` and `T₂` are connected by a confluent Darboux
transformation iff there exists a 2-step rational Darboux chain `T₀ → T₁ → T₂` whose two steps
have equal Riccati eigenvalues. -/
theorem isConfluentDarboux_iff_exists_isDarbouxChainWith_riccati [CharZero K] {T₀ T₂ : DiffOp K} :
    IsConfluentDarboux T₀ T₂ ↔
      ∃ (T₁ : DiffOp K) (b₁ w₁ b₂ w₂ : RatFunc K) (lam : K),
        IsDarbouxChainWith ![T₀, T₁, T₂] ![firstOrderOp b₁ w₁, firstOrderOp b₂ w₂] ∧
          T₀.coeff 2 * (RatFunc.deriv w₁ + w₁ ^ 2) + T₀.coeff 1 * w₁ + T₀.coeff 0 = RatFunc.C lam ∧
          T₁.coeff 2 * (RatFunc.deriv w₂ + w₂ ^ 2) + T₁.coeff 1 * w₂ + T₁.coeff 0 =
            RatFunc.C lam := by
  constructor
  · rintro ⟨T₁, A₁, A₂, lam, h⟩
    have hchain := h.isDarbouxChainWith; rw [isDarbouxChainWith_def] at hchain
    obtain ⟨b₁, w₁, _, rfl⟩ := (isOrder_one_iff_exists_firstOrderOp A₁).mp (hchain.2.1 0)
    obtain ⟨b₂, w₂, _, rfl⟩ := (isOrder_one_iff_exists_firstOrderOp A₂).mp (hchain.2.1 1)
    exact ⟨T₁, b₁, w₁, b₂, w₂, lam, isConfluentDarbouxWith_iff_isDarbouxChainWith_riccati.mp h⟩
  · rintro ⟨T₁, b₁, w₁, b₂, w₂, lam, h⟩
    exact ⟨T₁, firstOrderOp b₁ w₁, firstOrderOp b₂ w₂, lam,
      isConfluentDarbouxWith_iff_isDarbouxChainWith_riccati.mpr h⟩

/-- Algebraic `n`-th order generalized eigenfunction of `T ∈ K(X)[D]` with eigenvalue `lam`:
`1 ≤ n`, `(T - λ)^n φ = 0`, and `(T - λ)^(n - 1) φ ≠ 0`. -/
def IsGeneralizedEigenfunction (T : DiffOp K) (lam : K) (n : ℕ) (φ : RatFunc K) : Prop :=
  1 ≤ n ∧ ((T - C (RatFunc.C lam)) ^ n).apply φ = 0 ∧
    ((T - C (RatFunc.C lam)) ^ (n - 1)).apply φ ≠ 0

theorem isGeneralizedEigenfunction_def (T : DiffOp K) (lam : K) (n : ℕ) (φ : RatFunc K) :
    IsGeneralizedEigenfunction T lam n φ = (1 ≤ n ∧ ((T - C (RatFunc.C lam)) ^ n).apply φ = 0 ∧
      ((T - C (RatFunc.C lam)) ^ (n - 1)).apply φ ≠ 0) := by rfl

theorem isGeneralizedEigenfunction_iff {T : DiffOp K} {lam : K} {n : ℕ} {φ : RatFunc K} :
    IsGeneralizedEigenfunction T lam n φ ↔ 1 ≤ n ∧ ((T - C (RatFunc.C lam)) ^ n).apply φ = 0 ∧
      ((T - C (RatFunc.C lam)) ^ (n - 1)).apply φ ≠ 0 := by rfl

theorem isGeneralizedEigenfunction_one_iff {T : DiffOp K} {lam : K} {φ : RatFunc K} :
    IsGeneralizedEigenfunction T lam 1 φ ↔ T.apply φ = RatFunc.C lam * φ ∧ φ ≠ 0 := by
  simp [isGeneralizedEigenfunction_iff, sub_eq_zero]

/-- If `(T - λ) φ₁ = φ` where `φ ≠ 0` is an eigenfunction of `T` with eigenvalue `lam`, then
`φ₁` is an algebraic 2nd-order generalized eigenfunction of `T`. -/
theorem isGeneralizedEigenfunction_two_of_apply {T : DiffOp K} {lam : K} {φ φ₁ : RatFunc K}
    (hstep : (T - C (RatFunc.C lam)).apply φ₁ = φ)
    (heig : (T - C (RatFunc.C lam)).apply φ = 0) (hne : φ ≠ 0) :
    IsGeneralizedEigenfunction T lam 2 φ₁ := by
  rw [isGeneralizedEigenfunction_iff]
  exact ⟨by omega, by rw [sq, apply_mul, hstep, heig], by simpa [hstep] using hne⟩

end ConfluentDefs

section AnalyticGenEigen

@[simp]
theorem evalAnalytic_one (y : ℝ → ℝ) (x : ℝ) : (1 : DiffOp ℝ).evalAnalytic y x = y x := by
  rw [← C_one, evalAnalytic_C, evalReal_one, one_mul]

/-- Analytic evaluation of `T - C (RatFunc.C lam)` at a regular point `x` equals
`T.evalAnalytic y x - lam * y x`. -/
theorem evalAnalytic_sub_C_ratFuncC {T : DiffOp ℝ} {lam : ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hT : T.IsRegularAt x) :
    (T - C (RatFunc.C lam)).evalAnalytic y x = T.evalAnalytic y x - lam * y x := by
  rw [evalAnalytic_sub hT (isRegularAt_C (denom_C_eval_ne_zero lam x)), evalAnalytic_C, evalReal_C]

/-- Real-analytic `n`-th order generalized eigenfunction of `T ∈ ℝ(X)[D]` with eigenvalue `lam` on
the open interval `(a, b)`: `1 ≤ n`, `(T - λ)^n φ = 0` everywhere on `(a, b)`, and
`(T - λ)^(n - 1) φ` is nonvanishing at some point of `(a, b)`. -/
def IsGeneralizedEigenfunctionOn (T : DiffOp ℝ) (a b lam : ℝ) (n : ℕ) (φ : ℝ → ℝ) : Prop :=
  1 ≤ n ∧ (∀ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ n).evalAnalytic φ x = 0) ∧
    ∃ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ (n - 1)).evalAnalytic φ x ≠ 0

theorem isGeneralizedEigenfunctionOn_def (T : DiffOp ℝ) (a b lam : ℝ) (n : ℕ) (φ : ℝ → ℝ) :
    IsGeneralizedEigenfunctionOn T a b lam n φ =
      (1 ≤ n ∧ (∀ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ n).evalAnalytic φ x = 0) ∧
        ∃ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ (n - 1)).evalAnalytic φ x ≠ 0) := by rfl

theorem isGeneralizedEigenfunctionOn_iff {T : DiffOp ℝ} {a b lam : ℝ} {n : ℕ} {φ : ℝ → ℝ} :
    IsGeneralizedEigenfunctionOn T a b lam n φ ↔
      1 ≤ n ∧ (∀ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ n).evalAnalytic φ x = 0) ∧
        ∃ x ∈ Set.Ioo a b, ((T - C (RatFunc.C lam)) ^ (n - 1)).evalAnalytic φ x ≠ 0 := by rfl

theorem isGeneralizedEigenfunctionOn_one_iff {T : DiffOp ℝ} {a b lam : ℝ} {φ : ℝ → ℝ}
    (hT : ∀ x ∈ Set.Ioo a b, T.IsRegularAt x) :
    IsGeneralizedEigenfunctionOn T a b lam 1 φ ↔
      (∀ x ∈ Set.Ioo a b, T.evalAnalytic φ x = lam * φ x) ∧ ∃ x ∈ Set.Ioo a b, φ x ≠ 0 := by
  rw [isGeneralizedEigenfunctionOn_iff]
  simp only [le_refl, pow_one, Nat.sub_self, pow_zero, evalAnalytic_one, true_and]
  refine ⟨fun ⟨h0, hne⟩ ↦ ⟨fun x hx ↦ sub_eq_zero.mp ?_, hne⟩,
    fun ⟨heig, hne⟩ ↦ ⟨fun x hx ↦ ?_, hne⟩⟩
  · rw [← evalAnalytic_sub_C_ratFuncC (hT x hx)]; exact h0 x hx
  · rw [evalAnalytic_sub_C_ratFuncC (hT x hx), heig x hx, sub_self]

/-- If `φ₁` is smooth on `(a, b)`, `(T - λ) φ₁ = φ` on `(a, b)`, `(T - λ) φ = 0` on `(a, b)`,
and `φ` does not vanish identically on `(a, b)`, then `φ₁` is a 2nd-order generalized
eigenfunction of `T` on `(a, b)`. -/
theorem isGeneralizedEigenfunctionOn_two_of_evalAnalytic {T : DiffOp ℝ} {a b lam : ℝ}
    {φ φ₁ : ℝ → ℝ} (hT : ∀ x ∈ Set.Ioo a b, T.IsRegularAt x)
    (hφ₁ : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ₁ x)
    (hstep : ∀ x ∈ Set.Ioo a b, (T - C (RatFunc.C lam)).evalAnalytic φ₁ x = φ x)
    (heig : ∀ x ∈ Set.Ioo a b, (T - C (RatFunc.C lam)).evalAnalytic φ x = 0)
    (hne : ∃ x ∈ Set.Ioo a b, φ x ≠ 0) :
    IsGeneralizedEigenfunctionOn T a b lam 2 φ₁ := by
  rw [isGeneralizedEigenfunctionOn_iff]
  refine ⟨by omega, fun x hx ↦ ?_, ?_⟩
  · have hreg := (hT x hx).sub (isRegularAt_C (denom_C_eval_ne_zero lam x))
    rw [sq, evalAnalytic_mul_of_contDiffAt_infty hreg hreg (hφ₁ x hx),
      evalAnalytic_congr ((isOpen_Ioo.eventually_mem hx).mono hstep), heig x hx]
  · rcases hne with ⟨x, hx, hφx⟩; exact ⟨x, hx, by simpa [hstep x hx] using hφx⟩

end AnalyticGenEigen

end DiffOp

/-! ### 2. Reduction of Order, Variation of Parameters, and Lemma 3.3 -/

section QuasiRationalAndCalculusHelpers

/-- Congruence of `IsQuasiRationalOn` under pointwise equality on `(a, b)`. -/
theorem IsQuasiRationalOn.congr {a b : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsQuasiRationalOn a b φ)
    (hfg : ∀ x ∈ Set.Ioo a b, φ x = ψ x) : IsQuasiRationalOn a b ψ := by
  refine ⟨hφ.1, fun x hx ↦ ?_, ⟨quasiRationalLogDeriv a b φ, fun x hx ↦ ?_⟩⟩
  · have hev : φ =ᶠ[𝓝 x] ψ := (isOpen_Ioo.eventually_mem hx).mono hfg
    exact ⟨(hφ.2.1 x hx).1.congr_of_eventuallyEq hev.symm, hfg x hx ▸ (hφ.2.1 x hx).2⟩
  · have hev : φ =ᶠ[𝓝 x] ψ := (isOpen_Ioo.eventually_mem hx).mono hfg
    obtain ⟨hden, heq⟩ := quasiRationalLogDeriv_spec hφ x hx
    exact ⟨hden, by rw [← hev.deriv_eq, ← hfg x hx, heq]⟩

/-- Congruence of `quasiRationalLogDeriv` under pointwise equality on `(a, b)`. -/
theorem quasiRationalLogDeriv_congr {a b : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsQuasiRationalOn a b φ)
    (hfg : ∀ x ∈ Set.Ioo a b, φ x = ψ x) :
    quasiRationalLogDeriv a b ψ = quasiRationalLogDeriv a b φ := by
  refine quasiRationalLogDeriv_eq_of_eqOn (hφ.congr hfg) fun x hx _ ↦ ?_
  have hev : φ =ᶠ[𝓝 x] ψ := (isOpen_Ioo.eventually_mem hx).mono hfg
  rw [← hev.deriv_eq, ← hfg x hx, (quasiRationalLogDeriv_spec hφ x hx).2]

/-- Logarithmic derivative of a product of quasi-rational functions is the sum of their
logarithmic derivatives. -/
theorem quasiRationalLogDeriv_mul {a b : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsQuasiRationalOn a b φ)
    (hψ : IsQuasiRationalOn a b ψ) : quasiRationalLogDeriv a b (fun x ↦ φ x * ψ x) =
      quasiRationalLogDeriv a b φ + quasiRationalLogDeriv a b ψ := by
  refine quasiRationalLogDeriv_eq_of_eqOn (hφ.mul hψ) fun x hx _ ↦ ?_
  obtain ⟨h1d, h1eq⟩ := quasiRationalLogDeriv_spec hφ x hx
  obtain ⟨h2d, h2eq⟩ := quasiRationalLogDeriv_spec hψ x hx
  rw [evalReal_add h1d h2d, ← h1eq, ← h2eq,
    (((hφ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt.fun_mul
      ((hψ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt).deriv]
  have hnz1 := (hφ.2.1 x hx).2; have hnz2 := (hψ.2.1 x hx).2; field_simp

/-- Logarithmic derivative of a quotient of quasi-rational functions is the difference of their
logarithmic derivatives. -/
theorem quasiRationalLogDeriv_div {a b : ℝ} {φ ψ : ℝ → ℝ} (hφ : IsQuasiRationalOn a b φ)
    (hψ : IsQuasiRationalOn a b ψ) : quasiRationalLogDeriv a b (fun x ↦ φ x / ψ x) =
      quasiRationalLogDeriv a b φ - quasiRationalLogDeriv a b ψ := by
  refine quasiRationalLogDeriv_eq_of_eqOn (hφ.div hψ) fun x hx _ ↦ ?_
  obtain ⟨h1d, h1eq⟩ := quasiRationalLogDeriv_spec hφ x hx
  obtain ⟨h2d, h2eq⟩ := quasiRationalLogDeriv_spec hψ x hx
  rw [evalReal_sub h1d h2d, ← h1eq, ← h2eq,
    (HasDerivAt.fun_div ((hφ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt
      ((hψ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt (hψ.2.1 x hx).2).deriv]
  have hnz1 := (hφ.2.1 x hx).2; have hnz2 := (hψ.2.1 x hx).2; field_simp

private lemma hasDerivAt_intervalIntegral_on_Ioo {a b z₀ : ℝ} {h : ℝ → ℝ}
    (hz₀ : z₀ ∈ Set.Ioo a b) (hh : ContinuousOn h (Set.Ioo a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ ∫ u in z₀..t, h u) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (hh.mono (Set.ordConnected_Ioo.uIcc_subset hz₀ hx)))
    (hh.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hh.continuousAt (isOpen_Ioo.mem_nhds hx))

private lemma contDiffAt_infty_of_hasDerivAt_on_Ioo {a b : ℝ} {F h : ℝ → ℝ}
    (hF : ∀ t ∈ Set.Ioo a b, HasDerivAt F (h t) t)
    (hh : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ ∞ h t) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ContDiffAt ℝ ∞ F x := by
  rw [contDiffAt_infty]; rintro (_ | n)
  · exact contDiffAt_zero.mpr ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx,
      fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt⟩
  · rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h t),
      ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx, fun t ht ↦ (hF t ht).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp x
        ((hh x hx).of_le (by simp))⟩

private lemma contDiffAt_intervalIntegral_on_Ioo {a b z₀ : ℝ} {h : ℝ → ℝ}
    (hz₀ : z₀ ∈ Set.Ioo a b) (hh : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ ∞ h t)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) : ContDiffAt ℝ ∞ (fun t ↦ ∫ u in z₀..t, h u) x :=
  contDiffAt_infty_of_hasDerivAt_on_Ioo (fun _ ht ↦ hasDerivAt_intervalIntegral_on_Ioo hz₀
    (fun u hu ↦ (hh u hu).continuousAt.continuousWithinAt) ht) hh hx

private lemma hasDerivAt_mul_second_order_evalAnalytic
    {p q₀ r₀ : RatFunc ℝ} {lam x : ℝ} {φ g : ℝ → ℝ} {g' g'' : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : HasDerivAt g g' x) (hg' : HasDerivAt (_root_.deriv g) g'' x)
    (hg_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t) :
    (secondOrderOp p q₀ r₀).evalAnalytic (fun t ↦ φ t * g t) x - lam * (φ x * g x) =
      ((secondOrderOp p q₀ r₀).evalAnalytic φ x - lam * φ x) * g x +
        evalReal p x * φ x * g'' +
        (2 * evalReal p x * _root_.deriv φ x + evalReal q₀ x * φ x) * g' := by
  have hdφ := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hd2φ := ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hd_prod := hdφ.fun_mul hg
  have hev_prod : _root_.deriv (fun t ↦ φ t * g t) =ᶠ[𝓝 x]
      fun t ↦ _root_.deriv φ t * g t + φ t * _root_.deriv g t := by
    have hφ_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ φ t :=
      (hφ.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
    filter_upwards [hφ_ev, hg_ev] with t hφt hgt
    exact (hφt.hasDerivAt.fun_mul hgt.hasDerivAt).deriv
  have h2 : HasDerivAt (fun t ↦ φ t * _root_.deriv g t)
      (_root_.deriv φ x * g' + φ x * g'') x := by simpa [hg.deriv] using hdφ.fun_mul hg'
  have hd2_prod := ((hd2φ.fun_mul hg).add h2).congr_of_eventuallyEq hev_prod
  rw [DiffOp.evalAnalytic_secondOrderOp, DiffOp.evalAnalytic_secondOrderOp,
    hd_prod.deriv, hd2_prod.deriv]; ring

end QuasiRationalAndCalculusHelpers

section LemmaGeneigen

/-- Integrating factor `μ(z) = exp (-∫_{z₀}^z (q₀(u) / p(u)) du)` of `T₀ = p D² + q₀ D + r₀`. -/
noncomputable def cdtMu (p q₀ : RatFunc ℝ) (z₀ z : ℝ) : ℝ :=
  Real.exp (-∫ u in z₀..z, evalReal (q₀ / p) u)

theorem cdtMu_def (p q₀ : RatFunc ℝ) (z₀ z : ℝ) :
    cdtMu p q₀ z₀ z = Real.exp (-∫ u in z₀..z, evalReal (q₀ / p) u) := by rfl

/-- Sturm–Liouville weight `W(z) = (p(z) μ(z))⁻¹`. -/
noncomputable def cdtWeight (p q₀ : RatFunc ℝ) (z₀ z : ℝ) : ℝ :=
  (evalReal p z * cdtMu p q₀ z₀ z)⁻¹

theorem cdtWeight_def (p q₀ : RatFunc ℝ) (z₀ z : ℝ) :
    cdtWeight p q₀ z₀ z = (evalReal p z * cdtMu p q₀ z₀ z)⁻¹ := by rfl

/-- Complementary solution `φ^⊥(z) = φ(z) ∫_{z₀}^z (μ(u) / φ(u)²) du` (reduction of order). -/
noncomputable def cdtPhiPerp (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  φ z * ∫ u in z₀..z, cdtMu p q₀ z₀ u / (φ u) ^ 2

theorem cdtPhiPerp_def (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    cdtPhiPerp p q₀ z₀ φ z = φ z * ∫ u in z₀..z, cdtMu p q₀ z₀ u / (φ u) ^ 2 := by rfl

/-- Inner indefinite integral `ρ(z) = c + ∫_{z₁}^z (φ(s)² / (p(s) μ(s))) ds`, carrying the free
real deformation constant `c`. -/
noncomputable def cdtRho (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (c z₁ z : ℝ) : ℝ :=
  c + ∫ s in z₁..z, (φ s) ^ 2 / (evalReal p s * cdtMu p q₀ z₀ s)

theorem cdtRho_def (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (c z₁ z : ℝ) :
    cdtRho p q₀ z₀ φ c z₁ z =
      c + ∫ s in z₁..z, (φ s) ^ 2 / (evalReal p s * cdtMu p q₀ z₀ s) := by rfl

/-- Variation-of-parameters coefficient `\hat ρ(z) = -∫_{z₀}^z φ(u) φ^⊥(u) W(u) du`. -/
noncomputable def cdtHatRho (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -∫ u in z₀..z, φ u * cdtPhiPerp p q₀ z₀ φ u * cdtWeight p q₀ z₀ u

theorem cdtHatRho_def (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    cdtHatRho p q₀ z₀ φ z =
      -∫ u in z₀..z, φ u * cdtPhiPerp p q₀ z₀ φ u * cdtWeight p q₀ z₀ u := by rfl

/-- Second-order generalized eigenfunction `φ^(1)(z) = φ(z) ∫_{z₀}^z (μ(u) / φ(u)²) ρ(u) du`. -/
noncomputable def cdtPhiGen (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (c z₁ z : ℝ) : ℝ :=
  φ z * ∫ u in z₀..z, (cdtMu p q₀ z₀ u / (φ u) ^ 2) * cdtRho p q₀ z₀ φ c z₁ u

theorem cdtPhiGen_def (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) (c z₁ z : ℝ) :
    cdtPhiGen p q₀ z₀ φ c z₁ z =
      φ z * ∫ u in z₀..z, (cdtMu p q₀ z₀ u / (φ u) ^ 2) * cdtRho p q₀ z₀ φ c z₁ u := by rfl

theorem cdtMu_pos (p q₀ : RatFunc ℝ) (z₀ z : ℝ) : 0 < cdtMu p q₀ z₀ z := Real.exp_pos _

theorem cdtMu_ne_zero (p q₀ : RatFunc ℝ) (z₀ z : ℝ) : cdtMu p q₀ z₀ z ≠ 0 :=
  (cdtMu_pos p q₀ z₀ z).ne'

@[simp]
theorem cdtMu_self (p q₀ : RatFunc ℝ) (z₀ : ℝ) : cdtMu p q₀ z₀ z₀ = 1 := by simp [cdtMu_def]

@[simp]
theorem cdtPhiPerp_self (p q₀ : RatFunc ℝ) (z₀ : ℝ) (φ : ℝ → ℝ) :
    cdtPhiPerp p q₀ z₀ φ z₀ = 0 := by simp [cdtPhiPerp_def]

section Mu

variable {a b z₀ : ℝ} {p q₀ : RatFunc ℝ} (hz₀ : z₀ ∈ Set.Ioo a b)
  (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
include hz₀ hp_reg hp_nz hq_reg

/-- Derivative of the integrating factor: `μ'(x) = -(q₀(x) / p(x)) μ(x)`. -/
theorem hasDerivAt_cdtMu {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (cdtMu p q₀ z₀) (-(evalReal q₀ x / evalReal p x) * cdtMu p q₀ z₀ x) x := by
  have hcont : ContinuousOn (evalReal (q₀ / p)) (Set.Ioo a b) := fun u hu ↦
    (contDiffAt_evalReal (n := 0)
      (denom_div_eval_ne_zero (hq_reg u hu) (hp_nz u hu))).continuousAt.continuousWithinAt
  have hd_exp : HasDerivAt (cdtMu p q₀ z₀) (cdtMu p q₀ z₀ x * -evalReal (q₀ / p) x) x := by
    change HasDerivAt (fun t ↦ Real.exp (-∫ u in z₀..t, evalReal (q₀ / p) u)) _ x
    simpa [cdtMu_def] using (hasDerivAt_intervalIntegral_on_Ioo hz₀ hcont hx).fun_neg.exp
  rw [evalReal_div (hq_reg x hx) (hp_reg x hx) (hp_nz x hx)] at hd_exp
  simpa [mul_comm] using hd_exp

/-- Logarithmic derivative of `cdtMu`: `μ'(x) / μ(x) = -q₀(x) / p(x)`. -/
theorem deriv_cdtMu_div {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    _root_.deriv (cdtMu p q₀ z₀) x / cdtMu p q₀ z₀ x = -(evalReal q₀ x / evalReal p x) := by
  rw [(hasDerivAt_cdtMu hz₀ hp_reg hp_nz hq_reg hx).deriv,
    mul_div_cancel_right₀ _ (cdtMu_ne_zero p q₀ z₀ x)]

/-- `cdtMu` is quasi-rational on `(a, b)`. -/
theorem isQuasiRationalOn_cdtMu : IsQuasiRationalOn a b (cdtMu p q₀ z₀) := by
  refine ⟨hz₀.1.trans hz₀.2, fun x hx ↦ ⟨?_, cdtMu_ne_zero p q₀ z₀ x⟩,
    ⟨-(q₀ / p), fun x hx ↦ ⟨by simpa using denom_div_eval_ne_zero (hq_reg x hx) (hp_nz x hx), by
      rw [deriv_cdtMu_div hz₀ hp_reg hp_nz hq_reg hx, evalReal_neg,
        evalReal_div (hq_reg x hx) (hp_reg x hx) (hp_nz x hx)]⟩⟩⟩
  exact (contDiffAt_intervalIntegral_on_Ioo hz₀
    (fun t ht ↦ contDiffAt_evalReal (denom_div_eval_ne_zero (hq_reg t ht) (hp_nz t ht))) hx).neg.exp

/-- Rational logarithmic derivative of `cdtMu` equals `-q₀ / p`. -/
theorem quasiRationalLogDeriv_cdtMu : quasiRationalLogDeriv a b (cdtMu p q₀ z₀) = -(q₀ / p) :=
  quasiRationalLogDeriv_eq_of_eqOn (isQuasiRationalOn_cdtMu hz₀ hp_reg hp_nz hq_reg) fun x hx _ ↦ by
    rw [deriv_cdtMu_div hz₀ hp_reg hp_nz hq_reg hx, evalReal_neg,
      evalReal_div (hq_reg x hx) (hp_reg x hx) (hp_nz x hx)]

end Mu

section Perp

variable {a b z₀ : ℝ} {p q₀ : RatFunc ℝ} (hz₀ : z₀ ∈ Set.Ioo a b)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
include hz₀ hp_nz hq_reg

/-- Smoothness (`C^∞`) of `cdtMu` on `(a, b)`. -/
theorem contDiffAt_cdtMu {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ContDiffAt ℝ ∞ (cdtMu p q₀ z₀) x :=
  (contDiffAt_intervalIntegral_on_Ioo hz₀
    (fun t ht ↦ contDiffAt_evalReal (denom_div_eval_ne_zero (hq_reg t ht) (hp_nz t ht))) hx).neg.exp

private lemma continuousOn_cdtMu : ContinuousOn (cdtMu p q₀ z₀) (Set.Ioo a b) := fun _ hu ↦
  (contDiffAt_cdtMu hz₀ hp_nz hq_reg hu).continuousAt.continuousWithinAt

private lemma hasDerivAt_cdtPhiPerp {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) (hφ_diff : DifferentiableAt ℝ φ x) :
    HasDerivAt (cdtPhiPerp p q₀ z₀ φ)
      (_root_.deriv φ x * (∫ u in z₀..x, cdtMu p q₀ z₀ u / (φ u) ^ 2) +
        cdtMu p q₀ z₀ x / φ x) x := by
  have hprod := hφ_diff.hasDerivAt.fun_mul (hasDerivAt_intervalIntegral_on_Ioo hz₀
    (ContinuousOn.div (continuousOn_cdtMu hz₀ hp_nz hq_reg) (hφ_cont.pow 2)
      (fun u hu ↦ pow_ne_zero 2 (hφ_nz u hu))) hx)
  have hsimp : φ x * (cdtMu p q₀ z₀ x / (φ x) ^ 2) = cdtMu p q₀ z₀ x / φ x := by
    have hnz := hφ_nz x hx; field_simp
  change HasDerivAt (fun t ↦ φ t * ∫ u in z₀..t, cdtMu p q₀ z₀ u / (φ u) ^ 2) _ x
  simpa [hsimp] using hprod

private lemma contDiffAt_cdtPhiPerp {φ : ℝ → ℝ}
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) : ContDiffAt ℝ ∞ (cdtPhiPerp p q₀ z₀ φ) x :=
  (hφ_cd x hx).mul (contDiffAt_intervalIntegral_on_Ioo hz₀
    (fun t ht ↦ (contDiffAt_cdtMu hz₀ hp_nz hq_reg ht).div ((hφ_cd t ht).pow 2)
      (pow_ne_zero 2 (hφ_nz t ht))) hx)

/-- Wronskian of `φ` and its reduction-of-order partner `φ^⊥`: `Wr[φ, φ^⊥](x) = μ(x)`. -/
theorem cdtPhiPerp_wronskian {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) (hφ_diff : DifferentiableAt ℝ φ x) :
    ODE.analyticWronskian ![φ, cdtPhiPerp p q₀ z₀ φ] x = cdtMu p q₀ z₀ x := by
  rw [ODE.analyticWronskian_pair,
    (hasDerivAt_cdtPhiPerp hz₀ hp_nz hq_reg hφ_cont hφ_nz hx hφ_diff).deriv, cdtPhiPerp_def]
  have hnz := hφ_nz x hx; field_simp; ring

/-- Linear independence of `φ` and `φ^⊥` as real-valued functions on `(a, b)`. -/
theorem cdtPhiPerp_linearIndependent {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    (hφ_diff : DifferentiableAt ℝ φ z₀) :
    LinearIndependent ℝ
      ![fun x : Set.Ioo a b ↦ φ x.1, fun x : Set.Ioo a b ↦ cdtPhiPerp p q₀ z₀ φ x.1] := by
  rw [linearIndependent_fin2]
  have hwr := cdtPhiPerp_wronskian hz₀ hp_nz hq_reg hφ_cont hφ_nz hz₀ hφ_diff
  refine ⟨fun h0 ↦ ?_, fun c hc ↦ ?_⟩
  · have hev : cdtPhiPerp p q₀ z₀ φ =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) :=
      (isOpen_Ioo.eventually_mem hz₀).mono fun t ht ↦ congrFun h0 ⟨t, ht⟩
    have hwr0 : ODE.analyticWronskian ![φ, cdtPhiPerp p q₀ z₀ φ] z₀ = 0 := by
      rw [ODE.analyticWronskian_pair, hev.deriv_eq, cdtPhiPerp_self]; simp
    exact cdtMu_ne_zero p q₀ z₀ z₀ (hwr.symm.trans hwr0)
  · have hval : c * cdtPhiPerp p q₀ z₀ φ z₀ = φ z₀ := congrFun hc ⟨z₀, hz₀⟩
    rw [cdtPhiPerp_self, mul_zero] at hval; exact hφ_nz z₀ hz₀ hval.symm

end Perp

section Gen

variable {a b z₀ : ℝ} {p q₀ : RatFunc ℝ} (hz₀ : z₀ ∈ Set.Ioo a b)
  (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
include hz₀ hp_reg hp_nz hq_reg

/-- `φ^⊥` solves the homogeneous eigenvalue equation `T₀ φ^⊥ = λ φ^⊥` on `(a, b)`. -/
theorem evalAnalytic_cdtPhiPerp {lam : ℝ} {r₀ : RatFunc ℝ} {φ : ℝ → ℝ}
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ 2 φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (secondOrderOp p q₀ r₀).evalAnalytic (cdtPhiPerp p q₀ z₀ φ) x =
      lam * cdtPhiPerp p q₀ z₀ φ x := by
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := fun u hu ↦
    (hφ_cd u hu).continuousAt.continuousWithinAt
  have hdf : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ ∫ u in z₀..s, cdtMu p q₀ z₀ u / (φ u) ^ 2)
        (cdtMu p q₀ z₀ t / (φ t) ^ 2) t := fun _ ht ↦
    hasDerivAt_intervalIntegral_on_Ioo hz₀
      (ContinuousOn.div (continuousOn_cdtMu hz₀ hp_nz hq_reg) (hφ_cont.pow 2)
        (fun u hu ↦ pow_ne_zero 2 (hφ_nz u hu))) ht
  have hd_φ2 : HasDerivAt (fun t ↦ (φ t) ^ 2) (2 * φ x * _root_.deriv φ x) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hφ_cd x hx).differentiableAt (by norm_num)).hasDerivAt.fun_pow 2
  have hdf2 := ((hasDerivAt_cdtMu hz₀ hp_reg hp_nz hq_reg hx).fun_div hd_φ2
    (pow_ne_zero 2 (hφ_nz x hx))).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hdf t ht).deriv)
  have hcalc := hasDerivAt_mul_second_order_evalAnalytic (p := p) (q₀ := q₀) (r₀ := r₀)
    (lam := lam) (hφ_cd x hx) (hdf x hx) hdf2
    ((isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hdf t ht).differentiableAt)
  change (secondOrderOp p q₀ r₀).evalAnalytic (cdtPhiPerp p q₀ z₀ φ) x -
      lam * cdtPhiPerp p q₀ z₀ φ x = _ at hcalc
  rw [hφ_eig x hx, sub_self, zero_mul, zero_add] at hcalc
  have hpx := hp_nz x hx; have hφx := hφ_nz x hx
  exact sub_eq_zero.mp (hcalc.trans (by field_simp; ring))

private lemma continuousOn_cdtRho_integrand {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioo a b)) :
    ContinuousOn (fun s ↦ (φ s) ^ 2 / (evalReal p s * cdtMu p q₀ z₀ s)) (Set.Ioo a b) :=
  ContinuousOn.div (hφ_cont.pow 2)
    (ContinuousOn.mul
      (fun u hu ↦ (contDiffAt_evalReal (n := 0) (hp_reg u hu)).continuousAt.continuousWithinAt)
      (continuousOn_cdtMu hz₀ hp_nz hq_reg))
    (fun u hu ↦ mul_ne_zero (hp_nz u hu) (cdtMu_ne_zero p q₀ z₀ u))

private lemma hasDerivAt_cdtRho {z₁ c : ℝ} {φ : ℝ → ℝ} (hz₁ : z₁ ∈ Set.Ioo a b)
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (cdtRho p q₀ z₀ φ c z₁) ((φ x) ^ 2 / (evalReal p x * cdtMu p q₀ z₀ x)) x :=
  (hasDerivAt_intervalIntegral_on_Ioo hz₁
    (continuousOn_cdtRho_integrand hz₀ hp_reg hp_nz hq_reg hφ_cont) hx).const_add c

private lemma contDiffAt_cdtRho {z₁ c : ℝ} {φ : ℝ → ℝ} (hz₁ : z₁ ∈ Set.Ioo a b)
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ContDiffAt ℝ ∞ (cdtRho p q₀ z₀ φ c z₁) x :=
  contDiffAt_const.add (contDiffAt_intervalIntegral_on_Ioo hz₁
    (fun t ht ↦ ((hφ_cd t ht).pow 2).div
      ((contDiffAt_evalReal (hp_reg t ht)).mul (contDiffAt_cdtMu hz₀ hp_nz hq_reg ht))
      (mul_ne_zero (hp_nz t ht) (cdtMu_ne_zero p q₀ z₀ t))) hx)

/-- Changing the inner lower integration limit `z₁'` to `z₁` in `cdtRho` shifts only the free
real deformation parameter `c`. -/
theorem cdtRho_shift_base {z₁ z₁' c : ℝ} {φ : ℝ → ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hz₁' : z₁' ∈ Set.Ioo a b)
    (hφ_cont : ContinuousOn φ (Set.Ioo a b)) {z : ℝ} (hz : z ∈ Set.Ioo a b) :
    cdtRho p q₀ z₀ φ c z₁' z =
      cdtRho p q₀ z₀ φ
        (c + ∫ s in z₁'..z₁, (φ s) ^ 2 / (evalReal p s * cdtMu p q₀ z₀ s)) z₁ z := by
  have hcont := continuousOn_cdtRho_integrand hz₀ hp_reg hp_nz hq_reg hφ_cont
  rw [cdtRho_def, cdtRho_def, add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable (hcont.mono (Set.ordConnected_Ioo.uIcc_subset hz₁' hz₁)))
    (ContinuousOn.intervalIntegrable (hcont.mono (Set.ordConnected_Ioo.uIcc_subset hz₁ hz)))]

/-- Integration-by-parts equivalence between the nested integral formula for `φ^(1)` and its
variation-of-parameters representation `φ^(1)(z) = \hat ρ(z) φ(z) + ρ(z) φ^⊥(z)`. -/
theorem cdtPhiGen_eq_variation_of_params {z₁ c : ℝ} {φ : ℝ → ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0) {z : ℝ} (hz : z ∈ Set.Ioo a b) :
    cdtPhiGen p q₀ z₀ φ c z₁ z =
      cdtHatRho p q₀ z₀ φ z * φ z + cdtRho p q₀ z₀ φ c z₁ z * cdtPhiPerp p q₀ z₀ φ z := by
  set f' : ℝ → ℝ := fun u ↦ cdtMu p q₀ z₀ u / (φ u) ^ 2
  set f : ℝ → ℝ := fun t ↦ ∫ u in z₀..t, f' u
  set ρ := cdtRho p q₀ z₀ φ c z₁
  set ρ' : ℝ → ℝ := fun u ↦ (φ u) ^ 2 / (evalReal p u * cdtMu p q₀ z₀ u)
  have hsub := Set.ordConnected_Ioo.uIcc_subset hz₀ hz
  have hcont_f' : ContinuousOn f' (Set.Ioo a b) :=
    ContinuousOn.div (continuousOn_cdtMu hz₀ hp_nz hq_reg)
      (hφ_cont.pow 2) (fun u hu ↦ pow_ne_zero 2 (hφ_nz u hu))
  have hcont_ρ' := continuousOn_cdtRho_integrand hz₀ hp_reg hp_nz hq_reg hφ_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := ρ) (v := f)
    (fun u hu ↦ hasDerivAt_cdtRho (c := c) hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont (hsub hu))
    (fun u hu ↦ hasDerivAt_intervalIntegral_on_Ioo hz₀ hcont_f' (hsub hu))
    (ContinuousOn.intervalIntegrable (hcont_ρ'.mono hsub))
    (ContinuousOn.intervalIntegrable (hcont_f'.mono hsub))
  have hcongr1 : ∫ u in z₀..z, f' u * ρ u = ∫ u in z₀..z, ρ u * f' u :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hcongr2 : ∫ u in z₀..z, ρ' u * f u =
      ∫ u in z₀..z, φ u * cdtPhiPerp p q₀ z₀ φ u * cdtWeight p q₀ z₀ u :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [ρ', cdtPhiPerp_def, cdtWeight_def, f, f', div_eq_mul_inv]; ring
  rw [cdtPhiGen_def, show (∫ u in z₀..z, (cdtMu p q₀ z₀ u / (φ u) ^ 2) *
      cdtRho p q₀ z₀ φ c z₁ u) = ∫ u in z₀..z, f' u * ρ u from rfl,
    hcongr1, hibp, show f z₀ = 0 from intervalIntegral.integral_same, mul_zero, sub_zero,
    hcongr2, cdtHatRho_def, cdtPhiPerp_def]
  change φ z * (ρ z * f z - ∫ u in z₀..z, φ u * cdtPhiPerp p q₀ z₀ φ u * cdtWeight p q₀ z₀ u) =
    -(∫ u in z₀..z, φ u * cdtPhiPerp p q₀ z₀ φ u * cdtWeight p q₀ z₀ u) * φ z + ρ z * (φ z * f z)
  ring

private lemma hasDerivAt_cdtPhiGen {z₁ c : ℝ} {φ : ℝ → ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hφ_diff : DifferentiableAt ℝ φ x) :
    HasDerivAt (cdtPhiGen p q₀ z₀ φ c z₁)
      (_root_.deriv φ x *
        (∫ u in z₀..x, (cdtMu p q₀ z₀ u / (φ u) ^ 2) * cdtRho p q₀ z₀ φ c z₁ u) +
        cdtMu p q₀ z₀ x * cdtRho p q₀ z₀ φ c z₁ x / φ x) x := by
  have hcont_f' : ContinuousOn (fun u ↦ cdtMu p q₀ z₀ u / (φ u) ^ 2) (Set.Ioo a b) :=
    ContinuousOn.div (continuousOn_cdtMu hz₀ hp_nz hq_reg)
      (hφ_cont.pow 2) (fun u hu ↦ pow_ne_zero 2 (hφ_nz u hu))
  have hcont_ρ : ContinuousOn (cdtRho p q₀ z₀ φ c z₁) (Set.Ioo a b) := fun _ hu ↦
    (hasDerivAt_cdtRho hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont hu).continuousAt.continuousWithinAt
  have hprod := hφ_diff.hasDerivAt.fun_mul
    (hasDerivAt_intervalIntegral_on_Ioo hz₀ (hcont_f'.mul hcont_ρ) hx)
  have hsimp : φ x * ((cdtMu p q₀ z₀ x / (φ x) ^ 2) * cdtRho p q₀ z₀ φ c z₁ x) =
      cdtMu p q₀ z₀ x * cdtRho p q₀ z₀ φ c z₁ x / φ x := by
    have hnz := hφ_nz x hx; field_simp
  change HasDerivAt (fun t ↦ φ t * ∫ u in z₀..t,
    (cdtMu p q₀ z₀ u / (φ u) ^ 2) * cdtRho p q₀ z₀ φ c z₁ u) _ x
  simpa [hsimp] using hprod

private lemma contDiffAt_cdtPhiGen {z₁ c : ℝ} {φ : ℝ → ℝ} (hz₁ : z₁ ∈ Set.Ioo a b)
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) : ContDiffAt ℝ ∞ (cdtPhiGen p q₀ z₀ φ c z₁) x :=
  (hφ_cd x hx).mul (contDiffAt_intervalIntegral_on_Ioo hz₀
    (fun t ht ↦ ((contDiffAt_cdtMu hz₀ hp_nz hq_reg ht).div ((hφ_cd t ht).pow 2)
      (pow_ne_zero 2 (hφ_nz t ht))).mul
      (contDiffAt_cdtRho hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cd ht)) hx)

/-- **Inhomogeneous generalized eigenvalue equation**: `(T₀ - λ) φ^(1) = φ` on `(a, b)`. -/
theorem evalAnalytic_cdtPhiGen {z₁ c lam : ℝ} {r₀ : RatFunc ℝ} {φ : ℝ → ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ 2 φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (secondOrderOp p q₀ r₀ - DiffOp.C (RatFunc.C lam)).evalAnalytic
      (cdtPhiGen p q₀ z₀ φ c z₁) x = φ x := by
  rw [DiffOp.evalAnalytic_sub_C_ratFuncC
    (DiffOp.isRegularAt_secondOrderOp (hp_reg x hx) (hq_reg x hx) (hr_reg x hx))]
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := fun u hu ↦
    (hφ_cd u hu).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn (fun u ↦ cdtMu p q₀ z₀ u / (φ u) ^ 2) (Set.Ioo a b) :=
    ContinuousOn.div (continuousOn_cdtMu hz₀ hp_nz hq_reg)
      (hφ_cont.pow 2) (fun u hu ↦ pow_ne_zero 2 (hφ_nz u hu))
  have hcont_ρ : ContinuousOn (cdtRho p q₀ z₀ φ c z₁) (Set.Ioo a b) := fun _ hu ↦
    (hasDerivAt_cdtRho hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont hu).continuousAt.continuousWithinAt
  have hdg : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s ↦ ∫ u in z₀..s, (cdtMu p q₀ z₀ u / (φ u) ^ 2) * cdtRho p q₀ z₀ φ c z₁ u)
        ((cdtMu p q₀ z₀ t / (φ t) ^ 2) * cdtRho p q₀ z₀ φ c z₁ t) t :=
    fun _ ht ↦ hasDerivAt_intervalIntegral_on_Ioo hz₀ (hcont_f'.mul hcont_ρ) ht
  have hd_φ2 : HasDerivAt (fun t ↦ (φ t) ^ 2) (2 * φ x * _root_.deriv φ x) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hφ_cd x hx).differentiableAt (by norm_num)).hasDerivAt.fun_pow 2
  have hdg2 := (((hasDerivAt_cdtMu hz₀ hp_reg hp_nz hq_reg hx).fun_div hd_φ2
      (pow_ne_zero 2 (hφ_nz x hx))).fun_mul
      (hasDerivAt_cdtRho (c := c) hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont hx)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hdg t ht).deriv)
  have hcalc := hasDerivAt_mul_second_order_evalAnalytic (p := p) (q₀ := q₀) (r₀ := r₀)
    (lam := lam) (hφ_cd x hx) (hdg x hx) hdg2
    ((isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hdg t ht).differentiableAt)
  change (secondOrderOp p q₀ r₀).evalAnalytic (cdtPhiGen p q₀ z₀ φ c z₁) x -
      lam * cdtPhiGen p q₀ z₀ φ c z₁ x = _ at hcalc
  rw [hφ_eig x hx, sub_self, zero_mul, zero_add] at hcalc
  have hpx := hp_nz x hx; have hφx := hφ_nz x hx; have hmux := cdtMu_ne_zero p q₀ z₀ x
  rw [hcalc]; field_simp; ring

/-- `φ^(1)` is a 2nd-order analytic generalized eigenfunction of `T₀` with eigenvalue `lam` on
`(a, b)`. -/
theorem isGeneralizedEigenfunctionOn_cdtPhiGen {z₁ c lam : ℝ} {r₀ : RatFunc ℝ} {φ : ℝ → ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x) :
    DiffOp.IsGeneralizedEigenfunctionOn (secondOrderOp p q₀ r₀) a b lam 2
      (cdtPhiGen p q₀ z₀ φ c z₁) := by
  have hTreg : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).IsRegularAt x := fun x hx ↦
    DiffOp.isRegularAt_secondOrderOp (hp_reg x hx) (hq_reg x hx) (hr_reg x hx)
  exact DiffOp.isGeneralizedEigenfunctionOn_two_of_evalAnalytic hTreg
    (fun _ hx ↦ contDiffAt_cdtPhiGen hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cd hφ_nz hx)
    (fun _ hx ↦ evalAnalytic_cdtPhiGen hz₀ hp_reg hp_nz hq_reg hz₁ hr_reg
      (fun t ht ↦ (hφ_cd t ht).of_le (by simp)) hφ_nz hφ_eig hx)
    (fun x hx ↦ by rw [DiffOp.evalAnalytic_sub_C_ratFuncC (hTreg x hx), hφ_eig x hx, sub_self])
    ⟨z₀, hz₀, hφ_nz z₀ hz₀⟩

end Gen

end LemmaGeneigen

/-! ### 3. Intertwiner Images and Inverse Darboux Transformation -/

section IntertwinerImages

/-- First-order intertwiner action expressed via the `2 × 2` analytic Wronskian:
`(b₁ (D - φ' / φ)) y = (b₁ / φ) Wr[φ, y]`. -/
theorem evalAnalytic_firstOrderOp_eq_analyticWronskian_div {b₁ u₁ : RatFunc ℝ} {φ y : ℝ → ℝ}
    {x : ℝ} (hb₁ : b₁.denom.eval x ≠ 0) (hu₁ : u₁.denom.eval x ≠ 0) (hφx : φ x ≠ 0)
    (hlog : _root_.deriv φ x / φ x = evalReal u₁ x) :
    (firstOrderOp b₁ u₁).evalAnalytic y x =
      evalReal b₁ x * ODE.analyticWronskian ![φ, y] x / φ x := by
  rw [DiffOp.evalAnalytic_firstOrderOp b₁ u₁ y x hb₁ hu₁, ← hlog, ODE.analyticWronskian_pair]
  field_simp

/-- Image of `φ^⊥` under `A₁ = b₁ (D - u₁)`: `A₁ φ^⊥ = b₁ μ / φ`. -/
theorem evalAnalytic_firstOrderOp_cdtPhiPerp {a b z₀ : ℝ} {p q₀ b₁ u₁ : RatFunc ℝ} {φ : ℝ → ℝ}
    (hz₀ : z₀ ∈ Set.Ioo a b) (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
    (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0) (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hφ_diff : DifferentiableAt ℝ φ x) (hb₁ : b₁.denom.eval x ≠ 0) (hu₁ : u₁.denom.eval x ≠ 0)
    (hlog : _root_.deriv φ x / φ x = evalReal u₁ x) :
    (firstOrderOp b₁ u₁).evalAnalytic (cdtPhiPerp p q₀ z₀ φ) x =
      evalReal b₁ x * cdtMu p q₀ z₀ x / φ x := by
  rw [evalAnalytic_firstOrderOp_eq_analyticWronskian_div hb₁ hu₁ (hφ_nz x hx) hlog,
    cdtPhiPerp_wronskian hz₀ hp_nz hq_reg hφ_cont hφ_nz hx hφ_diff]

/-- Adding any scalar multiple `C * φ` to the second entry of a `2 × 2` analytic Wronskian leaves
`Wr[φ, ψ]` unchanged. -/
theorem analyticWronskian_pair_add_const_mul {φ ψ : ℝ → ℝ} {C x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    ODE.analyticWronskian ![φ, fun t ↦ ψ t + C * φ t] x = ODE.analyticWronskian ![φ, ψ] x := by
  rw [ODE.analyticWronskian_pair, ODE.analyticWronskian_pair,
    (hψ.hasDerivAt.fun_add (hφ.hasDerivAt.const_mul C)).deriv]; ring

section IntertwinerPhiGen

variable {a b z₀ z₁ c : ℝ} {p q₀ : RatFunc ℝ} {φ : ℝ → ℝ}
  (hz₀ : z₀ ∈ Set.Ioo a b) (hz₁ : z₁ ∈ Set.Ioo a b)
  (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
  (hφ_cont : ContinuousOn φ (Set.Ioo a b)) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
include hz₀ hz₁ hp_reg hp_nz hq_reg hφ_cont hφ_nz

/-- Wronskian of the seed eigenfunction `φ` and generalized eigenfunction `φ^(1)`:
`Wr[φ, φ^(1)](x) = ρ(x) μ(x)`. -/
theorem analyticWronskian_phi_cdtPhiGen {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hφ_diff : DifferentiableAt ℝ φ x) :
    ODE.analyticWronskian ![φ, cdtPhiGen p q₀ z₀ φ c z₁] x =
      cdtRho p q₀ z₀ φ c z₁ x * cdtMu p q₀ z₀ x := by
  rw [ODE.analyticWronskian_pair,
    (hasDerivAt_cdtPhiGen hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont hφ_nz hx hφ_diff).deriv,
    cdtPhiGen_def]
  have hnz := hφ_nz x hx; field_simp; ring

/-- Adding `C * φ` to `φ^(1)` leaves `Wr[φ, φ^(1)] = ρ μ` unchanged. -/
theorem analyticWronskian_phi_cdtPhiGen_add_const_mul {C x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hφ_diff : DifferentiableAt ℝ φ x) :
    ODE.analyticWronskian ![φ, fun t ↦ cdtPhiGen p q₀ z₀ φ c z₁ t + C * φ t] x =
      cdtRho p q₀ z₀ φ c z₁ x * cdtMu p q₀ z₀ x := by
  rw [analyticWronskian_pair_add_const_mul hφ_diff
      (hasDerivAt_cdtPhiGen (c := c) hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cont hφ_nz hx
        hφ_diff).differentiableAt,
    analyticWronskian_phi_cdtPhiGen hz₀ hz₁ hp_reg hp_nz hq_reg hφ_cont hφ_nz hx hφ_diff]

/-- Image of the generalized eigenfunction `φ^(1)` under `A₁ = b₁ (D - u₁)`:
`ψ₂ := A₁ φ^(1) = b₁ ρ μ / φ`. -/
theorem evalAnalytic_firstOrderOp_cdtPhiGen {b₁ u₁ : RatFunc ℝ} {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hφ_diff : DifferentiableAt ℝ φ x) (hb₁ : b₁.denom.eval x ≠ 0) (hu₁ : u₁.denom.eval x ≠ 0)
    (hlog : _root_.deriv φ x / φ x = evalReal u₁ x) :
    (firstOrderOp b₁ u₁).evalAnalytic (cdtPhiGen p q₀ z₀ φ c z₁) x =
      evalReal b₁ x * cdtRho p q₀ z₀ φ c z₁ x * cdtMu p q₀ z₀ x / φ x := by
  rw [evalAnalytic_firstOrderOp_eq_analyticWronskian_div hb₁ hu₁ (hφ_nz x hx) hlog,
    analyticWronskian_phi_cdtPhiGen hz₀ hz₁ hp_reg hp_nz hq_reg hφ_cont hφ_nz hx hφ_diff]
  ring

end IntertwinerPhiGen

private lemma evalAnalytic_intertwine_sub_C {T₀ T₁ A₁ : DiffOp ℝ} {lam x : ℝ} {y : ℝ → ℝ}
    (hT₀ : T₀.IsRegularAt x) (hT₁ : T₁.IsRegularAt x) (hA₁ : A₁.IsRegularAt x)
    (hint : A₁ * T₀ = T₁ * A₁) (hy : ContDiffAt ℝ ∞ y x) :
    (T₁ - DiffOp.C (RatFunc.C lam)).evalAnalytic (A₁.evalAnalytic y) x =
      A₁.evalAnalytic ((T₀ - DiffOp.C (RatFunc.C lam)).evalAnalytic y) x := by
  have hC := DiffOp.isRegularAt_C (denom_C_eval_ne_zero lam x)
  have hint_sub : (T₁ - DiffOp.C (RatFunc.C lam)) * A₁ = A₁ * (T₀ - DiffOp.C (RatFunc.C lam)) := by
    rw [sub_mul, mul_sub, hint, DiffOp.C_ratFuncC_comm]
  rw [← DiffOp.evalAnalytic_mul_of_contDiffAt_infty (hT₁.sub hC) hA₁ hy, hint_sub,
    DiffOp.evalAnalytic_mul_of_contDiffAt_infty hA₁ (hT₀.sub hC) hy]

section IntertwinerT1

variable {a b z₀ : ℝ} {p q₀ : RatFunc ℝ} {φ : ℝ → ℝ}
  (hz₀ : z₀ ∈ Set.Ioo a b) (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
  (hφ_cd : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x) (hφ_nz : ∀ x ∈ Set.Ioo a b, φ x ≠ 0)
include hz₀ hp_reg hp_nz hq_reg hφ_cd hφ_nz

/-- Although `φ^(1)` is a 2nd-order generalized eigenfunction of `T₀`, its intertwiner image
`ψ₂ = A₁ φ^(1)` is a true eigenfunction of `T₁` with eigenvalue `lam`:
`(T₁ - λ) ψ₂ = (T₁ - λ) A₁ φ^(1) = A₁ (T₀ - λ) φ^(1) = A₁ φ = 0`. -/
theorem evalAnalytic_T1_psi2 {z₁ c lam : ℝ} {r₀ b₁ u₁ : RatFunc ℝ} {T₁ : DiffOp ℝ}
    (hz₁ : z₁ ∈ Set.Ioo a b) (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (hb₁_reg : ∀ x ∈ Set.Ioo a b, b₁.denom.eval x ≠ 0)
    (hu₁_reg : ∀ x ∈ Set.Ioo a b, u₁.denom.eval x ≠ 0)
    (hT₁_reg : ∀ x ∈ Set.Ioo a b, T₁.IsRegularAt x)
    (hint : firstOrderOp b₁ u₁ * secondOrderOp p q₀ r₀ = T₁ * firstOrderOp b₁ u₁)
    (hlog : ∀ x ∈ Set.Ioo a b, _root_.deriv φ x / φ x = evalReal u₁ x)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (T₁ - DiffOp.C (RatFunc.C lam)).evalAnalytic
      ((firstOrderOp b₁ u₁).evalAnalytic (cdtPhiGen p q₀ z₀ φ c z₁)) x = 0 := by
  rw [evalAnalytic_intertwine_sub_C
      (DiffOp.isRegularAt_secondOrderOp (hp_reg x hx) (hq_reg x hx) (hr_reg x hx))
      (hT₁_reg x hx) (DiffOp.isRegularAt_firstOrderOp (hb₁_reg x hx) (hu₁_reg x hx)) hint
      (contDiffAt_cdtPhiGen (c := c) hz₀ hp_reg hp_nz hq_reg hz₁ hφ_cd hφ_nz hx)]
  have hev : (secondOrderOp p q₀ r₀ - DiffOp.C (RatFunc.C lam)).evalAnalytic
      (cdtPhiGen p q₀ z₀ φ c z₁) =ᶠ[𝓝 x] φ :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht ↦
      evalAnalytic_cdtPhiGen hz₀ hp_reg hp_nz hq_reg hz₁ hr_reg
        (fun s hs ↦ (hφ_cd s hs).of_le (by simp)) hφ_nz hφ_eig ht
  rw [DiffOp.evalAnalytic_congr hev,
    DiffOp.evalAnalytic_firstOrderOp b₁ u₁ φ x (hb₁_reg x hx) (hu₁_reg x hx),
    ← hlog x hx, div_mul_cancel₀ _ (hφ_nz x hx), sub_self, mul_zero]

/-- The complementary intertwiner image `ψ^⊥ = A₁ φ^⊥` is also an eigenfunction of `T₁` with
eigenvalue `lam`. -/
theorem evalAnalytic_T1_psiPerp {lam : ℝ} {r₀ b₁ u₁ : RatFunc ℝ} {T₁ : DiffOp ℝ}
    (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0)
    (hb₁_reg : ∀ x ∈ Set.Ioo a b, b₁.denom.eval x ≠ 0)
    (hu₁_reg : ∀ x ∈ Set.Ioo a b, u₁.denom.eval x ≠ 0)
    (hT₁_reg : ∀ x ∈ Set.Ioo a b, T₁.IsRegularAt x)
    (hint : firstOrderOp b₁ u₁ * secondOrderOp p q₀ r₀ = T₁ * firstOrderOp b₁ u₁)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (T₁ - DiffOp.C (RatFunc.C lam)).evalAnalytic
      ((firstOrderOp b₁ u₁).evalAnalytic (cdtPhiPerp p q₀ z₀ φ)) x = 0 := by
  rw [evalAnalytic_intertwine_sub_C
      (DiffOp.isRegularAt_secondOrderOp (hp_reg x hx) (hq_reg x hx) (hr_reg x hx))
      (hT₁_reg x hx) (DiffOp.isRegularAt_firstOrderOp (hb₁_reg x hx) (hu₁_reg x hx)) hint
      (contDiffAt_cdtPhiPerp hz₀ hp_nz hq_reg hφ_cd hφ_nz hx)]
  have hev : (secondOrderOp p q₀ r₀ - DiffOp.C (RatFunc.C lam)).evalAnalytic
      (cdtPhiPerp p q₀ z₀ φ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ by
      rw [DiffOp.evalAnalytic_sub_C_ratFuncC
        (DiffOp.isRegularAt_secondOrderOp (hp_reg t ht) (hq_reg t ht) (hr_reg t ht)),
        evalAnalytic_cdtPhiPerp hz₀ hp_reg hp_nz hq_reg
          (fun s hs ↦ (hφ_cd s hs).of_le (by simp)) hφ_nz hφ_eig ht, sub_self]
  rw [DiffOp.evalAnalytic_congr hev,
    DiffOp.evalAnalytic_firstOrderOp b₁ u₁ _ x (hb₁_reg x hx) (hu₁_reg x hx)]
  simp

/-- Logarithmic derivative of `ψ^⊥ = A₁ φ^⊥ = b₁ μ / φ` equals `-u₁ - q₀ / p + b₁' / b₁`, the
exact factorization weight of the inverse Darboux partner operator `darbouxPartnerOp`. -/
theorem deriv_psiPerp_div_eq {b₁ u₁ : RatFunc ℝ}
    (hb₁_reg : ∀ x ∈ Set.Ioo a b, b₁.denom.eval x ≠ 0)
    (hb₁_nz : ∀ x ∈ Set.Ioo a b, evalReal b₁ x ≠ 0)
    (hu₁_reg : ∀ x ∈ Set.Ioo a b, u₁.denom.eval x ≠ 0)
    (hlog : ∀ x ∈ Set.Ioo a b, _root_.deriv φ x / φ x = evalReal u₁ x)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    _root_.deriv ((firstOrderOp b₁ u₁).evalAnalytic (cdtPhiPerp p q₀ z₀ φ)) x /
        (firstOrderOp b₁ u₁).evalAnalytic (cdtPhiPerp p q₀ z₀ φ) x =
      evalReal (-u₁ - q₀ / p + RatFunc.deriv b₁ / b₁) x := by
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := fun u hu ↦
    (hφ_cd u hu).continuousAt.continuousWithinAt
  have hev : (firstOrderOp b₁ u₁).evalAnalytic (cdtPhiPerp p q₀ z₀ φ) =ᶠ[𝓝 x]
      fun t ↦ evalReal b₁ t * cdtMu p q₀ z₀ t / φ t :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦
      evalAnalytic_firstOrderOp_cdtPhiPerp hz₀ hp_nz hq_reg hφ_cont hφ_nz ht
        ((hφ_cd t ht).differentiableAt (by simp)) (hb₁_reg t ht) (hu₁_reg t ht) (hlog t ht)
  rw [hev.deriv_eq, hev.self_of_nhds,
    (((hasDerivAt_evalReal (hb₁_reg x hx)).fun_mul
      (hasDerivAt_cdtMu hz₀ hp_reg hp_nz hq_reg hx)).fun_div
      ((hφ_cd x hx).differentiableAt (by simp)).hasDerivAt (hφ_nz x hx)).deriv]
  have hden_qp := denom_div_eval_ne_zero (hq_reg x hx) (hp_nz x hx)
  have hden_b' := denom_div_eval_ne_zero (denom_deriv_eval_ne_zero (hb₁_reg x hx)) (hb₁_nz x hx)
  have hden_nu₁ : (-u₁).denom.eval x ≠ 0 := by simpa using hu₁_reg x hx
  have hden_sub := denom_sub_eval_ne_zero hden_nu₁ hden_qp
  rw [evalReal_add hden_sub hden_b', evalReal_sub hden_nu₁ hden_qp,
    evalReal_neg, evalReal_div (hq_reg x hx) (hp_reg x hx) (hp_nz x hx),
    evalReal_div (denom_deriv_eval_ne_zero (hb₁_reg x hx)) (hb₁_reg x hx) (hb₁_nz x hx),
    ← hlog x hx]
  have hpx := hp_nz x hx; have hb₁x := hb₁_nz x hx
  have hφx := hφ_nz x hx; have hmux := cdtMu_ne_zero p q₀ z₀ x
  field_simp; ring

end IntertwinerT1

/-- Choosing `ψ^⊥` as factorization eigenfunction for `T₁` yields the inverse Darboux
transformation `T₁ → T₀` witnessed by `darbouxPartnerOp p q₀ b₁ u₁`. -/
theorem darbouxPartnerOp_intertwine_inverse {K : Type*} [Field K] [CharZero K]
    {p q₀ r₀ b₁ u₁ : RatFunc K} {T₁ : DiffOp K} (hp : p ≠ 0) (hb₁ : b₁ ≠ 0) (hT₁ : T₁.IsOrder 2)
    (hint : firstOrderOp b₁ u₁ * secondOrderOp p q₀ r₀ = T₁ * firstOrderOp b₁ u₁) :
    darbouxPartnerOp p q₀ b₁ u₁ * T₁ = secondOrderOp p q₀ r₀ * darbouxPartnerOp p q₀ b₁ u₁ := by
  obtain ⟨lam, ⟨_, h0, h1⟩, _⟩ :=
    DiffOp.exists_unique_eigenvalue_and_factorization_of_intertwine hp hb₁ hT₁ hint
  rw [h0, h1, mul_add, add_mul, mul_assoc, DiffOp.C_ratFuncC_comm]

end IntertwinerImages

/-! ### 4. Confluent Crum Operators, Algebraic CDT, Proposition 3.5, and Legendre Witness -/

section AlgebraicCDT

variable {K : Type*} [Field K]

/-- First-step confluent Darboux operator `T₁ = p D² + q₁ D + r₁` with gauge `b₁` and seed
logarithmic derivative `υ₁`. -/
noncomputable def cdtOp1 (p q₀ r₀ b₁ υ₁ : RatFunc K) : DiffOp K :=
  let σ₁ := RatFunc.deriv b₁ / b₁
  secondOrderOp p (q₀ + RatFunc.deriv p - 2 * p * σ₁)
    (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p - σ₁ * (q₀ + RatFunc.deriv p) +
      (σ₁ ^ 2 - RatFunc.deriv σ₁ + 2 * RatFunc.deriv υ₁) * p)

theorem cdtOp1_def (p q₀ r₀ b₁ υ₁ : RatFunc K) :
    cdtOp1 p q₀ r₀ b₁ υ₁ = secondOrderOp p (q₀ + RatFunc.deriv p - 2 * p * (RatFunc.deriv b₁ / b₁))
      (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p -
        (RatFunc.deriv b₁ / b₁) * (q₀ + RatFunc.deriv p) +
        ((RatFunc.deriv b₁ / b₁) ^ 2 - RatFunc.deriv (RatFunc.deriv b₁ / b₁) +
          2 * RatFunc.deriv υ₁) * p) := by rfl

/-- Second-step confluent Darboux operator `T₂ = p D² + q₂ D + r₂` with gauges `b₁, b₂` and
Wronskian logarithmic derivative `υ₂ = (log (ρ μ))'`. -/
noncomputable def cdtOp2 (p q₀ r₀ b₁ b₂ υ₂ : RatFunc K) : DiffOp K :=
  let σ₂ := RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂
  secondOrderOp p (q₀ + 2 * RatFunc.deriv p - 2 * p * σ₂)
    (r₀ + 2 * RatFunc.deriv q₀ + RatFunc.deriv (RatFunc.deriv p) + υ₂ * RatFunc.deriv p -
      σ₂ * (q₀ + 2 * RatFunc.deriv p) +
      (σ₂ ^ 2 - RatFunc.deriv σ₂ + 2 * RatFunc.deriv υ₂) * p)

theorem cdtOp2_def (p q₀ r₀ b₁ b₂ υ₂ : RatFunc K) :
    cdtOp2 p q₀ r₀ b₁ b₂ υ₂ = secondOrderOp p
      (q₀ + 2 * RatFunc.deriv p - 2 * p * (RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂))
      (r₀ + 2 * RatFunc.deriv q₀ + RatFunc.deriv (RatFunc.deriv p) + υ₂ * RatFunc.deriv p -
        (RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂) * (q₀ + 2 * RatFunc.deriv p) +
        ((RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂) ^ 2 -
          RatFunc.deriv (RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂) +
          2 * RatFunc.deriv υ₂) * p) := by rfl

/-- First-step confluent Darboux intertwiner `A₁ = b₁ (D - υ₁)`. -/
noncomputable def cdtIntertwiner1 (b₁ υ₁ : RatFunc K) : DiffOp K := firstOrderOp b₁ υ₁

theorem cdtIntertwiner1_def (b₁ υ₁ : RatFunc K) :
    cdtIntertwiner1 b₁ υ₁ = firstOrderOp b₁ υ₁ := by rfl

/-- Second-step confluent Darboux intertwiner `A₂ = b₂ (D - (b₁'/b₁ + υ₂ - υ₁))`. -/
noncomputable def cdtIntertwiner2 (b₁ b₂ υ₁ υ₂ : RatFunc K) : DiffOp K :=
  firstOrderOp b₂ (RatFunc.deriv b₁ / b₁ + υ₂ - υ₁)

theorem cdtIntertwiner2_def (b₁ b₂ υ₁ υ₂ : RatFunc K) :
    cdtIntertwiner2 b₁ b₂ υ₁ υ₂ = firstOrderOp b₂ (RatFunc.deriv b₁ / b₁ + υ₂ - υ₁) := by rfl

/-- `cdtOp1` matches the `k = 1` generalized Crum operator `crumOp` for any second seed `u₂`. -/
theorem cdtOp1_eq_crumOp (p q₀ r₀ b₁ b₂ υ₁ u₂ : RatFunc K) :
    cdtOp1 p q₀ r₀ b₁ υ₁ = crumOp p q₀ r₀ ![b₁, b₂] ![υ₁, u₂] 1 := by
  have hσ : crumGaugeSum ![b₁, b₂] 1 (by omega) = RatFunc.deriv b₁ / b₁ := by
    simp [crumGaugeSum_def, Fin.castLE]
  have hυ : crumWronskianLogDeriv ![υ₁, u₂] 1 (by omega) = υ₁ := by simp [crumWronskianLogDeriv_one]
  rw [cdtOp1_def, crumOp_def, secondOrderOp_eq_iff]
  refine ⟨rfl, by simp [crumFirstCoeff_def, hσ], by simp [crumZeroCoeff_def, hσ, hυ]⟩

/-- `cdtOp2` matches the `k = 2` generalized Crum operator formula whenever the 2nd Wronskian
logarithmic derivative equals `υ₂` (over any characteristic-zero field). -/
theorem cdtOp2_eq_crumOp_of_wronskianLogDeriv [CharZero K] (p q₀ r₀ b₁ b₂ υ₁ υ₂ u₂ : RatFunc K)
    (hυ₂ : crumWronskianLogDeriv ![υ₁, u₂] 2 (by omega) = υ₂) :
    cdtOp2 p q₀ r₀ b₁ b₂ υ₂ = crumOp p q₀ r₀ ![b₁, b₂] ![υ₁, u₂] 2 := by
  have hσ : crumGaugeSum ![b₁, b₂] 2 (by omega) =
      RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂ := by
    simp [crumGaugeSum_def, Fin.sum_univ_two, Fin.castLE]
  rw [cdtOp2_def, crumOp_def, secondOrderOp_eq_iff]
  refine ⟨rfl, by simp [crumFirstCoeff_def, hσ], by simp [crumZeroCoeff_def, hσ, hυ₂]⟩

/-- `cdtIntertwiner1` matches `crumIntertwiner ![b₁, b₂] ![υ₁, u₂] 0`. -/
theorem cdtIntertwiner1_eq_crumIntertwiner (b₁ b₂ υ₁ u₂ : RatFunc K) :
    cdtIntertwiner1 b₁ υ₁ = crumIntertwiner ![b₁, b₂] ![υ₁, u₂] 0 := by
  simp [cdtIntertwiner1_def, crumIntertwiner_def, crumIntertwinerWeight_def]

/-- `cdtIntertwiner2` matches `crumIntertwiner ![b₁, b₂] ![υ₁, u₂] 1` whenever the 2nd Wronskian
logarithmic derivative equals `υ₂`. -/
theorem cdtIntertwiner2_eq_crumIntertwiner_of_wronskianLogDeriv
    (b₁ b₂ υ₁ υ₂ u₂ : RatFunc K) (hυ₂ : crumWronskianLogDeriv ![υ₁, u₂] 2 (by omega) = υ₂) :
    cdtIntertwiner2 b₁ b₂ υ₁ υ₂ = crumIntertwiner ![b₁, b₂] ![υ₁, u₂] 1 := by
  simp [cdtIntertwiner2_def, crumIntertwiner_def, crumIntertwinerWeight_def, crumGaugeSum_def,
    crumWronskianLogDeriv_one, Fin.castLE, hυ₂]

private lemma unit_darboux_step_factorization {p q r w : RatFunc K} {lam : K} (hp : p ≠ 0)
    (hric : p * (RatFunc.deriv w + w ^ 2) + q * w + r = RatFunc.C lam) :
    secondOrderOp p q r = darbouxPartnerOp p q 1 w * firstOrderOp 1 w + DiffOp.C (RatFunc.C lam) ∧
    secondOrderOp p (q + RatFunc.deriv p)
        (r + RatFunc.deriv q + w * RatFunc.deriv p + 2 * RatFunc.deriv w * p) =
      firstOrderOp 1 w * darbouxPartnerOp p q 1 w + DiffOp.C (RatFunc.C lam) := by
  have hsub := DiffOp.secondOrderOp_sub_darbouxPartnerOp_mul_firstOrderOp (q₀ := q) (r₀ := r)
    (w := w) hp one_ne_zero
  rw [hric] at hsub
  refine ⟨eq_add_of_sub_eq (by rw [← hsub]; noncomm_ring), ?_⟩
  have hB : darbouxPartnerOp p q 1 w = DiffOp.C p * DiffOp.D + DiffOp.C (p * w + q) := by
    rw [darbouxPartnerOp_def, firstOrderOp_def, div_one, RatFunc.deriv_one, zero_div, add_zero,
      mul_sub, ← DiffOp.C_mul, show p * (-w - q / p) = -(p * w + q) by field_simp; ring,
      DiffOp.C_neg, sub_neg_eq_add]
  have hA : firstOrderOp 1 w = DiffOp.D - DiffOp.C w := by
    rw [firstOrderOp_def, DiffOp.C_one, one_mul]
  rw [hA, hB, secondOrderOp_def, sub_mul, mul_add, mul_add, ← mul_assoc DiffOp.D, DiffOp.D_mul_C p,
    DiffOp.D_mul_C (p * w + q), ← mul_assoc (DiffOp.C w), ← DiffOp.C_mul w p,
    ← DiffOp.C_mul w (p * w + q), ← hric,
    show DiffOp.C (q + RatFunc.deriv p) =
        DiffOp.C (RatFunc.deriv p) + DiffOp.C (p * w + q) - DiffOp.C (w * p) by
      rw [← DiffOp.C_add, ← DiffOp.C_sub]; congr 1; ring,
    show DiffOp.C (r + RatFunc.deriv q + w * RatFunc.deriv p + 2 * RatFunc.deriv w * p) =
        DiffOp.C (RatFunc.deriv (p * w + q)) - DiffOp.C (w * (p * w + q)) +
          DiffOp.C (p * (RatFunc.deriv w + w ^ 2) + q * w + r) by
      rw [← DiffOp.C_sub, ← DiffOp.C_add, RatFunc.deriv_add, RatFunc.deriv_mul]; congr 1; ring, sq]
  noncomm_ring

private lemma gauge_conj_secondOrderOp {p q r s : RatFunc K} (hs : s ≠ 0) :
    DiffOp.C s * secondOrderOp p q r * DiffOp.C s⁻¹ =
      secondOrderOp p (q - 2 * p * (RatFunc.deriv s / s)) (r - (RatFunc.deriv s / s) * q +
        ((RatFunc.deriv s / s) ^ 2 - RatFunc.deriv (RatFunc.deriv s / s)) * p) := by
  set σ : RatFunc K := RatFunc.deriv s / s
  have hCcomm : ∀ f g : RatFunc K, DiffOp.C f * DiffOp.C g = DiffOp.C g * DiffOp.C f :=
    fun f g ↦ by rw [← DiffOp.C_mul, ← DiffOp.C_mul, mul_comm]
  have hconj2 : DiffOp.C s * (DiffOp.C p * DiffOp.D ^ 2) * DiffOp.C s⁻¹ =
      DiffOp.C p * (DiffOp.D ^ 2 - DiffOp.C (2 * σ) * DiffOp.D +
        DiffOp.C (σ ^ 2 - RatFunc.deriv σ)) := by
    rw [← mul_assoc (DiffOp.C s), hCcomm s p, mul_assoc (DiffOp.C p), mul_assoc (DiffOp.C p),
      DiffOp.C_mul_D_sq_mul_C_inv hs]
  have hconj1 : DiffOp.C s * (DiffOp.C q * DiffOp.D) * DiffOp.C s⁻¹ =
      DiffOp.C q * (DiffOp.D - DiffOp.C σ) := by
    rw [← mul_assoc (DiffOp.C s), hCcomm s q, mul_assoc (DiffOp.C q), mul_assoc (DiffOp.C q),
      DiffOp.C_mul_D_mul_C_inv hs]
  have hconj0 : DiffOp.C s * DiffOp.C r * DiffOp.C s⁻¹ = DiffOp.C r := by
    rw [hCcomm s r, mul_assoc, ← DiffOp.C_mul, mul_inv_cancel₀ hs, DiffOp.C_one, mul_one]
  rw [secondOrderOp_def, secondOrderOp_def, mul_add, mul_add, add_mul, add_mul,
    hconj2, hconj1, hconj0,
    show DiffOp.C (q - 2 * p * σ) = DiffOp.C q - DiffOp.C p * DiffOp.C (2 * σ) by
      rw [← DiffOp.C_mul, ← DiffOp.C_sub]; congr 1; ring,
    show DiffOp.C (r - σ * q + (σ ^ 2 - RatFunc.deriv σ) * p) =
        DiffOp.C r - DiffOp.C q * DiffOp.C σ + DiffOp.C p * DiffOp.C (σ ^ 2 - RatFunc.deriv σ) by
      rw [← DiffOp.C_mul, ← DiffOp.C_mul, ← DiffOp.C_sub, ← DiffOp.C_add]; congr 1; ring]
  noncomm_ring

private lemma cdtOp1_eq_gauge_conj (p q₀ r₀ : RatFunc K) {b₁ : RatFunc K} (hb₁ : b₁ ≠ 0)
    (υ₁ : RatFunc K) :
    cdtOp1 p q₀ r₀ b₁ υ₁ = DiffOp.C b₁ * cdtOp1 p q₀ r₀ 1 υ₁ * DiffOp.C b₁⁻¹ := by
  rw [cdtOp1_def, cdtOp1_def, gauge_conj_secondOrderOp hb₁, secondOrderOp_eq_iff]
  refine ⟨rfl, by simp, by simp; ring⟩

private lemma cdtOp2_eq_gauge_conj (p q₀ r₀ : RatFunc K) {b₁ b₂ : RatFunc K} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (υ₂ : RatFunc K) :
    cdtOp2 p q₀ r₀ b₁ b₂ υ₂ =
      DiffOp.C (b₁ * b₂) * cdtOp2 p q₀ r₀ 1 1 υ₂ * DiffOp.C (b₁ * b₂)⁻¹ := by
  have hσ : RatFunc.deriv (b₁ * b₂) / (b₁ * b₂) =
      RatFunc.deriv b₁ / b₁ + RatFunc.deriv b₂ / b₂ := by rw [RatFunc.deriv_mul]; field_simp
  rw [cdtOp2_def, cdtOp2_def, gauge_conj_secondOrderOp (mul_ne_zero hb₁ hb₂), hσ,
    secondOrderOp_eq_iff]
  refine ⟨rfl, by simp, by simp; ring⟩

private lemma cdtIntertwiner2_eq_gauge_conj {b₁ : RatFunc K} (hb₁ : b₁ ≠ 0) (b₂ υ₁ υ₂ : RatFunc K) :
    cdtIntertwiner2 b₁ b₂ υ₁ υ₂ =
      DiffOp.C (b₁ * b₂) * firstOrderOp 1 (υ₂ - υ₁) * DiffOp.C b₁⁻¹ := by
  have hC_conj : DiffOp.C b₁ * DiffOp.C (υ₂ - υ₁) * DiffOp.C b₁⁻¹ = DiffOp.C (υ₂ - υ₁) := by
    rw [← DiffOp.C_mul, mul_comm b₁ _, DiffOp.C_mul, mul_assoc, ← DiffOp.C_mul,
      mul_inv_cancel₀ hb₁, DiffOp.C_one, mul_one]
  have hmid : DiffOp.C b₁ * (DiffOp.D - DiffOp.C (υ₂ - υ₁)) * DiffOp.C b₁⁻¹ =
      DiffOp.D - DiffOp.C (RatFunc.deriv b₁ / b₁ + υ₂ - υ₁) := by
    rw [mul_sub, sub_mul, DiffOp.C_mul_D_mul_C_inv hb₁, hC_conj, add_sub_assoc, DiffOp.C_add]
    noncomm_ring
  rw [cdtIntertwiner2_def, firstOrderOp_def, firstOrderOp_def, DiffOp.C_one, one_mul,
    mul_comm b₁ b₂, DiffOp.C_mul, ← hmid]; noncomm_ring

/-- **Purely algebraic confluent Darboux transformation theorem** (valid over any field `K`):
if `υ₁` solves the Riccati equation for `(T₀, λ)` and `υ₂ - υ₁` solves the Riccati equation for
the unit-gauge first step `(T̃₁, λ)`, then `T₀ → T₁ → T₂` with intertwiners `A₁, A₂` is a
confluent Darboux transformation at eigenvalue `λ` for any nonzero rational gauges `b₁, b₂`. -/
theorem isConfluentDarbouxWith_cdtOp {p q₀ r₀ b₁ b₂ υ₁ υ₂ : RatFunc K} {lam : K}
    (hp : p ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hric₁ : p * (RatFunc.deriv υ₁ + υ₁ ^ 2) + q₀ * υ₁ + r₀ = RatFunc.C lam)
    (hric₂ : p * (RatFunc.deriv (υ₂ - υ₁) + (υ₂ - υ₁) ^ 2) +
        (q₀ + RatFunc.deriv p) * (υ₂ - υ₁) +
        (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p) =
      RatFunc.C lam) :
    DiffOp.IsConfluentDarbouxWith (secondOrderOp p q₀ r₀) (cdtOp1 p q₀ r₀ b₁ υ₁)
      (cdtOp2 p q₀ r₀ b₁ b₂ υ₂) (cdtIntertwiner1 b₁ υ₁) (cdtIntertwiner2 b₁ b₂ υ₁ υ₂) lam := by
  have htT₁_eq : cdtOp1 p q₀ r₀ 1 υ₁ = secondOrderOp p (q₀ + RatFunc.deriv p)
      (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p) := by
    simp [cdtOp1_def]
  have htT₂_eq : cdtOp2 p q₀ r₀ 1 1 υ₂ = secondOrderOp p ((q₀ + RatFunc.deriv p) + RatFunc.deriv p)
      ((r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p) +
        RatFunc.deriv (q₀ + RatFunc.deriv p) + (υ₂ - υ₁) * RatFunc.deriv p +
        2 * RatFunc.deriv (υ₂ - υ₁) * p) := by
    rw [cdtOp2_def, secondOrderOp_eq_iff]
    refine ⟨rfl, by simp; ring, by simp [RatFunc.deriv_add, RatFunc.deriv_sub]; ring⟩
  obtain ⟨h0_u, h1a_u⟩ := unit_darboux_step_factorization hp hric₁
  obtain ⟨h1b_u, h2_u⟩ := unit_darboux_step_factorization hp hric₂
  rw [← htT₁_eq] at h1a_u h1b_u; rw [← htT₂_eq] at h2_u
  have hs₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hC_inv : ∀ {s : RatFunc K}, s ≠ 0 → DiffOp.C s * DiffOp.C s⁻¹ = 1 ∧
      DiffOp.C s⁻¹ * DiffOp.C s = 1 := fun {s} hs ↦
    ⟨by rw [← DiffOp.C_mul, mul_inv_cancel₀ hs, DiffOp.C_one],
     by rw [← DiffOp.C_mul, inv_mul_cancel₀ hs, DiffOp.C_one]⟩
  have hC_conj_lam : ∀ {s : RatFunc K}, s ≠ 0 →
      DiffOp.C s * DiffOp.C (RatFunc.C lam) * DiffOp.C s⁻¹ = DiffOp.C (RatFunc.C lam) := fun hs ↦ by
    rw [mul_assoc, DiffOp.C_ratFuncC_comm lam (DiffOp.C _), ← mul_assoc, (hC_inv hs).1, one_mul]
  have hC_ord : ∀ {s : RatFunc K}, s ≠ 0 → (DiffOp.C s).IsOrder 0 := fun hs ↦
    ⟨by simpa using hs, DiffOp.natDegree_C _⟩
  have hA₁_eq : cdtIntertwiner1 b₁ υ₁ = DiffOp.C b₁ * firstOrderOp 1 υ₁ := by
    rw [cdtIntertwiner1_def, firstOrderOp_def, firstOrderOp_def, DiffOp.C_one, one_mul]
  have hA₂_eq := cdtIntertwiner2_eq_gauge_conj hb₁ b₂ υ₁ υ₂
  have hT₁_eq := cdtOp1_eq_gauge_conj p q₀ r₀ hb₁ υ₁
  have hT₂_eq := cdtOp2_eq_gauge_conj p q₀ r₀ hb₁ hb₂ υ₂
  have htB_ord : ∀ q w : RatFunc K, (darbouxPartnerOp p q 1 w).IsOrder 1 := fun q w ↦ by
    rw [darbouxPartnerOp_def, isOrder_firstOrderOp_iff]; exact div_ne_zero hp one_ne_zero
  rw [DiffOp.isConfluentDarbouxWith_iff]
  refine ⟨isOrder_secondOrderOp_iff.mpr hp,
    by rw [cdtOp1_def, isOrder_secondOrderOp_iff]; exact hp,
    by rw [cdtOp2_def, isOrder_secondOrderOp_iff]; exact hp,
    by rw [cdtIntertwiner1_def, isOrder_firstOrderOp_iff]; exact hb₁,
    by rw [cdtIntertwiner2_def, isOrder_firstOrderOp_iff]; exact hb₂,
    darbouxPartnerOp p q₀ 1 υ₁ * DiffOp.C b₁⁻¹,
    DiffOp.C b₁ * darbouxPartnerOp p (q₀ + RatFunc.deriv p) 1 (υ₂ - υ₁) * DiffOp.C (b₁ * b₂)⁻¹,
    (htB_ord q₀ υ₁).mul (hC_ord (inv_ne_zero hb₁)),
    by simpa only [zero_add, add_zero] using
      ((hC_ord hb₁).mul (htB_ord _ _)).mul (hC_ord (inv_ne_zero hs₂)), ?_, ?_, ?_, ?_⟩
  · calc secondOrderOp p q₀ r₀ = darbouxPartnerOp p q₀ 1 υ₁ * (DiffOp.C b₁⁻¹ * DiffOp.C b₁) *
          firstOrderOp 1 υ₁ + DiffOp.C (RatFunc.C lam) := by
          rw [(hC_inv hb₁).2, mul_one]; exact h0_u
      _ = _ := by rw [hA₁_eq]; noncomm_ring
  · calc cdtOp1 p q₀ r₀ b₁ υ₁ = DiffOp.C b₁ * (firstOrderOp 1 υ₁ * darbouxPartnerOp p q₀ 1 υ₁) *
          DiffOp.C b₁⁻¹ + DiffOp.C b₁ * DiffOp.C (RatFunc.C lam) * DiffOp.C b₁⁻¹ := by
          rw [hT₁_eq, h1a_u, mul_add, add_mul]
      _ = _ := by rw [hC_conj_lam hb₁, hA₁_eq]; noncomm_ring
  · calc cdtOp1 p q₀ r₀ b₁ υ₁ =
          DiffOp.C b₁ * (darbouxPartnerOp p (q₀ + RatFunc.deriv p) 1 (υ₂ - υ₁) *
          firstOrderOp 1 (υ₂ - υ₁)) * DiffOp.C b₁⁻¹ +
          DiffOp.C b₁ * DiffOp.C (RatFunc.C lam) * DiffOp.C b₁⁻¹ := by
          rw [hT₁_eq, h1b_u, mul_add, add_mul]
      _ = DiffOp.C b₁ * darbouxPartnerOp p (q₀ + RatFunc.deriv p) 1 (υ₂ - υ₁) *
          (DiffOp.C (b₁ * b₂)⁻¹ * DiffOp.C (b₁ * b₂)) * firstOrderOp 1 (υ₂ - υ₁) * DiffOp.C b₁⁻¹ +
          DiffOp.C (RatFunc.C lam) := by rw [hC_conj_lam hb₁, (hC_inv hs₂).2, mul_one]; noncomm_ring
      _ = _ := by rw [hA₂_eq]; noncomm_ring
  · calc cdtOp2 p q₀ r₀ b₁ b₂ υ₂ = DiffOp.C (b₁ * b₂) * (firstOrderOp 1 (υ₂ - υ₁) *
          darbouxPartnerOp p (q₀ + RatFunc.deriv p) 1 (υ₂ - υ₁)) * DiffOp.C (b₁ * b₂)⁻¹ +
          DiffOp.C (b₁ * b₂) * DiffOp.C (RatFunc.C lam) * DiffOp.C (b₁ * b₂)⁻¹ := by
          rw [hT₂_eq, h2_u, mul_add, add_mul]
      _ = DiffOp.C (b₁ * b₂) * firstOrderOp 1 (υ₂ - υ₁) * (DiffOp.C b₁⁻¹ * DiffOp.C b₁) *
          darbouxPartnerOp p (q₀ + RatFunc.deriv p) 1 (υ₂ - υ₁) * DiffOp.C (b₁ * b₂)⁻¹ +
          DiffOp.C (RatFunc.C lam) := by rw [hC_conj_lam hs₂, (hC_inv hb₁).2, mul_one]; noncomm_ring
      _ = _ := by rw [hA₂_eq]; noncomm_ring

end AlgebraicCDT

section PropCDT

private lemma riccati_of_quasiRational_eigenfunction {a b lam : ℝ} {p q r : RatFunc ℝ}
    {ψ : ℝ → ℝ} (hqr : IsQuasiRationalOn a b ψ)
    (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
    (hq_reg : ∀ x ∈ Set.Ioo a b, q.denom.eval x ≠ 0)
    (hr_reg : ∀ x ∈ Set.Ioo a b, r.denom.eval x ≠ 0)
    (heig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q r).evalAnalytic ψ x = lam * ψ x) :
    let u := quasiRationalLogDeriv a b ψ
    p * (RatFunc.deriv u + u ^ 2) + q * u + r = RatFunc.C lam := by
  intro u
  refine eq_of_evalReal_eqOn_Ioo hqr.1 fun x hx _ _ ↦ ?_
  obtain ⟨hu_den, _⟩ := quasiRationalLogDeriv_spec hqr x hx
  have hψ_cd := (hqr.2.1 x hx).1; have hψ_nz := (hqr.2.1 x hx).2
  have hev : ∀ᶠ t in 𝓝 x, _root_.deriv ψ t / ψ t = evalReal u t :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (quasiRationalLogDeriv_spec hqr t ht).2
  have hd1 := iterate_deriv_eq_bellDiffPoly_mul 1 (hψ_cd.of_le (by simp)) hψ_nz hu_den hev
  have hd2 := iterate_deriv_eq_bellDiffPoly_mul 2 (hψ_cd.of_le (by simp)) hψ_nz hu_den hev
  simp only [bellDiffPoly_one, bellDiffPoly_two] at hd1 hd2
  have hww' := denom_add_eval_ne_zero (denom_deriv_eval_ne_zero hu_den)
    (denom_pow_eval_ne_zero hu_den 2)
  rw [evalReal_add (denom_add_eval_ne_zero (denom_mul_eval_ne_zero (hp_reg x hx) hww')
      (denom_mul_eval_ne_zero (hq_reg x hx) hu_den)) (hr_reg x hx),
    evalReal_add (denom_mul_eval_ne_zero (hp_reg x hx) hww')
      (denom_mul_eval_ne_zero (hq_reg x hx) hu_den),
    evalReal_mul (hp_reg x hx) hww', evalReal_mul (hq_reg x hx) hu_den, evalReal_C]
  have heig_x := heig x hx
  rw [DiffOp.evalAnalytic_secondOrderOp] at heig_x
  change evalReal p x * _root_.deriv^[2] ψ x + evalReal q x * _root_.deriv^[1] ψ x +
    evalReal r x * ψ x = lam * ψ x at heig_x
  rw [hd1, hd2] at heig_x
  exact mul_right_cancel₀ hψ_nz (by linear_combination heig_x)

section QuasiRationalCDT

variable {a b z₀ z₁ c : ℝ} {p q₀ : RatFunc ℝ} {φ : ℝ → ℝ}
  (hz₀ : z₀ ∈ Set.Ioo a b) (hz₁ : z₁ ∈ Set.Ioo a b)
  (hp_reg : ∀ x ∈ Set.Ioo a b, p.denom.eval x ≠ 0)
  (hp_nz : ∀ x ∈ Set.Ioo a b, evalReal p x ≠ 0)
  (hq_reg : ∀ x ∈ Set.Ioo a b, q₀.denom.eval x ≠ 0)
  (hφ_qr : IsQuasiRationalOn a b φ) (hρ_qr : IsQuasiRationalOn a b (cdtRho p q₀ z₀ φ c z₁))
include hz₀ hz₁ hp_reg hp_nz hq_reg hφ_qr hρ_qr

/-- When `ρ` is quasi-rational on `(a, b)`, `Wr[φ, φ^(1)] = ρ μ` is quasi-rational on `(a, b)`. -/
theorem isQuasiRationalOn_analyticWronskian_phi_cdtPhiGen :
    IsQuasiRationalOn a b (ODE.analyticWronskian ![φ, cdtPhiGen p q₀ z₀ φ c z₁]) :=
  (hρ_qr.mul (isQuasiRationalOn_cdtMu hz₀ hp_reg hp_nz hq_reg)).congr fun x hx ↦
    (analyticWronskian_phi_cdtPhiGen hz₀ hz₁ hp_reg hp_nz hq_reg
      (fun u hu ↦ (hφ_qr.2.1 u hu).1.continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ_qr.2.1 u hu).2) hx ((hφ_qr.2.1 x hx).1.differentiableAt (by simp))).symm

/-- The rational logarithmic derivative `υ₂ = (log (ρ μ))'` of `Wr[φ, φ^(1)] = ρ μ` equals
`(ρ' / ρ) - (q₀ / p)`. -/
theorem quasiRationalLogDeriv_analyticWronskian_phi_cdtPhiGen :
    quasiRationalLogDeriv a b (ODE.analyticWronskian ![φ, cdtPhiGen p q₀ z₀ φ c z₁]) =
      quasiRationalLogDeriv a b (cdtRho p q₀ z₀ φ c z₁) - q₀ / p := by
  have hμ_qr := isQuasiRationalOn_cdtMu hz₀ hp_reg hp_nz hq_reg
  have hcongr : ∀ x ∈ Set.Ioo a b,
      cdtRho p q₀ z₀ φ c z₁ x * cdtMu p q₀ z₀ x =
        ODE.analyticWronskian ![φ, cdtPhiGen p q₀ z₀ φ c z₁] x := fun x hx ↦
    (analyticWronskian_phi_cdtPhiGen hz₀ hz₁ hp_reg hp_nz hq_reg
      (fun u hu ↦ (hφ_qr.2.1 u hu).1.continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ_qr.2.1 u hu).2) hx ((hφ_qr.2.1 x hx).1.differentiableAt (by simp))).symm
  rw [quasiRationalLogDeriv_congr (hρ_qr.mul hμ_qr) hcongr,
    quasiRationalLogDeriv_mul hρ_qr hμ_qr, quasiRationalLogDeriv_cdtMu hz₀ hp_reg hp_nz hq_reg,
    sub_eq_add_neg]

/-- **Witnessed confluent Darboux transformation from a quasi-rational `ρ`**: given a second-order
rational operator `T₀ = p D² + q₀ D + r₀`, a quasi-rational eigenfunction `φ` with eigenvalue
`lam` and log-derivative `υ₁`, nonzero rational gauges `b₁, b₂`, and quasi-rational `ρ` on
`(a, b)`, the operators `cdtOp1`, `cdtOp2` and intertwiners `cdtIntertwiner1`, `cdtIntertwiner2`
with `υ₂ = (log (ρ μ))' = (ρ'/ρ) - q₀/p` form a confluent Darboux transformation at eigenvalue
`lam`. -/
theorem isConfluentDarbouxWith_of_quasiRational_rho {lam : ℝ} {r₀ b₁ b₂ : RatFunc ℝ}
    (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x) :
    let υ₁ := quasiRationalLogDeriv a b φ
    let υ₂ := quasiRationalLogDeriv a b (cdtRho p q₀ z₀ φ c z₁) - q₀ / p
    DiffOp.IsConfluentDarbouxWith (secondOrderOp p q₀ r₀)
      (cdtOp1 p q₀ r₀ b₁ υ₁) (cdtOp2 p q₀ r₀ b₁ b₂ υ₂)
      (cdtIntertwiner1 b₁ υ₁) (cdtIntertwiner2 b₁ b₂ υ₁ υ₂) lam := by
  intro υ₁ υ₂
  have hp : p ≠ 0 := fun h0 ↦ hp_nz z₀ hz₀ (by simp [h0])
  have hric₁ := riccati_of_quasiRational_eigenfunction hφ_qr hp_reg hq_reg hr_reg hφ_eig
  set tT₁ := cdtOp1 p q₀ r₀ 1 υ₁; set tA₁ := firstOrderOp (1 : RatFunc ℝ) υ₁
  have htT₁_eq : tT₁ = secondOrderOp p (q₀ + RatFunc.deriv p)
      (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p) := by
    simp [tT₁, cdtOp1_def]
  have hint₁ : tA₁ * secondOrderOp p q₀ r₀ = tT₁ * tA₁ := by
    obtain ⟨h0, h1⟩ := unit_darboux_step_factorization hp hric₁
    rw [htT₁_eq, h0, h1, mul_add, add_mul, mul_assoc, DiffOp.C_ratFuncC_comm]
  have hq₁_reg : ∀ x ∈ Set.Ioo a b, (q₀ + RatFunc.deriv p).denom.eval x ≠ 0 := fun x hx ↦
    denom_add_eval_ne_zero (hq_reg x hx) (denom_deriv_eval_ne_zero (hp_reg x hx))
  have hr₁_reg : ∀ x ∈ Set.Ioo a b,
      (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p).denom.eval x ≠ 0 :=
    fun x hx ↦ by
      have hυ₁_den := (quasiRationalLogDeriv_spec hφ_qr x hx).1
      have htwo : (2 : RatFunc ℝ).denom.eval x ≠ 0 := by
        rw [show (2 : RatFunc ℝ) = RatFunc.C 2 from (map_ofNat RatFunc.C 2).symm]
        exact denom_C_eval_ne_zero 2 x
      exact denom_add_eval_ne_zero (denom_add_eval_ne_zero
          (denom_add_eval_ne_zero (hr_reg x hx) (denom_deriv_eval_ne_zero (hq_reg x hx)))
          (denom_mul_eval_ne_zero hυ₁_den (denom_deriv_eval_ne_zero (hp_reg x hx))))
        (denom_mul_eval_ne_zero
          (denom_mul_eval_ne_zero htwo (denom_deriv_eval_ne_zero hυ₁_den)) (hp_reg x hx))
  have htT₁_reg : ∀ x ∈ Set.Ioo a b, tT₁.IsRegularAt x := fun x hx ↦
    htT₁_eq ▸ DiffOp.isRegularAt_secondOrderOp (hp_reg x hx) (hq₁_reg x hx) (hr₁_reg x hx)
  set ψ₂ : ℝ → ℝ := tA₁.evalAnalytic (cdtPhiGen p q₀ z₀ φ c z₁)
  have hμ_qr := isQuasiRationalOn_cdtMu hz₀ hp_reg hp_nz hq_reg
  have hφ_cont : ContinuousOn φ (Set.Ioo a b) := fun u hu ↦
    (hφ_qr.2.1 u hu).1.continuousAt.continuousWithinAt
  have hψ₂_eq : ∀ x ∈ Set.Ioo a b,
      cdtRho p q₀ z₀ φ c z₁ x * cdtMu p q₀ z₀ x / φ x = ψ₂ x := fun x hx ↦ by
    have h1 := evalAnalytic_firstOrderOp_cdtPhiGen (c := c) (b₁ := 1) (u₁ := υ₁)
      hz₀ hz₁ hp_reg hp_nz hq_reg hφ_cont (fun u hu ↦ (hφ_qr.2.1 u hu).2) hx
      ((hφ_qr.2.1 x hx).1.differentiableAt (by simp)) (by simp)
      (quasiRationalLogDeriv_spec hφ_qr x hx).1 (quasiRationalLogDeriv_spec hφ_qr x hx).2
    simpa [ψ₂, tA₁] using h1.symm
  have hψ₂_qr : IsQuasiRationalOn a b ψ₂ := ((hρ_qr.mul hμ_qr).div hφ_qr).congr hψ₂_eq
  have hψ₂_u : quasiRationalLogDeriv a b ψ₂ = υ₂ - υ₁ := by
    rw [quasiRationalLogDeriv_congr ((hρ_qr.mul hμ_qr).div hφ_qr) hψ₂_eq,
      quasiRationalLogDeriv_div (hρ_qr.mul hμ_qr) hφ_qr,
      quasiRationalLogDeriv_mul hρ_qr hμ_qr, quasiRationalLogDeriv_cdtMu hz₀ hp_reg hp_nz hq_reg]
    simp only [υ₁, υ₂, sub_eq_add_neg]
  have hψ₂_eig : ∀ x ∈ Set.Ioo a b,
      (secondOrderOp p (q₀ + RatFunc.deriv p)
        (r₀ + RatFunc.deriv q₀ + υ₁ * RatFunc.deriv p + 2 * RatFunc.deriv υ₁ * p)).evalAnalytic
          ψ₂ x = lam * ψ₂ x := fun x hx ↦ by
    have h0 := evalAnalytic_T1_psi2 (c := c) (b₁ := 1) (u₁ := υ₁) (T₁ := tT₁)
      hz₀ hp_reg hp_nz hq_reg (fun t ht ↦ (hφ_qr.2.1 t ht).1) (fun t ht ↦ (hφ_qr.2.1 t ht).2)
      hz₁ hr_reg (fun _ _ ↦ by simp)
      (fun t ht ↦ (quasiRationalLogDeriv_spec hφ_qr t ht).1) htT₁_reg hint₁
      (fun t ht ↦ (quasiRationalLogDeriv_spec hφ_qr t ht).2) hφ_eig hx
    rwa [DiffOp.evalAnalytic_sub_C_ratFuncC (htT₁_reg x hx), sub_eq_zero, htT₁_eq] at h0
  have hric₂ := riccati_of_quasiRational_eigenfunction hψ₂_qr hp_reg hq₁_reg hr₁_reg hψ₂_eig
  rw [hψ₂_u] at hric₂
  exact isConfluentDarbouxWith_cdtOp hp hb₁ hb₂ hric₁ hric₂

/-- **Confluent Darboux transformation existence theorem**: under the hypotheses of
`isConfluentDarbouxWith_of_quasiRational_rho`, `T₀` and `T₂` are connected by a confluent Darboux
transformation. -/
theorem isConfluentDarboux_of_quasiRational_rho {lam : ℝ} {r₀ b₁ b₂ : RatFunc ℝ}
    (hr_reg : ∀ x ∈ Set.Ioo a b, r₀.denom.eval x ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hφ_eig : ∀ x ∈ Set.Ioo a b, (secondOrderOp p q₀ r₀).evalAnalytic φ x = lam * φ x) :
    DiffOp.IsConfluentDarboux (secondOrderOp p q₀ r₀)
      (cdtOp2 p q₀ r₀ b₁ b₂ (quasiRationalLogDeriv a b (cdtRho p q₀ z₀ φ c z₁) - q₀ / p)) :=
  ⟨_, _, _, lam, isConfluentDarbouxWith_of_quasiRational_rho hz₀ hz₁ hp_reg hp_nz hq_reg
    hφ_qr hρ_qr hr_reg hb₁ hb₂ hφ_eig⟩

end QuasiRationalCDT

end PropCDT

/-! ### 5. Non-Vacuous Legendre 1-Parameter Confluent Darboux Witness -/

section LegendreWitness

/-- Concrete non-vacuous witness of the confluent Darboux construction: for the classical Legendre
operator `T₀ = (1 - X²) D² - 2 X D`, seed eigenfunction `φ = 1` at `λ = 0`, unit gauges
`b₁ = b₂ = 1`, base points `z₀ = z₁ = 0 ∈ (-1, 1)`, and any real deformation parameter `c ≥ 1`,
we have `μ(z) = (1 - z²)⁻¹`, `ρ(z) = c + z` (quasi-rational on `(-1, 1)`), and
`T₀ → T₁ → T₂` is a nontrivial confluent Darboux transformation with `T₂ ≠ T₀`. -/
theorem legendreConfluentDarboux_witness (c : ℝ) (hc : 1 ≤ c) :
    let p : RatFunc ℝ := 1 - RatFunc.X ^ 2
    let q₀ : RatFunc ℝ := -2 * RatFunc.X
    let r₀ : RatFunc ℝ := 0
    let φ : ℝ → ℝ := fun _ ↦ 1
    let T₀ := secondOrderOp p q₀ r₀
    let υ₂ : RatFunc ℝ := 1 / (RatFunc.C c + RatFunc.X) + 2 * RatFunc.X / (1 - RatFunc.X ^ 2)
    let T₁ := cdtOp1 p q₀ r₀ 1 0
    let T₂ := cdtOp2 p q₀ r₀ 1 1 υ₂
    let A₁ := cdtIntertwiner1 1 0
    let A₂ := cdtIntertwiner2 1 1 0 υ₂
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, cdtMu p q₀ 0 z = (1 - z ^ 2)⁻¹) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, cdtRho p q₀ 0 φ c 0 z = c + z) ∧
      DiffOp.IsConfluentDarbouxWith T₀ T₁ T₂ A₁ A₂ 0 ∧
      DiffOp.IsConfluentDarboux T₀ T₂ ∧ T₂ ≠ T₀ := by
  intro p q₀ r₀ φ T₀ υ₂ T₁ T₂ A₁ A₂
  have hreg : ∀ (f : ℝ[X]) (x : ℝ), (algebraMap ℝ[X] (RatFunc ℝ) f).denom.eval x ≠ 0 :=
    fun _ _ ↦ by rw [RatFunc.denom_algebraMap]; simp
  have hp_poly : p = algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ 2) := by
    simp only [p, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  have hq_poly : q₀ = algebraMap ℝ[X] (RatFunc ℝ) (-2 * Polynomial.X) := by
    simp only [q₀, map_mul, map_neg, map_ofNat, RatFunc.algebraMap_X]
  have hp_reg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, p.denom.eval x ≠ 0 := fun x _ ↦ hp_poly ▸ hreg _ x
  have hq_reg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, q₀.denom.eval x ≠ 0 := fun x _ ↦ hq_poly ▸ hreg _ x
  have hr_reg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, r₀.denom.eval x ≠ 0 := fun _ _ ↦ by simp [r₀]
  have hp_val : ∀ x : ℝ, evalReal p x = 1 - x ^ 2 := fun x ↦ by
    rw [hp_poly, evalReal_algebraMap]; simp
  have hq_val : ∀ x : ℝ, evalReal q₀ x = -2 * x := fun x ↦ by
    rw [hq_poly, evalReal_algebraMap]; simp
  have hp_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun _ hx ↦ by nlinarith [hx.1, hx.2]
  have hp_nz : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, evalReal p x ≠ 0 := fun x hx ↦ hp_val x ▸ (hp_pos x hx).ne'
  have hz0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hmu_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, cdtMu p q₀ 0 z = (1 - z ^ 2)⁻¹ := fun z hz ↦ by
    have hsub := Set.ordConnected_Ioo.uIcc_subset hz0 hz
    have hd_log : ∀ u ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun t ↦ Real.log (1 - t ^ 2)) (evalReal (q₀ / p) u) u := fun u hu ↦ by
      have huI := hsub hu
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
      rw [evalReal_div (hq_reg u huI) (hp_reg u huI) (hp_nz u huI), hq_val u, hp_val u]
      exact h1.log (hp_pos u huI).ne'
    have hcont : ContinuousOn (evalReal (q₀ / p)) (Set.uIcc (0 : ℝ) z) := fun u hu ↦
      (contDiffAt_evalReal (n := 0)
        (denom_div_eval_ne_zero (hq_reg u (hsub hu)) (hp_nz u (hsub hu))))
        |>.continuousAt.continuousWithinAt
    rw [cdtMu_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hcont.intervalIntegrable]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.log_one]
    rw [Real.exp_neg, Real.exp_log (hp_pos z hz)]
  have hrho_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, cdtRho p q₀ 0 φ c 0 z = c + z := fun z hz ↦ by
    have hsub := Set.ordConnected_Ioo.uIcc_subset hz0 hz
    rw [cdtRho_def, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
      have hsI := hsub hs; rw [hmu_eq s hsI, hp_val s, mul_inv_cancel₀ (hp_pos s hsI).ne']
      simp [φ], intervalIntegral.integral_const, smul_eq_mul]; ring
  have hφ_qr : IsQuasiRationalOn (-1 : ℝ) 1 φ :=
    ⟨by norm_num, fun _ _ ↦ ⟨contDiffAt_const, by simp [φ]⟩, ⟨0, fun _ _ ↦ by simp [φ]⟩⟩
  have hφ_u : quasiRationalLogDeriv (-1 : ℝ) 1 φ = 0 :=
    quasiRationalLogDeriv_eq_of_eqOn hφ_qr fun _ _ _ ↦ by simp [φ]
  have hφ_eig : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, T₀.evalAnalytic φ x = 0 * φ x := fun _ _ ↦ by
    simp [T₀, φ, r₀]
  have hcz_poly : RatFunc.C c + RatFunc.X =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c + Polynomial.X) := by simp
  have hcz_spec : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (1 / (RatFunc.C c + RatFunc.X)).denom.eval x ≠ 0 ∧
        _root_.deriv (fun t ↦ c + t) x / (c + x) = evalReal (1 / (RatFunc.C c + RatFunc.X)) x :=
    fun x hx ↦ by
      have hpos : c + x ≠ 0 := by linarith [hx.1, hc]
      have hval_cz : evalReal (RatFunc.C c + RatFunc.X) x = c + x := by
        rw [hcz_poly, evalReal_algebraMap]; simp
      refine ⟨denom_div_eval_ne_zero (f := 1) (by simp) (by rw [hval_cz]; exact hpos), ?_⟩
      have hd : HasDerivAt (fun t ↦ c + t) 1 x := by
        simpa using (hasDerivAt_const x c).fun_add (hasDerivAt_id x)
      rw [hd.deriv, evalReal_div (by simp) (hcz_poly ▸ hreg _ x) (by rw [hval_cz]; exact hpos),
        evalReal_one, hval_cz]
  have hcz_qr : IsQuasiRationalOn (-1 : ℝ) 1 (fun z ↦ c + z) :=
    ⟨by norm_num, fun _ hx ↦ ⟨contDiffAt_const.add contDiffAt_id, by linarith [hx.1, hc]⟩,
      ⟨1 / (RatFunc.C c + RatFunc.X), hcz_spec⟩⟩
  have hρ_qr := hcz_qr.congr fun z hz ↦ (hrho_eq z hz).symm
  have hρ_u : quasiRationalLogDeriv (-1 : ℝ) 1 (cdtRho p q₀ 0 φ c 0) =
      1 / (RatFunc.C c + RatFunc.X) := by
    rw [quasiRationalLogDeriv_congr hcz_qr fun z hz ↦ (hrho_eq z hz).symm]
    exact quasiRationalLogDeriv_eq_of_eqOn hcz_qr fun x hx _ ↦ (hcz_spec x hx).2
  have hυ₂_eq : quasiRationalLogDeriv (-1 : ℝ) 1 (cdtRho p q₀ 0 φ c 0) - q₀ / p = υ₂ := by
    rw [hρ_u]; simp only [υ₂, q₀, p]; ring
  have hcdt := isConfluentDarbouxWith_of_quasiRational_rho (b₁ := 1) (b₂ := 1)
    hz0 hz0 hp_reg hp_nz hq_reg hφ_qr hρ_qr hr_reg one_ne_zero one_ne_zero hφ_eig
  rw [hυ₂_eq, hφ_u] at hcdt
  have hne : T₂ ≠ T₀ := by
    intro heq
    have h1 := congrArg (fun L : DiffOp ℝ ↦ evalReal (L.coeff 1) 1) heq
    simp only [T₂, T₀, cdtOp2_def, coeff_secondOrderOp, RatFunc.deriv_one, zero_div, add_zero,
      mul_zero, sub_zero, OfNat.one_ne_ofNat, ↓reduceIte] at h1
    have hdp : RatFunc.deriv p = -2 * RatFunc.X := by
      rw [hp_poly, RatFunc.deriv_algebraMap, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_pow]; simp [map_ofNat]
    have hq_add : evalReal (q₀ + 2 * (-2 * RatFunc.X)) 1 = -6 := by
      have : q₀ + 2 * (-2 * RatFunc.X) = algebraMap ℝ[X] (RatFunc ℝ) (-6 * Polynomial.X) := by
        rw [hq_poly]; simp only [map_mul, map_neg, map_ofNat, RatFunc.algebraMap_X]; ring
      rw [this, evalReal_algebraMap]; norm_num
    rw [hdp, hq_add, hq_val 1] at h1; norm_num at h1
  exact ⟨hmu_eq, hrho_eq, hcdt, ⟨T₁, A₁, A₂, 0, hcdt⟩, hne⟩

end LegendreWitness

end Papers.arxiv_2110_04059
