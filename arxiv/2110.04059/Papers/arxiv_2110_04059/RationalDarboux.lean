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

public import Papers.arxiv_2110_04059.RationalDiffOp
public import PaperLib.Analysis.ODE.CrumDarboux

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational Darboux Transformations, Factorization Chains, and Crum Operators

This module formalizes the differential-algebraic theory of multi-step rational Darboux
transformations and factorization chains (`Section 2`, Definitions 2.1, 2.4; Propositions 2.2, 2.5;
Remarks 2.3, 2.6; and Lemmas 2.9–2.11 of `arxiv-xgegen.tex`),
together with the rational Bell–Wronskian infrastructure supporting the generalized Crum formula
in `Papers.arxiv_2110_04059.GeneralizedCrum`.

## Main declarations

- **Quasi-rational functions**: `IsQuasiRationalOn`, `quasiRationalLogDeriv`.
- **Darboux chains and factorization chains**:
  - `DiffOp.IsDarbouxChainWith`, `DiffOp.IsDarbouxChain`,
    `DiffOp.coeff_two_eq_of_isDarbouxChainWith`, `darbouxPartnerOp`,
    `DiffOp.riccati_eq_C_of_isDarbouxChainWith`,
    `DiffOp.evalAnalytic_exp_integral_of_isDarbouxChainWith`,
    `DiffOp.IsFactorizationChainWith`, `DiffOp.IsFactorizationChain`,
    `DiffOp.isDarbouxChain_iff_isFactorizationChain`,
    `DiffOp.IsDarbouxChain.reverse`.
- **Rational Wronskians, Crum operators, and gauge conjugation**:
  - `bellDiffPoly`, `wronskianRatMatrix`, `wronskianRatDet`,
    `crumWronskianLogDeriv`, `crumGaugeProduct`, `crumGaugeSum`,
    `crumFirstCoeff`, `crumZeroCoeff`, `crumIntertwinerWeight`,
    `crumUnitOp`, `crumUnitIntertwiner`, `crumOp`,
    `crumIntertwiner`, `DiffOp.descendingOpProd`,
    `crumOp_eq_gauge_conj`, `crumIntertwiner_eq_gauge_conj`,
    `iterate_deriv_eq_bellDiffPoly_mul`,
    `analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet`.

## Formalization Notes

None (in the two-line proof of Theorem 2.7 at line 824 of `arxiv-xgegen.tex`, the gauge
conjugation for $A_k$ uses $s_k \tilde{A}_k s_{k-1}^{-1} = A_k$ rather than
$s_k \tilde{A}_k s_k^{-1}$; this corrected identity is formalized in
`crumIntertwiner_eq_gauge_conj`).
-/

public section

open Filter Set
open scoped ContDiff Interval Matrix Polynomial Topology Papers.arxiv_2110_04059

namespace Papers.arxiv_2110_04059

/-- A real function `φ` is **quasi-rational on `(a, b)`** if `a < b`, `φ` is smooth (`C^∞`) and
nowhere zero on `(a, b)`, and its logarithmic derivative `φ' / φ` coincides on `(a, b)` with a
pole-free real rational function `u ∈ ℝ(X)`. -/
@[expose] def IsQuasiRationalOn (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x ∧ φ x ≠ 0) ∧
    ∃ u : RatFunc ℝ, ∀ x ∈ Set.Ioo a b,
      u.denom.eval x ≠ 0 ∧ deriv φ x / φ x = evalReal u x

theorem isQuasiRationalOn_def (a b : ℝ) (φ : ℝ → ℝ) :
    IsQuasiRationalOn a b φ =
      (a < b ∧ (∀ x ∈ Set.Ioo a b, ContDiffAt ℝ ∞ φ x ∧ φ x ≠ 0) ∧
        ∃ u : RatFunc ℝ, ∀ x ∈ Set.Ioo a b,
          u.denom.eval x ≠ 0 ∧ deriv φ x / φ x = evalReal u x) := by rfl

/-- The unique rational logarithmic derivative `u = φ' / φ ∈ ℝ(X)` of a quasi-rational function
`φ` on `(a, b)` (defaulting to `0` if `¬ IsQuasiRationalOn a b φ`). -/
noncomputable def quasiRationalLogDeriv (a b : ℝ) (φ : ℝ → ℝ) : RatFunc ℝ :=
  by classical exact if h : IsQuasiRationalOn a b φ then h.2.2.choose else 0

theorem quasiRationalLogDeriv_def (a b : ℝ) (φ : ℝ → ℝ) :
    quasiRationalLogDeriv a b φ =
      by classical exact if h : IsQuasiRationalOn a b φ then h.2.2.choose else 0 := by rfl

theorem quasiRationalLogDeriv_spec {a b : ℝ} {φ : ℝ → ℝ} (h : IsQuasiRationalOn a b φ) :
    ∀ x ∈ Set.Ioo a b, (quasiRationalLogDeriv a b φ).denom.eval x ≠ 0 ∧
      deriv φ x / φ x = evalReal (quasiRationalLogDeriv a b φ) x := by
  classical
  rw [quasiRationalLogDeriv_def]
  split_ifs
  exact h.2.2.choose_spec

theorem quasiRationalLogDeriv_eq_of_eqOn {a b : ℝ} {φ : ℝ → ℝ} (h : IsQuasiRationalOn a b φ)
    {u : RatFunc ℝ} (hu : ∀ x ∈ Set.Ioo a b,
      u.denom.eval x ≠ 0 → deriv φ x / φ x = evalReal u x) :
    quasiRationalLogDeriv a b φ = u := by
  refine eq_of_evalReal_eqOn_Ioo h.1 fun x hx _ hux ↦ ?_
  rw [← (quasiRationalLogDeriv_spec h x hx).2, hu x hx hux]

theorem IsQuasiRationalOn.mono {a b c d : ℝ} {φ : ℝ → ℝ}
    (h : IsQuasiRationalOn a b φ) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) :
    IsQuasiRationalOn c d φ :=
  ⟨hcd, fun x hx ↦ h.2.1 x (Set.Ioo_subset_Ioo hac hdb hx),
    ⟨quasiRationalLogDeriv a b φ,
      fun x hx ↦ quasiRationalLogDeriv_spec h x (Set.Ioo_subset_Ioo hac hdb hx)⟩⟩

theorem quasiRationalLogDeriv_mono {a b c d : ℝ} {φ : ℝ → ℝ}
    (h : IsQuasiRationalOn a b φ) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) :
    quasiRationalLogDeriv c d φ = quasiRationalLogDeriv a b φ :=
  quasiRationalLogDeriv_eq_of_eqOn (h.mono hcd hac hdb) fun x hx _ ↦
    (quasiRationalLogDeriv_spec h x (Set.Ioo_subset_Ioo hac hdb hx)).2

theorem IsQuasiRationalOn.evalReal {a b : ℝ} (hab : a < b) (f : RatFunc ℝ)
    (hden : ∀ x ∈ Set.Ioo a b, f.denom.eval x ≠ 0)
    (hnum : ∀ x ∈ Set.Ioo a b, f.num.eval x ≠ 0) :
    IsQuasiRationalOn a b (evalReal f) := by
  refine ⟨hab, fun x hx ↦ ⟨contDiffAt_evalReal (hden x hx), ?_⟩,
    ⟨RatFunc.deriv f / f, fun x hx ↦ ?_⟩⟩
  · simp only [evalReal_def, ne_eq, div_eq_zero_iff, hden x hx, or_false]
    exact hnum x hx
  · have hfx : Papers.arxiv_2110_04059.evalReal f x ≠ 0 := by
      simp only [evalReal_def, ne_eq, div_eq_zero_iff, hden x hx, or_false]
      exact hnum x hx
    refine ⟨denom_div_eval_ne_zero (denom_deriv_eval_ne_zero (hden x hx)) hfx, ?_⟩
    rw [deriv_evalReal (hden x hx), evalReal_div
      (denom_deriv_eval_ne_zero (hden x hx)) (hden x hx) hfx]

theorem IsQuasiRationalOn.mul {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsQuasiRationalOn a b φ) (hψ : IsQuasiRationalOn a b ψ) :
    IsQuasiRationalOn a b (fun x ↦ φ x * ψ x) := by
  refine ⟨hφ.1, fun x hx ↦ ⟨(hφ.2.1 x hx).1.mul (hψ.2.1 x hx).1,
    mul_ne_zero (hφ.2.1 x hx).2 (hψ.2.1 x hx).2⟩,
    ⟨quasiRationalLogDeriv a b φ + quasiRationalLogDeriv a b ψ, fun x hx ↦ ?_⟩⟩
  obtain ⟨h1d, h1eq⟩ := quasiRationalLogDeriv_spec hφ x hx
  obtain ⟨h2d, h2eq⟩ := quasiRationalLogDeriv_spec hψ x hx
  refine ⟨denom_add_eval_ne_zero h1d h2d, ?_⟩
  rw [evalReal_add h1d h2d, ← h1eq, ← h2eq]
  have hd1 := ((hφ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hψ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt
  rw [(hd1.fun_mul hd2).deriv]
  have hnz1 := (hφ.2.1 x hx).2
  have hnz2 := (hψ.2.1 x hx).2
  field_simp

theorem IsQuasiRationalOn.div {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsQuasiRationalOn a b φ) (hψ : IsQuasiRationalOn a b ψ) :
    IsQuasiRationalOn a b (fun x ↦ φ x / ψ x) := by
  refine ⟨hφ.1, fun x hx ↦ ⟨(hφ.2.1 x hx).1.div (hψ.2.1 x hx).1 (hψ.2.1 x hx).2,
    div_ne_zero (hφ.2.1 x hx).2 (hψ.2.1 x hx).2⟩,
    ⟨quasiRationalLogDeriv a b φ - quasiRationalLogDeriv a b ψ, fun x hx ↦ ?_⟩⟩
  obtain ⟨h1d, h1eq⟩ := quasiRationalLogDeriv_spec hφ x hx
  obtain ⟨h2d, h2eq⟩ := quasiRationalLogDeriv_spec hψ x hx
  refine ⟨denom_sub_eval_ne_zero h1d h2d, ?_⟩
  rw [evalReal_sub h1d h2d, ← h1eq, ← h2eq]
  have hd1 := ((hφ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hψ.2.1 x hx).1.differentiableAt (by simp)).hasDerivAt
  rw [(HasDerivAt.fun_div hd1 hd2 (hψ.2.1 x hx).2).deriv]
  have hnz1 := (hφ.2.1 x hx).2
  have hnz2 := (hψ.2.1 x hx).2
  field_simp

/-! ### 1. Rational Darboux Transformations, Riccati Equations, and Factorization Chains -/

/-- Partner first-order operator `B = (p / b) (D - (-w - q / p + b' / b))` for a 1-step Darboux
transformation `A T₀ = T₁ A` with `T₀ = p D^2 + q D + r` and `A = b (D - w)`. -/
noncomputable def darbouxPartnerOp {K : Type*} [Field K] (p q b w : RatFunc K) : DiffOp K :=
  firstOrderOp (p / b) (-w - q / p + RatFunc.deriv b / b)

theorem darbouxPartnerOp_def {K : Type*} [Field K] (p q b w : RatFunc K) :
    darbouxPartnerOp p q b w = firstOrderOp (p / b) (-w - q / p + RatFunc.deriv b / b) := by rfl

namespace DiffOp

section DarbouxAndFactorization

variable {K : Type*} [Field K]

/-- An `n`-step rational Darboux transformation `T₀ → T₁ → ⋯ → Tₙ` witnessed by explicit
first-order intertwiners `A₁, ..., Aₙ` satisfying `A_k T_{k-1} = T_k A_k`. -/
def IsDarbouxChainWith {n : ℕ} (T : Fin (n + 1) → DiffOp K) (A : Fin n → DiffOp K) : Prop :=
  (∀ k : Fin (n + 1), (T k).IsOrder 2) ∧
    (∀ k : Fin n, (A k).IsOrder 1) ∧
    ∀ k : Fin n, A k * T k.castSucc = T k.succ * A k

theorem isDarbouxChainWith_def {n : ℕ} (T : Fin (n + 1) → DiffOp K) (A : Fin n → DiffOp K) :
    IsDarbouxChainWith T A =
      ((∀ k : Fin (n + 1), (T k).IsOrder 2) ∧
        (∀ k : Fin n, (A k).IsOrder 1) ∧
        ∀ k : Fin n, A k * T k.castSucc = T k.succ * A k) := by rfl

/-- Existence of an `n`-step rational Darboux transformation along `T₀, ..., Tₙ`. -/
def IsDarbouxChain {n : ℕ} (T : Fin (n + 1) → DiffOp K) : Prop :=
  ∃ A : Fin n → DiffOp K, IsDarbouxChainWith T A

theorem isDarbouxChain_def {n : ℕ} (T : Fin (n + 1) → DiffOp K) :
    IsDarbouxChain T = ∃ A : Fin n → DiffOp K, IsDarbouxChainWith T A := by rfl

/-- An `n`-step factorization chain `T₀ → T₁ → ⋯ → Tₙ` witnessed by first-order operators
`A_k, B_k` and factorization eigenvalues `λ_k` satisfying `T_{k-1} = B_k A_k + λ_k` and
`T_k = A_k B_k + λ_k`. -/
def IsFactorizationChainWith {n : ℕ} (T : Fin (n + 1) → DiffOp K)
    (A B : Fin n → DiffOp K) (lam : Fin n → K) : Prop :=
  (∀ k : Fin (n + 1), (T k).IsOrder 2) ∧
    (∀ k : Fin n, (A k).IsOrder 1) ∧
    (∀ k : Fin n, (B k).IsOrder 1) ∧
    ∀ k : Fin n,
      T k.castSucc = B k * A k + C (RatFunc.C (lam k)) ∧
        T k.succ = A k * B k + C (RatFunc.C (lam k))

theorem isFactorizationChainWith_def {n : ℕ} (T : Fin (n + 1) → DiffOp K)
    (A B : Fin n → DiffOp K) (lam : Fin n → K) :
    IsFactorizationChainWith T A B lam =
      ((∀ k : Fin (n + 1), (T k).IsOrder 2) ∧
        (∀ k : Fin n, (A k).IsOrder 1) ∧
        (∀ k : Fin n, (B k).IsOrder 1) ∧
        ∀ k : Fin n,
          T k.castSucc = B k * A k + C (RatFunc.C (lam k)) ∧
            T k.succ = A k * B k + C (RatFunc.C (lam k))) := by rfl

/-- Existence of a factorization chain structure on `T₀, ..., Tₙ`. -/
def IsFactorizationChain {n : ℕ} (T : Fin (n + 1) → DiffOp K) : Prop :=
  ∃ (A B : Fin n → DiffOp K) (lam : Fin n → K), IsFactorizationChainWith T A B lam

theorem isFactorizationChain_def {n : ℕ} (T : Fin (n + 1) → DiffOp K) :
    IsFactorizationChain T =
      ∃ (A B : Fin n → DiffOp K) (lam : Fin n → K), IsFactorizationChainWith T A B lam := by rfl

/-- Algebraic Riccati factorization identity:
`T - B * A = C (p (w' + w^2) + q₀ w + r₀)` where `T = p D^2 + q₀ D + r₀`, `A = b (D - w)`, and
`B = darbouxPartnerOp p q₀ b w`, whenever `p ≠ 0` and `b ≠ 0`. -/
theorem secondOrderOp_sub_darbouxPartnerOp_mul_firstOrderOp {p q₀ r₀ b w : RatFunc K}
    (hp : p ≠ 0) (hb : b ≠ 0) :
    secondOrderOp p q₀ r₀ - darbouxPartnerOp p q₀ b w * firstOrderOp b w =
      C (p * (RatFunc.deriv w + w ^ 2) + q₀ * w + r₀) := by
  rw [darbouxPartnerOp_def, firstOrderOp_def, firstOrderOp_def, secondOrderOp_def]
  set β : RatFunc K := RatFunc.deriv b / b
  set w_hat : RatFunc K := -w - q₀ / p + β
  have h1 : C (p / b) * (D - C w_hat) * (C b * (D - C w)) =
      C p * (D - C (w_hat - β)) * (D - C w) := by
    have hpb : C (p / b) * C b = C p := by rw [← C_mul, div_mul_cancel₀ _ hb]
    have hD_b : D * C b = C b * D + C (RatFunc.deriv b) := D_mul_C b
    have hCβ : C (RatFunc.deriv b) = C b * C β := by
      rw [← C_mul, mul_div_cancel₀ _ hb]
    have hsub : (D - C w_hat) * C b = C b * (D - C (w_hat - β)) := by
      rw [sub_mul, hD_b, mul_sub, C_sub, ← C_mul, mul_comm w_hat b, C_mul, hCβ]
      noncomm_ring
    calc
      C (p / b) * (D - C w_hat) * (C b * (D - C w))
          = C (p / b) * ((D - C w_hat) * C b) * (D - C w) := by noncomm_ring
      _ = C (p / b) * (C b * (D - C (w_hat - β))) * (D - C w) := by rw [hsub]
      _ = C p * (D - C (w_hat - β)) * (D - C w) := by rw [← mul_assoc, hpb]
  have hw_hat_sub : w_hat - β = -w - q₀ / p := by simp [w_hat]
  have h2 : C p * (D - C (-w - q₀ / p)) * (D - C w) =
      C p * (D + C w) * (D - C w) + C q₀ * (D - C w) := by
    have hCq : C p * C (q₀ / p) = C q₀ := by rw [← C_mul, mul_div_cancel₀ _ hp]
    rw [sub_eq_add_neg (-w) (q₀ / p), C_add, C_neg, C_neg]
    calc
      C p * (D - (-C w + -C (q₀ / p))) * (D - C w)
          = C p * (D + C w) * (D - C w) + (C p * C (q₀ / p)) * (D - C w) := by noncomm_ring
      _ = C p * (D + C w) * (D - C w) + C q₀ * (D - C w) := by rw [hCq]
  have h3 : (D + C w) * (D - C w) = D ^ 2 - C (RatFunc.deriv w + w ^ 2) := by
    rw [add_mul, mul_sub, mul_sub, D_mul_C w, C_add, sq, sq, C_mul]
    noncomm_ring
  rw [h1, hw_hat_sub, h2, mul_assoc (C p) (D + C w), h3, mul_sub, mul_sub,
    ← C_mul p (RatFunc.deriv w + w ^ 2), ← C_mul q₀ w, sq]
  rw [C_add, C_add]
  noncomm_ring

/-- Every step of an `n`-step Darboux transformation preserves the leading `D^2` coefficient:
`(T k).coeff 2 = (T 0).coeff 2`. -/
theorem coeff_two_eq_of_isDarbouxChainWith {n : ℕ} {T : Fin (n + 1) → DiffOp K}
    {A : Fin n → DiffOp K} (h : IsDarbouxChainWith T A) (k : Fin (n + 1)) :
    (T k).coeff 2 = (T 0).coeff 2 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_lt_succ hk
    have hstep := h.2.2 ⟨k, hkn⟩
    have hT0 := (isOrder_two_iff_exists_secondOrderOp _).mp (h.1 ⟨k, by omega⟩)
    have hT1 := (isOrder_two_iff_exists_secondOrderOp _).mp (h.1 ⟨k + 1, hk⟩)
    have hA := (isOrder_one_iff_exists_firstOrderOp _).mp (h.2.1 ⟨k, hkn⟩)
    rcases hT0 with ⟨p₀, q₀, r₀, hp₀, hT0_eq⟩
    rcases hT1 with ⟨p₁, q₁, r₁, hp₁, hT1_eq⟩
    rcases hA with ⟨b, w, hb, hA_eq⟩
    have hL : (A ⟨k, hkn⟩ * T ⟨k, by omega⟩).coeff 3 = b * p₀ := by
      have hdegA : (A ⟨k, hkn⟩).natDegree ≤ 1 := by
        rw [hA_eq]; exact natDegree_firstOrderOp_le b w
      have hdegT : (T ⟨k, by omega⟩).natDegree ≤ 2 := by
        rw [hT0_eq]; exact natDegree_secondOrderOp_le p₀ q₀ r₀
      simpa [show (1 : ℕ) + 2 = 3 by rfl, hA_eq, hT0_eq] using
        TauCeti.OreExtension.coeff_mul_add_eq_of_natDegree_le hdegA hdegT
    have hR : (T ⟨k + 1, hk⟩ * A ⟨k, hkn⟩).coeff 3 = p₁ * b := by
      have hdegA : (A ⟨k, hkn⟩).natDegree ≤ 1 := by
        rw [hA_eq]; exact natDegree_firstOrderOp_le b w
      have hdegT : (T ⟨k + 1, hk⟩).natDegree ≤ 2 := by
        rw [hT1_eq]; exact natDegree_secondOrderOp_le p₁ q₁ r₁
      simpa [show (2 : ℕ) + 1 = 3 by rfl, hA_eq, hT1_eq] using
        TauCeti.OreExtension.coeff_mul_add_eq_of_natDegree_le hdegT hdegA
    have hbp : b * p₀ = p₁ * b := by
      have hstep' : A ⟨k, hkn⟩ * T ⟨k, by omega⟩ = T ⟨k + 1, hk⟩ * A ⟨k, hkn⟩ := hstep
      rw [← hL, ← hR, hstep']
    have hp_eq : p₁ = p₀ := by
      have h' : b * (p₀ - p₁) = 0 := by linear_combination hbp
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hb) |>.symm
    have hcoeff : (T ⟨k + 1, hk⟩).coeff 2 = (T ⟨k, by omega⟩).coeff 2 := by
      rw [hT1_eq, hT0_eq, coeff_secondOrderOp, coeff_secondOrderOp]
      simpa using hp_eq
    exact hcoeff.trans (ih (by omega))

/-- Core 1-step factorization lemma over any characteristic-zero field: if `A = b (D - w)`
(`b ≠ 0`) intertwines two second-order operators `A T₀ = T₁ A` where `T₀ = p D^2 + q₀ D + r₀`
(`p ≠ 0`), then `p (w' + w^2) + q₀ w + r₀ = C lam` for a unique scalar `lam : K`, and both
factorizations `T₀ = B A + C (C lam)` and `T₁ = A B + C (C lam)` hold with
`B = darbouxPartnerOp p q₀ b w`. -/
theorem exists_unique_eigenvalue_and_factorization_of_intertwine [CharZero K]
    {p q₀ r₀ b w : RatFunc K} {T₁ : DiffOp K} (hp : p ≠ 0) (hb : b ≠ 0)
    (_hT₁ : T₁.IsOrder 2)
    (hint : firstOrderOp b w * secondOrderOp p q₀ r₀ = T₁ * firstOrderOp b w) :
    ∃! lam : K,
      p * (RatFunc.deriv w + w ^ 2) + q₀ * w + r₀ = RatFunc.C lam ∧
      secondOrderOp p q₀ r₀ = darbouxPartnerOp p q₀ b w * firstOrderOp b w + C (RatFunc.C lam) ∧
      T₁ = firstOrderOp b w * darbouxPartnerOp p q₀ b w + C (RatFunc.C lam) := by
  set T₀ : DiffOp K := secondOrderOp p q₀ r₀
  set A : DiffOp K := firstOrderOp b w
  set B : DiffOp K := darbouxPartnerOp p q₀ b w
  set Λ : RatFunc K := p * (RatFunc.deriv w + w ^ 2) + q₀ * w + r₀
  have hT₀_sub : T₀ - B * A = C Λ :=
    secondOrderOp_sub_darbouxPartnerOp_mul_firstOrderOp hp hb
  have hQ_mul : (T₁ - A * B - C Λ) * A = C (b * RatFunc.deriv Λ) := by
    have h1 : T₁ * A - A * B * A - C Λ * A = A * (T₀ - B * A) - C Λ * A := by
      rw [← hint, mul_sub, mul_assoc]
    have h2 : A * C Λ - C Λ * A = C (b * RatFunc.deriv Λ) := by
      have hA : A = C b * (D - C w) := firstOrderOp_def b w
      rw [hA]
      have hDΛ : D * C Λ = C Λ * D + C (RatFunc.deriv Λ) := D_mul_C Λ
      have hbc : C b * C Λ = C Λ * C b := by rw [← C_mul, ← C_mul, mul_comm]
      have hwc : C w * C Λ = C Λ * C w := by rw [← C_mul, ← C_mul, mul_comm]
      rw [C_mul]
      calc
        C b * (D - C w) * C Λ - C Λ * (C b * (D - C w))
            = C b * (D * C Λ - C w * C Λ) - C Λ * C b * (D - C w) := by noncomm_ring
        _ = C b * (C Λ * D + C (RatFunc.deriv Λ) - C Λ * C w) - C b * C Λ * (D - C w) := by
          rw [hDΛ, hwc, hbc]
        _ = C b * C (RatFunc.deriv Λ) := by noncomm_ring
    rw [sub_mul, sub_mul, h1, hT₀_sub, h2]
  have hQ_zero : T₁ - A * B - C Λ = 0 := by
    by_contra hQ
    have hA_ne : A ≠ 0 := (isOrder_firstOrderOp_iff.mpr hb).ne_zero
    have hdeg_lhs : ((T₁ - A * B - C Λ) * A).natDegree ≥ 1 := by
      rw [TauCeti.OreExtension.natDegree_mul (fun _ _ h ↦ h) hQ hA_ne,
        natDegree_firstOrderOp hb w]
      omega
    rw [hQ_mul, natDegree_C] at hdeg_lhs
    omega
  have hdΛ : RatFunc.deriv Λ = 0 := by
    have h0 : C (b * RatFunc.deriv Λ) = 0 := by
      simpa [hQ_zero] using hQ_mul.symm
    rw [C_eq_zero_iff, mul_eq_zero] at h0
    exact h0.resolve_left hb
  obtain ⟨lam, hlam⟩ := RatFunc.eq_C_of_deriv_eq_zero hdΛ
  refine ⟨lam, ⟨hlam, ?_, ?_⟩, ?_⟩
  · have hT₀ : T₀ = B * A + C Λ := eq_add_of_sub_eq (by rw [← hT₀_sub]; noncomm_ring)
    simpa [T₀, B, A, hlam, add_comm] using hT₀
  · have hT₁_eq : T₁ = A * B + C Λ := eq_add_of_sub_eq (by
      rw [← sub_eq_zero.mp hQ_zero]; noncomm_ring)
    simpa [A, B, hlam] using hT₁_eq
  · intro lam' ⟨hlam', _, _⟩
    have hc : RatFunc.C lam' = RatFunc.C lam := hlam'.symm.trans hlam
    exact RatFunc.C_injective hc

/-- Equivalence between `n`-step Darboux transformations and factorization chains over any
field `K` of characteristic zero. -/
theorem isDarbouxChain_iff_isFactorizationChain [CharZero K] {n : ℕ}
    (T : Fin (n + 1) → DiffOp K) :
    IsDarbouxChain T ↔ IsFactorizationChain T := by
  constructor
  · rintro ⟨A, hT, hA, hint⟩
    choose b w hb hA_eq using fun k : Fin n ↦ (isOrder_one_iff_exists_firstOrderOp _).mp (hA k)
    choose p q r hp hT_eq using fun k : Fin (n + 1) ↦
      (isOrder_two_iff_exists_secondOrderOp _).mp (hT k)
    have hstep : ∀ k : Fin n, ∃ lam : K,
        (darbouxPartnerOp (p k.castSucc) (q k.castSucc) (b k) (w k)).IsOrder 1 ∧
        T k.castSucc = darbouxPartnerOp (p k.castSucc) (q k.castSucc) (b k) (w k) * A k +
          C (RatFunc.C lam) ∧
        T k.succ = A k * darbouxPartnerOp (p k.castSucc) (q k.castSucc) (b k) (w k) +
          C (RatFunc.C lam) := fun k ↦ by
      have hint' : firstOrderOp (b k) (w k) *
          secondOrderOp (p k.castSucc) (q k.castSucc) (r k.castSucc) =
          T k.succ * firstOrderOp (b k) (w k) := by
        simpa [hA_eq k, hT_eq k.castSucc] using hint k
      obtain ⟨lam, ⟨_, h0, h1⟩, _⟩ := exists_unique_eigenvalue_and_factorization_of_intertwine
        (hp k.castSucc) (hb k) (hT k.succ) hint'
      refine ⟨lam, ?_, ?_, ?_⟩
      · rw [darbouxPartnerOp_def, isOrder_firstOrderOp_iff]
        exact div_ne_zero (hp k.castSucc) (hb k)
      · simpa [hT_eq k.castSucc, hA_eq k] using h0
      · simpa [hA_eq k] using h1
    choose lam hB_ord hfac0 hfac1 using hstep
    exact ⟨A, fun k ↦ darbouxPartnerOp (p k.castSucc) (q k.castSucc) (b k) (w k), lam,
      hT, hA, hB_ord, fun k ↦ ⟨hfac0 k, hfac1 k⟩⟩
  · rintro ⟨A, B, lam, hT, hA, _, hfac⟩
    refine ⟨A, hT, hA, fun k ↦ ?_⟩
    rcases hfac k with ⟨h0, h1⟩
    rw [h0, h1, mul_add, add_mul, mul_assoc, C_ratFuncC_comm]

/-- In a factorization chain, the partner operators `B k` intertwine in the reverse direction:
`B k * T k.succ = T k.castSucc * B k`. -/
theorem IsFactorizationChainWith.partner_intertwine {n : ℕ} {T : Fin (n + 1) → DiffOp K}
    {A B : Fin n → DiffOp K} {lam : Fin n → K}
    (h : IsFactorizationChainWith T A B lam) (k : Fin n) :
    B k * T k.succ = T k.castSucc * B k := by
  rcases h.2.2.2 k with ⟨h0, h1⟩
  rw [h0, h1, mul_add, add_mul, mul_assoc, C_ratFuncC_comm]

/-- Reversal of an `n`-step Darboux transformation `T_n → T_{n-1} → ⋯ → T_0` over a field of
characteristic zero. -/
theorem IsDarbouxChain.reverse [CharZero K] {n : ℕ} {T : Fin (n + 1) → DiffOp K}
    (h : IsDarbouxChain T) : IsDarbouxChain (fun k : Fin (n + 1) ↦ T k.rev) := by
  obtain ⟨A, B, lam, hfac⟩ := (isDarbouxChain_iff_isFactorizationChain T).mp h
  refine ⟨fun k ↦ B k.rev, fun k ↦ hfac.1 k.rev, fun k ↦ hfac.2.2.1 k.rev, fun k ↦ ?_⟩
  have hrev_cast : k.castSucc.rev = k.rev.succ := by
    ext; simp [Fin.rev]; omega
  have hrev_succ : k.succ.rev = k.rev.castSucc := by
    ext; simp [Fin.rev]
  dsimp only
  rw [hrev_cast, hrev_succ]
  exact hfac.partner_intertwine k.rev

/-- The Riccati equation satisfied by the first-order intertwiner coefficients `w` in an `n`-step
Darboux transformation over a characteristic-zero field. -/
theorem riccati_eq_C_of_isDarbouxChainWith [CharZero K] {n : ℕ} {T : Fin (n + 1) → DiffOp K}
    {A : Fin n → DiffOp K} (h : IsDarbouxChainWith T A)
    {b w : Fin n → RatFunc K} (hA : ∀ k, A k = firstOrderOp (b k) (w k)) :
    ∀ k : Fin n, ∃! lam : K,
      (T k.castSucc).coeff 2 * (RatFunc.deriv (w k) + (w k) ^ 2) +
        (T k.castSucc).coeff 1 * w k + (T k.castSucc).coeff 0 = RatFunc.C lam := by
  intro k
  obtain ⟨p, q, r, hp, hT_eq⟩ := (isOrder_two_iff_exists_secondOrderOp _).mp (h.1 k.castSucc)
  have hb : b k ≠ 0 := by
    have hord := h.2.1 k
    rw [hA k, isOrder_firstOrderOp_iff] at hord
    exact hord
  have hint : firstOrderOp (b k) (w k) * secondOrderOp p q r =
      T k.succ * firstOrderOp (b k) (w k) := by
    simpa [hA k, hT_eq] using h.2.2 k
  obtain ⟨lam, ⟨hlam, _, _⟩, _⟩ :=
    exists_unique_eigenvalue_and_factorization_of_intertwine hp hb (h.1 k.succ) hint
  have hc2 : (T k.castSucc).coeff 2 = p := by rw [hT_eq, coeff_secondOrderOp]; simp
  have hc1 : (T k.castSucc).coeff 1 = q := by rw [hT_eq, coeff_secondOrderOp]; simp
  have hc0 : (T k.castSucc).coeff 0 = r := by rw [hT_eq, coeff_secondOrderOp]; simp
  rw [hc2, hc1, hc0]
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
  exact RatFunc.C_injective (hlam'.symm.trans hlam)

end DarbouxAndFactorization

section RealEigenfunctions

/-- For a real Darboux chain `T₀ → ⋯ → Tₙ` with `A_k = b_k (D - w_k)`, the integral exponential
function `ψ_k(z) = exp (∫ u in z₀..z, evalReal (w k) u)` on any pole-free open interval
`(a, b)` satisfies `T_{k-1} ψ_k = λ_k ψ_k` pointwise on `(a, b)`. -/
theorem evalAnalytic_exp_integral_of_isDarbouxChainWith {n : ℕ} {T : Fin (n + 1) → DiffOp ℝ}
    {A : Fin n → DiffOp ℝ} (h : IsDarbouxChainWith T A)
    {b w : Fin n → RatFunc ℝ} (hA : ∀ k, A k = firstOrderOp (b k) (w k))
    (k : Fin n) {a b₀ z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo a b₀)
    (hTreg : ∀ z ∈ Set.Ioo a b₀, (T k.castSucc).IsRegularAt z)
    (hwreg : ∀ z ∈ Set.Ioo a b₀, (w k).denom.eval z ≠ 0) :
    ∃! lam : ℝ, ∀ z ∈ Set.Ioo a b₀,
      (T k.castSucc).evalAnalytic
        (fun x ↦ Real.exp (∫ u in z₀..x, evalReal (w k) u)) z =
        lam * Real.exp (∫ u in z₀..z, evalReal (w k) u) := by
  obtain ⟨lam, hric, _⟩ := riccati_eq_C_of_isDarbouxChainWith h hA k
  set ψ : ℝ → ℝ := fun x ↦ Real.exp (∫ u in z₀..x, evalReal (w k) u)
  have hcont_w : ContinuousOn (evalReal (w k)) (Set.Ioo a b₀) := fun z hz ↦
    (contDiffAt_evalReal (n := 0) (hwreg z hz)).continuousAt.continuousWithinAt
  have hderiv_int : ∀ z ∈ Set.Ioo a b₀,
      HasDerivAt (fun x ↦ ∫ u in z₀..x, evalReal (w k) u) (evalReal (w k) z) z := by
    intro z hz
    have hcontAt : ContinuousAt (evalReal (w k)) z :=
      (contDiffAt_evalReal (n := 0) (hwreg z hz)).continuousAt
    have hmeas : StronglyMeasurableAtFilter (evalReal (w k)) (𝓝 z) MeasureTheory.volume :=
      hcont_w.stronglyMeasurableAtFilter isOpen_Ioo z hz
    have hsub : Set.uIcc z₀ z ⊆ Set.Ioo a b₀ :=
      Set.ordConnected_Ioo.uIcc_subset hz₀ hz
    have hint : IntervalIntegrable (evalReal (w k)) MeasureTheory.volume z₀ z :=
      ContinuousOn.intervalIntegrable (hcont_w.mono hsub)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hderiv_ψ : ∀ z ∈ Set.Ioo a b₀,
      HasDerivAt ψ (evalReal (w k) z * ψ z) z := fun z hz ↦ by
    simpa [ψ, mul_comm] using (hderiv_int z hz).exp
  have hderiv2_ψ : ∀ z ∈ Set.Ioo a b₀,
      HasDerivAt (_root_.deriv ψ)
        (evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z * ψ z) z := by
    intro z hz
    have hev : _root_.deriv ψ =ᶠ[𝓝 z] fun x ↦ evalReal (w k) x * ψ x :=
      (isOpen_Ioo.eventually_mem hz).mono fun x hx ↦ (hderiv_ψ x hx).deriv
    have h1 := (hasDerivAt_evalReal (hwreg z hz)).fun_mul (hderiv_ψ z hz)
    have h2 : evalReal (RatFunc.deriv (w k)) z * ψ z +
        evalReal (w k) z * (evalReal (w k) z * ψ z) =
        evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z * ψ z := by
      rw [evalReal_add (denom_deriv_eval_ne_zero (hwreg z hz))
        (denom_pow_eval_ne_zero (hwreg z hz) 2), evalReal_pow (hwreg z hz) 2]
      ring
    exact (h2 ▸ h1).congr_of_eventuallyEq hev
  obtain ⟨p, q, r, _, hT_eq⟩ := (isOrder_two_iff_exists_secondOrderOp _).mp (h.1 k.castSucc)
  have hT_coeff : (T k.castSucc).coeff 2 = p ∧ (T k.castSucc).coeff 1 = q ∧
      (T k.castSucc).coeff 0 = r := by
    rw [hT_eq]
    simp [coeff_secondOrderOp]
  refine ⟨lam, fun z hz ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · have hTreg_z := hTreg z hz
    have hp_den : p.denom.eval z ≠ 0 := by rw [← hT_coeff.1]; exact hTreg_z 2
    have hq_den : q.denom.eval z ≠ 0 := by rw [← hT_coeff.2.1]; exact hTreg_z 1
    have hr_den : r.denom.eval z ≠ 0 := by rw [← hT_coeff.2.2]; exact hTreg_z 0
    have hric_z := congrArg (fun f : RatFunc ℝ ↦ evalReal f z) hric
    have hww' : (RatFunc.deriv (w k) + (w k) ^ 2).denom.eval z ≠ 0 :=
      denom_add_eval_ne_zero (denom_deriv_eval_ne_zero (hwreg z hz))
        (denom_pow_eval_ne_zero (hwreg z hz) 2)
    rw [hT_coeff.1, hT_coeff.2.1, hT_coeff.2.2,
      evalReal_add (denom_add_eval_ne_zero (denom_mul_eval_ne_zero hp_den hww')
        (denom_mul_eval_ne_zero hq_den (hwreg z hz))) hr_den,
      evalReal_add (denom_mul_eval_ne_zero hp_den hww')
        (denom_mul_eval_ne_zero hq_den (hwreg z hz)),
      evalReal_mul hp_den hww', evalReal_mul hq_den (hwreg z hz), evalReal_C] at hric_z
    rw [hT_eq, evalAnalytic_secondOrderOp, (hderiv2_ψ z hz).deriv, (hderiv_ψ z hz).deriv]
    calc
      evalReal p z * (evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z * ψ z) +
          evalReal q z * (evalReal (w k) z * ψ z) + evalReal r z * ψ z
          = (evalReal p z * evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z +
              evalReal q z * evalReal (w k) z + evalReal r z) * ψ z := by ring
      _ = lam * ψ z := by rw [hric_z]
  · have hz := hlam' z₀ hz₀
    have hTreg_z := hTreg z₀ hz₀
    have hp_den : p.denom.eval z₀ ≠ 0 := by rw [← hT_coeff.1]; exact hTreg_z 2
    have hq_den : q.denom.eval z₀ ≠ 0 := by rw [← hT_coeff.2.1]; exact hTreg_z 1
    have hr_den : r.denom.eval z₀ ≠ 0 := by rw [← hT_coeff.2.2]; exact hTreg_z 0
    have hww' : (RatFunc.deriv (w k) + (w k) ^ 2).denom.eval z₀ ≠ 0 :=
      denom_add_eval_ne_zero (denom_deriv_eval_ne_zero (hwreg z₀ hz₀))
        (denom_pow_eval_ne_zero (hwreg z₀ hz₀) 2)
    have hric_z := congrArg (fun f : RatFunc ℝ ↦ evalReal f z₀) hric
    rw [hT_coeff.1, hT_coeff.2.1, hT_coeff.2.2,
      evalReal_add (denom_add_eval_ne_zero (denom_mul_eval_ne_zero hp_den hww')
        (denom_mul_eval_ne_zero hq_den (hwreg z₀ hz₀))) hr_den,
      evalReal_add (denom_mul_eval_ne_zero hp_den hww')
        (denom_mul_eval_ne_zero hq_den (hwreg z₀ hz₀)),
      evalReal_mul hp_den hww', evalReal_mul hq_den (hwreg z₀ hz₀), evalReal_C] at hric_z
    rw [hT_eq, evalAnalytic_secondOrderOp, (hderiv2_ψ z₀ hz₀).deriv,
      (hderiv_ψ z₀ hz₀).deriv] at hz
    have heq : (evalReal p z₀ * evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z₀ +
        evalReal q z₀ * evalReal (w k) z₀ + evalReal r z₀) * ψ z₀ = lam' * ψ z₀ := by
      calc
        (evalReal p z₀ * evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z₀ +
            evalReal q z₀ * evalReal (w k) z₀ + evalReal r z₀) * ψ z₀
            = evalReal p z₀ * (evalReal (RatFunc.deriv (w k) + (w k) ^ 2) z₀ * ψ z₀) +
                evalReal q z₀ * (evalReal (w k) z₀ * ψ z₀) + evalReal r z₀ * ψ z₀ := by ring
        _ = lam' * ψ z₀ := hz
    rw [hric_z] at heq
    have hpos : ψ z₀ ≠ 0 := (Real.exp_pos _).ne'
    exact (mul_right_cancel₀ hpos heq).symm

end RealEigenfunctions

end DiffOp

/-! ### 2. Generalized Crum Wronskian Formula and Factorization Gauges -/

section RationalWronskian

variable {K : Type*} [Field K]

/-- Differential Bell polynomial `Bₙ(u)` in `K(X)` defined recursively by `B₀(u) = 1` and
`B_{n+1}(u) = Bₙ(u)' + u * Bₙ(u)`. When `u = φ' / φ`, `Bₙ(u) = φ^(n) / φ`. -/
noncomputable def bellDiffPoly (u : RatFunc K) : ℕ → RatFunc K
  | 0 => 1
  | n + 1 => RatFunc.deriv (bellDiffPoly u n) + u * bellDiffPoly u n

@[simp]
theorem bellDiffPoly_zero (u : RatFunc K) : bellDiffPoly u 0 = 1 := by rfl

@[simp]
theorem bellDiffPoly_succ (u : RatFunc K) (n : ℕ) :
    bellDiffPoly u (n + 1) = RatFunc.deriv (bellDiffPoly u n) + u * bellDiffPoly u n := by rfl

theorem bellDiffPoly_one (u : RatFunc K) : bellDiffPoly u 1 = u := by simp

theorem bellDiffPoly_two (u : RatFunc K) :
    bellDiffPoly u 2 = RatFunc.deriv u + u ^ 2 := by simp [sq]

/-- Rational Bell-Wronskian matrix `W_rat(u)_{i, j} = B_i(u j)` for `m` logarithmic
derivatives `u : Fin m → K(X)`. -/
noncomputable def wronskianRatMatrix {m : ℕ} (u : Fin m → RatFunc K) :
    Matrix (Fin m) (Fin m) (RatFunc K) :=
  Matrix.of fun i j ↦ bellDiffPoly (u j) i.val

theorem wronskianRatMatrix_def {m : ℕ} (u : Fin m → RatFunc K) :
    wronskianRatMatrix u = Matrix.of fun i j ↦ bellDiffPoly (u j) i.val := by rfl

@[simp, grind =]
theorem wronskianRatMatrix_apply {m : ℕ} (u : Fin m → RatFunc K) (i j : Fin m) :
    wronskianRatMatrix u i j = bellDiffPoly (u j) i.val := by rfl

/-- Reduced rational Wronskian determinant `det(B_i(u j)) ∈ K(X)`. When `u_j = φ_j' / φ_j`,
`W(φ_0, ..., φ_{m-1}) = (∏_j φ_j) * wronskianRatDet u`. -/
noncomputable def wronskianRatDet {m : ℕ} (u : Fin m → RatFunc K) : RatFunc K :=
  (wronskianRatMatrix u).det

theorem wronskianRatDet_def {m : ℕ} (u : Fin m → RatFunc K) :
    wronskianRatDet u = (wronskianRatMatrix u).det := by rfl

@[simp]
theorem wronskianRatDet_zero (u : Fin 0 → RatFunc K) : wronskianRatDet u = 1 := by
  simp [wronskianRatDet_def]

@[simp]
theorem wronskianRatDet_one (u : Fin 1 → RatFunc K) : wronskianRatDet u = 1 := by
  simp [wronskianRatDet_def]

theorem wronskianRatDet_two (u : Fin 2 → RatFunc K) :
    wronskianRatDet u = u 1 - u 0 := by
  simp [wronskianRatDet_def, Matrix.det_fin_two]

theorem wronskianRatDet_comp_perm {m : ℕ} (u : Fin m → RatFunc K) (σ : Equiv.Perm (Fin m)) :
    wronskianRatDet (u ∘ σ) = (Equiv.Perm.sign σ : RatFunc K) * wronskianRatDet u := by
  rw [wronskianRatDet_def, wronskianRatDet_def]
  have hsub : wronskianRatMatrix (u ∘ σ) = (wronskianRatMatrix u).submatrix id σ := by
    ext i j; simp
  rw [hsub, Matrix.det_permute']

/-- The generalized Crum Wronskian logarithmic derivative `υ_k = (φ_{(1,...,k)})' / φ_{(1,...,k)}`
expressed purely in terms of the rational logarithmic derivatives `u : Fin n → K(X)`:
`υ_k = (∑ j < k, u j) + (wronskianRatDet u_{<k})' / wronskianRatDet u_{<k}` for `k ≤ n`. -/
noncomputable def crumWronskianLogDeriv {n : ℕ} (u : Fin n → RatFunc K) (k : ℕ)
    (hk : k ≤ n := by omega) : RatFunc K :=
  (∑ j : Fin k, u (Fin.castLE hk j)) +
    RatFunc.deriv (wronskianRatDet (fun j : Fin k ↦ u (Fin.castLE hk j))) /
      wronskianRatDet (fun j : Fin k ↦ u (Fin.castLE hk j))

theorem crumWronskianLogDeriv_def {n : ℕ} (u : Fin n → RatFunc K) (k : ℕ) (hk : k ≤ n) :
    crumWronskianLogDeriv u k hk =
      (∑ j : Fin k, u (Fin.castLE hk j)) +
        RatFunc.deriv (wronskianRatDet (fun j : Fin k ↦ u (Fin.castLE hk j))) /
          wronskianRatDet (fun j : Fin k ↦ u (Fin.castLE hk j)) := by rfl

@[simp]
theorem crumWronskianLogDeriv_zero {n : ℕ} (u : Fin n → RatFunc K) :
    crumWronskianLogDeriv u 0 (Nat.zero_le n) = 0 := by
  simp [crumWronskianLogDeriv_def]

@[simp]
theorem crumWronskianLogDeriv_one {n : ℕ} (u : Fin n → RatFunc K) (hn : 1 ≤ n) :
    crumWronskianLogDeriv u 1 hn = u ⟨0, hn⟩ := by
  simp [crumWronskianLogDeriv_def, Fin.castLE]

theorem crumWronskianLogDeriv_comp_perm {n : ℕ} (u : Fin n → RatFunc K)
    (σ : Equiv.Perm (Fin n)) :
    crumWronskianLogDeriv (u ∘ σ) n le_rfl = crumWronskianLogDeriv u n le_rfl := by
  have hcast : (fun j : Fin n ↦ (u ∘ σ) (Fin.castLE le_rfl j)) = u ∘ σ := by
    ext j; rfl
  have hcast' : (fun j : Fin n ↦ u (Fin.castLE le_rfl j)) = u := by
    ext j; rfl
  rw [crumWronskianLogDeriv_def, crumWronskianLogDeriv_def, hcast, hcast']
  have hsum : (∑ j : Fin n, u (σ j)) = ∑ j : Fin n, u j :=
    Equiv.sum_comp σ u
  have hdet_eq : wronskianRatDet (u ∘ σ) = (Equiv.Perm.sign σ : RatFunc K) * wronskianRatDet u :=
    wronskianRatDet_comp_perm u σ
  have hderiv_sgn : RatFunc.deriv (Equiv.Perm.sign σ : RatFunc K) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · rw [h1]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      simpa using RatFunc.deriv_C (-1 : K)
  by_cases hdet : wronskianRatDet u = 0
  · simp [hdet_eq, hdet, hsum]
  · have hsgn_ne : (Equiv.Perm.sign σ : RatFunc K) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simp [h1]
      · rw [h1]; simp
    rw [hdet_eq, RatFunc.deriv_mul, hderiv_sgn, zero_mul, zero_add,
      mul_div_mul_left _ _ hsgn_ne]
    congr 1

/-- Gauge product `s_k = ∏_{j < k} b_j` for factorization gauges `b : Fin n → K(X)`. -/
noncomputable def crumGaugeProduct {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ)
    (hk : k ≤ n := by omega) : RatFunc K :=
  ∏ j : Fin k, b (Fin.castLE hk j)

theorem crumGaugeProduct_def {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ) (hk : k ≤ n) :
    crumGaugeProduct b k hk = ∏ j : Fin k, b (Fin.castLE hk j) := by rfl

@[simp]
theorem crumGaugeProduct_zero {n : ℕ} (b : Fin n → RatFunc K) :
    crumGaugeProduct b 0 (Nat.zero_le n) = 1 := by
  simp [crumGaugeProduct_def]

theorem crumGaugeProduct_succ {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ) (hk : k + 1 ≤ n) :
    crumGaugeProduct b (k + 1) hk =
      crumGaugeProduct b k (Nat.le_of_lt hk) * b ⟨k, hk⟩ := by
  rw [crumGaugeProduct_def, crumGaugeProduct_def, Fin.prod_univ_castSucc]
  rfl

theorem crumGaugeProduct_ne_zero {n : ℕ} {b : Fin n → RatFunc K}
    (hb : ∀ j : Fin n, b j ≠ 0) (k : ℕ) (hk : k ≤ n) :
    crumGaugeProduct b k hk ≠ 0 := by
  rw [crumGaugeProduct_def]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb (Fin.castLE hk j)

/-- Gauge logarithmic derivative sum `σ_k = ∑_{j < k} b_j' / b_j`. -/
noncomputable def crumGaugeSum {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ)
    (hk : k ≤ n := by omega) : RatFunc K :=
  ∑ j : Fin k, RatFunc.deriv (b (Fin.castLE hk j)) / b (Fin.castLE hk j)

theorem crumGaugeSum_def {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ) (hk : k ≤ n) :
    crumGaugeSum b k hk =
      ∑ j : Fin k, RatFunc.deriv (b (Fin.castLE hk j)) / b (Fin.castLE hk j) := by rfl

@[simp]
theorem crumGaugeSum_zero {n : ℕ} (b : Fin n → RatFunc K) :
    crumGaugeSum b 0 (Nat.zero_le n) = 0 := by
  simp [crumGaugeSum_def]

@[simp]
theorem crumGaugeSum_one_gauge {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    crumGaugeSum (fun _ : Fin n ↦ (1 : RatFunc K)) k hk = 0 := by
  simp [crumGaugeSum_def]

theorem crumGaugeSum_succ {n : ℕ} (b : Fin n → RatFunc K) (k : ℕ) (hk : k + 1 ≤ n) :
    crumGaugeSum b (k + 1) hk =
      crumGaugeSum b k (Nat.le_of_lt hk) + RatFunc.deriv (b ⟨k, hk⟩) / b ⟨k, hk⟩ := by
  simp [crumGaugeSum_def, Fin.sum_univ_castSucc]
  rfl

theorem deriv_crumGaugeProduct_div {n : ℕ} {b : Fin n → RatFunc K}
    (hb : ∀ j : Fin n, b j ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ n),
      RatFunc.deriv (crumGaugeProduct b k hk) / crumGaugeProduct b k hk = crumGaugeSum b k hk
  | 0, hk => by simp
  | k + 1, hk => by
    have hk' := Nat.le_of_lt hk
    have hprod_ne := crumGaugeProduct_ne_zero hb k hk'
    have hbk_ne := hb ⟨k, hk⟩
    rw [crumGaugeProduct_succ, crumGaugeSum_succ, RatFunc.deriv_mul,
      ← deriv_crumGaugeProduct_div hb k hk']
    field_simp

/-- Generalized Crum first-order coefficient `q_k = q_0 + k p' - 2 p σ_k`. -/
noncomputable def crumFirstCoeff {n : ℕ} (p q₀ : RatFunc K) (b : Fin n → RatFunc K)
    (k : ℕ) (hk : k ≤ n := by omega) : RatFunc K :=
  q₀ + (k : RatFunc K) * RatFunc.deriv p - 2 * p * crumGaugeSum b k hk

theorem crumFirstCoeff_def {n : ℕ} (p q₀ : RatFunc K) (b : Fin n → RatFunc K)
    (k : ℕ) (hk : k ≤ n) :
    crumFirstCoeff p q₀ b k hk =
      q₀ + (k : RatFunc K) * RatFunc.deriv p - 2 * p * crumGaugeSum b k hk := by rfl

/-- Generalized Crum zeroth-order coefficient
`r_k = r_0 + k q_0' + k(k-1)/2 * p'' + υ_k p' - σ_k (q_0 + k p') + (σ_k^2 - σ_k' + 2 υ_k') p`. -/
noncomputable def crumZeroCoeff {n : ℕ} (p q₀ r₀ : RatFunc K) (b u : Fin n → RatFunc K)
    (k : ℕ) (hk : k ≤ n := by omega) : RatFunc K :=
  let σk := crumGaugeSum b k hk
  let υk := crumWronskianLogDeriv u k hk
  r₀ + (k : RatFunc K) * RatFunc.deriv q₀ +
    (((k * (k - 1) : ℕ) : RatFunc K) / 2) * RatFunc.deriv (RatFunc.deriv p) +
    υk * RatFunc.deriv p - σk * (q₀ + (k : RatFunc K) * RatFunc.deriv p) +
    (σk ^ 2 - RatFunc.deriv σk + 2 * RatFunc.deriv υk) * p

theorem crumZeroCoeff_def {n : ℕ} (p q₀ r₀ : RatFunc K) (b u : Fin n → RatFunc K)
    (k : ℕ) (hk : k ≤ n) :
    crumZeroCoeff p q₀ r₀ b u k hk =
      r₀ + (k : RatFunc K) * RatFunc.deriv q₀ +
        (((k * (k - 1) : ℕ) : RatFunc K) / 2) * RatFunc.deriv (RatFunc.deriv p) +
        crumWronskianLogDeriv u k hk * RatFunc.deriv p -
        crumGaugeSum b k hk * (q₀ + (k : RatFunc K) * RatFunc.deriv p) +
        (crumGaugeSum b k hk ^ 2 - RatFunc.deriv (crumGaugeSum b k hk) +
          2 * RatFunc.deriv (crumWronskianLogDeriv u k hk)) * p := by rfl

/-- Generalized Crum intertwiner logarithmic weight `w_k = σ_{k-1} + υ_k - υ_{k-1}`. -/
noncomputable def crumIntertwinerWeight {n : ℕ} (b u : Fin n → RatFunc K) (k : Fin n) :
    RatFunc K :=
  crumGaugeSum b k.val k.isLt.le +
    crumWronskianLogDeriv u (k.val + 1) k.isLt -
    crumWronskianLogDeriv u k.val k.isLt.le

theorem crumIntertwinerWeight_def {n : ℕ} (b u : Fin n → RatFunc K) (k : Fin n) :
    crumIntertwinerWeight b u k =
      crumGaugeSum b k.val k.isLt.le +
        crumWronskianLogDeriv u (k.val + 1) k.isLt -
        crumWronskianLogDeriv u k.val k.isLt.le := by rfl

/-- Special-gauge (`b = 1`) Crum second-order operator
`\tilde T_k = p D^2 + \tilde q_k D + \tilde r_k`. -/
noncomputable def crumUnitOp {n : ℕ} (p q₀ r₀ : RatFunc K) (u : Fin n → RatFunc K)
    (k : Fin (n + 1)) : DiffOp K :=
  secondOrderOp p
    (crumFirstCoeff p q₀ (fun _ : Fin n ↦ 1) k.val (Nat.le_of_lt_succ k.isLt))
    (crumZeroCoeff p q₀ r₀ (fun _ : Fin n ↦ 1) u k.val (Nat.le_of_lt_succ k.isLt))

theorem crumUnitOp_def {n : ℕ} (p q₀ r₀ : RatFunc K) (u : Fin n → RatFunc K)
    (k : Fin (n + 1)) :
    crumUnitOp p q₀ r₀ u k =
      secondOrderOp p
        (crumFirstCoeff p q₀ (fun _ : Fin n ↦ 1) k.val (Nat.le_of_lt_succ k.isLt))
        (crumZeroCoeff p q₀ r₀ (fun _ : Fin n ↦ 1) u k.val (Nat.le_of_lt_succ k.isLt)) := by rfl

/-- Special-gauge (`b = 1`) Crum first-order intertwiner `\tilde A_k = D - \tilde w_k`. -/
noncomputable def crumUnitIntertwiner {n : ℕ} (u : Fin n → RatFunc K) (k : Fin n) : DiffOp K :=
  firstOrderOp 1 (crumIntertwinerWeight (fun _ : Fin n ↦ 1) u k)

theorem crumUnitIntertwiner_def {n : ℕ} (u : Fin n → RatFunc K) (k : Fin n) :
    crumUnitIntertwiner u k =
      firstOrderOp 1 (crumIntertwinerWeight (fun _ : Fin n ↦ 1) u k) := by rfl

/-- Generalized Crum second-order operator `T_k = p D^2 + q_k D + r_k`. -/
noncomputable def crumOp {n : ℕ} (p q₀ r₀ : RatFunc K) (b u : Fin n → RatFunc K)
    (k : Fin (n + 1)) : DiffOp K :=
  secondOrderOp p
    (crumFirstCoeff p q₀ b k.val (Nat.le_of_lt_succ k.isLt))
    (crumZeroCoeff p q₀ r₀ b u k.val (Nat.le_of_lt_succ k.isLt))

theorem crumOp_def {n : ℕ} (p q₀ r₀ : RatFunc K) (b u : Fin n → RatFunc K)
    (k : Fin (n + 1)) :
    crumOp p q₀ r₀ b u k =
      secondOrderOp p
        (crumFirstCoeff p q₀ b k.val (Nat.le_of_lt_succ k.isLt))
        (crumZeroCoeff p q₀ r₀ b u k.val (Nat.le_of_lt_succ k.isLt)) := by rfl

/-- Generalized Crum first-order intertwiner `A_k = b_k (D - w_k)`. -/
noncomputable def crumIntertwiner {n : ℕ} (b u : Fin n → RatFunc K) (k : Fin n) : DiffOp K :=
  firstOrderOp (b k) (crumIntertwinerWeight b u k)

theorem crumIntertwiner_def {n : ℕ} (b u : Fin n → RatFunc K) (k : Fin n) :
    crumIntertwiner b u k = firstOrderOp (b k) (crumIntertwinerWeight b u k) := by rfl

@[simp]
theorem crumUnitOp_zero {n : ℕ} (p q₀ r₀ : RatFunc K) (u : Fin n → RatFunc K) :
    crumUnitOp p q₀ r₀ u 0 = secondOrderOp p q₀ r₀ := by
  simp [crumUnitOp_def, crumFirstCoeff_def, crumZeroCoeff_def]

@[simp]
theorem crumOp_zero {n : ℕ} (p q₀ r₀ : RatFunc K) (b u : Fin n → RatFunc K) :
    crumOp p q₀ r₀ b u 0 = secondOrderOp p q₀ r₀ := by
  simp [crumOp_def, crumFirstCoeff_def, crumZeroCoeff_def]

theorem crumOp_one_gauge {n : ℕ} (p q₀ r₀ : RatFunc K) (u : Fin n → RatFunc K)
    (k : Fin (n + 1)) :
    crumOp p q₀ r₀ (fun _ ↦ 1) u k = crumUnitOp p q₀ r₀ u k := by rfl

theorem crumIntertwiner_one_gauge {n : ℕ} (u : Fin n → RatFunc K) (k : Fin n) :
    crumIntertwiner (fun _ ↦ 1) u k = crumUnitIntertwiner u k := by rfl

/-- Gauge-conjugation formula `T_k = s_k \tilde T_k s_k^{-1}` where `s_k = b_0 ⋯ b_{k-1}`. -/
theorem crumOp_eq_gauge_conj {n : ℕ} (p q₀ r₀ : RatFunc K) {b : Fin n → RatFunc K}
    (hb : ∀ j : Fin n, b j ≠ 0) (u : Fin n → RatFunc K) (k : Fin (n + 1)) :
    crumOp p q₀ r₀ b u k =
      DiffOp.C (crumGaugeProduct b k.val (Nat.le_of_lt_succ k.isLt)) *
        crumUnitOp p q₀ r₀ u k *
        DiffOp.C (crumGaugeProduct b k.val (Nat.le_of_lt_succ k.isLt))⁻¹ := by
  set s := crumGaugeProduct b k.val (Nat.le_of_lt_succ k.isLt)
  set σ := crumGaugeSum b k.val (Nat.le_of_lt_succ k.isLt)
  have hs : s ≠ 0 := crumGaugeProduct_ne_zero hb k.val (Nat.le_of_lt_succ k.isLt)
  have hσ : RatFunc.deriv s / s = σ :=
    deriv_crumGaugeProduct_div hb k.val (Nat.le_of_lt_succ k.isLt)
  have hCcomm : ∀ f g : RatFunc K, DiffOp.C f * DiffOp.C g = DiffOp.C g * DiffOp.C f := fun f g ↦ by
    rw [← DiffOp.C_mul, ← DiffOp.C_mul, mul_comm]
  have hconj2 : DiffOp.C s * (DiffOp.C p * DiffOp.D ^ 2) * DiffOp.C s⁻¹ =
      DiffOp.C p * (DiffOp.D ^ 2 - DiffOp.C (2 * σ) * DiffOp.D +
        DiffOp.C (σ ^ 2 - RatFunc.deriv σ)) := by
    calc
      DiffOp.C s * (DiffOp.C p * DiffOp.D ^ 2) * DiffOp.C s⁻¹
          = (DiffOp.C s * DiffOp.C p) * DiffOp.D ^ 2 * DiffOp.C s⁻¹ := by noncomm_ring
      _ = (DiffOp.C p * DiffOp.C s) * DiffOp.D ^ 2 * DiffOp.C s⁻¹ := by rw [hCcomm]
      _ = DiffOp.C p * (DiffOp.C s * DiffOp.D ^ 2 * DiffOp.C s⁻¹) := by noncomm_ring
      _ = DiffOp.C p * (DiffOp.D ^ 2 - DiffOp.C (2 * σ) * DiffOp.D +
            DiffOp.C (σ ^ 2 - RatFunc.deriv σ)) := by
          rw [DiffOp.C_mul_D_sq_mul_C_inv hs, hσ]
  have hconj1 : ∀ q : RatFunc K,
      DiffOp.C s * (DiffOp.C q * DiffOp.D) * DiffOp.C s⁻¹ =
        DiffOp.C q * (DiffOp.D - DiffOp.C σ) := fun q ↦ by
    calc
      DiffOp.C s * (DiffOp.C q * DiffOp.D) * DiffOp.C s⁻¹
          = (DiffOp.C s * DiffOp.C q) * DiffOp.D * DiffOp.C s⁻¹ := by noncomm_ring
      _ = (DiffOp.C q * DiffOp.C s) * DiffOp.D * DiffOp.C s⁻¹ := by rw [hCcomm]
      _ = DiffOp.C q * (DiffOp.C s * DiffOp.D * DiffOp.C s⁻¹) := by noncomm_ring
      _ = DiffOp.C q * (DiffOp.D - DiffOp.C σ) := by rw [DiffOp.C_mul_D_mul_C_inv hs, hσ]
  have hconj0 : ∀ r : RatFunc K,
      DiffOp.C s * DiffOp.C r * DiffOp.C s⁻¹ = DiffOp.C r := fun r ↦ by
    rw [hCcomm s r, mul_assoc, ← DiffOp.C_mul, mul_inv_cancel₀ hs, DiffOp.C_one, mul_one]
  set tq := crumFirstCoeff p q₀ (fun _ : Fin n ↦ 1) k.val (Nat.le_of_lt_succ k.isLt)
  set tr := crumZeroCoeff p q₀ r₀ (fun _ : Fin n ↦ 1) u k.val (Nat.le_of_lt_succ k.isLt)
  rw [crumUnitOp_def, secondOrderOp_def, mul_add, mul_add, add_mul, add_mul, hconj2, hconj1 tq,
    hconj0 tr]
  rw [crumOp_def, secondOrderOp_def]
  have htq_eq : tq = q₀ + (k.val : RatFunc K) * RatFunc.deriv p := by
    simp [tq, crumFirstCoeff_def]
  have hq_eq : crumFirstCoeff p q₀ b k.val (Nat.le_of_lt_succ k.isLt) = tq - 2 * p * σ := by
    simp [crumFirstCoeff_def, htq_eq, σ]
  have hr_eq : crumZeroCoeff p q₀ r₀ b u k.val (Nat.le_of_lt_succ k.isLt) =
      tr - σ * tq + (σ ^ 2 - RatFunc.deriv σ) * p := by
    simp only [crumZeroCoeff_def, tr, crumGaugeSum_one_gauge, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, RatFunc.deriv_zero, zero_add, zero_mul,
      htq_eq, σ]
    ring
  rw [hq_eq, hr_eq, DiffOp.C_sub, DiffOp.C_add, DiffOp.C_sub, DiffOp.C_mul, DiffOp.C_mul,
    DiffOp.C_mul, DiffOp.C_mul]
  have h2pσ : DiffOp.C (2 : RatFunc K) * DiffOp.C p * DiffOp.C σ =
      DiffOp.C p * DiffOp.C (2 * σ) := by
    rw [← DiffOp.C_mul, ← DiffOp.C_mul, ← DiffOp.C_mul]; congr 1; ring
  have hσp : DiffOp.C (σ ^ 2 - RatFunc.deriv σ) * DiffOp.C p =
      DiffOp.C p * DiffOp.C (σ ^ 2 - RatFunc.deriv σ) := hCcomm _ _
  have hσtq : DiffOp.C σ * DiffOp.C tq = DiffOp.C tq * DiffOp.C σ := hCcomm _ _
  rw [mul_sub, mul_add, mul_sub, h2pσ, hσp, hσtq]
  noncomm_ring

/-- Gauge-conjugation relation for the intertwiners:
`A_k = s_k \tilde A_k s_{k-1}^{-1}` where `s_k = b_0 ⋯ b_{k-1}`.
Notice that the right inverse factor is `s_{k-1}^{-1}`, not `s_k^{-1}`, correcting the typo in the
two-line proof of Theorem 2.7 in the source paper. -/
theorem crumIntertwiner_eq_gauge_conj {n : ℕ} {b : Fin n → RatFunc K}
    (hb : ∀ j : Fin n, b j ≠ 0) (u : Fin n → RatFunc K) (k : Fin n) :
    crumIntertwiner b u k =
      DiffOp.C (crumGaugeProduct b (k.val + 1) k.isLt) *
        crumUnitIntertwiner u k *
        DiffOp.C (crumGaugeProduct b k.val k.isLt.le)⁻¹ := by
  set s₀ := crumGaugeProduct b k.val k.isLt.le
  set σ₀ := crumGaugeSum b k.val k.isLt.le
  have hs₀ : s₀ ≠ 0 := crumGaugeProduct_ne_zero hb k.val k.isLt.le
  have hσ₀ : RatFunc.deriv s₀ / s₀ = σ₀ := deriv_crumGaugeProduct_div hb k.val k.isLt.le
  have hsucc : crumGaugeProduct b (k.val + 1) k.isLt = b k * s₀ := by
    rw [crumGaugeProduct_succ b k.val k.isLt, mul_comm]
  rw [hsucc, DiffOp.C_mul, crumUnitIntertwiner_def, firstOrderOp_def, DiffOp.C_one, one_mul]
  have hconj : DiffOp.C s₀ * (DiffOp.D - DiffOp.C (crumIntertwinerWeight (fun _ ↦ 1) u k)) *
      DiffOp.C s₀⁻¹ =
      DiffOp.D - DiffOp.C (crumIntertwinerWeight b u k) := by
    have hC_conj : DiffOp.C s₀ * DiffOp.C (crumIntertwinerWeight (fun _ ↦ 1) u k) *
        DiffOp.C s₀⁻¹ = DiffOp.C (crumIntertwinerWeight (fun _ ↦ 1) u k) := by
      rw [← DiffOp.C_mul, mul_comm s₀ _, DiffOp.C_mul, mul_assoc, ← DiffOp.C_mul,
        mul_inv_cancel₀ hs₀, DiffOp.C_one, mul_one]
    rw [mul_sub, sub_mul, DiffOp.C_mul_D_mul_C_inv hs₀, hσ₀, hC_conj]
    have hw : crumIntertwinerWeight b u k =
        σ₀ + crumIntertwinerWeight (fun _ ↦ 1) u k := by
      simp only [crumIntertwinerWeight_def, crumGaugeSum_one_gauge, zero_add, σ₀]
      ring
    rw [hw, DiffOp.C_add]
    noncomm_ring
  calc
    crumIntertwiner b u k
        = DiffOp.C (b k) * (DiffOp.D - DiffOp.C (crumIntertwinerWeight b u k)) := by
          rw [crumIntertwiner_def, firstOrderOp_def]
    _ = DiffOp.C (b k) * (DiffOp.C s₀ *
            (DiffOp.D - DiffOp.C (crumIntertwinerWeight (fun _ ↦ 1) u k)) * DiffOp.C s₀⁻¹) := by
          rw [hconj]
    _ = DiffOp.C (b k) * DiffOp.C s₀ *
          (DiffOp.D - DiffOp.C (crumIntertwinerWeight (fun _ ↦ 1) u k)) * DiffOp.C s₀⁻¹ := by
          noncomm_ring

namespace DiffOp

/-- Descending product `L_{m-1} ⋯ L_0` of a sequence of differential operators
`L : ℕ → DiffOp K`. -/
noncomputable def descendingOpProd (L : ℕ → DiffOp K) : ℕ → DiffOp K
  | 0 => 1
  | m + 1 => L m * descendingOpProd L m

@[simp]
theorem descendingOpProd_zero (L : ℕ → DiffOp K) : descendingOpProd L 0 = 1 := by rfl

@[simp]
theorem descendingOpProd_succ (L : ℕ → DiffOp K) (m : ℕ) :
    descendingOpProd L (m + 1) = L m * descendingOpProd L m := by rfl

theorem descendingOpProd_congr {L₁ L₂ : ℕ → DiffOp K} {m : ℕ}
    (h : ∀ k < m, L₁ k = L₂ k) :
    descendingOpProd L₁ m = descendingOpProd L₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [descendingOpProd_succ, descendingOpProd_succ, h m (Nat.lt_succ_self m),
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

theorem descendingOpProd_intertwine {n : ℕ} {T : Fin (n + 1) → DiffOp K}
    {A : Fin n → DiffOp K} (h : IsDarbouxChainWith T A) :
    ∀ (k : ℕ) (hk : k ≤ n),
      descendingOpProd (fun j ↦ if hj : j < n then A ⟨j, hj⟩ else 1) k * T 0 =
        T ⟨k, Nat.lt_succ_of_le hk⟩ *
          descendingOpProd (fun j ↦ if hj : j < n then A ⟨j, hj⟩ else 1) k
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' := Nat.le_of_lt hk
    have ih := descendingOpProd_intertwine h k hk'
    have hstep := h.2.2 ⟨k, hk⟩
    have hA_eq : (if hlt : k < n then A ⟨k, hlt⟩ else 1) = A ⟨k, hk⟩ := by
      split_ifs with hlt
      · rfl
      · exact False.elim (hlt hk)
    have hstep' : A ⟨k, hk⟩ * T ⟨k, Nat.lt_succ_of_le hk'⟩ =
        T ⟨k + 1, Nat.lt_succ_of_le hk⟩ * A ⟨k, hk⟩ := hstep
    rw [descendingOpProd_succ, hA_eq, mul_assoc, ih, ← mul_assoc, hstep', mul_assoc]

end DiffOp

end RationalWronskian

section AnalyticRationalWronskian

/-- Bell polynomial recurrence for logarithmic derivatives: if `φ` is `C^k` and `φ x ≠ 0`, and
`u` agrees with `φ' / φ` near `x`, then `deriv^[k] φ x = evalReal (bellDiffPoly u k) x * φ x`. -/
theorem iterate_deriv_eq_bellDiffPoly_mul {φ : ℝ → ℝ} {u : RatFunc ℝ} {x : ℝ} :
    ∀ (k : ℕ), ContDiffAt ℝ k φ x → φ x ≠ 0 →
      u.denom.eval x ≠ 0 →
      (∀ᶠ t in 𝓝 x, _root_.deriv φ t / φ t = evalReal u t) →
      _root_.deriv^[k] φ x = evalReal (bellDiffPoly u k) x * φ x
  | 0, _, _, _, _ => by simp
  | k + 1, hφ, hφx, hux, hev => by
    have hcont_u : ContinuousAt (fun t ↦ u.denom.eval t) x := Polynomial.continuousAt u.denom
    have hloc : _root_.deriv^[k] φ =ᶠ[𝓝 x] fun t ↦ evalReal (bellDiffPoly u k) t * φ t := by
      have hcd_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ k φ t :=
        (hφ.of_le (by exact_mod_cast Nat.le_succ k)).eventually
          (by exact_mod_cast WithTop.coe_ne_top)
      filter_upwards [hcd_ev, hφ.continuousAt.eventually_ne hφx, hcont_u.eventually_ne hux,
        hev.eventually_nhds] with t hφt hφtz hut hevt
      exact iterate_deriv_eq_bellDiffPoly_mul k hφt hφtz hut hevt
    have hbell_den : (bellDiffPoly u k).denom.eval x ≠ 0 := by
      clear hφ hφx hev hloc
      induction k with
      | zero => simp
      | succ k ih =>
        rw [bellDiffPoly_succ]
        exact denom_add_eval_ne_zero (denom_deriv_eval_ne_zero ih)
          (denom_mul_eval_ne_zero hux ih)
    have hd_bell := hasDerivAt_evalReal hbell_den
    have hd_φ : HasDerivAt φ (evalReal u x * φ x) x := by
      have hd0 := (hφ.differentiableAt (by simp)).hasDerivAt
      have heq0 := hev.self_of_nhds
      have heq1 : _root_.deriv φ x = evalReal u x * φ x := by
        rw [← heq0, div_mul_cancel₀ _ hφx]
      exact heq1 ▸ hd0
    have hprod := hd_bell.fun_mul hd_φ
    rw [Function.iterate_succ_apply', hloc.deriv_eq, hprod.deriv, bellDiffPoly_succ,
      evalReal_add (denom_deriv_eval_ne_zero hbell_den) (denom_mul_eval_ne_zero hux hbell_den),
      evalReal_mul hux hbell_den]
    ring

/-- Bridge between `ODE.analyticWronskian` and `wronskianRatDet` on quasi-rational
functions: `W(φ_0, ..., φ_{m-1})(x) = (∏ j, φ j x) * evalReal (wronskianRatDet u) x`. -/
theorem analyticWronskian_eq_prod_mul_evalReal_wronskianRatDet {m : ℕ}
    {φ : Fin m → ℝ → ℝ} {u : Fin m → RatFunc ℝ} {x : ℝ}
    (hφ : ∀ j : Fin m, ContDiffAt ℝ m (φ j) x)
    (hφx : ∀ j : Fin m, φ j x ≠ 0)
    (hu : ∀ j : Fin m, (u j).denom.eval x ≠ 0)
    (hlog : ∀ j : Fin m, ∀ᶠ t in 𝓝 x, _root_.deriv (φ j) t / φ j t = evalReal (u j) t) :
    ODE.analyticWronskian φ x =
      (∏ j : Fin m, φ j x) * evalReal (wronskianRatDet u) x := by
  have hbell_den : ∀ (k : ℕ) (j : Fin m), (bellDiffPoly (u j) k).denom.eval x ≠ 0 := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [bellDiffPoly_succ]
      exact denom_add_eval_ne_zero (denom_deriv_eval_ne_zero ih)
        (denom_mul_eval_ne_zero (hu j) ih)
  have hmat : ODE.analyticWronskianMatrix φ x =
      (Matrix.of fun i j ↦ evalReal (wronskianRatMatrix u i j) x) *
        Matrix.diagonal (fun j ↦ φ j x) := by
    ext i j
    simp only [ODE.analyticWronskianMatrix_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      wronskianRatMatrix_apply]
    exact iterate_deriv_eq_bellDiffPoly_mul i.val
      ((hφ j).of_le (by exact_mod_cast i.isLt.le)) (hφx j) (hu j) (hlog j)
  have heval_det : evalReal (wronskianRatDet u) x =
      (Matrix.of fun i j ↦ evalReal (wronskianRatMatrix u i j) x).det := by
    rw [wronskianRatDet_def, Matrix.det_apply, Matrix.det_apply]
    have hprod_den : ∀ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, wronskianRatMatrix u (σ i) i).denom.eval x ≠ 0 := fun σ ↦
      denom_prod_eval_ne_zero _ fun i _ ↦ hbell_den (σ i).val i
    have hsgn_den : ∀ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : RatFunc ℝ).denom.eval x ≠ 0 := fun σ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simp [h1]
      · rw [h1]; simp
    have hsgn_val : ∀ σ : Equiv.Perm (Fin m),
        evalReal (Equiv.Perm.sign σ : RatFunc ℝ) x = (Equiv.Perm.sign σ : ℝ) := fun σ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simp [h1]
      · rw [h1]; simp
    rw [evalReal_sum]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      rw [evalReal_mul (hsgn_den σ) (hprod_den σ), hsgn_val σ,
        evalReal_prod Finset.univ (f := fun i ↦ wronskianRatMatrix u (σ i) i)
          fun i _ ↦ hbell_den (σ i).val i]
      rfl
    · intro σ _
      simp only [Units.smul_def, zsmul_eq_mul]
      exact denom_mul_eval_ne_zero (hsgn_den σ) (hprod_den σ)
  rw [ODE.analyticWronskian_def, hmat, Matrix.det_mul, Matrix.det_diagonal, ← heval_det, mul_comm]

end AnalyticRationalWronskian

end Papers.arxiv_2110_04059
