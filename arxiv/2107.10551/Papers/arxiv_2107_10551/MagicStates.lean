module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Papers.arxiv_2107_10551.Defs
public import Papers.arxiv_2107_10551.NonclassicalPoly
public import Papers.arxiv_2107_10551.PolyRank

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic States and Exponentially Small Quadratic Correlation (Section 4)

This module formalizes Section 4 (and Parseval's identity from Section 2) of Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`):

## Main results

* `parseval_eq`: Parseval's identity `⟨f, g⟩ = ⟨f̂, ĝ⟩` on `𝔽_p^n` (Section 2).
* `lovett_derivative_correlation`: Lemma 4.1 (`lemma:lovett`, Lovett 2008) —
  `|⟨e(f), e(g)⟩|^4 ≤ 𝔼_{h ∈ 𝔽_p^n} |⟨e(Δ_h f), e(Δ_h g)⟩|^2`.
* `correlation_magicPoly2_pow_four`, `correlation_magicPoly3_pow_four`,
  `correlation_magicPolyOdd_pow_four`: explicit fourth-power bounds
  `|⟨e(P), e(Q)⟩|^4 ≤ ((2 p - 1) / p^2)^n` for all degree-`≤ 2` nonclassical polynomials `Q`.
* `correlation_magicPoly2_exp`, `correlation_magicPoly3_exp`, `correlation_magicPolyOdd_exp`:
  Proposition 4.2 (`prop:correlation_Tn_with_quadratic`) in exponential form
  `|⟨e(P), e(Q)⟩| ≤ 2^{-c n}` (`c > 0` depending only on `p`) for `p = 2`, `p = 3`, and `p > 3`.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Parseval's Identity (Section 2) and Lemma 4.1 (`lemma:lovett`) -/

section ParsevalAndLovett

variable {p n : ℕ} [NeZero p]

/-- Parseval's identity (Section 2): `⟨f, g⟩ = ⟨f̂, ĝ⟩` on `𝔽_p^n`. -/
theorem parseval_eq (f g : (Fin n → ZMod p) → ℂ) :
    avgInner f g = fourierInner (fourierTransform f) (fourierTransform g) := by
  have hp0 : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p))
  rw [avgInner_eq, fourierInner_eq]
  simp only [fourierTransform_eq]
  symm
  calc
    ∑ α : Fin n → ZMod p,
        (((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * phase (ZMod.toAddCircle (α ⬝ᵥ x))) *
        star (((p : ℂ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p, g y * phase (ZMod.toAddCircle (α ⬝ᵥ y)))
      = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ α : Fin n → ZMod p, ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
            f x * star (g y) * phase (ZMod.toAddCircle ((x - y) ⬝ᵥ α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hstar : star (((p : ℂ) ^ n)⁻¹ *
              ∑ y : Fin n → ZMod p, g y * phase (ZMod.toAddCircle (α ⬝ᵥ y))) =
            ((p : ℂ) ^ n)⁻¹ *
              ∑ y : Fin n → ZMod p, star (g y) * star (phase (ZMod.toAddCircle (α ⬝ᵥ y))) := by
          simp only [RCLike.star_def, map_mul, map_inv₀, map_pow, Complex.conj_natCast, map_sum]
        rw [hstar]
        calc
          (((p : ℂ) ^ n)⁻¹ * ∑ x, f x * phase (ZMod.toAddCircle (α ⬝ᵥ x))) *
              (((p : ℂ) ^ n)⁻¹ *
                ∑ y, star (g y) * star (phase (ZMod.toAddCircle (α ⬝ᵥ y))))
            = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
                ((∑ x, f x * phase (ZMod.toAddCircle (α ⬝ᵥ x))) *
                  (∑ y, star (g y) * star (phase (ZMod.toAddCircle (α ⬝ᵥ y))))) := by ring
          _ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
                ∑ x, ∑ y, f x * star (g y) * phase (ZMod.toAddCircle ((x - y) ⬝ᵥ α)) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              have hph : phase (ZMod.toAddCircle (α ⬝ᵥ x)) *
                  star (phase (ZMod.toAddCircle (α ⬝ᵥ y))) =
                  phase (ZMod.toAddCircle ((x - y) ⬝ᵥ α)) := by
                rw [← phase_sub, ← map_sub, sub_dotProduct, dotProduct_comm x α,
                  dotProduct_comm y α]
              rw [← hph]; ring
    _ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
            f x * star (g y) * ∑ α : Fin n → ZMod p, phase (ZMod.toAddCircle ((x - y) ⬝ᵥ α)) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
            f x * star (g y) * if x - y = 0 then (p : ℂ) ^ n else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_phase_dotProduct_zmod]
    _ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ x : Fin n → ZMod p, f x * star (g x) * (p : ℂ) ^ n := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx
          have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
    _ = ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, f x * star (g x) := by
        rw [← Finset.sum_mul]
        field_simp [hp0]

/-- Lemma 4.1 (`lemma:lovett`, Lovett 2008): for any `f, g : 𝔽_p^n → 𝕋`,
`|⟨e(f), e(g)⟩|^4 ≤ 𝔼_{h ∈ 𝔽_p^n} |⟨e(Δ_h f), e(Δ_h g)⟩|^2`. -/
theorem lovett_derivative_correlation (f g : (Fin n → ZMod p) → UnitAddCircle) :
    ‖avgInner (phase ∘ f) (phase ∘ g)‖ ^ 4 ≤
      ((p : ℝ) ^ n)⁻¹ *
        ∑ h : Fin n → ZMod p, ‖avgInner (phase ∘ addDeriv h f) (phase ∘ addDeriv h g)‖ ^ 2 := by
  let F : (Fin n → ZMod p) → ℂ := fun h ↦ avgInner (phase ∘ addDeriv h f) (phase ∘ addDeriv h g)
  have havg : ((p : ℂ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, F h =
      avgInner (phase ∘ f) (phase ∘ g) * star (avgInner (phase ∘ f) (phase ∘ g)) := by
    have hstar : star (avgInner (phase ∘ f) (phase ∘ g)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, star (phase (f x)) * phase (g x) := by
      simp only [avgInner_eq, Function.comp_apply, RCLike.star_def, map_mul, map_inv₀, map_pow,
        Complex.conj_natCast, map_sum, Complex.conj_conj]
    rw [hstar, avgInner_eq]
    simp only [F, avgInner_eq, Function.comp_apply]
    calc
      ((p : ℂ) ^ n)⁻¹ *
          ∑ h : Fin n → ZMod p,
            ((p : ℂ) ^ n)⁻¹ *
              ∑ x : Fin n → ZMod p, phase (addDeriv h f x) * star (phase (addDeriv h g x))
        = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ∑ x : Fin n → ZMod p, ∑ h : Fin n → ZMod p,
              (phase (f (x + h)) * star (phase (g (x + h)))) *
                (star (phase (f x)) * phase (g x)) := by
          rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
          simp only [addDeriv_apply, phase_sub, star_mul', star_star]
          ring
      _ = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
              (phase (f y) * star (phase (g y))) * (star (phase (f x)) * phase (g x)) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl)
      _ = (((p : ℂ) ^ n)⁻¹ * ∑ y : Fin n → ZMod p, phase (f y) * star (phase (g y))) *
            (((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, star (phase (f x)) * phase (g x)) := by
          have hfac :
              ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
                (phase (f y) * star (phase (g y))) * (star (phase (f x)) * phase (g x)) =
              (∑ y : Fin n → ZMod p, phase (f y) * star (phase (g y))) *
                (∑ x : Fin n → ZMod p, star (phase (f x)) * phase (g x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
          rw [hfac]; ring
  have hnorm_sq : ‖avgInner (phase ∘ f) (phase ∘ g)‖ ^ 2 =
      ‖((p : ℂ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, F h‖ := by
    rw [havg, norm_mul, norm_star, sq]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) n
  have htri : ‖avgInner (phase ∘ f) (phase ∘ g)‖ ^ 2 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ‖F h‖ := by
    rw [hnorm_sq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    gcongr
    exact norm_sum_le _ _
  have hcs : (∑ h : Fin n → ZMod p, ‖F h‖) ^ 2 ≤
      ((p : ℝ) ^ n) * ∑ h : Fin n → ZMod p, ‖F h‖ ^ 2 := by
    have hnonneg : (0 : ℝ) ≤
        ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p, (‖F a‖ - ‖F b‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand :
        ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p, (‖F a‖ - ‖F b‖) ^ 2 =
        2 * (((p : ℝ) ^ n) * ∑ a : Fin n → ZMod p, ‖F a‖ ^ 2 -
          (∑ a : Fin n → ZMod p, ‖F a‖) ^ 2) := by
      have hcard : ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
        simp [ZMod.card]
      have hsq : ∀ a b : Fin n → ZMod p,
          (‖F a‖ - ‖F b‖) ^ 2 = ‖F a‖ ^ 2 - 2 * (‖F a‖ * ‖F b‖) + ‖F b‖ ^ 2 :=
        fun a b ↦ by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  calc
    ‖avgInner (phase ∘ f) (phase ∘ g)‖ ^ 4
      = (‖avgInner (phase ∘ f) (phase ∘ g)‖ ^ 2) ^ 2 := by ring
    _ ≤ (((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ‖F h‖) ^ 2 := by
        exact pow_le_pow_left₀ (sq_nonneg _) htri 2
    _ = ((p : ℝ) ^ n)⁻¹ ^ 2 * (∑ h : Fin n → ZMod p, ‖F h‖) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ n)⁻¹ ^ 2 * (((p : ℝ) ^ n) * ∑ h : Fin n → ZMod p, ‖F h‖ ^ 2) := by
        gcongr
    _ = ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ‖F h‖ ^ 2 := by
        field_simp [hp_pos.ne']

end ParsevalAndLovett

/-! ### Separable Phase Polynomials and 1D Quadratic Exponential Sums -/

section CorrelationEngine

variable {p : ℕ} [hp : Fact p.Prime]

/-- Correlation of any function `f : 𝔽_p^n → ℂ` with `e(L)` for a degree-`≤ 1` nonclassical
polynomial `L` equals the magnitude of a single Fourier coefficient of `f` (Lemma 3.8). -/
private theorem norm_avgInner_degree_one {n : ℕ} (f : (Fin n → ZMod p) → ℂ)
    {L : (Fin n → ZMod p) → UnitAddCircle} (hL : IsNonclassicalPoly 1 L) :
    ∃ α : Fin n → ZMod p, ‖avgInner f (phase ∘ L)‖ = ‖fourierTransform f α‖ := by
  rcases nonclassical_degree_one_eq_linear_add_const hL with ⟨c, v, hLv⟩
  refine ⟨-v, ?_⟩
  have heq : avgInner f (phase ∘ L) = star (phase c) * fourierTransform f (-v) := by
    simp only [avgInner_eq, fourierTransform_eq, Function.comp_apply]
    rw [← mul_assoc, mul_comm (star (phase c)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hLv x, phase_add, star_mul', neg_dotProduct, map_neg, phase_neg]
    ring
  rw [heq, norm_mul, norm_star, norm_phase, one_mul]

/-- Unified fourth-power correlation bound for separable phase polynomials `P(x) = ∑ᵢ φ(xᵢ)`:
if every nonzero shift `a ≠ 0` gives 1D Fourier coefficients of norm squared at most `1/p`, then
`|⟨e(P), e(Q)⟩|^4 ≤ ((2 p - 1) / p^2)^n` for every degree-`≤ 2` nonclassical polynomial `Q`. -/
private theorem correlation_separable_pow_four {n : ℕ} (φ : ZMod p → UnitAddCircle)
    (h1d : ∀ (a : ZMod p), a ≠ 0 → ∀ (β : ZMod p),
      ‖((p : ℂ)⁻¹ * ∑ t : ZMod p, phase (φ (t + a) - φ t) *
        phase (ZMod.toAddCircle (β * t)))‖ ^ 2 ≤ (p : ℝ)⁻¹)
    {Q : (Fin n → ZMod p) → UnitAddCircle} (hQ : IsNonclassicalPoly 2 Q) :
    ‖avgInner (phase ∘ fun x : Fin n → ZMod p ↦ ∑ i : Fin n, φ (x i)) (phase ∘ Q)‖ ^ 4 ≤
      (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by
  set P : (Fin n → ZMod p) → UnitAddCircle := fun x ↦ ∑ i : Fin n, φ (x i)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  -- Bound each `h`-term in Lemma 4.1 by `∏ i, (if h i = 0 then 1 else p⁻¹)`
  have hterm_le : ∀ h : Fin n → ZMod p,
      ‖avgInner (phase ∘ addDeriv h P) (phase ∘ addDeriv h Q)‖ ^ 2 ≤
        ∏ i : Fin n, (if h i = 0 then (1 : ℝ) else (p : ℝ)⁻¹) := by
    intro h
    have hQ1 : IsNonclassicalPoly 1 (addDeriv h Q) := (isNonclassicalPoly_succ_iff 1 Q).mp hQ h
    rcases norm_avgInner_degree_one (phase ∘ addDeriv h P) hQ1 with ⟨α, hα⟩
    rw [hα]
    have hft_prod : fourierTransform (phase ∘ addDeriv h P) α =
        ∏ i : Fin n, ((p : ℂ)⁻¹ *
          ∑ t : ZMod p, phase (φ (t + h i) - φ t) * phase (ZMod.toAddCircle (α i * t))) := by
      rw [fourierTransform_eq]
      have hterm : ∀ x : Fin n → ZMod p,
          (phase ∘ addDeriv h P) x * phase (ZMod.toAddCircle (α ⬝ᵥ x)) =
            ∏ i : Fin n, (phase (φ (x i + h i) - φ (x i)) *
              phase (ZMod.toAddCircle (α i * x i))) := by
        intro x
        simp only [Function.comp_apply, addDeriv_apply, P, Pi.add_apply, ← Finset.sum_sub_distrib,
          dotProduct, map_sum, ← phase_add, ← Finset.sum_add_distrib]
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, phase_add, ih, Finset.prod_insert ha]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun i t ↦ phase (φ (t + h i) - φ t) *
        phase (ZMod.toAddCircle (α i * t)))]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [hft_prod, norm_prod, ← Finset.prod_pow]
    gcongr with i _
    split_ifs with hi
    · rw [hi]
      have hle1 : ‖(p : ℂ)⁻¹ * ∑ t : ZMod p,
          phase (φ (t + 0) - φ t) * phase (ZMod.toAddCircle (α i * t))‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc
          (p : ℝ)⁻¹ * ‖∑ t : ZMod p,
              phase (φ (t + 0) - φ t) * phase (ZMod.toAddCircle (α i * t))‖
            ≤ (p : ℝ)⁻¹ * ∑ t : ZMod p,
                ‖phase (φ (t + 0) - φ t) * phase (ZMod.toAddCircle (α i * t))‖ := by
              gcongr; exact norm_sum_le _ _
          _ = (p : ℝ)⁻¹ * (p : ℝ) := by
              congr 1
              simp [ZMod.card]
          _ = 1 := inv_mul_cancel₀ hp_pos.ne'
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      simpa using hsq
    · exact h1d (h i) hi (α i)
  have havg_prod :
      ((p : ℝ) ^ n)⁻¹ *
        ∑ h : Fin n → ZMod p, ∏ i : Fin n, (if h i = 0 then (1 : ℝ) else (p : ℝ)⁻¹) =
      (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod p) ↦ if a = 0 then (1 : ℝ) else (p : ℝ)⁻¹)]
    have h1d_sum :
        ∑ a : ZMod p, (if a = 0 then (1 : ℝ) else (p : ℝ)⁻¹) =
          ((2 * p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard0 : (Finset.univ.filter (fun a : ZMod p ↦ a = 0)).card = 1 := by
        have : Finset.univ.filter (fun a : ZMod p ↦ a = 0) = {0} := by
          ext a; simp
        rw [this]; simp
      have hcard_nz : (Finset.univ.filter (fun a : ZMod p ↦ ¬ a = 0)).card = p - 1 := by
        have hEq : Finset.univ.filter (fun a : ZMod p ↦ ¬ a = 0) = Finset.univ.erase 0 := by
          ext a; simp
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      rw [hcard0, hcard_nz]
      have hp1 : 1 ≤ p := hp.out.pos
      have h2p : ((2 * p - 1 : ℕ) : ℝ) = (p : ℝ) + ((p - 1 : ℕ) : ℝ) := by
        have hnat : 2 * p - 1 = p + (p - 1) := by omega
        exact_mod_cast hnat
      rw [h2p]
      field_simp [hp_pos.ne']
      simp
    rw [h1d_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← mul_pow]
    congr 1
    field_simp [hp_pos.ne']
  calc
    ‖avgInner (phase ∘ P) (phase ∘ Q)‖ ^ 4
      ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ h : Fin n → ZMod p, ‖avgInner (phase ∘ addDeriv h P) (phase ∘ addDeriv h Q)‖ ^ 2 :=
        lovett_derivative_correlation P Q
    _ ≤ ((p : ℝ) ^ n)⁻¹ *
          ∑ h : Fin n → ZMod p, ∏ i : Fin n, (if h i = 0 then (1 : ℝ) else (p : ℝ)⁻¹) := by
        gcongr with h _
        exact hterm_le h
    _ = (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := havg_prod

/-- 1D Gauss-sum norm identity for odd primes `p`: for any `A ≠ 0` in `𝔽_p`, `B, β ∈ 𝔽_p`, and
shift `c ∈ 𝕋`, the normalized exponential sum `p⁻¹ ∑_t e(c + ι(A t^2 + (B + β) t))` has squared
modulus `p⁻¹`. -/
private theorem quadratic_1d_fourier_norm_sq (hp2 : p ≠ 2) (c : UnitAddCircle)
    {A : ZMod p} (hA : A ≠ 0) (B β : ZMod p) :
    ‖((p : ℂ)⁻¹ * ∑ t : ZMod p,
      phase (c + ZMod.toAddCircle (A * t ^ 2 + B * t)) *
        phase (ZMod.toAddCircle (β * t)))‖ ^ 2 = (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Factor out the constant phase `phase c`
  let S : ℂ := (p : ℂ)⁻¹ * ∑ t : ZMod p, phase (ZMod.toAddCircle (A * t ^ 2 + (B + β) * t))
  have hfactor :
      ((p : ℂ)⁻¹ * ∑ t : ZMod p,
        phase (c + ZMod.toAddCircle (A * t ^ 2 + B * t)) * phase (ZMod.toAddCircle (β * t))) =
      phase c * S := by
    dsimp only [S]
    rw [← mul_assoc, mul_comm (phase c), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [phase_add, mul_assoc, ← phase_add, ← map_add]
    congr 3; ring
  rw [hfactor, norm_mul, norm_phase, one_mul]
  -- Compute `S * star S = p⁻¹` in `ℂ`
  have h1d_orth : ∀ u : ZMod p,
      ∑ y : ZMod p, phase (ZMod.toAddCircle (u * y)) = if u = 0 then (p : ℂ) else 0 := by
    intro u
    have h := sum_phase_dotProduct_zmod (M := p) (r := 1) (fun _ ↦ u)
    have hlhs : ∑ z : Fin 1 → ZMod p, phase (ZMod.toAddCircle ((fun _ ↦ u) ⬝ᵥ z)) =
        ∑ y : ZMod p, phase (ZMod.toAddCircle (u * y)) := by
      let e : (Fin 1 → ZMod p) ≃ ZMod p := Equiv.funUnique (Fin 1) (ZMod p)
      exact Fintype.sum_equiv e _ _ (fun z ↦ by simp [e, dotProduct])
    rw [hlhs] at h
    rw [h]
    have hiff : (fun _ : Fin 1 ↦ u) = 0 ↔ u = 0 := by
      constructor
      · intro h0; exact congrFun h0 0
      · intro hu; ext _; exact hu
    simp [hiff]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp2' := hp.out.two_le
    omega
  have hmul_star : S * star S = ((p : ℂ)⁻¹) := by
    have hstar : star S = (p : ℂ)⁻¹ *
        ∑ y : ZMod p, star (phase (ZMod.toAddCircle (A * y ^ 2 + (B + β) * y))) := by
      simp only [S, RCLike.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    rw [hstar]
    dsimp only [S]
    calc
      ((p : ℂ)⁻¹ * ∑ x : ZMod p, phase (ZMod.toAddCircle (A * x ^ 2 + (B + β) * x))) *
          ((p : ℂ)⁻¹ * ∑ y : ZMod p, star (phase (ZMod.toAddCircle (A * y ^ 2 + (B + β) * y))))
        = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
            ∑ y : ZMod p, ∑ x : ZMod p,
              phase (ZMod.toAddCircle (A * x ^ 2 + (B + β) * x - (A * y ^ 2 + (B + β) * y))) := by
          have hprod :
              (∑ x : ZMod p, phase (ZMod.toAddCircle (A * x ^ 2 + (B + β) * x))) *
                (∑ y : ZMod p, star (phase (ZMod.toAddCircle (A * y ^ 2 + (B + β) * y)))) =
              ∑ y : ZMod p, ∑ x : ZMod p,
                phase (ZMod.toAddCircle (A * x ^ 2 + (B + β) * x - (A * y ^ 2 + (B + β) * y))) := by
            rw [Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_sub, phase_sub]
          rw [← hprod]; ring
      _ = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
            ∑ y : ZMod p, ∑ z : ZMod p,
              phase (ZMod.toAddCircle (A * z ^ 2 + (B + β) * z)) *
                phase (ZMod.toAddCircle ((2 * A * z) * y)) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.addLeft y).symm _ _ fun x ↦ ?_
          rw [← phase_add, ← map_add]
          congr 2
          change A * x ^ 2 + (B + β) * x - (A * y ^ 2 + (B + β) * y) =
            A * (-y + x) ^ 2 + (B + β) * (-y + x) + 2 * A * (-y + x) * y
          ring
      _ = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
            ∑ z : ZMod p, phase (ZMod.toAddCircle (A * z ^ 2 + (B + β) * z)) *
              ∑ y : ZMod p, phase (ZMod.toAddCircle ((2 * A * z) * y)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
            ∑ z : ZMod p, phase (ZMod.toAddCircle (A * z ^ 2 + (B + β) * z)) *
              if 2 * A * z = 0 then (p : ℂ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ by rw [h1d_orth]
      _ = (p : ℂ)⁻¹ * (p : ℂ)⁻¹ * (p : ℂ) := by
          congr 1
          rw [Finset.sum_eq_single 0]
          · simp
          · intro z _ hz
            have hne : 2 * A * z ≠ 0 := mul_ne_zero (mul_ne_zero h2ne hA) hz
            simp [hne]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
      _ = (p : ℂ)⁻¹ := by field_simp [hp0]
  have hreal : ((‖S‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hns : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hns, hmul_star, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact Complex.ofReal_injective hreal

/-- Explicit exponential conversion helper: for any prime `p`,
`c = Real.log (p^2 / (2 p - 1)) / (4 * Real.log 2) > 0` satisfies
`((2 p - 1) / p^2)^n = (2 ^ (-c * n))^4`. -/
private theorem exp_decay_constant_pos :
    0 < Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * Real.log 2) := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have h2p_pos : (0 : ℝ) < ((2 * p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt1 : (1 : ℝ) < ((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ) := by
    rw [one_lt_div h2p_pos]
    have hnat : 2 * p - 1 < p ^ 2 := by
      have : 2 * p ≤ p * p := by nlinarith
      rw [sq]; omega
    exact_mod_cast hnat
  have hlog_pos : 0 < Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) := Real.log_pos hgt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private theorem pow_four_le_imp_exp_decay {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h4 : x ^ 4 ≤ (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n) :
    x ≤ (2 : ℝ) ^
      (-(Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * Real.log 2)) * (n : ℝ)) := by
  set c : ℝ := Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * Real.log 2)
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have h2p_pos : (0 : ℝ) < ((2 * p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hratio_pos : (0 : ℝ) < ((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by positivity
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrhs_pow4 : ((2 : ℝ) ^ (-c * (n : ℝ))) ^ 4 =
      (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c * (n : ℝ))) 4,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hexp : (-c * (n : ℝ)) * (4 : ℕ) =
        (n : ℝ) * Real.log (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) / Real.log 2 := by
      have hlog_inv : Real.log (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) =
          -Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      dsimp only [c]
      push_cast
      field_simp [hlog2_ne]
    rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 *
        ((n : ℝ) * Real.log (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) / Real.log 2) =
        (n : ℝ) * Real.log (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) := by
      field_simp [hlog2_ne]
    rw [hmul, mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast]
  rw [← hrhs_pow4] at h4
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by positivity
  exact (pow_le_pow_iff_left₀ hx hrhs_nn (by decide : 4 ≠ 0)).mp h4

end CorrelationEngine

/-! ### Proposition 4.2 (`prop:correlation_Tn_with_quadratic`) for All Primes `p` -/

section Proposition42

/-- Proposition 4.2 (`p = 2`, explicit fourth-power form): for every degree-`≤ 2` nonclassical
polynomial `Q : 𝔽_2^n → 𝕋`, `|⟨e(|x|/8), e(Q)⟩|^4 ≤ (3/4)^n`. -/
theorem correlation_magicPoly2_pow_four {n : ℕ}
    {Q : (Fin n → ZMod 2) → UnitAddCircle} (hQ : IsNonclassicalPoly 2 Q) :
    ‖avgInner (phase ∘ magicPoly2 n) (phase ∘ Q)‖ ^ 4 ≤ ((3 : ℝ) / 4) ^ n := by
  let φ : ZMod 2 → UnitAddCircle := fun t ↦ (((t.val : ℝ) / 8 : ℝ) : UnitAddCircle)
  have hP_eq : magicPoly2 n = fun x : Fin n → ZMod 2 ↦ ∑ i : Fin n, φ (x i) := by
    ext x
    rw [magicPoly2_apply, vecWeight_eq_sum]
    simp only [φ, ← QuotientAddGroup.mk_sum]
    congr 1
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hP_eq]
  have h1d : ∀ (a : ZMod 2), a ≠ 0 → ∀ (β : ZMod 2),
      ‖((2 : ℂ)⁻¹ * ∑ t : ZMod 2, phase (φ (t + a) - φ t) *
        phase (ZMod.toAddCircle (β * t)))‖ ^ 2 ≤ (2 : ℝ)⁻¹ := by
    intro a ha β
    have ha1 : a = 1 := by fin_cases a <;> first | exact absurd rfl ha | rfl
    subst ha1
    have hsum2 : ∀ F : ZMod 2 → ℂ, ∑ t : ZMod 2, F t = F 0 + F 1 := by
      intro F
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    rw [hsum2]
    have hφ0 : φ (0 + 1) - φ 0 = ZMod.toAddCircle (1 : ZMod 8) := by
      have h1 : (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) := rfl
      rw [h1, ZMod.toAddCircle_natCast]
      simp only [φ, zero_add, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, zero_div]
      rw [QuotientAddGroup.mk_zero, sub_zero]
      norm_num
    have hφ1 : φ (1 + 1) - φ 1 = ZMod.toAddCircle (7 : ZMod 8) := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, show (7 : ZMod 8) = -(1 : ZMod 8) by decide, map_neg]
      have h1 : (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) := rfl
      rw [h1, ZMod.toAddCircle_natCast]
      simp only [φ, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, zero_div]
      rw [QuotientAddGroup.mk_zero, zero_sub]
      norm_num
    have hph1 : phase (ZMod.toAddCircle (1 : ZMod 8)) =
        (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) + (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
      rw [phase_toAddCircle_eq_exp]
      have hval : (1 : ZMod 8).val = 1 := rfl
      rw [hval]
      have harg : (2 * Real.pi * Complex.I * ((((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) : ℂ)) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hph7 : phase (ZMod.toAddCircle (7 : ZMod 8)) =
        (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) - (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
      rw [show (7 : ZMod 8) = -(1 : ZMod 8) by decide, map_neg, phase_neg, hph1]
      simp [Complex.conj_ofReal]; ring
    have hph_z2 : phase (ZMod.toAddCircle (1 : ZMod 2)) = -1 := by
      rw [phase_toAddCircle_eq_exp]
      have hval : (1 : ZMod 2).val = 1 := rfl
      rw [hval]
      have harg : (2 * Real.pi * Complex.I * ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) : ℂ)) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [hφ0, hφ1, hph1, hph7]
    have hβ_cases : β = 0 ∨ β = 1 := by
      fin_cases β
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hβ_cases with rfl | rfl
    · simp only [mul_zero, mul_one, map_zero, phase_zero]
      have hsimpl : ((2 : ℂ)⁻¹ *
          ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) + (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I +
            ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) -
              (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I))) =
          (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) := by ring
      rw [hsimpl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    · simp only [mul_zero, mul_one, map_zero, phase_zero, hph_z2]
      have hsimpl : ((2 : ℂ)⁻¹ *
          ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) + (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I +
            ((((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) -
              (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (-1))) =
          (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [hsimpl, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by positivity)]
      norm_num
  have h := correlation_separable_pow_four (p := 2) φ h1d hQ
  have hrat : ((2 * 2 - 1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2) = (3 : ℝ) / 4 := by norm_num
  rwa [hrat] at h

/-- Proposition 4.2 (`p = 3`, explicit fourth-power form): for every degree-`≤ 2` nonclassical
polynomial `Q : 𝔽_3^n → 𝕋`, `|⟨e(|x|/9), e(Q)⟩|^4 ≤ (5/9)^n`. -/
theorem correlation_magicPoly3_pow_four {n : ℕ}
    {Q : (Fin n → ZMod 3) → UnitAddCircle} (hQ : IsNonclassicalPoly 2 Q) :
    ‖avgInner (phase ∘ magicPoly3 n) (phase ∘ Q)‖ ^ 4 ≤ ((5 : ℝ) / 9) ^ n := by
  let φ : ZMod 3 → UnitAddCircle := fun t ↦ (((t.val : ℝ) / 9 : ℝ) : UnitAddCircle)
  have hP_eq : magicPoly3 n = fun x : Fin n → ZMod 3 ↦ ∑ i : Fin n, φ (x i) := by
    ext x
    rw [magicPoly3_apply, vecWeight_eq_sum]
    simp only [φ, ← QuotientAddGroup.mk_sum]
    congr 1
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hP_eq]
  have h1d : ∀ (a : ZMod 3), a ≠ 0 → ∀ (β : ZMod 3),
      ‖((3 : ℂ)⁻¹ * ∑ t : ZMod 3, phase (φ (t + a) - φ t) *
        phase (ZMod.toAddCircle (β * t)))‖ ^ 2 ≤ (3 : ℝ)⁻¹ := by
    intro a ha β
    have hquad_a1 : ∀ t : ZMod 3,
        φ (t + 1) - φ t = (((1 : ℝ) / 9 : ℝ) : UnitAddCircle) +
          ZMod.toAddCircle ((1 : ZMod 3) * t ^ 2 + (2 : ZMod 3) * t) := by
      intro t
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases ht_cases with rfl | rfl | rfl
      · have h0v : (0 : ZMod 3).val = 0 := rfl
        have h1v : (1 : ZMod 3).val = 1 := rfl
        simp only [φ, zero_add, h0v, h1v, Nat.cast_zero, Nat.cast_one, zero_div, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, map_zero,
          QuotientAddGroup.mk_zero, sub_zero]
      · have h1v : (1 : ZMod 3).val = 1 := rfl
        have h2v : ((1 : ZMod 3) + 1).val = 2 := rfl
        have h30 : (1 : ZMod 3) * 1 ^ 2 + 2 * 1 = 0 := by decide
        simp only [φ, h1v, h2v, h30, map_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
        rw [← QuotientAddGroup.mk_sub]; congr 1; norm_num
      · have h2v : (2 : ZMod 3).val = 2 := rfl
        have h0v : ((2 : ZMod 3) + 1).val = 0 := rfl
        have hval2 : (1 : ZMod 3) * 2 ^ 2 + 2 * 2 = ((2 : ℕ) : ZMod 3) := by decide
        rw [hval2, ZMod.toAddCircle_natCast]
        simp only [φ, h2v, h0v, Nat.cast_zero, Nat.cast_ofNat, zero_div]
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, ← sub_eq_zero,
          ← QuotientAddGroup.mk_sub]
        have hval : (0 : ℝ) - 2 / 9 - (1 / 9 + 2 / 3) = (-1 : ℤ) := by norm_num
        rw [hval]; exact unitAddCircle_int_eq_zero (-1)
    have hquad_a2 : ∀ t : ZMod 3,
        φ (t + 2) - φ t = (((2 : ℝ) / 9 : ℝ) : UnitAddCircle) +
          ZMod.toAddCircle ((2 : ZMod 3) * t ^ 2 + (0 : ZMod 3) * t) := by
      intro t
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases ht_cases with rfl | rfl | rfl
      · have h0v : (0 : ZMod 3).val = 0 := rfl
        have h2v : (2 : ZMod 3).val = 2 := rfl
        simp only [φ, zero_add, h0v, h2v, Nat.cast_zero, Nat.cast_ofNat, zero_div, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, map_zero,
          QuotientAddGroup.mk_zero, sub_zero]
      · have h1v : (1 : ZMod 3).val = 1 := rfl
        have h0v : ((1 : ZMod 3) + 2).val = 0 := rfl
        have hval2 : (2 : ZMod 3) * 1 ^ 2 + 0 * 1 = ((2 : ℕ) : ZMod 3) := by decide
        rw [hval2, ZMod.toAddCircle_natCast]
        simp only [φ, h1v, h0v, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div]
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, ← sub_eq_zero,
          ← QuotientAddGroup.mk_sub]
        have hval : (0 : ℝ) - 1 / 9 - (2 / 9 + 2 / 3) = (-1 : ℤ) := by norm_num
        rw [hval]; exact unitAddCircle_int_eq_zero (-1)
      · have h2v : (2 : ZMod 3).val = 2 := rfl
        have h1v : ((2 : ZMod 3) + 2).val = 1 := rfl
        have hval2 : (2 : ZMod 3) * 2 ^ 2 + 0 * 2 = ((2 : ℕ) : ZMod 3) := by decide
        rw [hval2, ZMod.toAddCircle_natCast]
        simp only [φ, h2v, h1v, Nat.cast_one, Nat.cast_ofNat]
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, ← sub_eq_zero,
          ← QuotientAddGroup.mk_sub]
        have hval : (1 : ℝ) / 9 - 2 / 9 - (2 / 9 + 2 / 3) = (-1 : ℤ) := by norm_num
        rw [hval]; exact unitAddCircle_int_eq_zero (-1)
    have ha_cases : a = 1 ∨ a = 2 := by
      fin_cases a
      · exact absurd rfl ha
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha_cases with rfl | rfl
    · simp_rw [hquad_a1]
      exact le_of_eq (quadratic_1d_fourier_norm_sq (p := 3) (by decide)
        (((1 : ℝ) / 9 : ℝ) : UnitAddCircle) (by decide : (1 : ZMod 3) ≠ 0) 2 β)
    · simp_rw [hquad_a2]
      exact le_of_eq (quadratic_1d_fourier_norm_sq (p := 3) (by decide)
        (((2 : ℝ) / 9 : ℝ) : UnitAddCircle) (by decide : (2 : ZMod 3) ≠ 0) 0 β)
  have h := correlation_separable_pow_four (p := 3) φ h1d hQ
  have hrat : ((2 * 3 - 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) = (5 : ℝ) / 9 := by norm_num
  rwa [hrat] at h

/-- Proposition 4.2 (`p > 3`, explicit fourth-power form): for any prime `p > 3`, any univariate
cubic polynomial `P₁ ∈ 𝔽_p[X]` (`P₁.natDegree = 3`), and any degree-`≤ 2` nonclassical polynomial
`Q : 𝔽_p^n → 𝕋`, `|⟨e(P_n), e(Q)⟩|^4 ≤ ((2 p - 1) / p^2)^n`. -/
theorem correlation_magicPolyOdd_pow_four {p n : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {P₁ : Polynomial (ZMod p)} (hdeg3 : P₁.natDegree = 3)
    {Q : (Fin n → ZMod p) → UnitAddCircle} (hQ : IsNonclassicalPoly 2 Q) :
    ‖avgInner (phase ∘ magicPolyOdd p n P₁) (phase ∘ Q)‖ ^ 4 ≤
      (((2 * p - 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2)) ^ n := by
  let φ : ZMod p → UnitAddCircle := fun t ↦ ZMod.toAddCircle (P₁.eval t)
  have hP_eq : magicPolyOdd p n P₁ = fun x : Fin n → ZMod p ↦ ∑ i : Fin n, φ (x i) := by
    ext x
    rw [magicPolyOdd_apply, map_sum]
  rw [hP_eq]
  have hP1_eval : ∀ t : ZMod p,
      P₁.eval t = P₁.coeff 0 + P₁.coeff 1 * t + P₁.coeff 2 * t ^ 2 + P₁.coeff 3 * t ^ 3 := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one]
  have hc3_ne : P₁.coeff 3 ≠ 0 := by
    rw [← hdeg3]
    intro h0
    have hP0 : P₁ = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hP0, Polynomial.natDegree_zero] at hdeg3
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1d : ∀ (a : ZMod p), a ≠ 0 → ∀ (β : ZMod p),
      ‖((p : ℂ)⁻¹ * ∑ t : ZMod p, phase (φ (t + a) - φ t) *
        phase (ZMod.toAddCircle (β * t)))‖ ^ 2 ≤ (p : ℝ)⁻¹ := by
    intro a ha β
    let A : ZMod p := 3 * P₁.coeff 3 * a
    let B : ZMod p := 3 * P₁.coeff 3 * a ^ 2 + 2 * P₁.coeff 2 * a
    let C : ZMod p := P₁.coeff 3 * a ^ 3 + P₁.coeff 2 * a ^ 2 + P₁.coeff 1 * a
    have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero h3_ne hc3_ne) ha
    have hdiff : ∀ t : ZMod p,
        φ (t + a) - φ t = ZMod.toAddCircle C + ZMod.toAddCircle (A * t ^ 2 + B * t) := by
      intro t
      dsimp only [φ]
      rw [← map_sub, ← map_add]
      congr 1
      rw [hP1_eval (t + a), hP1_eval t]
      dsimp only [A, B, C]
      ring
    simp_rw [hdiff]
    exact le_of_eq (quadratic_1d_fourier_norm_sq (p := p) (by omega)
      (ZMod.toAddCircle C) hA_ne B β)
  exact correlation_separable_pow_four (p := p) φ h1d hQ

/-- Proposition 4.2 (`prop:correlation_Tn_with_quadratic`, `p = 2`): there exists `c > 0` such that
for all `n` and all degree-`≤ 2` nonclassical polynomials `Q : 𝔽_2^n → 𝕋`,
`|⟨e(|x|/8), e(Q)⟩| ≤ 2^{-c n}`. -/
theorem correlation_magicPoly2_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (Q : (Fin n → ZMod 2) → UnitAddCircle),
      IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ magicPoly2 n) (phase ∘ Q)‖ ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  refine ⟨Real.log (((2 : ℝ) ^ 2) / ((2 * 2 - 1 : ℕ) : ℝ)) / (4 * Real.log 2),
    exp_decay_constant_pos (p := 2), fun n Q hQ ↦ ?_⟩
  refine pow_four_le_imp_exp_decay (p := 2) (norm_nonneg _) ?_
  have h := correlation_magicPoly2_pow_four hQ
  have hrat : ((2 * 2 - 1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2) = (3 : ℝ) / 4 := by norm_num
  rwa [hrat]

/-- Proposition 4.2 (`prop:correlation_Tn_with_quadratic`, `p = 3`): there exists `c > 0` such that
for all `n` and all degree-`≤ 2` nonclassical polynomials `Q : 𝔽_3^n → 𝕋`,
`|⟨e(|x|/9), e(Q)⟩| ≤ 2^{-c n}`. -/
theorem correlation_magicPoly3_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (Q : (Fin n → ZMod 3) → UnitAddCircle),
      IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ magicPoly3 n) (phase ∘ Q)‖ ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  refine ⟨Real.log (((3 : ℝ) ^ 2) / ((2 * 3 - 1 : ℕ) : ℝ)) / (4 * Real.log 2),
    exp_decay_constant_pos (p := 3), fun n Q hQ ↦ ?_⟩
  refine pow_four_le_imp_exp_decay (p := 3) (norm_nonneg _) ?_
  have h := correlation_magicPoly3_pow_four hQ
  have hrat : ((2 * 3 - 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2) = (5 : ℝ) / 9 := by norm_num
  rwa [hrat]

/-- Proposition 4.2 (`prop:correlation_Tn_with_quadratic`, `p > 3`): for any prime `p > 3`, there
exists `c > 0` depending only on `p` such that for all `n`, every univariate cubic `P₁ ∈ 𝔽_p[X]`
(`P₁.natDegree = 3`), and every degree-`≤ 2` nonclassical polynomial `Q : 𝔽_p^n → 𝕋`,
`|⟨e(P_n), e(Q)⟩| ≤ 2^{-c n}`. -/
theorem correlation_magicPolyOdd_exp {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (P₁ : Polynomial (ZMod p)), P₁.natDegree = 3 →
      ∀ (Q : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPoly 2 Q →
      ‖avgInner (phase ∘ magicPolyOdd p n P₁) (phase ∘ Q)‖ ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  refine ⟨Real.log (((p : ℝ) ^ 2) / ((2 * p - 1 : ℕ) : ℝ)) / (4 * Real.log 2),
    exp_decay_constant_pos (p := p), fun n P₁ hdeg3 Q hQ ↦ ?_⟩
  exact pow_four_le_imp_exp_decay (p := p) (norm_nonneg _)
    (correlation_magicPolyOdd_pow_four hp3 hdeg3 hQ)

end Proposition42

end Papers.arxiv_2107_10551

end
