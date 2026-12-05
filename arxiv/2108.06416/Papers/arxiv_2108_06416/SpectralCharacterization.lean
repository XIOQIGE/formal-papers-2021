module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.DichotomySpectrum
public import Papers.arxiv_2108_06416.SpectralDecomposition

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2108_06416.Injectivity

/-!
# Spectral Characterization, Counterexamples & Constant Matrices (`arXiv:2108.06416v8`)

Formalization of the spectral results and witnesses from Section 2.3 of `arXiv:2108.06416v8`:

1. **Proposition 3 (`\label{espectro}`) witnesses under half nonuniform bounded growth**:
   under half nonuniform bounded growth alone, the nonuniform dichotomy spectrum can be empty
   (`A(t) = -2 t`, `prop3_half_bounded_growth_empty_spectrum`, refuting `0 < m ≤ n`), and when
   the first spectral interval is compact (`[0, 0]`), the left-gap projector `P₁` can be nonzero
   (`A(t) = diag(-2 t, 0)`, `prop3_half_bounded_growth_nonzero_first_projector`).
2. **Proposition 4 (`\label{SPEST}`) and bounded-growth necessity**:
   equivalence `IsNUES A ↔ nonuniformSpectrum A ⊆ Iio 0` under half nonuniform bounded growth
   (`isNUES_iff_nonuniformSpectrum_subset_Iio_zero`), together with the counterexample `A(t) = 2 t`
   without bounded growth (`prop4_without_bounded_growth_counterexample`).
3. **Constant-matrix dichotomy spectrum**:
   coincidence of `nonuniformSpectrum` for `x' = M x` (and any `x' = L x`) with the real parts of
   the complex eigenvalues (`nonuniformSpectrum_const_matrix`, `nonuniformSpectrum_const_clm`).

## Main declarations

* `Papers.«arxiv-2108.06416».prop3_half_bounded_growth_empty_spectrum`,
  `Papers.«arxiv-2108.06416».prop3_half_bounded_growth_nonzero_first_projector`,
  `Papers.«arxiv-2108.06416».isNUES_iff_nonuniformSpectrum_subset_Iio_zero`,
  `Papers.«arxiv-2108.06416».prop4_without_bounded_growth_counterexample`,
  `Papers.«arxiv-2108.06416».nonuniformSpectrum_const_matrix`,
  `Papers.«arxiv-2108.06416».mem_nonuniformSpectrum_const_matrix_iff`,
  `Papers.«arxiv-2108.06416».nonuniformSpectrum_const_clm`,
  `Papers.«arxiv-2108.06416».mem_nonuniformSpectrum_const_clm_iff`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §2.3, lines 468–517):
  `\label{espectro}`, `\label{SPEST}`, and the constant-matrix spectrum property.

## Formalization Notes

* Under half nonuniform bounded growth alone, Proposition 3 (`main.tex:484–497`) asserts
  `0 < m ≤ n`, which fails when `m = 0` (`Σ(A) = ∅`), as witnessed by
  `prop3_half_bounded_growth_empty_spectrum`. Additionally,
  `prop3_half_bounded_growth_nonzero_first_projector` exhibits a half-bounded-growth system
  `A(t) = diag(-2 t, 0)` with compact spectrum `{0}` and nonzero left-gap projector `P₁ ≠ 0`
  (`rank P₁ = 1`), contrasting with the `P₁ = 0` property under two-sided nonuniform bounded
  growth (`prop3_spectral_decomposition_of_twoSidedBoundedGrowth`).
* Proposition 4 (`\label{SPEST}`, `main.tex:505–509`) omits the half nonuniform bounded growth
  hypothesis (`A(t) = 2 t` has `Σ(A) = ∅ ⊆ (-∞, 0)` yet fails `IsNUES`,
  `prop4_without_bounded_growth_counterexample`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory NormedSpace Polynomial Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Bounded-Trajectory Decay Lemma and Explicit Propagator Helpers -/

section Helpers

private lemma tendsto_zero_of_bounded_linEvol_of_hasNUED {n : ℕ} {A P : ℝ → Op n} {K α ε R : ℝ}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hP : HasNUEDOnWith A (Ici 0) P K α ε)
    (v₀ : Euc n) (hbnd : ∀ t : ℝ, 0 ≤ t → ‖linEvol A t 0 v₀‖ ≤ R) :
    Tendsto (fun t ↦ linEvol A t 0 v₀) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hα, _, hεα, hcomm, hfwd, hbwd⟩ := hasNUEDOnWith_iff.mp hP
  let q₀ : Euc n := (ContinuousLinearMap.id ℝ (Euc n) - P 0) v₀
  have hq0_eq : q₀ = 0 := by
    refine eq_zero_of_norm_le_const_mul_exp q₀ (C := K * max R 0) (c := α - ε) (t₀ := 0)
      (sub_pos.mpr hεα) fun t ht ↦ ?_
    have hinv : ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ (Euc n) - P t))
        (linEvol A t 0 v₀) = q₀ := by
      have hsub_comm : (ContinuousLinearMap.id ℝ (Euc n) - P t).comp (linEvol A t 0) =
          (linEvol A t 0).comp (ContinuousLinearMap.id ℝ (Euc n) - P 0) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hcomm t ht 0 le_rfl]
      change ((linEvol A 0 t).comp ((ContinuousLinearMap.id ℝ (Euc n) - P t).comp
        (linEvol A t 0))) v₀ = q₀
      rw [hsub_comm, ← ContinuousLinearMap.comp_assoc, linEvol_comp_self hA le_rfl ht,
        ContinuousLinearMap.id_comp]
    rw [← hinv]
    have h1 := ((linEvol A 0 t).comp (ContinuousLinearMap.id ℝ (Euc n) - P t)).le_opNorm
      (linEvol A t 0 v₀)
    have h2 := mul_le_mul (hbwd 0 le_rfl t ht ht)
      ((hbnd t ht).trans (le_max_left R 0)) (norm_nonneg _)
      (mul_nonneg (by linarith [hasNUEDOnWith_iff.mp hP |>.2.2.1]) (Real.exp_nonneg _))
    refine (h1.trans h2).trans_eq ?_
    rw [sub_zero, show -α * t + ε * t = -(α - ε) * t by ring]; ring
  have hPv0 : P 0 v₀ = v₀ := by
    dsimp only [q₀] at hq0_eq
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hq0_eq
    exact hq0_eq.symm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_mul_exp_neg_mul_atTop (K * ‖v₀‖) hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hev : linEvol A t 0 v₀ = ((linEvol A t 0).comp (P 0)) v₀ := by
    change linEvol A t 0 v₀ = linEvol A t 0 (P 0 v₀); rw [hPv0]
  rw [hev]
  calc ‖((linEvol A t 0).comp (P 0)) v₀‖
      ≤ ‖(linEvol A t 0).comp (P 0)‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (-α * (t - 0) + ε * 0)) * ‖v₀‖ :=
        mul_le_mul_of_nonneg_right (hfwd t ht 0 le_rfl ht) (norm_nonneg v₀)
    _ = K * ‖v₀‖ * Real.exp (-α * t) := by
        rw [sub_zero, mul_zero, add_zero]; ring

private lemma linEvol_smul_id_eq {n : ℕ} {c g : ℝ → ℝ}
    (hc : LocallyIntegrableOn (fun t ↦ c t • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) volume)
    (hg : ∀ u : ℝ, HasDerivAt g (c u) u) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol (fun τ ↦ c τ • ContinuousLinearMap.id ℝ (Euc n)) t s =
      Real.exp (g t - g s) • ContinuousLinearMap.id ℝ (Euc n) := by
  ext1 v
  symm
  refine eq_linEvol_of_hasDerivAt hc hs (x := fun r ↦ Real.exp (g r - g s) • v)
    (by simp) (fun u ↦ ?_) ht
  refine (((hg u).sub_const (g s)).exp.smul_const v).congr_deriv ?_
  change _ = c u • (Real.exp (g u - g s) • v)
  rw [smul_smul, mul_comm]

private lemma quad_sub_linear_bound {t s lam α : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    -(t ^ 2 - s ^ 2) - lam * (t - s) ≤ -α * (t - s) + (max (α - lam) 0) ^ 2 := by
  have h1 : -(t ^ 2 - s ^ 2) - lam * (t - s) - (-α * (t - s)) =
      (t - s) * ((α - lam) - (t + s)) := by ring
  suffices h : (t - s) * ((α - lam) - (t + s)) ≤ (max (α - lam) 0) ^ 2 by linarith
  by_cases hbig : max (α - lam) 0 ≤ t + s
  · have hle0 : α - lam - (t + s) ≤ 0 := by linarith [le_max_left (α - lam) 0]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hle0).trans (sq_nonneg _)
  · have hlt : t + s < max (α - lam) 0 := lt_of_not_ge hbig
    have hpos : 0 < α - lam := by
      by_contra hnp
      have hm : max (α - lam) 0 = 0 := max_eq_right (not_lt.mp hnp)
      linarith
    have hm_eq : max (α - lam) 0 = α - lam := max_eq_left hpos.le
    rw [hm_eq] at hlt ⊢
    have hts_le : t - s ≤ α - lam := by linarith
    have hrem_le : α - lam - (t + s) ≤ α - lam := by linarith
    by_cases hrem_nn : 0 ≤ α - lam - (t + s)
    · exact mul_le_mul hts_le hrem_le hrem_nn hpos.le |>.trans_eq (sq _).symm
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst)
        (le_of_not_ge hrem_nn)).trans (sq_nonneg _)

private lemma quad_neg_add_linear_bound {t s lam α : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    (t ^ 2 - s ^ 2) - lam * (t - s) ≤ -α * (s - t) + (max (α + lam) 0) ^ 2 := by
  have h1 : (t ^ 2 - s ^ 2) - lam * (t - s) - (-α * (s - t)) =
      (s - t) * ((α + lam) - (t + s)) := by ring
  suffices h : (s - t) * ((α + lam) - (t + s)) ≤ (max (α + lam) 0) ^ 2 by linarith
  by_cases hbig : max (α + lam) 0 ≤ t + s
  · have hle0 : α + lam - (t + s) ≤ 0 := by linarith [le_max_left (α + lam) 0]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) hle0).trans (sq_nonneg _)
  · have hlt : t + s < max (α + lam) 0 := lt_of_not_ge hbig
    have hpos : 0 < α + lam := by
      by_contra hnp
      have hm : max (α + lam) 0 = 0 := max_eq_right (not_lt.mp hnp)
      linarith
    have hm_eq : max (α + lam) 0 = α + lam := max_eq_left hpos.le
    rw [hm_eq] at hlt ⊢
    have hst_le : s - t ≤ α + lam := by linarith
    have hrem_le : α + lam - (t + s) ≤ α + lam := by linarith
    by_cases hrem_nn : 0 ≤ α + lam - (t + s)
    · exact mul_le_mul hst_le hrem_le hrem_nn hpos.le |>.trans_eq (sq _).symm
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts)
        (le_of_not_ge hrem_nn)).trans (sq_nonneg _)

end Helpers

/-! ### 2. Proposition 3 (`\label{espectro}`) Counterexamples under Half Bounded Growth -/

section PropThreeCounterexamples

/-- **Proposition 3 (`\label{espectro}`) witness (`m = 0`)**: under half nonuniform bounded growth
alone, the nonuniform dichotomy spectrum can be empty. Specifically, `A(t) = (-2 t) • id` on `ℝ¹`
is locally integrable, has half nonuniform bounded growth, and satisfies `nonuniformSpectrum A = ∅`.
-/
theorem prop3_half_bounded_growth_empty_spectrum :
    let A : ℝ → Op 1 := fun t ↦ (-2 * t) • ContinuousLinearMap.id ℝ (Euc 1)
    LocallyIntegrableOn A (Ici 0) volume ∧
      HasHalfNonuniformBoundedGrowth A ∧ nonuniformSpectrum A = ∅ := by
  let A : ℝ → Op 1 := fun t ↦ (-2 * t) • ContinuousLinearMap.id ℝ (Euc 1)
  have hA_cont : Continuous A := by unfold A; fun_prop
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    hA_cont.continuousOn.locallyIntegrableOn measurableSet_Ici
  have hlin_A : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
      linEvol A t s = Real.exp (-(t ^ 2 - s ^ 2)) • ContinuousLinearMap.id ℝ (Euc 1) := by
    intro t s ht hs
    have hd : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ -(r ^ 2)) (-2 * u) u := fun u ↦ by
      refine (hasDerivAt_pow 2 u).neg.congr_deriv ?_; ring
    simpa only [sub_neg_eq_add, neg_add_rev, add_comm] using
      (linEvol_smul_id_eq hA_loc hd ht hs).trans (by congr 2; ring)
  have hbnd : HasHalfNonuniformBoundedGrowth A := by
    refine hasHalfNonuniformBoundedGrowth_iff.mpr ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    intro t s hs hst
    rw [hlin_A (hs.trans hst) hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      zero_mul, zero_mul, add_zero, Real.exp_zero, one_mul]
    have hexp : Real.exp (-(t ^ 2 - s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-(t ^ 2 - s ^ 2)) * ‖ContinuousLinearMap.id ℝ (Euc 1)‖
        ≤ Real.exp (-(t ^ 2 - s ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
      _ = Real.exp (-(t ^ 2 - s ^ 2)) := mul_one _
      _ ≤ 1 := hexp
  have hemp : nonuniformSpectrum A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro lam hlam
    rw [mem_nonuniformSpectrum_iff] at hlam
    apply hlam
    let K : ℝ := Real.exp ((max (1 - lam) 0) ^ 2)
    refine admitsNUED_iff.mpr ⟨fun _ ↦ ContinuousLinearMap.id ℝ (Euc 1), K, 1, 0, ?_⟩
    rw [← isNUESOnWith_iff_hasNUEDOnWith_id, isNUESOnWith_iff]
    refine ⟨Subset.rfl, Real.one_le_exp (sq_nonneg _), zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intro t ht s hs hst
    rw [linEvol_sub_smul_id hA_loc lam ht hs, hlin_A ht hs, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), zero_mul,
      add_zero, neg_one_mul]
    have hmul_id : ‖ContinuousLinearMap.id ℝ (Euc 1)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc Real.exp (-lam * (t - s)) * Real.exp (-(t ^ 2 - s ^ 2)) *
          ‖ContinuousLinearMap.id ℝ (Euc 1)‖
        ≤ Real.exp (-lam * (t - s)) * Real.exp (-(t ^ 2 - s ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hmul_id (by positivity)
      _ = Real.exp (-(t ^ 2 - s ^ 2) - lam * (t - s)) := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 : ℝ) * (t - s) + (max (1 - lam) 0) ^ 2) :=
          Real.exp_le_exp.mpr (quad_sub_linear_bound hs hst)
      _ = K * Real.exp (-(t - s)) := by
          dsimp only [K]; rw [← Real.exp_add]; congr 1; ring
  exact ⟨hA_loc, hbnd, hemp⟩

private lemma norm_diag2_le (a b : ℝ) (v : Euc 2) :
    ‖WithLp.toLp 2 ![a * v 0, b * v 1]‖ ≤ max |a| |b| * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_iff.mpr (Or.inl (abs_nonneg _)))
    (norm_nonneg _)), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have ha2 : a ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
  have hb2 : b ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
  have h1 : (a * v 0) ^ 2 = a ^ 2 * v 0 ^ 2 := by ring
  have h2 : (b * v 1) ^ 2 = b ^ 2 * v 1 ^ 2 := by ring
  rw [h1, h2]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- **Proposition 3 (`\label{espectro}`) witness (`P₁ ≠ 0` under compact `[a₁, b₁]`)**: for the
diagonal system `A(t) = diag(-2 t, 0)` on `ℝ²`, `A` has half nonuniform bounded growth, its spectrum
consists of the single compact interval `{0} = [0, 0]`, yet on the left gap `(-∞, 0)` every NUED
projector `P` has rank `1 ≠ 0` (`P 0 ≠ 0`). -/
theorem prop3_half_bounded_growth_nonzero_first_projector :
    let A : ℝ → Op 2 := fun t ↦ matrixToEuclideanCLM (Matrix.diagonal ![-2 * t, 0])
    LocallyIntegrableOn A (Ici 0) volume ∧
      HasHalfNonuniformBoundedGrowth A ∧ nonuniformSpectrum A = ({0} : Set ℝ) ∧
      (∀ lam : ℝ, lam < 0 → ∃ P : ℝ → Op 2,
        HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc 2)) P) ∧
      (∀ lam : ℝ, lam < 0 → ∀ P : ℝ → Op 2,
        HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc 2)) P →
        Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = 1 ∧ P 0 ≠ 0) := by
  let P₀ : Op 2 := matrixToEuclideanCLM (Matrix.diagonal ![1, 0])
  let A : ℝ → Op 2 := fun t ↦ matrixToEuclideanCLM (Matrix.diagonal ![-2 * t, 0])
  have hP₀_apply : ∀ v : Euc 2, P₀ v = WithLp.toLp 2 ![v 0, 0] := fun v ↦ by
    ext i; fin_cases i <;>
      simp [P₀, matrixToEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hA_eq : A = fun t ↦ (-2 * t) • P₀ := by
    ext t v i; fin_cases i <;>
      simp [A, P₀, matrixToEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hA_apply : ∀ t (v : Euc 2),
      A t v = WithLp.toLp 2 ![(-2 * t) * v 0, (0 : ℝ)] := fun t v ↦ by
    ext i; fin_cases i <;> simp [hA_eq, hP₀_apply]
  have hA_cont : Continuous A := by rw [hA_eq]; fun_prop
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    hA_cont.continuousOn.locallyIntegrableOn measurableSet_Ici
  have hlin_A : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ v : Euc 2,
      linEvol A t s v = WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * v 0, v 1] := by
    intro t s ht hs v
    symm
    refine eq_linEvol_of_hasDerivAt hA_loc hs
      (x := fun r ↦ WithLp.toLp 2 ![Real.exp (-(r ^ 2 - s ^ 2)) * v 0, v 1])
      (by ext i; fin_cases i <;> simp) (fun u ↦ ?_) ht
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    let e1 : Euc 2 := EuclideanSpace.single 1 1
    have hcurve : (fun r ↦ WithLp.toLp 2 ![Real.exp (-(r ^ 2 - s ^ 2)) * v 0, v 1]) =
        fun r ↦ (Real.exp (-(r ^ 2 - s ^ 2)) * v 0) • e0 + v 1 • e1 := by
      ext r i; fin_cases i <;> simp [e0, e1, EuclideanSpace.single]
    rw [hcurve]
    have hd_r : HasDerivAt (fun r ↦ Real.exp (-(r ^ 2 - s ^ 2)) * v 0)
        ((-2 * u * Real.exp (-(u ^ 2 - s ^ 2))) * v 0) u := by
      have hp : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 - s ^ 2)) (-2 * u) u := by
        refine (((hasDerivAt_pow 2 u).sub_const _).neg).congr_deriv ?_; ring
      simpa [mul_assoc] using (hp.exp.mul_const (v 0)).congr_deriv (by ring)
    refine ((hd_r.smul_const e0).add (hasDerivAt_const u (v 1 • e1))).congr_deriv ?_
    ext i
    fin_cases i
    · simp [e0, EuclideanSpace.single, hA_apply]; ring
    · simp [e0, EuclideanSpace.single, hA_apply]
  have hbnd : HasHalfNonuniformBoundedGrowth A := by
    refine hasHalfNonuniformBoundedGrowth_iff.mpr ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    intro t s hs hst
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hlin_A (hs.trans hst) hs v, zero_mul, zero_mul, add_zero, Real.exp_zero, mul_one,
      one_mul]
    have hexp : |Real.exp (-(t ^ 2 - s ^ 2))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hvec : WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * v 0, v 1] =
        WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * v 0, (1 : ℝ) * v 1] := by simp
    rw [hvec]
    exact (norm_diag2_le _ _ v).trans (mul_le_of_le_one_left (norm_nonneg v)
      (max_le hexp (by norm_num)))
  have hP₀_idem : IsIdempotentElem P₀ := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
    ext v i; fin_cases i <;> simp [hP₀_apply]
  have hP₀_comm : ∀ lam t s : ℝ, 0 ≤ t → 0 ≤ s →
      P₀.comp (linEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc 2)) t s) =
        (linEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc 2)) t s).comp P₀ := by
    intro lam t s ht hs
    ext v i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      linEvol_sub_smul_id hA_loc lam ht hs, smul_apply, smul_apply, hlin_A ht hs,
      hlin_A ht hs, hP₀_apply, hP₀_apply]
    fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]
  have hP₀_rk : Module.finrank ℝ (LinearMap.range P₀.toLinearMap) = 1 := by
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    let e1 : Euc 2 := EuclideanSpace.single 1 1
    have he0_mem : e0 ∈ LinearMap.range P₀.toLinearMap := ⟨e0, by
      ext i; fin_cases i <;> simp [hP₀_apply, e0, EuclideanSpace.single]⟩
    have he1_ker : e1 ∈ LinearMap.ker P₀.toLinearMap := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [hP₀_apply, e1, EuclideanSpace.single]
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have := congrArg (fun x : Euc 2 ↦ x 0) h; simp [e0, EuclideanSpace.single] at this
    have he1_ne : e1 ≠ 0 := fun h ↦ by
      have := congrArg (fun x : Euc 2 ↦ x 1) h; simp [e1, EuclideanSpace.single] at this
    have hr1 : 1 ≤ Module.finrank ℝ (LinearMap.range P₀.toLinearMap) :=
      Module.finrank_pos_iff.mpr ((nontrivial_iff_exists_ne 0).mpr
        ⟨⟨e0, he0_mem⟩, by simp [he0_ne]⟩)
    have hk1 : 1 ≤ Module.finrank ℝ (LinearMap.ker P₀.toLinearMap) :=
      Module.finrank_pos_iff.mpr ((nontrivial_iff_exists_ne 0).mpr
        ⟨⟨e1, he1_ker⟩, by simp [he1_ne]⟩)
    have hsum := LinearMap.finrank_range_add_finrank_ker P₀.toLinearMap
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  have hneg : ∀ lam : ℝ, lam < 0 →
      HasNUED (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc 2)) (fun _ ↦ P₀) := by
    intro lam hlam
    let α : ℝ := min 1 (-lam)
    have hα : 0 < α := lt_min zero_lt_one (neg_pos.mpr hlam)
    let K : ℝ := Real.exp ((max (α - lam) 0) ^ 2)
    have hK : 1 ≤ K := Real.one_le_exp (sq_nonneg _)
    refine hasNUED_iff.mpr ⟨K, α, 0, hasNUEDOnWith_iff.mpr
      ⟨Subset.rfl, fun _ _ ↦ hP₀_idem, hK, hα, le_rfl, hα,
        fun t ht s hs ↦ hP₀_comm lam t s ht hs, fun t ht s hs hst ↦ ?_,
        fun t ht s hs hts ↦ ?_⟩⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, linEvol_sub_smul_id hA_loc lam ht hs,
        smul_apply, hP₀_apply, hlin_A ht hs, zero_mul, add_zero]
      have hvec : Real.exp (-lam * (t - s)) •
            WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * (WithLp.toLp 2 ![v 0, (0 : ℝ)]) 0,
              (WithLp.toLp 2 ![v 0, (0 : ℝ)]) 1] =
          WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2) - lam * (t - s)) * v 0, (0 : ℝ) * v 1] := by
        ext i; fin_cases i
        · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        · simp
      rw [hvec]
      have hnorm0 : |Real.exp (-(t ^ 2 - s ^ 2) - lam * (t - s))| ≤
          K * Real.exp (-α * (t - s)) := by
        rw [abs_of_pos (Real.exp_pos _)]
        dsimp only [K]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr ((quad_sub_linear_bound hs hst).trans_eq (add_comm _ _))
      exact (norm_diag2_le _ _ v).trans (mul_le_mul_of_nonneg_right
        (max_le hnorm0 (by simp only [abs_zero]; positivity)) (norm_nonneg v))
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hqv : (ContinuousLinearMap.id ℝ (Euc 2) - P₀) v = WithLp.toLp 2 ![0, v 1] := by
        ext j; fin_cases j <;> simp [hP₀_apply]
      rw [ContinuousLinearMap.comp_apply, linEvol_sub_smul_id hA_loc lam ht hs,
        smul_apply, hqv, hlin_A ht hs, zero_mul, add_zero]
      have hvec : Real.exp (-lam * (t - s)) •
            WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * (WithLp.toLp 2 ![(0 : ℝ), v 1]) 0,
              (WithLp.toLp 2 ![(0 : ℝ), v 1]) 1] =
          WithLp.toLp 2 ![(0 : ℝ) * v 0, Real.exp (lam * (s - t)) * v 1] := by
        ext i; fin_cases i
        · simp
        · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
          congr 2; ring
      rw [hvec]
      have hnorm1 : |Real.exp (lam * (s - t))| ≤ K * Real.exp (-α * (s - t)) := by
        rw [abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (lam * (s - t)) ≤ Real.exp (-α * (s - t)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hts))
          linarith [min_le_right (1 : ℝ) (-lam)]
        exact h1.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hK)
      exact (norm_diag2_le _ _ v).trans (mul_le_mul_of_nonneg_right
        (max_le (by simp only [abs_zero]; positivity) hnorm1) (norm_nonneg v))
  have hpos : ∀ lam : ℝ, 0 < lam → lam ∉ nonuniformSpectrum A := by
    intro lam hlam hmem
    rw [mem_nonuniformSpectrum_iff, admitsNUED_iff] at hmem
    apply hmem
    refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ (Euc 2), 1, lam, 0, ?_⟩
    rw [← isNUESOnWith_iff_hasNUEDOnWith_id, isNUESOnWith_iff]
    refine ⟨Subset.rfl, le_rfl, hlam, le_rfl, hlam, fun t ht s hs hst ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [linEvol_sub_smul_id hA_loc lam ht hs, smul_apply, hlin_A ht hs,
      zero_mul, add_zero, one_mul]
    have hvec : Real.exp (-lam * (t - s)) •
          WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2)) * v 0, v 1] =
        WithLp.toLp 2 ![Real.exp (-(t ^ 2 - s ^ 2) - lam * (t - s)) * v 0,
          Real.exp (-lam * (t - s)) * v 1] := by
      ext i; fin_cases i
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp [PiLp.smul_apply, smul_eq_mul]
    rw [hvec]
    have h0 : |Real.exp (-(t ^ 2 - s ^ 2) - lam * (t - s))| ≤ Real.exp (-lam * (t - s)) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs])
    have h1 : |Real.exp (-lam * (t - s))| ≤ Real.exp (-lam * (t - s)) := by
      rw [abs_of_pos (Real.exp_pos _)]
    exact (norm_diag2_le _ _ v).trans (mul_le_mul_of_nonneg_right (max_le h0 h1) (norm_nonneg v))
  have hzero : (0 : ℝ) ∈ nonuniformSpectrum A := by
    rw [mem_nonuniformSpectrum_iff, admitsNUED_iff]
    rintro ⟨P, K, α, ε, hP⟩
    have hsub0 : (fun t ↦ A t - (0 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) = A := by
      funext t; simp
    rw [hsub0] at hP
    let e1 : Euc 2 := EuclideanSpace.single 1 1
    have he1_norm : ‖e1‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
    have he1_ev : ∀ t : ℝ, 0 ≤ t → linEvol A t 0 e1 = e1 := fun t ht ↦ by
      rw [hlin_A ht le_rfl]
      ext i; fin_cases i <;> simp [e1, EuclideanSpace.single]
    have htend := tendsto_zero_of_bounded_linEvol_of_hasNUED hA_loc hP e1 (R := 1) fun t ht ↦ by
      rw [he1_ev t ht, he1_norm]
    have hconst : Tendsto (fun t : ℝ ↦ linEvol A t 0 e1) atTop (𝓝 e1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (he1_ev t ht).symm)
    have he1_zero : e1 = 0 := tendsto_nhds_unique hconst htend
    have := congrArg norm he1_zero
    rw [he1_norm, norm_zero] at this
    norm_num at this
  have hspec : nonuniformSpectrum A = ({0} : Set ℝ) := by
    ext lam
    simp only [mem_singleton_iff]
    constructor
    · intro hmem
      rcases lt_trichotomy lam 0 with hlt | rfl | hgt
      · exfalso
        exact (mem_nonuniformSpectrum_iff.mp hmem) (admitsNUED_iff.mpr
          (hasNUED_iff.mp (hneg lam hlt) |> fun ⟨K, α, ε, h⟩ ↦ ⟨fun _ ↦ P₀, K, α, ε, h⟩))
      · rfl
      · exact absurd hmem (hpos lam hgt)
    · rintro rfl; exact hzero
  refine ⟨hA_loc, hbnd, hspec, fun lam hlam ↦ ⟨fun _ ↦ P₀, hneg lam hlam⟩,
    fun lam hlam P hP ↦ ?_⟩
  have hrk : Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = 1 := by
    have heq := finrank_range_eq_of_hasNUEDOn_same hA_loc
      (hasNUEDOn_iff.mpr (hasNUED_iff.mp hP)) (hasNUEDOn_iff.mpr (hasNUED_iff.mp (hneg lam hlam)))
    exact heq.trans hP₀_rk
  refine ⟨hrk, fun h0 ↦ ?_⟩
  rw [h0] at hrk
  change Module.finrank ℝ (LinearMap.range (0 : Euc 2 →ₗ[ℝ] Euc 2)) = 1 at hrk
  rw [LinearMap.range_zero, finrank_bot] at hrk
  omega

end PropThreeCounterexamples

/-! ### 3. Proposition 4 (`\label{SPEST}`) and Bounded-Growth Counterexample -/

section PropFourSPEST

/-- **Proposition 4 (`\label{SPEST}`)**: under half nonuniform bounded growth on `[0, +∞)`, the
linear system `x' = A(t) x` is nonuniformly exponentially stable (`IsNUES A`) if and only if its
nonuniform dichotomy spectrum satisfies `nonuniformSpectrum A ⊆ Iio 0`. -/
theorem isNUES_iff_nonuniformSpectrum_subset_Iio_zero {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hbnd : HasHalfNonuniformBoundedGrowth A) :
    IsNUES A ↔ nonuniformSpectrum A ⊆ Iio 0 := by
  refine ⟨nonuniformSpectrum_subset_Iio_zero_of_isNUES hA, fun hspec ↦ ?_⟩
  obtain ⟨_, ν, δ, _, _, _, hub, _⟩ := Ioi_subset_dichotomyRankSet_last_of_halfBoundedGrowth hA hbnd
  let μ : ℝ := max (ν + δ) 0 + 1
  have hμ_nonneg : (0 : ℝ) ≤ μ := by dsimp [μ]; linarith [le_max_right (ν + δ) 0]
  have hμ_gt : ν + δ < μ := by dsimp [μ]; linarith [le_max_left (ν + δ) 0]
  have hμ_mem : μ ∈ dichotomyRankSet A (Fin.last n) := hub (mem_Ioi.mpr hμ_gt)
  have hcompl : Ici (0 : ℝ) ⊆ (nonuniformSpectrum A)ᶜ := fun x hx hx_spec ↦ by
    have hx_neg : x < 0 := hspec hx_spec
    linarith [mem_Ici.mp hx]
  have h0_mem : (0 : ℝ) ∈ dichotomyRankSet A (Fin.last n) :=
    subset_dichotomyRankSet_of_isPreconnected hA isPreconnected_Ici hcompl
      (mem_Ici.mpr hμ_nonneg) hμ_mem (mem_Ici.mpr le_rfl)
  obtain ⟨P, hP, hrk⟩ := mem_dichotomyRankSet_iff.mp h0_mem
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨hJ, _, hK, hα, hε0, hεα, _, hfwd, _⟩ := hasNUEDOnWith_iff.mp hP'
  have hA0 : LocallyIntegrableOn (fun t ↦ A t - (0 : ℝ) • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) volume := locallyIntegrableOn_sub_smul_id hA 0
  have hPe : ∀ t : ℝ, 0 ≤ t → P t = ContinuousLinearMap.id ℝ (Euc n) := fun t ht ↦
    eq_id_of_finrank_range_eq_dim hA0 hP (hrk.trans (Fin.val_last n)) ht
  refine isNUES_iff.mpr ⟨K, α, ε, isNUESOnWith_iff.mpr
    ⟨hJ, hK, hα, hε0, hεα, fun t ht s hs hst ↦ ?_⟩⟩
  have hf := hfwd t ht s hs hst
  rw [hPe s hs, ContinuousLinearMap.comp_id] at hf
  simpa only [zero_smul, sub_zero] using hf

/-- **Counterexample to Proposition 4 (`\label{SPEST}`) without bounded growth**: for
`A(t) = (2 t) • id` on `ℝ¹`, `nonuniformSpectrum A = ∅ ⊆ Iio 0`, yet `A` is neither nonuniformly
exponentially stable nor of half nonuniform bounded growth. -/
theorem prop4_without_bounded_growth_counterexample :
    let A : ℝ → Op 1 := fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ (Euc 1)
    LocallyIntegrableOn A (Ici 0) volume ∧ nonuniformSpectrum A = ∅ ∧
      nonuniformSpectrum A ⊆ Iio 0 ∧ ¬ IsNUES A ∧ ¬ HasHalfNonuniformBoundedGrowth A := by
  let A : ℝ → Op 1 := fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ (Euc 1)
  have hA_cont : Continuous A := by unfold A; fun_prop
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    hA_cont.continuousOn.locallyIntegrableOn measurableSet_Ici
  have hlin_A : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
      linEvol A t s = Real.exp (t ^ 2 - s ^ 2) • ContinuousLinearMap.id ℝ (Euc 1) := by
    intro t s ht hs
    have hd : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := fun u ↦ by
      simpa using hasDerivAt_pow 2 u
    exact linEvol_smul_id_eq hA_loc hd ht hs
  have hemp : nonuniformSpectrum A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro lam hlam
    rw [mem_nonuniformSpectrum_iff] at hlam
    apply hlam
    let K : ℝ := Real.exp ((max (1 + lam) 0) ^ 2)
    refine admitsNUED_iff.mpr ⟨fun _ ↦ (0 : Op 1), K, 1, 0, hasNUEDOnWith_iff.mpr
      ⟨Subset.rfl, fun _ _ ↦ by simp only [IsIdempotentElem, mul_zero],
        Real.one_le_exp (sq_nonneg _), zero_lt_one, le_rfl, zero_lt_one,
        fun _ _ _ _ ↦ by simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero],
        fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity,
        fun t ht s hs hts ↦ ?_⟩⟩
    rw [sub_zero, ContinuousLinearMap.comp_id, linEvol_sub_smul_id hA_loc lam ht hs, hlin_A ht hs,
      smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), zero_mul, add_zero,
      neg_one_mul]
    calc Real.exp (-lam * (t - s)) * Real.exp (t ^ 2 - s ^ 2) *
          ‖ContinuousLinearMap.id ℝ (Euc 1)‖
        ≤ Real.exp (-lam * (t - s)) * Real.exp (t ^ 2 - s ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ = Real.exp ((t ^ 2 - s ^ 2) - lam * (t - s)) := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 : ℝ) * (s - t) + (max (1 + lam) 0) ^ 2) :=
          Real.exp_le_exp.mpr (quad_neg_add_linear_bound ht hts)
      _ = K * Real.exp (-(s - t)) := by
          dsimp only [K]; rw [← Real.exp_add]; congr 1; ring
  have hnot_nues : ¬ IsNUES A := by
    intro hnues
    obtain ⟨K, α, _, hN⟩ := isNUES_iff.mp hnues
    obtain ⟨_, hK, hα, _, _, hbnd⟩ := isNUESOnWith_iff.mp hN
    let t : ℝ := max 1 (Real.sqrt (Real.log K) + 1)
    have ht0 : 0 ≤ t := zero_le_one.trans (le_max_left _ _)
    let e0 : Euc 1 := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    have hb_vec : ‖linEvol A t 0 e0‖ ≤ K * Real.exp (-α * t) := by
      have h1 := ((linEvol A t 0).le_opNorm e0).trans
        (mul_le_mul_of_nonneg_right (hbnd t ht0 0 le_rfl ht0) (norm_nonneg e0))
      rwa [he0_norm, mul_one, sub_zero, mul_zero, add_zero] at h1
    rw [hlin_A ht0 le_rfl, smul_apply, ContinuousLinearMap.id_apply,
      zero_pow two_ne_zero, sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      he0_norm, mul_one] at hb_vec
    have hK_exp : K ≤ Real.exp (Real.log K) := by
      rw [Real.exp_log (zero_lt_one.trans_le hK)]
    have hexp_dec : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have ht_gt : Real.sqrt (Real.log K) < t := by
      dsimp only [t]; linarith [le_max_right 1 (Real.sqrt (Real.log K) + 1)]
    have hlog_lt_sq : Real.log K < t ^ 2 := by
      have hsq : (Real.sqrt (Real.log K)) ^ 2 < t ^ 2 :=
        pow_lt_pow_left₀ ht_gt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (Real.log_nonneg hK)] at hsq
    have hlt_exp : K < Real.exp (t ^ 2) := hK_exp.trans_lt (Real.exp_lt_exp.mpr hlog_lt_sq)
    linarith [mul_le_of_le_one_right (zero_le_one.trans hK) hexp_dec]
  have hnot_bnd : ¬ HasHalfNonuniformBoundedGrowth A := fun hb ↦
    hnot_nues ((isNUES_iff_nonuniformSpectrum_subset_Iio_zero hA_loc hb).mpr
      (by rw [hemp]; exact empty_subset _))
  exact ⟨hA_loc, hemp, by rw [hemp]; exact empty_subset _, hnot_nues, hnot_bnd⟩

end PropFourSPEST

/-! ### 4. Dichotomy Spectrum of Constant Matrices (`\S 2.3`, lines 515–516) -/

section ConstantMatrixSpectrum

private lemma matrixToEuclideanCLM_eq_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixToEuclideanCLM M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
  ext v i; simp [matrixToEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]

private lemma linEvol_const_eq_exp_smul {n : ℕ} (L : Op n) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol (fun _ ↦ L) t s = NormedSpace.exp ((t - s) • L) := by
  ext1 v
  symm
  refine eq_linEvol_of_hasDerivAt (locallyIntegrableOn_const _) hs
    (x := fun r ↦ NormedSpace.exp ((r - s) • L) v) (by simp) (fun u ↦ ?_) ht
  have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - s) • L))
      (L * NormedSpace.exp ((u - s) • L)) u := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - s) 1 u := by
      simpa using (hasDerivAt_id' u).sub_const s
    simpa [Function.comp_def, one_smul] using
      (hasDerivAt_exp_smul_const' L (u - s)).scomp u h1
  refine (hd.clm_apply (hasDerivAt_const u v)).congr_deriv ?_
  simp [ContinuousLinearMap.mul_def]

private lemma matrix_aeval_charpoly_sub_smul_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (z : ℂ) :
    aeval z (M - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly = 0 ↔
      aeval (z + (lam : ℂ)) M.charpoly = 0 := by
  have hroot : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (w : ℂ),
      aeval w N.charpoly = 0 ↔
        ∃ v : Fin n → ℂ, v ≠ 0 ∧ Matrix.mulVec (N.map (algebraMap ℝ ℂ)) v = w • v := by
    intro N w
    have haeval : aeval w N.charpoly = (N.map (algebraMap ℝ ℂ)).charpoly.eval w := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  rw [hroot, hroot]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmap : Matrix.mulVec ((M - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ)) v =
      Matrix.mulVec (M.map (algebraMap ℝ ℂ)) v - (lam : ℂ) • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.coe_algebraMap, Complex.ofReal_sub,
      Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply]
    congr 1
    trans ∑ x : Fin n, (if i = x then (lam : ℂ) * v x else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · simp
  rw [hmap, sub_eq_iff_eq_add, add_smul]

/-- For any real `n × n` matrix `M`, the nonuniform dichotomy spectrum of the constant-coefficient
linear system `x' = M x` coincides with the set of real parts of its complex eigenvalues. -/
theorem nonuniformSpectrum_const_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    nonuniformSpectrum (fun _ ↦ matrixToEuclideanCLM M) =
      {lam : ℝ | ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re = lam} := by
  let L : Op n := matrixToEuclideanCLM M
  have hL_loc : LocallyIntegrableOn (fun _ : ℝ ↦ L) (Ici 0) volume := locallyIntegrableOn_const _
  ext lam
  rw [mem_nonuniformSpectrum_iff, mem_ofPred_eq]
  constructor
  · intro hmem
    by_contra hnot
    let B : Matrix (Fin n) (Fin n) ℝ := M - lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hLB : L - lam • ContinuousLinearMap.id ℝ (Euc n) = Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
      dsimp only [L, B]
      rw [matrixToEuclideanCLM_eq_toEuclideanCLM, map_sub, map_smul, map_one]
      rfl
    have hhyp : (L - lam • ContinuousLinearMap.id ℝ (Euc n)).IsSpectrallyHyperbolic := by
      rw [hLB, Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff, Matrix.isSpectrallyHyperbolic_iff]
      intro z hz
      rw [matrix_aeval_charpoly_sub_smul_iff] at hz
      intro hzre
      exact hnot ⟨z + (lam : ℂ), hz, by simp [hzre]⟩
    obtain ⟨P, hP_idemp, hP_comm, K, α, _, hα_pos, hfwd, hbwd⟩ := hhyp.exists_dichotomy
    let L' : Op n := L - lam • ContinuousLinearMap.id ℝ (Euc n)
    let K' : ℝ := max (K : ℝ) 1
    have hK'_ge : 1 ≤ K' := le_max_right _ 1
    have hK_le : (K : ℝ) ≤ K' := le_max_left _ 1
    have hComm_exp : ∀ r : ℝ,
        P.comp (NormedSpace.exp (r • L')) = (NormedSpace.exp (r • L')).comp P := fun r ↦ by
      have hc1 : Commute (r • L') P := hP_comm.smul_left r
      have hc2 : Commute (NormedSpace.exp (r • L')) P := Commute.exp_left hc1
      ext1 v; exact congrArg (fun f : Op n ↦ f v) hc2.symm.eq
    refine hmem (admitsNUED_iff.mpr ⟨fun _ ↦ P, K', α, 0, hasNUEDOnWith_iff.mpr
      ⟨Subset.rfl, fun _ _ ↦ hP_idemp, hK'_ge, NNReal.coe_pos.mpr hα_pos, le_rfl,
        NNReal.coe_pos.mpr hα_pos, fun t ht s hs ↦ ?_, fun t ht s hs hst ↦ ?_,
        fun t ht s hs hts ↦ ?_⟩⟩)
    · rw [linEvol_const_eq_exp_smul L' ht hs]
      exact hComm_exp (t - s)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, linEvol_const_eq_exp_smul L' ht hs, zero_mul, add_zero]
      exact (hfwd (t - s) (sub_nonneg.mpr hst) v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
          (norm_nonneg v))
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, linEvol_const_eq_exp_smul L' ht hs,
        sub_apply, ContinuousLinearMap.id_apply, zero_mul, add_zero]
      have hb := hbwd (t - s) (sub_nonpos.mpr hts) v
      have heq : (α : ℝ) * (t - s) = -(α : ℝ) * (s - t) := by ring
      rw [heq] at hb
      exact hb.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
          (norm_nonneg v))
  · rintro ⟨z, hz, rfl⟩
    let B : Matrix (Fin n) (Fin n) ℝ := M - z.re • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hLB : L - z.re • ContinuousLinearMap.id ℝ (Euc n) = matrixToEuclideanCLM B := by
      dsimp only [L, B]
      rw [matrixToEuclideanCLM_eq_toEuclideanCLM, matrixToEuclideanCLM_eq_toEuclideanCLM,
        map_sub, map_smul, map_one]
      rfl
    have hB_root : aeval (Complex.I * (z.im : ℂ)) B.charpoly = 0 := by
      rw [matrix_aeval_charpoly_sub_smul_iff]
      simpa only [show Complex.I * (z.im : ℂ) + (z.re : ℂ) = z from by
        apply Complex.ext <;> simp] using hz
    have hvec_ex : ∃ v : Fin n → ℂ, v ≠ 0 ∧
        Matrix.mulVec (B.map (algebraMap ℝ ℂ)) v = (Complex.I * (z.im : ℂ)) • v := by
      have haeval : aeval (Complex.I * (z.im : ℂ)) B.charpoly =
          (B.map (algebraMap ℝ ℂ)).charpoly.eval (Complex.I * (z.im : ℂ)) := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hB_root
      obtain ⟨v, hv, hmv⟩ := hB_root
      refine ⟨v, hv, ?_⟩
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv
    obtain ⟨v, hv_ne, hv_eig⟩ := hvec_ex
    let u₀ : Euc n := WithLp.toLp 2 (fun i ↦ (v i).re)
    let w₀ : Euc n := WithLp.toLp 2 (fun i ↦ (v i).im)
    let ω : ℝ := z.im
    have hBu : matrixToEuclideanCLM B u₀ = (-ω) • w₀ := by
      ext i
      rw [matrixToEuclideanCLM_apply, Matrix.toLpLin_apply]
      have hre := congrArg Complex.re (congrFun hv_eig i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.I_mul, PiLp.smul_apply] at hre ⊢
      simpa only [u₀, w₀, WithLp.ofLp_toLp, ω, neg_mul, zero_mul, neg_zero, zero_sub] using hre
    have hBw : matrixToEuclideanCLM B w₀ = ω • u₀ := by
      ext i
      rw [matrixToEuclideanCLM_apply, Matrix.toLpLin_apply]
      have him := congrArg Complex.im (congrFun hv_eig i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.I_mul, PiLp.smul_apply] at him ⊢
      simpa only [u₀, w₀, WithLp.ofLp_toLp, ω, neg_zero, zero_mul, zero_add] using him
    let x : ℝ → Euc n := fun t ↦ Real.cos (ω * t) • u₀ - Real.sin (ω * t) • w₀
    let y : ℝ → Euc n := fun t ↦ Real.sin (ω * t) • u₀ + Real.cos (ω * t) • w₀
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (matrixToEuclideanCLM B (x t)) t := fun t ↦ by
      have dc := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have ds := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      refine ((dc.smul_const u₀).sub (ds.smul_const w₀)).congr_deriv ?_
      dsimp only [x]
      rw [map_sub, map_smul, map_smul, hBu, hBw, smul_smul, smul_smul]
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hy_deriv : ∀ t : ℝ, HasDerivAt y (matrixToEuclideanCLM B (y t)) t := fun t ↦ by
      have ds := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      have dc := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
      refine ((ds.smul_const u₀).add (dc.smul_const w₀)).congr_deriv ?_
      dsimp only [y]
      rw [map_add, map_smul, map_smul, hBu, hBw, smul_smul, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hnorm_sum_sq : ∀ t : ℝ, ‖x t‖ ^ 2 + ‖y t‖ ^ 2 = ‖u₀‖ ^ 2 + ‖w₀‖ ^ 2 := fun t ↦ by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [x, y]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        sq_abs]
      linear_combination (u₀ i ^ 2 + w₀ i ^ 2) * Real.cos_sq_add_sin_sq (ω * t)
    have hpos_sum : 0 < ‖u₀‖ ^ 2 + ‖w₀‖ ^ 2 := by
      by_contra hle
      have h0 : ‖u₀‖ ^ 2 + ‖w₀‖ ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hu0 : u₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg ‖w₀‖]) (sq_nonneg ‖u₀‖)))
      have hw0 : w₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg ‖u₀‖]) (sq_nonneg ‖w₀‖)))
      exact hv_ne (funext fun i ↦ Complex.ext
        (by simpa [u₀] using congrArg (fun a : Euc n ↦ a i) hu0)
        (by simpa [w₀] using congrArg (fun a : Euc n ↦ a i) hw0))
    rw [admitsNUED_iff]
    rintro ⟨P, K, α, ε, hP⟩
    rw [hLB] at hP
    have hB_loc : LocallyIntegrableOn (fun _ : ℝ ↦ matrixToEuclideanCLM B) (Ici 0) volume :=
      locallyIntegrableOn_const _
    have hx_ev : ∀ t : ℝ, 0 ≤ t → x t = linEvol (fun _ ↦ matrixToEuclideanCLM B) t 0 u₀ :=
      fun t ht ↦ eq_linEvol_of_hasDerivAt hB_loc le_rfl (by simp [x]) hx_deriv ht
    have hy_ev : ∀ t : ℝ, 0 ≤ t → y t = linEvol (fun _ ↦ matrixToEuclideanCLM B) t 0 w₀ :=
      fun t ht ↦ eq_linEvol_of_hasDerivAt hB_loc le_rfl (by simp [y]) hy_deriv ht
    have hx_bnd : ∀ t : ℝ, 0 ≤ t →
        ‖linEvol (fun _ ↦ matrixToEuclideanCLM B) t 0 u₀‖ ≤ ‖u₀‖ + ‖w₀‖ := fun t ht ↦ by
      rw [← hx_ev t ht]
      dsimp only [x]
      calc ‖Real.cos (ω * t) • u₀ - Real.sin (ω * t) • w₀‖
          ≤ ‖Real.cos (ω * t) • u₀‖ + ‖Real.sin (ω * t) • w₀‖ := norm_sub_le _ _
        _ = |Real.cos (ω * t)| * ‖u₀‖ + |Real.sin (ω * t)| * ‖w₀‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖u₀‖ + 1 * ‖w₀‖ := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = ‖u₀‖ + ‖w₀‖ := by ring
    have hy_bnd : ∀ t : ℝ, 0 ≤ t →
        ‖linEvol (fun _ ↦ matrixToEuclideanCLM B) t 0 w₀‖ ≤ ‖u₀‖ + ‖w₀‖ := fun t ht ↦ by
      rw [← hy_ev t ht]
      dsimp only [y]
      calc ‖Real.sin (ω * t) • u₀ + Real.cos (ω * t) • w₀‖
          ≤ ‖Real.sin (ω * t) • u₀‖ + ‖Real.cos (ω * t) • w₀‖ := norm_add_le _ _
        _ = |Real.sin (ω * t)| * ‖u₀‖ + |Real.cos (ω * t)| * ‖w₀‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖u₀‖ + 1 * ‖w₀‖ := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = ‖u₀‖ + ‖w₀‖ := by ring
    have hxt := tendsto_zero_of_bounded_linEvol_of_hasNUED hB_loc hP u₀ hx_bnd
    have hyt := tendsto_zero_of_bounded_linEvol_of_hasNUED hB_loc hP w₀ hy_bnd
    have hx_tend : Tendsto x atTop (𝓝 0) := hxt.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_ev t ht).symm)
    have hy_tend : Tendsto y atTop (𝓝 0) := hyt.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hy_ev t ht).symm)
    have hsum_tend : Tendsto (fun t ↦ ‖x t‖ ^ 2 + ‖y t‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hx_tend.norm.pow 2).add (hy_tend.norm.pow 2)
    have hsum_const : Tendsto (fun t ↦ ‖x t‖ ^ 2 + ‖y t‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2 + ‖w₀‖ ^ 2)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ (hnorm_sum_sq t).symm)
    have heq0 : (0 : ℝ) = ‖u₀‖ ^ 2 + ‖w₀‖ ^ 2 := tendsto_nhds_unique hsum_tend hsum_const
    linarith

/-- Membership characterization for the nonuniform dichotomy spectrum of a constant real matrix.
-/
theorem mem_nonuniformSpectrum_const_matrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) :
    lam ∈ nonuniformSpectrum (fun _ ↦ matrixToEuclideanCLM M) ↔
      ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ z.re = lam := by
  rw [nonuniformSpectrum_const_matrix, mem_ofPred_eq]

/-- For any continuous linear operator
`L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)`,
the nonuniform dichotomy spectrum of the autonomous system `x' = L x` coincides with the set of real
parts of the complex roots of its characteristic polynomial. -/
theorem nonuniformSpectrum_const_clm {n : ℕ} (L : Op n) :
    nonuniformSpectrum (fun _ ↦ L) =
      {lam : ℝ |
        ∃ z : ℂ, Polynomial.aeval z (L : Euc n →ₗ[ℝ] Euc n).charpoly = 0 ∧ z.re = lam} := by
  let M : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
  have hL : L = matrixToEuclideanCLM M := by
    rw [matrixToEuclideanCLM_eq_toEuclideanCLM]
    exact ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply L).symm
  have hchar : (L : Euc n →ₗ[ℝ] Euc n).charpoly = M.charpoly := by
    conv_lhs => rw [hL, matrixToEuclideanCLM_eq_toEuclideanCLM]
    exact Matrix.charpoly_toEuclideanCLM M
  rw [hchar]
  conv_lhs => rw [hL]
  exact nonuniformSpectrum_const_matrix M

/-- Membership characterization for the nonuniform dichotomy spectrum of an autonomous operator
system `x' = L x`. -/
theorem mem_nonuniformSpectrum_const_clm_iff {n : ℕ} (L : Op n) (lam : ℝ) :
    lam ∈ nonuniformSpectrum (fun _ ↦ L) ↔
      ∃ z : ℂ, Polynomial.aeval z (L : Euc n →ₗ[ℝ] Euc n).charpoly = 0 ∧ z.re = lam := by
  rw [nonuniformSpectrum_const_clm, mem_ofPred_eq]

end ConstantMatrixSpectrum

end Papers.arxiv_2108_06416
