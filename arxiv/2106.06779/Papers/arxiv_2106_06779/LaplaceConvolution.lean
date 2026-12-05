module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2106_06779.LaplaceTransform
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Laplace Convolution and Sum Distribution Theorems on the Nonnegative Half-Line

This module formalizes the convolution half of Section 2 (`sec:prelim`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`).

## Main declarations

- `Papers.arxiv_2106_06779.laplaceConv`, `iterLaplaceConv`, `selfLaplaceConv`, and
  `omitLaplaceConv`: binary, iterated, `n`-fold self, and leave-one-out Laplace convolutions on
  `[0, \infty)`.
- `Papers.arxiv_2106_06779.laplaceTransformDensity_laplaceConv`,
  `laplaceTransformDensity_iterLaplaceConv`, and `laplaceTransformDensity_selfLaplaceConv`:
  the convolution theorem for Laplace transforms (`thm:lplcconv`, `eq:convtheorem`,
  `eq:selfconvtheorem`).
- `Papers.arxiv_2106_06779.supportPosDensity_conv_supportPosDensity`,
  `map_add_prod_supportPosDensity`, `hasLaw_sum_iterLaplaceConv`,
  `hasLaw_sum_omitLaplaceConv`, and `map_split_sum_pi_supportPosDensity`: distribution of sums of
  independent nonnegative random variables with densities (`thm:sumconv`).

## Source correspondence

- `Cluster_Final.tex:587-599` (`eq:convolution`): `laplaceConv`, `laplaceConv_comm`,
  `laplaceConv_assoc`, `iterLaplaceConv`, `selfLaplaceConv`.
- `Cluster_Final.tex:604-630` (`thm:lplcconv`, `eq:convtheorem`, `eq:selfconvtheorem`):
  `laplaceTransformDensity_laplaceConv`, `laplaceTransformDensity_iterLaplaceConv`,
  `laplaceTransformDensity_selfLaplaceConv`.
- `Cluster_Final.tex:634-669` (`thm:sumconv`): `supportPosDensity_conv_supportPosDensity`,
  `map_add_prod_supportPosDensity`, `hasLaw_sum_iterLaplaceConv`, `hasLaw_sum_omitLaplaceConv`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2106_06779

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Laplace convolution on `[0, \infty)` -/

/-- The Laplace convolution `(f_1 \star f_2)(x) = \int_0^x f_1(u) f_2(x - u)\,du` on `[0, \infty)`.
For `x ≤ 0`, the integration interval `(0, x)` is empty and the value is `0`. -/
noncomputable def laplaceConv (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) x, f₁ u * f₂ (x - u)

/-- Definitional unfolding lemma for `laplaceConv`. -/
theorem laplaceConv_def (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    laplaceConv f₁ f₂ x = ∫ u in Ioo (0 : ℝ) x, f₁ u * f₂ (x - u) := by
  rfl

/-- For `x ≤ 0`, `laplaceConv f₁ f₂ x = 0`. -/
@[simp]
theorem laplaceConv_of_nonpos (f₁ f₂ : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    laplaceConv f₁ f₂ x = 0 := by
  rw [laplaceConv_def, Ioo_eq_empty (not_lt.mpr hx), setIntegral_empty]

/-- Equivalence of `laplaceConv` with the integral over `(0, x]`. -/
theorem laplaceConv_eq_integral_Ioc (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    laplaceConv f₁ f₂ x = ∫ u in Ioc (0 : ℝ) x, f₁ u * f₂ (x - u) := by
  rw [laplaceConv_def, integral_Ioc_eq_integral_Ioo]

/-- Equivalence of `laplaceConv` with the integral over `[0, x]`. -/
theorem laplaceConv_eq_integral_Icc (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    laplaceConv f₁ f₂ x = ∫ u in Icc (0 : ℝ) x, f₁ u * f₂ (x - u) := by
  rw [laplaceConv_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]

/-- Nonnegativity of `laplaceConv` for functions nonnegative on `(0, \infty)`. -/
theorem laplaceConv_nonneg {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f₁ u)
    (hf₂ : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f₂ u) (x : ℝ) :
    0 ≤ laplaceConv f₁ f₂ x := by
  rw [laplaceConv_def]
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  exact mul_nonneg (hf₁ u hu.1) (hf₂ (x - u) (sub_pos.mpr hu.2))

/-- Measurability of `laplaceConv f₁ f₂` for measurable functions `f₁, f₂`. -/
theorem measurable_laplaceConv {f₁ f₂ : ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (laplaceConv f₁ f₂) := by
  have h_eq : laplaceConv f₁ f₂ = fun x ↦
      ∫ u : ℝ, {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) p.1}.indicator
        (fun p : ℝ × ℝ ↦ f₁ p.2 * f₂ (p.1 - p.2)) (x, u) := by
    ext x
    rw [laplaceConv_def, ← integral_indicator measurableSet_Ioo]
    congr 1
  rw [h_eq]
  refine StronglyMeasurable.measurable ?_
  refine StronglyMeasurable.integral_prod_right' ?_
  refine StronglyMeasurable.indicator ?_ ?_
  · exact ((hf₁.comp measurable_snd).mul
      (hf₂.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)

/-- Commutativity of Laplace convolution (`eq:convolution`):
`(f₁ \star f₂)(x) = (f₂ \star f₁)(x)`. -/
theorem laplaceConv_comm (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    laplaceConv f₁ f₂ x = laplaceConv f₂ f₁ x := by
  rw [laplaceConv_def, laplaceConv_def, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self
      ((Ioo (0 : ℝ) x).indicator fun u ↦ f₁ u * f₂ (x - u)) volume x]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Ioo (0 : ℝ) x
  · have hxu : x - u ∈ Ioo (0 : ℝ) x := ⟨sub_pos.mpr hu.2, sub_lt_self x hu.1⟩
    simp only [indicator_of_mem hu, indicator_of_mem hxu, sub_sub_cancel, mul_comm]
  · have hxu : x - u ∉ Ioo (0 : ℝ) x := fun hmem ↦ by
      apply hu
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    simp only [indicator_of_notMem hu, indicator_of_notMem hxu]

/-- Associativity of Laplace convolution (`sec:prelim`, line 597):
`((f₁ \star f₂) \star f₃)(x) = (f₁ \star (f₂ \star f₃))(x)` under joint integrability on the
simplex triangle `{(u, v) | 0 < u ∧ 0 < v ∧ u + v < x}`. -/
theorem laplaceConv_assoc {f₁ f₂ f₃ : ℝ → ℝ} {x : ℝ}
    (hint : Integrable
      ({p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < x}.indicator
        fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2))) :
    laplaceConv (laplaceConv f₁ f₂) f₃ x = laplaceConv f₁ (laplaceConv f₂ f₃) x := by
  by_cases hx : x ≤ 0
  · rw [laplaceConv_of_nonpos _ _ hx, laplaceConv_of_nonpos _ _ hx]
  push Not at hx
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < x}
  let g : ℝ × ℝ → ℝ := T.indicator fun p ↦ f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2)
  have h_left : laplaceConv (laplaceConv f₁ f₂) f₃ x = ∫ p : ℝ × ℝ, g p := by
    let shearInv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      { toFun := fun p ↦ (p.2, p.1 - p.2)
        invFun := fun p ↦ (p.1 + p.2, p.1)
        left_inv := fun p ↦ by ext <;> dsimp; ring
        right_inv := fun p ↦ by ext <;> dsimp; ring
        measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
    have hshearInv_mp : MeasurePreserving shearInv (volume.prod volume) (volume.prod volume) := by
      have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - p.1)
      have hf_meas : Measurable f := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      have hshear_mp : MeasurePreserving f (volume.prod volume) (volume.prod volume) := by
        refine ⟨hf_meas, ?_⟩
        ext A hA
        rw [Measure.map_apply hf_meas hA, Measure.prod_apply (hf_meas hA), Measure.prod_apply hA]
        refine lintegral_congr fun u ↦ ?_
        have hpre : Prod.mk u ⁻¹' (f ⁻¹' A) = (fun y : ℝ ↦ y - u) ⁻¹' (Prod.mk u ⁻¹' A) := by
          ext y; simp [f]
        rw [hpre]
        exact (measurePreserving_sub_right volume u).measure_preimage
          (measurable_prodMk_left hA).nullMeasurableSet
      have hsh : (shearInv : ℝ × ℝ → ℝ × ℝ) = f ∘ Prod.swap := by
        ext p <;> rfl
      rw [hsh]
      exact hshear_mp.comp hswap
    let k : ℝ × ℝ → ℝ := g ∘ shearInv
    have h_shear_pt : ∀ a b : ℝ, shearInv (a, b) = (b, a - b) := fun _ _ ↦ rfl
    have hk_int : Integrable k := by
      rw [Measure.volume_eq_prod]
      exact hshearInv_mp.integrable_comp_of_integrable
        (by simpa [Measure.volume_eq_prod] using hint)
    have h_eq_k : laplaceConv (laplaceConv f₁ f₂) f₃ x = ∫ p : ℝ × ℝ, k p := by
      rw [Measure.volume_eq_prod, integral_prod k hk_int, laplaceConv_def,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      by_cases hs : s ∈ Ioo (0 : ℝ) x
      · rw [indicator_of_mem hs, laplaceConv_def, ← integral_mul_const,
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioo (0 : ℝ) s
        · have hmem : (u, s - u) ∈ T := ⟨hu.1, sub_pos.mpr hu.2, by linarith [hs.2]⟩
          simp only [k, Function.comp_apply, h_shear_pt, g, indicator_of_mem hmem,
            indicator_of_mem hu]
          have hsub : x - u - (s - u) = x - s := by ring
          rw [hsub]
        · have hmem : (u, s - u) ∉ T := fun hm ↦ hu ⟨hm.1, sub_pos.mp hm.2.1⟩
          simp only [k, Function.comp_apply, h_shear_pt, g, indicator_of_notMem hmem,
            indicator_of_notMem hu]
      · rw [indicator_of_notMem hs]
        have hzero : (fun u : ℝ ↦ k (s, u)) = 0 := by
          ext u
          have hmem : (u, s - u) ∉ T := fun hm ↦ by
            apply hs
            exact ⟨lt_trans hm.1 (by linarith [hm.2.1]), by linarith [hm.2.2]⟩
          simp [k, h_shear_pt, g, indicator_of_notMem hmem]
        simp [hzero]
    rw [h_eq_k, Measure.volume_eq_prod]
    exact hshearInv_mp.integral_comp' (g := g)
  have h_right : laplaceConv f₁ (laplaceConv f₂ f₃) x = ∫ p : ℝ × ℝ, g p := by
    rw [Measure.volume_eq_prod, integral_prod g hint, laplaceConv_def,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ Ioo (0 : ℝ) x
    · rw [indicator_of_mem hu, laplaceConv_def, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      by_cases hv : v ∈ Ioo (0 : ℝ) (x - u)
      · have hmem : (u, v) ∈ T := ⟨hu.1, hv.1, by linarith [hv.2]⟩
        simp only [g, T, indicator_of_mem hmem, indicator_of_mem hv]
        ring
      · have hmem : (u, v) ∉ T := fun hm ↦ hv ⟨hm.2.1, by linarith [hm.2.2]⟩
        simp only [g, T, indicator_of_notMem hmem, indicator_of_notMem hv]
    · rw [indicator_of_notMem hu]
      have hzero : (fun v : ℝ ↦ g (u, v)) = 0 := by
        ext v
        have hmem : (u, v) ∉ T := fun hm ↦
          hu ⟨hm.1, lt_of_le_of_lt (le_add_of_nonneg_right (le_of_lt hm.2.1)) hm.2.2⟩
        simp [g, T, indicator_of_notMem hmem]
      simp [hzero]
  exact h_left.trans h_right.symm

/-- Iterated Laplace convolution `f_0 \star f_1 \star \dots \star f_n` of `n + 1` densities on
`(0, \infty)`. -/
noncomputable def iterLaplaceConv : ∀ {n : ℕ}, (Fin (n + 1) → ℝ → ℝ) → ℝ → ℝ
  | 0, f => f 0
  | n + 1, f =>
      laplaceConv (iterLaplaceConv fun i : Fin (n + 1) ↦ f i.castSucc) (f (Fin.last (n + 1)))

/-- Unfolding lemma for `iterLaplaceConv` at `n = 0`. -/
@[simp]
theorem iterLaplaceConv_zero (f : Fin 1 → ℝ → ℝ) :
    iterLaplaceConv f = f 0 := by
  rfl

/-- Unfolding lemma for `iterLaplaceConv` at `n + 1`. -/
theorem iterLaplaceConv_succ {n : ℕ} (f : Fin (n + 2) → ℝ → ℝ) :
    iterLaplaceConv f =
      laplaceConv (iterLaplaceConv fun i : Fin (n + 1) ↦ f i.castSucc) (f (Fin.last (n + 1))) := by
  rfl

/-- `(n + 1)`-fold self-convolution `f^{(n+1)\star}` of a density `f` on `(0, \infty)`. -/
noncomputable def selfLaplaceConv (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  iterLaplaceConv fun _ : Fin (n + 1) ↦ f

/-- Unfolding lemma for `selfLaplaceConv` at `0` (the 1-fold convolution `f`). -/
@[simp]
theorem selfLaplaceConv_zero (f : ℝ → ℝ) :
    selfLaplaceConv f 0 = f := by
  rfl

/-- Recurrence lemma for `selfLaplaceConv`: `f^{(n+2)\star} = f^{(n+1)\star} \star f`. -/
theorem selfLaplaceConv_succ (f : ℝ → ℝ) (n : ℕ) :
    selfLaplaceConv f (n + 1) = laplaceConv (selfLaplaceConv f n) f := by
  rfl

private noncomputable def omitIndexEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (i₀ : ι) :
    Fin ((Fintype.card {j : ι // j ≠ i₀} - 1) + 1) ≃ {j : ι // j ≠ i₀} :=
  have hpos : 0 < Fintype.card {j : ι // j ≠ i₀} := by
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
  (finCongr (Nat.sub_add_cancel hpos)).trans (Fintype.equivFin {j : ι // j ≠ i₀}).symm

/-- Leave-one-out convolution `f_{(i₀)}` of all densities in `f : ι → ℝ → ℝ` except index `i₀`,
canonicalized via `Fintype.equivFin` when `[Nontrivial ι]`. -/
noncomputable def omitLaplaceConv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (f : ι → ℝ → ℝ) (i₀ : ι) : ℝ → ℝ :=
  iterLaplaceConv fun k ↦ f (omitIndexEquiv i₀ k).1

/-- Nonnegativity of `iterLaplaceConv` on `(0, \infty)` for functions nonnegative on
`(0, \infty)`. -/
theorem iterLaplaceConv_nonneg {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ}
    (hf : ∀ i x, x ∈ Ioi (0 : ℝ) → 0 ≤ f i x) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    0 ≤ iterLaplaceConv f x := by
  induction n generalizing x with
  | zero => exact hf 0 x hx
  | succ n ih =>
      exact laplaceConv_nonneg
        (fun u hu ↦ ih (fun i ↦ hf i.castSucc) hu)
        (fun u hu ↦ hf (Fin.last (n + 1)) u hu) x

/-- Nonnegativity of `omitLaplaceConv` on `(0, \infty)`. -/
theorem omitLaplaceConv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i x, x ∈ Ioi (0 : ℝ) → 0 ≤ f i x) (i₀ : ι) {x : ℝ}
    (hx : x ∈ Ioi (0 : ℝ)) :
    0 ≤ omitLaplaceConv f i₀ x :=
  iterLaplaceConv_nonneg (fun _ y hy ↦ hf _ y hy) hx

/-- Measurability of `iterLaplaceConv f` when each `f i` is measurable. -/
theorem measurable_iterLaplaceConv {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) :
    Measurable (iterLaplaceConv f) := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
      exact measurable_laplaceConv (ih fun i ↦ hf i.castSucc) (hf (Fin.last (n + 1)))

/-- Measurability of `omitLaplaceConv f i₀` when each `f i` is measurable. -/
theorem measurable_omitLaplaceConv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Measurable (f i)) (i₀ : ι) :
    Measurable (omitLaplaceConv f i₀) :=
  measurable_iterLaplaceConv fun _ ↦ hf _

/-! ### Theorem 1: Laplace transform of convolutions (`thm:lplcconv`) -/

/-- Joint Bochner integrability and Fubini identity for the Laplace transform of `f₁ \star f₂`. -/
private lemma integrable_and_integral_laplaceConv {f₁ f₂ : ℝ → ℝ} {s : ℝ}
    (h₁ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₁ x) (Ioi (0 : ℝ)))
    (h₂ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₂ x) (Ioi (0 : ℝ))) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * laplaceConv f₁ f₂ x) =
        (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f₁ u) *
          (∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * f₂ y) := by
  let g₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun u ↦ Real.exp (-s * u) * f₁ u
  let g₂ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun y ↦ Real.exp (-s * y) * f₂ y
  have hg₁ : Integrable g₁ := (integrable_indicator_iff measurableSet_Ioi).mpr h₁
  have hg₂ : Integrable g₂ := (integrable_indicator_iff measurableSet_Ioi).mpr h₂
  have hprod : Integrable fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 := hg₁.mul_prod hg₂
  let K : ℝ × ℝ → ℝ := fun p ↦ g₁ p.1 * g₂ (p.2 - p.1)
  let shear : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - p.1)
  have hshear_meas : Measurable shear :=
    measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  have hK_mp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    refine ⟨hshear_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hshear_meas hA, Measure.prod_apply (hshear_meas hA),
      Measure.prod_apply hA]
    refine lintegral_congr fun u ↦ ?_
    have hpre : Prod.mk u ⁻¹' (shear ⁻¹' A) = (fun y : ℝ ↦ y - u) ⁻¹' (Prod.mk u ⁻¹' A) := by
      ext y; simp [shear]
    rw [hpre]
    exact (measurePreserving_sub_right volume u).measure_preimage
      (measurable_prodMk_left hA).nullMeasurableSet
  have hK_int : Integrable K := by
    rw [Measure.volume_eq_prod]
    have hcomp := hK_mp.integrable_comp_of_integrable
      (g := fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) (by simpa [Measure.volume_eq_prod] using hprod)
    simpa [K, shear, Function.comp_def] using hcomp
  have hK_fubini : ∫ p : ℝ × ℝ, K p = (∫ u, g₁ u) * (∫ y, g₂ y) := by
    rw [Measure.volume_eq_prod, integral_prod K hK_int]
    have h_inner : (fun u : ℝ ↦ ∫ y : ℝ, K (u, y)) = fun u ↦ g₁ u * ∫ y : ℝ, g₂ y := by
      ext u
      dsimp only [K]
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self g₂ u
    rw [h_inner, integral_mul_const]
  have h_section : ∀ x : ℝ, (∫ u : ℝ, K (u, x)) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x) x := by
    intro x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx, laplaceConv_def, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Ioo (0 : ℝ) x
      · have hu0 : u ∈ Ioi (0 : ℝ) := hu.1
        have hxu : x - u ∈ Ioi (0 : ℝ) := sub_pos.mpr hu.2
        simp only [K, g₁, g₂, indicator_of_mem hu0, indicator_of_mem hxu, indicator_of_mem hu]
        have hexp : Real.exp (-s * x) = Real.exp (-s * u) * Real.exp (-s * (x - u)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      · have hzero : K (u, x) = 0 := by
          by_cases hu0 : u ∈ Ioi (0 : ℝ)
          · have hxu : x - u ∉ Ioi (0 : ℝ) := fun hmem ↦ hu ⟨hu0, sub_pos.mp hmem⟩
            simp [K, g₂, indicator_of_notMem hxu]
          · simp [K, g₁, indicator_of_notMem hu0]
        simp [hzero, indicator_of_notMem hu]
    · rw [indicator_of_notMem hx]
      have hzero : (fun u : ℝ ↦ K (u, x)) = 0 := by
        ext u
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · have hxu : x - u ∉ Ioi (0 : ℝ) := fun hmem ↦ hx (lt_trans hu0 (sub_pos.mp hmem))
          simp [K, g₂, indicator_of_notMem hxu]
        · simp [K, g₁, indicator_of_notMem hu0]
      simp [hzero]
  have h_int_outer : Integrable
      ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x) := by
    have h1 := hK_int.integral_prod_right
    have heq : (fun x ↦ ∫ u, K (u, x)) =
        (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x :=
      funext h_section
    rwa [heq] at h1
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp h_int_outer, ?_⟩
  rw [← integral_indicator measurableSet_Ioi]
  have heq : (fun x ↦ ∫ u, K (u, x)) =
      (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x :=
    funext h_section
  calc
    ∫ x, (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x) x
      = ∫ x, ∫ u, K (u, x) := by rw [← heq]
    _ = ∫ p : ℝ × ℝ, K p := by
        rw [Measure.volume_eq_prod, ← integral_prod_symm K hK_int, ← Measure.volume_eq_prod]
    _ = (∫ u, g₁ u) * (∫ y, g₂ y) := hK_fubini
    _ = (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * f₁ u) *
          (∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * f₂ y) := by
        rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]

/-- Integrability of `x ↦ e^{-sx} (f₁ \star f₂)(x)` on `(0, \infty)` when each `e^{-sx} f_i(x)`
is integrable on `(0, \infty)`. -/
theorem integrableOn_exp_mul_laplaceConv {f₁ f₂ : ℝ → ℝ} {s : ℝ}
    (h₁ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₁ x) (Ioi (0 : ℝ)))
    (h₂ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₂ x) (Ioi (0 : ℝ))) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * laplaceConv f₁ f₂ x) (Ioi (0 : ℝ)) :=
  (integrable_and_integral_laplaceConv h₁ h₂).1

/-- Integrability of `x ↦ e^{-sx} (iterLaplaceConv f)(x)` on `(0, \infty)` when each
`e^{-sx} f_i(x)` is integrable on `(0, \infty)`. -/
theorem integrableOn_exp_mul_iterLaplaceConv {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ} {s : ℝ}
    (hf : ∀ i, IntegrableOn (fun x ↦ Real.exp (-s * x) * f i x) (Ioi (0 : ℝ))) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * iterLaplaceConv f x) (Ioi (0 : ℝ)) := by
  induction n with
  | zero => exact hf 0
  | succ m ihm =>
      exact integrableOn_exp_mul_laplaceConv
        (ihm fun i ↦ hf i.castSucc) (hf (Fin.last (m + 1)))

/-- Integrability of `x ↦ e^{-sx} (omitLaplaceConv f i₀)(x)` on `(0, \infty)`. -/
theorem integrableOn_exp_mul_omitLaplaceConv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {f : ι → ℝ → ℝ} {s : ℝ}
    (hf : ∀ i, IntegrableOn (fun x ↦ Real.exp (-s * x) * f i x) (Ioi (0 : ℝ))) (i₀ : ι) :
    IntegrableOn (fun x ↦ Real.exp (-s * x) * omitLaplaceConv f i₀ x) (Ioi (0 : ℝ)) :=
  integrableOn_exp_mul_iterLaplaceConv fun _ ↦ hf _

/-- **Theorem 1 (`thm:lplcconv`)**: The Laplace transform of a Laplace convolution on `[0, \infty)`
is the product of the Laplace transforms of the two functions:
`\mathcal{L}\{f_1 \star f_2\}(s) = \mathcal{L}\{f_1\}(s)\,\mathcal{L}\{f_2\}(s)`. -/
theorem laplaceTransformDensity_laplaceConv {f₁ f₂ : ℝ → ℝ} {s : ℝ}
    (h₁ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₁ x) (Ioi (0 : ℝ)))
    (h₂ : IntegrableOn (fun x ↦ Real.exp (-s * x) * f₂ x) (Ioi (0 : ℝ))) :
    laplaceTransformDensity (laplaceConv f₁ f₂) s =
      laplaceTransformDensity f₁ s * laplaceTransformDensity f₂ s := by
  simp only [laplaceTransformDensity_def]
  exact (integrable_and_integral_laplaceConv h₁ h₂).2

/-- **Theorem 1 (`thm:lplcconv`, `eq:convtheorem`)**: Iterated Laplace transform of `n + 1`
convolved functions on `[0, \infty)`:
`\mathcal{L}\{f_0 \star \dots \star f_n\}(s) = \prod_{i=0}^n \mathcal{L}\{f_i\}(s)`. -/
theorem laplaceTransformDensity_iterLaplaceConv {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ} {s : ℝ}
    (hf : ∀ i, IntegrableOn (fun x ↦ Real.exp (-s * x) * f i x) (Ioi (0 : ℝ))) :
    laplaceTransformDensity (iterLaplaceConv f) s =
      ∏ i : Fin (n + 1), laplaceTransformDensity (f i) s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h_int_prev := integrableOn_exp_mul_iterLaplaceConv (fun i : Fin (n + 1) ↦ hf i.castSucc)
      rw [iterLaplaceConv_succ,
        laplaceTransformDensity_laplaceConv h_int_prev (hf (Fin.last (n + 1))),
        ih (fun i ↦ hf i.castSucc)]
      exact (Fin.prod_univ_castSucc (fun i ↦ laplaceTransformDensity (f i) s)).symm

/-- **Theorem 1 (`thm:lplcconv`, `eq:selfconvtheorem`)**: Laplace transform of the `(n + 1)`-fold
self-convolution `f^{(n+1)\star}`:
`\mathcal{L}\{f^{(n+1)\star}\}(s) = (\mathcal{L}\{f\}(s))^{n+1}`. -/
theorem laplaceTransformDensity_selfLaplaceConv {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun x ↦ Real.exp (-s * x) * f x) (Ioi (0 : ℝ))) (n : ℕ) :
    laplaceTransformDensity (selfLaplaceConv f n) s = (laplaceTransformDensity f s) ^ (n + 1) := by
  rw [selfLaplaceConv, laplaceTransformDensity_iterLaplaceConv (fun _ ↦ hf),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Laplace transform of the leave-one-out convolution `omitLaplaceConv f i₀`. -/
theorem laplaceTransformDensity_omitLaplaceConv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {f : ι → ℝ → ℝ} {s : ℝ}
    (hf : ∀ i, IntegrableOn (fun x ↦ Real.exp (-s * x) * f i x) (Ioi (0 : ℝ))) (i₀ : ι) :
    laplaceTransformDensity (omitLaplaceConv f i₀) s =
      ∏ j : {j : ι // j ≠ i₀}, laplaceTransformDensity (f j.1) s := by
  unfold omitLaplaceConv
  rw [laplaceTransformDensity_iterLaplaceConv (fun _ ↦ hf _)]
  exact Fintype.prod_equiv (omitIndexEquiv i₀)
    (fun k ↦ laplaceTransformDensity (f (omitIndexEquiv i₀ k).1) s)
    (fun j ↦ laplaceTransformDensity (f j.1) s) (fun _ ↦ rfl)

/-! ### Theorem 2: Sums of independent nonnegative random variables (`thm:sumconv`) -/

/-- **Theorem 2 (`thm:sumconv`, `n = 2` convolution identity)**:
The measure convolution `supportPosDensity f₁ ∗ supportPosDensity f₂` is
`supportPosDensity (laplaceConv f₁ f₂)`. -/
theorem supportPosDensity_conv_supportPosDensity {f₁ f₂ : ℝ → ℝ} (hf₁_meas : Measurable f₁)
    (hf₂_meas : Measurable f₂) (hf₁_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ))) (hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ))) :
    supportPosDensity f₁ ∗ supportPosDensity f₂ = supportPosDensity (laplaceConv f₁ f₂) := by
  let h₁ : ℝ → ℝ := fun x ↦ if 0 < x then f₁ x else 0
  let h₂ : ℝ → ℝ := fun x ↦ if 0 < x then f₂ x else 0
  let g₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h₁ x)
  let g₂ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h₂ x)
  have hh₁_meas : Measurable h₁ := hf₁_meas.ite measurableSet_Ioi measurable_const
  have hh₂_meas : Measurable h₂ := hf₂_meas.ite measurableSet_Ioi measurable_const
  have hg₁ : Measurable g₁ := ENNReal.measurable_ofReal.comp hh₁_meas
  have hg₂ : Measurable g₂ := ENNReal.measurable_ofReal.comp hh₂_meas
  have hh₁_nn : ∀ x, 0 ≤ h₁ x := fun x ↦ by
    by_cases hx : 0 < x
    · simpa [h₁, hx] using hf₁_nonneg x hx
    · simp [h₁, hx]
  have hh₂_nn : ∀ x, 0 ≤ h₂ x := fun x ↦ by
    by_cases hx : 0 < x
    · simpa [h₂, hx] using hf₂_nonneg x hx
    · simp [h₂, hx]
  have hfin1 : IsFiniteMeasure (supportPosDensity f₁) :=
    isFiniteMeasure_supportPosDensity hf₁_nonneg hf₁_int
  have hfin2 : IsFiniteMeasure (supportPosDensity f₂) :=
    isFiniteMeasure_supportPosDensity hf₂_nonneg hf₂_int
  rw [supportPosDensity_eq_withDensity_ite f₁, supportPosDensity_eq_withDensity_ite f₂,
    supportPosDensity_eq_withDensity_ite (laplaceConv f₁ f₂)]
  change volume.withDensity g₁ ∗ volume.withDensity g₂ = _
  rw [MeasureTheory.conv_withDensity_eq_lconvolution hg₁ hg₂]
  have hconv_fin : ∫⁻ t, (g₁ ⋆ₗ g₂) t < ⊤ := by
    have htot := congrArg (fun m : Measure ℝ ↦ m univ)
      (MeasureTheory.conv_withDensity_eq_lconvolution (μ := (volume : Measure ℝ)) hg₁ hg₂)
    have hfin : (volume.withDensity g₁ ∗ volume.withDensity g₂) univ < ⊤ := by
      let _ : IsFiniteMeasure (volume.withDensity g₁) := by
        simpa [supportPosDensity_eq_withDensity_ite] using hfin1
      let _ : IsFiniteMeasure (volume.withDensity g₂) := by
        simpa [supportPosDensity_eq_withDensity_ite] using hfin2
      exact measure_lt_top _ _
    rwa [htot, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
  refine withDensity_congr_ae ?_
  filter_upwards [ae_lt_top (by fun_prop) hconv_fin.ne] with t ht_fin
  rw [MeasureTheory.lconvolution_def] at ht_fin ⊢
  have hsub : (∫⁻ y, g₁ y * g₂ (-y + t)) = ∫⁻ u, ENNReal.ofReal (h₁ u * h₂ (t - u)) := by
    refine lintegral_congr fun u ↦ ?_
    dsimp only [g₁, g₂]
    rw [← ENNReal.ofReal_mul (hh₁_nn u), sub_eq_neg_add]
  rw [hsub] at ht_fin ⊢
  by_cases ht : 0 < t
  · rw [ite_eq_left ht]
    have hzero : ∫⁻ u in (Ioo 0 t)ᶜ, ENNReal.ofReal (h₁ u * h₂ (t - u)) = 0 :=
      (setLIntegral_congr_fun measurableSet_Ioo.compl (g := fun _ ↦ 0) fun u hu ↦ by
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hu
        exact hu.elim (fun hu0 ↦ by simp [h₁, not_lt.mpr hu0])
          (fun hut ↦ by simp [h₂, not_lt.mpr (sub_nonpos.mpr hut)])).trans lintegral_zero
    have hset : ∫⁻ u, ENNReal.ofReal (h₁ u * h₂ (t - u)) =
        ∫⁻ u in Ioo 0 t, ENNReal.ofReal (h₁ u * h₂ (t - u)) := by
      rw [← lintegral_add_compl (fun u ↦ ENNReal.ofReal (h₁ u * h₂ (t - u))) measurableSet_Ioo,
        hzero, add_zero]
    rw [hset] at ht_fin ⊢
    have h_int : IntegrableOn (fun u ↦ h₁ u * h₂ (t - u)) (Ioo (0 : ℝ) t) := by
      refine ⟨(hh₁_meas.mul
        (hh₂_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal
        (.of_forall fun u ↦ mul_nonneg (hh₁_nn u) (hh₂_nn (t - u)))]
    have h_eq := ofReal_integral_eq_lintegral_ofReal h_int
      (.of_forall fun u ↦ mul_nonneg (hh₁_nn u) (hh₂_nn (t - u)))
    rw [← h_eq]
    congr 1
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp [h₁, h₂, hu.1, sub_pos.mpr hu.2]
  · rw [ite_eq_right ht, ENNReal.ofReal_zero]
    have hzero : ∀ u : ℝ, ENNReal.ofReal (h₁ u * h₂ (t - u)) = 0 := fun u ↦ by
      rcases le_or_gt u 0 with hu | hu
      · simp [h₁, not_lt.mpr hu]
      · simp [h₂, not_lt.mpr (by linarith [not_lt.mp ht] : t - u ≤ 0)]
    simp [hzero]

/-- **Theorem 2 (`thm:sumconv`, `n = 2` case)**: For two independent nonnegative random variables
with densities `f₁, f₂` on `(0, \infty)`, the pushforward of the product measure under addition
is `supportPosDensity (laplaceConv f₁ f₂)`. -/
theorem map_add_prod_supportPosDensity {f₁ f₂ : ℝ → ℝ} (hf₁_meas : Measurable f₁)
    (hf₂_meas : Measurable f₂) (hf₁_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ))) (hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ))) :
    ((supportPosDensity f₁).prod (supportPosDensity f₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      supportPosDensity (laplaceConv f₁ f₂) := by
  rw [← Measure.conv,
    supportPosDensity_conv_supportPosDensity hf₁_meas hf₂_meas hf₁_nonneg hf₂_nonneg hf₁_int
      hf₂_int]

/-- **Theorem 2 (`thm:sumconv`, general `n`)**: If `X_0, \dots, X_n` are independent nonnegative
random variables with densities `f_0, \dots, f_n` on `(0, \infty)`, then their sum
`X_0 + \dots + X_n` has distribution `supportPosDensity (iterLaplaceConv f)`. -/
theorem hasLaw_sum_iterLaplaceConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin (n + 1) → Ω → ℝ} {f : Fin (n + 1) → ℝ → ℝ}
    (hindep : iIndepFun X P) (hf_meas : ∀ i, Measurable (f i))
    (hf_nonneg : ∀ i x, x ∈ Ioi (0 : ℝ) → 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hlaw : ∀ i, HasLaw (X i) (supportPosDensity (f i)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin (n + 1), X i ω) (supportPosDensity (iterLaplaceConv f)) P := by
  induction n with
  | zero =>
      simpa using hlaw 0
  | succ n ih =>
      have h_indep_init : iIndepFun (fun i : Fin (n + 1) ↦ X i.castSucc) P :=
        hindep.precomp (Fin.castSucc_injective (n := n + 1))
      have h_ih := ih h_indep_init (fun i ↦ hf_meas i.castSucc)
        (fun i x hx ↦ hf_nonneg i.castSucc x hx) (fun i ↦ hf_int i.castSucc)
        (fun i ↦ hlaw i.castSucc)
      have h_pair_indep :
          IndepFun (fun ω ↦ ∑ i : Fin (n + 1), X i.castSucc ω) (X (Fin.last (n + 1))) P := by
        have h_s := hindep.indepFun_finsetSum_of_notMem₀
          (fun i ↦ (hlaw i).aemeasurable)
          (s := Finset.image Fin.castSucc Finset.univ) (i := Fin.last (n + 1))
          (by
            rw [Finset.mem_image]
            rintro ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi)
        convert h_s using 1
        ext ω
        simp only [Finset.sum_apply]
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
      have h_conv_int :
          IntegrableOn (iterLaplaceConv fun i : Fin (n + 1) ↦ f i.castSucc) (Ioi (0 : ℝ)) := by
        have h0 := integrableOn_exp_mul_iterLaplaceConv (s := 0)
          (f := fun i : Fin (n + 1) ↦ f i.castSucc) (fun i ↦ by simpa using hf_int i.castSucc)
        simpa using h0
      let _ : IsFiniteMeasure (supportPosDensity (iterLaplaceConv fun i : Fin (n + 1) ↦
          f i.castSucc)) :=
        isFiniteMeasure_supportPosDensity
          (fun x hx ↦ iterLaplaceConv_nonneg (fun i ↦ hf_nonneg i.castSucc) hx) h_conv_int
      let _ : IsFiniteMeasure (supportPosDensity (f (Fin.last (n + 1)))) :=
        isFiniteMeasure_supportPosDensity (hf_nonneg (Fin.last (n + 1)))
          (hf_int (Fin.last (n + 1)))
      have h_add_law := h_pair_indep.hasLaw_add h_ih (hlaw (Fin.last (n + 1)))
      have h_conv_eq := supportPosDensity_conv_supportPosDensity
        (measurable_iterLaplaceConv fun i ↦ hf_meas i.castSucc)
        (hf_meas (Fin.last (n + 1)))
        (fun x hx ↦ iterLaplaceConv_nonneg (fun i ↦ hf_nonneg i.castSucc) hx)
        (fun x hx ↦ hf_nonneg (Fin.last (n + 1)) x hx)
        h_conv_int
        (hf_int (Fin.last (n + 1)))
      rw [h_conv_eq, ← iterLaplaceConv_succ] at h_add_law
      convert h_add_law using 1
      ext ω
      simp [Fin.sum_univ_castSucc]

/-- Leave-one-out sum law (`cor:marginal` prerequisite): for independent nonnegative random
variables `X : ι → Ω → ℝ` (`[Fintype ι] [DecidableEq ι] [Nontrivial ι]`), the sum
`∑ j ≠ i₀, X j` has law `supportPosDensity (omitLaplaceConv f i₀)`. -/
theorem hasLaw_sum_omitLaplaceConv {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {X : ι → Ω → ℝ} {f : ι → ℝ → ℝ} (hindep : iIndepFun X P)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nonneg : ∀ i x, x ∈ Ioi (0 : ℝ) → 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hlaw : ∀ i, HasLaw (X i) (supportPosDensity (f i)) P) (i₀ : ι) :
    HasLaw (fun ω ↦ ∑ j : {j : ι // j ≠ i₀}, X j.1 ω)
      (supportPosDensity (omitLaplaceConv f i₀)) P := by
  let e := omitIndexEquiv i₀
  have hinj : Function.Injective (fun k ↦ (e k).1) :=
    Subtype.val_injective.comp e.injective
  have h_reidx := hasLaw_sum_iterLaplaceConv (hindep.precomp hinj)
    (fun k ↦ hf_meas _) (fun k x hx ↦ hf_nonneg _ x hx) (fun k ↦ hf_int _) (fun k ↦ hlaw _)
  unfold omitLaplaceConv
  convert h_reidx using 1
  ext ω
  exact (Fintype.sum_equiv e (fun k ↦ X (e k).1 ω) (fun j ↦ X j.1 ω) (fun _ ↦ rfl)).symm

/-- Independence of `X i₀` and the leave-one-out sum `∑ j ≠ i₀, X j`. -/
theorem indepFun_self_sum_omitLaplaceConv {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (i₀ : ι) :
    IndepFun (X i₀) (fun ω ↦ ∑ j : {j : ι // j ≠ i₀}, X j.1 ω) P := by
  have h_s := hindep.indepFun_finsetSum_of_notMem₀ hX_meas
    (s := Finset.univ.filter fun j : ι ↦ j ≠ i₀) (i := i₀) (by simp)
  have h_eq : (∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i₀), X j) =
      fun ω ↦ ∑ j : {j : ι // j ≠ i₀}, X j.1 ω := by
    ext ω
    simp only [Finset.sum_apply]
    exact Finset.sum_subtype (Finset.univ.filter fun j : ι ↦ j ≠ i₀)
      (p := fun j ↦ j ≠ i₀) (fun _ ↦ by simp) (fun j ↦ X j ω)
  rw [h_eq] at h_s
  exact h_s.symm

/-- Measure-map form of leave-one-out convolution: pushing the product measure of
`supportPosDensity (f i)` forward under `x ↦ (x i₀, ∑ j ≠ i₀, x j)` yields
`(supportPosDensity (f i₀)).prod (supportPosDensity (omitLaplaceConv f i₀))`. -/
theorem map_split_sum_pi_supportPosDensity {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_nonneg : ∀ i x, x ∈ Ioi (0 : ℝ) → 0 ≤ f i x)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hf_tot : ∀ i, ∫ x in Ioi (0 : ℝ), f i x = 1) (i₀ : ι) :
    (Measure.pi fun i ↦ supportPosDensity (f i)).map
        (fun x : ι → ℝ ↦ (x i₀, ∑ j : {j : ι // j ≠ i₀}, x j.1)) =
      (supportPosDensity (f i₀)).prod (supportPosDensity (omitLaplaceConv f i₀)) := by
  let _ : ∀ i, IsProbabilityMeasure (supportPosDensity (f i)) := fun i ↦
    isProbabilityMeasure_supportPosDensity (hf_nonneg i) (hf_tot i) (hf_int i)
  have h_int_omit : IntegrableOn (omitLaplaceConv f i₀) (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_exp_mul_omitLaplaceConv (s := 0)
      (fun i ↦ by simpa using hf_int i) i₀
    simpa using h0
  let _ : IsFiniteMeasure (supportPosDensity (omitLaplaceConv f i₀)) :=
    isFiniteMeasure_supportPosDensity (fun x hx ↦ omitLaplaceConv_nonneg hf_nonneg i₀ hx)
      h_int_omit
  let P : Measure (ι → ℝ) := Measure.pi fun i ↦ supportPosDensity (f i)
  have hindep : iIndepFun (fun i (x : ι → ℝ) ↦ x i) P :=
    iIndepFun_pi fun i ↦ aemeasurable_id
  have hlaw : ∀ i, HasLaw (fun x : ι → ℝ ↦ x i) (supportPosDensity (f i)) P := fun i ↦
    ⟨measurable_pi_apply i |>.aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have h_pair := indepFun_self_sum_omitLaplaceConv hindep
    (fun i ↦ (hlaw i).aemeasurable) i₀
  have h_sum_law := hasLaw_sum_omitLaplaceConv hindep hf_meas hf_nonneg hf_int hlaw i₀
  have h_prod := (indepFun_iff_hasLaw_prodMk_prod (hlaw i₀) h_sum_law).mp h_pair
  exact h_prod.map_eq

end Papers.arxiv_2106_06779

end
