module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.DuhamelKernel
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Dyson–Volterra Symmetry and Chapman–Kolmogorov Semigroup Identity

This module establishes the right-hand Duhamel recursion, spatial symmetry
`p(t, x, y) = p(t, y, x)`, right-hand Duhamel integral equation, antidiagonal termwise
convolution identity, and Chapman–Kolmogorov semigroup identity
`∫ p(t, x, z) p(s, z, y) dz = p(t + s, x, y)` for the Dyson–Volterra fundamental solution
`dysonKernel v` from Section 2 (`\label{duh}`) of Koralov and Vainberg, *Global Limit Theorem
for Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped Convolution ENNReal NNReal Nat

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SpaceTime (d : ℕ) := ℝ × Space d × Space d

section SymmetryAndChapmanKolmogorov

variable {d : ℕ}

private theorem p0_neg (t : ℝ) (x : Space d) : p0 t (-x) = p0 t x := by
  rw [p0_eq, p0_eq, norm_neg]

private theorem p0_sub_comm (t : ℝ) (x y : Space d) : p0 t (x - y) = p0 t (y - x) := by
  rw [← neg_sub, p0_neg]

private theorem integral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ S, f i a) μ ∧
      (∫ a, ∑ i ∈ S, f i a ∂μ) = ∑ i ∈ S, ∫ a, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj' := hf j (Finset.mem_insert_self j S)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj'.add hS.1, by rw [integral_add hj' hS.1, hS.2]⟩

/-- Spatial Chapman–Kolmogorov integral `∫ z, p₀(t, x - z) p₀(s, z - y) dz = p₀(t + s, x - y)`
for the unperturbed heat kernel with `t, s > 0`. -/
theorem integral_p0_mul_p0_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, p0 t (x - z) * p0 s (z - y)) = p0 (t + s) (x - y) := by
  rw [← congr_fun (p0_convolution_p0 (d := d) ht hs) (x - y), convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [show (fun z ↦ p0 t (x - z) * p0 s (z - y)) =
      fun z ↦ (fun u ↦ p0 t u * p0 s ((x - y) - u)) (x - z) by
    ext z; simp only [sub_sub_sub_cancel_left],
    integral_sub_left_eq_self (μ := volume) (fun u ↦ p0 t u * p0 s ((x - y) - u)) x]

/-- Integrability of `z ↦ p₀(t, x - z) p₀(s, z - y)` for `t, s > 0`. -/
theorem integrable_p0_mul_p0_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z ↦ p0 t (x - z) * p0 s (z - y) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_p0_mul_p0_add ht hs]
  exact (p0_pos (add_pos ht hs) (x - y)).ne'

private theorem measurable_p0_pair : Measurable fun q : ℝ × Space d ↦ p0 q.1 q.2 := by
  rw [show (fun q : ℝ × Space d ↦ p0 q.1 q.2) =
      fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) by
    ext q; exact p0_eq q.1 q.2]
  fun_prop

private theorem integrable_const_prod_p0_mul_p0 {S : Set ℝ} (hS : volume S ≠ ⊤)
    {C t₁ t₂ : ℝ} (hC : 0 ≤ C) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x y : Space d) :
    Integrable (fun uw : ℝ × Space d ↦ C * (p0 t₁ (x - uw.2) * p0 t₂ (uw.2 - y)))
      ((volume.restrict S).prod volume) := by
  have hm : Measurable fun uw : ℝ × Space d ↦ C * (p0 t₁ (x - uw.2) * p0 t₂ (uw.2 - y)) :=
    measurable_const.mul ((measurable_p0_pair.comp (measurable_const.prodMk
      (measurable_const.sub measurable_snd))).mul
      (measurable_p0_pair.comp (measurable_const.prodMk (measurable_snd.sub measurable_const))))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  refine ⟨ae_of_all _ fun _ ↦ (integrable_p0_mul_p0_add ht₁ ht₂ x y).const_mul C, ?_⟩
  refine (integrable_const (C * p0 (t₁ + t₂) (x - y))).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [fun z ↦ Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (p0_pos ht₁ (x - z)).le
    (p0_pos ht₂ (z - y)).le))]
  rw [integral_const_mul, integral_p0_mul_p0_add ht₁ ht₂]

private theorem integrable_triple_p0 {t₁ t₂ t₃ C : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht₃ : 0 < t₃) (hC : 0 ≤ C) (x y : Space d) :
    Integrable (fun wz : Space d × Space d ↦
      C * (p0 t₁ (x - wz.1) * p0 t₂ (wz.1 - wz.2) * p0 t₃ (wz.2 - y)))
      ((volume : Measure (Space d)).prod volume) ∧
    (∫ wz : Space d × Space d,
      C * (p0 t₁ (x - wz.1) * p0 t₂ (wz.1 - wz.2) * p0 t₃ (wz.2 - y))
      ∂((volume : Measure (Space d)).prod volume)) =
      C * p0 (t₁ + t₂ + t₃) (x - y) := by
  have hm : Measurable fun wz : Space d × Space d ↦
      C * (p0 t₁ (x - wz.1) * p0 t₂ (wz.1 - wz.2) * p0 t₃ (wz.2 - y)) :=
    measurable_const.mul (((measurable_p0_pair.comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
      (measurable_p0_pair.comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd)))).mul
      (measurable_p0_pair.comp
        (measurable_const.prodMk (measurable_snd.sub measurable_const))))
  have heq_z : ∀ z : Space d, (∫ w, C * (p0 t₁ (x - w) * p0 t₂ (w - z) * p0 t₃ (z - y))) =
      C * (p0 (t₁ + t₂) (x - z) * p0 t₃ (z - y)) := fun z ↦ by
    rw [show (fun w ↦ C * (p0 t₁ (x - w) * p0 t₂ (w - z) * p0 t₃ (z - y))) =
        fun w ↦ (C * p0 t₃ (z - y)) * (p0 t₁ (x - w) * p0 t₂ (w - z)) by ext w; ring,
      integral_const_mul, integral_p0_mul_p0_add ht₁ ht₂ x z]; ring
  have hint : Integrable (fun wz : Space d × Space d ↦
      C * (p0 t₁ (x - wz.1) * p0 t₂ (wz.1 - wz.2) * p0 t₃ (wz.2 - y)))
      ((volume : Measure (Space d)).prod volume) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · rw [show (fun w ↦ C * (p0 t₁ (x - w) * p0 t₂ (w - z) * p0 t₃ (z - y))) =
          fun w ↦ (C * p0 t₃ (z - y)) * (p0 t₁ (x - w) * p0 t₂ (w - z)) by ext w; ring]
      exact (integrable_p0_mul_p0_add ht₁ ht₂ x z).const_mul _
    · simp_rw [fun w z ↦ Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (mul_nonneg
        (p0_pos ht₁ (x - w)).le (p0_pos ht₂ (w - z)).le) (p0_pos ht₃ (z - y)).le)), heq_z]
      exact (integrable_p0_mul_p0_add (add_pos ht₁ ht₂) ht₃ x y).const_mul _
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]; simp_rw [heq_z]
  rw [integral_const_mul, integral_p0_mul_p0_add (add_pos ht₁ ht₂) ht₃ x y]

private def dysonPos (v : Space d → ℝ) : ℕ → SpaceTime d → ℝ
  | 0, q => p0 q.1 (q.2.1 - q.2.2)
  | n + 1, q => q.1 * ∫ θ in Ioo (0 : ℝ) 1, ∫ z,
      p0 (q.1 * (1 - θ)) (q.2.1 - z) * v z * dysonPos v n (q.1 * θ, z, q.2.2)

private theorem measurable_dysonPos {v : Space d → ℝ} (hv : Measurable v) :
    ∀ n : ℕ, Measurable (dysonPos v n)
  | 0 => measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd))
  | n + 1 => by
      have ih := measurable_dysonPos hv n
      have hF : Measurable fun p : (SpaceTime d × ℝ) × Space d ↦
          p0 (p.1.1.1 * (1 - p.1.2)) (p.1.1.2.1 - p.2) * v p.2 *
            dysonPos v n (p.1.1.1 * p.1.2, p.2, p.1.1.2.2) :=
        ((measurable_p0_pair.comp
          ((measurable_fst.fst.fst.mul (measurable_const.sub measurable_fst.snd)).prodMk
            (measurable_fst.fst.snd.fst.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
          (ih.comp ((measurable_fst.fst.fst.mul measurable_fst.snd).prodMk
            (measurable_snd.prodMk measurable_fst.fst.snd.snd)))
      exact measurable_fst.mul
        hF.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

private theorem dysonPos_eq_dysonTerm {v : Space d → ℝ} :
    ∀ (n : ℕ) {t : ℝ} (_ht : 0 < t) (x y : Space d),
      dysonPos v n (t, x, y) = dysonTerm v n t x y
  | 0, _, _, _, _ => rfl
  | n + 1, t, ht, x, y => by
      dsimp only [dysonPos]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s ↦ ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y) ht.ne'
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [dysonTerm_succ, show (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z *
          dysonTerm v n s z y) = t * ∫ θ in (0 : ℝ)..1, ∫ z,
          p0 (t - t * θ) (x - z) * v z * dysonTerm v n (t * θ) z y by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul],
        intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      congr 1 with z
      rw [show t - t * θ = t * (1 - θ) by ring, dysonPos_eq_dysonTerm n (mul_pos ht hθ.1)]

private theorem aestronglyMeasurable_dysonTerm_of_pos {v : Space d → ℝ} (hv : Measurable v)
    (n : ℕ) {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → SpaceTime d}
    (hf : Measurable f) (hpos : ∀ᵐ a ∂μ, 0 < (f a).1) :
    AEStronglyMeasurable (fun a ↦ dysonTerm v n (f a).1 (f a).2.1 (f a).2.2) μ := by
  refine ((measurable_dysonPos hv n).comp hf).aestronglyMeasurable.congr ?_
  filter_upwards [hpos] with a ha using dysonPos_eq_dysonTerm n ha _ _

/-- Joint `AEStronglyMeasurable` regularity of `dysonKernel v` along any measurable map into
`(0, ∞) × ℝᵈ × ℝᵈ`. -/
theorem aestronglyMeasurable_dysonKernel_of_pos {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Measurable v) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hpos : ∀ᵐ a ∂μ, 0 < (f a).1) :
    AEStronglyMeasurable (fun a ↦ dysonKernel v (f a).1 (f a).2.1 (f a).2.2) μ := by
  simp_rw [dysonKernel_def]
  exact AEMeasurable.aestronglyMeasurable
    (AEMeasurable.tsum fun n ↦ (aestronglyMeasurable_dysonTerm_of_pos hv n hf hpos).aemeasurable)

/-- Right-Duhamel recursion for the iterated Duhamel terms: for `t > 0`,
`pₙ₊₁(t, x, y) = ∫₀ᵗ ∫_{ℝᵈ} pₙ(t - s, x, z) v(z) p₀(s, z - y) dz ds`. -/
theorem dysonTerm_succ_right {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    ∀ (n : ℕ) {t : ℝ} (_ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)),
      dysonTerm v (n + 1) t x y =
        ∫ s in (0 : ℝ)..t, ∫ z, dysonTerm v n (t - s) x z * v z * p0 s (z - y)
  | 0, _, _, _, _ => rfl
  | n + 1, t, ht, x, y => by
      let μt : Measure ℝ := volume.restrict (Ioo 0 t)
      let μE : Measure (Space d) := volume
      let S : Set ((ℝ × ℝ) × (Space d × Space d)) := {p | 0 < p.1.2 ∧ p.1.2 < p.1.1 ∧ p.1.1 < t}
      have hS_meas : MeasurableSet S :=
        ((isOpen_lt continuous_const continuous_fst.snd).inter
          ((isOpen_lt continuous_fst.snd continuous_fst.fst).inter
            (isOpen_lt continuous_fst.fst continuous_const))).measurableSet
      let raw : (ℝ × ℝ) × (Space d × Space d) → ℝ := fun p ↦
        p0 (t - p.1.1) (x - p.2.1) * v p.2.1 *
          dysonTerm v n (p.1.1 - p.1.2) p.2.1 p.2.2 * v p.2.2 * p0 p.1.2 (p.2.2 - y)
      let H := S.indicator raw
      let C : ℝ := M ^ 2 * ((M * t) ^ n / (n ! : ℝ))
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      let Bnd : (ℝ × ℝ) × (Space d × Space d) → ℝ := S.indicator fun p ↦
        C * (p0 (t - p.1.1) (x - p.2.1) * p0 (p.1.1 - p.1.2) (p.2.1 - p.2.2) *
          p0 p.1.2 (p.2.2 - y))
      have hH_aesm : AEStronglyMeasurable H ((μt.prod μt).prod (μE.prod μE)) := by
        rw [aestronglyMeasurable_indicator_iff hS_meas]
        have hm1 : Measurable fun p : (ℝ × ℝ) × (Space d × Space d) ↦
            p0 (t - p.1.1) (x - p.2.1) * v p.2.1 * v p.2.2 * p0 p.1.2 (p.2.2 - y) :=
          (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
            (measurable_const.sub measurable_snd.fst))).mul (hv.comp measurable_snd.fst)).mul
            (hv.comp measurable_snd.snd)).mul
            (measurable_p0_pair.comp (measurable_fst.snd.prodMk
              (measurable_snd.snd.sub measurable_const)))
        have hm2 := aestronglyMeasurable_dysonTerm_of_pos hv n
          (μ := ((μt.prod μt).prod (μE.prod μE)).restrict S)
          (f := fun p : (ℝ × ℝ) × Space d × Space d ↦ (p.1.1 - p.1.2, p.2.1, p.2.2)) (by fun_prop)
          (by filter_upwards [ae_restrict_mem hS_meas] with p hp; exact sub_pos.mpr hp.2.1)
        exact (hm1.aestronglyMeasurable.mul hm2).congr
          (ae_of_all _ fun p ↦ by simp only [raw, Pi.mul_apply]; ring)
      have hdom_point : ∀ p : (ℝ × ℝ) × (Space d × Space d), ‖H p‖ ≤ Bnd p := fun p ↦ by
        by_cases hp : p ∈ S
        · simp only [H, Bnd, indicator_of_mem hp, raw]
          rcases hp with ⟨hs0, hsu, hut⟩
          have hmt : (M * (p.1.1 - p.1.2)) ^ n ≤ (M * t) ^ n :=
            pow_le_pow_left₀ (mul_nonneg hM (sub_nonneg.mpr hsu.le))
              (mul_le_mul_of_nonneg_left (by linarith) hM) n
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (p0_pos (sub_pos.mpr hut) _), abs_of_pos (p0_pos hs0 _)]
          have ih_t := (abs_dysonTerm_le hv hM hvM (sub_pos.mpr hsu) n p.2.1 p.2.2).trans
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
              (p0_pos (sub_pos.mpr hsu) _).le)
          have hnn_mid : 0 ≤ p0 (t - p.1.1) (x - p.2.1) * M *
              ((M * t) ^ n / (n ! : ℝ) * p0 (p.1.1 - p.1.2) (p.2.1 - p.2.2)) :=
            mul_nonneg (mul_nonneg (p0_pos (sub_pos.mpr hut) _).le hM)
              (mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hM ht.le) _) (Nat.cast_nonneg _))
                (p0_pos (sub_pos.mpr hsu) _).le)
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left (hvM p.2.1) (p0_pos (sub_pos.mpr hut) (x - p.2.1)).le)
            ih_t (abs_nonneg _) (mul_nonneg (p0_pos (sub_pos.mpr hut) (x - p.2.1)).le hM))
            (hvM p.2.2) (abs_nonneg _) hnn_mid) (p0_pos hs0 (p.2.2 - y)).le
          dsimp only [C]; linarith [show p0 (t - p.1.1) (x - p.2.1) * M *
            ((M * t) ^ n / (n ! : ℝ) * p0 (p.1.1 - p.1.2) (p.2.1 - p.2.2)) * M *
            p0 p.1.2 (p.2.2 - y) = M ^ 2 * ((M * t) ^ n / (n ! : ℝ)) *
            (p0 (t - p.1.1) (x - p.2.1) * p0 (p.1.1 - p.1.2) (p.2.1 - p.2.2) *
              p0 p.1.2 (p.2.2 - y)) by ring]
        · simp [H, Bnd, indicator_of_notMem hp]
      have hH_int : Integrable H ((μt.prod μt).prod (μE.prod μE)) := by
        have hBnd_aesm : AEStronglyMeasurable Bnd ((μt.prod μt).prod (μE.prod μE)) := by
          rw [aestronglyMeasurable_indicator_iff hS_meas]
          have hmB : Measurable fun p : (ℝ × ℝ) × (Space d × Space d) ↦
              C * (p0 (t - p.1.1) (x - p.2.1) * p0 (p.1.1 - p.1.2) (p.2.1 - p.2.2) *
                p0 p.1.2 (p.2.2 - y)) :=
            measurable_const.mul (((measurable_p0_pair.comp
              ((measurable_const.sub measurable_fst.fst).prodMk
                (measurable_const.sub measurable_snd.fst))).mul
              (measurable_p0_pair.comp ((measurable_fst.fst.sub measurable_fst.snd).prodMk
                (measurable_snd.fst.sub measurable_snd.snd)))).mul
              (measurable_p0_pair.comp (measurable_fst.snd.prodMk
                (measurable_snd.snd.sub measurable_const))))
          exact hmB.aestronglyMeasurable
        have hBnd_int : Integrable Bnd ((μt.prod μt).prod (μE.prod μE)) := by
          rw [integrable_prod_iff hBnd_aesm]
          have _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
          refine ⟨ae_of_all _ fun us ↦ ?_, ?_⟩
          · by_cases hus : 0 < us.2 ∧ us.2 < us.1 ∧ us.1 < t
            · rw [show (fun wz ↦ Bnd (us, wz)) = fun wz ↦ C * (p0 (t - us.1) (x - wz.1) *
                  p0 (us.1 - us.2) (wz.1 - wz.2) * p0 us.2 (wz.2 - y)) by
                ext wz; simp [Bnd, S, hus]]
              exact (integrable_triple_p0 (sub_pos.mpr hus.2.2) (sub_pos.mpr hus.2.1) hus.1
                hC_nn x y).1
            · rw [show (fun wz ↦ Bnd (us, wz)) = 0 by ext wz; simp [Bnd, S, hus]]
              exact integrable_zero _ _ _
          · refine (integrable_const (C * p0 t (x - y))).mono'
              hBnd_aesm.norm.integral_prod_right' (ae_of_all _ fun us ↦ ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            by_cases hus : 0 < us.2 ∧ us.2 < us.1 ∧ us.1 < t
            · simp_rw [fun wz ↦ show ‖Bnd (us, wz)‖ = C * (p0 (t - us.1) (x - wz.1) *
                  p0 (us.1 - us.2) (wz.1 - wz.2) * p0 us.2 (wz.2 - y)) by
                rw [show Bnd (us, wz) = C * (p0 (t - us.1) (x - wz.1) *
                  p0 (us.1 - us.2) (wz.1 - wz.2) * p0 us.2 (wz.2 - y)) by simp [Bnd, S, hus],
                  Real.norm_of_nonneg (mul_nonneg hC_nn (mul_nonneg (mul_nonneg
                    (p0_pos (sub_pos.mpr hus.2.2) _).le (p0_pos (sub_pos.mpr hus.2.1) _).le)
                    (p0_pos hus.1 _).le))]]
              have hev := (integrable_triple_p0 (sub_pos.mpr hus.2.2) (sub_pos.mpr hus.2.1) hus.1
                hC_nn x y).2
              rw [show t - us.1 + (us.1 - us.2) + us.2 = t by ring] at hev; exact hev.le
            · simp_rw [show ∀ wz, ‖Bnd (us, wz)‖ = 0 by intro wz; simp [Bnd, S, hus], integral_zero]
              exact mul_nonneg hC_nn (p0_pos ht _).le
        exact hBnd_int.mono' hH_aesm (ae_of_all _ hdom_point)
      have hslice_int : ∀ us : ℝ × ℝ, Integrable (fun wz ↦ H (us, wz)) (μE.prod μE) := fun us ↦ by
        by_cases hus : 0 < us.2 ∧ us.2 < us.1 ∧ us.1 < t
        · have hB_us : (fun wz ↦ Bnd (us, wz)) = fun wz ↦ C * (p0 (t - us.1) (x - wz.1) *
              p0 (us.1 - us.2) (wz.1 - wz.2) * p0 us.2 (wz.2 - y)) := by ext wz; simp [Bnd, S, hus]
          have hH_us_aesm : AEStronglyMeasurable (fun wz : Space d × Space d ↦ H (us, wz))
              (μE.prod μE) := by
            have hm1 : Measurable fun wz : Space d × Space d ↦
                p0 (t - us.1) (x - wz.1) * v wz.1 * v wz.2 * p0 us.2 (wz.2 - y) :=
              (((measurable_p0_pair.comp (measurable_const.prodMk
                (measurable_const.sub measurable_fst))).mul (hv.comp measurable_fst)).mul
                (hv.comp measurable_snd)).mul
                (measurable_p0_pair.comp (measurable_const.prodMk
                  (measurable_snd.sub measurable_const)))
            have hm2 := aestronglyMeasurable_dysonTerm_of_pos hv n (μ := μE.prod μE)
              (f := fun wz : Space d × Space d ↦ (us.1 - us.2, wz.1, wz.2)) (by fun_prop)
              (ae_of_all _ fun _ ↦ sub_pos.mpr hus.2.1)
            exact (hm1.aestronglyMeasurable.mul hm2).congr (ae_of_all _ fun wz ↦ by
              simp only [H, indicator_of_mem (show (us, wz) ∈ S from hus), raw, Pi.mul_apply]; ring)
          exact (hB_us ▸ (integrable_triple_p0 (sub_pos.mpr hus.2.2) (sub_pos.mpr hus.2.1) hus.1
            hC_nn x y).1).mono' hH_us_aesm (ae_of_all _ fun wz ↦ hdom_point (us, wz))
        · rw [show (fun wz ↦ H (us, wz)) = 0 by ext wz; simp [H, S, hus]]
          exact integrable_zero _ _ _
      have hlhs : dysonTerm v (n + 2) t x y = ∫ p, H p ∂((μt.prod μt).prod (μE.prod μE)) := by
        rw [integral_prod _ hH_int, integral_prod _ hH_int.integral_prod_left,
          dysonTerm_succ, intervalIntegral.integral_of_le ht.le,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [((integrable_prod_iff hH_int.integral_prod_left.aestronglyMeasurable).mp
          hH_int.integral_prod_left).1, ae_restrict_mem measurableSet_Ioo] with u hint_s_oo hu
        have hrew_u : (∫ s in Ioo 0 t, ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) =
            ∫ s in Ioo 0 u, ∫ w, ∫ z, raw ((u, s), (w, z)) := by
          have hint_s : IntegrableOn (fun s ↦ ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) (Ioc 0 t) :=
            IntegrableOn.congr_set_ae hint_s_oo Ioo_ae_eq_Ioc.symm
          have h0_ut : (∫ s in Ioc u t, ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              have hzero : (fun wz ↦ H ((u, s), wz)) = fun _ ↦ 0 := by
                ext wz; simp [H, S, hs.1.not_gt]
              rw [hzero, integral_zero]
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hu.1.le hu.2.le,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_s.mono_set (Ioc_subset_Ioc_right hu.2.le))
              (hint_s.mono_set (Ioc_subset_Ioc_left hu.1.le)),
            h0_ut, add_zero, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [integral_prod _ (hslice_int (u, s))]
          refine integral_congr_ae (ae_of_all _ fun w ↦ integral_congr_ae (ae_of_all _ fun z ↦ ?_))
          dsimp only
          exact indicator_of_mem (show ((u, s), (w, z)) ∈ S from ⟨hs.1, hs.2, hu.2⟩) raw
        have hsw_int : Integrable (fun sw : ℝ × Space d ↦
            ∫ z, raw ((u, sw.1), (sw.2, z))) ((volume.restrict (Ioo 0 u)).prod μE) := by
          have hae_s : ∀ᵐ sw ∂((volume.restrict (Ioo 0 u)).prod μE), sw.1 ∈ Ioo (0 : ℝ) u := by
            rw [ae_iff, show {sw : ℝ × Space d | sw.1 ∉ Ioo 0 u} = (Ioo (0 : ℝ) u)ᶜ ×ˢ univ by
              ext sw; simp, Measure.prod_prod]; simp
          have hraw_aesm : AEStronglyMeasurable (fun swz : (ℝ × Space d) × Space d ↦
              raw ((u, swz.1.1), (swz.1.2, swz.2)))
              (((volume.restrict (Ioo 0 u)).prod μE).prod μE) := by
            have hm1 : Measurable fun swz : (ℝ × Space d) × Space d ↦
                p0 (t - u) (x - swz.1.2) * v swz.1.2 * v swz.2 * p0 swz.1.1 (swz.2 - y) :=
              (((measurable_p0_pair.comp (measurable_const.prodMk
                (measurable_const.sub measurable_fst.snd))).mul (hv.comp measurable_fst.snd)).mul
                (hv.comp measurable_snd)).mul
                (measurable_p0_pair.comp (measurable_fst.fst.prodMk
                  (measurable_snd.sub measurable_const)))
            have hTu : ∀ᵐ swz ∂(((volume.restrict (Ioo 0 u)).prod μE).prod μE),
                0 < u - swz.1.1 :=
              Measure.quasiMeasurePreserving_fst.ae (hae_s.mono fun _ h ↦ sub_pos.mpr h.2)
            exact (hm1.aestronglyMeasurable.mul (aestronglyMeasurable_dysonTerm_of_pos hv n
              (f := fun swz : (ℝ × Space d) × Space d ↦ (u - swz.1.1, swz.1.2, swz.2))
              (by fun_prop) hTu)).congr
              (ae_of_all _ fun swz ↦ by simp only [raw, Pi.mul_apply]; ring)
          refine (integrable_const_prod_p0_mul_p0 measure_Ioo_lt_top.ne hC_nn
            (sub_pos.mpr hu.2) hu.1 x y).mono' hraw_aesm.integral_prod_right' ?_
          filter_upwards [hae_s] with sw hs
          have hint_z : Integrable (fun z ↦ (C * p0 (t - u) (x - sw.2)) *
              (p0 (u - sw.1) (sw.2 - z) * p0 sw.1 (z - y))) μE :=
            (integrable_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1 sw.2 y).const_mul _
          calc ‖∫ z, raw ((u, sw.1), (sw.2, z))‖
              ≤ ∫ z, (C * p0 (t - u) (x - sw.2)) *
                  (p0 (u - sw.1) (sw.2 - z) * p0 sw.1 (z - y)) :=
                norm_integral_le_of_norm_le hint_z (ae_of_all _ fun z ↦ by
                  have hd := hdom_point ((u, sw.1), (sw.2, z))
                  simp only [H, Bnd, indicator_of_mem (show ((u, sw.1), (sw.2, z)) ∈ S from
                    ⟨hs.1, hs.2, hu.2⟩)] at hd
                  linarith [show (C * p0 (t - u) (x - sw.2)) *
                    (p0 (u - sw.1) (sw.2 - z) * p0 sw.1 (z - y)) =
                    C * (p0 (t - u) (x - sw.2) * p0 (u - sw.1) (sw.2 - z) *
                      p0 sw.1 (z - y)) by ring])
            _ = C * (p0 (t - u) (x - sw.2) * p0 u (sw.2 - y)) := by
                rw [integral_const_mul, integral_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1,
                  sub_add_cancel]; ring
        rw [hrew_u, integral_integral_swap hsw_int]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only
        have hw_pull : (fun s : ℝ ↦ ∫ z, raw ((u, s), (w, z))) = fun s ↦
            (p0 (t - u) (x - w) * v w) *
              ∫ z, dysonTerm v n (u - s) w z * v z * p0 s (z - y) := by
          ext s; rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [raw]; ring)
        rw [hw_pull, integral_const_mul, dysonTerm_succ_right hv hM hvM n hu.1 w y,
          intervalIntegral.integral_of_le hu.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc, mul_assoc]
      have hrhs : (∫ s in (0 : ℝ)..t, ∫ z, dysonTerm v (n + 1) (t - s) x z * v z * p0 s (z - y)) =
          ∫ p, H p ∂((μt.prod μt).prod (μE.prod μE)) := by
        rw [integral_prod _ hH_int, integral_prod_symm _ hH_int.integral_prod_left,
          intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [((integrable_prod_iff' hH_int.integral_prod_left.aestronglyMeasurable).mp
          hH_int.integral_prod_left).1, ae_restrict_mem measurableSet_Ioo] with s hint_u_oo hs
        have hrew_s : (∫ u in Ioo 0 t, ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) =
            ∫ u in Ioo s t, ∫ z, ∫ w, raw ((u, s), (w, z)) := by
          have hint_u : IntegrableOn (fun u ↦ ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) (Ioc 0 t) :=
            IntegrableOn.congr_set_ae hint_u_oo Ioo_ae_eq_Ioc.symm
          have h0_0s : (∫ u in Ioc 0 s, ∫ wz, H ((u, s), wz) ∂(μE.prod μE)) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
              have hzero : (fun wz ↦ H ((u, s), wz)) = fun _ ↦ 0 := by
                ext wz; simp [H, S, hu.2.not_gt]
              rw [hzero, integral_zero]
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hs.1.le hs.2.le,
            setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_u.mono_set (Ioc_subset_Ioc_right hs.2.le))
              (hint_u.mono_set (Ioc_subset_Ioc_left hs.1.le)),
            h0_0s, zero_add, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          rw [integral_prod_symm _ (hslice_int (u, s))]
          refine integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_))
          dsimp only
          exact indicator_of_mem (show ((u, s), (w, z)) ∈ S from ⟨hs.1, hu.1, hu.2⟩) raw
        have huz_int : Integrable (fun uz : ℝ × Space d ↦
            ∫ w, raw ((uz.1, s), (w, uz.2))) ((volume.restrict (Ioo s t)).prod μE) := by
          have hae_u : ∀ᵐ uz ∂((volume.restrict (Ioo s t)).prod μE), uz.1 ∈ Ioo s t := by
            rw [ae_iff, show {uz : ℝ × Space d | uz.1 ∉ Ioo s t} = (Ioo s t)ᶜ ×ˢ univ by
              ext uz; simp, Measure.prod_prod]; simp
          have hraw_aesm : AEStronglyMeasurable (fun uzw : (ℝ × Space d) × Space d ↦
              raw ((uzw.1.1, s), (uzw.2, uzw.1.2)))
              (((volume.restrict (Ioo s t)).prod μE).prod μE) := by
            have hm1 : Measurable fun uzw : (ℝ × Space d) × Space d ↦
                p0 (t - uzw.1.1) (x - uzw.2) * v uzw.2 * v uzw.1.2 * p0 s (uzw.1.2 - y) :=
              (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
                (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
                (hv.comp measurable_fst.snd)).mul
                (measurable_p0_pair.comp (measurable_const.prodMk
                  (measurable_fst.snd.sub measurable_const)))
            have hTs : ∀ᵐ uzw ∂(((volume.restrict (Ioo s t)).prod μE).prod μE),
                0 < uzw.1.1 - s :=
              Measure.quasiMeasurePreserving_fst.ae (hae_u.mono fun _ h ↦ sub_pos.mpr h.1)
            exact (hm1.aestronglyMeasurable.mul (aestronglyMeasurable_dysonTerm_of_pos hv n
              (f := fun uzw : (ℝ × Space d) × Space d ↦ (uzw.1.1 - s, uzw.2, uzw.1.2))
              (by fun_prop) hTs)).congr
              (ae_of_all _ fun uzw ↦ by simp only [raw, Pi.mul_apply]; ring)
          refine (integrable_const_prod_p0_mul_p0 measure_Ioo_lt_top.ne hC_nn
            (sub_pos.mpr hs.2) hs.1 x y).mono' hraw_aesm.integral_prod_right' ?_
          filter_upwards [hae_u] with uz hu
          have hint_w : Integrable (fun w ↦ (C * p0 s (uz.2 - y)) *
              (p0 (t - uz.1) (x - w) * p0 (uz.1 - s) (w - uz.2))) μE :=
            (integrable_p0_mul_p0_add (sub_pos.mpr hu.2) (sub_pos.mpr hu.1) x uz.2).const_mul _
          calc ‖∫ w, raw ((uz.1, s), (w, uz.2))‖
              ≤ ∫ w, (C * p0 s (uz.2 - y)) *
                  (p0 (t - uz.1) (x - w) * p0 (uz.1 - s) (w - uz.2)) :=
                norm_integral_le_of_norm_le hint_w (ae_of_all _ fun w ↦ by
                  have hd := hdom_point ((uz.1, s), (w, uz.2))
                  simp only [H, Bnd, indicator_of_mem (show ((uz.1, s), (w, uz.2)) ∈ S from
                    ⟨hs.1, hu.1, hu.2⟩)] at hd
                  linarith [show (C * p0 s (uz.2 - y)) *
                    (p0 (t - uz.1) (x - w) * p0 (uz.1 - s) (w - uz.2)) =
                    C * (p0 (t - uz.1) (x - w) * p0 (uz.1 - s) (w - uz.2) *
                      p0 s (uz.2 - y)) by ring])
            _ = C * (p0 (t - s) (x - uz.2) * p0 s (uz.2 - y)) := by
                rw [integral_const_mul,
                  integral_p0_mul_p0_add (sub_pos.mpr hu.2) (sub_pos.mpr hu.1),
                  show t - uz.1 + (uz.1 - s) = t - s by ring]; ring
        rw [hrew_s, integral_integral_swap huz_int]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hz_pull : (fun u : ℝ ↦ ∫ w, raw ((u, s), (w, z))) = fun u ↦
            (∫ w, p0 (t - s - (u - s)) (x - w) * v w * dysonTerm v n (u - s) w z) *
              (v z * p0 s (z - y)) := by
          ext u; rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only [raw]; rw [sub_sub_sub_cancel_right]; ring
        have hshift := intervalIntegral.integral_comp_sub_right
          (fun r ↦ ∫ w, p0 (t - s - r) (x - w) * v w * dysonTerm v n r w z) s
          (a := s) (b := t)
        rw [sub_self] at hshift
        rw [hz_pull, integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hs.2.le, hshift, ← dysonTerm_succ, mul_assoc]
      exact hlhs.trans hrhs.symm

/-- Spatial symmetry `pₙ(t, x, y) = pₙ(t, y, x)` of each iterated Duhamel term for `t > 0`. -/
theorem dysonTerm_symm {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    ∀ (n : ℕ) {t : ℝ} (_ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)),
      dysonTerm v n t x y = dysonTerm v n t y x
  | 0, _, _, x, y => p0_sub_comm _ x y
  | n + 1, t, ht, x, y => by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s ↦ ∫ z, dysonTerm v n (t - s) y z * v z * p0 s (z - x)) t
        (a := (0 : ℝ)) (b := t)
      simp only [sub_self, sub_zero] at hsub
      rw [dysonTerm_succ, dysonTerm_succ_right hv hM hvM n ht, ← hsub,
        intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      congr 1 with z
      rw [sub_sub_cancel, p0_sub_comm (t - s) x z,
        dysonTerm_symm hv hM hvM n hs.1 z y]; ring

/-- Spatial symmetry `p(t, x, y) = p(t, y, x)` of the Dyson–Volterra fundamental solution for
`t > 0` (`\label{duh}`). -/
theorem dysonKernel_symm {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel v t x y = dysonKernel v t y x := by
  simp_rw [dysonKernel_def, dysonTerm_symm hv hM hvM _ ht x y]

/-- Right-hand Duhamel integral equation (`\label{duh}`): for `t > 0`,
`p(t, x, y) = p₀(t, x - y) + ∫₀ᵗ ∫_{ℝᵈ} p(t - s, x, z) v(z) p₀(s, z - y) dz ds`. -/
theorem dysonKernel_eq_p0_add_duhamel_right {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel v t x y =
      p0 t (x - y) + ∫ s in (0 : ℝ)..t, ∫ z, dysonKernel v (t - s) x z * v z * p0 s (z - y) := by
  rw [dysonKernel_symm hv hM hvM ht x y, dysonKernel_eq_p0_add_duhamel hv hM hvM ht y x,
    p0_sub_comm t y x]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ ∫ z, dysonKernel v (t - s) x z * v z * p0 s (z - y)) t
    (a := (0 : ℝ)) (b := t)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub, intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  congr 1 with z
  rw [sub_sub_cancel, p0_sub_comm (t - s) y z, dysonKernel_symm hv hM hvM hs.1 z x]; ring

private theorem duhamel_step_fubini {v : Space d → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (j k : ℕ) {a b t₁ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht₁ : 0 < t₁) (x y : Space d) :
    (∫ u in Ioo 0 a, ∫ w,
      (∫ z, dysonTerm v j t₁ x z * p0 (b - u) (z - w)) * v w * dysonTerm v k u w y) =
    ∫ z, dysonTerm v j t₁ x z *
      (∫ u in Ioo 0 a, ∫ w, p0 (b - u) (z - w) * v w * dysonTerm v k u w y) := by
  let μE : Measure (Space d) := volume
  let C : ℝ := ((M * t₁) ^ j / (j ! : ℝ)) * (M * ((M * a) ^ k / (k ! : ℝ)))
  have hMa : 0 ≤ M * a := mul_nonneg hM ha.le
  have hMt₁ : 0 ≤ M * t₁ := mul_nonneg hM ht₁.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hstep_u : ∀ u ∈ Ioo (0 : ℝ) a,
      (∫ w, (∫ z, dysonTerm v j t₁ x z * p0 (b - u) (z - w)) * v w * dysonTerm v k u w y) =
      ∫ z, dysonTerm v j t₁ x z * (∫ w, p0 (b - u) (z - w) * v w * dysonTerm v k u w y) := by
    intro u hu
    have hbu : 0 < b - u := sub_pos.mpr (hu.2.trans_le hab)
    let G : Space d × Space d → ℝ := fun wz ↦
      dysonTerm v j t₁ x wz.2 * (p0 (b - u) (wz.2 - wz.1) * v wz.1 * dysonTerm v k u wz.1 y)
    have hG_aesm : AEStronglyMeasurable G (μE.prod μE) := by
      have h1 := aestronglyMeasurable_dysonTerm_of_pos hv j (μ := μE.prod μE)
        (f := fun wz : Space d × Space d ↦ (t₁, x, wz.2)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ht₁)
      have h2 : Measurable fun wz : Space d × Space d ↦ p0 (b - u) (wz.2 - wz.1) * v wz.1 :=
        (measurable_p0_pair.comp
          (measurable_const.prodMk (measurable_snd.sub measurable_fst))).mul
          (hv.comp measurable_fst)
      have h4 := aestronglyMeasurable_dysonTerm_of_pos hv k (μ := μE.prod μE)
        (f := fun wz : Space d × Space d ↦ (u, wz.1, y)) (by fun_prop)
        (ae_of_all _ fun _ ↦ hu.1)
      exact h1.mul (h2.aestronglyMeasurable.mul h4)
    have hG_int : Integrable G (μE.prod μE) := by
      refine (integrable_triple_p0 ht₁ hbu hu.1 hC x y).1.swap.mono' hG_aesm
        (ae_of_all _ fun wz ↦ ?_)
      dsimp only [G, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      have hmt : (M * u) ^ k ≤ (M * a) ^ k :=
        pow_le_pow_left₀ (mul_nonneg hM hu.1.le) (mul_le_mul_of_nonneg_left hu.2.le hM) k
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (p0_pos hbu _)]
      have h3 := (abs_dysonTerm_le hv hM hvM hu.1 k wz.1 y).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
          (p0_pos hu.1 _).le)
      have hnn_b : 0 ≤ (M * t₁) ^ j / (j ! : ℝ) * p0 t₁ (x - wz.2) :=
        mul_nonneg (div_nonneg (pow_nonneg hMt₁ _) (Nat.cast_nonneg _)) (p0_pos ht₁ _).le
      have hprod := mul_le_mul (abs_dysonTerm_le hv hM hvM ht₁ j x wz.2)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hvM wz.1) (p0_pos hbu (wz.2 - wz.1)).le) h3
          (abs_nonneg _) (mul_nonneg (p0_pos hbu (wz.2 - wz.1)).le hM))
        (mul_nonneg (mul_nonneg (p0_pos hbu (wz.2 - wz.1)).le (abs_nonneg _)) (abs_nonneg _)) hnn_b
      dsimp only [C]; linarith [hprod, show (M * t₁) ^ j / (j ! : ℝ) * p0 t₁ (x - wz.2) *
        (p0 (b - u) (wz.2 - wz.1) * M * ((M * a) ^ k / (k ! : ℝ) * p0 u (wz.1 - y))) =
        ((M * t₁) ^ j / (j ! : ℝ)) * (M * ((M * a) ^ k / (k ! : ℝ))) *
          (p0 t₁ (x - wz.2) * p0 (b - u) (wz.2 - wz.1) * p0 u (wz.1 - y)) by ring]
    have hinner : ∀ w, (∫ z, dysonTerm v j t₁ x z * p0 (b - u) (z - w)) * v w *
        dysonTerm v k u w y = ∫ z, G (w, z) := fun w ↦ by
      rw [← integral_mul_const, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [G]; ring)
    simp_rw [hinner]; rw [integral_integral_swap hG_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [G]; exact integral_const_mul _ _)
  rw [setIntegral_congr_fun measurableSet_Ioo hstep_u]
  let F : ℝ × Space d → ℝ := fun uz ↦
    dysonTerm v j t₁ x uz.2 * (∫ w, p0 (b - uz.1) (uz.2 - w) * v w * dysonTerm v k uz.1 w y)
  have hF_aesm : AEStronglyMeasurable F ((volume.restrict (Ioo 0 a)).prod μE) := by
    have h1 := aestronglyMeasurable_dysonTerm_of_pos hv j
      (μ := (volume.restrict (Ioo 0 a)).prod μE)
      (f := fun uz : ℝ × Space d ↦ (t₁, x, uz.2)) (by fun_prop)
      (ae_of_all _ fun _ ↦ ht₁)
    have hae_u : ∀ᵐ uzw ∂(((volume.restrict (Ioo 0 a)).prod μE).prod μE),
        uzw.1.1 ∈ Ioo (0 : ℝ) a := by
      rw [ae_iff, show {uzw : (ℝ × Space d) × Space d | uzw.1.1 ∉ Ioo 0 a} =
        ((Ioo (0 : ℝ) a)ᶜ ×ˢ univ) ×ˢ univ by ext uzw; simp, Measure.prod_prod, Measure.prod_prod]
      simp
    have ha : Measurable fun uzw : (ℝ × Space d) × Space d ↦
        p0 (b - uzw.1.1) (uzw.1.2 - uzw.2) * v uzw.2 :=
      (measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_fst.snd.sub measurable_snd))).mul (hv.comp measurable_snd)
    have hd := aestronglyMeasurable_dysonTerm_of_pos hv k
      (f := fun uzw : (ℝ × Space d) × Space d ↦ (uzw.1.1, uzw.2, y)) (by fun_prop)
      (by filter_upwards [hae_u] with uzw h using h.1)
    exact h1.mul (ha.aestronglyMeasurable.mul hd).integral_prod_right'
  have hF_int : Integrable F ((volume.restrict (Ioo 0 a)).prod μE) := by
    refine (integrable_const_prod_p0_mul_p0 measure_Ioo_lt_top.ne hC ht₁ (ha.trans_le hab)
      x y).mono' hF_aesm ?_
    have hae_u : ∀ᵐ uz ∂((volume.restrict (Ioo 0 a)).prod μE), uz.1 ∈ Ioo (0 : ℝ) a := by
      rw [ae_iff, show {uz : ℝ × Space d | uz.1 ∉ Ioo 0 a} = (Ioo (0 : ℝ) a)ᶜ ×ˢ univ by
        ext uz; simp, Measure.prod_prod]; simp
    filter_upwards [hae_u] with uz hu
    dsimp only [F]
    have hbu : 0 < b - uz.1 := sub_pos.mpr (hu.2.trans_le hab)
    have hmt : (M * uz.1) ^ k ≤ (M * a) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hM hu.1.le) (mul_le_mul_of_nonneg_left hu.2.le hM) k
    rw [Real.norm_eq_abs, abs_mul]
    have hbd_w : |∫ w, p0 (b - uz.1) (uz.2 - w) * v w * dysonTerm v k uz.1 w y| ≤
        (M * ((M * a) ^ k / (k ! : ℝ))) * p0 b (uz.2 - y) := by
      calc |∫ w, p0 (b - uz.1) (uz.2 - w) * v w * dysonTerm v k uz.1 w y|
          ≤ ∫ w, (M * ((M * a) ^ k / (k ! : ℝ))) *
              (p0 (b - uz.1) (uz.2 - w) * p0 uz.1 (w - y)) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le
              ((integrable_p0_mul_p0_add hbu hu.1 uz.2 y).const_mul _) (ae_of_all _ fun w ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hbu _)]
            have h12 := mul_le_mul
              (mul_le_mul_of_nonneg_left (hvM w) (p0_pos hbu (uz.2 - w)).le)
              ((abs_dysonTerm_le hv hM hvM hu.1 k w y).trans
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
                  (p0_pos hu.1 _).le))
              (abs_nonneg _) (mul_nonneg (p0_pos hbu (uz.2 - w)).le hM)
            linarith [h12, show p0 (b - uz.1) (uz.2 - w) * M *
              ((M * a) ^ k / (k ! : ℝ) * p0 uz.1 (w - y)) =
              (M * ((M * a) ^ k / (k ! : ℝ))) * (p0 (b - uz.1) (uz.2 - w) * p0 uz.1 (w - y)) by
              ring]
        _ = (M * ((M * a) ^ k / (k ! : ℝ))) * p0 b (uz.2 - y) := by
            rw [integral_const_mul, integral_p0_mul_p0_add hbu hu.1, sub_add_cancel]
    have hnn_b : 0 ≤ (M * t₁) ^ j / (j ! : ℝ) * p0 t₁ (x - uz.2) :=
      mul_nonneg (div_nonneg (pow_nonneg hMt₁ _) (Nat.cast_nonneg _)) (p0_pos ht₁ _).le
    have h12 := mul_le_mul (abs_dysonTerm_le hv hM hvM ht₁ j x uz.2) hbd_w
      (abs_nonneg _) hnn_b
    dsimp only [C]; linarith [h12, show (M * t₁) ^ j / (j ! : ℝ) * p0 t₁ (x - uz.2) *
      (M * ((M * a) ^ k / (k ! : ℝ)) * p0 b (uz.2 - y)) =
      ((M * t₁) ^ j / (j ! : ℝ)) * (M * ((M * a) ^ k / (k ! : ℝ))) *
        (p0 t₁ (x - uz.2) * p0 b (uz.2 - y)) by ring]
  rw [integral_integral_swap hF_int]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F]; exact integral_const_mul _ _)

private theorem duhamel_step_fubini_right {v : Space d → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (j k : ℕ) {a t₂ : ℝ}
    (ha : 0 < a) (ht₂ : 0 < t₂) (x y : Space d) :
    (∫ r in Ioo 0 a, ∫ w,
      p0 (a - r) (x - w) * v w * (∫ z, dysonTerm v j r w z * dysonTerm v k t₂ z y)) =
    ∫ z, (∫ r in Ioo 0 a, ∫ w, p0 (a - r) (x - w) * v w * dysonTerm v j r w z) *
      dysonTerm v k t₂ z y := by
  let μE : Measure (Space d) := volume
  let C : ℝ := (M * ((M * a) ^ j / (j ! : ℝ))) * ((M * t₂) ^ k / (k ! : ℝ))
  have hMa : 0 ≤ M * a := mul_nonneg hM ha.le
  have hMt₂ : 0 ≤ M * t₂ := mul_nonneg hM ht₂.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hstep_r : ∀ r ∈ Ioo (0 : ℝ) a,
      (∫ w, p0 (a - r) (x - w) * v w * (∫ z, dysonTerm v j r w z * dysonTerm v k t₂ z y)) =
      ∫ z, (∫ w, p0 (a - r) (x - w) * v w * dysonTerm v j r w z) * dysonTerm v k t₂ z y := by
    intro r hr
    have har : 0 < a - r := sub_pos.mpr hr.2
    let G : Space d × Space d → ℝ := fun wz ↦
      p0 (a - r) (x - wz.1) * v wz.1 * dysonTerm v j r wz.1 wz.2 * dysonTerm v k t₂ wz.2 y
    have hG_aesm : AEStronglyMeasurable G (μE.prod μE) := by
      have h1 : Measurable fun wz : Space d × Space d ↦ p0 (a - r) (x - wz.1) * v wz.1 :=
        (measurable_p0_pair.comp
          (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
          (hv.comp measurable_fst)
      have h2 := aestronglyMeasurable_dysonTerm_of_pos hv j (μ := μE.prod μE)
        (f := fun wz : Space d × Space d ↦ (r, wz.1, wz.2)) (by fun_prop)
        (ae_of_all _ fun _ ↦ hr.1)
      have h3 := aestronglyMeasurable_dysonTerm_of_pos hv k (μ := μE.prod μE)
        (f := fun wz : Space d × Space d ↦ (t₂, wz.2, y)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ht₂)
      exact (h1.aestronglyMeasurable.mul h2).mul h3
    have hG_int : Integrable G (μE.prod μE) := by
      refine (integrable_triple_p0 har hr.1 ht₂ hC x y).1.mono' hG_aesm (ae_of_all _ fun wz ↦ ?_)
      dsimp only [G]
      have hmt : (M * r) ^ j ≤ (M * a) ^ j :=
        pow_le_pow_left₀ (mul_nonneg hM hr.1.le) (mul_le_mul_of_nonneg_left hr.2.le hM) j
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (p0_pos har _)]
      have hj_le := (abs_dysonTerm_le hv hM hvM hr.1 j wz.1 wz.2).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
          (p0_pos hr.1 _).le)
      have h12 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hvM wz.1) (p0_pos har (x - wz.1)).le) hj_le
        (abs_nonneg _) (mul_nonneg (p0_pos har (x - wz.1)).le hM)
      have hnn12 : 0 ≤ p0 (a - r) (x - wz.1) * M * ((M * a) ^ j / (j ! : ℝ) * p0 r (wz.1 - wz.2)) :=
        mul_nonneg (mul_nonneg (p0_pos har (x - wz.1)).le hM)
          (mul_nonneg (div_nonneg (pow_nonneg hMa _) (Nat.cast_nonneg _)) (p0_pos hr.1 _).le)
      have h123 := mul_le_mul h12 (abs_dysonTerm_le hv hM hvM ht₂ k wz.2 y) (abs_nonneg _) hnn12
      dsimp only [C]; linarith [h123, show p0 (a - r) (x - wz.1) * M *
        ((M * a) ^ j / (j ! : ℝ) * p0 r (wz.1 - wz.2)) *
        ((M * t₂) ^ k / (k ! : ℝ) * p0 t₂ (wz.2 - y)) =
        (M * ((M * a) ^ j / (j ! : ℝ))) * ((M * t₂) ^ k / (k ! : ℝ)) *
          (p0 (a - r) (x - wz.1) * p0 r (wz.1 - wz.2) * p0 t₂ (wz.2 - y)) by ring]
    have hinner : ∀ w, p0 (a - r) (x - w) * v w *
        (∫ z, dysonTerm v j r w z * dysonTerm v k t₂ z y) = ∫ z, G (w, z) := fun w ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [G]; ring)
    simp_rw [hinner]; rw [integral_integral_swap hG_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [G]; exact integral_mul_const _ _)
  rw [setIntegral_congr_fun measurableSet_Ioo hstep_r]
  let F : ℝ × Space d → ℝ := fun rz ↦
    (∫ w, p0 (a - rz.1) (x - w) * v w * dysonTerm v j rz.1 w rz.2) * dysonTerm v k t₂ rz.2 y
  have hF_aesm : AEStronglyMeasurable F ((volume.restrict (Ioo 0 a)).prod μE) := by
    have hae_r : ∀ᵐ rzw ∂(((volume.restrict (Ioo 0 a)).prod μE).prod μE),
        rzw.1.1 ∈ Ioo (0 : ℝ) a := by
      rw [ae_iff, show {rzw : (ℝ × Space d) × Space d | rzw.1.1 ∉ Ioo 0 a} =
        ((Ioo (0 : ℝ) a)ᶜ ×ˢ univ) ×ˢ univ by ext rzw; simp, Measure.prod_prod, Measure.prod_prod]
      simp
    have ha : Measurable fun rzw : (ℝ × Space d) × Space d ↦
        p0 (a - rzw.1.1) (x - rzw.2) * v rzw.2 :=
      (measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)
    have hj := aestronglyMeasurable_dysonTerm_of_pos hv j
      (f := fun rzw : (ℝ × Space d) × Space d ↦ (rzw.1.1, rzw.2, rzw.1.2)) (by fun_prop)
      (by filter_upwards [hae_r] with rzw h using h.1)
    have hk := aestronglyMeasurable_dysonTerm_of_pos hv k
      (μ := (volume.restrict (Ioo 0 a)).prod μE)
      (f := fun rz : ℝ × Space d ↦ (t₂, rz.2, y)) (by fun_prop) (ae_of_all _ fun _ ↦ ht₂)
    exact ((ha.aestronglyMeasurable.mul hj).integral_prod_right').mul hk
  have hF_int : Integrable F ((volume.restrict (Ioo 0 a)).prod μE) := by
    refine (integrable_const_prod_p0_mul_p0 measure_Ioo_lt_top.ne hC ha ht₂ x y).mono' hF_aesm ?_
    have hae_r : ∀ᵐ rz ∂((volume.restrict (Ioo 0 a)).prod μE), rz.1 ∈ Ioo (0 : ℝ) a := by
      rw [ae_iff, show {rz : ℝ × Space d | rz.1 ∉ Ioo 0 a} = (Ioo (0 : ℝ) a)ᶜ ×ˢ univ by
        ext rz; simp, Measure.prod_prod]; simp
    filter_upwards [hae_r] with rz hr
    dsimp only [F]
    have har : 0 < a - rz.1 := sub_pos.mpr hr.2
    have hmt : (M * rz.1) ^ j ≤ (M * a) ^ j :=
      pow_le_pow_left₀ (mul_nonneg hM hr.1.le) (mul_le_mul_of_nonneg_left hr.2.le hM) j
    rw [Real.norm_eq_abs, abs_mul]
    have hbd_w : |∫ w, p0 (a - rz.1) (x - w) * v w * dysonTerm v j rz.1 w rz.2| ≤
        (M * ((M * a) ^ j / (j ! : ℝ))) * p0 a (x - rz.2) := by
      calc |∫ w, p0 (a - rz.1) (x - w) * v w * dysonTerm v j rz.1 w rz.2|
          ≤ ∫ w, (M * ((M * a) ^ j / (j ! : ℝ))) *
              (p0 (a - rz.1) (x - w) * p0 rz.1 (w - rz.2)) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le
              ((integrable_p0_mul_p0_add har hr.1 x rz.2).const_mul _) (ae_of_all _ fun w ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos har _)]
            have h12 := mul_le_mul
              (mul_le_mul_of_nonneg_left (hvM w) (p0_pos har (x - w)).le)
              ((abs_dysonTerm_le hv hM hvM hr.1 j w rz.2).trans
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
                  (p0_pos hr.1 _).le))
              (abs_nonneg _) (mul_nonneg (p0_pos har (x - w)).le hM)
            linarith [h12, show p0 (a - rz.1) (x - w) * M *
              ((M * a) ^ j / (j ! : ℝ) * p0 rz.1 (w - rz.2)) =
              (M * ((M * a) ^ j / (j ! : ℝ))) * (p0 (a - rz.1) (x - w) * p0 rz.1 (w - rz.2)) by
              ring]
        _ = (M * ((M * a) ^ j / (j ! : ℝ))) * p0 a (x - rz.2) := by
            rw [integral_const_mul, integral_p0_mul_p0_add har hr.1, sub_add_cancel]
    have hnn_a : 0 ≤ (M * ((M * a) ^ j / (j ! : ℝ))) * p0 a (x - rz.2) :=
      mul_nonneg (mul_nonneg hM (div_nonneg (pow_nonneg hMa _) (Nat.cast_nonneg _)))
        (p0_pos ha _).le
    have h12 := mul_le_mul hbd_w (abs_dysonTerm_le hv hM hvM ht₂ k rz.2 y) (abs_nonneg _) hnn_a
    dsimp only [C]; linarith [h12, show (M * ((M * a) ^ j / (j ! : ℝ))) * p0 a (x - rz.2) *
      ((M * t₂) ^ k / (k ! : ℝ) * p0 t₂ (rz.2 - y)) =
      (M * ((M * a) ^ j / (j ! : ℝ))) * ((M * t₂) ^ k / (k ! : ℝ)) *
        (p0 a (x - rz.2) * p0 t₂ (rz.2 - y)) by ring]
  rw [integral_integral_swap hF_int]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F]; exact integral_mul_const _ _)

/-- Antidiagonal Chapman–Kolmogorov convolution identity for the iterated Duhamel terms: for
`0 < t`, `0 < s`, `pₙ(t + s, x, y) = ∑_{j + k = n} ∫_{ℝᵈ} pⱼ(t, x, z) pₖ(s, z, y) dz`. -/
theorem dysonTerm_add_time {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    ∀ (n : ℕ) {t s : ℝ} (_ht : 0 < t) (_hs : 0 < s) (x y : EuclideanSpace ℝ (Fin d)),
      dysonTerm v n (t + s) x y =
        ∑ jk ∈ Finset.antidiagonal n, ∫ z, dysonTerm v jk.1 t x z * dysonTerm v jk.2 s z y
  | 0, t, s, ht, hs, x, y => by
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [dysonTerm_zero]
      exact (integral_p0_mul_p0_add ht hs x y).symm
  | n + 1, t, s, ht, hs, x, y => by
      have hts : 0 < t + s := add_pos ht hs
      let g : ℝ → ℝ := fun u ↦ ∫ w, p0 (t + s - u) (x - w) * v w * dysonTerm v n u w y
      let C₀ : ℝ := M * ((M * (t + s)) ^ n / (n ! : ℝ))
      have hg_int : IntegrableOn g (Ioc 0 (t + s)) := by
        have hg_oo : IntegrableOn g (Ioo 0 (t + s)) := by
          have hae_u : ∀ᵐ uw ∂((volume.restrict (Ioo 0 (t + s))).prod (volume : Measure (Space d))),
              uw.1 ∈ Ioo (0 : ℝ) (t + s) := by
            rw [ae_iff, show {uw : ℝ × Space d | uw.1 ∉ Ioo 0 (t + s)} =
              (Ioo (0 : ℝ) (t + s))ᶜ ×ˢ univ by ext uw; simp, Measure.prod_prod]; simp
          have ha : Measurable fun uw : ℝ × Space d ↦ p0 (t + s - uw.1) (x - uw.2) * v uw.2 :=
            (measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)
          have hd := aestronglyMeasurable_dysonTerm_of_pos hv n
            (f := fun uw : ℝ × Space d ↦ (uw.1, uw.2, y)) (by fun_prop)
            (hae_u.mono fun _ h ↦ h.1)
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
            (C := C₀ * p0 (t + s) (x - y))).mono'
            (ha.aestronglyMeasurable.mul hd).integral_prod_right'
            (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
          rw [Real.norm_eq_abs]; have hu1 : 0 < t + s - u := sub_pos.mpr hu.2
          have hmt : (M * u) ^ n ≤ (M * (t + s)) ^ n :=
            pow_le_pow_left₀ (mul_nonneg hM hu.1.le) (mul_le_mul_of_nonneg_left hu.2.le hM) n
          calc |g u| ≤ ∫ w, C₀ * (p0 (t + s - u) (x - w) * p0 u (w - y)) := by
                rw [← Real.norm_eq_abs]
                refine norm_integral_le_of_norm_le
                  ((integrable_p0_mul_p0_add hu1 hu.1 x y).const_mul C₀) (ae_of_all _ fun w ↦ ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hu1 _)]
                have h12 := mul_le_mul
                  (mul_le_mul_of_nonneg_left (hvM w) (p0_pos hu1 (x - w)).le)
                  ((abs_dysonTerm_le hv hM hvM hu.1 n w y).trans
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
                      (p0_pos hu.1 _).le))
                  (abs_nonneg _) (mul_nonneg (p0_pos hu1 (x - w)).le hM)
                dsimp only [C₀]; linarith [h12, show p0 (t + s - u) (x - w) * M *
                  ((M * (t + s)) ^ n / (n ! : ℝ) * p0 u (w - y)) =
                  M * ((M * (t + s)) ^ n / (n ! : ℝ)) *
                    (p0 (t + s - u) (x - w) * p0 u (w - y)) by ring]
            _ = C₀ * p0 (t + s) (x - y) := by
                rw [integral_const_mul, integral_p0_mul_p0_add hu1 hu.1, sub_add_cancel]
        exact hg_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hpart1 : (∫ u in Ioo 0 s, g u) =
          ∫ z, dysonTerm v 0 t x z * dysonTerm v (n + 1) s z y := by
        have hrew : (∫ u in Ioo 0 s, g u) = ∫ u in Ioo 0 s, ∫ w,
            (∫ z, dysonTerm v 0 t x z * p0 (s - u) (z - w)) * v w * dysonTerm v n u w y := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
            integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only [g]
          simp_rw [dysonTerm_zero]
          rw [integral_p0_mul_p0_add ht (sub_pos.mpr hu.2) x w,
            show t + (s - u) = t + s - u by ring]
        rw [hrew, duhamel_step_fubini hv hM hvM 0 n hs le_rfl ht x y]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; congr 1
        rw [dysonTerm_succ, intervalIntegral.integral_of_le hs.le,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hpart2 : (∫ u in Ioo s (t + s), g u) = ∑ jk ∈ Finset.antidiagonal n,
          ∫ z, dysonTerm v (jk.1 + 1) t x z * dysonTerm v jk.2 s z y := by
        have hshift := intervalIntegral.integral_comp_add_left g s (a := (0 : ℝ)) (b := t)
        simp only [add_zero] at hshift
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          show (∫ u in s..(t + s), g u) = ∫ u in s..(s + t), g u by rw [add_comm t s],
          ← hshift, intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        have hterm_w_bound : ∀ (jk : ℕ × ℕ) {r A : ℝ}, 0 < r → r < t → r ≤ A → ∀ w,
            ‖p0 (t - r) (x - w) * v w * ∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y‖ ≤
              (M * ((M * A) ^ jk.1 / (jk.1 ! : ℝ)) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
                (p0 (t - r) (x - w) * p0 (r + s) (w - y)) := by
          intro jk r A hr0 hrt hrA w
          have hMA : 0 ≤ M * A := mul_nonneg hM (hr0.le.trans hrA)
          have hmt : (M * r) ^ jk.1 ≤ (M * A) ^ jk.1 :=
            pow_le_pow_left₀ (mul_nonneg hM hr0.le) (mul_le_mul_of_nonneg_left hrA hM) jk.1
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos (sub_pos.mpr hrt) _)]
          have hbz : |∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y| ≤
              ((M * A) ^ jk.1 / (jk.1 ! : ℝ) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
                p0 (r + s) (w - y) := by
            calc |∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y|
                ≤ ∫ z, ((M * A) ^ jk.1 / (jk.1 ! : ℝ) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
                    (p0 r (w - z) * p0 s (z - y)) := by
                  rw [← Real.norm_eq_abs]
                  refine norm_integral_le_of_norm_le
                    ((integrable_p0_mul_p0_add hr0 hs w y).const_mul _) (ae_of_all _ fun z ↦ ?_)
                  rw [Real.norm_eq_abs, abs_mul]
                  have hnn_A : 0 ≤ (M * A) ^ jk.1 / (jk.1 ! : ℝ) * p0 r (w - z) :=
                    mul_nonneg (div_nonneg (pow_nonneg hMA _) (Nat.cast_nonneg _)) (p0_pos hr0 _).le
                  have h12 := mul_le_mul ((abs_dysonTerm_le hv hM hvM hr0 jk.1 w z).trans
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmt (Nat.cast_nonneg _))
                      (p0_pos hr0 _).le)) (abs_dysonTerm_le hv hM hvM hs jk.2 z y)
                    (abs_nonneg _) hnn_A
                  linarith [h12, show (M * A) ^ jk.1 / (jk.1 ! : ℝ) * p0 r (w - z) *
                    ((M * s) ^ jk.2 / (jk.2 ! : ℝ) * p0 s (z - y)) =
                    ((M * A) ^ jk.1 / (jk.1 ! : ℝ) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
                      (p0 r (w - z) * p0 s (z - y)) by ring]
              _ = ((M * A) ^ jk.1 / (jk.1 ! : ℝ) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
                    p0 (r + s) (w - y) := by
                  rw [integral_const_mul, integral_p0_mul_p0_add hr0 hs]
          have h123 := mul_le_mul
            (mul_le_mul_of_nonneg_left (hvM w) (p0_pos (sub_pos.mpr hrt) (x - w)).le)
            hbz (abs_nonneg _) (mul_nonneg (p0_pos (sub_pos.mpr hrt) (x - w)).le hM)
          linarith [h123, show p0 (t - r) (x - w) * M *
            (((M * A) ^ jk.1 / (jk.1 ! : ℝ) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))) *
              p0 (r + s) (w - y)) =
            M * ((M * A) ^ jk.1 / (jk.1 ! : ℝ)) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ)) *
              (p0 (t - r) (x - w) * p0 (r + s) (w - y)) by ring]
        have hrew_r : (∫ r in Ioo 0 t, g (s + r)) =
            ∑ jk ∈ Finset.antidiagonal n, ∫ r in Ioo 0 t, ∫ w,
              p0 (t - r) (x - w) * v w *
                (∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y) := by
          rw [← (integral_finset_sum_aux _ fun jk _ ↦ ?_).2]
          · refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
            dsimp only [g]
            rw [show t + s - (s + r) = t - r by ring,
              show s + r = r + s by ring, ← (integral_finset_sum_aux _ fun jk _ ↦ ?_).2]
            · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
              dsimp only
              rw [dysonTerm_add_time hv hM hvM n hr.1 hs w y, Finset.mul_sum]
            · have ha : Measurable fun w : Space d ↦ p0 (t - r) (x - w) * v w :=
                (measurable_p0_pair.comp (measurable_const.prodMk
                  (measurable_const.sub measurable_id))).mul hv
              have h1 := aestronglyMeasurable_dysonTerm_of_pos hv jk.1
                (μ := (volume : Measure (Space d)).prod volume)
                (f := fun wz : Space d × Space d ↦ (r, wz.1, wz.2)) (by fun_prop)
                (ae_of_all _ fun _ ↦ hr.1)
              have h2 := aestronglyMeasurable_dysonTerm_of_pos hv jk.2
                (μ := (volume : Measure (Space d)).prod volume)
                (f := fun wz : Space d × Space d ↦ (s, wz.2, y)) (by fun_prop)
                (ae_of_all _ fun _ ↦ hs)
              exact ((integrable_p0_mul_p0_add (sub_pos.mpr hr.2) (add_pos hr.1 hs) x y).const_mul
                _).mono' (ha.aestronglyMeasurable.mul (h1.mul h2).integral_prod_right')
                (ae_of_all _ (hterm_w_bound jk hr.1 hr.2 le_rfl))
          · let Cjk : ℝ := M * ((M * t) ^ jk.1 / (jk.1 ! : ℝ)) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))
            have hm_r : AEStronglyMeasurable (fun r : ℝ ↦ ∫ w, p0 (t - r) (x - w) * v w *
                ∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y)
                (volume.restrict (Ioo 0 t)) := by
              let μrww :=
                ((volume.restrict (Ioo 0 t)).prod (volume : Measure (Space d))).prod
                  (volume : Measure (Space d))
              have hae_r : ∀ᵐ rwz ∂μrww, rwz.1.1 ∈ Ioo (0 : ℝ) t := by
                rw [ae_iff, show {rwz : (ℝ × Space d) × Space d | rwz.1.1 ∉ Ioo 0 t} =
                  ((Ioo (0 : ℝ) t)ᶜ ×ˢ univ) ×ˢ univ by ext rwz; simp,
                  Measure.prod_prod, Measure.prod_prod]; simp
              have h1 := aestronglyMeasurable_dysonTerm_of_pos hv jk.1
                (f := fun rwz : (ℝ × Space d) × Space d ↦ (rwz.1.1, rwz.1.2, rwz.2))
                (by fun_prop) (by filter_upwards [hae_r] with rwz h using h.1)
              have h2 := aestronglyMeasurable_dysonTerm_of_pos hv jk.2 (μ := μrww)
                (f := fun rwz : (ℝ × Space d) × Space d ↦ (s, rwz.2, y)) (by fun_prop)
                (ae_of_all _ fun _ ↦ hs)
              have ha : Measurable fun rw : ℝ × Space d ↦ p0 (t - rw.1) (x - rw.2) * v rw.2 :=
                (measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
                  (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)
              exact (ha.aestronglyMeasurable.mul
                (h1.mul h2).integral_prod_right').integral_prod_right'
            refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
              (C := Cjk * p0 (t + s) (x - y))).mono' hm_r
              (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
            rw [Real.norm_eq_abs]
            calc |∫ w, p0 (t - r) (x - w) * v w *
                    ∫ z, dysonTerm v jk.1 r w z * dysonTerm v jk.2 s z y|
                ≤ ∫ w, Cjk * (p0 (t - r) (x - w) * p0 (r + s) (w - y)) := by
                  rw [← Real.norm_eq_abs]
                  exact norm_integral_le_of_norm_le
                    ((integrable_p0_mul_p0_add (sub_pos.mpr hr.2) (add_pos hr.1 hs)
                      x y).const_mul _)
                    (ae_of_all _ (hterm_w_bound jk hr.1 hr.2 hr.2.le))
              _ = Cjk * p0 (t + s) (x - y) := by
                  rw [integral_const_mul,
                    integral_p0_mul_p0_add (sub_pos.mpr hr.2) (add_pos hr.1 hs),
                    show t - r + (r + s) = t + s by ring]
        rw [hrew_r]; refine Finset.sum_congr rfl fun jk _ ↦ ?_
        rw [duhamel_step_fubini_right hv hM hvM jk.1 jk.2 ht hs x y]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; congr 1
        rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      rw [dysonTerm_succ, intervalIntegral.integral_of_le hts.le,
        ← Ioc_union_Ioc_eq_Ioc hs.le (by linarith),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (hg_int.mono_set (Ioc_subset_Ioc_right (by linarith)))
          (hg_int.mono_set (Ioc_subset_Ioc_left hs.le)),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        hpart1, hpart2, Finset.Nat.sum_antidiagonal_succ, add_comm]

/-- Integrability of `z ↦ p(t, x, z) p(s, z, y)` for `t, s > 0`. -/
theorem integrable_dysonKernel_mul_dysonKernel {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Measurable v) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z ↦ dysonKernel v t x z * dysonKernel v s z y := by
  have hc1 : AEStronglyMeasurable (fun z ↦ dysonKernel v t x z) volume :=
    aestronglyMeasurable_dysonKernel_of_pos hv
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (ae_of_all _ fun _ ↦ ht)
  have hc2 : AEStronglyMeasurable (fun z ↦ dysonKernel v s z y) volume :=
    aestronglyMeasurable_dysonKernel_of_pos hv
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)) (ae_of_all _ fun _ ↦ hs)
  refine ((integrable_p0_mul_p0_add ht hs x y).const_mul
    (Real.exp (M * t) * Real.exp (M * s))).mono' (hc1.mul hc2) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h12 := mul_le_mul (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht x z)
    (abs_dysonKernel_le_exp_mul_p0 hv hM hvM hs z y) (abs_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (p0_pos ht _).le)
  linarith [h12, show Real.exp (M * t) * p0 t (x - z) * (Real.exp (M * s) * p0 s (z - y)) =
    Real.exp (M * t) * Real.exp (M * s) * (p0 t (x - z) * p0 s (z - y)) by ring]

/-- **Chapman–Kolmogorov semigroup identity** (`\label{duh}`): for `t, s > 0`,
`∫_{ℝᵈ} p(t, x, z) p(s, z, y) dz = p(t + s, x, y)`. -/
theorem dysonKernel_chapman_kolmogorov {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, dysonKernel v t x z * dysonKernel v s z y) = dysonKernel v (t + s) x y := by
  have hMt : 0 ≤ M * t := mul_nonneg hM ht.le
  have hsum_t : ∀ z, Summable fun j ↦ ‖dysonTerm v j t x z‖ := fun z ↦
    ((Real.summable_pow_div_factorial (M * t)).mul_right (p0 t (x - z))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ by
        rw [Real.norm_eq_abs]; exact abs_dysonTerm_le hv hM hvM ht j x z
  have hsum_s : ∀ z, Summable fun k ↦ ‖dysonTerm v k s z y‖ := fun z ↦
    ((Real.summable_pow_div_factorial (M * s)).mul_right (p0 s (z - y))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_dysonTerm_le hv hM hvM hs k z y
  have hprod_z : ∀ z, dysonKernel v t x z * dysonKernel v s z y =
      ∑' n : ℕ, ∑ jk ∈ Finset.antidiagonal n, dysonTerm v jk.1 t x z * dysonTerm v jk.2 s z y :=
    fun z ↦ by
      rw [dysonKernel_def, dysonKernel_def]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum_t z) (hsum_s z)
  have hterm_le : ∀ (p : ℕ × ℕ) (z : Space d),
      ‖dysonTerm v p.1 t x z * dysonTerm v p.2 s z y‖ ≤
        ((M * t) ^ p.1 / (p.1 ! : ℝ) * ((M * s) ^ p.2 / (p.2 ! : ℝ))) *
          (p0 t (x - z) * p0 s (z - y)) := fun p z ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ (M * t) ^ p.1 / (p.1 ! : ℝ) * p0 t (x - z) :=
      mul_nonneg (div_nonneg (pow_nonneg hMt _) (Nat.cast_nonneg _)) (p0_pos ht _).le
    have h12 := mul_le_mul (abs_dysonTerm_le hv hM hvM ht p.1 x z)
      (abs_dysonTerm_le hv hM hvM hs p.2 z y) (abs_nonneg _) hnn
    linarith [h12, show (M * t) ^ p.1 / (p.1 ! : ℝ) * p0 t (x - z) *
      ((M * s) ^ p.2 / (p.2 ! : ℝ) * p0 s (z - y)) =
      (M * t) ^ p.1 / (p.1 ! : ℝ) * ((M * s) ^ p.2 / (p.2 ! : ℝ)) *
        (p0 t (x - z) * p0 s (z - y)) by ring]
  have hint_p : ∀ p : ℕ × ℕ, Integrable
      (fun z ↦ dysonTerm v p.1 t x z * dysonTerm v p.2 s z y) volume := fun p ↦
    ((integrable_p0_mul_p0_add ht hs x y).const_mul _).mono'
      ((aestronglyMeasurable_dysonTerm_of_pos hv p.1 (μ := volume)
        (f := fun z : EuclideanSpace ℝ (Fin d) ↦ (t, x, z)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ht)).mul
        (aestronglyMeasurable_dysonTerm_of_pos hv p.2 (μ := volume)
          (f := fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z, y)) (by fun_prop)
          (ae_of_all _ fun _ ↦ hs)))
      (ae_of_all _ (hterm_le p))
  let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦
    ∑ jk ∈ Finset.antidiagonal n, dysonTerm v jk.1 t x z * dysonTerm v jk.2 s z y
  have hint_G : ∀ n, Integrable (G n) volume := fun n ↦
    (integral_finset_sum_aux (Finset.antidiagonal n) fun jk _ ↦ hint_p jk).1
  let B : ℕ → ℝ := fun n ↦ ∑ jk ∈ Finset.antidiagonal n,
    ((M * t) ^ jk.1 / (jk.1 ! : ℝ)) * ((M * s) ^ jk.2 / (jk.2 ! : ℝ))
  have hB_sum : Summable fun n ↦ B n * p0 (t + s) (x - y) := by
    have hft : Summable fun j : ℕ ↦ ‖(M * t) ^ j / (j ! : ℝ)‖ := by
      simpa [Real.norm_of_nonneg (div_nonneg (pow_nonneg hMt _) (Nat.cast_nonneg _))] using
        Real.summable_pow_div_factorial (M * t)
    have hMs : 0 ≤ M * s := mul_nonneg hM hs.le
    have hfs : Summable fun k : ℕ ↦ ‖(M * s) ^ k / (k ! : ℝ)‖ := by
      simpa [Real.norm_of_nonneg (div_nonneg (pow_nonneg hMs _) (Nat.cast_nonneg _))] using
        Real.summable_pow_div_factorial (M * s)
    refine ((summable_norm_sum_mul_antidiagonal_of_summable_norm hft hfs).of_nonneg_of_le
      (fun n ↦ Finset.sum_nonneg fun jk _ ↦ mul_nonneg
        (div_nonneg (pow_nonneg hMt _) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg hMs _) (Nat.cast_nonneg _)))
      (fun n ↦ le_norm_self _)).mul_right _
  have hsum_norm : Summable fun n ↦ ∫ z, ‖G n z‖ := by
    refine hB_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ z, ‖G n z‖
        ≤ ∫ z, B n * (p0 t (x - z) * p0 s (z - y)) := by
          refine integral_mono (hint_G n).norm
            ((integrable_p0_mul_p0_add ht hs x y).const_mul _) fun z ↦ ?_
          dsimp only [G, B]; rw [Finset.sum_mul]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun jk _ ↦ hterm_le jk z)
      _ = B n * p0 (t + s) (x - y) := by
          rw [integral_const_mul, integral_p0_mul_p0_add ht hs]
  have hprod_G : (fun z ↦ dysonKernel v t x z * dysonKernel v s z y) = fun z ↦ ∑' n, G n z := by
    ext z; exact hprod_z z
  rw [hprod_G, ← integral_tsum_of_summable_integral_norm hint_G hsum_norm, dysonKernel_def]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]
  rw [(integral_finset_sum_aux _ fun jk _ ↦ hint_p jk).2,
    dysonTerm_add_time hv hM hvM n ht hs x y]

end SymmetryAndChapmanKolmogorov

end Papers.arxiv_2106_13307
