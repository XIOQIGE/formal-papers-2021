module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Papers.arxiv_2101_03658.SphericalPoly

import PaperLib.Analysis.Fourier.CantorUniqueness.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Tangential Angular Derivatives, `L²` Bernstein Inequality, and Great-Circle FTC on `𝕊^d`

Formalizes the tangential angular derivative operators `D_{ij} = X_i ∂_j - X_j ∂_i`
(`rotDerivPoly`), one-parameter planar rotations `rotEquiv`, the `L²(𝕊^d)` Bernstein inequality
`‖D_{ij} P‖₂² ≤ n² ‖P‖₂²` (`sphereL2NormSq_rotDerivPoly_le`) via Fourier orthogonality on
trigonometric polynomials, and the great-circle fundamental-theorem increment bound
`greatCircle_ftc_sq` used in proving existence of asymptotic Marcinkiewicz–Zygmund families and
Sobolev lower bounds (`arXiv:2101.03658`, §§1, 2.2).

## Main declarations

* `Papers.arxiv_2101_03658.rotDerivPoly`,
  `Papers.arxiv_2101_03658.totalDegree_rotDerivPoly_le`
* `Papers.arxiv_2101_03658.rotEquiv`, `Papers.arxiv_2101_03658.rotEquiv_apply_coord`,
  `Papers.arxiv_2101_03658.hasDerivAt_rotEquiv_coord`,
  `Papers.arxiv_2101_03658.hasDerivAt_eval_rotEquiv`,
  `Papers.arxiv_2101_03658.measurePreserving_rotEquiv`
* `Papers.arxiv_2101_03658.sphereL2NormSq_rotDerivPoly_le`
* `Papers.arxiv_2101_03658.greatCircle_ftc_sq`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Tangential Angular Derivative `rotDerivPoly` and Planar Rotation `rotEquiv` -/

/-- Tangential angular derivative operator `D_{ij} P = X_i ∂_j P - X_j ∂_i P`. -/
def rotDerivPoly (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  MvPolynomial.X i * MvPolynomial.pderiv j P - MvPolynomial.X j * MvPolynomial.pderiv i P

theorem rotDerivPoly_def (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    rotDerivPoly d i j P =
      MvPolynomial.X i * MvPolynomial.pderiv j P -
        MvPolynomial.X j * MvPolynomial.pderiv i P := (rfl)

theorem totalDegree_rotDerivPoly_le (d : ℕ) (i j : Fin (d + 1))
    (P : MvPolynomial (Fin (d + 1)) ℝ) : (rotDerivPoly d i j P).totalDegree ≤ P.totalDegree := by
  have hterm (a b : Fin (d + 1)) :
      (MvPolynomial.X a * MvPolynomial.pderiv b P).totalDegree ≤ P.totalDegree := by
    by_cases h0 : MvPolynomial.pderiv b P = 0
    · simp [h0]
    · have hP : 1 ≤ P.totalDegree := by
        by_contra hlt
        have hdeg0 : P.totalDegree = 0 := by omega
        have hp0 : MvPolynomial.pderiv b P = 0 := by
          ext m
          change (MvPolynomial.pderiv b P).coeff m = 0
          rw [MvPolynomial.coeff_pderiv]
          by_cases hc : P.coeff (m + Finsupp.single b 1) = 0
          · simp [hc]
          · have hmem := MvPolynomial.mem_support_iff.mpr hc
            have hle := (MvPolynomial.le_totalDegree hmem).trans_eq hdeg0
            have hsum_add : (m + Finsupp.single b 1).sum (fun _ e ↦ e) =
                m.sum (fun _ e ↦ e) + 1 := by
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl]
            omega
        exact h0 hp0
      have h1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.X a : MvPolynomial (Fin (d + 1)) ℝ) (MvPolynomial.pderiv b P)
      have h2 := MvPolynomial.totalDegree_X (R := ℝ) a
      have h3 := MvPolynomial.totalDegree_pderiv_le b P
      omega
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hterm i j) (hterm j i))

private def rotFun {d : ℕ} (i j : Fin (d + 1)) (t : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun k ↦
    if k = i then Real.cos t * x k - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x k
    else x k

private def rotLM {d : ℕ} (i j : Fin (d + 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun := rotFun i j t
  map_add' x y := by
    ext k; simp only [rotFun, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [rotFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma rotLM_apply_i {d : ℕ} (i j : Fin (d + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    rotLM i j t x i = Real.cos t * x i - Real.sin t * x j := by
  simp [rotLM, rotFun]

private lemma rotLM_apply_j {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    rotLM i j t x j = Real.sin t * x i + Real.cos t * x j := by
  simp [rotLM, rotFun, hij.symm]

private lemma rotLM_apply_ne {d : ℕ} {i j k : Fin (d + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : rotLM i j t x k = x k := by
  simp [rotLM, rotFun, hki, hkj]

private lemma rotLM_neg_cancel {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : rotLM i j (-t) (rotLM i j t x) = x := by
  ext k
  by_cases hki : k = i
  · subst hki
    rw [rotLM_apply_i, rotLM_apply_i, rotLM_apply_j k j hij, Real.cos_neg, Real.sin_neg]
    linear_combination (x k) * Real.sin_sq_add_cos_sq t
  · by_cases hkj : k = j
    · subst hkj
      rw [rotLM_apply_j i k hij, rotLM_apply_i, rotLM_apply_j i k hij,
        Real.cos_neg, Real.sin_neg]
      linear_combination (x k) * Real.sin_sq_add_cos_sq t
    · rw [rotLM_apply_ne hki hkj, rotLM_apply_ne hki hkj]

private lemma norm_rotLM {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ‖rotLM i j t x‖ = ‖x‖ := by
  suffices hsq : ‖rotLM i j t x‖ ^ 2 = ‖x‖ ^ 2 by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (rotLM i j t x k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (x k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [rotLM_apply_ne hki hkj]
  rw [hrest, rotLM_apply_i, rotLM_apply_j i j hij]
  linear_combination ((x i) ^ 2 + (x j) ^ 2) * Real.sin_sq_add_cos_sq t

/-- Planar Givens rotation by angle `t` in the `(i, j)` coordinate plane (`i ≠ j`). -/
def rotEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toLinearMap := rotLM i j t
  invFun := rotLM i j (-t)
  left_inv x := rotLM_neg_cancel i j hij t x
  right_inv x := by simpa [neg_neg] using rotLM_neg_cancel i j hij (-t) x
  norm_map' x := norm_rotLM i j hij t x

theorem rotEquiv_apply_coord {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin (d + 1)) :
    rotEquiv i j hij t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j
      else x k := by
  change rotLM i j t x k = _
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]; exact rotLM_apply_i k j t x
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl]; exact rotLM_apply_j i k hij t x
    · rw [ite_eq_right hkj]; exact rotLM_apply_ne hki hkj t x

@[simp]
theorem rotEquiv_zero {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : rotEquiv i j hij 0 x = x := by
  ext k; rw [rotEquiv_apply_coord]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

theorem hasDerivAt_rotEquiv_coord {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin (d + 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ rotEquiv i j hij s x k)
      (if k = i then -(rotEquiv i j hij t x j)
       else if k = j then rotEquiv i j hij t x i
       else 0) t := by
  have heq : (fun s ↦ rotEquiv i j hij s x k) =
      fun s ↦ if k = i then Real.cos s * x i - Real.sin s * x j
        else if k = j then Real.sin s * x i + Real.cos s * x j
        else x k := funext fun s ↦ rotEquiv_apply_coord i j hij s x k
  rw [heq]
  split_ifs with hki hkj
  · rw [rotEquiv_apply_coord i j hij t x j, ite_eq_right hij.symm, ite_eq_left rfl]
    have hc := (Real.hasDerivAt_cos t).mul_const (x i)
    have hs := (Real.hasDerivAt_sin t).mul_const (x j)
    convert hc.sub hs using 1; ring
  · rw [rotEquiv_apply_coord i j hij t x i, ite_eq_left rfl]
    have hs := (Real.hasDerivAt_sin t).mul_const (x i)
    have hc := (Real.hasDerivAt_cos t).mul_const (x j)
    convert hs.add hc using 1; ring
  · exact hasDerivAt_const t (x k)

theorem hasDerivAt_eval_rotEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (P : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (rotEquiv i j hij s x) P)
      (MvPolynomial.eval (rotEquiv i j hij t x) (rotDerivPoly d i j P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, rotDerivPoly, MvPolynomial.pderiv_C, mul_zero, sub_self,
      map_zero]
    exact hasDerivAt_const t a
  | add P Q ihP ihQ =>
    simp only [map_add, rotDerivPoly, mul_add, add_sub_add_comm] at ihP ihQ ⊢
    exact ihP.add ihQ
  | mul_X P k ihP =>
    have hrot : rotDerivPoly d i j (P * MvPolynomial.X k) =
        rotDerivPoly d i j P * MvPolynomial.X k + P *
          (if k = j then MvPolynomial.X i else if k = i then -MvPolynomial.X j else 0) := by
      simp only [rotDerivPoly, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]; ring
      · by_cases hki : k = i
        · subst hki; simp [hij]; ring
        · simp [hki, hkj]; ring
    have hfn : (fun s ↦ MvPolynomial.eval (rotEquiv i j hij s x) (P * MvPolynomial.X k)) =
        fun s ↦ MvPolynomial.eval (rotEquiv i j hij s x) P * rotEquiv i j hij s x k := by
      ext s; simp only [map_mul, MvPolynomial.eval_X]
    rw [hfn, hrot]
    have hmul := ihP.mul (hasDerivAt_rotEquiv_coord i j hij x k t)
    convert hmul using 1
    simp only [map_add, map_mul, MvPolynomial.eval_X]
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki, hkj]

private def rotSphereEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ) :
    Sphere d ≃ᵐ Sphere d where
  toFun := Subtype.map (rotEquiv i j hij t) fun _ hx ↦ by simpa using hx
  invFun := Subtype.map (rotEquiv i j hij (-t)) fun _ hx ↦ by simpa using hx
  left_inv x := Subtype.ext (rotLM_neg_cancel i j hij t x.1)
  right_inv x := Subtype.ext <| by
    change rotLM i j t (rotLM i j (-t) x.1) = x.1
    simpa [neg_neg] using rotLM_neg_cancel i j hij (-t) x.1
  measurable_toFun :=
    ((rotEquiv i j hij t).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  measurable_invFun :=
    ((rotEquiv i j hij (-t)).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

theorem measurePreserving_rotEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ) :
    MeasurePreserving
      (Subtype.map (rotEquiv i j hij t) fun _ hx ↦ by simpa using hx : Sphere d → Sphere d)
      (sphereMeasure d) (sphereMeasure d) :=
  ⟨(rotSphereEquiv i j hij t).measurable_toFun, (rotEquiv i j hij t).map_uniformSphereMeasure⟩

private lemma measurePreserving_rotSphereEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    (t : ℝ) : MeasurePreserving (rotSphereEquiv i j hij t) (sphereMeasure d) (sphereMeasure d) :=
  measurePreserving_rotEquiv i j hij t

/-! ### 2. Trigonometric Polynomial Bernstein Bound and `L²(𝕊^d)` Bernstein Inequality -/

private def trigSum (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t))

private def IsTrigPoly (N : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ t : ℝ, g t = trigSum N a b t

private lemma isTrigPoly_const (c : ℝ) : IsTrigPoly 0 (fun _ ↦ c) := by
  refine ⟨fun k ↦ if k = 0 then c else 0, fun _ ↦ 0, fun t ↦ ?_⟩
  simp [trigSum]

private lemma isTrigPoly_mono {m n : ℕ} (hmn : m ≤ n) {g : ℝ → ℝ} (hg : IsTrigPoly m g) :
    IsTrigPoly n g := by
  obtain ⟨a, b, hab⟩ := hg
  refine ⟨fun k ↦ if k ≤ m then a k else 0, fun k ↦ if k ≤ m then b k else 0, fun t ↦ ?_⟩
  rw [hab t, trigSum, trigSum]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hk']
  · intro k _ hkm
    have hk' : ¬(k ≤ m) := fun h ↦ hkm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hk']

private lemma isTrigPoly_add {m : ℕ} {g₁ g₂ : ℝ → ℝ} (h₁ : IsTrigPoly m g₁)
    (h₂ : IsTrigPoly m g₂) : IsTrigPoly m (fun t ↦ g₁ t + g₂ t) := by
  obtain ⟨a₁, b₁, h₁'⟩ := h₁; obtain ⟨a₂, b₂, h₂'⟩ := h₂
  refine ⟨fun k ↦ a₁ k + a₂ k, fun k ↦ b₁ k + b₂ k, fun t ↦ ?_⟩
  simp only [h₁' t, h₂' t, trigSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isTrigPoly_smul {m : ℕ} (c : ℝ) {g : ℝ → ℝ} (hg : IsTrigPoly m g) :
    IsTrigPoly m (fun t ↦ c * g t) := by
  obtain ⟨a, b, hab⟩ := hg
  refine ⟨fun k ↦ c * a k, fun k ↦ c * b k, fun t ↦ ?_⟩
  simp only [hab t, trigSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isTrigPoly_finsetSum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsTrigPoly N (f i)) : IsTrigPoly N (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrigPoly_mono (Nat.zero_le N) (isTrigPoly_const 0)
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ x ∈ insert i s, f x t) = fun t ↦ f i t + ∑ x ∈ s, f x t := by
      ext t; rw [Finset.sum_insert hi]
    rw [hsum]
    exact isTrigPoly_add (hf i (Finset.mem_insert_self i s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isTrigPoly_cos_nat (k : ℕ) : IsTrigPoly k (fun t ↦ Real.cos ((k : ℝ) * t)) :=
  ⟨fun j ↦ if j = k then 1 else 0, fun _ ↦ 0, fun t ↦ by simp [trigSum]⟩

private lemma isTrigPoly_sin_nat (k : ℕ) : IsTrigPoly k (fun t ↦ Real.sin ((k : ℝ) * t)) :=
  ⟨fun _ ↦ 0, fun j ↦ if j = k then 1 else 0, fun t ↦ by simp [trigSum]⟩

private lemma isTrigPoly_cos_mul_cos_of_le {j k : ℕ} (hkj : k ≤ j) :
    IsTrigPoly (j + k) (fun t ↦ Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) := by
  have heq : (fun t ↦ Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * t) +
        (1 / 2 : ℝ) * Real.cos (((j - k : ℕ) : ℝ) * t) := by
    ext t; have h2 := Real.two_mul_cos_mul_cos ((j : ℝ) * t) ((k : ℝ) * t)
    have h1 : (j : ℝ) * t - (k : ℝ) * t = ((j - k : ℕ) : ℝ) * t := by rw [Nat.cast_sub hkj]; ring
    have h3 : (j : ℝ) * t + (k : ℝ) * t = ((j + k : ℕ) : ℝ) * t := by push_cast; ring
    rw [h1, h3] at h2; linarith
  rw [heq]
  exact isTrigPoly_add (isTrigPoly_smul _ (isTrigPoly_cos_nat (j + k)))
    (isTrigPoly_smul _ (isTrigPoly_mono (by omega) (isTrigPoly_cos_nat (j - k))))

private lemma isTrigPoly_cos_mul_cos (j k : ℕ) :
    IsTrigPoly (j + k) (fun t ↦ Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) := by
  rcases le_total k j with hkj | hjk
  · exact isTrigPoly_cos_mul_cos_of_le hkj
  · simpa only [mul_comm, Nat.add_comm] using isTrigPoly_cos_mul_cos_of_le hjk

private lemma isTrigPoly_sin_mul_sin_of_le {j k : ℕ} (hkj : k ≤ j) :
    IsTrigPoly (j + k) (fun t ↦ Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) := by
  have heq : (fun t ↦ Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (((j - k : ℕ) : ℝ) * t) +
        (-1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * t) := by
    ext t; have h2 := Real.two_mul_sin_mul_sin ((j : ℝ) * t) ((k : ℝ) * t)
    have h1 : (j : ℝ) * t - (k : ℝ) * t = ((j - k : ℕ) : ℝ) * t := by rw [Nat.cast_sub hkj]; ring
    have h3 : (j : ℝ) * t + (k : ℝ) * t = ((j + k : ℕ) : ℝ) * t := by push_cast; ring
    rw [h1, h3] at h2; linarith
  rw [heq]
  exact isTrigPoly_add
    (isTrigPoly_smul _ (isTrigPoly_mono (by omega) (isTrigPoly_cos_nat (j - k))))
    (isTrigPoly_smul _ (isTrigPoly_cos_nat (j + k)))

private lemma isTrigPoly_sin_mul_sin (j k : ℕ) :
    IsTrigPoly (j + k) (fun t ↦ Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) := by
  rcases le_total k j with hkj | hjk
  · exact isTrigPoly_sin_mul_sin_of_le hkj
  · simpa only [mul_comm, Nat.add_comm] using isTrigPoly_sin_mul_sin_of_le hjk

private lemma isTrigPoly_sin_mul_cos (j k : ℕ) :
    IsTrigPoly (j + k) (fun t ↦ Real.sin ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) := by
  rcases le_total k j with hkj | hjk
  · have heq : (fun t ↦ Real.sin ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) =
        fun t ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℕ) : ℝ) * t) +
          (1 / 2 : ℝ) * Real.sin (((j - k : ℕ) : ℝ) * t) := by
      ext t; have h2 := Real.two_mul_sin_mul_cos ((j : ℝ) * t) ((k : ℝ) * t)
      have h1 : (j : ℝ) * t - (k : ℝ) * t = ((j - k : ℕ) : ℝ) * t := by
        rw [Nat.cast_sub hkj]; ring
      have h3 : (j : ℝ) * t + (k : ℝ) * t = ((j + k : ℕ) : ℝ) * t := by push_cast; ring
      rw [h1, h3] at h2; linarith
    rw [heq]
    exact isTrigPoly_add (isTrigPoly_smul _ (isTrigPoly_sin_nat (j + k)))
      (isTrigPoly_smul _ (isTrigPoly_mono (by omega) (isTrigPoly_sin_nat (j - k))))
  · have heq : (fun t ↦ Real.sin ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) =
        fun t ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℕ) : ℝ) * t) +
          (-1 / 2 : ℝ) * Real.sin (((k - j : ℕ) : ℝ) * t) := by
      ext t; have h2 := Real.two_mul_sin_mul_cos ((j : ℝ) * t) ((k : ℝ) * t)
      have h1 : (j : ℝ) * t - (k : ℝ) * t = -(((k - j : ℕ) : ℝ) * t) := by
        rw [Nat.cast_sub hjk]; ring
      have h3 : (j : ℝ) * t + (k : ℝ) * t = ((j + k : ℕ) : ℝ) * t := by push_cast; ring
      rw [h1, Real.sin_neg, h3] at h2; linarith
    rw [heq]
    exact isTrigPoly_add (isTrigPoly_smul _ (isTrigPoly_sin_nat (j + k)))
      (isTrigPoly_smul _ (isTrigPoly_mono (by omega) (isTrigPoly_sin_nat (k - j))))

private lemma isTrigPoly_mul {m n : ℕ} {g₁ g₂ : ℝ → ℝ} (h₁ : IsTrigPoly m g₁)
    (h₂ : IsTrigPoly n g₂) : IsTrigPoly (m + n) (fun t ↦ g₁ t * g₂ t) := by
  obtain ⟨a₁, b₁, h₁'⟩ := h₁; obtain ⟨a₂, b₂, h₂'⟩ := h₂
  have hprod : (fun t ↦ g₁ t * g₂ t) = fun t ↦
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        ((a₁ j * a₂ k) * (Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) +
         (a₁ j * b₂ k) * (Real.sin ((k : ℝ) * t) * Real.cos ((j : ℝ) * t)) +
         (b₁ j * a₂ k) * (Real.sin ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) +
         (b₁ j * b₂ k) * (Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t))) := by
    ext t; rw [h₁' t, h₂' t, trigSum, trigSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod]
  refine isTrigPoly_finsetSum _ (m + n) _ fun j hj ↦
    isTrigPoly_finsetSum _ (m + n) _ fun k hk ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hjk : j + k ≤ m + n := Nat.add_le_add hj' hk'
  have hkj : k + j ≤ m + n := by omega
  exact isTrigPoly_add (isTrigPoly_add (isTrigPoly_add
    (isTrigPoly_smul _ (isTrigPoly_mono hjk (isTrigPoly_cos_mul_cos j k)))
    (isTrigPoly_smul _ (isTrigPoly_mono hkj (isTrigPoly_sin_mul_cos k j))))
    (isTrigPoly_smul _ (isTrigPoly_mono hjk (isTrigPoly_sin_mul_cos j k))))
    (isTrigPoly_smul _ (isTrigPoly_mono hjk (isTrigPoly_sin_mul_sin j k)))

private lemma isTrigPoly_eval_rotEquiv {d : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    IsTrigPoly P.totalDegree (fun t ↦ MvPolynomial.eval (rotEquiv i j hij t x) P) := by
  have hsum : (fun t ↦ MvPolynomial.eval (rotEquiv i j hij t x) P) =
      fun t ↦ ∑ γ ∈ P.support, MvPolynomial.eval (rotEquiv i j hij t x)
        (MvPolynomial.monomial γ (P.coeff γ)) := by
    ext t; conv_lhs => rw [P.as_sum]
    simp only [map_sum]
  rw [hsum]
  refine isTrigPoly_finsetSum P.support P.totalDegree _ fun γ hγ ↦ ?_
  have hdeg : γ.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hγ
  have heval : (fun t ↦ MvPolynomial.eval (rotEquiv i j hij t x)
      (MvPolynomial.monomial γ (P.coeff γ))) =
      fun t ↦ P.coeff γ * ∏ k ∈ γ.support, (rotEquiv i j hij t x k) ^ γ k := by
    ext t; rw [MvPolynomial.eval_monomial]; rfl
  rw [heval]
  refine isTrigPoly_mono hdeg (isTrigPoly_smul _ ?_)
  have hprod : ∀ s : Finset (Fin (d + 1)),
      IsTrigPoly (∑ k ∈ s, γ k) (fun t ↦ ∏ k ∈ s, (rotEquiv i j hij t x k) ^ γ k) := by
    intro s; classical induction s using Finset.induction_on with
    | empty => simpa using isTrigPoly_const 1
    | @insert k s hk ih =>
      have hk_trig : IsTrigPoly 1 (fun t ↦ rotEquiv i j hij t x k) := by
        simp_rw [rotEquiv_apply_coord i j hij _ x k]
        split_ifs
        · refine ⟨fun m ↦ if m = 1 then x i else 0, fun m ↦ if m = 1 then -(x j) else 0,
            fun t ↦ ?_⟩
          simp [trigSum, Finset.sum_range_succ]; ring
        · refine ⟨fun m ↦ if m = 1 then x j else 0, fun m ↦ if m = 1 then x i else 0,
            fun t ↦ ?_⟩
          simp [trigSum, Finset.sum_range_succ]; ring
        · exact isTrigPoly_mono (Nat.zero_le 1) (isTrigPoly_const (x k))
      have hpow : ∀ e : ℕ, IsTrigPoly e (fun t ↦ (rotEquiv i j hij t x k) ^ e) := fun e ↦ by
        induction e with
        | zero => simpa using isTrigPoly_const 1
        | succ e ihe =>
          simpa [pow_succ, Nat.add_comm] using isTrigPoly_mul ihe hk_trig
      have heq : (fun t ↦ ∏ m ∈ insert k s, (rotEquiv i j hij t x m) ^ γ m) =
          fun t ↦ (rotEquiv i j hij t x k) ^ γ k *
            ∏ m ∈ s, (rotEquiv i j hij t x m) ^ γ m := by
        ext t; rw [Finset.prod_insert hk]
      rw [heq, Finset.sum_insert hk]
      exact isTrigPoly_mul (hpow (γ k)) ih
  exact isTrigPoly_mono (le_of_eq rfl) (hprod γ.support)

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ]; ring

private lemma integral_trigSum_sq (N : ℕ) (a b : ℕ → ℝ) :
    ∫ t in (-Real.pi)..Real.pi, (trigSum N a b t) ^ 2 =
      2 * Real.pi * (a 0) ^ 2 +
        Real.pi * ∑ k ∈ Finset.Icc 1 N, ((a k) ^ 2 + (b k) ^ 2) := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hcos_cos (j k : ℕ) :
      ∫ t in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t) =
        if j = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
    have hrew : (fun t : ℝ ↦ Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) =
        fun t ↦ Real.cos ((j : ℝ) * Real.pi * t / Real.pi) *
          Real.cos ((k : ℝ) * Real.pi * t / Real.pi) := by
      ext t; field_simp [hpi]
    rw [hrew]; exact Fourier.integral_cos_mul_cos_Icc hpi j k
  have hsin_sin (j k : ℕ) :
      ∫ t in (-Real.pi)..Real.pi, Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t) =
        if j = k then (if k = 0 then 0 else Real.pi) else 0 := by
    have hrew : (fun t : ℝ ↦ Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) =
        fun t ↦ Real.sin ((j : ℝ) * Real.pi * t / Real.pi) *
          Real.sin ((k : ℝ) * Real.pi * t / Real.pi) := by
      ext t; field_simp [hpi]
    rw [hrew]; exact Fourier.integral_sin_mul_sin_Icc hpi j k
  have hcos_sin (j k : ℕ) :
      ∫ t in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t) = 0 := by
    have hrew : (fun t : ℝ ↦ Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) =
        fun t ↦ Real.cos ((j : ℝ) * Real.pi * t / Real.pi) *
          Real.sin ((k : ℝ) * Real.pi * t / Real.pi) := by
      ext t; field_simp [hpi]
    rw [hrew]; exact Fourier.integral_cos_mul_sin_Icc hpi j k
  have hsq : (fun t ↦ (trigSum N a b t) ^ 2) = fun t ↦
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((a j * a k) * (Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) +
         (a j * b k) * (Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) +
         (b j * a k) * (Real.cos ((k : ℝ) * t) * Real.sin ((j : ℝ) * t)) +
         (b j * b k) * (Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t))) := by
    ext t; simp only [trigSum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  have hj_mem : ∀ j ∈ Finset.range (N + 1),
      (∫ t in (-Real.pi)..Real.pi, ∑ k ∈ Finset.range (N + 1),
        ((a j * a k) * (Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) +
         (a j * b k) * (Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) +
         (b j * a k) * (Real.cos ((k : ℝ) * t) * Real.sin ((j : ℝ) * t)) +
         (b j * b k) * (Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)))) =
      if j = 0 then 2 * Real.pi * (a 0) ^ 2 else Real.pi * ((a j) ^ 2 + (b j) ^ 2) := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterm (k : ℕ) :
        ∫ t in (-Real.pi)..Real.pi,
          ((a j * a k) * (Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t)) +
           (a j * b k) * (Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t)) +
           (b j * a k) * (Real.cos ((k : ℝ) * t) * Real.sin ((j : ℝ) * t)) +
           (b j * b k) * (Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t))) =
        if k = j then
          (if j = 0 then 2 * Real.pi * (a 0) ^ 2 else Real.pi * ((a j) ^ 2 + (b j) ^ 2))
        else 0 := by
      have hi1 : IntervalIntegrable (fun t ↦ (a j * a k) *
          (Real.cos ((j : ℝ) * t) * Real.cos ((k : ℝ) * t))) volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun t ↦ (a j * b k) *
          (Real.cos ((j : ℝ) * t) * Real.sin ((k : ℝ) * t))) volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun t ↦ (b j * a k) *
          (Real.cos ((k : ℝ) * t) * Real.sin ((j : ℝ) * t))) volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi4 : IntervalIntegrable (fun t ↦ (b j * b k) *
          (Real.sin ((j : ℝ) * t) * Real.sin ((k : ℝ) * t))) volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcos_cos j k, hcos_sin j k, hcos_sin k j, hsin_sin j k]
      by_cases hjk : k = j
      · subst hjk; by_cases hj0 : k = 0 <;> simp [hj0] <;> ring
      · have hjk' : j ≠ k := fun h ↦ hjk h.symm
        simp [hjk, hjk']
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq' _ j, ite_eq_left hj]
  rw [Finset.sum_congr rfl hj_mem, Finset.sum_range_succ']
  rw [ite_eq_left rfl, add_comm]
  congr 1
  calc ∑ k ∈ Finset.range N, (if k + 1 = 0 then 2 * Real.pi * a 0 ^ 2
        else Real.pi * (a (k + 1) ^ 2 + b (k + 1) ^ 2))
      = ∑ k ∈ Finset.range N, Real.pi * (a (k + 1) ^ 2 + b (k + 1) ^ 2) :=
        Finset.sum_congr rfl fun k _ ↦ ite_eq_right (Nat.succ_ne_zero k)
    _ = Real.pi * ∑ k ∈ Finset.range N, (a (k + 1) ^ 2 + b (k + 1) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.pi * ∑ k ∈ Finset.Icc 1 N, (a k ^ 2 + b k ^ 2) := by
        rw [sum_Icc_one_eq_sum_range]

private lemma bernstein_trigPoly_integral {N : ℕ} {g g' : ℝ → ℝ} (hg : IsTrigPoly N g)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    ∫ t in (-Real.pi)..Real.pi, (g' t) ^ 2 ≤
      (N : ℝ) ^ 2 * ∫ t in (-Real.pi)..Real.pi, (g t) ^ 2 := by
  obtain ⟨a, b, hab⟩ := hg
  let a' : ℕ → ℝ := fun k ↦ (k : ℝ) * b k
  let b' : ℕ → ℝ := fun k ↦ -(k : ℝ) * a k
  have hg' : ∀ t : ℝ, g' t = trigSum N a' b' t := fun t ↦ by
    have ht : HasDerivAt (trigSum N a b) (trigSum N a' b' t) t := by
      simp only [trigSum]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hc := ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (k : ℝ))).const_mul (a k)
      have hs := ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (k : ℝ))).const_mul (b k)
      simp only [Function.comp_def] at hc hs
      convert hc.fun_add hs using 1; dsimp [a', b']; ring
    have hg_d : HasDerivAt (trigSum N a b) (g' t) t :=
      (hderiv t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hab s).symm)
    exact hg_d.unique ht
  simp_rw [hg', hab]
  rw [integral_trigSum_sq N a' b', integral_trigSum_sq N a b]
  have ha0 : a' 0 = 0 := by simp [a']
  rw [ha0, zero_pow two_ne_zero, mul_zero, zero_add]
  calc Real.pi * ∑ k ∈ Finset.Icc 1 N, (a' k ^ 2 + b' k ^ 2)
      = Real.pi * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * (a k ^ 2 + b k ^ 2) := by
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [a', b']; ring
    _ ≤ Real.pi * ∑ k ∈ Finset.Icc 1 N, (N : ℝ) ^ 2 * (a k ^ 2 + b k ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) Real.pi_pos.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (Finset.mem_Icc.mp hk).2) 2) (by positivity)
    _ = (N : ℝ) ^ 2 * (Real.pi * ∑ k ∈ Finset.Icc 1 N, (a k ^ 2 + b k ^ 2)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (N : ℝ) ^ 2 * (2 * Real.pi * a 0 ^ 2 +
          Real.pi * ∑ k ∈ Finset.Icc 1 N, (a k ^ 2 + b k ^ 2)) := by
        gcongr; linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (sq_nonneg (a 0))]

/-- `L²(𝕊^d)` Bernstein inequality for the angular derivative `D_{ij} = X_i ∂_j - X_j ∂_i`:
`‖D_{ij} P‖₂² ≤ n² ‖P‖₂²` for every polynomial `P` of total degree `≤ n`. -/
theorem sphereL2NormSq_rotDerivPoly_le {d n : ℕ} (i j : Fin (d + 1)) (hij : i ≠ j)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.totalDegree ≤ n) :
    sphereL2NormSq d (MvPolynomial.sphereEval (rotDerivPoly d i j P)) ≤
      (n : ℝ) ^ 2 * sphereL2NormSq d (MvPolynomial.sphereEval P) := by
  let Q := rotDerivPoly d i j P
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let R (t : ℝ) : E ≃ₗᵢ[ℝ] E := rotEquiv i j hij t
  have hR_int (F : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :
      ∫ x : Sphere d, (MvPolynomial.eval (R t x) F) ^ 2 ∂sphereMeasure d =
        sphereL2NormSq d (MvPolynomial.sphereEval F) := by
    have heq := (measurePreserving_rotSphereEquiv i j hij t).integral_comp'
      (g := fun y : Sphere d ↦ (MvPolynomial.eval (y : E) F) ^ 2)
    rw [sphereL2NormSq_def]
    simp_rw [MvPolynomial.sphereEval_apply]
    exact heq
  let μI : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hcont_eval (F : MvPolynomial (Fin (d + 1)) ℝ) :
      Continuous (fun p : Sphere d × ℝ ↦ (MvPolynomial.eval (R p.2 p.1) F) ^ 2) := by
    have hR_cont : Continuous (fun p : Sphere d × ℝ ↦ fun k : Fin (d + 1) ↦ (R p.2 p.1) k) := by
      refine continuous_pi fun k ↦ ?_
      have heq : (fun p : Sphere d × ℝ ↦ (R p.2 p.1) k) = fun p ↦
          if k = i then Real.cos p.2 * (p.1 : E) i - Real.sin p.2 * (p.1 : E) j
          else if k = j then Real.sin p.2 * (p.1 : E) i + Real.cos p.2 * (p.1 : E) j
          else (p.1 : E) k := funext fun p ↦ rotEquiv_apply_coord i j hij p.2 p.1 k
      rw [heq]
      have hc0 : Continuous (fun p : Sphere d × ℝ ↦ (p.1 : E) i) :=
        (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_fst)
      have hc1 : Continuous (fun p : Sphere d × ℝ ↦ (p.1 : E) j) :=
        (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_fst)
      have hc2 : Continuous (fun p : Sphere d × ℝ ↦ (p.1 : E) k) :=
        (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.comp continuous_fst)
      split_ifs
      · exact ((Real.continuous_cos.comp continuous_snd).mul hc0).sub
          ((Real.continuous_sin.comp continuous_snd).mul hc1)
      · exact ((Real.continuous_sin.comp continuous_snd).mul hc0).add
          ((Real.continuous_cos.comp continuous_snd).mul hc1)
      · exact hc2
    exact ((MvPolynomial.continuous_eval F).comp hR_cont).pow 2
  have hint_prod (F : MvPolynomial (Fin (d + 1)) ℝ) :
      Integrable (Function.uncurry fun (x : Sphere d) (t : ℝ) ↦
        (MvPolynomial.eval (R t x) F) ^ 2) ((sphereMeasure d).prod μI) := by
    have hcont : Continuous (Function.uncurry fun (x : Sphere d) (t : ℝ) ↦
        (MvPolynomial.eval (R t x) F) ^ 2) := by
      change Continuous (fun p : Sphere d × ℝ ↦ (MvPolynomial.eval (R p.2 p.1) F) ^ 2)
      exact hcont_eval F
    have hcomp : IsCompact (Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi : Set (Sphere d × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    refine (MeasureTheory.Measure.ae_prod_iff_ae_ae
      (isClosed_le hcont.norm continuous_const).measurableSet).mpr (ae_of_all _ fun x ↦ ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hM (x, t) ⟨Set.mem_univ _, Set.Ioc_subset_Icc_self ht⟩
  have hfub (F : MvPolynomial (Fin (d + 1)) ℝ) :
      2 * Real.pi * sphereL2NormSq d (MvPolynomial.sphereEval F) =
        ∫ x : Sphere d, (∫ t in (-Real.pi)..Real.pi,
          (MvPolynomial.eval (R t x) F) ^ 2) ∂sphereMeasure d := by
    have hint_t : ∫ t in (-Real.pi)..Real.pi,
        (∫ x : Sphere d, (MvPolynomial.eval (R t x) F) ^ 2 ∂sphereMeasure d) =
        2 * Real.pi * sphereL2NormSq d (MvPolynomial.sphereEval F) := by
      have hc : (fun t ↦ ∫ x : Sphere d, (MvPolynomial.eval (R t x) F) ^ 2 ∂sphereMeasure d) =
          fun _ ↦ sphereL2NormSq d (MvPolynomial.sphereEval F) := funext (hR_int F)
      rw [hc, intervalIntegral.integral_const]; ring
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hswap := MeasureTheory.intervalIntegral_integral_swap
      (μ := sphereMeasure d) (a := -Real.pi) (b := Real.pi)
      (f := fun t (x : Sphere d) ↦ (MvPolynomial.eval (R t x) F) ^ 2)
      (by rw [Set.uIoc_of_le hle]; exact (hint_prod F).swap)
    rw [← hint_t, hswap]
  have hpt (x : Sphere d) :
      ∫ t in (-Real.pi)..Real.pi, (MvPolynomial.eval (R t x) Q) ^ 2 ≤
        (n : ℝ) ^ 2 * ∫ t in (-Real.pi)..Real.pi, (MvPolynomial.eval (R t x) P) ^ 2 :=
    bernstein_trigPoly_integral (isTrigPoly_mono hP (isTrigPoly_eval_rotEquiv i j hij x P))
      (fun t ↦ hasDerivAt_eval_rotEquiv i j hij x P t)
  have hint_x (F : MvPolynomial (Fin (d + 1)) ℝ) :
      Integrable (fun x : Sphere d ↦ ∫ t in (-Real.pi)..Real.pi,
        (MvPolynomial.eval (R t x) F) ^ 2) (sphereMeasure d) := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hle]
    change Integrable (fun x : Sphere d ↦ ∫ t : ℝ,
      Function.uncurry (fun x t ↦ (MvPolynomial.eval (R t x) F) ^ 2) (x, t) ∂μI) (sphereMeasure d)
    exact (hint_prod F).integral_prod_left
  have hmul : 2 * Real.pi * sphereL2NormSq d (MvPolynomial.sphereEval Q) ≤
      2 * Real.pi * ((n : ℝ) ^ 2 * sphereL2NormSq d (MvPolynomial.sphereEval P)) := by
    rw [hfub Q, show 2 * Real.pi * ((n : ℝ) ^ 2 * sphereL2NormSq d (MvPolynomial.sphereEval P)) =
      (n : ℝ) ^ 2 * (2 * Real.pi * sphereL2NormSq d (MvPolynomial.sphereEval P)) by ring,
      hfub P, ← integral_const_mul]
    exact integral_mono (hint_x Q) ((hint_x P).const_mul _) hpt
  exact le_of_mul_le_mul_left hmul (by positivity)

/-! ### 3. Great-Circle Fundamental Theorem Increment Estimate -/

private lemma intervalIntegral_sq_le_mul_integral_sq {θ : ℝ} (hθ : 0 ≤ θ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ t in (0 : ℝ)..θ, g t) ^ 2 ≤ θ * ∫ t in (0 : ℝ)..θ, (g t) ^ 2 := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simp
  · set b : ℝ := ∫ t in (0 : ℝ)..θ, g t
    set c : ℝ := ∫ t in (0 : ℝ)..θ, (g t) ^ 2
    set s : ℝ := b / θ
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..θ, (s - g t) ^ 2 :=
      intervalIntegral.integral_nonneg hθ fun _ _ ↦ sq_nonneg _
    have hrew : (fun t : ℝ ↦ (s - g t) ^ 2) = fun t ↦ s ^ 2 - 2 * s * g t + (g t) ^ 2 :=
      funext fun _ ↦ by ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ s ^ 2 - 2 * s * g t) volume 0 θ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (g t) ^ 2) volume 0 θ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hrew, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
      smul_eq_mul] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 hθ_pos.le
    have hsimp : θ * (θ * s ^ 2 - 2 * s * b + c) = θ * c - b ^ 2 := by
      dsimp only [s]; field_simp [hθ_pos.ne']; ring
    linarith

/-- Along a great-circle arc of length `≤ r ≤ 1`, `(P(y) - P(x))² ≤ r² ∑_{i,j} (D_{ij} P(z))²`
at some intermediate point `z` within spherical distance `r` of `x`. -/
theorem greatCircle_ftc_sq {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) {x y : Sphere d}
    {r : ℝ} (hxy : Metric.sphericalDist x y ≤ r) (hr : r ≤ 1) :
    ∃ z : Sphere d, Metric.sphericalDist x z ≤ r ∧
      (MvPolynomial.eval (y : EuclideanSpace ℝ (Fin (d + 1))) P -
       MvPolynomial.eval (x : EuclideanSpace ℝ (Fin (d + 1))) P) ^ 2 ≤
        r ^ 2 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (MvPolynomial.eval (z : EuclideanSpace ℝ (Fin (d + 1))) (rotDerivPoly d i j P)) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let θ := Metric.sphericalDist x y
  by_cases hθ0 : θ = 0
  · have heq : x = y := (Metric.sphericalDist_eq_zero_iff x y).mp hθ0
    subst heq
    refine ⟨x, by simpa using (Metric.sphericalDist_nonneg x x).trans hxy, ?_⟩
    rw [sub_self, zero_pow two_ne_zero]
    positivity
  · have hθ_pos : 0 < θ := lt_of_le_of_ne (Metric.sphericalDist_nonneg x y) (Ne.symm hθ0)
    have hθ_lt_pi : θ < Real.pi := hxy.trans_lt (hr.trans_lt (by linarith [Real.two_le_pi]))
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    let c := ⟪(x : E), (y : E)⟫
    have hc_eq : c = Real.cos θ := (Metric.cos_sphericalDist x y).symm
    let v : E := (y : E) - c • (x : E)
    have hxv : ⟪(x : E), v⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
        one_pow, mul_one, sub_self]
    have hxx_in : ⟪(x : E), (x : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    have hyy_in : ⟪(y : E), (y : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
    have hyx : ⟪(y : E), (x : E)⟫ = c := real_inner_comm _ _
    have hxy_c : ⟪(x : E), (y : E)⟫ = c := rfl
    have hv_norm_sq : ‖v‖ ^ 2 = (Real.sin θ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hyy_in, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hxx_in, hyx, hxy_c, hc_eq]
      linear_combination -Real.sin_sq_add_cos_sq θ
    obtain ⟨w, hw_def⟩ : ∃ w : E, w = (Real.sin θ)⁻¹ • v := ⟨_, rfl⟩
    have hw_norm : ‖w‖ = 1 := by
      have hv_norm : ‖v‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg v) hsin_pos.le).mp hv_norm_sq
      rw [hw_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hv_norm,
        inv_mul_cancel₀ hsin_pos.ne']
    have hxw : ⟪(x : E), w⟫ = 0 := by rw [hw_def, inner_smul_right, hxv, mul_zero]
    have hwx : ⟪w, (x : E)⟫ = 0 := by rw [real_inner_comm, hxw]
    have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    let γ : ℝ → E := fun t ↦ Real.cos t • (x : E) + Real.sin t • w
    have hγ_norm (t : ℝ) : ‖γ t‖ = 1 := by
      suffices hsq : ‖γ t‖ ^ 2 = 1 by
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [γ]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hxx_in, hxw, hwx, hww]
      linear_combination Real.sin_sq_add_cos_sq t
    let γS : ℝ → Sphere d := fun t ↦ ⟨γ t, mem_sphere_zero_iff_norm.mpr (hγ_norm t)⟩
    have hγ0 : γS 0 = x := Subtype.ext (by dsimp only [γS, γ]; simp)
    have hγθ : γS θ = y := Subtype.ext <| by
      dsimp only [γS, γ]
      rw [hw_def]
      simp only [← hc_eq, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, v]
      abel
    have hγ_deriv (t : ℝ) : HasDerivAt γ (-Real.sin t • (x : E) + Real.cos t • w) t :=
      ((Real.hasDerivAt_cos t).smul_const (x : E)).add ((Real.hasDerivAt_sin t).smul_const w)
    let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval (γ t) P
    let g' : ℝ → ℝ := fun t ↦ ∑ k : Fin (d + 1),
      (-Real.sin t * (x : E) k + Real.cos t * w k) *
        MvPolynomial.eval (γ t) (MvPolynomial.pderiv k P)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hind : ∀ Q : MvPolynomial (Fin (d + 1)) ℝ,
          HasDerivAt (fun s ↦ MvPolynomial.eval (γ s) Q)
            (∑ k : Fin (d + 1), (-Real.sin t * (x : E) k + Real.cos t * w k) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv k Q)) t := by
        intro Q; induction Q using MvPolynomial.induction_on with
        | C a => simp [hasDerivAt_const]
        | add Q₁ Q₂ ih₁ ih₂ =>
          simp only [map_add, mul_add, Finset.sum_add_distrib]
          exact ih₁.add ih₂
        | mul_X Q k ih =>
          have hxk : HasDerivAt (fun s ↦ γ s k)
              (-Real.sin t * (x : E) k + Real.cos t * w k) t := by
            have heq : (fun s ↦ γ s k) = fun s ↦ Real.cos s * (x : E) k + Real.sin s * w k := rfl
            rw [heq]
            exact ((Real.hasDerivAt_cos t).mul_const ((x : E) k)).fun_add
              ((Real.hasDerivAt_sin t).mul_const (w k))
          have hmul_fn : (fun s ↦ MvPolynomial.eval (γ s) (Q * MvPolynomial.X k)) =
              fun s ↦ MvPolynomial.eval (γ s) Q * γ s k := by
            ext s; simp only [map_mul, MvPolynomial.eval_X]
          rw [hmul_fn]
          convert ih.mul hxk using 1
          simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
            MvPolynomial.eval_X, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one,
            map_zero, mul_add, Finset.sum_add_distrib]
          have hsum_k : ∑ m : Fin (d + 1), (-Real.sin t * (x : E) m + Real.cos t * w m) *
              (MvPolynomial.eval (γ t) Q * (if k = m then (1 : ℝ) else 0)) =
              MvPolynomial.eval (γ t) Q * (-Real.sin t * (x : E) k + Real.cos t * w k) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]; ring
          have hsimp_m : ∑ m : Fin (d + 1), (-Real.sin t * (x : E) m + Real.cos t * w m) *
              (MvPolynomial.eval (γ t) (MvPolynomial.pderiv m Q) * γ t k) =
              (∑ m : Fin (d + 1), (-Real.sin t * (x : E) m + Real.cos t * w m) *
                MvPolynomial.eval (γ t) (MvPolynomial.pderiv m Q)) * γ t k := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hsimp_m, hsum_k]; ring
      exact hind P
    have hg'_alg (t : ℝ) :
        g' t = (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (w j * (x : E) i - (x : E) j * w i) *
            MvPolynomial.eval (γ t) (rotDerivPoly d i j P) := by
      have hinner_x : ∑ i : Fin (d + 1), (x : E) i * γ t i = Real.cos t := by
        calc ∑ i : Fin (d + 1), (x : E) i * γ t i
            = ∑ i : Fin (d + 1), ⟪(x : E) i, γ t i⟫ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
          _ = ⟪(x : E), γ t⟫ := (PiLp.inner_apply _ _).symm
          _ = Real.cos t := by
              dsimp only [γ]
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxx_in, hxw]
              ring
      have hinner_w : ∑ i : Fin (d + 1), w i * γ t i = Real.sin t := by
        calc ∑ i : Fin (d + 1), w i * γ t i
            = ∑ i : Fin (d + 1), ⟪w i, γ t i⟫ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
          _ = ⟪w, γ t⟫ := (PiLp.inner_apply _ _).symm
          _ = Real.sin t := by
              dsimp only [γ]
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hwx, hww]
              ring
      have hsplit : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (w j * (x : E) i - (x : E) j * w i) *
            (γ t i * MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) -
             γ t j * MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P)) =
          2 * ∑ j : Fin (d + 1), (Real.cos t * w j - Real.sin t * (x : E) j) *
            MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) := by
        have hexp : ∀ i j : Fin (d + 1),
            (w j * (x : E) i - (x : E) j * w i) *
              (γ t i * MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) -
               γ t j * MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P)) =
            (w j * ((x : E) i * γ t i) - (x : E) j * (w i * γ t i)) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) +
            (w i * ((x : E) j * γ t j) - (x : E) i * (w j * γ t j)) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P) := fun i j ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (w j * ((x : E) i * γ t i) - (x : E) j * (w i * γ t i)) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) =
            ∑ j : Fin (d + 1), (Real.cos t * w j - Real.sin t * (x : E) j) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv j P) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinner_x, hinner_w]
          ring
        have h2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (w i * ((x : E) j * γ t j) - (x : E) i * (w j * γ t j)) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P) =
            ∑ i : Fin (d + 1), (Real.cos t * w i - Real.sin t * (x : E) i) *
              MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinner_x, hinner_w]
          ring
        rw [h1, h2]; ring
      dsimp only [g', rotDerivPoly]
      simp only [map_sub, map_mul, MvPolynomial.eval_X]
      rw [hsplit, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg'_sq (t : ℝ) : (g' t) ^ 2 ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (MvPolynomial.eval (γ t) (rotDerivPoly d i j P)) ^ 2 := by
      rw [hg'_alg t, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1)))
        (fun p ↦ w p.2 * (x : E) p.1 - (x : E) p.2 * w p.1)
        (fun p ↦ MvPolynomial.eval (γ t) (rotDerivPoly d p.1 p.2 P))
      have hsum_coeff : ∑ p : Fin (d + 1) × Fin (d + 1),
          (w p.2 * (x : E) p.1 - (x : E) p.2 * w p.1) ^ 2 ≤ 4 := by
        have hpt (p : Fin (d + 1) × Fin (d + 1)) :
            (w p.2 * (x : E) p.1 - (x : E) p.2 * w p.1) ^ 2 ≤
              2 * (w p.2 ^ 2 * (x : E) p.1 ^ 2 + (x : E) p.2 ^ 2 * w p.1 ^ 2) := by
          nlinarith [sq_nonneg (w p.2 * (x : E) p.1 + (x : E) p.2 * w p.1)]
        have hx_sq : ∑ i : Fin (d + 1), (x : E) i ^ 2 = 1 := by
          have h : ‖(x : E)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa only [Real.norm_eq_abs, sq_abs] using h
        have hw_sq : ∑ i : Fin (d + 1), w i ^ 2 = 1 := by
          have h : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa only [Real.norm_eq_abs, sq_abs] using h
        calc ∑ p : Fin (d + 1) × Fin (d + 1),
                (w p.2 * (x : E) p.1 - (x : E) p.2 * w p.1) ^ 2
            ≤ ∑ p : Fin (d + 1) × Fin (d + 1),
                2 * (w p.2 ^ 2 * (x : E) p.1 ^ 2 + (x : E) p.2 ^ 2 * w p.1 ^ 2) :=
              Finset.sum_le_sum fun p _ ↦ hpt p
          _ = 2 * ((∑ i : Fin (d + 1), (x : E) i ^ 2) * (∑ j : Fin (d + 1), w j ^ 2) +
                (∑ j : Fin (d + 1), (x : E) j ^ 2) * (∑ i : Fin (d + 1), w i ^ 2)) := by
              rw [← Finset.mul_sum, Fintype.sum_prod_type]
              simp_rw [Finset.sum_add_distrib]
              have ha : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w j ^ 2 * (x : E) i ^ 2 =
                  (∑ i : Fin (d + 1), (x : E) i ^ 2) * (∑ j : Fin (d + 1), w j ^ 2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
              have hb : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (x : E) j ^ 2 * w i ^ 2 =
                  (∑ j : Fin (d + 1), (x : E) j ^ 2) * (∑ i : Fin (d + 1), w i ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_mul]
              rw [ha, hb]
          _ = 4 := by rw [hx_sq, hw_sq]; norm_num
      have hsum_d : ∑ p : Fin (d + 1) × Fin (d + 1),
          (MvPolynomial.eval (γ t) (rotDerivPoly d p.1 p.2 P)) ^ 2 =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (MvPolynomial.eval (γ t) (rotDerivPoly d i j P)) ^ 2 := Fintype.sum_prod_type _
      have hsum_m : ∑ p : Fin (d + 1) × Fin (d + 1),
          (w p.2 * (x : E) p.1 - (x : E) p.2 * w p.1) *
            MvPolynomial.eval (γ t) (rotDerivPoly d p.1 p.2 P) =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (w j * (x : E) i - (x : E) j * w i) *
              MvPolynomial.eval (γ t) (rotDerivPoly d i j P) := Fintype.sum_prod_type _
      have hsq : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (w j * (x : E) i - (x : E) j * w i) *
            MvPolynomial.eval (γ t) (rotDerivPoly d i j P)) ^ 2 ≤
          4 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (MvPolynomial.eval (γ t) (rotDerivPoly d i j P)) ^ 2 := by
        rw [← hsum_m, ← hsum_d]
        exact hcs.trans (mul_le_mul_of_nonneg_right hsum_coeff
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    have hγ_cont : Continuous (fun t ↦ fun k : Fin (d + 1) ↦ γ t k) := by
      refine continuous_pi fun k ↦ ?_
      change Continuous fun t ↦ Real.cos t * (x : E) k + Real.sin t * w k
      fun_prop
    let H : Sphere d → ℝ := fun z ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (MvPolynomial.eval (z : E) (rotDerivPoly d i j P)) ^ 2
    have hH_cont : Continuous (fun t ↦ H (γS t)) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((MvPolynomial.continuous_eval (rotDerivPoly d i j P)).comp hγ_cont).pow 2
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, Set.left_mem_Icc.mpr hθ_pos.le⟩ hH_cont.continuousOn
    refine ⟨γS t₀, ?_, ?_⟩
    · rw [Metric.sphericalDist_def]
      have hinner_t : ⟪(x : E), (γS t₀ : E)⟫ = Real.cos t₀ := by
        change ⟪(x : E), γ t₀⟫ = Real.cos t₀
        dsimp only [γ]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxx_in, hxw]
        ring
      rw [hinner_t, Real.arccos_cos ht₀_mem.1 (ht₀_mem.2.trans hθ_lt_pi.le)]
      exact ht₀_mem.2.trans hxy
    · have hcont_g' : Continuous g' := continuous_finsetSum _ fun k _ ↦
        ((Real.continuous_sin.neg.mul continuous_const).add
          (Real.continuous_cos.mul continuous_const)).mul
          ((MvPolynomial.continuous_eval (MvPolynomial.pderiv k P)).comp hγ_cont)
      have hftc : g θ - g 0 = ∫ t in (0 : ℝ)..θ, g' t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
          (hcont_g'.intervalIntegrable 0 θ)).symm
      have hdiff_eq : MvPolynomial.eval (y : E) P - MvPolynomial.eval (x : E) P = g θ - g 0 := by
        have hy_eq : (y : E) = γ θ := by simpa using congrArg Subtype.val hγθ.symm
        have hx_eq : (x : E) = γ 0 := by simpa using congrArg Subtype.val hγ0.symm
        simp only [g, hy_eq, hx_eq]
      have hcs_int : (∫ t in (0 : ℝ)..θ, g' t) ^ 2 ≤ θ * ∫ t in (0 : ℝ)..θ, (g' t) ^ 2 :=
        intervalIntegral_sq_le_mul_integral_sq hθ_pos.le hcont_g'
      have hmono_int : ∫ t in (0 : ℝ)..θ, (g' t) ^ 2 ≤ θ * H (γS t₀) := by
        have hle : ∫ t in (0 : ℝ)..θ, (g' t) ^ 2 ≤ ∫ _t in (0 : ℝ)..θ, H (γS t₀) := by
          refine intervalIntegral.integral_mono_on hθ_pos.le
            ((hcont_g'.pow 2).intervalIntegrable 0 θ) (continuous_const.intervalIntegrable 0 θ) ?_
          intro t ht
          exact (hg'_sq t).trans (ht₀_max ht)
        simpa [intervalIntegral.integral_const] using hle
      rw [hdiff_eq, hftc]
      calc (∫ t in (0 : ℝ)..θ, g' t) ^ 2 ≤ θ * ∫ t in (0 : ℝ)..θ, (g' t) ^ 2 := hcs_int
        _ ≤ θ * (θ * H (γS t₀)) := mul_le_mul_of_nonneg_left hmono_int hθ_pos.le
        _ = θ ^ 2 * H (γS t₀) := by ring
        _ ≤ r ^ 2 * H (γS t₀) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ_pos.le hxy 2)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Papers.arxiv_2101_03658
