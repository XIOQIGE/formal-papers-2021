module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equitable Four-Partition by Two Orthogonal Lines (`arXiv:2112.00064`, Lemma 1)

This module proves Lemma 1 (`main.tex:146-149`) of
Ahmad Biniaz, *Acute Tours in the Plane* (`arXiv:2112.00064`): every finite planar point set `S`
of even cardinality `n` admits two orthogonal lines `ℓ₁, ℓ₂` and a partition
`S = S₁ ∪ S₂ ∪ S₃ ∪ S₄` into the four opposite closed quadrants with
`|S₁| = |S₃| = ⌊n / 4⌋` and `|S₂| = |S₄| = ⌈n / 4⌉`.

The proof works for arbitrary finite point sets without any general-position assumption, via a
smooth algebraic sigmoid approximation, the intermediate value theorem on `[0, π / 2]`, sequential
compactness as the smoothing parameter tends to `0`, and Hall's marriage theorem for integer
rounding of boundary points.

## Main results

* `Papers.arxiv_2112_00064.equitable_partition_lemma`: Lemma 1 (`main.tex:146-149`).
* `Papers.arxiv_2112_00064.exists_stdEquitablePartition_image`: rigid-motion reduction putting
  the two orthogonal lines on the coordinate axes (`main.tex:184`).

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Lemma 1.
* A. Dumitrescu, J. Pach, and G. Tóth, *Drawing Hamiltonian cycles with no large angles*,
  Electron. J. Combin. 19(2) (2012), #P31.
-/

public section

namespace Papers.arxiv_2112_00064

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### Algebraic sigmoid approximation -/

private noncomputable def sigmoid (t : ℝ) : ℝ :=
  (1 + t / Real.sqrt (1 + t ^ 2)) / 2

private lemma sqrt_one_add_sq_pos (t : ℝ) : 0 < Real.sqrt (1 + t ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abs_lt_sqrt_one_add_sq (t : ℝ) : |t| < Real.sqrt (1 + t ^ 2) := by
  have h1 : |t| ^ 2 < 1 + t ^ 2 := by rw [sq_abs]; linarith
  have h2 : |t| ^ 2 < Real.sqrt (1 + t ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact h1
  nlinarith [abs_nonneg t, sqrt_one_add_sq_pos t]

private lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t := by
  have hs := sqrt_one_add_sq_pos t
  have ha := abs_lt_sqrt_one_add_sq t
  have hlt : -Real.sqrt (1 + t ^ 2) < t := (abs_lt.mp ha).1
  unfold sigmoid
  have hdiv : -1 < t / Real.sqrt (1 + t ^ 2) := by
    rw [lt_div_iff₀ hs]; linarith
  linarith

private lemma sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  have hs := sqrt_one_add_sq_pos t
  have ha := abs_lt_sqrt_one_add_sq t
  have hlt : t < Real.sqrt (1 + t ^ 2) := (abs_lt.mp ha).2
  unfold sigmoid
  have hdiv : t / Real.sqrt (1 + t ^ 2) < 1 := by
    rw [div_lt_one hs]; exact hlt
  linarith

private lemma sigmoid_neg (t : ℝ) : sigmoid (-t) = 1 - sigmoid t := by
  unfold sigmoid
  have hsq : (-t) ^ 2 = t ^ 2 := neg_sq t
  rw [hsq, neg_div]
  ring

private lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid; norm_num

private lemma sigmoid_strictMono : StrictMono sigmoid := by
  intro s t hst
  unfold sigmoid
  have hs := sqrt_one_add_sq_pos s
  have ht := sqrt_one_add_sq_pos t
  have hdiv : s / Real.sqrt (1 + s ^ 2) < t / Real.sqrt (1 + t ^ 2) := by
    rw [div_lt_div_iff₀ hs ht]
    by_cases hsign : s ≤ 0 ∧ 0 ≤ t
    · have h1 : s * Real.sqrt (1 + t ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsign.1 ht.le
      have h2 : 0 ≤ t * Real.sqrt (1 + s ^ 2) := mul_nonneg hsign.2 hs.le
      by_cases hs0 : s = 0
      · subst hs0
        have htpos : 0 < t := hst
        have : 0 < t * Real.sqrt (1 + 0 ^ 2) := mul_pos htpos hs
        linarith
      · have hsneg : s < 0 := lt_of_le_of_ne hsign.1 hs0
        have : s * Real.sqrt (1 + t ^ 2) < 0 := mul_neg_of_neg_of_pos hsneg ht
        linarith
    · by_cases hpos : 0 ≤ s
      · have htpos : 0 < t := lt_of_le_of_lt hpos hst
        have hsq : (s * Real.sqrt (1 + t ^ 2)) ^ 2 < (t * Real.sqrt (1 + s ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [mul_nonneg hpos ht.le, mul_nonneg htpos.le hs.le]
      · push Not at hpos
        have htneg : t < 0 := by
          by_contra h
          push Not at h
          exact hsign ⟨hpos.le, h⟩
        have hsq : (t * Real.sqrt (1 + s ^ 2)) ^ 2 < (s * Real.sqrt (1 + t ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [mul_neg_of_neg_of_pos hpos ht, mul_neg_of_neg_of_pos htneg hs]
  linarith

private lemma continuous_sigmoid : Continuous sigmoid := by
  unfold sigmoid
  have hden : Continuous (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  have hne : ∀ t : ℝ, Real.sqrt (1 + t ^ 2) ≠ 0 := fun t ↦ (sqrt_one_add_sq_pos t).ne'
  exact (continuous_const.add (continuous_id.div hden hne)).div_const 2

private lemma sigmoid_le_of_neg {t : ℝ} (ht : t < 0) : sigmoid t ≤ 1 / (4 * t ^ 2) := by
  have hs := sqrt_one_add_sq_pos t
  have hneg : -t < Real.sqrt (1 + t ^ 2) := by
    have := abs_lt_sqrt_one_add_sq t
    rw [abs_of_neg ht] at this
    exact this
  have hdiff : Real.sqrt (1 + t ^ 2) - t > 2 * (-t) := by linarith
  have hprod : (Real.sqrt (1 + t ^ 2) + t) * (Real.sqrt (1 + t ^ 2) - t) = 1 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
    nlinarith
  have hsig : sigmoid t = 1 / (2 * Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) - t)) := by
    unfold sigmoid
    have h1 : (1 + t / Real.sqrt (1 + t ^ 2)) / 2 =
        (Real.sqrt (1 + t ^ 2) + t) / (2 * Real.sqrt (1 + t ^ 2)) := by
      field_simp [hs.ne']
    rw [h1]
    have hpos_diff : 0 < Real.sqrt (1 + t ^ 2) - t := by linarith
    field_simp [hs.ne', hpos_diff.ne']
    linarith
  rw [hsig]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne
  have h4t : 0 < 4 * t ^ 2 := by linarith
  have hdenom_le : 4 * t ^ 2 ≤ 2 * Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) - t) := by
    have h1 : (-t) * (2 * (-t)) ≤ Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) - t) :=
      mul_le_mul hneg.le hdiff.le (by linarith) hs.le
    nlinarith
  exact one_div_le_one_div_of_le h4t hdenom_le

/-! ### Rotating orthonormal frame and continuous smoothed bisectors -/

private noncomputable def rotU (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def rotV (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private lemma rotU_norm (θ : ℝ) : ‖rotU θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [rotU, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma rotV_norm (θ : ℝ) : ‖rotV θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [rotV, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
  rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]

private lemma rotU_inner_rotV (θ : ℝ) : inner ℝ (rotU θ) (rotV θ) = 0 := by
  rw [inner_plane_eq]
  simp [rotU, rotV]
  ring

private lemma rotU_add_pi_div_two (θ : ℝ) : rotU (θ + Real.pi / 2) = rotV θ := by
  ext i; fin_cases i
  · simp [rotU, rotV, Real.cos_add_pi_div_two]
  · simp [rotU, rotV, Real.sin_add_pi_div_two]

private lemma rotU_add_pi (θ : ℝ) : rotU (θ + Real.pi) = -rotU θ := by
  ext i; fin_cases i
  · simp [rotU, Real.cos_add_pi]
  · simp [rotU, Real.sin_add_pi]

private lemma inner_rotU_eq (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ p (rotU θ) = p 0 * Real.cos θ + p 1 * Real.sin θ := by
  rw [inner_plane_eq]; rfl

private lemma inner_rotV_eq (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ p (rotV θ) = -p 0 * Real.sin θ + p 1 * Real.cos θ := by
  rw [inner_plane_eq]; simp [rotV]

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tend_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (fun n ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n := by
      ext n; exact Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_inner_rotU (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ inner ℝ p (rotU θ)) := by
  have h : (fun θ : ℝ ↦ inner ℝ p (rotU θ)) =
      fun θ ↦ p 0 * Real.cos θ + p 1 * Real.sin θ := funext (inner_rotU_eq p)
  rw [h]
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

private noncomputable def smoothCount (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (σ : ℝ) (θ a : ℝ) : ℝ :=
  ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - a) / σ)

private lemma smoothCount_continuous_theta (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (σ a : ℝ) : Continuous (fun θ ↦ smoothCount S σ θ a) := by
  unfold smoothCount
  exact cont_finset_sum S _ fun p _ ↦
    continuous_sigmoid.comp (((continuous_inner_rotU p).sub continuous_const).div_const σ)

private lemma smoothCount_continuous_a (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (σ θ : ℝ) : Continuous (fun a ↦ smoothCount S σ θ a) := by
  unfold smoothCount
  exact cont_finset_sum S _ fun p _ ↦
    continuous_sigmoid.comp ((continuous_const.sub continuous_id).div_const σ)

private lemma smoothCount_strictAnti_a {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    StrictAnti (fun a ↦ smoothCount S σ θ a) := by
  intro a₁ a₂ hlt
  unfold smoothCount
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ?_
  · exact (sigmoid_strictMono (div_lt_div_of_pos_right (by linarith) hσ)).le
  · rcases hS with ⟨p, hp⟩
    exact ⟨p, hp, sigmoid_strictMono (div_lt_div_of_pos_right (by linarith) hσ)⟩

private noncomputable def radiusBound (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ p ∈ S, ‖p‖ + 1

private lemma abs_inner_rotU_lt_radiusBound {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) (θ : ℝ) :
    |inner ℝ p (rotU θ)| < radiusBound S := by
  have hcs : |inner ℝ p (rotU θ)| ≤ ‖p‖ * ‖rotU θ‖ := abs_real_inner_le_norm p (rotU θ)
  rw [rotU_norm, mul_one] at hcs
  have hle : ‖p‖ ≤ ∑ q ∈ S, ‖q‖ :=
    Finset.single_le_sum (fun q _ ↦ norm_nonneg q) hp
  unfold radiusBound
  linarith

private lemma existsUnique_median {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ∃! a : ℝ, smoothCount S σ θ a = (S.card : ℝ) / 2 := by
  let R := radiusBound S
  have hRpos : 0 < R := by
    unfold R radiusBound
    have : 0 ≤ ∑ p ∈ S, ‖p‖ := Finset.sum_nonneg fun p _ ↦ norm_nonneg p
    linarith
  have hlo : (S.card : ℝ) / 2 < smoothCount S σ θ (-R) := by
    unfold smoothCount
    have hgt : ∀ p ∈ S, (1 / 2 : ℝ) < sigmoid ((inner ℝ p (rotU θ) - -R) / σ) := by
      intro p hp
      have h1 := (abs_lt.mp (abs_inner_rotU_lt_radiusBound hp θ)).1
      rw [← sigmoid_zero]
      exact sigmoid_strictMono (div_pos (by linarith) hσ)
    calc (S.card : ℝ) / 2 = ∑ _p ∈ S, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ < ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - -R) / σ) :=
          Finset.sum_lt_sum (fun p hp ↦ (hgt p hp).le)
            (let ⟨p, hp⟩ := hS; ⟨p, hp, hgt p hp⟩)
  have hhi : smoothCount S σ θ R < (S.card : ℝ) / 2 := by
    unfold smoothCount
    have hlt : ∀ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - R) / σ) < (1 / 2 : ℝ) := by
      intro p hp
      have h2 := (abs_lt.mp (abs_inner_rotU_lt_radiusBound hp θ)).2
      rw [← sigmoid_zero]
      exact sigmoid_strictMono (div_neg_of_neg_of_pos (by linarith) hσ)
    calc ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - R) / σ)
        < ∑ _p ∈ S, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum (fun p hp ↦ (hlt p hp).le)
            (let ⟨p, hp⟩ := hS; ⟨p, hp, hlt p hp⟩)
      _ = (S.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hivt := intermediate_value_Icc' (show -R ≤ R by linarith)
    (smoothCount_continuous_a S σ θ).continuousOn
  obtain ⟨a, _, ha⟩ := hivt ⟨hhi.le, hlo.le⟩
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  exact (smoothCount_strictAnti_a hS hσ θ).injective (hb.trans ha.symm)

private noncomputable def smoothMedian (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : S.Nonempty) (σ : ℝ) (hσ : 0 < σ) (θ : ℝ) : ℝ :=
  Classical.choose (existsUnique_median hS hσ θ)

private lemma smoothMedian_spec {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    smoothCount S σ θ (smoothMedian S hS σ hσ θ) = (S.card : ℝ) / 2 :=
  (Classical.choose_spec (existsUnique_median hS hσ θ)).1

private lemma smoothMedian_unique {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ a : ℝ)
    (ha : smoothCount S σ θ a = (S.card : ℝ) / 2) :
    a = smoothMedian S hS σ hσ θ :=
  (Classical.choose_spec (existsUnique_median hS hσ θ)).2 a ha

private lemma smoothMedian_mem_Icc {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    smoothMedian S hS σ hσ θ ∈ Icc (-radiusBound S) (radiusBound S) := by
  let a := smoothMedian S hS σ hσ θ
  have ha : smoothCount S σ θ a = (S.card : ℝ) / 2 := smoothMedian_spec hS hσ θ
  have hanti := smoothCount_strictAnti_a hS hσ θ
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : ∀ p ∈ S, (1 / 2 : ℝ) < sigmoid ((inner ℝ p (rotU θ) - a) / σ) := by
      intro p hp
      have := (abs_lt.mp (abs_inner_rotU_lt_radiusBound hp θ)).1
      rw [← sigmoid_zero]
      exact sigmoid_strictMono (div_pos (by linarith) hσ)
    have hgt : (S.card : ℝ) / 2 < smoothCount S σ θ a := by
      unfold smoothCount
      calc (S.card : ℝ) / 2 = ∑ _p ∈ S, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ < ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - a) / σ) :=
            Finset.sum_lt_sum (fun p hp ↦ (h1 p hp).le)
              (let ⟨p, hp⟩ := hS; ⟨p, hp, h1 p hp⟩)
    linarith
  · by_contra hgt
    push Not at hgt
    have h1 : ∀ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - a) / σ) < (1 / 2 : ℝ) := by
      intro p hp
      have := (abs_lt.mp (abs_inner_rotU_lt_radiusBound hp θ)).2
      rw [← sigmoid_zero]
      exact sigmoid_strictMono (div_neg_of_neg_of_pos (by linarith) hσ)
    have hlt : smoothCount S σ θ a < (S.card : ℝ) / 2 := by
      unfold smoothCount
      calc ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - a) / σ)
          < ∑ _p ∈ S, (1 / 2 : ℝ) :=
            Finset.sum_lt_sum (fun p hp ↦ (h1 p hp).le)
              (let ⟨p, hp⟩ := hS; ⟨p, hp, h1 p hp⟩)
        _ = (S.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    linarith

private lemma smoothMedian_add_pi {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    smoothMedian S hS σ hσ (θ + Real.pi) = -smoothMedian S hS σ hσ θ := by
  symm
  apply smoothMedian_unique hS hσ
  unfold smoothCount
  have hterm : ∀ p ∈ S,
      sigmoid ((inner ℝ p (rotU (θ + Real.pi)) - -smoothMedian S hS σ hσ θ) / σ) =
        1 - sigmoid ((inner ℝ p (rotU θ) - smoothMedian S hS σ hσ θ) / σ) := by
    intro p _
    rw [rotU_add_pi, inner_neg_right]
    have harg : (-inner ℝ p (rotU θ) - -smoothMedian S hS σ hσ θ) / σ =
        -((inner ℝ p (rotU θ) - smoothMedian S hS σ hσ θ) / σ) := by ring
    rw [harg, sigmoid_neg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hspec : ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - smoothMedian S hS σ hσ θ) / σ) =
      (S.card : ℝ) / 2 := smoothMedian_spec hS hσ θ
  linarith

private lemma continuous_smoothMedian {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (smoothMedian S hS σ hσ) := by
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  let a₀ := smoothMedian S hS σ hσ θ₀
  have hanti₀ := smoothCount_strictAnti_a hS hσ θ₀
  have hspec₀ : smoothCount S σ θ₀ a₀ = (S.card : ℝ) / 2 := smoothMedian_spec hS hσ θ₀
  have hlo : (S.card : ℝ) / 2 < smoothCount S σ θ₀ (a₀ - ε) := by
    rw [← hspec₀]; exact hanti₀ (by linarith)
  have hhi : smoothCount S σ θ₀ (a₀ + ε) < (S.card : ℝ) / 2 := by
    rw [← hspec₀]; exact hanti₀ (by linarith)
  have hcont_lo := Metric.continuous_iff.mp (smoothCount_continuous_theta S σ (a₀ - ε)) θ₀
    (smoothCount S σ θ₀ (a₀ - ε) - (S.card : ℝ) / 2) (by linarith)
  have hcont_hi := Metric.continuous_iff.mp (smoothCount_continuous_theta S σ (a₀ + ε)) θ₀
    ((S.card : ℝ) / 2 - smoothCount S σ θ₀ (a₀ + ε)) (by linarith)
  rcases hcont_lo with ⟨δ₁, hδ₁, h1⟩
  rcases hcont_hi with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
  have h1' := h1 θ (lt_of_lt_of_le hθ (min_le_left _ _))
  have h2' := h2 θ (lt_of_lt_of_le hθ (min_le_right _ _))
  rw [Real.dist_eq] at h1' h2' ⊢
  have hlt1 : (S.card : ℝ) / 2 < smoothCount S σ θ (a₀ - ε) := by
    have := (abs_lt.mp h1').1; linarith
  have hlt2 : smoothCount S σ θ (a₀ + ε) < (S.card : ℝ) / 2 := by
    have := (abs_lt.mp h2').2; linarith
  have hanti := smoothCount_strictAnti_a hS hσ θ
  have hspec := smoothMedian_spec hS hσ θ
  have hleft : a₀ - ε < smoothMedian S hS σ hσ θ := by
    by_contra h
    push Not at h
    have : smoothCount S σ θ (a₀ - ε) ≤ smoothCount S σ θ (smoothMedian S hS σ hσ θ) :=
      hanti.antitone h
    linarith
  have hright : smoothMedian S hS σ hσ θ < a₀ + ε := by
    by_contra h
    push Not at h
    have : smoothCount S σ θ (smoothMedian S hS σ hσ θ) ≤ smoothCount S σ θ (a₀ + ε) :=
      hanti.antitone h
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### Balanced smooth quadrant weights via IVT -/

private lemma exists_balanced_smooth_angle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    ∃ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      let a := smoothMedian S hS σ hσ θ
      let b := smoothMedian S hS σ hσ (θ + Real.pi / 2)
      ∑ p ∈ S, sigmoid ((inner ℝ p (rotU θ) - a) / σ) *
          sigmoid ((inner ℝ p (rotV θ) - b) / σ) = (S.card : ℝ) / 4 := by
  let x : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ p ↦
    sigmoid ((inner ℝ p (rotU θ) - smoothMedian S hS σ hσ θ) / σ)
  let y : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ p ↦
    sigmoid ((inner ℝ p (rotV θ) - smoothMedian S hS σ hσ (θ + Real.pi / 2)) / σ)
  let W : ℝ → ℝ := fun θ ↦ ∑ p ∈ S, x θ p * y θ p
  have hcontW : Continuous W := by
    refine cont_finset_sum S _ fun p _ ↦ Continuous.mul ?_ ?_
    · exact continuous_sigmoid.comp
        (((continuous_inner_rotU p).sub (continuous_smoothMedian hS hσ)).div_const σ)
    · have hy_eq : (fun θ ↦ inner ℝ p (rotV θ)) =
          fun θ ↦ inner ℝ p (rotU (θ + Real.pi / 2)) := by
        ext θ; rw [rotU_add_pi_div_two]
      have hcont_v : Continuous (fun θ ↦ inner ℝ p (rotV θ)) := by
        rw [hy_eq]
        exact (continuous_inner_rotU p).comp (continuous_id.add continuous_const)
      exact continuous_sigmoid.comp
        ((hcont_v.sub ((continuous_smoothMedian hS hσ).comp
          (continuous_id.add continuous_const))).div_const σ)
  have hshift : W (Real.pi / 2) = (S.card : ℝ) / 2 - W 0 := by
    have hsum_y : ∑ p ∈ S, y 0 p = (S.card : ℝ) / 2 := by
      have h0 : (0 : ℝ) + Real.pi / 2 = Real.pi / 2 := zero_add _
      have := smoothMedian_spec hS hσ (Real.pi / 2)
      unfold smoothCount at this
      simpa only [y, ← rotU_add_pi_div_two, h0] using this
    have hterm : ∀ p ∈ S, x (Real.pi / 2) p * y (Real.pi / 2) p =
        y 0 p * (1 - x 0 p) := by
      intro p _
      have hx : x (Real.pi / 2) p = y 0 p := by
        simp only [x, y, ← rotU_add_pi_div_two, zero_add]
      have hy : y (Real.pi / 2) p = 1 - x 0 p := by
        simp only [x, y]
        have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
        have hrot : rotV (Real.pi / 2) = -rotU 0 := by
          rw [← rotU_add_pi_div_two, hpi, ← zero_add Real.pi, rotU_add_pi]
        have hmed : smoothMedian S hS σ hσ (Real.pi / 2 + Real.pi / 2) =
            -smoothMedian S hS σ hσ 0 := by
          rw [hpi, ← zero_add Real.pi, smoothMedian_add_pi hS hσ 0]
        rw [hrot, inner_neg_right, hmed]
        have harg : (-inner ℝ p (rotU 0) - -smoothMedian S hS σ hσ 0) / σ =
            -((inner ℝ p (rotU 0) - smoothMedian S hS σ hσ 0) / σ) := by ring
        rw [harg, sigmoid_neg]
      rw [hx, hy]
    calc W (Real.pi / 2)
        = ∑ p ∈ S, y 0 p * (1 - x 0 p) := Finset.sum_congr rfl hterm
      _ = ∑ p ∈ S, (y 0 p - x 0 p * y 0 p) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ p ∈ S, y 0 p - W 0 := Finset.sum_sub_distrib _ _
      _ = (S.card : ℝ) / 2 - W 0 := by rw [hsum_y]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  by_cases hW0 : W 0 ≤ (S.card : ℝ) / 4
  · have hW1 : (S.card : ℝ) / 4 ≤ W (Real.pi / 2) := by linarith
    obtain ⟨θ, hθ, hWθ⟩ := intermediate_value_Icc hpi2 hcontW.continuousOn ⟨hW0, hW1⟩
    exact ⟨θ, hθ, hWθ⟩
  · push Not at hW0
    have hW1 : W (Real.pi / 2) ≤ (S.card : ℝ) / 4 := by linarith
    obtain ⟨θ, hθ, hWθ⟩ := intermediate_value_Icc' hpi2 hcontW.continuousOn ⟨hW1, hW0.le⟩
    exact ⟨θ, hθ, hWθ⟩

/-! ### Compactness limit and fractional quadrant assignment -/

private lemma exists_fractional_quadrant_weights {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) :
    ∃ (θ a b : ℝ) (w : S × Fin 4 → ℝ),
      (∀ p : S, ∀ q : Fin 4, 0 ≤ w (p, q)) ∧
      (∀ p : S, ∑ q : Fin 4, w (p, q) = 1) ∧
      (∀ q : Fin 4, ∑ p : S, w (p, q) = (S.card : ℝ) / 4) ∧
      (∀ (p : S) (q : Fin 4),
        p.1 ∉ closedQuadrant (a • rotU θ + b • rotV θ) (rotU θ) (rotV θ) q →
        w (p, q) = 0) := by
  let R := radiusBound S
  have hσ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  choose θk hθk hWk using fun k : ℕ ↦ exists_balanced_smooth_angle hS (hσ k)
  let ak : ℕ → ℝ := fun k ↦ smoothMedian S hS (1 / ((k : ℝ) + 1)) (hσ k) (θk k)
  let bk : ℕ → ℝ := fun k ↦ smoothMedian S hS (1 / ((k : ℝ) + 1)) (hσ k) (θk k + Real.pi / 2)
  let xk : ℕ → S → ℝ := fun k p ↦
    sigmoid ((inner ℝ p.1 (rotU (θk k)) - ak k) / (1 / ((k : ℝ) + 1)))
  let yk : ℕ → S → ℝ := fun k p ↦
    sigmoid ((inner ℝ p.1 (rotV (θk k)) - bk k) / (1 / ((k : ℝ) + 1)))
  let wk : ℕ → S × Fin 4 → ℝ := fun k pq ↦
    match pq.2 with
    | 0 => xk k pq.1 * yk k pq.1
    | 1 => (1 - xk k pq.1) * yk k pq.1
    | 2 => (1 - xk k pq.1) * (1 - yk k pq.1)
    | 3 => xk k pq.1 * (1 - yk k pq.1)
  let K : Set (ℝ × ℝ × ℝ × (S × Fin 4 → ℝ)) :=
    (Icc 0 (Real.pi / 2)) ×ˢ (Icc (-R) R) ×ˢ (Icc (-R) R) ×ˢ
      Set.pi Set.univ (fun _ ↦ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  have hmem : ∀ k : ℕ, (θk k, ak k, bk k, wk k) ∈ K := by
    intro k
    refine ⟨hθk k, smoothMedian_mem_Icc hS (hσ k) (θk k),
      smoothMedian_mem_Icc hS (hσ k) (θk k + Real.pi / 2), fun pq _ ↦ ?_⟩
    have hx0 : 0 ≤ xk k pq.1 := (sigmoid_pos _).le
    have hx1 : xk k pq.1 ≤ 1 := (sigmoid_lt_one _).le
    have hy0 : 0 ≤ yk k pq.1 := (sigmoid_pos _).le
    have hy1 : yk k pq.1 ≤ 1 := (sigmoid_lt_one _).le
    rcases pq with ⟨p, q⟩
    fin_cases q <;> dsimp [wk] <;> constructor <;> nlinarith
  obtain ⟨⟨θ, a, b, w⟩, hwK, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmem
  have hθ_tend : Tendsto (θk ∘ φ) atTop (𝓝 θ) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have ha_tend : Tendsto (ak ∘ φ) atTop (𝓝 a) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tend
  have hb_tend : Tendsto (bk ∘ φ) atTop (𝓝 b) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_tend
  have hw_tend : ∀ pq : S × Fin 4, Tendsto (fun j ↦ wk (φ j) pq) atTop (𝓝 (w pq)) := by
    intro pq
    have hw_all : Tendsto (wk ∘ φ) atTop (𝓝 w) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_tend
    exact (continuous_apply pq).continuousAt.tendsto.comp hw_all
  refine ⟨θ, a, b, w, ?_, ?_, ?_, ?_⟩
  · intro p q
    exact (hwK.2.2.2 (p, q) trivial).1
  · intro p
    have hsum_k : ∀ j : ℕ, ∑ q : Fin 4, wk (φ j) (p, q) = 1 := by
      intro j
      rw [Fin.sum_univ_four]
      dsimp [wk]; ring
    have hsum_tend : Tendsto (fun j ↦ ∑ q : Fin 4, wk (φ j) (p, q)) atTop
        (𝓝 (∑ q : Fin 4, w (p, q))) :=
      tend_finset_sum Finset.univ (fun q j ↦ wk (φ j) (p, q)) (fun q ↦ w (p, q))
        fun q _ ↦ hw_tend (p, q)
    have hconst : Tendsto (fun j ↦ ∑ q : Fin 4, wk (φ j) (p, q)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [hsum_k] using tendsto_const_nhds
    exact tendsto_nhds_unique hsum_tend hconst
  · intro q
    have hsum_k : ∀ j : ℕ, ∑ p : S, wk (φ j) (p, q) = (S.card : ℝ) / 4 := by
      intro j
      have hW1 : ∑ p : S, xk (φ j) p * yk (φ j) p = (S.card : ℝ) / 4 := by
        have hW := hWk (φ j)
        dsimp only at hW
        rw [← Finset.sum_attach S] at hW
        exact hW
      have hX : ∑ p : S, xk (φ j) p = (S.card : ℝ) / 2 := by
        have hmed := smoothMedian_spec hS (hσ (φ j)) (θk (φ j))
        unfold smoothCount at hmed
        rw [← Finset.sum_attach S] at hmed
        exact hmed
      have hY : ∑ p : S, yk (φ j) p = (S.card : ℝ) / 2 := by
        have hmed := smoothMedian_spec hS (hσ (φ j)) (θk (φ j) + Real.pi / 2)
        unfold smoothCount at hmed
        rw [← Finset.sum_attach S] at hmed
        rw [← hmed]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [yk, bk, ← rotU_add_pi_div_two]
      have hcard : ∑ _p : S, (1 : ℝ) = (S.card : ℝ) := by simp
      fin_cases q
      · exact hW1
      · calc ∑ p : S, (1 - xk (φ j) p) * yk (φ j) p
            = ∑ p : S, (yk (φ j) p - xk (φ j) p * yk (φ j) p) :=
              Finset.sum_congr rfl fun p _ ↦ by ring
          _ = ∑ p : S, yk (φ j) p - ∑ p : S, xk (φ j) p * yk (φ j) p :=
              Finset.sum_sub_distrib _ _
          _ = (S.card : ℝ) / 4 := by linarith
      · calc ∑ p : S, (1 - xk (φ j) p) * (1 - yk (φ j) p)
            = ∑ p : S, ((1 : ℝ) - xk (φ j) p - yk (φ j) p + xk (φ j) p * yk (φ j) p) :=
              Finset.sum_congr rfl fun p _ ↦ by ring
          _ = (∑ _p : S, (1 : ℝ)) - (∑ p : S, xk (φ j) p) - (∑ p : S, yk (φ j) p) +
                (∑ p : S, xk (φ j) p * yk (φ j) p) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℝ) / 4 := by linarith
      · calc ∑ p : S, xk (φ j) p * (1 - yk (φ j) p)
            = ∑ p : S, (xk (φ j) p - xk (φ j) p * yk (φ j) p) :=
              Finset.sum_congr rfl fun p _ ↦ by ring
          _ = ∑ p : S, xk (φ j) p - ∑ p : S, xk (φ j) p * yk (φ j) p :=
              Finset.sum_sub_distrib _ _
          _ = (S.card : ℝ) / 4 := by linarith
    have hsum_tend : Tendsto (fun j ↦ ∑ p : S, wk (φ j) (p, q)) atTop
        (𝓝 (∑ p : S, w (p, q))) :=
      tend_finset_sum Finset.univ (fun p j ↦ wk (φ j) (p, q)) (fun p ↦ w (p, q))
        fun p _ ↦ hw_tend (p, q)
    have hconst : Tendsto (fun j ↦ ∑ p : S, wk (φ j) (p, q)) atTop (𝓝 ((S.card : ℝ) / 4)) := by
      simpa only [hsum_k] using tendsto_const_nhds
    exact tendsto_nhds_unique hsum_tend hconst
  · intro p q hpq
    have huv : inner ℝ (rotU θ) (rotV θ) = 0 := rotU_inner_rotV θ
    have hvu : inner ℝ (rotV θ) (rotU θ) = 0 := by rw [real_inner_comm, huv]
    have hpu : inner ℝ (p.1 - (a • rotU θ + b • rotV θ)) (rotU θ) =
        inner ℝ p.1 (rotU θ) - a := by
      simp [inner_sub_left, inner_add_left, inner_smul_left, rotU_norm, hvu]
    have hpv : inner ℝ (p.1 - (a • rotU θ + b • rotV θ)) (rotV θ) =
        inner ℝ p.1 (rotV θ) - b := by
      simp [inner_sub_left, inner_add_left, inner_smul_left, rotV_norm, huv]
    have hcont_v : Continuous (fun t ↦ inner ℝ p.1 (rotV t)) := by
      have hv_eq : (fun t ↦ inner ℝ p.1 (rotV t)) =
          fun t ↦ inner ℝ p.1 (rotU (t + Real.pi / 2)) := by
        ext t; rw [rotU_add_pi_div_two]
      rw [hv_eq]
      exact (continuous_inner_rotU p.1).comp (continuous_id.add continuous_const)
    have hdiff_u_tend : Tendsto (fun j ↦ inner ℝ p.1 (rotU (θk (φ j))) - ak (φ j)) atTop
        (𝓝 (inner ℝ p.1 (rotU θ) - a)) :=
      ((continuous_inner_rotU p.1).continuousAt.tendsto.comp hθ_tend).sub ha_tend
    have hdiff_v_tend : Tendsto (fun j ↦ inner ℝ p.1 (rotV (θk (φ j))) - bk (φ j)) atTop
        (𝓝 (inner ℝ p.1 (rotV θ) - b)) :=
      (hcont_v.continuousAt.tendsto.comp hθ_tend).sub hb_tend
    have hzero_of_neg : ∀ {f : ℕ → ℝ} {L : ℝ},
        Tendsto f atTop (𝓝 L) → L < 0 →
        Tendsto (fun j ↦ sigmoid (f j / (1 / ((φ j : ℝ) + 1)))) atTop (𝓝 0) := by
      intro f L hf hL
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hnear := Metric.tendsto_atTop.mp hf (-L / 2) (by linarith)
      rcases hnear with ⟨N₁, hN₁⟩
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (|L| * Real.sqrt ε))
      refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
      have h1 := hN₁ j (le_trans (le_max_left _ _) hj)
      rw [Real.dist_eq] at h1 ⊢
      have hfj : f j < L / 2 := by have := (abs_lt.mp h1).2; linarith
      have harg_neg : f j / (1 / ((φ j : ℝ) + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (hσ (φ j))
      have harg_eq : f j / (1 / ((φ j : ℝ) + 1)) = f j * ((φ j : ℝ) + 1) := by
        rw [one_div, div_inv_eq_mul]
      have hφ_ge : (N₂ : ℝ) < (φ j : ℝ) + 1 := by
        have h1' : N₂ ≤ j := le_trans (le_max_right _ _) hj
        have h2' : j ≤ φ j := hφ_mono.id_le j
        have : (N₂ : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr (le_trans h1' h2')
        linarith
      have habsL : |L| = -L := abs_of_neg hL
      have hprod_gt : 1 / Real.sqrt ε < (-L) * ((φ j : ℝ) + 1) := by
        have hposL : 0 < -L := by linarith
        have hposS : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        have hN₂' : 1 / ((-L) * Real.sqrt ε) < (φ j : ℝ) + 1 := by
          rw [← habsL]; exact lt_trans hN₂ hφ_ge
        calc 1 / Real.sqrt ε
            = (-L) * (1 / ((-L) * Real.sqrt ε)) := by
              rw [mul_one_div, ← mul_div_mul_left 1 (Real.sqrt ε) hposL.ne', mul_one]
          _ < (-L) * ((φ j : ℝ) + 1) := mul_lt_mul_of_pos_left hN₂' hposL
      have hsq_gt : 1 / ε < ((-L) * ((φ j : ℝ) + 1)) ^ 2 := by
        have h1' : (1 / Real.sqrt ε) ^ 2 < ((-L) * ((φ j : ℝ) + 1)) ^ 2 := by
          nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg ε)]
        rw [div_pow, one_pow, Real.sq_sqrt hε.le] at h1'
        exact h1'
      have hle := sigmoid_le_of_neg harg_neg
      rw [harg_eq] at hle
      have hfj_ne : f j ≠ 0 := by linarith
      have hpos_den : 0 < 4 * (f j * ((φ j : ℝ) + 1)) ^ 2 := by
        have h1' : 0 < (f j * ((φ j : ℝ) + 1)) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hfj_ne (by positivity))
        linarith
      have hbound : 1 / (4 * (f j * ((φ j : ℝ) + 1)) ^ 2) < ε := by
        have h4 : 1 / ε < 4 * (f j * ((φ j : ℝ) + 1)) ^ 2 := by
          have hpos_phi : 0 < ((φ j : ℝ) + 1) ^ 2 := by positivity
          have : 4 * (f j * ((φ j : ℝ) + 1)) ^ 2 = (4 * f j ^ 2) * ((φ j : ℝ) + 1) ^ 2 := by ring
          rw [this]
          have h4f : (-L) ^ 2 < 4 * f j ^ 2 := by nlinarith
          have hmul : (-L) ^ 2 * ((φ j : ℝ) + 1) ^ 2 <
              4 * f j ^ 2 * ((φ j : ℝ) + 1) ^ 2 :=
            mul_lt_mul_of_pos_right h4f hpos_phi
          calc 1 / ε < ((-L) * ((φ j : ℝ) + 1)) ^ 2 := hsq_gt
            _ = (-L) ^ 2 * ((φ j : ℝ) + 1) ^ 2 := by ring
            _ < 4 * f j ^ 2 * ((φ j : ℝ) + 1) ^ 2 := hmul
        rw [div_lt_iff₀ hpos_den]
        rw [div_lt_iff₀ hε] at h4
        linarith
      have hspos := sigmoid_pos (f j / (1 / ((φ j : ℝ) + 1)))
      rw [sub_zero, abs_of_pos hspos, harg_eq]
      exact lt_of_le_of_lt hle hbound
    have hzero_of_pos : ∀ {f : ℕ → ℝ} {L : ℝ},
        Tendsto f atTop (𝓝 L) → 0 < L →
        Tendsto (fun j ↦ 1 - sigmoid (f j / (1 / ((φ j : ℝ) + 1)))) atTop (𝓝 0) := by
      intro f L hf hL
      have hneg := hzero_of_neg (f := fun j ↦ -f j) (L := -L) hf.neg (by linarith)
      refine hneg.congr fun j ↦ ?_
      have harg : -f j / (1 / ((φ j : ℝ) + 1)) = -(f j / (1 / ((φ j : ℝ) + 1))) := by ring
      rw [harg, sigmoid_neg]
    have hmul_zero : ∀ {g h : ℕ → ℝ},
        (∀ j, 0 ≤ g j ∧ g j ≤ 1) → (∀ j, 0 ≤ h j ∧ h j ≤ 1) →
        (Tendsto g atTop (𝓝 0) ∨ Tendsto h atTop (𝓝 0)) →
        Tendsto (fun j ↦ g j * h j) atTop (𝓝 0) := by
      intro g h hg hh h0
      rcases h0 with hg0 | hh0
      · exact squeeze_zero (fun j ↦ mul_nonneg (hg j).1 (hh j).1)
          (fun j ↦ mul_le_of_le_one_right (hg j).1 (hh j).2) hg0
      · exact squeeze_zero (fun j ↦ mul_nonneg (hg j).1 (hh j).1)
          (fun j ↦ mul_le_of_le_one_left (hh j).1 (hg j).2) hh0
    have hxk_b : ∀ j, 0 ≤ xk (φ j) p ∧ xk (φ j) p ≤ 1 :=
      fun j ↦ ⟨(sigmoid_pos _).le, (sigmoid_lt_one _).le⟩
    have hyk_b : ∀ j, 0 ≤ yk (φ j) p ∧ yk (φ j) p ≤ 1 :=
      fun j ↦ ⟨(sigmoid_pos _).le, (sigmoid_lt_one _).le⟩
    have h1xk_b : ∀ j, 0 ≤ 1 - xk (φ j) p ∧ 1 - xk (φ j) p ≤ 1 :=
      fun j ↦ ⟨by linarith [(hxk_b j).2], by linarith [(hxk_b j).1]⟩
    have h1yk_b : ∀ j, 0 ≤ 1 - yk (φ j) p ∧ 1 - yk (φ j) p ≤ 1 :=
      fun j ↦ ⟨by linarith [(hyk_b j).2], by linarith [(hyk_b j).1]⟩
    fin_cases q
    · change p.1 ∉ closedQuadrant (a • rotU θ + b • rotV θ) (rotU θ) (rotV θ) 0 at hpq
      rw [mem_closedQuadrant_zero, hpu, hpv, not_and_or, not_le, not_le] at hpq
      have h0 : Tendsto (fun j ↦ wk (φ j) (p, 0)) atTop (𝓝 0) :=
        hmul_zero hxk_b hyk_b (hpq.imp (hzero_of_neg hdiff_u_tend) (hzero_of_neg hdiff_v_tend))
      exact tendsto_nhds_unique (hw_tend (p, 0)) h0
    · change p.1 ∉ closedQuadrant (a • rotU θ + b • rotV θ) (rotU θ) (rotV θ) 1 at hpq
      rw [mem_closedQuadrant_one, hpu, hpv, not_and_or, not_le, not_le] at hpq
      have h0 : Tendsto (fun j ↦ wk (φ j) (p, 1)) atTop (𝓝 0) :=
        hmul_zero h1xk_b hyk_b (hpq.imp (hzero_of_pos hdiff_u_tend) (hzero_of_neg hdiff_v_tend))
      exact tendsto_nhds_unique (hw_tend (p, 1)) h0
    · change p.1 ∉ closedQuadrant (a • rotU θ + b • rotV θ) (rotU θ) (rotV θ) 2 at hpq
      rw [mem_closedQuadrant_two, hpu, hpv, not_and_or, not_le, not_le] at hpq
      have h0 : Tendsto (fun j ↦ wk (φ j) (p, 2)) atTop (𝓝 0) :=
        hmul_zero h1xk_b h1yk_b (hpq.imp (hzero_of_pos hdiff_u_tend) (hzero_of_pos hdiff_v_tend))
      exact tendsto_nhds_unique (hw_tend (p, 2)) h0
    · change p.1 ∉ closedQuadrant (a • rotU θ + b • rotV θ) (rotU θ) (rotV θ) 3 at hpq
      rw [mem_closedQuadrant_three, hpu, hpv, not_and_or, not_le, not_le] at hpq
      have h0 : Tendsto (fun j ↦ wk (φ j) (p, 3)) atTop (𝓝 0) :=
        hmul_zero hxk_b h1yk_b (hpq.imp (hzero_of_neg hdiff_u_tend) (hzero_of_pos hdiff_v_tend))
      exact tendsto_nhds_unique (hw_tend (p, 3)) h0

/-! ### Lemma 1: Equitable four-partition by two orthogonal lines -/

/-- **Lemma 1** (`main.tex:146-149`):
Given any finite set `S` of `n` points in the plane (`n` even), there exist two orthogonal lines
(given by intersection `o` and orthonormal directions `u, v`) and a four-part partition
`S = S₁ ∪ S₂ ∪ S₃ ∪ S₄` into the four opposite closed quadrants with
`|S₁| = |S₃| = ⌊n / 4⌋` and `|S₂| = |S₄| = ⌈n / 4⌉`. -/
theorem equitable_partition_lemma (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (heven : Even S.card) :
    ∃ (o u v : EuclideanSpace ℝ (Fin 2))
      (S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))),
      IsEquitableOrthogonalPartition S o u v S₁ S₂ S₃ S₄ := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨θ, a, b, w, hw_nonneg, hw_row, hw_col, hw_supp⟩ :=
      exists_fractional_quadrant_weights hS
    let o := a • rotU θ + b • rotV θ
    let u := rotU θ
    let v := rotV θ
    let Q : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := closedQuadrant o u v
    let cap : Fin 4 → ℕ := fun q ↦
      match q with
      | 0 => S.card / 4
      | 1 => (S.card + 3) / 4
      | 2 => S.card / 4
      | 3 => (S.card + 3) / 4
    let t : S → Finset (Σ q : Fin 4, Fin (cap q)) := fun p ↦
      Finset.univ.filter (fun x ↦ p.1 ∈ Q x.1)
    have hHall : ∀ A : Finset S, A.card ≤ (A.biUnion t).card := by
      intro A
      let J : Finset (Fin 4) := Finset.univ.filter (fun q ↦ ∃ p ∈ A, p.1 ∈ Q q)
      have hbiUnion_card : (A.biUnion t).card = ∑ q ∈ J, cap q := by
        have hEq : A.biUnion t =
            Finset.univ.filter (fun x : Σ q : Fin 4, Fin (cap q) ↦ x.1 ∈ J) := by
          ext ⟨q, i⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, t, J]
        rw [hEq]
        have hcard_sigma :
            (Finset.univ.filter (fun x : Σ q : Fin 4, Fin (cap q) ↦ x.1 ∈ J)).card =
              ∑ q ∈ J, (Finset.univ : Finset (Fin (cap q))).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_sigma.mpr ⟨hx, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact h
          · intro x hx
            rw [Finset.mem_sigma] at hx
            exact ⟨x, by simp [hx.1], rfl⟩
        rw [hcard_sigma]
        simp
      rw [hbiUnion_card]
      have hcardA_real : (A.card : ℝ) ≤ (J.card : ℝ) * ((S.card : ℝ) / 4) := by
        have h1 : (A.card : ℝ) = ∑ p ∈ A, ∑ q ∈ J, w (p, q) := by
          calc (A.card : ℝ) = ∑ _p ∈ A, (1 : ℝ) := by simp
            _ = ∑ p ∈ A, ∑ q ∈ J, w (p, q) := by
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                rw [← hw_row p]
                symm
                refine Finset.sum_subset (Finset.subset_univ J) fun q _ hqJ ↦ ?_
                apply hw_supp p q
                intro hpQ
                exact hqJ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hp, hpQ⟩)
        calc (A.card : ℝ)
            = ∑ p ∈ A, ∑ q ∈ J, w (p, q) := h1
          _ = ∑ q ∈ J, ∑ p ∈ A, w (p, q) := Finset.sum_comm
          _ ≤ ∑ q ∈ J, ∑ p : S, w (p, q) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              exact Finset.sum_le_univ_sum_of_nonneg fun p ↦ hw_nonneg p q
          _ = ∑ _q ∈ J, ((S.card : ℝ) / 4) := Finset.sum_congr rfl fun q _ ↦ hw_col q
          _ = (J.card : ℝ) * ((S.card : ℝ) / 4) := by simp
      have h4A : 4 * A.card ≤ J.card * S.card := by
        have h4 : (4 : ℝ) * (A.card : ℝ) ≤ (J.card : ℝ) * (S.card : ℝ) := by linarith
        exact_mod_cast h4
      rcases heven with ⟨m, hm⟩
      have hJ_le : J.card ≤ 4 := by
        calc J.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ J
          _ = 4 := by simp
      -- Split on whether `S.card` is divisible by 4 or `2 mod 4`.
      by_cases hmod4 : S.card % 4 = 0
      · have hcap_eq : ∀ q : Fin 4, cap q = S.card / 4 := by
          intro q; fin_cases q <;> dsimp [cap] <;> omega
        rw [Finset.sum_congr rfl (fun q _ ↦ hcap_eq q), Finset.sum_const, smul_eq_mul]
        have hS4 : S.card = 4 * (S.card / 4) := by omega
        have h4A' : 4 * A.card ≤ 4 * (J.card * (S.card / 4)) := by
          calc 4 * A.card ≤ J.card * S.card := h4A
            _ = J.card * (4 * (S.card / 4)) := by rw [← hS4]
            _ = 4 * (J.card * (S.card / 4)) := by ring
        omega
      · have hmod2 : S.card % 4 = 2 := by omega
        set k := S.card / 4 with hk_def
        have hS4 : S.card = 4 * k + 2 := by omega
        have hc0 : cap 0 = k := by rfl
        have hc1 : cap 1 = k + 1 := by dsimp [cap]; omega
        have hc2 : cap 2 = k := by rfl
        have hc3 : cap 3 = k + 1 := by dsimp [cap]; omega
        have hsum_ge_of_mem : ∀ q ∈ J, cap q = k + 1 →
            J.card * k + 1 ≤ ∑ r ∈ J, cap r := by
          intro q hq hcq
          have hsub : ∑ r ∈ J, k ≤ ∑ r ∈ J.erase q, cap r + k := by
            have : ∑ r ∈ J, k = ∑ r ∈ J.erase q, k + k := by
              rw [← Finset.add_sum_erase J (fun _ ↦ k) hq]; ring
            rw [this]
            refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) le_rfl
            fin_cases r <;> dsimp [cap] <;> omega
          have hsum_split : ∑ r ∈ J, cap r = ∑ r ∈ J.erase q, cap r + (k + 1) := by
            rw [← Finset.add_sum_erase J cap hq, hcq]; ring
          simp only [Finset.sum_const, smul_eq_mul] at hsub
          omega
        have hA_le_of_h4A : A.card ≤ J.card * k + J.card / 2 := by
          have h4' : 4 * A.card ≤ J.card * (4 * k + 2) := by rwa [← hS4]
          have hJcases : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 ∨ J.card = 4 := by omega
          rcases hJcases with h | h | h | h | h <;> rw [h] at h4' ⊢ <;> omega
        by_cases hJ1 : (1 : Fin 4) ∈ J
        · have hge := hsum_ge_of_mem 1 hJ1 hc1
          by_cases hJ4 : J.card = 4
          · have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ4)
            rw [hJuniv]
            change A.card ≤ ∑ r : Fin 4, cap r
            rw [Fin.sum_univ_four, hc0, hc1]
            rw [hJ4] at hA_le_of_h4A
            omega
          · have hJ_lt : J.card / 2 ≤ 1 := by omega
            omega
        · by_cases hJ3 : (3 : Fin 4) ∈ J
          · have hge := hsum_ge_of_mem 3 hJ3 hc3
            by_cases hJ4 : J.card = 4
            · have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ4)
              rw [hJuniv]
              change A.card ≤ ∑ r : Fin 4, cap r
              rw [Fin.sum_univ_four, hc0, hc1]
              rw [hJ4] at hA_le_of_h4A
              omega
            · have hJ_lt : J.card / 2 ≤ 1 := by omega
              omega
          · -- `J ⊆ {0, 2}`: no point in `A` lies in `Q 1` or `Q 3`, so `Q 0 ∩ Q 2` is disjoint
            -- from `A` (any point in `Q 0 ∩ Q 2` lies in `Q 1`).
            have hsub02 : J ⊆ ({0, 2} : Finset (Fin 4)) := by
              intro q hq
              fin_cases q
              · simp
              · exact absurd hq hJ1
              · simp
              · exact absurd hq hJ3
            let A0 : Finset S := A.filter (fun p ↦ p.1 ∈ Q 0)
            let A2 : Finset S := A.filter (fun p ↦ p.1 ∈ Q 2)
            have hcover : A ⊆ A0 ∪ A2 := by
              intro p hp
              have hne : ∃ q : Fin 4, p.1 ∈ Q q := by
                by_cases hux : 0 ≤ inner ℝ (p.1 - o) u
                · by_cases hvy : 0 ≤ inner ℝ (p.1 - o) v
                  · exact ⟨0, mem_closedQuadrant_zero.mpr ⟨hux, hvy⟩⟩
                  · exact ⟨3, mem_closedQuadrant_three.mpr ⟨hux, le_of_not_ge hvy⟩⟩
                · by_cases hvy : 0 ≤ inner ℝ (p.1 - o) v
                  · exact ⟨1, mem_closedQuadrant_one.mpr ⟨le_of_not_ge hux, hvy⟩⟩
                  · exact ⟨2, mem_closedQuadrant_two.mpr ⟨le_of_not_ge hux, le_of_not_ge hvy⟩⟩
              rcases hne with ⟨q, hq⟩
              have hqJ : q ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hp, hq⟩
              have hq02 := hsub02 hqJ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq02
              rcases hq02 with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hq⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hq⟩)
            have hA0_le : A0.card ≤ k := by
              have h1 : (A0.card : ℝ) ≤ (S.card : ℝ) / 4 := by
                have hsumA0 : (A0.card : ℝ) = ∑ p ∈ A0, w (p, 0) := by
                  calc (A0.card : ℝ) = ∑ _p ∈ A0, (1 : ℝ) := by simp
                    _ = ∑ p ∈ A0, w (p, 0) := by
                        refine Finset.sum_congr rfl fun p hp ↦ ?_
                        rw [← hw_row p, Fin.sum_univ_four]
                        have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
                        have hpQ0 : p.1 ∈ Q 0 := (Finset.mem_filter.mp hp).2
                        have hp1 : p.1 ∉ Q 1 := fun h ↦
                          hJ1 (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, p, hpA, h⟩)
                        have hp3 : p.1 ∉ Q 3 := fun h ↦
                          hJ3 (Finset.mem_filter.mpr ⟨Finset.mem_univ 3, p, hpA, h⟩)
                        have hp2 : p.1 ∉ Q 2 := fun h ↦
                          hp1 (mem_closedQuadrant_one.mpr
                            ⟨(mem_closedQuadrant_two.mp h).1, (mem_closedQuadrant_zero.mp hpQ0).2⟩)
                        rw [hw_supp p 1 hp1, hw_supp p 2 hp2, hw_supp p 3 hp3]; ring
                rw [hsumA0, ← hw_col 0]
                exact Finset.sum_le_univ_sum_of_nonneg fun p ↦ hw_nonneg p 0
              have h4 : (4 : ℝ) * (A0.card : ℝ) ≤ (S.card : ℝ) := by linarith
              have h4nat : 4 * A0.card ≤ S.card := by exact_mod_cast h4
              omega
            have hA2_le : A2.card ≤ k := by
              have h1 : (A2.card : ℝ) ≤ (S.card : ℝ) / 4 := by
                have hsumA2 : (A2.card : ℝ) = ∑ p ∈ A2, w (p, 2) := by
                  calc (A2.card : ℝ) = ∑ _p ∈ A2, (1 : ℝ) := by simp
                    _ = ∑ p ∈ A2, w (p, 2) := by
                        refine Finset.sum_congr rfl fun p hp ↦ ?_
                        rw [← hw_row p, Fin.sum_univ_four]
                        have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
                        have hpQ2 : p.1 ∈ Q 2 := (Finset.mem_filter.mp hp).2
                        have hp1 : p.1 ∉ Q 1 := fun h ↦
                          hJ1 (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, p, hpA, h⟩)
                        have hp3 : p.1 ∉ Q 3 := fun h ↦
                          hJ3 (Finset.mem_filter.mpr ⟨Finset.mem_univ 3, p, hpA, h⟩)
                        have hp0 : p.1 ∉ Q 0 := fun h ↦
                          hp1 (mem_closedQuadrant_one.mpr
                            ⟨(mem_closedQuadrant_two.mp hpQ2).1, (mem_closedQuadrant_zero.mp h).2⟩)
                        rw [hw_supp p 0 hp0, hw_supp p 1 hp1, hw_supp p 3 hp3]; ring
                rw [hsumA2, ← hw_col 2]
                exact Finset.sum_le_univ_sum_of_nonneg fun p ↦ hw_nonneg p 2
              have h4 : (4 : ℝ) * (A2.card : ℝ) ≤ (S.card : ℝ) := by linarith
              have h4nat : 4 * A2.card ≤ S.card := by exact_mod_cast h4
              omega
            have hsum_J : ∑ q ∈ J, cap q = J.card * k := by
              have hq_eq : ∀ q ∈ J, cap q = k := by
                intro q hq
                have := hsub02 hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> rfl
              rw [Finset.sum_congr rfl hq_eq, Finset.sum_const, smul_eq_mul]
            rw [hsum_J]
            have hA_le_sum : A.card ≤ A0.card + A2.card :=
              le_trans (Finset.card_le_card hcover) (Finset.card_union_le A0 A2)
            by_cases hA0_ne : A0.Nonempty
            · by_cases hA2_ne : A2.Nonempty
              · have h0J : (0 : Fin 4) ∈ J := by
                  rcases hA0_ne with ⟨p, hp⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ 0, p, (Finset.mem_filter.mp hp).1,
                      (Finset.mem_filter.mp hp).2⟩
                have h2J : (2 : Fin 4) ∈ J := by
                  rcases hA2_ne with ⟨p, hp⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ 2, p, (Finset.mem_filter.mp hp).1,
                      (Finset.mem_filter.mp hp).2⟩
                have hJ2 : 2 ≤ J.card := by
                  have : ({0, 2} : Finset (Fin 4)) ⊆ J := by
                    intro q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl <;> assumption
                  exact le_trans (by decide) (Finset.card_le_card this)
                nlinarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hA2_ne
                have h0J : (0 : Fin 4) ∈ J := by
                  rcases hA0_ne with ⟨p, hp⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ 0, p, (Finset.mem_filter.mp hp).1,
                      (Finset.mem_filter.mp hp).2⟩
                have hJ1' : 1 ≤ J.card := Finset.one_le_card.mpr ⟨0, h0J⟩
                rw [hA2_ne, Finset.card_empty] at hA_le_sum
                nlinarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hA0_ne
              by_cases hA2_ne : A2.Nonempty
              · have h2J : (2 : Fin 4) ∈ J := by
                  rcases hA2_ne with ⟨p, hp⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ 2, p, (Finset.mem_filter.mp hp).1,
                      (Finset.mem_filter.mp hp).2⟩
                have hJ1' : 1 ≤ J.card := Finset.one_le_card.mpr ⟨2, h2J⟩
                rw [hA0_ne, Finset.card_empty] at hA_le_sum
                nlinarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hA2_ne
                rw [hA0_ne, hA2_ne, Finset.card_empty] at hA_le_sum
                omega
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hcard_eq : Fintype.card S = Fintype.card (Σ q : Fin 4, Fin (cap q)) := by
      rw [Fintype.card_coe, Fintype.card_sigma, Fin.sum_univ_four]
      simp only [Fintype.card_fin, cap]
      rcases heven with ⟨m, hm⟩
      omega
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    let part : Fin 4 → Finset (EuclideanSpace ℝ (Fin 2)) := fun q ↦
      (Finset.univ.filter (fun p : S ↦ (f p).1 = q)).image Subtype.val
    have hpart_disj : ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → Disjoint (part q₁) (part q₂) := by
      intro q₁ q₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨p₂, hp₂, hpEq⟩
      have hp : p₁ = p₂ := Subtype.ext hpEq.symm
      subst hp
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (h1.symm.trans h2)
    have hpart_card : ∀ q : Fin 4, (part q).card = cap q := by
      intro q
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hbij1 : (Finset.univ.filter (fun p : S ↦ (f p).1 = q)).card =
          (Finset.univ.filter (fun x : Σ r : Fin 4, Fin (cap r) ↦ x.1 = q)).card := by
        refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro _ _ _ _ h; exact hf_inj h
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨p, hp⟩ := hf_bij.2 x
          exact ⟨p, by simp [hp, hx], hp⟩
      have hbij2 : (Finset.univ.filter (fun x : Σ r : Fin 4, Fin (cap r) ↦ x.1 = q)).card =
          (Finset.univ : Finset (Fin (cap q))).card := by
        symm
        refine Finset.card_bij (fun i _ ↦ (⟨q, i⟩ : Σ r : Fin 4, Fin (cap r))) ?_ ?_ ?_
        · intro _ _; simp
        · intro i₁ _ i₂ _ h
          have h' := eq_of_heq (Sigma.mk.inj h).2
          exact h'
        · intro x hx
          rcases x with ⟨r, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          subst hx
          exact ⟨j, Finset.mem_univ j, rfl⟩
      rw [hbij1, hbij2]
      simp
    have hpart_union : part 0 ∪ part 1 ∪ part 2 ∪ part 3 = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, part]
      constructor
      · rintro (((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) <;> exact p.2
      · intro hx
        let p : S := ⟨x, hx⟩
        generalize hq : (f p).1 = q
        fin_cases q
        · exact Or.inl (Or.inl (Or.inl ⟨p, hq, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨p, hq, rfl⟩))
        · exact Or.inl (Or.inr ⟨p, hq, rfl⟩)
        · exact Or.inr ⟨p, hq, rfl⟩
    have hpart_sub : ∀ q : Fin 4, (part q : Set _) ⊆ Q q := by
      intro q x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have hfq : (f p).1 = q := (Finset.mem_filter.mp hp).2
      have hmemQ : p.1 ∈ Q (f p).1 := (Finset.mem_filter.mp (hf_mem p)).2
      rwa [hfq] at hmemQ
    refine ⟨o, u, v, part 0, part 1, part 2, part 3,
      (isEquitableOrthogonalPartition_iff _ _ _ _ _ _ _ _).mpr
      ⟨rotU_norm θ, rotV_norm θ, rotU_inner_rotV θ,
      hpart_disj 0 1 (by decide), hpart_disj 0 2 (by decide), hpart_disj 0 3 (by decide),
      hpart_disj 1 2 (by decide), hpart_disj 1 3 (by decide), hpart_disj 2 3 (by decide),
      hpart_union,
      hpart_card 0, hpart_card 2, hpart_card 1, hpart_card 3,
      hpart_sub 0, hpart_sub 1, hpart_sub 2, hpart_sub 3⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨0, rotU 0, rotV 0, ∅, ∅, ∅, ∅,
      (isEquitableOrthogonalPartition_iff _ _ _ _ _ _ _ _).mpr
      ⟨rotU_norm 0, rotV_norm 0, rotU_inner_rotV 0,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩⟩

/-- Rigid-motion reduction (`main.tex:184`): for every finite planar point set `S` of even
cardinality, there is an affine isometry equivalence `φ` such that `S.image φ` admits a standard
axis-aligned equitable partition into `stdQuadrant 0..3`. -/
theorem exists_stdEquitablePartition_image (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (heven : Even S.card) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S₁ S₂ S₃ S₄ : Finset (EuclideanSpace ℝ (Fin 2))),
      IsStdEquitablePartition (S.image φ) S₁ S₂ S₃ S₄ := by
  classical
  obtain ⟨o, u, v, A₁, A₂, A₃, A₄, hpart⟩ := equitable_partition_lemma S heven
  rcases (isEquitableOrthogonalPartition_iff _ _ _ _ _ _ _ _).mp hpart with
    ⟨hu, hv, huv, h12, h13, h14, h23, h24, h34, hunion, hc1, hc3, hc2, hc4, hq1, hq2, hq3, hq4⟩
  let φ := frameAffineIsometryEquiv o u v hu hv huv
  refine ⟨φ, A₁.image φ, A₂.image φ, A₃.image φ, A₄.image φ,
    (isStdEquitablePartition_iff _ _ _ _ _).mpr ?_⟩
  have hinj := φ.injective
  have hdisj : ∀ {X Y : Finset (EuclideanSpace ℝ (Fin 2))},
      Disjoint X Y → Disjoint (X.image φ) (Y.image φ) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro z hzX hzY
    rcases Finset.mem_image.mp hzX with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hzY with ⟨y, hy, hyx⟩
    have hEq : y = x := hinj hyx
    exact Finset.disjoint_left.mp hXY hx (hEq ▸ hy)
  have hcardS : (S.image φ).card = S.card := Finset.card_image_of_injective S hinj
  refine ⟨hdisj h12, hdisj h13, hdisj h14, hdisj h23, hdisj h24, hdisj h34,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.image_union, ← Finset.image_union, ← Finset.image_union, hunion]
  · rw [Finset.card_image_of_injective _ hinj, hcardS, hc1]
  · rw [Finset.card_image_of_injective _ hinj, hcardS, hc3]
  · rw [Finset.card_image_of_injective _ hinj, hcardS, hc2]
  · rw [Finset.card_image_of_injective _ hinj, hcardS, hc4]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 0 (hq1 hp)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 1 (hq2 hp)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 2 (hq3 hp)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact frameAffineIsometryEquiv_mem_stdQuadrant o u v hu hv huv 3 (hq4 hp)

end Papers.arxiv_2112_00064
