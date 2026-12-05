module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Değirmen, "Some Fixed-Circle Results
   in C-Algebra Valued Metric Spaces", arXiv:2104.03070 (v1), https://arxiv.org/abs/2104.03070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CStarMetricExt
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Uniqueness of Fixed Circles in $C^*$-Algebra Valued Metric Spaces

This module formalizes Section 2.2 ("The uniqueness of fixed circles") of Nilay Değirmen,
*Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces* (`arXiv:2104.03070v1`),
comprising Proposition 1, Theorems 9, 10, and 11, Remark 5, and sharp counterexamples showing
the necessity of circle nonemptiness and maximality for set-equality uniqueness.

## Main declarations

- `Papers.arxiv_2104_03070.piecewiseCircleMap`: piecewise self-mapping fixing a union of circles
  $\bigcup_{i \in s} C_{c_i, r_i}^{C^*}$ and sending all points outside to $\alpha$.
- `Papers.arxiv_2104_03070.exists_piecewise_mapping_fixing_family`,
  `Papers.arxiv_2104_03070.exists_mapping_fixing_family`: Proposition 1 (existence of a
  self-mapping fixing any family of circles).
- `Papers.arxiv_2104_03070.unique_fixedCircle_subset_of_banach`,
  `Papers.arxiv_2104_03070.unique_fixedCircle_eq_of_banach`: Theorem 9 (uniqueness via Banach
  contraction condition `(2.9)`).
- `Papers.arxiv_2104_03070.unique_fixedCircle_subset_of_chatterjea`,
  `Papers.arxiv_2104_03070.unique_fixedCircle_eq_of_chatterjea`: Theorem 10 (uniqueness via
  Chatterjea contraction condition `(2.10)`).
- `Papers.arxiv_2104_03070.unique_fixedCircle_subset_of_ciric`,
  `Papers.arxiv_2104_03070.unique_fixedCircle_eq_of_ciric`: Theorem 11 (uniqueness via Ćirić
  quasi-contraction condition `(2.11)`).
- Remark 5 cross-combinations (6 pairs of `_subset` and `_eq` uniqueness theorems).
- `Papers.arxiv_2104_03070.counterexample_nonempty_required_for_uniqueness`,
  `Papers.arxiv_2104_03070.counterexample_maximality_required_for_eq_uniqueness`: sharp
  counterexamples demonstrating why nonemptiness and maximality are required for set equality.

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_03070

open CStarMetric

universe u v

section Proposition1

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarValuedMetricSpace X A)

/-- The piecewise self-mapping $T : X \to X$ defined in the proof of Proposition 1 by
$Tx = x$ for $x \in \bigcup_{i \in s} C_{c_i, r_i}^{C^*}$ and $Tx = \alpha$ otherwise. -/
@[expose] noncomputable def piecewiseCircleMap {ι : Type*} (s : Set ι) (c : ι → X) (r : ι → A)
    (α : X) (x : X) : X :=
  @ite _ (∃ i ∈ s, x ∈ d.circle (c i) (r i)) (Classical.propDecidable _) x α

/-- Definition unfolding of `piecewiseCircleMap`. -/
theorem piecewiseCircleMap_def {ι : Type*} (s : Set ι) (c : ι → X) (r : ι → A) (α : X) :
    piecewiseCircleMap d s c r α =
      fun x ↦ @ite _ (∃ i ∈ s, x ∈ d.circle (c i) (r i)) (Classical.propDecidable _) x α := rfl

/-- Evaluation of `piecewiseCircleMap` on a point belonging to one of the given circles. -/
theorem piecewiseCircleMap_apply_of_mem {ι : Type*} {s : Set ι} {c : ι → X} {r : ι → A}
    {α x : X} {i : ι} (hi : i ∈ s) (hx : x ∈ d.circle (c i) (r i)) :
    piecewiseCircleMap d s c r α x = x := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨i, hi, hx⟩)

/-- Evaluation of `piecewiseCircleMap` on a point outside the union of the given circles. -/
theorem piecewiseCircleMap_apply_of_not_mem {ι : Type*} {s : Set ι} {c : ι → X} {r : ι → A}
    {α x : X} (hx : ¬∃ i ∈ s, x ∈ d.circle (c i) (r i)) :
    piecewiseCircleMap d s c r α x = α := by
  classical
  exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx hmem)

/-- Proposition 1 (piecewise construction): for any indexed family of circles
$\{C_{c_i, r_i}^{C^*}\}_{i \in s}$ and any $\alpha \in X$ outside every $C_{c_i, r_i}^{C^*}$
($i \in s$), the piecewise mapping $T = \mathrm{piecewiseCircleMap}(d, s, c, r, \alpha)$
fixes every point in $\bigcup_{i \in s} C_{c_i, r_i}^{C^*}$, sends all other points to
$\alpha$, satisfies Caristi's fixed-circle conditions `(2.2)` and `(2.3)` for every $i \in s$,
maps $\alpha$ outside every $C_{c_i, r_i}^{C^*}$ ($i \in s$), and fixes every circle
$C_{c_i, r_i}^{C^*}$ ($i \in s$). -/
theorem exists_piecewise_mapping_fixing_family {ι : Type*} (s : Set ι) (c : ι → X) (r : ι → A)
    (α : X) (hα : ∀ i ∈ s, d.dist α (c i) ≠ r i) :
    ∃ T : X → X,
      (∀ x, (∃ i ∈ s, x ∈ d.circle (c i) (r i)) → T x = x) ∧
      (∀ x, (¬∃ i ∈ s, x ∈ d.circle (c i) (r i)) → T x = α) ∧
      (∀ i ∈ s, ∀ x ∈ d.circle (c i) (r i),
        d.dist x (T x) ≤ d.dist x (c i) - d.dist (T x) (c i)) ∧
      (∀ i ∈ s, ∀ x ∈ d.circle (c i) (r i), r i ≤ d.dist (T x) (c i)) ∧
      (∀ i ∈ s, T α ∉ d.circle (c i) (r i)) ∧
      (∀ i ∈ s, IsFixedCircle d T (c i) (r i)) := by
  refine ⟨piecewiseCircleMap d s c r α, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi, hx⟩
    exact piecewiseCircleMap_apply_of_mem d hi hx
  · intro x hx
    exact piecewiseCircleMap_apply_of_not_mem d hx
  · intro i hi x hx
    rw [piecewiseCircleMap_apply_of_mem d hi hx, d.dist_self, sub_self]
  · intro i hi x hx
    rw [piecewiseCircleMap_apply_of_mem d hi hx]
    exact (d.mem_circle_iff.mp hx).ge
  · have hα_not : ¬∃ j ∈ s, α ∈ d.circle (c j) (r j) := by
      rintro ⟨j, hj, hmem⟩
      exact hα j hj (d.mem_circle_iff.mp hmem)
    intro i hi
    rw [piecewiseCircleMap_apply_of_not_mem d hα_not, d.mem_circle_iff]
    exact hα i hi
  · intro i hi x hx
    exact piecewiseCircleMap_apply_of_mem d hi hx

/-- Proposition 1: given any family of circles $\{C_{c_i, r_i}^{C^*}\}_{i \in \iota}$ in a
$C^*$-algebra valued metric space $(X, \mathcal{A}, d)$, there exists at least one self-mapping
$T : X \to X$ fixing every circle $C_{c_i, r_i}^{C^*}$. -/
theorem exists_mapping_fixing_family {ι : Type*} (c : ι → X) (r : ι → A) :
    ∃ T : X → X, ∀ i : ι, IsFixedCircle d T (c i) (r i) :=
  ⟨id, fun i ↦ isFixedCircle_id d (c i) (r i)⟩

end Proposition1

section PrivateHelpers

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {d : CStarValuedMetricSpace X A} {T : X → X} {x₀ x₁ : X} {r δ : A}

/-- Private Caristi fixed-circle existence helper (Theorem 5): conditions `(2.2)` and `(2.3)`
imply that $C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
private theorem isFixedCircle_of_caristi
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀) :
    IsFixedCircle d T x₀ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := d.mem_circle_iff.mp hx
  have hle : d.dist x (T x) ≤ 0 := by
    calc
      d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀ := h22 x hx
      _ = r - d.dist (T x) x₀ := by rw [hx₀]
      _ ≤ 0 := sub_nonpos.mpr (h23 x hx)
  have hzero : d.dist x (T x) = 0 := le_antisymm hle (d.dist_nonneg x (T x))
  exact (d.eq_of_dist_eq_zero hzero).symm

/-- Private exterior fixed-circle existence helper (Theorem 6): conditions `(2.4)` and `(2.5)`
imply that $C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
private theorem isFixedCircle_of_exterior
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r) :
    IsFixedCircle d T x₀ r := by
  intro x hx
  have hx₀ : d.dist x x₀ = r := d.mem_circle_iff.mp hx
  have hle : d.dist x (T x) ≤ 0 := by
    calc
      d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r := h24 x hx
      _ = r + d.dist (T x) x₀ - (r + r) := by rw [hx₀, two_mul]
      _ = d.dist (T x) x₀ - r := by abel
      _ ≤ 0 := sub_nonpos.mpr (h25 x hx)
  have hzero : d.dist x (T x) = 0 := le_antisymm hle (d.dist_nonneg x (T x))
  exact (d.eq_of_dist_eq_zero hzero).symm

/-- Private Caristi-contraction fixed-circle existence helper (Theorem 7): conditions `(2.6)`
and `(2.7)` imply that $C_{x_0, r}^{C^*}$ is a fixed circle of $T$. -/
private theorem isFixedCircle_of_caristiContraction
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ a : A, ‖a‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star a * d.dist x (T x) * a + d.dist (T x) x₀) :
    IsFixedCircle d T x₀ r := by
  obtain ⟨a, ha, h27a⟩ := h27
  intro x hx
  have hx₀ : d.dist x x₀ = r := d.mem_circle_iff.mp hx
  have hle : d.dist x (T x) ≤ star a * d.dist x (T x) * a := by
    calc
      d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀ := h26 x hx
      _ = r - d.dist (T x) x₀ := by rw [hx₀]
      _ ≤ (star a * d.dist x (T x) * a + d.dist (T x) x₀) - d.dist (T x) x₀ :=
        sub_le_sub_right (h27a x hx) _
      _ = star a * d.dist x (T x) * a := add_sub_cancel_right _ _
  have hnorm : ‖d.dist x (T x)‖ ≤ ‖a‖ ^ 2 * ‖d.dist x (T x)‖ := by
    calc
      ‖d.dist x (T x)‖ ≤ ‖star a * d.dist x (T x) * a‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg x (T x))
      _ ≤ ‖star a * d.dist x (T x)‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ (‖star a‖ * ‖d.dist x (T x)‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg a)
      _ = ‖a‖ ^ 2 * ‖d.dist x (T x)‖ := by rw [norm_star]; ring
  have hsq : ‖a‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg a]
  have hnorm_zero : ‖d.dist x (T x)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖d.dist x (T x)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  have hzero : d.dist x (T x) = 0 := norm_eq_zero.mp hnorm_zero
  exact (d.eq_of_dist_eq_zero hzero).symm

/-- Private uniqueness core under the Banach contraction condition `(2.9)`: any fixed circle of
$T$ is contained in a nonempty fixed circle $C_{x_0, r}^{C^*}$ satisfying `(2.9)`. -/
private theorem fixedCircle_subset_of_banach_core
    (hfix₀ : IsFixedCircle d T x₀ r) (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ a : A, ‖a‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star a * d.dist x y * a)
    (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r := by
  obtain ⟨c, hc, h29c⟩ := h29
  obtain ⟨a, ha⟩ := hne
  intro b hb
  by_contra hb_not
  have hTa : T a = a := hfix₀ a ha
  have hTb : T b = b := hfix₁ b hb
  have hle : d.dist a b ≤ star c * d.dist a b * c := by
    simpa [hTa, hTb] using h29c a ha b hb_not
  have hnorm : ‖d.dist a b‖ ≤ ‖c‖ ^ 2 * ‖d.dist a b‖ := by
    calc
      ‖d.dist a b‖ ≤ ‖star c * d.dist a b * c‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg a b)
      _ ≤ ‖star c * d.dist a b‖ * ‖c‖ := norm_mul_le _ _
      _ ≤ (‖star c‖ * ‖d.dist a b‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg c)
      _ = ‖c‖ ^ 2 * ‖d.dist a b‖ := by rw [norm_star]; ring
  have hsq : ‖c‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg c]
  have hnorm_zero : ‖d.dist a b‖ = 0 := by
    by_contra hne_norm
    have hpos : 0 < ‖d.dist a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
    nlinarith
  have hab : a = b := d.eq_of_dist_eq_zero (norm_eq_zero.mp hnorm_zero)
  exact hb_not (hab ▸ ha)

/-- Private uniqueness core under the Chatterjea contraction condition `(2.10)`: any fixed circle
of $T$ is contained in a nonempty fixed circle $C_{x_0, r}^{C^*}$ satisfying `(2.10)`. -/
private theorem fixedCircle_subset_of_chatterjea_core
    (hfix₀ : IsFixedCircle d T x₀ r) (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r := by
  obtain ⟨c, hc_nonneg, hc_comm, hc, h210c⟩ := h210
  obtain ⟨a, ha⟩ := hne
  intro b hb
  by_contra hb_not
  have hTa : T a = a := hfix₀ a ha
  have hTb : T b = b := hfix₁ b hb
  have hc_sa : IsSelfAdjoint c := hc_nonneg.isSelfAdjoint
  have hrhs_sa : IsSelfAdjoint (c * (d.dist (T a) b + d.dist (T b) a)) := by
    rw [IsSelfAdjoint, star_mul, hc_sa.star_eq,
      ((d.isSelfAdjoint_dist _ _).add (d.isSelfAdjoint_dist _ _)).star_eq, hc_comm]
  have hle : d.dist a b ≤ c * (d.dist a b + d.dist b a) := by
    have hraw := h210c a ha b hb_not
    rw [hTa, hTb] at hraw
    exact hraw
  have hsymm_add : d.dist a b + d.dist b a = (2 : ℝ) • d.dist a b := by
    rw [d.dist_symm b a, two_smul]
  have hnorm : ‖d.dist a b‖ ≤ (2 * ‖c‖) * ‖d.dist a b‖ := by
    calc
      ‖d.dist a b‖ ≤ ‖c * (d.dist a b + d.dist b a)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg a b)
      _ ≤ ‖c‖ * ‖d.dist a b + d.dist b a‖ := norm_mul_le _ _
      _ = ‖c‖ * ‖(2 : ℝ) • d.dist a b‖ := by rw [hsymm_add]
      _ = ‖c‖ * (2 * ‖d.dist a b‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = (2 * ‖c‖) * ‖d.dist a b‖ := by ring
  have htwoc : 2 * ‖c‖ < 1 := by linarith
  have hnorm_zero : ‖d.dist a b‖ = 0 := by
    by_contra hne_norm
    have hpos : 0 < ‖d.dist a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
    nlinarith
  have hab : a = b := d.eq_of_dist_eq_zero (norm_eq_zero.mp hnorm_zero)
  exact hb_not (hab ▸ ha)

/-- Private uniqueness core under the Ćirić quasi-contraction condition `(2.11)`: any fixed circle
of $T$ is contained in a nonempty fixed circle $C_{x_0, r}^{C^*}$ satisfying `(2.11)`. -/
private theorem fixedCircle_subset_of_ciric_core
    (hfix₀ : IsFixedCircle d T x₀ r) (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r := by
  obtain ⟨c, hc, h211c⟩ := h211
  obtain ⟨a, ha⟩ := hne
  intro b hb
  by_contra hb_not
  have hTa : T a = a := hfix₀ a ha
  have hTb : T b = b := hfix₁ b hb
  obtain ⟨u, hu, hle⟩ := h211c a ha b hb_not
  rw [hTa, hTb] at hu hle
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, d.dist_self] at hu
  have hab_zero : d.dist a b = 0 := by
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · have hnorm : ‖d.dist a b‖ ≤ ‖c‖ ^ 2 * ‖d.dist a b‖ := by
        calc
          ‖d.dist a b‖ ≤ ‖star c * d.dist a b * c‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg a b)
          _ ≤ ‖star c * d.dist a b‖ * ‖c‖ := norm_mul_le _ _
          _ ≤ (‖star c‖ * ‖d.dist a b‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg c)
          _ = ‖c‖ ^ 2 * ‖d.dist a b‖ := by rw [norm_star]; ring
      have hsq : ‖c‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg c]
      have hnorm_zero : ‖d.dist a b‖ = 0 := by
        by_contra hne_norm
        have hpos : 0 < ‖d.dist a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
        nlinarith
      exact norm_eq_zero.mp hnorm_zero
    · simp only [mul_zero, zero_mul] at hle
      exact le_antisymm hle (d.dist_nonneg a b)
    · simp only [mul_zero, zero_mul] at hle
      exact le_antisymm hle (d.dist_nonneg a b)
    · have hnorm : ‖d.dist a b‖ ≤ ‖c‖ ^ 2 * ‖d.dist a b‖ := by
        calc
          ‖d.dist a b‖ ≤ ‖star c * d.dist a b * c‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg a b)
          _ ≤ ‖star c * d.dist a b‖ * ‖c‖ := norm_mul_le _ _
          _ ≤ (‖star c‖ * ‖d.dist a b‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg c)
          _ = ‖c‖ ^ 2 * ‖d.dist a b‖ := by rw [norm_star]; ring
      have hsq : ‖c‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg c]
      have hnorm_zero : ‖d.dist a b‖ = 0 := by
        by_contra hne_norm
        have hpos : 0 < ‖d.dist a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
        nlinarith
      exact norm_eq_zero.mp hnorm_zero
    · rw [d.dist_symm b a] at hle
      have hnorm : ‖d.dist a b‖ ≤ ‖c‖ ^ 2 * ‖d.dist a b‖ := by
        calc
          ‖d.dist a b‖ ≤ ‖star c * d.dist a b * c‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (d.dist_nonneg a b)
          _ ≤ ‖star c * d.dist a b‖ * ‖c‖ := norm_mul_le _ _
          _ ≤ (‖star c‖ * ‖d.dist a b‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg c)
          _ = ‖c‖ ^ 2 * ‖d.dist a b‖ := by rw [norm_star]; ring
      have hsq : ‖c‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg c]
      have hnorm_zero : ‖d.dist a b‖ = 0 := by
        by_contra hne_norm
        have hpos : 0 < ‖d.dist a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_norm)
        nlinarith
      exact norm_eq_zero.mp hnorm_zero
  exact hb_not ((d.eq_of_dist_eq_zero hab_zero) ▸ ha)

end PrivateHelpers

section Theorems9To11

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)

/-- Theorem 9 (subset form): if $C_{x_0, r}^{C^*}$ is nonempty and $T$ satisfies Caristi's
fixed-circle conditions `(2.2)` and `(2.3)` on $C_{x_0, r}^{C^*}$ together with the Banach
contraction condition `(2.9)` across $C_{x_0, r}^{C^*} \times (X \setminus C_{x_0, r}^{C^*})$,
then every fixed circle $C_{x_1, \delta}^{C^*}$ of $T$ satisfies
$C_{x_1, \delta}^{C^*} \subseteq C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_subset_of_banach
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_banach_core (isFixedCircle_of_caristi h22 h23) hne h29 hfix₁

/-- Theorem 9 (equality form): under the hypotheses of `unique_fixedCircle_subset_of_banach`,
any fixed circle $C_{x_1, \delta}^{C^*}$ containing $C_{x_0, r}^{C^*}$ equals
$C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_eq_of_banach
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm (unique_fixedCircle_subset_of_banach d T x₀ r h22 h23 hne h29 hfix₁) hsup

/-- Theorem 10 (subset form): if $C_{x_0, r}^{C^*}$ is nonempty and $T$ satisfies conditions
`(2.4)` and `(2.5)` on $C_{x_0, r}^{C^*}$ together with the Chatterjea contraction condition
`(2.10)` across $C_{x_0, r}^{C^*} \times (X \setminus C_{x_0, r}^{C^*})$ for some
$A \in \mathbb{A}_+'$ with $\|A\| < 1/2$, then every fixed circle $C_{x_1, \delta}^{C^*}$ of $T$
satisfies $C_{x_1, \delta}^{C^*} \subseteq C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_subset_of_chatterjea
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_chatterjea_core (isFixedCircle_of_exterior h24 h25) hne h210 hfix₁

/-- Theorem 10 (equality form): under the hypotheses of
`unique_fixedCircle_subset_of_chatterjea`, any fixed circle $C_{x_1, \delta}^{C^*}$ containing
$C_{x_0, r}^{C^*}$ equals $C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_eq_of_chatterjea
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm (unique_fixedCircle_subset_of_chatterjea d T x₀ r h24 h25 hne h210 hfix₁) hsup

/-- Theorem 11 (subset form): if $C_{x_0, r}^{C^*}$ is nonempty and $T$ satisfies conditions
`(2.6)` and `(2.7)` on $C_{x_0, r}^{C^*}$ together with the Ćirić quasi-contraction condition
`(2.11)` across $C_{x_0, r}^{C^*} \times (X \setminus C_{x_0, r}^{C^*})$ for some $A \in \mathbb{A}$
with $\|A\| < 1$, then every fixed circle $C_{x_1, \delta}^{C^*}$ of $T$ satisfies
$C_{x_1, \delta}^{C^*} \subseteq C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_subset_of_ciric
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_ciric_core (isFixedCircle_of_caristiContraction h26 h27) hne h211 hfix₁

/-- Theorem 11 (equality form): under the hypotheses of `unique_fixedCircle_subset_of_ciric`,
any fixed circle $C_{x_1, \delta}^{C^*}$ containing $C_{x_0, r}^{C^*}$ equals
$C_{x_0, r}^{C^*}$. -/
theorem unique_fixedCircle_eq_of_ciric
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm (unique_fixedCircle_subset_of_ciric d T x₀ r h26 h27 hne h211 hfix₁) hsup

end Theorems9To11

section Remark5

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A)

/-- Remark 5(1), first variant (subset form): Theorem 5 conditions `(2.2)` and `(2.3)` paired
with the Chatterjea uniqueness condition `(2.10)`. -/
theorem unique_fixedCircle_subset_of_caristi_chatterjea
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_chatterjea_core (isFixedCircle_of_caristi h22 h23) hne h210 hfix₁

/-- Remark 5(1), first variant (equality form): Theorem 5 conditions `(2.2)` and `(2.3)` paired
with the Chatterjea uniqueness condition `(2.10)`. -/
theorem unique_fixedCircle_eq_of_caristi_chatterjea
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_caristi_chatterjea d T x₀ r h22 h23 hne h210 hfix₁) hsup

/-- Remark 5(1), second variant (subset form): Theorem 5 conditions `(2.2)` and `(2.3)` paired
with the Ćirić uniqueness condition `(2.11)`. -/
theorem unique_fixedCircle_subset_of_caristi_ciric
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_ciric_core (isFixedCircle_of_caristi h22 h23) hne h211 hfix₁

/-- Remark 5(1), second variant (equality form): Theorem 5 conditions `(2.2)` and `(2.3)` paired
with the Ćirić uniqueness condition `(2.11)`. -/
theorem unique_fixedCircle_eq_of_caristi_ciric
    (h22 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h23 : ∀ x ∈ d.circle x₀ r, r ≤ d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_caristi_ciric d T x₀ r h22 h23 hne h211 hfix₁) hsup

/-- Remark 5(2), first variant (subset form): Theorem 6 conditions `(2.4)` and `(2.5)` paired
with the Banach uniqueness condition `(2.9)`. -/
theorem unique_fixedCircle_subset_of_exterior_banach
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_banach_core (isFixedCircle_of_exterior h24 h25) hne h29 hfix₁

/-- Remark 5(2), first variant (equality form): Theorem 6 conditions `(2.4)` and `(2.5)` paired
with the Banach uniqueness condition `(2.9)`. -/
theorem unique_fixedCircle_eq_of_exterior_banach
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_exterior_banach d T x₀ r h24 h25 hne h29 hfix₁) hsup

/-- Remark 5(2), second variant (subset form): Theorem 6 conditions `(2.4)` and `(2.5)` paired
with the Ćirić uniqueness condition `(2.11)`. -/
theorem unique_fixedCircle_subset_of_exterior_ciric
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_ciric_core (isFixedCircle_of_exterior h24 h25) hne h211 hfix₁

/-- Remark 5(2), second variant (equality form): Theorem 6 conditions `(2.4)` and `(2.5)` paired
with the Ćirić uniqueness condition `(2.11)`. -/
theorem unique_fixedCircle_eq_of_exterior_ciric
    (h24 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ + d.dist (T x) x₀ - 2 * r)
    (h25 : ∀ x ∈ d.circle x₀ r, d.dist (T x) x₀ ≤ r)
    (hne : (d.circle x₀ r).Nonempty)
    (h211 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        ∃ u ∈ ({d.dist x y, d.dist x (T x), d.dist y (T y),
          d.dist x (T y), d.dist y (T x)} : Set A),
          d.dist (T x) (T y) ≤ star c * u * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_exterior_ciric d T x₀ r h24 h25 hne h211 hfix₁) hsup

/-- Remark 5(3), first variant (subset form): Theorem 7 conditions `(2.6)` and `(2.7)` paired
with the Banach uniqueness condition `(2.9)`. -/
theorem unique_fixedCircle_subset_of_caristiContraction_banach
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_banach_core (isFixedCircle_of_caristiContraction h26 h27) hne h29 hfix₁

/-- Remark 5(3), first variant (equality form): Theorem 7 conditions `(2.6)` and `(2.7)` paired
with the Banach uniqueness condition `(2.9)`. -/
theorem unique_fixedCircle_eq_of_caristiContraction_banach
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h29 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r, d.dist (T x) (T y) ≤ star c * d.dist x y * c)
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_caristiContraction_banach d T x₀ r h26 h27 hne h29 hfix₁) hsup

/-- Remark 5(3), second variant (subset form): Theorem 7 conditions `(2.6)` and `(2.7)` paired
with the Chatterjea uniqueness condition `(2.10)`. -/
theorem unique_fixedCircle_subset_of_caristiContraction_chatterjea
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) :
    d.circle x₁ δ ⊆ d.circle x₀ r :=
  fixedCircle_subset_of_chatterjea_core (isFixedCircle_of_caristiContraction h26 h27) hne h210 hfix₁

/-- Remark 5(3), second variant (equality form): Theorem 7 conditions `(2.6)` and `(2.7)` paired
with the Chatterjea uniqueness condition `(2.10)`. -/
theorem unique_fixedCircle_eq_of_caristiContraction_chatterjea
    (h26 : ∀ x ∈ d.circle x₀ r, d.dist x (T x) ≤ d.dist x x₀ - d.dist (T x) x₀)
    (h27 : ∃ c : A, ‖c‖ < 1 ∧
      ∀ x ∈ d.circle x₀ r, r ≤ star c * d.dist x (T x) * c + d.dist (T x) x₀)
    (hne : (d.circle x₀ r).Nonempty)
    (h210 : ∃ c : A, 0 ≤ c ∧ (∀ b : A, c * b = b * c) ∧ ‖c‖ < 1 / 2 ∧
      ∀ x ∈ d.circle x₀ r, ∀ y ∉ d.circle x₀ r,
        d.dist (T x) (T y) ≤ c * (d.dist (T x) y + d.dist (T y) x))
    {x₁ : X} {δ : A} (hfix₁ : IsFixedCircle d T x₁ δ) (hsup : d.circle x₀ r ⊆ d.circle x₁ δ) :
    d.circle x₁ δ = d.circle x₀ r :=
  Set.Subset.antisymm
    (unique_fixedCircle_subset_of_caristiContraction_chatterjea d T x₀ r h26 h27 hne h210 hfix₁)
    hsup

end Remark5

section Counterexamples

/-- Counterexample showing that nonemptiness of $C_{x_0, r}^{C^*}$ cannot be omitted from
Theorems 9–11: on $(X, \mathbb{C}, d)$ with the discrete metric on $X = \mathrm{Fin}\, 2$,
$C_{0, 2}^{C^*} = \emptyset$ vacuously satisfies `(2.2)`, `(2.3)`, and `(2.9)` for
$T = \mathrm{id}_X$, yet $C_{0, 0}^{C^*} = \{0\}$ is a fixed circle of $T$ not contained in
$C_{0, 2}^{C^*}$. -/
theorem counterexample_nonempty_required_for_uniqueness :
    ∃ (_ : PartialOrder ℂ) (_ : StarOrderedRing ℂ),
      let d := discreteMetric (Fin 2) (1 : ℂ) zero_le_one one_ne_zero
      let T : Fin 2 → Fin 2 := id
      (∀ x ∈ d.circle 0 2, d.dist x (T x) ≤ d.dist x 0 - d.dist (T x) 0) ∧
      (∀ x ∈ d.circle 0 2, (2 : ℂ) ≤ d.dist (T x) 0) ∧
      (∃ c : ℂ, ‖c‖ < 1 ∧
        ∀ x ∈ d.circle 0 2, ∀ y ∉ d.circle 0 2,
          d.dist (T x) (T y) ≤ star c * d.dist x y * c) ∧
      IsFixedCircle d T 0 0 ∧
      ¬ (d.circle 0 0 ⊆ d.circle 0 2) := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  refine ⟨inferInstance, inferInstance, ?_⟩
  dsimp only
  set d := discreteMetric (Fin 2) (1 : ℂ) zero_le_one one_ne_zero
  have hemp : d.circle 0 2 = ∅ := by
    ext x
    fin_cases x <;> simp [d, discreteMetric_dist]
  refine ⟨?_, ?_, ?_, isFixedCircle_id d 0 0, ?_⟩
  · intro x hx
    rw [hemp] at hx
    exact False.elim hx
  · intro x hx
    rw [hemp] at hx
    exact False.elim hx
  · refine ⟨0, by norm_num, fun x hx ↦ ?_⟩
    rw [hemp] at hx
    exact False.elim hx
  · intro hsub
    have hmem : (0 : Fin 2) ∈ d.circle 0 2 := hsub (by simp [d])
    rw [hemp] at hmem
    exact hmem

/-- Every nonnegative real number embeds as a positive element of $\mathbb{C}$ in the spectral
order. -/
private lemma complex_ofReal_spectral_nonneg (r : ℝ) (hr : 0 ≤ r) :
    let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
    (0 : ℂ) ≤ (r : ℂ) := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  have hsq : (r : ℂ) = star ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (Real.mul_self_sqrt hr).symm
  rw [hsq]
  exact star_mul_self_nonneg _

/-- Helper $C^*$-valued metric on $\mathrm{Fin}\, 3$ with $d(0, 1) = d(0, 2) = 1$ and
$d(1, 2) = 1/4$, used in `counterexample_maximality_required_for_eq_uniqueness`. -/
private noncomputable def threePointMetric :
    let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
    let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
    CStarValuedMetricSpace (Fin 3) ℂ := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  have hq : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
    simpa using complex_ofReal_spectral_nonneg (1 / 4) (by norm_num)
  have hh : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    simpa using complex_ofReal_spectral_nonneg (1 / 2) (by norm_num)
  have h74 : (1 / 4 : ℂ) ≤ (2 : ℂ) := by
    rw [← sub_nonneg]
    have hsub : (2 : ℂ) - (1 / 4 : ℂ) = ((7 / 4 : ℝ) : ℂ) := by norm_num
    rw [hsub]
    exact complex_ofReal_spectral_nonneg (7 / 4) (by norm_num)
  refine
    { dist := fun x y ↦ if x = y then 0 else if x = 0 ∨ y = 0 then 1 else (1 / 4 : ℂ)
      dist_nonneg := fun x y ↦ ?_
      dist_self := fun x ↦ by simp
      eq_of_dist_eq_zero := fun {x y} h ↦ ?_
      dist_symm := fun x y ↦ ?_
      dist_triangle := fun x y z ↦ ?_ }
  · fin_cases x <;> fin_cases y <;> simp <;> norm_num [hq]
  · fin_cases x <;> fin_cases y <;> simp at h ⊢
  · fin_cases x <;> fin_cases y <;> simp
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp <;> norm_num [hq, hh, h74]

/-- Counterexample showing that maximality ($C_{x_0, r}^{C^*} \subseteq C_{x_1, \delta}^{C^*}$)
cannot be omitted from the set-equality form of Theorems 9–11 even when $C_{x_0, r}^{C^*}$ is
nonempty: on $(\mathrm{Fin}\, 3, \mathbb{C}, d)$ with $d(0, 1) = d(0, 2) = 1$ and $d(1, 2) = 1/4$,
the mapping $T(0) = 1, T(1) = 1, T(2) = 2$ satisfies `(2.2)`, `(2.3)`, and `(2.9)` (with
$A = 1/2$) on the nonempty circle $C_{0, 1}^{C^*} = \{1, 2\}$, yet $C_{1, 0}^{C^*} = \{1\}$ is a
proper fixed sub-circle of $T$. -/
theorem counterexample_maximality_required_for_eq_uniqueness :
    ∃ (_ : PartialOrder ℂ) (_ : StarOrderedRing ℂ) (d : CStarValuedMetricSpace (Fin 3) ℂ),
      let T : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 1 else x
      (d.circle 0 1).Nonempty ∧
      (∀ x ∈ d.circle 0 1, d.dist x (T x) ≤ d.dist x 0 - d.dist (T x) 0) ∧
      (∀ x ∈ d.circle 0 1, (1 : ℂ) ≤ d.dist (T x) 0) ∧
      (∃ c : ℂ, ‖c‖ < 1 ∧
        ∀ x ∈ d.circle 0 1, ∀ y ∉ d.circle 0 1,
          d.dist (T x) (T y) ≤ star c * d.dist x y * c) ∧
      IsFixedCircle d T 1 0 ∧
      d.circle 1 0 ≠ d.circle 0 1 := by
  let _ : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  let _ : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  have hq : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
    simpa using complex_ofReal_spectral_nonneg (1 / 4) (by norm_num)
  refine ⟨inferInstance, inferInstance, threePointMetric, ?_⟩
  dsimp only
  have h1 : (1 : Fin 3) ∈ threePointMetric.circle 0 1 := by
    simp [threePointMetric]
  have h2 : (2 : Fin 3) ∈ threePointMetric.circle 0 1 := by
    simp [threePointMetric]
  refine ⟨⟨1, h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    fin_cases x <;> simp [threePointMetric] at hx ⊢
  · intro x hx
    fin_cases x <;> simp [threePointMetric] at hx ⊢
  · refine ⟨(1 / 2 : ℂ), by norm_num, fun x hx y hy ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> simp [threePointMetric] at hx hy ⊢ <;> norm_num [hq]
  · intro x hx
    simp only [CStarValuedMetricSpace.mem_circle_iff, CStarValuedMetricSpace.dist_eq_zero] at hx
    subst hx
    simp
  · intro heq
    have hmem : (2 : Fin 3) ∈ threePointMetric.circle 1 0 := heq ▸ h2
    simp [threePointMetric] at hmem

end Counterexamples

end Papers.arxiv_2104_03070
