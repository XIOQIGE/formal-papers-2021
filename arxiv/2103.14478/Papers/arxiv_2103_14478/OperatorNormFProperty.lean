module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478,
   https://arxiv.org/abs/2103.14478. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14478.IteratedWeights

import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Separation.Hausdorff

/-!
# Faithfulness, Dense Operator-Norm Extension, F-Property, and Theorem 2.5

This module formalizes faithfulness of $\ell^1(S, \omega)$ under right cancellation, Lemma 2.3,
Definition 2.4 (the F-property) and its constant/unital remarks, and all five
parts of Theorem 2.5 from Dedania and Patel (`arXiv:2103.14478`, Section 2).

## Main declarations

* `Papers.arxiv_2103_14478.weightedAlgebra_faithful`,
  `Papers.arxiv_2103_14478.leftRegular_injective`: faithfulness of $\ell^1(S, \omega)$ when `S`
  is right cancellative.
* `Papers.arxiv_2103_14478.opNorm_mul_eq_of_dense`,
  `Papers.arxiv_2103_14478.opNorm_mul_eq_of_denseRange`: Lemma 2.3, extending
  operator-norm equalities from dense subsets and dense maps against dominated seminorms.
* `Papers.arxiv_2103_14478.HasFProperty`, `Papers.arxiv_2103_14478.hasFProperty_const`,
  `Papers.arxiv_2103_14478.hasFProperty_of_one_eq_one`: Definition 2.4 (the F-property) and its
  verification for constant weights and monoids with $\omega(1) = 1$.
* `Papers.arxiv_2103_14478.opNorm_mul_single_eq_nextWeight`,
  `Papers.arxiv_2103_14478.opNorm_mul_le_nextWeight_norm`,
  `Papers.arxiv_2103_14478.hasFProperty_iff_opNorm_mul_eq_nextWeight`,
  `Papers.arxiv_2103_14478.regularNormedAlgebra_of_hasFProperty`: base $k = 0$ forms of
  Theorem 2.5(i)–(iv).
* `Papers.arxiv_2103_14478.iterWeight_opNorm_mul_single`,
  `Papers.arxiv_2103_14478.iterWeight_opNorm_mul_le`,
  `Papers.arxiv_2103_14478.iterWeight_hasFProperty_iff`,
  `Papers.arxiv_2103_14478.iterWeight_regularNormedAlgebra`,
  `Papers.arxiv_2103_14478.constOne_regularNormedAlgebra`: Theorem 2.5(i)–(v).

## Source correspondence

* `Latest_Draft_HVD+JGP.tex`:
  * Section 1 & Section 2 standing faithfulness (lines 70, 73): `weightedAlgebra_faithful`,
    `leftRegular_injective`.
  * Lemma 2.3 (`\label{13}`, lines 115–121): `opNorm_mul_eq_of_dense` (generalizes completeness of
    `A` and relaxes the second norm to a dominated seminorm), `opNorm_mul_eq_of_denseRange`.
  * Definition 2.4 (lines 123–125) and remarks at line 127: `HasFProperty`, `hasFProperty_const`,
    `hasFProperty_of_one_eq_one`.
  * Theorem 2.5 (`\label{17}`, lines 129–138):
    * `(i)`: `iterWeight_opNorm_mul_single` (holds without right cancellation).
    * `(ii)`: `iterWeight_opNorm_mul_le` (holds without right cancellation).
    * `(iii)`: `iterWeight_hasFProperty_iff` (forward direction uses
      `[IsRightCancelMul S]`; converse `hasFProperty_of_opNorm_mul_eq_nextWeight` holds without
      right cancellation).
    * `(iv)`: `iterWeight_regularNormedAlgebra`.
    * `(v)`: `constOne_regularNormedAlgebra`.

## Formalization Notes

* None in these results; note that the converse direction of Theorem 2.5(iii) and parts (i)–(ii)
  hold without right cancellation, while nonemptiness `[Nonempty S]` ensures the empty finite
  subset case of the F-property is non-vacuous.
-/

public section

noncomputable section

open Filter Set Topology
open DiscreteConvolution

namespace Papers.arxiv_2103_14478

/-! ### Faithfulness and Lemma 2.3 -/

section FaithfulnessAndLemma13

/-- Right-cancellative weighted semigroup algebras are faithful: if `a * x = 0` for all `x`,
then `a = 0`. -/
theorem weightedAlgebra_faithful {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [Semigroup S] [IsRightCancelMul S] {ω : S → ℝ} {hω : IsSemigroupWeight ω}
    {a : WeightedSemigroupAlgebra 𝕜 ω hω}
    (ha : ∀ x : WeightedSemigroupAlgebra 𝕜 ω hω, a * x = 0) : a = 0 :=
  WeightedSemigroupAlgebra.mul_right_eq_zero_imp ha

/-- Equivalently, the left regular representation `ContinuousLinearMap.mul 𝕜` is injective when
`S` is right cancellative. -/
theorem leftRegular_injective {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [Semigroup S] [IsRightCancelMul S] {ω : S → ℝ} {hω : IsSemigroupWeight ω} :
    Function.Injective (ContinuousLinearMap.mul 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω)) :=
  WeightedSemigroupAlgebra.mul_injective_of_isRightCancelMul

private theorem seminorm_continuous_of_le_norm {𝕜 A : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] (p : Seminorm 𝕜 A)
    (hp : ∀ x : A, p x ≤ ‖x‖) : Continuous p := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hsub : ‖p y - p x‖ ≤ p (y - x) := p.norm_sub_map_le_sub y x
  rw [Real.norm_eq_abs, ← Real.dist_eq] at hsub
  rw [dist_eq_norm] at hy
  exact hsub.trans_lt ((hp (y - x)).trans_lt hy)

/-- Dense extension of the left-multiplication operator norm: if `p` is a seminorm on a
non-unital seminormed algebra `A` dominated by `‖·‖` and `‖L_x‖_{op} = p x` on a dense subset
`B ⊆ A`, then `‖L_x‖_{op} = p x` on all of `A`. -/
theorem opNorm_mul_eq_of_dense {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {B : Set A} (hB : Dense B) (p : Seminorm 𝕜 A) (hp : ∀ x : A, p x ≤ ‖x‖)
    (hEq : ∀ x ∈ B, ‖ContinuousLinearMap.mul 𝕜 A x‖ = p x) (x : A) :
    ‖ContinuousLinearMap.mul 𝕜 A x‖ = p x := by
  have hf : Continuous (fun y : A ↦ ‖ContinuousLinearMap.mul 𝕜 A y‖) :=
    (ContinuousLinearMap.mul 𝕜 A).continuous.norm
  have hg : Continuous (fun y : A ↦ p y) := seminorm_continuous_of_le_norm p hp
  exact congrFun (Continuous.ext_on hB hf hg hEq) x

/-- Dense-range variant of dense operator-norm extension for a map `f : C → A` with
`DenseRange f`. -/
theorem opNorm_mul_eq_of_denseRange {𝕜 A C : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {f : C → A} (hf : DenseRange f) (p : Seminorm 𝕜 A) (hp : ∀ x : A, p x ≤ ‖x‖)
    (hEq : ∀ c : C, ‖ContinuousLinearMap.mul 𝕜 A (f c)‖ = p (f c)) (x : A) :
    ‖ContinuousLinearMap.mul 𝕜 A x‖ = p x := by
  refine opNorm_mul_eq_of_dense hf p hp ?_ x
  rintro _ ⟨c, rfl⟩
  exact hEq c

end FaithfulnessAndLemma13

/-! ### Definition 2.4: The F-property and basic remarks -/

section FProperty

/-- A weight `ω : S → ℝ` on a multiplicative type `S` satisfies the *F-property* if for every
finite subset `u : Finset S` and every `r < 1`, there exists `s : S` such that
`r * nextWeight ω t ≤ ω (t * s) / ω s` for all `t ∈ u`. -/
@[expose] def HasFProperty {S : Type*} [Mul S] (ω : S → ℝ) : Prop :=
  ∀ (u : Finset S) (r : ℝ), r < 1 → ∃ s : S, ∀ t ∈ u, r * nextWeight ω t ≤ ω (t * s) / ω s

/-- Definitional equality for `HasFProperty`. -/
theorem hasFProperty_def {S : Type*} [Mul S] (ω : S → ℝ) :
    HasFProperty ω =
      (∀ (u : Finset S) (r : ℝ), r < 1 → ∃ s : S, ∀ t ∈ u, r * nextWeight ω t ≤ ω (t * s) / ω s) :=
  rfl

/-- Unfolding characterization of `HasFProperty`. -/
theorem hasFProperty_iff {S : Type*} [Mul S] {ω : S → ℝ} :
    HasFProperty ω ↔
      ∀ (u : Finset S) (r : ℝ), r < 1 → ∃ s : S, ∀ t ∈ u, r * nextWeight ω t ≤ ω (t * s) / ω s :=
  Iff.rfl

/-- For a positive constant weight `s ↦ c` on a nonempty multiplicative type `S`,
`nextWeight (fun _ ↦ c) s = 1`. -/
theorem nextWeight_const {S : Type*} [Mul S] {c : ℝ} (hc : 0 < c) (s : S) :
    nextWeight (fun _ : S ↦ c) s = 1 := by
  rw [nextWeight_def]
  simp only [div_self hc.ne']
  let _ : Nonempty S := ⟨s⟩
  exact ciSup_const

/-- Every constant weight `s ↦ c` (`0 < c`) on a nonempty multiplicative type `S` has the
F-property. -/
theorem hasFProperty_const {S : Type*} [Mul S] [Nonempty S] {c : ℝ} (hc : 0 < c) :
    HasFProperty (fun _ : S ↦ c) := by
  rw [hasFProperty_iff]
  intro u r hr
  obtain ⟨s⟩ := ‹Nonempty S›
  refine ⟨s, fun t _ ↦ ?_⟩
  rw [nextWeight_const hc, mul_one, div_self hc.ne']
  exact hr.le

/-- If `S` is a monoid and `ω 1 = 1`, then `nextWeight ω = ω`. -/
theorem nextWeight_eq_of_one_eq_one {S : Type*} [Monoid S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (h1 : ω 1 = 1) (t : S) : nextWeight ω t = ω t := by
  refine le_antisymm (nextWeight_le hω t) ?_
  have hdiv : ω t = ω (t * 1) / ω 1 := by rw [mul_one, h1, div_one]
  rw [hdiv]
  exact div_le_nextWeight hω t 1

/-- If `S` is a monoid and `ω 1 = 1`, then `ω` satisfies the F-property (witnessed by `s = 1`). -/
theorem hasFProperty_of_one_eq_one {S : Type*} [Monoid S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (h1 : ω 1 = 1) : HasFProperty ω := by
  rw [hasFProperty_iff]
  intro u r hr
  refine ⟨1, fun t _ ↦ ?_⟩
  rw [nextWeight_eq_of_one_eq_one hω h1 t, mul_one, h1, div_one]
  exact mul_le_of_le_one_left (hω.pos t).le hr.le

end FProperty

/-! ### Theorem 2.5 (base case $k = 0$ and general $k \in \mathbb{N}$) -/

section Theorem17

private theorem norm_sum_single_mul_right {𝕜 S : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [Semigroup S] [IsRightCancelMul S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (u : Finset S) (c : S → 𝕜) (s : S) :
    ‖∑ t ∈ u, (WeightedSemigroupAlgebra.single (t * s) (c t) :
      WeightedSemigroupAlgebra 𝕜 ω hω)‖ = ∑ t ∈ u, ω (t * s) * ‖c t‖ := by
  classical
  let φ : S ↪ S := ⟨(· * s), mul_left_injective s⟩
  have hsum :
      ∑ t ∈ u, (WeightedSemigroupAlgebra.single (t * s) (c t) :
        WeightedSemigroupAlgebra 𝕜 ω hω) =
      ∑ m ∈ u.map φ, (WeightedSemigroupAlgebra.single m
        (Function.extend φ c 0 m) : WeightedSemigroupAlgebra 𝕜 ω hω) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change WeightedSemigroupAlgebra.single (φ t) (c t) =
      WeightedSemigroupAlgebra.single (φ t) (Function.extend φ c 0 (φ t))
    rw [φ.injective.extend_apply c 0 t]
  rw [hsum, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [φ.injective.extend_apply c 0 t]
  rfl

private theorem le_of_forall_lt_one_mul_le' {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ r : ℝ, r < 1 → r * a ≤ b) : a ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  have ha_pos : 0 < a := by
    by_contra hle
    have ha0 : a = 0 := le_antisymm (not_lt.1 hle) ha
    have h0 := h 0 zero_lt_one
    linarith
  let r : ℝ := (b / a + 1) / 2
  have hba : b / a < 1 := (div_lt_one ha_pos).mpr hlt
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hbr : b / a < r := by dsimp only [r]; linarith
  have hmul : b < r * a := (div_lt_iff₀ ha_pos).mp hbr
  linarith [h r hr_lt]

section BaseWeight

variable {S : Type*} [Semigroup S] {ω : S → ℝ} (hω : IsSemigroupWeight ω)

/-- For any semigroup `S` and `t : S`, the operator norm of left multiplication by `single t 1`
on $\ell^1(S, \omega)$ equals `nextWeight ω t`. -/
theorem opNorm_mul_single_eq_nextWeight (t : S) :
    ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
      (WeightedSemigroupAlgebra.single t 1)‖ = nextWeight ω t := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (nextWeight_pos hω t).le fun g ↦ ?_
    have hsum : HasSum (fun s : S ↦ (WeightedSemigroupAlgebra.single s (g.ofConv s) :
        WeightedSemigroupAlgebra ℂ ω hω)) g :=
      WeightedSemigroupAlgebra.hasSum_single g
    have hmul : HasSum
        (fun s : S ↦ (WeightedSemigroupAlgebra.single t (1 : ℂ) :
            WeightedSemigroupAlgebra ℂ ω hω) *
          WeightedSemigroupAlgebra.single s (g.ofConv s))
        (WeightedSemigroupAlgebra.single t (1 : ℂ) * g) :=
      hsum.map (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
          (WeightedSemigroupAlgebra.single t 1))
        (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
          (WeightedSemigroupAlgebra.single t 1)).continuous
    have hterm : ∀ s : S,
        ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) : WeightedSemigroupAlgebra ℂ ω hω) *
            WeightedSemigroupAlgebra.single s (g.ofConv s)‖ ≤
          nextWeight ω t * (ω s * ‖g.ofConv s‖) := fun s ↦ by
      rw [WeightedSemigroupAlgebra.single_mul_single, one_mul,
        WeightedSemigroupAlgebra.norm_single]
      calc ω (t * s) * ‖g.ofConv s‖
          = (ω (t * s) / ω s) * (ω s * ‖g.ofConv s‖) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (hω.pos s).ne']
        _ ≤ nextWeight ω t * (ω s * ‖g.ofConv s‖) :=
            mul_le_mul_of_nonneg_right (div_le_nextWeight hω t s)
              (mul_nonneg (hω.pos s).le (norm_nonneg _))
    have hsum_maj : HasSum (fun s : S ↦ nextWeight ω t * (ω s * ‖g.ofConv s‖))
        (nextWeight ω t * ‖g‖) :=
      (WeightedSemigroupAlgebra.hasSum_norm g).mul_left (nextWeight ω t)
    have hsumm_norm : Summable fun s : S ↦
        ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) : WeightedSemigroupAlgebra ℂ ω hω) *
          WeightedSemigroupAlgebra.single s (g.ofConv s)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj.summable
    calc ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) : WeightedSemigroupAlgebra ℂ ω hω) * g‖
        = ‖∑' s : S, (WeightedSemigroupAlgebra.single t (1 : ℂ) :
              WeightedSemigroupAlgebra ℂ ω hω) *
            WeightedSemigroupAlgebra.single s (g.ofConv s)‖ := by
          rw [hmul.tsum_eq]
      _ ≤ ∑' s : S, ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) :
              WeightedSemigroupAlgebra ℂ ω hω) *
            WeightedSemigroupAlgebra.single s (g.ofConv s)‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' s : S, nextWeight ω t * (ω s * ‖g.ofConv s‖) :=
          hsumm_norm.tsum_le_tsum hterm hsum_maj.summable
      _ = nextWeight ω t * ‖g‖ := hsum_maj.tsum_eq
  · let _ : Nonempty S := ⟨t⟩
    refine ciSup_le fun s ↦ ?_
    let xs : WeightedSemigroupAlgebra ℂ ω hω :=
      ((ω s : ℂ)⁻¹) • WeightedSemigroupAlgebra.single s (1 : ℂ)
    have hxs_norm : ‖xs‖ = 1 := by
      dsimp only [xs]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hω.pos s).le,
        WeightedSemigroupAlgebra.norm_single, norm_one, mul_one]
      exact inv_mul_cancel₀ (hω.pos s).ne'
    have hmul_xs :
        (WeightedSemigroupAlgebra.single t (1 : ℂ) : WeightedSemigroupAlgebra ℂ ω hω) * xs =
          ((ω s : ℂ)⁻¹) • WeightedSemigroupAlgebra.single (t * s) (1 : ℂ) := by
      dsimp only [xs]
      rw [mul_smul_comm, WeightedSemigroupAlgebra.single_mul_single, one_mul]
    have hle := (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
      (WeightedSemigroupAlgebra.single t 1)).le_opNorm xs
    change ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) : WeightedSemigroupAlgebra ℂ ω hω) * xs‖ ≤
      ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
        (WeightedSemigroupAlgebra.single t 1)‖ * ‖xs‖ at hle
    rw [hmul_xs, hxs_norm, mul_one, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hω.pos s).le, WeightedSemigroupAlgebra.norm_single, norm_one, mul_one,
      inv_mul_eq_div] at hle
    exact hle

/-- For any semigroup `S` and `f ∈ ℓ¹(S, ω)`, `‖L_f‖_{op} ≤ ‖f‖_{\widetilde{ω}_1}`. -/
theorem opNorm_mul_le_nextWeight_norm (f : WeightedSemigroupAlgebra ℂ ω hω) :
    ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) f‖ ≤ ‖iterIncl hω 1 f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
  have hsum : HasSum (fun s : S ↦ (WeightedSemigroupAlgebra.single s (f.ofConv s) :
      WeightedSemigroupAlgebra ℂ ω hω)) f :=
    WeightedSemigroupAlgebra.hasSum_single f
  have hmul : HasSum (fun s : S ↦ (WeightedSemigroupAlgebra.single s (f.ofConv s) :
      WeightedSemigroupAlgebra ℂ ω hω) * g) (f * g) :=
    hsum.map ((ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)).flip g)
      ((ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)).flip g).continuous
  have hterm : ∀ s : S,
      ‖(WeightedSemigroupAlgebra.single s (f.ofConv s) :
          WeightedSemigroupAlgebra ℂ ω hω) * g‖ ≤
        (nextWeight ω s * ‖f.ofConv s‖) * ‖g‖ := fun s ↦ by
    have hsp : (WeightedSemigroupAlgebra.single s (f.ofConv s) :
        WeightedSemigroupAlgebra ℂ ω hω) =
        (f.ofConv s) • WeightedSemigroupAlgebra.single s (1 : ℂ) := by
      rw [← WeightedSemigroupAlgebra.single_smul, mul_one]
    rw [hsp, smul_mul_assoc, norm_smul]
    have hle_op : ‖(WeightedSemigroupAlgebra.single s (1 : ℂ) :
        WeightedSemigroupAlgebra ℂ ω hω) * g‖ ≤ nextWeight ω s * ‖g‖ := by
      have h1 := (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
        (WeightedSemigroupAlgebra.single s 1)).le_opNorm g
      change ‖(WeightedSemigroupAlgebra.single s (1 : ℂ) :
          WeightedSemigroupAlgebra ℂ ω hω) * g‖ ≤
        ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω)
          (WeightedSemigroupAlgebra.single s 1)‖ * ‖g‖ at h1
      rwa [opNorm_mul_single_eq_nextWeight hω s] at h1
    calc ‖f.ofConv s‖ * ‖(WeightedSemigroupAlgebra.single s (1 : ℂ) :
          WeightedSemigroupAlgebra ℂ ω hω) * g‖
        ≤ ‖f.ofConv s‖ * (nextWeight ω s * ‖g‖) := mul_le_mul_of_nonneg_left hle_op (norm_nonneg _)
      _ = (nextWeight ω s * ‖f.ofConv s‖) * ‖g‖ := by ring
  have hnorm1 : HasSum (fun s : S ↦ nextWeight ω s * ‖f.ofConv s‖) ‖iterIncl hω 1 f‖ := by
    refine (WeightedSemigroupAlgebra.hasSum_norm (iterIncl hω 1 f)).congr_fun fun s ↦ ?_
    rw [ofConv_iterIncl_apply]
    rfl
  have hsum_maj : HasSum (fun s : S ↦ (nextWeight ω s * ‖f.ofConv s‖) * ‖g‖)
      (‖iterIncl hω 1 f‖ * ‖g‖) :=
    hnorm1.mul_right ‖g‖
  have hsumm_norm : Summable fun s : S ↦
      ‖(WeightedSemigroupAlgebra.single s (f.ofConv s) :
        WeightedSemigroupAlgebra ℂ ω hω) * g‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj.summable
  calc ‖f * g‖
      = ‖∑' s : S, (WeightedSemigroupAlgebra.single s (f.ofConv s) :
          WeightedSemigroupAlgebra ℂ ω hω) * g‖ := by rw [hmul.tsum_eq]
    _ ≤ ∑' s : S, ‖(WeightedSemigroupAlgebra.single s (f.ofConv s) :
          WeightedSemigroupAlgebra ℂ ω hω) * g‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' s : S, (nextWeight ω s * ‖f.ofConv s‖) * ‖g‖ :=
        hsumm_norm.tsum_le_tsum hterm hsum_maj.summable
    _ = ‖iterIncl hω 1 f‖ * ‖g‖ := hsum_maj.tsum_eq

/-- If `S` is right cancellative and `ω` has the F-property, then
`‖L_f‖_{op} = ‖f‖_{\widetilde{ω}_1}` for all `f ∈ ℓ¹(S, ω)`. -/
theorem opNorm_mul_eq_nextWeight_of_hasFProperty [IsRightCancelMul S]
    (hF : HasFProperty ω) (f : WeightedSemigroupAlgebra ℂ ω hω) :
    ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) f‖ = ‖iterIncl hω 1 f‖ := by
  classical
  rw [← iterSeminorm_apply hω 1 f]
  refine opNorm_mul_eq_of_denseRange
    (WeightedSemigroupAlgebra.denseRange_ofFinsupp (𝕜 := ℂ) (ω := ω) (hω := hω))
    (iterSeminorm hω 1) (iterSeminorm_le_norm hω 1) (fun g ↦ ?_) f
  let fg : WeightedSemigroupAlgebra ℂ ω hω := WeightedSemigroupAlgebra.ofFinsupp g
  have hfg_sum : fg = ∑ t ∈ g.support, WeightedSemigroupAlgebra.single t (g t) := by
    ext t
    rw [WeightedSemigroupAlgebra.ofConv_ofFinsupp, WeightedSemigroupAlgebra.ofConv_sum_apply]
    by_cases ht : t ∈ g.support
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; exact WeightedSemigroupAlgebra.ofConv_single_of_ne _ hst.symm
      · intro h; exact absurd ht h
    · rw [Finsupp.notMem_support_iff.mp ht]
      exact (Finset.sum_eq_zero fun s hs ↦
        WeightedSemigroupAlgebra.ofConv_single_of_ne _ fun h ↦ ht (by rw [h]; exact hs)).symm
  rw [iterSeminorm_apply]
  refine le_antisymm (opNorm_mul_le_nextWeight_norm hω fg) ?_
  refine le_of_forall_lt_one_mul_le' (norm_nonneg _) fun r hr ↦ ?_
  obtain ⟨s, hs⟩ := (hasFProperty_iff.1 hF) g.support r hr
  let xs : WeightedSemigroupAlgebra ℂ ω hω :=
    ((ω s : ℂ)⁻¹) • WeightedSemigroupAlgebra.single s (1 : ℂ)
  have hxs_norm : ‖xs‖ = 1 := by
    dsimp only [xs]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hω.pos s).le,
      WeightedSemigroupAlgebra.norm_single, norm_one, mul_one]
    exact inv_mul_cancel₀ (hω.pos s).ne'
  have hmul_xs : fg * xs =
      ((ω s : ℂ)⁻¹) • ∑ t ∈ g.support, WeightedSemigroupAlgebra.single (t * s) (g t) := by
    rw [hfg_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [xs]
    rw [mul_smul_comm, WeightedSemigroupAlgebra.single_mul_single, mul_one]
  have hfg1 : iterIncl hω 1 fg =
      ∑ t ∈ g.support, (WeightedSemigroupAlgebra.single t (g t) :
        WeightedSemigroupAlgebra ℂ (iterWeight ω 1) (iterWeight_isSemigroupWeight hω 1)) := by
    rw [hfg_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ iterIncl_single hω 1 t (g t)
  have hnorm1 : ‖iterIncl hω 1 fg‖ = ∑ t ∈ g.support, nextWeight ω t * ‖g t‖ := by
    rw [hfg1, WeightedSemigroupAlgebra.norm_sum_single]
    rfl
  have hle_op := (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) fg).le_opNorm xs
  change ‖fg * xs‖ ≤
    ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) fg‖ * ‖xs‖ at hle_op
  rw [hxs_norm, mul_one, hmul_xs, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (hω.pos s).le, norm_sum_single_mul_right hω g.support g s] at hle_op
  calc r * ‖iterIncl hω 1 fg‖
      = ∑ t ∈ g.support, (r * nextWeight ω t) * ‖g t‖ := by
        rw [hnorm1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ ∑ t ∈ g.support, (ω (t * s) / ω s) * ‖g t‖ := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right (hs t ht) (norm_nonneg _)
    _ = (ω s)⁻¹ * ∑ t ∈ g.support, ω (t * s) * ‖g t‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← mul_assoc, div_mul_eq_mul_div, inv_mul_eq_div, div_mul_eq_mul_div]
    _ ≤ ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) fg‖ := hle_op

/-- For any nonempty semigroup `S` (even without right cancellation), if
`‖L_f‖_{op} = ‖f‖_{\widetilde{ω}_1}` for all `f ∈ ℓ¹(S, ω)`, then `ω` has the F-property. -/
theorem hasFProperty_of_opNorm_mul_eq_nextWeight [Nonempty S]
    (hEq : ∀ f : WeightedSemigroupAlgebra ℂ ω hω,
      ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) f‖ = ‖iterIncl hω 1 f‖) :
    HasFProperty ω := by
  classical
  by_contra hnot
  rw [hasFProperty_iff] at hnot
  push Not at hnot
  obtain ⟨u, r, hr, hfail⟩ := hnot
  have hu : u.Nonempty := by
    by_contra hu_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hu_empty
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨t, ht, _⟩ := hfail s
    rw [hu_empty] at ht
    exact Finset.notMem_empty t ht
  have hr_pos : 0 < r := by
    by_contra hr_le
    rw [not_lt] at hr_le
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨t, _, hlt⟩ := hfail s
    have h1 : r * nextWeight ω t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hr_le (nextWeight_pos hω t).le
    have h2 : 0 < ω (t * s) / ω s := div_pos (hω.pos _) (hω.pos _)
    linarith
  let g : WeightedSemigroupAlgebra ℂ ω hω := ∑ t ∈ u, WeightedSemigroupAlgebra.single t (1 : ℂ)
  let m : ℝ := u.inf' hu (nextWeight ω)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hu).mpr fun t _ ↦ nextWeight_pos hω t
  let α : ℝ := (∑ t ∈ u, nextWeight ω t) - (1 - r) * m
  have hg_norm1 : ‖iterIncl hω 1 g‖ = ∑ t ∈ u, nextWeight ω t := by
    have hg1 : iterIncl hω 1 g =
        ∑ t ∈ u, (WeightedSemigroupAlgebra.single t (1 : ℂ) :
          WeightedSemigroupAlgebra ℂ (iterWeight ω 1) (iterWeight_isSemigroupWeight hω 1)) := by
      dsimp only [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ iterIncl_single hω 1 t 1
    rw [hg1, WeightedSemigroupAlgebra.norm_sum_single]
    refine Finset.sum_congr rfl fun t _ ↦ by simp [iterWeight_one]
  have hα_lt : α < ‖iterIncl hω 1 g‖ := by
    rw [hg_norm1]
    have hsub_pos : 0 < (1 - r) * m := mul_pos (sub_pos.mpr hr) hm_pos
    dsimp only [α]
    linarith
  have hratio_le : ∀ s : S, ∑ t ∈ u, ω (t * s) / ω s ≤ α := by
    intro s
    obtain ⟨t₀, ht₀, hlt₀⟩ := hfail s
    have hsplit : ∑ t ∈ u, ω (t * s) / ω s =
        ω (t₀ * s) / ω s + ∑ t ∈ u.erase t₀, ω (t * s) / ω s :=
      (Finset.add_sum_erase u (fun t ↦ ω (t * s) / ω s) ht₀).symm
    have hsplit_nw : ∑ t ∈ u, nextWeight ω t =
        nextWeight ω t₀ + ∑ t ∈ u.erase t₀, nextWeight ω t :=
      (Finset.add_sum_erase u (nextWeight ω) ht₀).symm
    have herase_le : ∑ t ∈ u.erase t₀, ω (t * s) / ω s ≤
        ∑ t ∈ u.erase t₀, nextWeight ω t :=
      Finset.sum_le_sum fun t _ ↦ div_le_nextWeight hω t s
    have hm_le : m ≤ nextWeight ω t₀ := Finset.inf'_le (nextWeight ω) ht₀
    have hgap : (1 - r) * m ≤ (1 - r) * nextWeight ω t₀ :=
      mul_le_mul_of_nonneg_left hm_le (sub_pos.mpr hr).le
    dsimp only [α]
    linarith
  have hα_nn : 0 ≤ α := by
    obtain ⟨s⟩ := ‹Nonempty S›
    have hsum_pos : 0 ≤ ∑ t ∈ u, ω (t * s) / ω s :=
      Finset.sum_nonneg fun t _ ↦ div_nonneg (hω.pos _).le (hω.pos _).le
    exact hsum_pos.trans (hratio_le s)
  have hop_le : ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) g‖ ≤ α := by
    refine ContinuousLinearMap.opNorm_le_bound _ hα_nn fun f ↦ ?_
    have hsum : HasSum (fun s : S ↦ (WeightedSemigroupAlgebra.single s (f.ofConv s) :
        WeightedSemigroupAlgebra ℂ ω hω)) f :=
      WeightedSemigroupAlgebra.hasSum_single f
    have hmul : HasSum (fun s : S ↦ g * WeightedSemigroupAlgebra.single s (f.ofConv s)) (g * f) :=
      hsum.map (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) g)
        (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) g).continuous
    have hterm : ∀ s : S,
        ‖g * WeightedSemigroupAlgebra.single s (f.ofConv s)‖ ≤ α * (ω s * ‖f.ofConv s‖) :=
      fun s ↦ by
        have hgs : g * WeightedSemigroupAlgebra.single s (f.ofConv s) =
            ∑ t ∈ u, WeightedSemigroupAlgebra.single (t * s) (f.ofConv s) := by
          dsimp only [g]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [WeightedSemigroupAlgebra.single_mul_single, one_mul]
        calc ‖g * WeightedSemigroupAlgebra.single s (f.ofConv s)‖
            = ‖∑ t ∈ u, (WeightedSemigroupAlgebra.single (t * s) (f.ofConv s) :
                WeightedSemigroupAlgebra ℂ ω hω)‖ := by rw [hgs]
          _ ≤ ∑ t ∈ u, ‖(WeightedSemigroupAlgebra.single (t * s) (f.ofConv s) :
                WeightedSemigroupAlgebra ℂ ω hω)‖ :=
              norm_sum_le u _
          _ = ∑ t ∈ u, ω (t * s) * ‖f.ofConv s‖ := by
              refine Finset.sum_congr rfl fun t _ ↦ WeightedSemigroupAlgebra.norm_single _ _
          _ = (∑ t ∈ u, ω (t * s) / ω s) * (ω s * ‖f.ofConv s‖) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← mul_assoc, div_mul_cancel₀ _ (hω.pos s).ne']
          _ ≤ α * (ω s * ‖f.ofConv s‖) :=
              mul_le_mul_of_nonneg_right (hratio_le s)
                (mul_nonneg (hω.pos s).le (norm_nonneg _))
    have hsum_maj : HasSum (fun s : S ↦ α * (ω s * ‖f.ofConv s‖)) (α * ‖f‖) :=
      (WeightedSemigroupAlgebra.hasSum_norm f).mul_left α
    have hsumm_norm : Summable fun s : S ↦
        ‖g * WeightedSemigroupAlgebra.single s (f.ofConv s)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj.summable
    calc ‖g * f‖
        = ‖∑' s : S, g * WeightedSemigroupAlgebra.single s (f.ofConv s)‖ := by rw [hmul.tsum_eq]
      _ ≤ ∑' s : S, ‖g * WeightedSemigroupAlgebra.single s (f.ofConv s)‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' s : S, α * (ω s * ‖f.ofConv s‖) :=
          hsumm_norm.tsum_le_tsum hterm hsum_maj.summable
      _ = α * ‖f‖ := hsum_maj.tsum_eq
  linarith [hEq g]

/-- Characterization of the F-property at $k = 0$: `HasFProperty ω ↔ ∀ f, ‖L_f‖_{op} =
‖f‖_{\widetilde{ω}_1}`. -/
theorem hasFProperty_iff_opNorm_mul_eq_nextWeight [IsRightCancelMul S] [Nonempty S] :
    HasFProperty ω ↔
      ∀ f : WeightedSemigroupAlgebra ℂ ω hω,
        ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω hω) f‖ =
          ‖iterIncl hω 1 f‖ :=
  ⟨opNorm_mul_eq_nextWeight_of_hasFProperty hω, hasFProperty_of_opNorm_mul_eq_nextWeight hω⟩

/-- If `S` is right cancellative, `HasFProperty ω`, and `nextWeight ω = ω`, then
`WeightedSemigroupAlgebra ℂ ω hω` is a `RegularNormedAlgebra ℂ`. -/
theorem regularNormedAlgebra_of_hasFProperty [IsRightCancelMul S]
    (hF : HasFProperty ω) (hfix : ∀ s : S, nextWeight ω s = ω s) :
    RegularNormedAlgebra ℂ (WeightedSemigroupAlgebra ℂ ω hω) := by
  rw [regularNormedAlgebra_iff_opNorm_mul_eq_norm]
  intro f
  rw [opNorm_mul_eq_nextWeight_of_hasFProperty hω hF f]
  rw [← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv,
    ← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv]
  refine tsum_congr fun s ↦ ?_
  rw [ofConv_iterIncl_apply]
  change iterWeight ω 1 s * ‖f.ofConv s‖ = ω s * ‖f.ofConv s‖
  rw [iterWeight_one, hfix s]

end BaseWeight

section GeneralIterated

variable {S : Type*} [Semigroup S] {ω : S → ℝ} (hω : IsSemigroupWeight ω)

/-- For every `k : ℕ` and `t : S`,
$\|\delta_t\|_{\widetilde{\omega}_k \mathrm{op}} = \|\delta_t\|_{\widetilde{\omega}_{k+1}}$. -/
theorem iterWeight_opNorm_mul_single (k : ℕ) (t : S) :
    ‖ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ (iterWeight ω k) (iterWeight_isSemigroupWeight hω k))
        (WeightedSemigroupAlgebra.single t 1)‖ =
      ‖(WeightedSemigroupAlgebra.single t (1 : ℂ) :
        WeightedSemigroupAlgebra ℂ (iterWeight ω (k + 1))
          (iterWeight_isSemigroupWeight hω (k + 1)))‖ := by
  rw [opNorm_mul_single_eq_nextWeight, WeightedSemigroupAlgebra.norm_single, norm_one, mul_one,
    iterWeight_succ]

/-- For every `k : ℕ` and `f ∈ ℓ¹(S, ω)`,
$\|f\|_{\widetilde{\omega}_k \mathrm{op}} \le \|f\|_{\widetilde{\omega}_{k+1}}$. -/
theorem iterWeight_opNorm_mul_le (k : ℕ) (f : WeightedSemigroupAlgebra ℂ ω hω) :
    ‖ContinuousLinearMap.mul ℂ
        (WeightedSemigroupAlgebra ℂ (iterWeight ω k) (iterWeight_isSemigroupWeight hω k))
        (iterIncl hω k f)‖ ≤
      ‖iterIncl hω (k + 1) f‖ := by
  have hbase := opNorm_mul_le_nextWeight_norm (iterWeight_isSemigroupWeight hω k) (iterIncl hω k f)
  refine hbase.trans_eq ?_
  rw [← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv,
    ← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv]
  refine tsum_congr fun s ↦ ?_
  rw [ofConv_iterIncl_apply, ofConv_iterIncl_apply, ofConv_iterIncl_apply]
  change iterWeight (iterWeight ω k) 1 s * ‖f.ofConv s‖ = iterWeight ω (k + 1) s * ‖f.ofConv s‖
  rw [iterWeight_one, iterWeight_succ]

/-- For a right-cancellative nonempty semigroup `S` and `k : ℕ`, $\widetilde{\omega}_k$ has the
F-property if and only if $\|f\|_{\widetilde{\omega}_k \mathrm{op}} =
\|f\|_{\widetilde{\omega}_{k+1}}$ for all `f ∈ ℓ¹(S, ω)`. -/
theorem iterWeight_hasFProperty_iff [IsRightCancelMul S] [Nonempty S] (k : ℕ) :
    HasFProperty (iterWeight ω k) ↔
      ∀ f : WeightedSemigroupAlgebra ℂ ω hω,
        ‖ContinuousLinearMap.mul ℂ
            (WeightedSemigroupAlgebra ℂ (iterWeight ω k) (iterWeight_isSemigroupWeight hω k))
            (iterIncl hω k f)‖ =
          ‖iterIncl hω (k + 1) f‖ := by
  let hωk := iterWeight_isSemigroupWeight hω k
  let hωk1 := iterWeight_isSemigroupWeight hω (k + 1)
  have hnorm_eq : ∀ g : WeightedSemigroupAlgebra ℂ (iterWeight ω k) hωk,
      ‖iterIncl hωk 1 g‖ = ‖iterStepIncl (𝕜 := ℂ) hω k g‖ := by
    intro g
    rw [← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv,
      ← WeightedSemigroupAlgebra.tsum_mul_norm_ofConv]
    refine tsum_congr fun s ↦ ?_
    rw [ofConv_iterIncl_apply, ofConv_iterStepIncl_apply]
    rfl
  constructor
  · intro hF f
    have hbase := opNorm_mul_eq_nextWeight_of_hasFProperty hωk hF (iterIncl hω k f)
    rw [hnorm_eq, iterStepIncl_apply_iterIncl] at hbase
    exact hbase
  · intro hEq
    refine (hasFProperty_iff_opNorm_mul_eq_nextWeight hωk).2 fun g ↦ ?_
    rw [hnorm_eq]
    let p : Seminorm ℂ (WeightedSemigroupAlgebra ℂ (iterWeight ω k) hωk) :=
      { toFun x := ‖iterStepIncl (𝕜 := ℂ) hω k x‖
        map_zero' := by simp
        add_le' a b := by
          simpa only [map_add] using
            norm_add_le (iterStepIncl (𝕜 := ℂ) hω k a) (iterStepIncl (𝕜 := ℂ) hω k b)
        neg' a := by simp
        smul' c a := by simp [norm_smul] }
    have hp_le : ∀ x : WeightedSemigroupAlgebra ℂ (iterWeight ω k) hωk, p x ≤ ‖x‖ :=
      fun x ↦ norm_iterStepIncl_le hω k x
    refine opNorm_mul_eq_of_denseRange (denseRange_iterIncl hω k) p hp_le (fun f ↦ ?_) g
    change ‖ContinuousLinearMap.mul ℂ _ (iterIncl hω k f)‖ =
      ‖iterStepIncl (𝕜 := ℂ) hω k (iterIncl hω k f)‖
    rw [iterStepIncl_apply_iterIncl]
    exact hEq f

/-- If `S` is right cancellative, `HasFProperty (iterWeight ω k)`, and
`iterWeight ω (k + 1) = iterWeight ω k`, then the weighted convolution algebra
$\ell^1(S, \widetilde{\omega}_k)$ is a `RegularNormedAlgebra`. -/
theorem iterWeight_regularNormedAlgebra [IsRightCancelMul S] (k : ℕ)
    (hF : HasFProperty (iterWeight ω k))
    (hfix : ∀ s : S, iterWeight ω (k + 1) s = iterWeight ω k s) :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (iterWeight ω k) (iterWeight_isSemigroupWeight hω k)) :=
  regularNormedAlgebra_of_hasFProperty (iterWeight_isSemigroupWeight hω k) hF hfix

/-- For any right-cancellative semigroup `S`, the unweighted $\ell^1$ norm on $\ell^1(S)$ is
regular. -/
theorem constOne_regularNormedAlgebra [IsRightCancelMul S] :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (fun _ : S ↦ 1) (IsSemigroupWeight.one S)) := by
  by_cases hne : Nonempty S
  · exact regularNormedAlgebra_of_hasFProperty (IsSemigroupWeight.one S)
      (hasFProperty_const zero_lt_one) (nextWeight_const zero_lt_one)
  · rw [regularNormedAlgebra_iff_opNorm_mul_eq_norm]
    intro a
    have ha : a = 0 := by
      ext s
      exact False.elim (hne ⟨s⟩)
    simp [ha]

end GeneralIterated

end Theorem17

end Papers.arxiv_2103_14478
