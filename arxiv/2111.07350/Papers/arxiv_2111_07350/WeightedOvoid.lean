module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.EllipticQuadricCounting

/-!
# Weighted $m$-Ovoids of Elliptic Quadrics and the Modular Norm Identity

This module formalizes Sections 2 of Gavrilyuk–Metsch–Pavese (2021) for
weighted $m$-ovoids on finite elliptic quadrics $\mathcal{Q}^-(2r+1, q)$ over arbitrary finite
fields $\mathbb{F}_q$ (including characteristic $2$), building on
`Papers.arxiv_2111_07350.EllipticQuadricCounting`:

1. `Papers.arxiv_2111_07350.pointWeightSum`, `Papers.arxiv_2111_07350.weightedNormSq`, and
   finsum / set-sum APIs without leaked finiteness or decidability binders.
2. `Papers.arxiv_2111_07350.IsWeightedMOvoid` and **Lemma 2.1**:
   `IsWeightedMOvoid.pointWeightSum_quadric`, `IsWeightedMOvoid.pointWeightSum_univ`,
   `IsWeightedMOvoid.pointWeightSum_nonTangentHyperplane`,
   `IsWeightedMOvoid.pointWeightSum_polarSubspace_cleared`,
   `IsWeightedMOvoid.pointWeightSum_polarSubspace_int`, and
   `IsWeightedMOvoid.pointWeightSum_polarSubspace_rat`.
3. `quotientWeight` (`\eqref{eq:hatmu}`) and **Lemma 2.2**: `isWeightedMOvoid_quotientWeight`.
4. **Lemma 2.3** `Papers.arxiv_2111_07350.weightedNormSq_eq_quotient` and
   **Corollary 2.4** `Papers.arxiv_2111_07350.weightedNormSq_modEq`.
5. Non-vacuity witnesses `Papers.arxiv_2111_07350.isWeightedMOvoid_indicator_one` and
   `Papers.arxiv_2111_07350.isWeightedMOvoid_stdEllipticQuadricForm_zmod_two`.

## Source correspondence

- `text12.tex` (`\label{sect:prelim}`, lines 170–380).

## Formalization Notes

None.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. Point weight sums and squared norm -/

section WeightSum

section DivisionRingWeight

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The total weight of a function `μ : ℙ K V → ℤ` over a subset `X : Set (ℙ K V)`, defined via
`finsum` without requiring `[Finite]` or `[DecidableEq]` binders. -/
noncomputable def pointWeightSum (μ : ℙ K V → ℤ) (X : Set (ℙ K V)) : ℤ := by
  classical exact ∑ᶠ P : ℙ K V, if P ∈ X then μ P else 0

/-- Definitional unfolding of `Papers.arxiv_2111_07350.pointWeightSum`. -/
theorem pointWeightSum_def (μ : ℙ K V → ℤ) (X : Set (ℙ K V)) :
    pointWeightSum μ X = by classical exact ∑ᶠ P : ℙ K V, if P ∈ X then μ P else 0 := rfl

/-- The squared norm $\|\mu\|^2 = \sum_{P} \mu(P)^2$ of `μ : ℙ K V → ℤ`. -/
noncomputable def weightedNormSq (μ : ℙ K V → ℤ) : ℤ :=
  ∑ᶠ P : ℙ K V, (μ P) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2111_07350.weightedNormSq`. -/
theorem weightedNormSq_def (μ : ℙ K V → ℤ) :
    weightedNormSq μ = ∑ᶠ P : ℙ K V, (μ P) ^ 2 := rfl

private lemma pointWeightSum_eq_sum_univ_ite [Fintype (ℙ K V)] (μ : ℙ K V → ℤ)
    (X : Set (ℙ K V)) [DecidablePred (· ∈ X)] :
    pointWeightSum μ X = ∑ P : ℙ K V, if P ∈ X then μ P else 0 := by
  classical
  rw [pointWeightSum_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> rfl

private lemma pointWeightSum_eq_sum_filter [Fintype (ℙ K V)] (μ : ℙ K V → ℤ)
    (X : Set (ℙ K V)) [DecidablePred (· ∈ X)] :
    pointWeightSum μ X = ∑ P ∈ Finset.univ.filter (· ∈ X), μ P := by
  rw [pointWeightSum_eq_sum_univ_ite, ← Finset.sum_filter]

private lemma sum_toFinset_ofFinite_eq_filter {α : Type*} [Fintype α]
    (X : Set α) [DecidablePred (· ∈ X)] (f : α → ℤ) :
    (let _ := Fintype.ofFinite X; ∑ P ∈ X.toFinset, f P) =
      ∑ P ∈ Finset.univ.filter (· ∈ X), f P := by
  let _ := Fintype.ofFinite X
  exact Finset.sum_congr (by ext P; simp) (fun _ _ ↦ rfl)

private lemma sum_subtype_eq_sum_filter {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (f : α → ℤ) :
    (∑ x : S, f x.1) = ∑ x ∈ Finset.univ.filter (· ∈ S), f x := by
  classical
  rw [Finset.sum_filter,
    ← Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun x ↦ if x ∈ S then f x else 0)]
  have h1 : (∑ x : S, if x.1 ∈ S then f x.1 else 0) = ∑ x : S, f x.1 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
  have h2 : (∑ x : {x : α // x ∉ S}, if x.1 ∈ S then f x.1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [x.2]
  rw [h1, h2, add_zero]

/-- On a finite projective space `ℙ K V`, `pointWeightSum μ X` equals the `Finset` sum over
`X.toFinset`. -/
theorem pointWeightSum_eq_sum_toFinset [Finite (ℙ K V)] (μ : ℙ K V → ℤ) (X : Set (ℙ K V)) :
    pointWeightSum μ X =
      let _ := Fintype.ofFinite X
      ∑ P ∈ X.toFinset, μ P := by
  classical
  cases nonempty_fintype (ℙ K V)
  rw [pointWeightSum_eq_sum_filter, sum_toFinset_ofFinite_eq_filter]

/-- On a finite projective space `ℙ K V`, `weightedNormSq μ` equals the `Finset` sum over
`Finset.univ`. -/
theorem weightedNormSq_eq_sum_univ [Finite (ℙ K V)] (μ : ℙ K V → ℤ) :
    weightedNormSq μ = let _ := Fintype.ofFinite (ℙ K V); ∑ P : ℙ K V, (μ P) ^ 2 := by
  cases nonempty_fintype (ℙ K V)
  rw [weightedNormSq_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr (by ext P; simp) (fun _ _ ↦ rfl)

/-- The point weight sum over the empty set is `0`. -/
@[simp, grind =]
theorem pointWeightSum_empty (μ : ℙ K V → ℤ) : pointWeightSum μ (∅ : Set (ℙ K V)) = 0 := by
  classical simp [pointWeightSum_def]

/-- The point weight sum over a singleton `{P}` is `μ P`. -/
@[simp, grind =]
theorem pointWeightSum_singleton (μ : ℙ K V → ℤ) (P : ℙ K V) :
    pointWeightSum μ ({P} : Set (ℙ K V)) = μ P := by
  classical
  rw [pointWeightSum_def, finsum_eq_single _ P (fun R hR ↦ by simp [hR])]; simp

/-- Inserting a fresh point `P ∉ X` adds `μ P` to `pointWeightSum μ X`. -/
theorem pointWeightSum_insert [Finite (ℙ K V)] (μ : ℙ K V → ℤ) {X : Set (ℙ K V)}
    {P : ℙ K V} (hPX : P ∉ X) : pointWeightSum μ (insert P X) = μ P + pointWeightSum μ X := by
  classical
  cases nonempty_fintype (ℙ K V)
  rw [pointWeightSum_eq_sum_filter, pointWeightSum_eq_sum_filter,
    show Finset.univ.filter (· ∈ insert P X) = insert P (Finset.univ.filter (· ∈ X)) by ext; simp,
    Finset.sum_insert (by simpa using hPX)]

/-- For `Y ⊆ X` in a finite projective space,
`pointWeightSum μ (X \ Y) = pointWeightSum μ X - pointWeightSum μ Y`. -/
theorem pointWeightSum_sdiff [Finite (ℙ K V)] (μ : ℙ K V → ℤ) {X Y : Set (ℙ K V)}
    (hYX : Y ⊆ X) : pointWeightSum μ (X \ Y) = pointWeightSum μ X - pointWeightSum μ Y := by
  classical
  cases nonempty_fintype (ℙ K V)
  rw [pointWeightSum_eq_sum_filter, pointWeightSum_eq_sum_filter, pointWeightSum_eq_sum_filter]
  have hsub : Finset.univ.filter (· ∈ Y) ⊆ Finset.univ.filter (· ∈ X) := fun R hR ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢; exact hYX hR
  rw [show Finset.univ.filter (· ∈ X \ Y) =
    Finset.univ.filter (· ∈ X) \ Finset.univ.filter (· ∈ Y) by ext; simp]
  linarith [Finset.sum_sdiff hsub (f := μ)]

/-- Partition identity `pointWeightSum μ (X ∩ Y) + pointWeightSum μ (X \ Y) = pointWeightSum μ X`
on a finite projective space. -/
theorem pointWeightSum_inter_add_sdiff [Finite (ℙ K V)] (μ : ℙ K V → ℤ)
    (X Y : Set (ℙ K V)) :
    pointWeightSum μ (X ∩ Y) + pointWeightSum μ (X \ Y) = pointWeightSum μ X := by
  have h := pointWeightSum_sdiff μ (X := X) (Y := X ∩ Y) Set.inter_subset_left
  have hsdiff : X \ (X ∩ Y) = X \ Y := by ext R; simp
  rw [hsdiff] at h; linarith

/-- Additivity of `pointWeightSum` over a pairwise disjoint indexed family of sets. -/
theorem pointWeightSum_biUnion {ι : Type*} [Finite ι] [Finite (ℙ K V)]
    (μ : ℙ K V → ℤ) {S : Set ι} {f : ι → Set (ℙ K V)}
    (hdisj : S.PairwiseDisjoint f) :
    pointWeightSum μ (⋃ i ∈ S, f i) =
      let _ := Fintype.ofFinite S
      ∑ i ∈ S.toFinset, pointWeightSum μ (f i) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype (ℙ K V)
  rw [pointWeightSum_eq_sum_filter, sum_toFinset_ofFinite_eq_filter]
  have hbi : Finset.univ.filter (· ∈ ⋃ i ∈ S, f i) =
      (Finset.univ.filter (· ∈ S)).biUnion (fun i ↦ Finset.univ.filter (· ∈ f i)) := by
    ext P; simp
  have hdisj' : ((Finset.univ.filter (· ∈ S) : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ Finset.univ.filter (· ∈ f i)) := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hPa hPb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hPa hPb
    exact (Set.disjoint_left.mp (hdisj ha hb hne)) hPa hPb
  rw [hbi, Finset.sum_biUnion hdisj']
  exact Finset.sum_congr rfl fun i _ ↦ (pointWeightSum_eq_sum_filter μ (f i)).symm

private lemma pointWeightSum_pair [Finite (ℙ K V)] (μ : ℙ K V → ℤ) {P R : ℙ K V}
    (hPR : P ≠ R) : pointWeightSum μ ({P, R} : Set (ℙ K V)) = μ P + μ R := by
  rw [pointWeightSum_insert μ (by simpa using hPR), pointWeightSum_singleton]

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    ((Finset.univ.filter (· ∈ S)).card : ℤ) = (S.ncard : ℤ) := by
  classical
  rw [Set.ncard_eq_toFinset_card' S]
  congr 2; ext a; simp

end DivisionRingWeight

section FieldWeight

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `μ` vanishes off `projectiveQuadric Q`, then `pointWeightSum μ X` equals
`pointWeightSum μ (X ∩ projectiveQuadric Q)`. -/
theorem pointWeightSum_eq_inter_quadric {Q : QuadraticForm K V} {μ : ℙ K V → ℤ}
    (hμ : ∀ P ∉ projectiveQuadric Q, μ P = 0) (X : Set (ℙ K V)) :
    pointWeightSum μ X = pointWeightSum μ (X ∩ projectiveQuadric Q) := by
  classical
  rw [pointWeightSum_def, pointWeightSum_def]
  congr 1; ext P
  by_cases hPQ : P ∈ projectiveQuadric Q <;> by_cases hPX : P ∈ X <;> simp [hPQ, hPX, hμ]

/-- If `μ` vanishes off `projectiveQuadric Q`, then `weightedNormSq μ` equals the sum of `(μ P)^2`
over `projectiveQuadric Q`. -/
theorem weightedNormSq_eq_pointWeightSum_quadric {Q : QuadraticForm K V} {μ : ℙ K V → ℤ}
    (hμ : ∀ P ∉ projectiveQuadric Q, μ P = 0) :
    weightedNormSq μ = pointWeightSum (fun P ↦ (μ P) ^ 2) (projectiveQuadric Q) := by
  classical
  rw [weightedNormSq_def, pointWeightSum_def]
  congr 1; ext P
  by_cases hPQ : P ∈ projectiveQuadric Q <;> simp [hPQ, hμ]

end FieldWeight

end WeightSum

/-! ### 2. Weighted $m$-ovoids and polar subspace identities -/

section WeightedMOvoid

/-- A function `μ : ℙ F V → ℤ` is a *weighted $m$-ovoid* of `Q` of rank `r` if `μ` vanishes off
`projectiveQuadric Q` and every point `P ∈ projectiveQuadric Q` satisfies
`pointWeightSum μ P^\perp + q^r * μ P = m * (q^r + 1)` where `q = Nat.card F`. -/
def IsWeightedMOvoid {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (r : ℕ) (μ : ℙ F V → ℤ) (m : ℤ) : Prop :=
  (∀ P ∉ projectiveQuadric Q, μ P = 0) ∧
  (∀ P ∈ projectiveQuadric Q,
    pointWeightSum μ (pointPolarHyperplane Q P : Set (ℙ F V)) +
      (Nat.card F : ℤ) ^ r * μ P = m * ((Nat.card F : ℤ) ^ r + 1))

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsWeightedMOvoid`. -/
theorem isWeightedMOvoid_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (r : ℕ) (μ : ℙ F V → ℤ) (m : ℤ) :
    IsWeightedMOvoid Q r μ m =
      ((∀ P ∉ projectiveQuadric Q, μ P = 0) ∧
      (∀ P ∈ projectiveQuadric Q,
        pointWeightSum μ (pointPolarHyperplane Q P : Set (ℙ F V)) +
          (Nat.card F : ℤ) ^ r * μ P = m * ((Nat.card F : ℤ) ^ r + 1))) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsWeightedMOvoid`. -/
@[simp, grind =]
theorem isWeightedMOvoid_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ} :
    IsWeightedMOvoid Q r μ m ↔
      (∀ P ∉ projectiveQuadric Q, μ P = 0) ∧
      (∀ P ∈ projectiveQuadric Q,
        pointWeightSum μ (pointPolarHyperplane Q P : Set (ℙ F V)) +
          (Nat.card F : ℤ) ^ r * μ P = m * ((Nat.card F : ℤ) ^ r + 1)) := Iff.rfl

private lemma finite_proj_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (ℙ F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  exact Quotient.finite _

private lemma finite_subspace_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (Projectivization.Subspace F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma submodule_sup_subspace {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (S₁ S₂ : Projectivization.Subspace K V) : (S₁ ⊔ S₂).submodule = S₁.submodule ⊔ S₂.submodule :=
  le_antisymm (by
    have hle : S₁ ⊔ S₂ ≤ (S₁.submodule ⊔ S₂.submodule).projectivization :=
      sup_le ((Subspace.submodule.map_rel_iff).mp
        (le_sup_left.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
        ((Subspace.submodule.map_rel_iff).mp
          (le_sup_right.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
    simpa only [Subspace.submodule.apply_symm_apply] using Subspace.submodule.monotone hle)
    (sup_le (Subspace.submodule.monotone le_sup_left) (Subspace.submodule.monotone le_sup_right))

private lemma sub_one_mul_div_pow_sub_one_int {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ((q : ℤ) - 1) * (((q ^ k - 1) / (q - 1) : ℕ) : ℤ) = (q : ℤ) ^ k - 1 := by
  have h : ((q - 1 : ℕ) : ℤ) * (((q ^ k - 1) / (q - 1) : ℕ) : ℤ) = ((q ^ k - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 k)
  rwa [Nat.cast_sub hq, Nat.cast_sub (Nat.one_le_pow k q hq), Nat.cast_one, Nat.cast_pow] at h

private lemma sub_one_mul_ellipticQuadricCard_int {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ((q : ℤ) - 1) * (ellipticQuadricCard q r : ℤ) =
      ((q : ℤ) ^ r - 1) * ((q : ℤ) ^ (r + 1) + 1) := by
  have h := sub_one_mul_ellipticQuadricCard q r
  zify [hq, Nat.one_le_pow r q hq] at h
  exact h

private lemma int_pow_eq_mul_pred (q : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    q ^ r = q * q ^ (r - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']

private lemma sum_filter_pointWeightSum_pointPolarHyperplane
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype (ℙ F V)]
    (Q : QuadraticForm F V) (μ : ℙ F V → ℤ) (S : Set (ℙ F V)) [DecidablePred (· ∈ S)] :
    (∑ R ∈ Finset.univ.filter (· ∈ S), pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
      ∑ P : ℙ F V, μ P * ((S ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ) := by
  classical
  calc
    ∑ R ∈ Finset.univ.filter (· ∈ S), pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))
        = ∑ R ∈ Finset.univ.filter (· ∈ S), ∑ P : ℙ F V,
            (if P ∈ (pointPolarHyperplane Q R : Set (ℙ F V)) then μ P else 0) :=
          Finset.sum_congr rfl fun R _ ↦
            pointWeightSum_eq_sum_univ_ite μ (pointPolarHyperplane Q R : Set (ℙ F V))
    _ = ∑ P : ℙ F V, ∑ R ∈ Finset.univ.filter (· ∈ S),
          (if R ∈ (pointPolarHyperplane Q P : Set (ℙ F V)) then μ P else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
          simp only [SetLike.mem_coe, mem_pointPolarHyperplane_iff, arePolarOrthogonal_comm]
    _ = ∑ P : ℙ F V, μ P * ((S ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter,
            ← card_filter_eq_ncard (S ∩ (pointPolarHyperplane Q P : Set (ℙ F V)))]
          congr 2

/-- **Lemma 2.1(a)**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q` of rank `r ≥ 1`
over `F` of cardinality `q`, `pointWeightSum μ (projectiveQuadric Q) = m * (q ^ (r + 1) + 1)`. -/
theorem IsWeightedMOvoid.pointWeightSum_quadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    pointWeightSum μ (projectiveQuadric Q) = m * ((Nat.card F : ℤ) ^ (r + 1) + 1) := by
  classical
  have := finite_proj_of_elliptic hQ
  cases nonempty_fintype (ℙ F V)
  let q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hswap := sum_filter_pointWeightSum_pointPolarHyperplane Q μ (projectiveQuadric Q)
  have hLHS :
      (∑ R ∈ Finset.univ.filter (· ∈ projectiveQuadric Q),
          pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
        (ellipticQuadricCard q r : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
          (q : ℤ) ^ r * pointWeightSum μ (projectiveQuadric Q) := by
    have hsum :
        (∑ R ∈ Finset.univ.filter (· ∈ projectiveQuadric Q),
            pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
          ∑ R ∈ Finset.univ.filter (· ∈ projectiveQuadric Q),
            (m * ((q : ℤ) ^ r + 1) - (q : ℤ) ^ r * μ R) :=
      Finset.sum_congr rfl fun R hR ↦ by linarith [hμ.2 R (Finset.mem_filter.mp hR).2]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_eq_ncard (projectiveQuadric Q), ncard_projectiveQuadric hQ,
      ← Finset.mul_sum, ← pointWeightSum_eq_sum_filter]
  have hRHS :
      (∑ P : ℙ F V, μ P *
          ((projectiveQuadric Q ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
        (1 + (q : ℤ) * (ellipticQuadricCard q (r - 1) : ℤ)) *
          pointWeightSum μ (projectiveQuadric Q) := by
    have hsum :
        (∑ P : ℙ F V, μ P *
            ((projectiveQuadric Q ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
          ∑ P : ℙ F V, (if P ∈ projectiveQuadric Q then μ P else 0) *
              (1 + (q : ℤ) * (ellipticQuadricCard q (r - 1) : ℤ)) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      split_ifs with hPQ
      · rw [Set.inter_comm, ncard_pointPolarHyperplane_inter_projectiveQuadric hQ hr hPQ]
        push_cast; rfl
      · rw [hμ.1 P hPQ, zero_mul, zero_mul]
    rw [hsum, ← Finset.sum_mul, mul_comm, ← pointWeightSum_eq_sum_univ_ite]
  have heq :
      ((q : ℤ) ^ r + (q : ℤ) * (ellipticQuadricCard q (r - 1) : ℤ) + 1) *
          pointWeightSum μ (projectiveQuadric Q) =
        (ellipticQuadricCard q r : ℤ) * (m * ((q : ℤ) ^ r + 1)) := by
    linarith [hswap, hLHS, hRHS]
  have hsub_r := int_pow_eq_mul_pred (q : ℤ) hr
  have hcard_r := sub_one_mul_ellipticQuadricCard_int (by omega : 1 ≤ q) r
  have hcard_r1 := sub_one_mul_ellipticQuadricCard_int (by omega : 1 ≤ q) (r - 1)
  rw [Nat.sub_add_cancel hr] at hcard_r1
  have hpoly :
      ((q : ℤ) ^ r - 1) * ((q : ℤ) ^ r + 1) * pointWeightSum μ (projectiveQuadric Q) =
        ((q : ℤ) ^ r - 1) * ((q : ℤ) ^ r + 1) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by
    linear_combination congrArg (((q : ℤ) - 1) * ·) heq -
      pointWeightSum μ (projectiveQuadric Q) * (q : ℤ) * hcard_r1 +
      ((q : ℤ) ^ r + 1) * pointWeightSum μ (projectiveQuadric Q) * hsub_r +
      (m * ((q : ℤ) ^ r + 1)) * hcard_r
  have hne : ((q : ℤ) ^ r - 1) * ((q : ℤ) ^ r + 1) ≠ 0 := by
    have hqr : (2 : ℤ) ≤ (q : ℤ) ^ r := by exact_mod_cast le_trans hq (Nat.le_self_pow (by omega) q)
    nlinarith
  exact mul_left_cancel₀ hne hpoly

/-- Total weight over `Set.univ` for a weighted `m`-ovoid of rank `r ≥ 1`. -/
theorem IsWeightedMOvoid.pointWeightSum_univ
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    pointWeightSum μ (Set.univ : Set (ℙ F V)) = m * ((Nat.card F : ℤ) ^ (r + 1) + 1) := by
  rw [pointWeightSum_eq_inter_quadric hμ.1, Set.univ_inter]
  exact hμ.pointWeightSum_quadric hQ hr

/-- **Lemma 2.1(b)**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q` of rank `r ≥ 1`
and every non-tangent hyperplane `H`, `pointWeightSum μ H = m * (q ^ r + 1)`. -/
theorem IsWeightedMOvoid.pointWeightSum_nonTangentHyperplane
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H) :
    pointWeightSum μ (H : Set (ℙ F V)) = m * ((Nat.card F : ℤ) ^ r + 1) := by
  classical
  have := finite_proj_of_elliptic hQ
  cases nonempty_fintype (ℙ F V)
  let q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let S : Set (ℙ F V) := (H : Set (ℙ F V)) ∩ projectiveQuadric Q
  have hμH : pointWeightSum μ (H : Set (ℙ F V)) = pointWeightSum μ S :=
    pointWeightSum_eq_inter_quadric hμ.1 (H : Set (ℙ F V))
  have hswap := sum_filter_pointWeightSum_pointPolarHyperplane Q μ S
  have hLHS :
      (∑ R ∈ Finset.univ.filter (· ∈ S),
          pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
        (((q ^ (2 * r) - 1) / (q - 1) : ℕ) : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
          (q : ℤ) ^ r * pointWeightSum μ S := by
    have hsum :
        (∑ R ∈ Finset.univ.filter (· ∈ S),
            pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
          ∑ R ∈ Finset.univ.filter (· ∈ S), (m * ((q : ℤ) ^ r + 1) - (q : ℤ) ^ r * μ R) :=
      Finset.sum_congr rfl fun R hR ↦ by linarith [hμ.2 R (Finset.mem_filter.mp hR).2.2]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_eq_ncard S,
      ncard_nonTangentHyperplane_inter_projectiveQuadric hQ hr hH, ← Finset.mul_sum,
      ← pointWeightSum_eq_sum_filter]
  let a : ℕ := (q ^ (2 * r - 1) - 1) / (q - 1)
  let b : ℕ := ellipticQuadricCard q (r - 1)
  have hRHS :
      (∑ P : ℙ F V, μ P * ((S ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
        ((a : ℤ) - (b : ℤ)) * pointWeightSum μ S + (b : ℤ) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by
    have hsplit :
        (∑ P : ℙ F V, μ P * ((S ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
          (∑ P : ℙ F V, (if P ∈ S then μ P else 0) * (a : ℤ)) +
          (∑ P : ℙ F V, (if P ∈ projectiveQuadric Q \ (H : Set (ℙ F V)) then μ P else 0) *
            (b : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases hPQ : P ∈ projectiveQuadric Q
      · have hinter : S ∩ (pointPolarHyperplane Q P : Set (ℙ F V)) =
            (H : Set (ℙ F V)) ∩ (pointPolarHyperplane Q P : Set (ℙ F V)) ∩
              projectiveQuadric Q := by
          ext R; simp only [S, Set.mem_inter_iff]; tauto
        by_cases hPH : P ∈ H
        · have h1 : P ∈ S := ⟨hPH, hPQ⟩
          have h2 : P ∉ projectiveQuadric Q \ (H : Set (ℙ F V)) := fun h ↦ h.2 hPH
          simp only [h1, ↓reduceIte, h2, zero_mul, add_zero, hinter]
          rw [ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_mem hQ hr hH hPQ hPH]
        · have h1 : P ∉ S := fun h ↦ hPH h.1
          have h2 : P ∈ projectiveQuadric Q \ (H : Set (ℙ F V)) := ⟨hPQ, hPH⟩
          simp only [h1, ↓reduceIte, h2, zero_mul, zero_add, hinter]
          rw [ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem
            hQ hr hH hPQ hPH]
      · have h1 : P ∉ S := fun h ↦ hPQ h.2
        have h2 : P ∉ projectiveQuadric Q \ (H : Set (ℙ F V)) := fun h ↦ hPQ h.1
        simp [h1, h2, hμ.1 P hPQ]
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, ← pointWeightSum_eq_sum_univ_ite,
      ← pointWeightSum_eq_sum_univ_ite]
    have hpart := pointWeightSum_inter_add_sdiff μ (projectiveQuadric Q) (H : Set (ℙ F V))
    rw [Set.inter_comm] at hpart
    have hQ_card := hμ.pointWeightSum_quadric hQ hr
    change pointWeightSum μ S + pointWeightSum μ (projectiveQuadric Q \ (H : Set (ℙ F V))) =
      pointWeightSum μ (projectiveQuadric Q) at hpart
    dsimp only [q] at *
    linear_combination (b : ℤ) * hpart + (b : ℤ) * hQ_card
  have heq :
      ((q : ℤ) ^ r + (a : ℤ) - (b : ℤ)) * pointWeightSum μ S =
        (((q ^ (2 * r) - 1) / (q - 1) : ℕ) : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
          (b : ℤ) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by
    linarith [hswap, hLHS, hRHS]
  have h1 : 1 ≤ q := by omega
  have h2r_id := sub_one_mul_div_pow_sub_one_int h1 (2 * r)
  have ha_id := sub_one_mul_div_pow_sub_one_int h1 (2 * r - 1)
  have hb_id := sub_one_mul_ellipticQuadricCard_int h1 (r - 1)
  rw [Nat.sub_add_cancel hr] at hb_id
  have hpow_r := int_pow_eq_mul_pred (q : ℤ) hr
  have hpow_2r1 : (q : ℤ) ^ (2 * r - 1) = (q : ℤ) ^ (r - 1) * (q : ℤ) ^ r := by
    rw [← pow_add, show (r - 1) + r = 2 * r - 1 by omega]
  have hpow_2r : (q : ℤ) ^ (2 * r) = (q : ℤ) ^ r * (q : ℤ) ^ r := by
    rw [← pow_add, show r + r = 2 * r by omega]
  have hpow_r1 : (q : ℤ) ^ (r + 1) = (q : ℤ) * (q : ℤ) ^ r := by ring
  have hmul := congrArg (((q : ℤ) - 1) * ·) heq
  have hpoly :
      ((q : ℤ) - 1) * ((q : ℤ) ^ (r - 1) * ((q : ℤ) + 1)) * pointWeightSum μ S =
        ((q : ℤ) - 1) * ((q : ℤ) ^ (r - 1) * ((q : ℤ) + 1)) * (m * ((q : ℤ) ^ r + 1)) := by
    calc
      ((q : ℤ) - 1) * ((q : ℤ) ^ (r - 1) * ((q : ℤ) + 1)) * pointWeightSum μ S
          = (((q : ℤ) - 1) * (q : ℤ) ^ r + ((q : ℤ) ^ (2 * r - 1) - 1) -
              ((q : ℤ) ^ (r - 1) - 1) * ((q : ℤ) ^ r + 1)) * pointWeightSum μ S := by
              rw [hpow_2r1, hpow_r]; ring
      _ = ((q : ℤ) - 1) * (((q : ℤ) ^ r + (a : ℤ) - (b : ℤ)) * pointWeightSum μ S) := by
            rw [← ha_id, ← hb_id]; ring
      _ = ((q : ℤ) - 1) * ((((q ^ (2 * r) - 1) / (q - 1) : ℕ) : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
            (b : ℤ) * (m * ((q : ℤ) ^ (r + 1) + 1))) := hmul
      _ = (((q : ℤ) - 1) * (((q ^ (2 * r) - 1) / (q - 1) : ℕ) : ℤ)) * (m * ((q : ℤ) ^ r + 1)) -
            (((q : ℤ) - 1) * (b : ℤ)) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by ring
      _ = ((q : ℤ) - 1) * ((q : ℤ) ^ (r - 1) * ((q : ℤ) + 1)) * (m * ((q : ℤ) ^ r + 1)) := by
            rw [h2r_id, hb_id, hpow_2r, hpow_r1, hpow_r]; ring
  have hne : ((q : ℤ) - 1) * ((q : ℤ) ^ (r - 1) * ((q : ℤ) + 1)) ≠ 0 := by
    have hq_ge : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have hpow_pos : (1 : ℤ) ≤ (q : ℤ) ^ (r - 1) := by exact_mod_cast Nat.one_le_pow (r - 1) q h1
    exact mul_ne_zero (by omega) (mul_ne_zero (by omega) (by omega))
  rw [hμH]
  exact mul_left_cancel₀ hne hpoly

/-- **Lemma 2.1(c) (cleared-denominator form)**: for any weighted `m`-ovoid `μ` of an elliptic
quadric `Q` of rank `r ≥ 1` and any projective subspace `L : Subspace F V` with
`d := Module.finrank F L.submodule`,
`q^d * pointWeightSum μ L^\perp + q^(r+1) * pointWeightSum μ L = m * (q^d + q^(r+1))`. -/
theorem IsWeightedMOvoid.pointWeightSum_polarSubspace_cleared
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    (L : Projectivization.Subspace F V) :
    (Nat.card F : ℤ) ^ Module.finrank F L.submodule *
        pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) +
      (Nat.card F : ℤ) ^ (r + 1) * pointWeightSum μ (L : Set (ℙ F V)) =
      m * ((Nat.card F : ℤ) ^ Module.finrank F L.submodule + (Nat.card F : ℤ) ^ (r + 1)) := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have := finite_proj_of_elliptic hQ
  cases nonempty_fintype (ℙ F V)
  let q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let d : ℕ := Module.finrank F L.submodule
  have hd_le : d ≤ 2 * r + 2 := (Submodule.finrank_le L.submodule).trans_eq hQ.finrank_eq
  by_cases hd_top : d = 2 * r + 2
  · have hL_top : L = ⊤ := Subspace.submodule.injective <|
      (Submodule.eq_top_of_finrank_eq (hd_top.trans hQ.finrank_eq.symm)).trans
        Subspace.submodule.map_top.symm
    have hpol_bot : polarSubspace Q L = ⊥ := by
      have hdim_pol : Module.finrank F (polarSubspace Q L).submodule = 0 := by
        have h := finrank_add_finrank_polarSubmodule hQ.ker_polarBilin_eq_bot L.submodule
        rw [← submodule_polarSubspace, hQ.finrank_eq] at h
        change d + Module.finrank F (polarSubspace Q L).submodule = 2 * r + 2 at h; omega
      exact Subspace.submodule.injective
        ((Submodule.finrank_eq_zero.mp hdim_pol).trans Subspace.submodule.map_bot.symm)
    change (q : ℤ) ^ d * pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) +
      (q : ℤ) ^ (r + 1) * pointWeightSum μ (L : Set (ℙ F V)) =
      m * ((q : ℤ) ^ d + (q : ℤ) ^ (r + 1))
    rw [hd_top, hpol_bot, hL_top, Subspace.bot_coe, Subspace.coe_top, pointWeightSum_empty,
      hμ.pointWeightSum_univ hQ hr]
    ring
  have hd_lt : d ≤ 2 * r + 1 := by omega
  have hpol_dim : Module.finrank F (polarSubspace Q L).submodule = 2 * r + 2 - d := by
    have h := finrank_add_finrank_polarSubmodule hQ.ker_polarBilin_eq_bot L.submodule
    rw [← submodule_polarSubspace, hQ.finrank_eq] at h
    change d + Module.finrank F (polarSubspace Q L).submodule = 2 * r + 2 at h; omega
  have hswap := sum_filter_pointWeightSum_pointPolarHyperplane Q μ (polarSubspace Q L : Set (ℙ F V))
  have hLHS :
      (∑ R ∈ Finset.univ.filter (· ∈ (polarSubspace Q L : Set (ℙ F V))),
          pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
        ((polarSubspace Q L : Set (ℙ F V)).ncard : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
          (q : ℤ) ^ r * pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) := by
    have hsum :
        (∑ R ∈ Finset.univ.filter (· ∈ (polarSubspace Q L : Set (ℙ F V))),
            pointWeightSum μ (pointPolarHyperplane Q R : Set (ℙ F V))) =
          ∑ R ∈ Finset.univ.filter (· ∈ (polarSubspace Q L : Set (ℙ F V))),
            (m * ((q : ℤ) ^ r + 1) - (q : ℤ) ^ r * μ R) := by
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hRQ : R ∈ projectiveQuadric Q
      · linarith [hμ.2 R hRQ]
      · have hnt : IsNonTangentHyperplane Q (pointPolarHyperplane Q R) :=
          (isNonTangentHyperplane_iff_exists_notMem hQ.ker_polarBilin_eq_bot).mpr ⟨R, hRQ, rfl⟩
        rw [hμ.pointWeightSum_nonTangentHyperplane hQ hr hnt, hμ.1 R hRQ, mul_zero, sub_zero]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_eq_ncard (polarSubspace Q L : Set (ℙ F V)), ← Finset.mul_sum,
      ← pointWeightSum_eq_sum_filter]
  let n₁ : ℕ := (polarSubspace Q L : Set (ℙ F V)).ncard
  let n₀ : ℕ := (q ^ (2 * r + 1 - d) - 1) / (q - 1)
  have hRHS :
      (∑ P : ℙ F V, μ P * (((polarSubspace Q L : Set (ℙ F V)) ∩
          (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
        ((n₁ : ℤ) - (n₀ : ℤ)) * pointWeightSum μ (L : Set (ℙ F V)) +
          (n₀ : ℤ) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by
    have hcard_inter : ∀ P : ℙ F V,
        ((polarSubspace Q L : Set (ℙ F V)) ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard =
          if P ∈ L then n₁ else n₀ := fun P ↦ by
      have hsub_eq :
          (polarSubspace Q L : Set (ℙ F V)) ∩ (pointPolarHyperplane Q P : Set (ℙ F V)) =
            (polarSubspace Q (L ⊔ Subspace.span {P}) : Set (ℙ F V)) := by
        rw [polarSubspace_sup, ← pointPolarHyperplane_def, Subspace.coe_inf]
      rw [hsub_eq, ← Nat.card_coe_set_eq, Subspace.card_eq_pow_finrank_sub_one_div]
      split_ifs with hP
      · rw [sup_eq_left.mpr (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hP)),
          ← Subspace.card_eq_pow_finrank_sub_one_div, Nat.card_coe_set_eq]
      · have hPrep : P.rep ∉ L.submodule := fun hmem ↦
          hP (P.mk_rep ▸ (Subspace.mem_submodule_iff L P.rep_ne_zero).mp hmem)
        have hsup_dim : Module.finrank F (L ⊔ Subspace.span {P}).submodule = d + 1 := by
          rw [submodule_sup_subspace, Subspace.submodule_span_singleton, P.submodule_eq]
          exact Submodule.finrank_sup_span_singleton hPrep
        have h := finrank_add_finrank_polarSubmodule hQ.ker_polarBilin_eq_bot
          (L ⊔ Subspace.span {P}).submodule
        rw [← submodule_polarSubspace, hQ.finrank_eq, hsup_dim] at h
        rw [show Module.finrank F (polarSubspace Q (L ⊔ Subspace.span {P})).submodule =
          2 * r + 1 - d by omega]
    have hsum :
        (∑ P : ℙ F V, μ P * (((polarSubspace Q L : Set (ℙ F V)) ∩
            (pointPolarHyperplane Q P : Set (ℙ F V))).ncard : ℤ)) =
          (∑ P : ℙ F V, (if P ∈ (L : Set (ℙ F V)) then μ P else 0) * ((n₁ : ℤ) - (n₀ : ℤ))) +
            (∑ P : ℙ F V, μ P * (n₀ : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [hcard_inter P]
      by_cases hP : P ∈ L
      · have hP' : P ∈ (L : Set (ℙ F V)) := hP; simp only [hP, hP', ↓reduceIte]; ring
      · have hP' : P ∉ (L : Set (ℙ F V)) := hP; simp only [hP, hP', ↓reduceIte, zero_mul, zero_add]
    have huniv : (∑ P : ℙ F V, μ P) = pointWeightSum μ (Set.univ : Set (ℙ F V)) := by
      symm; simpa using pointWeightSum_eq_sum_univ_ite μ (Set.univ : Set (ℙ F V))
    rw [hsum, ← Finset.sum_mul, ← Finset.sum_mul, ← pointWeightSum_eq_sum_univ_ite,
      huniv, hμ.pointWeightSum_univ hQ hr]
    ring
  have heq :
      (n₁ : ℤ) * (m * ((q : ℤ) ^ r + 1)) -
          (q : ℤ) ^ r * pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) =
        ((n₁ : ℤ) - (n₀ : ℤ)) * pointWeightSum μ (L : Set (ℙ F V)) +
          (n₀ : ℤ) * (m * ((q : ℤ) ^ (r + 1) + 1)) := by linarith [hswap, hLHS, hRHS]
  have h1 : 1 ≤ q := by omega
  have hn₁_id : ((q : ℤ) - 1) * (n₁ : ℤ) = (q : ℤ) ^ (2 * r + 2 - d) - 1 := by
    have h := Subspace.sub_one_mul_card_eq_pow_finrank_sub_one (polarSubspace Q L)
    rw [Nat.card_coe_set_eq, hpol_dim] at h
    have h1' : 1 ≤ Nat.card F := h1
    zify [h1', Nat.one_le_pow (2 * r + 2 - d) (Nat.card F) h1'] at h; exact h
  have hn₀_id := sub_one_mul_div_pow_sub_one_int h1 (2 * r + 1 - d)
  have hpow_2r2 : (q : ℤ) ^ d * (q : ℤ) ^ (2 * r + 2 - d) = (q : ℤ) ^ (2 * r + 2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hpow_2r1 : (q : ℤ) ^ d * (q : ℤ) ^ (2 * r + 1 - d) = (q : ℤ) ^ (2 * r + 1) := by
    rw [← pow_add, Nat.add_sub_of_le hd_lt]
  have hpow_succ : (q : ℤ) ^ (2 * r + 2 - d) = (q : ℤ) * (q : ℤ) ^ (2 * r + 1 - d) := by
    rw [show 2 * r + 2 - d = (2 * r + 1 - d) + 1 by omega, pow_succ']
  have hpow_e1 : (q : ℤ) ^ (2 * r + 2) = (q : ℤ) * (q : ℤ) ^ (2 * r + 1) := by ring
  have hpow_e2 : (q : ℤ) ^ (2 * r + 1) = (q : ℤ) ^ r * (q : ℤ) ^ (r + 1) := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
  have hpoly :
      ((q : ℤ) - 1) * (q : ℤ) ^ r *
          ((q : ℤ) ^ d * pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) +
            (q : ℤ) ^ (r + 1) * pointWeightSum μ (L : Set (ℙ F V))) =
        ((q : ℤ) - 1) * (q : ℤ) ^ r * (m * ((q : ℤ) ^ d + (q : ℤ) ^ (r + 1))) := by
    linear_combination -congrArg (fun z ↦ (q : ℤ) ^ d * (((q : ℤ) - 1) * z)) heq +
      (q : ℤ) ^ d * (m * ((q : ℤ) ^ r + 1)) * hn₁_id -
      (q : ℤ) ^ d * pointWeightSum μ (L : Set (ℙ F V)) * hn₁_id +
      (q : ℤ) ^ d * (pointWeightSum μ (L : Set (ℙ F V)) - m * ((q : ℤ) ^ (r + 1) + 1)) *
        hn₀_id -
      (q : ℤ) ^ d * pointWeightSum μ (L : Set (ℙ F V)) * hpow_succ +
      (m * ((q : ℤ) ^ r + 1)) * hpow_2r2 -
      ((q : ℤ) - 1) * pointWeightSum μ (L : Set (ℙ F V)) * hpow_2r1 -
      (m * ((q : ℤ) ^ (r + 1) + 1)) * hpow_2r1 +
      ((q : ℤ) - 1) * pointWeightSum μ (L : Set (ℙ F V)) * hpow_e2 +
      m * hpow_e1 + ((q : ℤ) - 1) * m * (q : ℤ) ^ d * hpow_e2 -
      ((q : ℤ) - 1) * (q : ℤ) ^ r * m * hpow_e2 +
      m * ((q : ℤ) ^ r + 1) * hpow_e1 - m * hpow_e1
  have hne : ((q : ℤ) - 1) * (q : ℤ) ^ r ≠ 0 := by
    have hq_ge : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have hpow_pos : (1 : ℤ) ≤ (q : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r q h1
    exact mul_ne_zero (by omega) (by omega)
  exact mul_left_cancel₀ hne hpoly

/-- **Lemma 2.1(c) (integer form)**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q`
of rank `r ≥ 1` and any projective `j`-space `L` (`Module.finrank F L.submodule = j + 1`) with
`j ≤ r`, `pointWeightSum μ L^\perp + q^(r - j) * pointWeightSum μ L = m * (q^(r - j) + 1)`. -/
theorem IsWeightedMOvoid.pointWeightSum_polarSubspace_int
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {j : ℕ} (hj : j ≤ r) {L : Projectivization.Subspace F V}
    (hL : Module.finrank F L.submodule = j + 1) :
    pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) +
      (Nat.card F : ℤ) ^ (r - j) * pointWeightSum μ (L : Set (ℙ F V)) =
      m * ((Nat.card F : ℤ) ^ (r - j) + 1) := by
  have hcl := hμ.pointWeightSum_polarSubspace_cleared hQ hr L
  rw [hL] at hcl
  have hpow : (Nat.card F : ℤ) ^ (r + 1) =
      (Nat.card F : ℤ) ^ (j + 1) * (Nat.card F : ℤ) ^ (r - j) := by
    rw [← pow_add, show j + 1 + (r - j) = r + 1 by omega]
  rw [hpow] at hcl
  have hq : 0 < (Nat.card F : ℤ) := by exact_mod_cast Finite.card_pos (α := F)
  refine mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne') ?_
  linarith [hcl]

/-- **Lemma 2.1(c) (rational form)**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q`
of rank `r ≥ 1` and any projective `j`-space `L` (`Module.finrank F L.submodule = j + 1`),
`pointWeightSum μ L^\perp + q^(r - j : ℤ) * pointWeightSum μ L = m * (q^(r - j : ℤ) + 1)`
in `ℚ`. -/
theorem IsWeightedMOvoid.pointWeightSum_polarSubspace_rat
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {j : ℕ} {L : Projectivization.Subspace F V} (hL : Module.finrank F L.submodule = j + 1) :
    (pointWeightSum μ (polarSubspace Q L : Set (ℙ F V)) : ℚ) +
      (Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) * (pointWeightSum μ (L : Set (ℙ F V)) : ℚ) =
      (m : ℚ) * ((Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) + 1) := by
  have hcl := hμ.pointWeightSum_polarSubspace_cleared hQ hr L
  rw [hL] at hcl
  have hclq : (Nat.card F : ℚ) ^ (j + 1) * (pointWeightSum μ (polarSubspace Q L : Set _) : ℚ) +
      (Nat.card F : ℚ) ^ (r + 1) * (pointWeightSum μ (L : Set (ℙ F V)) : ℚ) =
      (m : ℚ) * ((Nat.card F : ℚ) ^ (j + 1) + (Nat.card F : ℚ) ^ (r + 1)) := by exact_mod_cast hcl
  have hq : (Nat.card F : ℚ) ≠ 0 := by exact_mod_cast (Finite.card_pos (α := F)).ne'
  have hpow : (Nat.card F : ℚ) ^ (j + 1) * (Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) =
      (Nat.card F : ℚ) ^ (r + 1) := by
    rw [← zpow_natCast (Nat.card F : ℚ) (j + 1), ← zpow_add₀ hq,
      ← zpow_natCast (Nat.card F : ℚ) (r + 1)]
    congr 1; push_cast; ring
  refine mul_left_cancel₀ (pow_ne_zero (j + 1) hq) ?_
  calc
    (Nat.card F : ℚ) ^ (j + 1) * ((pointWeightSum μ (polarSubspace Q L : Set _) : ℚ) +
        (Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) * (pointWeightSum μ (L : Set (ℙ F V)) : ℚ))
        = (Nat.card F : ℚ) ^ (j + 1) * (pointWeightSum μ (polarSubspace Q L : Set _) : ℚ) +
          ((Nat.card F : ℚ) ^ (j + 1) * (Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ))) *
            (pointWeightSum μ (L : Set (ℙ F V)) : ℚ) := by ring
    _ = (m : ℚ) * ((Nat.card F : ℚ) ^ (j + 1) + (Nat.card F : ℚ) ^ (r + 1)) := by
          rw [hpow]; exact hclq
    _ = (Nat.card F : ℚ) ^ (j + 1) * ((m : ℚ) * ((Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) + 1)) := by
          rw [← hpow]; ring

end WeightedMOvoid

/-! ### 3. Quotient weight on `TangentQuotient` -/

section QuotientWeight

/-- The induced quotient weight `μ^\downarrow_{P₀} : ℙ F (TangentQuotient Q P₀) → ℤ`, sending
a point of `projectiveQuadric (quotientQuadricForm Q P₀ hP₀)` corresponding to a quadric line
`ℓ ∈ quadricLinesThrough Q P₀` to `pointWeightSum μ ℓ - μ P₀` (`= pointWeightSum μ (ℓ \ {P₀})`),
and `0` outside the quotient quadric. -/
noncomputable def quotientWeight {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (μ : ℙ F V → ℤ) (x : ℙ F (TangentQuotient Q P₀)) : ℤ := by
  classical
  exact if hx : x ∈ projectiveQuadric (quotientQuadricForm Q P₀ hP₀) then
    pointWeightSum μ (((quadricLinesThroughEquiv hP₀).symm ⟨x, hx⟩).1 : Set (ℙ F V)) - μ P₀
  else 0

/-- Definitional unfolding of `Papers.arxiv_2111_07350.quotientWeight`. -/
theorem quotientWeight_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (μ : ℙ F V → ℤ) (x : ℙ F (TangentQuotient Q P₀)) :
    quotientWeight hP₀ μ x = by
      classical
      exact if hx : x ∈ projectiveQuadric (quotientQuadricForm Q P₀ hP₀) then
        pointWeightSum μ (((quadricLinesThroughEquiv hP₀).symm ⟨x, hx⟩).1 : Set (ℙ F V)) - μ P₀
      else 0 := rfl

/-- Outside `projectiveQuadric (quotientQuadricForm Q P₀ hP₀)`, `quotientWeight` vanishes. -/
@[simp, grind =]
theorem quotientWeight_of_notMem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) (μ : ℙ F V → ℤ)
    {x : ℙ F (TangentQuotient Q P₀)}
    (hx : x ∉ projectiveQuadric (quotientQuadricForm Q P₀ hP₀)) :
    quotientWeight hP₀ μ x = 0 := by
  classical rw [quotientWeight_def]; simp [hx]

/-- Evaluating `quotientWeight` on the quotient point `quadricLinesThroughEquiv hP₀ ℓ` yields
`pointWeightSum μ ℓ.1 - μ P₀`. -/
theorem quotientWeight_quadricLinesThroughEquiv {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (μ : ℙ F V → ℤ) (ℓ : quadricLinesThrough Q P₀) :
    quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ) =
      pointWeightSum μ (ℓ.1 : Set (ℙ F V)) - μ P₀ := by
  classical
  have hx := (quadricLinesThroughEquiv hP₀ ℓ).2
  rw [quotientWeight_def]; simp only [hx, ↓reduceDIte]
  rw [(quadricLinesThroughEquiv hP₀).symm_apply_apply ℓ]

/-- In a finite projective space, `quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)` equals
`pointWeightSum μ (ℓ.1 \ {P₀})`. -/
theorem quotientWeight_quadricLinesThroughEquiv_eq_sdiff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite (ℙ F V)] {Q : QuadraticForm F V} {P₀ : ℙ F V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) (μ : ℙ F V → ℤ) (ℓ : quadricLinesThrough Q P₀) :
    quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ) =
      pointWeightSum μ ((ℓ.1 : Set (ℙ F V)) \ {P₀}) := by
  rw [quotientWeight_quadricLinesThroughEquiv,
    pointWeightSum_sdiff μ (Set.singleton_subset_iff.mpr (mem_quadricLinesThrough_iff.mp ℓ.2).2.1),
    pointWeightSum_singleton]

private lemma pairwiseDisjoint_sdiff_point_through {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {P₀ : ℙ F V} {S : Set (Projectivization.Subspace F V)}
    (hS : ∀ ℓ ∈ S, Module.finrank F ℓ.submodule = 2 ∧ P₀ ∈ ℓ) :
    S.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro R ⟨hR₁, hRP₀⟩ ⟨hR₂, _⟩
  apply hne
  have hjoin : ∀ ℓ ∈ S, R ∈ ℓ → joinLine P₀ R = ℓ := fun ℓ hℓ hR ↦
    Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
      (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨(hS ℓ hℓ).2, hR⟩))
      (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hRP₀), (hS ℓ hℓ).1])
  exact (hjoin ℓ₁ hℓ₁ hR₁).symm.trans (hjoin ℓ₂ hℓ₂ hR₂)

private lemma le_polarSubspace_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {L₁ L₂ : Projectivization.Subspace K V} :
    L₁ ≤ polarSubspace Q L₂ ↔ L₂ ≤ polarSubspace Q L₁ := by
  change (∀ x ∈ L₁, x ∈ polarSubspace Q L₂) ↔ (∀ y ∈ L₂, y ∈ polarSubspace Q L₁)
  simp only [mem_polarSubspace_iff]
  exact ⟨fun h x hx y hy ↦ arePolarOrthogonal_symm (h y hy x hx),
    fun h y hy x hx ↦ arePolarOrthogonal_symm (h x hx y hy)⟩

/-- **Lemma 2.2**: if `μ` is a weighted `m`-ovoid of an elliptic quadric `Q` of rank `r ≥ 1` and
`P₀ ∈ projectiveQuadric Q`, then `quotientWeight hP₀ μ` is a weighted `(m - μ P₀)`-ovoid of
`quotientQuadricForm Q P₀ hP₀` of rank `r - 1`. -/
theorem isWeightedMOvoid_quotientWeight
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    IsWeightedMOvoid (quotientQuadricForm Q P₀ hP₀) (r - 1)
      (quotientWeight hP₀ μ) (m - μ P₀) := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ hr hP₀
  have := finite_proj_of_elliptic hQ'
  cases nonempty_fintype (ℙ F V)
  cases nonempty_fintype (ℙ F (TangentQuotient Q P₀))
  refine ⟨fun x hx ↦ quotientWeight_of_notMem hP₀ μ hx, fun x hx ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · rw [Nat.sub_self] at hQ'
    exfalso
    exact x.rep_ne_zero ((isEllipticQuadricForm_zero_iff.mp hQ').2.2 x.rep
      (mem_projectiveQuadric_iff_rep.mp hx))
  · let ℓp := (quadricLinesThroughEquiv hP₀).symm ⟨x, hx⟩
    let ℓ : Projectivization.Subspace F V := ℓp.1
    have hℓ : ℓ ∈ quadricLinesThrough Q P₀ := ℓp.2
    have hℓ_info := mem_quadricLinesThrough_iff.mp hℓ
    have hx_eq : x = (quadricLinesThroughEquiv hP₀ ℓp : ℙ F (TangentQuotient Q P₀)) :=
      (congrArg Subtype.val ((quadricLinesThroughEquiv hP₀).apply_symm_apply ⟨x, hx⟩)).symm
    have hμ'x : quotientWeight hP₀ μ x = pointWeightSum μ (ℓ : Set (ℙ F V)) - μ P₀ := by
      rw [hx_eq, quotientWeight_quadricLinesThroughEquiv]
    let Q' := quotientQuadricForm Q P₀ hP₀
    let S : Set (Projectivization.Subspace F V) :=
      {ℓ₁ ∈ quadricLinesThrough Q P₀ | ℓ₁ ≤ polarSubspace Q ℓ}
    have hS_iff : ∀ (ℓ₁ : quadricLinesThrough Q P₀),
        (quadricLinesThroughEquiv hP₀ ℓ₁ : ℙ F (TangentQuotient Q P₀)) ∈
          pointPolarHyperplane Q' x ↔ ℓ₁.1 ≤ polarSubspace Q ℓ := fun ℓ₁ ↦ by
      rw [mem_pointPolarHyperplane_iff, arePolarOrthogonal_comm, hx_eq,
        coe_quadricLinesThroughEquiv_apply, coe_quadricLinesThroughEquiv_apply,
        tangentQuotientLineEquiv_arePolarOrthogonal_iff, le_polarSubspace_comm]
    have hsum_eq : pointWeightSum (quotientWeight hP₀ μ) (pointPolarHyperplane Q' x : Set _) =
        pointWeightSum μ (((polarSubspace Q ℓ : Set (ℙ F V)) ∩ projectiveQuadric Q) \ {P₀}) := by
      have hF :
          Finset.univ.filter (· ∈ projectiveQuadric Q' ∩ (pointPolarHyperplane Q' x : Set _)) =
            (Finset.univ.filter (· ∈ projectiveQuadric Q')).filter
              (· ∈ (pointPolarHyperplane Q' x : Set _)) := by
        ext y; simp
      rw [pointWeightSum_eq_inter_quadric (fun y hy ↦ quotientWeight_of_notMem hP₀ μ hy),
        Set.inter_comm, pointWeightSum_eq_sum_filter, hF, Finset.sum_filter,
        ← sum_subtype_eq_sum_filter, ← (quadricLinesThroughEquiv hP₀).sum_comp
          (fun y : projectiveQuadric Q' ↦
            if y.1 ∈ (pointPolarHyperplane Q' x : Set _) then quotientWeight hP₀ μ y.1 else 0)]
      have hlines_eq :
          (∑ ℓ₁ : quadricLinesThrough Q P₀,
              if (quadricLinesThroughEquiv hP₀ ℓ₁ : ℙ F (TangentQuotient Q P₀)) ∈
                (pointPolarHyperplane Q' x : Set _) then
                quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ₁) else 0) =
            ∑ ℓ₁ ∈ Finset.univ.filter (· ∈ S), pointWeightSum μ ((ℓ₁ : Set (ℙ F V)) \ {P₀}) := by
        have hSsub : Finset.univ.filter (· ∈ S) =
            (Finset.univ.filter (· ∈ quadricLinesThrough Q P₀)).filter (· ∈ S) := by
          ext ℓ₁; simp [S]
        rw [hSsub, Finset.sum_filter, ← sum_subtype_eq_sum_filter (quadricLinesThrough Q P₀)]
        refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
        have hmem : (quadricLinesThroughEquiv hP₀ ℓ₁ : ℙ F (TangentQuotient Q P₀)) ∈
            (pointPolarHyperplane Q' x : Set _) ↔ ℓ₁.1 ∈ S := by
          simp only [S, SetLike.mem_coe, Set.mem_ofPred_eq, ℓ₁.2, true_and, hS_iff]
        rw [hmem]
        split_ifs
        · exact quotientWeight_quadricLinesThroughEquiv_eq_sdiff hP₀ μ ℓ₁
        · rfl
      have hdisj : S.PairwiseDisjoint (fun ℓ₁ ↦ ((ℓ₁ : Set (ℙ F V)) \ {P₀})) :=
        pairwiseDisjoint_sdiff_point_through fun ℓ₁ hℓ₁ ↦
          ⟨(mem_quadricLinesThrough_iff.mp hℓ₁.1).1, (mem_quadricLinesThrough_iff.mp hℓ₁.1).2.1⟩
      have hpart : ⋃ ℓ₁ ∈ S, ((ℓ₁ : Set (ℙ F V)) \ {P₀}) =
          ((polarSubspace Q ℓ : Set (ℙ F V)) ∩ projectiveQuadric Q) \ {P₀} := by
        ext R
        simp only [S, Set.mem_iUnion, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
          Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
        refine ⟨fun ⟨ℓ₁, ⟨hℓ₁, hℓ₁_le⟩, hRℓ₁, hRP₀⟩ ↦
            ⟨⟨hℓ₁_le hRℓ₁, (mem_quadricLinesThrough_iff.mp hℓ₁).2.2 hRℓ₁⟩, hRP₀⟩,
          fun ⟨⟨hRpol, hRQ⟩, hRP₀⟩ ↦
            ⟨joinLine P₀ R, ⟨mem_quadricLinesThrough_iff.mpr
                ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hRP₀),
                  mem_joinLine_left P₀ R,
                  (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ hRQ).mpr
                    ((mem_polarSubspace_iff.mp hRpol) P₀ hℓ_info.2.1)⟩,
              joinLine_le_iff.mpr ⟨mem_polarSubspace_iff.mpr fun A hA ↦
                arePolarOrthogonal_symm (mem_pointPolarHyperplane_iff.mp
                  (quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ hA)), hRpol⟩⟩,
              mem_joinLine_right P₀ R, hRP₀⟩⟩
      rw [hlines_eq, ← sum_toFinset_ofFinite_eq_filter, ← pointWeightSum_biUnion μ hdisj, hpart]
    have hP₀_pol : P₀ ∈ polarSubspace Q ℓ := mem_polarSubspace_iff.mpr fun A hA ↦
      arePolarOrthogonal_symm
        (mem_pointPolarHyperplane_iff.mp (quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ hA))
    have hinter_sdiff :
        ((polarSubspace Q ℓ : Set (ℙ F V)) ∩ projectiveQuadric Q) \ {P₀} =
          ((polarSubspace Q ℓ : Set (ℙ F V)) \ {P₀}) ∩ projectiveQuadric Q := by
      ext R; simp only [Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      tauto
    rw [hinter_sdiff, ← pointWeightSum_eq_inter_quadric hμ.1,
      pointWeightSum_sdiff μ (Set.singleton_subset_iff.mpr hP₀_pol), pointWeightSum_singleton]
      at hsum_eq
    have hpol_id := hμ.pointWeightSum_polarSubspace_int hQ hr (j := 1) (by omega) hℓ_info.1
    rw [hsum_eq, hμ'x]; linarith [hpol_id]

end QuotientWeight

/-! ### 4. Squared-norm recurrence and modular equality -/

section SquaredNorm

private lemma mem_polarSubspace_joinLine_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {A B P : ℙ K V} :
    P ∈ polarSubspace Q (joinLine A B) ↔
      P ∈ pointPolarHyperplane Q A ∧ P ∈ pointPolarHyperplane Q B := by
  rw [joinLine_eq_sup, polarSubspace_sup, Subspace.mem_inf_iff, pointPolarHyperplane_def,
    pointPolarHyperplane_def]

private lemma joinLine_inter_quadric_eq_pair {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {P₀ R : ℙ K V}
    (hP₀ : P₀ ∈ projectiveQuadric Q) (hR : R ∈ projectiveQuadric Q)
    (hnot : ¬ ArePolarOrthogonal Q P₀ R) :
    (joinLine P₀ R : Set (ℙ K V)) ∩ projectiveQuadric Q = {P₀, R} := by
  ext Z
  refine ⟨fun ⟨hZ_line, hZQ⟩ ↦ ?_, fun hZ ↦ ?_⟩
  · induction P₀ using ind with | h u hu =>
    induction R using ind with | h v hv =>
    induction Z using ind with | h w hw =>
    have hQu : Q u = 0 := (mk_mem_projectiveQuadric_iff hu).mp hP₀
    have hQv : Q v = 0 := (mk_mem_projectiveQuadric_iff hv).mp hR
    have hQw : Q w = 0 := (mk_mem_projectiveQuadric_iff hw).mp hZQ
    have huv : QuadraticMap.polar Q u v ≠ 0 := by rwa [arePolarOrthogonal_mk_iff hu hv] at hnot
    obtain ⟨ua, hua, vb, hvb, rfl⟩ := Submodule.mem_sup.mp <| by
      simpa only [submodule_joinLine, submodule_mk] using
        (Subspace.mem_submodule_iff _ hw).mpr hZ_line
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hua
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hvb
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hQu, hQv] at hQw
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hQw
    have hab : a * b = 0 := by
      by_contra hab0
      exact huv ((mul_eq_zero.mp (by linear_combination hQw)).resolve_left hab0)
    rcases mul_eq_zero.mp hab with rfl | rfl
    · right; exact (mk_eq_mk_iff' K _ _ hw hv).mpr ⟨b, by simp⟩
    · left; exact (mk_eq_mk_iff' K _ _ hw hu).mpr ⟨a, by simp⟩
  · rcases hZ with hZ | hZ
    · exact ⟨hZ ▸ mem_joinLine_left P₀ R, hZ ▸ hP₀⟩
    · exact ⟨hZ ▸ mem_joinLine_right P₀ R, hZ ▸ hR⟩

private lemma quadricLinesThrough_partition_polar {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    ⋃ ℓ ∈ quadricLinesThrough Q P₀, ((ℓ : Set (ℙ F V)) \ {P₀}) =
      projectiveQuadric Q ∩ ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) := by
  ext P
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
    Set.mem_singleton_iff, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, hPℓ, hPP₀⟩
    exact ⟨(mem_quadricLinesThrough_iff.mp hℓ).2.2 hPℓ,
      quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ hPℓ, hPP₀⟩
  · rintro ⟨hPQ, hPH, hPP₀⟩
    refine ⟨joinLine P₀ P, mem_quadricLinesThrough_iff.mpr ?_, mem_joinLine_right P₀ P, hPP₀⟩
    exact ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hPP₀), mem_joinLine_left P₀ P,
      (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ hPQ).mpr
        (mem_pointPolarHyperplane_iff.mp hPH)⟩

/-- **Lemma 2.3**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q` of rank `r ≥ 1` and
every point `P₀ ∈ projectiveQuadric Q`,
`weightedNormSq μ = μ(P₀)^2 + (μ(P₀) + m(q - 1))^2 +`
`(q + 1) * pointWeightSum (μ^2) (P₀^\perp \ {P₀}) - weightedNormSq (quotientWeight hP₀ μ)`. -/
theorem weightedNormSq_eq_quotient
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    weightedNormSq μ =
      (μ P₀) ^ 2 + (μ P₀ + m * ((Nat.card F : ℤ) - 1)) ^ 2 +
        ((Nat.card F : ℤ) + 1) *
          pointWeightSum (fun P ↦ (μ P) ^ 2) ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) -
        weightedNormSq (quotientWeight hP₀ μ) := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ hr hP₀
  have := finite_proj_of_elliptic hQ'
  cases nonempty_fintype (ℙ F V)
  cases nonempty_fintype (ℙ F (TangentQuotient Q P₀))
  let q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let A : Set (ℙ F V) :=
    projectiveQuadric Q ∩ ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀})
  let B : Set (ℙ F V) := projectiveQuadric Q \ (pointPolarHyperplane Q P₀ : Set (ℙ F V))
  have hP₀_H : P₀ ∈ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) :=
    mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀)
  have hsq_split :
      weightedNormSq μ = (μ P₀) ^ 2 + pointWeightSum (fun P ↦ (μ P) ^ 2) A +
        pointWeightSum (fun P ↦ (μ P) ^ 2) B := by
    rw [weightedNormSq_eq_pointWeightSum_quadric hμ.1]
    have hAB := pointWeightSum_inter_add_sdiff (fun P ↦ (μ P) ^ 2)
      (projectiveQuadric Q) (pointPolarHyperplane Q P₀ : Set (ℙ F V))
    have hA_sum := pointWeightSum_sdiff (fun P ↦ (μ P) ^ 2)
      (X := projectiveQuadric Q ∩ (pointPolarHyperplane Q P₀ : Set (ℙ F V)))
      (Set.singleton_subset_iff.mpr ⟨hP₀, hP₀_H⟩)
    have hsdiff_A :
        (projectiveQuadric Q ∩ (pointPolarHyperplane Q P₀ : Set (ℙ F V))) \ {P₀} = A := by
      ext P; simp only [A, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
        Set.mem_singleton_iff]; tauto
    rw [hsdiff_A, pointWeightSum_singleton] at hA_sum
    linarith [hAB, hA_sum]
  have hA_set : ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) ∩ projectiveQuadric Q = A := by
    ext P; simp only [A, Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff]; tauto
  have hA_sq :
      pointWeightSum (fun P ↦ (μ P) ^ 2) ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) =
        pointWeightSum (fun P ↦ (μ P) ^ 2) A := by
    rw [pointWeightSum_eq_inter_quadric (Q := Q) (fun P hP ↦ by simp [hμ.1 P hP]), hA_set]
  have hA_sum_lin : pointWeightSum μ A = (m - μ P₀) * ((q : ℤ) ^ r + 1) := by
    have h1 : pointWeightSum μ A =
        pointWeightSum μ ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) := by
      rw [pointWeightSum_eq_inter_quadric hμ.1
        ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}), hA_set]
    have h2 := pointWeightSum_sdiff μ (X := (pointPolarHyperplane Q P₀ : Set (ℙ F V)))
      (Set.singleton_subset_iff.mpr hP₀_H)
    rw [pointWeightSum_singleton] at h2
    have hP₀_eq := hμ.2 P₀ hP₀; dsimp only [q]; linarith
  have hB_sum_lin : pointWeightSum μ B = (q : ℤ) ^ r * (m * ((q : ℤ) - 1) + μ P₀) := by
    have hpart := pointWeightSum_inter_add_sdiff μ
      (projectiveQuadric Q) (pointPolarHyperplane Q P₀ : Set (ℙ F V))
    have hinter :
        pointWeightSum μ (projectiveQuadric Q ∩ (pointPolarHyperplane Q P₀ : Set (ℙ F V))) =
          pointWeightSum μ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) := by
      rw [pointWeightSum_eq_inter_quadric hμ.1 (pointPolarHyperplane Q P₀ : Set (ℙ F V)),
        Set.inter_comm]
    have hQ_tot := hμ.pointWeightSum_quadric hQ hr
    have hP₀_eq := hμ.2 P₀ hP₀
    change pointWeightSum μ (projectiveQuadric Q ∩ (pointPolarHyperplane Q P₀ : Set (ℙ F V))) +
      pointWeightSum μ B = pointWeightSum μ (projectiveQuadric Q) at hpart
    rw [hinter] at hpart
    have hpow : (q : ℤ) ^ (r + 1) = (q : ℤ) * (q : ℤ) ^ r := by ring
    dsimp only [q] at hpow ⊢
    linear_combination hpart + hQ_tot - hP₀_eq + m * hpow
  let FA := Finset.univ.filter (· ∈ A)
  let FB := Finset.univ.filter (· ∈ B)
  have hpow_r := int_pow_eq_mul_pred (q : ℤ) hr
  have hS1 :
      (∑ R ∈ FB, ∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
        (q : ℤ) ^ (r - 1) * ((m * ((q : ℤ) ^ (r - 1) + 1) - (q : ℤ) ^ (r - 1) * μ P₀) *
            (m * (q : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * μ P₀) -
          pointWeightSum (fun R ↦ (μ R) ^ 2) B) := by
    have hinner : ∀ R ∈ FB,
        (∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
          (m * ((q : ℤ) ^ (r - 1) + 1) - (q : ℤ) ^ (r - 1) * μ P₀ -
            (q : ℤ) ^ (r - 1) * μ R) * μ R := fun R hR ↦ by
      have hRB : R ∈ B := (Finset.mem_filter.mp hR).2
      rw [show (∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
          (∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P else 0) * μ R by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> ring]
      congr 1
      have hR_ne : R ≠ P₀ := fun h ↦ hRB.2 (h ▸ hP₀_H)
      have hnot : ¬ ArePolarOrthogonal Q P₀ R := fun h ↦ hRB.2 (mem_pointPolarHyperplane_iff.mpr h)
      have hset : (∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P else 0) =
          pointWeightSum μ (polarSubspace Q (joinLine P₀ R) : Set (ℙ F V)) := by
        rw [← Finset.sum_filter, Finset.filter_filter,
          pointWeightSum_eq_inter_quadric hμ.1, pointWeightSum_eq_sum_filter]
        congr 1; ext P
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, mem_polarSubspace_joinLine_iff,
          mem_pointPolarHyperplane_iff, arePolarOrthogonal_comm]
        exact ⟨fun ⟨⟨hPQ, hPH, _⟩, hPR⟩ ↦ ⟨⟨hPH, hPR⟩, hPQ⟩, fun ⟨⟨hPH, hPR⟩, hPQ⟩ ↦
          ⟨⟨hPQ, hPH, fun h ↦ hnot (by rw [← h]; exact arePolarOrthogonal_symm hPR)⟩, hPR⟩⟩
      rw [hset]
      have hjoin_card := hμ.pointWeightSum_polarSubspace_int hQ hr (j := 1) hr
        (finrank_submodule_joinLine_eq_two_iff.mpr hR_ne.symm)
      have hline_sum : pointWeightSum μ (joinLine P₀ R : Set (ℙ F V)) = μ P₀ + μ R := by
        rw [pointWeightSum_eq_inter_quadric hμ.1,
          joinLine_inter_quadric_eq_pair hP₀ hRB.1 hnot, pointWeightSum_pair μ hR_ne.symm]
      rw [hline_sum] at hjoin_card; dsimp only [q]; linarith
    calc
      (∑ R ∈ FB, ∑ P ∈ FA, if ArePolarOrthogonal Q P R then μ P * μ R else 0)
          = ∑ R ∈ FB, ((m * ((q : ℤ) ^ (r - 1) + 1) - (q : ℤ) ^ (r - 1) * μ P₀) * μ R -
              (q : ℤ) ^ (r - 1) * (μ R) ^ 2) :=
            Finset.sum_congr rfl fun R hR ↦ by rw [hinner R hR]; ring
      _ = (m * ((q : ℤ) ^ (r - 1) + 1) - (q : ℤ) ^ (r - 1) * μ P₀) * pointWeightSum μ B -
            (q : ℤ) ^ (r - 1) * pointWeightSum (fun R ↦ (μ R) ^ 2) B := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← pointWeightSum_eq_sum_filter μ B,
            ← pointWeightSum_eq_sum_filter (fun R ↦ (μ R) ^ 2) B]
      _ = _ := by rw [hB_sum_lin, hpow_r]; ring
  have hS2 :
      (∑ P ∈ FA, ∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
        (q : ℤ) ^ (r - 1) *
          (m * (m - μ P₀) * ((q : ℤ) ^ r + 1) * ((q : ℤ) - 1) +
            μ P₀ * (m - μ P₀) * ((q : ℤ) ^ r + 1) -
            (q : ℤ) * pointWeightSum (fun P ↦ (μ P) ^ 2) A +
            weightedNormSq (quotientWeight hP₀ μ)) := by
    have hinner : ∀ P ∈ FA,
        (∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
          μ P * (m * ((q : ℤ) ^ r + 1) - (q : ℤ) ^ r * μ P -
            (m * ((q : ℤ) ^ (r - 1) + 1) -
              (q : ℤ) ^ (r - 1) * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V)))) := fun P hP ↦ by
      have hPA : P ∈ A := (Finset.mem_filter.mp hP).2
      rw [show (∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ P * μ R else 0) =
          μ P * ∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ R else 0 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> ring]
      congr 1
      have hℓP : joinLine P₀ P ∈ quadricLinesThrough Q P₀ :=
        mem_quadricLinesThrough_iff.mpr ⟨finrank_submodule_joinLine_eq_two_iff.mpr
          (Ne.symm hPA.2.2), mem_joinLine_left P₀ P,
          (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ hPA.1).mpr
            (mem_pointPolarHyperplane_iff.mp hPA.2.1)⟩
      have hB_eq :
          (∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ R else 0) =
            pointWeightSum μ (pointPolarHyperplane Q P : Set (ℙ F V)) -
              pointWeightSum μ (polarSubspace Q (joinLine P₀ P) : Set (ℙ F V)) := by
        rw [pointWeightSum_eq_inter_quadric hμ.1 (pointPolarHyperplane Q P : Set (ℙ F V)),
          pointWeightSum_eq_inter_quadric hμ.1 (polarSubspace Q (joinLine P₀ P) : Set (ℙ F V))]
        have hsd := pointWeightSum_sdiff (μ := μ)
          (X := (pointPolarHyperplane Q P : Set (ℙ F V)) ∩ projectiveQuadric Q)
          (Y := (polarSubspace Q (joinLine P₀ P) : Set (ℙ F V)) ∩ projectiveQuadric Q)
          fun R hR ↦ ⟨(mem_polarSubspace_joinLine_iff.mp hR.1).2, hR.2⟩
        have hdiff_eq :
            ((pointPolarHyperplane Q P : Set (ℙ F V)) ∩ projectiveQuadric Q) \
                ((polarSubspace Q (joinLine P₀ P) : Set (ℙ F V)) ∩ projectiveQuadric Q) =
              {R ∈ B | ArePolarOrthogonal Q P R} := by
          ext R; simp only [B, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
            mem_polarSubspace_joinLine_iff, mem_pointPolarHyperplane_iff, Set.mem_ofPred_eq]; tauto
        have hFB : (∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ R else 0) =
            pointWeightSum μ {R ∈ B | ArePolarOrthogonal Q P R} := by
          rw [pointWeightSum_eq_sum_filter, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext R; simp [FB]) (fun _ _ ↦ rfl)
        rw [hFB, ← hdiff_eq, hsd]
      have hP1 := hμ.2 P hPA.1
      have hpol1 := hμ.pointWeightSum_polarSubspace_int hQ hr (j := 1) hr
        (mem_quadricLinesThrough_iff.mp hℓP).1
      dsimp only [q]; linarith
    have hlines_prod :
        (∑ P ∈ FA, μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V))) =
          μ P₀ * ((m - μ P₀) * ((q : ℤ) ^ r + 1)) + weightedNormSq (quotientWeight hP₀ μ) := by
      have hdisj : (quadricLinesThrough Q P₀).PairwiseDisjoint
          (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) :=
        pairwiseDisjoint_sdiff_point_through fun ℓ hℓ ↦
          ⟨(mem_quadricLinesThrough_iff.mp hℓ).1, (mem_quadricLinesThrough_iff.mp hℓ).2.1⟩
      have hpart := quadricLinesThrough_partition_polar hP₀
      have hA_eq :
          (∑ P ∈ FA, μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V))) =
            pointWeightSum (fun P ↦ μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V)))
              (⋃ ℓ ∈ quadricLinesThrough Q P₀, ((ℓ : Set (ℙ F V)) \ {P₀})) := by
        rw [hpart, pointWeightSum_eq_sum_filter]
      rw [hA_eq, pointWeightSum_biUnion _ hdisj, sum_toFinset_ofFinite_eq_filter,
        ← sum_subtype_eq_sum_filter (quadricLinesThrough Q P₀)]
      have hconst_line : ∀ ℓ : quadricLinesThrough Q P₀,
          pointWeightSum (fun P ↦ μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V)))
            ((ℓ.1 : Set (ℙ F V)) \ {P₀}) =
            μ P₀ * quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ) +
              (quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)) ^ 2 := fun ℓ ↦ by
        have hℓ_info := mem_quadricLinesThrough_iff.mp ℓ.2
        have hjoin_eq : ∀ P ∈ (ℓ.1 : Set (ℙ F V)) \ {P₀}, joinLine P₀ P = ℓ.1 := fun P hP ↦
          Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
            (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hℓ_info.2.1, hP.1⟩))
            (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hP.2), hℓ_info.1])
        have hpw :
            pointWeightSum (fun P ↦ μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V)))
              ((ℓ.1 : Set (ℙ F V)) \ {P₀}) =
              pointWeightSum μ ((ℓ.1 : Set (ℙ F V)) \ {P₀}) *
                pointWeightSum μ (ℓ.1 : Set (ℙ F V)) := by
          rw [pointWeightSum_eq_sum_filter, pointWeightSum_eq_sum_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl fun P hP ↦ by rw [hjoin_eq P (Finset.mem_filter.mp hP).2]
        have hq1 := quotientWeight_quadricLinesThroughEquiv hP₀ μ ℓ
        have hq2 := quotientWeight_quadricLinesThroughEquiv_eq_sdiff hP₀ μ ℓ
        rw [hpw, ← hq2]
        linear_combination -(quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)) * hq1
      have hlin_sum :
          (∑ ℓ : quadricLinesThrough Q P₀,
              quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)) =
            (m - μ P₀) * ((q : ℤ) ^ r + 1) := by
        have h1 :
            (∑ ℓ : quadricLinesThrough Q P₀,
                quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)) =
              pointWeightSum μ
                (projectiveQuadric Q ∩ ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀})) := by
          rw [← hpart, pointWeightSum_biUnion μ hdisj, sum_toFinset_ofFinite_eq_filter,
            ← sum_subtype_eq_sum_filter (quadricLinesThrough Q P₀)]
          exact Finset.sum_congr rfl fun ℓ _ ↦
            quotientWeight_quadricLinesThroughEquiv_eq_sdiff hP₀ μ ℓ
        rw [h1]; exact hA_sum_lin
      have hsq_quot :
          (∑ ℓ : quadricLinesThrough Q P₀,
              (quotientWeight hP₀ μ (quadricLinesThroughEquiv hP₀ ℓ)) ^ 2) =
            weightedNormSq (quotientWeight hP₀ μ) := by
        rw [weightedNormSq_eq_pointWeightSum_quadric (fun y hy ↦ quotientWeight_of_notMem hP₀ μ hy),
          pointWeightSum_eq_sum_filter, ← sum_subtype_eq_sum_filter]
        exact (quadricLinesThroughEquiv hP₀).sum_comp
          (fun y : projectiveQuadric (quotientQuadricForm Q P₀ hP₀) ↦
            (quotientWeight hP₀ μ y.1) ^ 2)
      rw [← hlin_sum, ← hsq_quot, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hconst_line ℓ
    calc
      (∑ P ∈ FA, ∑ R ∈ FB, if ArePolarOrthogonal Q P R then μ P * μ R else 0)
          = (m * ((q : ℤ) ^ r + 1) - m * ((q : ℤ) ^ (r - 1) + 1)) * (∑ P ∈ FA, μ P) -
            (q : ℤ) ^ r * (∑ P ∈ FA, (μ P) ^ 2) + (q : ℤ) ^ (r - 1) *
              (∑ P ∈ FA, μ P * pointWeightSum μ (joinLine P₀ P : Set (ℙ F V))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun P hP ↦ by rw [hinner P hP]; ring
      _ = (q : ℤ) ^ (r - 1) *
            (m * (m - μ P₀) * ((q : ℤ) ^ r + 1) * ((q : ℤ) - 1) +
              μ P₀ * (m - μ P₀) * ((q : ℤ) ^ r + 1) -
              (q : ℤ) * pointWeightSum (fun P ↦ (μ P) ^ 2) A +
              weightedNormSq (quotientWeight hP₀ μ)) := by
            rw [← pointWeightSum_eq_sum_filter μ A,
              ← pointWeightSum_eq_sum_filter (fun P ↦ (μ P) ^ 2) A,
              hA_sum_lin, hlines_prod, hpow_r]; ring
  have heq :
      (q : ℤ) ^ (r - 1) * ((m * ((q : ℤ) ^ (r - 1) + 1) - (q : ℤ) ^ (r - 1) * μ P₀) *
          (m * (q : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * μ P₀) -
        pointWeightSum (fun R ↦ (μ R) ^ 2) B) =
      (q : ℤ) ^ (r - 1) *
        (m * (m - μ P₀) * ((q : ℤ) ^ r + 1) * ((q : ℤ) - 1) +
          μ P₀ * (m - μ P₀) * ((q : ℤ) ^ r + 1) -
          (q : ℤ) * pointWeightSum (fun P ↦ (μ P) ^ 2) A +
          weightedNormSq (quotientWeight hP₀ μ)) := by
    rw [← hS1, ← hS2, Finset.sum_comm]
  have hpow_pos : (q : ℤ) ^ (r - 1) ≠ 0 := by
    have : (1 : ℤ) ≤ (q : ℤ) ^ (r - 1) := by exact_mod_cast Nat.one_le_pow (r - 1) q (by omega)
    omega
  have hcancel := mul_left_cancel₀ hpow_pos heq
  rw [hsq_split, hA_sq]
  change (μ P₀) ^ 2 + pointWeightSum (fun P ↦ (μ P) ^ 2) A +
      pointWeightSum (fun P ↦ (μ P) ^ 2) B =
    (μ P₀) ^ 2 + (μ P₀ + m * ((q : ℤ) - 1)) ^ 2 +
      ((q : ℤ) + 1) * pointWeightSum (fun P ↦ (μ P) ^ 2) A -
      weightedNormSq (quotientWeight hP₀ μ)
  rw [hpow_r] at hcancel; linear_combination -hcancel

private lemma int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {n : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma even_mul_pow_add_one (q : ℤ) (n : ℕ) : Even (q * (q ^ n + 1)) := by
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * ((k + k) ^ n + 1), by ring⟩
  · obtain ⟨t, ht⟩ := Odd.pow (n := n) ⟨k, rfl⟩; exact ⟨(2 * k + 1) * (t + 1), by rw [ht]; ring⟩

private lemma even_pow_mul_sub_one (q : ℤ) {n : ℕ} (hn : 1 ≤ n) : Even (q ^ n * (q - 1)) := by
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ]; exact ⟨k * (k + k) ^ m * ((k + k) - 1), by ring⟩
  · exact ⟨(2 * k + 1) ^ n * k, by ring⟩

private lemma mul_sq_modEq_mul (q t : ℤ) : (q + 1) * t ^ 2 ≡ (q + 1) * t [ZMOD 2 * (q + 1)] := by
  rw [Int.modEq_iff_dvd]
  have hev : Even (t - t ^ 2) := by
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k - 2 * k ^ 2, by ring⟩
    · exact ⟨-2 * k ^ 2 - k, by ring⟩
  obtain ⟨s, hs⟩ := hev
  exact ⟨s, by rw [show (q + 1) * t - (q + 1) * t ^ 2 = (q + 1) * (t - t ^ 2) by ring, hs]; ring⟩

private lemma exists_mem_projectiveQuadric_of_pos {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    ∃ P : ℙ F V, P ∈ projectiveQuadric Q := by
  obtain ⟨W, hW, hWdim⟩ := hQ.exists_totallyIsotropic
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := W) (fun hb ↦ by rw [hb, finrank_bot] at hWdim; omega)
  exact ⟨mk F v hv0, (mk_mem_projectiveQuadric_iff hv0).mpr (hW.apply_eq_zero hvW)⟩

private lemma singleton_inter_quadric_of_rank_one {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 1 Q)
    {P : ℙ F V} (hPQ : P ∈ projectiveQuadric Q) :
    (pointPolarHyperplane Q P : Set (ℙ F V)) ∩ projectiveQuadric Q = {P} := by
  have := finite_proj_of_elliptic hQ
  have hcard : ((pointPolarHyperplane Q P : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = 1 := by
    simpa using ncard_pointPolarHyperplane_inter_projectiveQuadric hQ (le_refl 1) hPQ
  have hP_in : P ∈ (pointPolarHyperplane Q P : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hPQ), hPQ⟩
  have hsub := (Set.ncard_le_one (Set.toFinite _)).mp hcard.le
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hP_in, fun y hy ↦ hsub y hy P hP_in⟩

private theorem weightedNormSq_modEq_aux (k : ℕ) :
    ∀ {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
      {Q : QuadraticForm F V} {μ : ℙ F V → ℤ} {m : ℤ},
      IsWeightedMOvoid Q (k + 1) μ m → IsEllipticQuadricForm (k + 1) Q →
      weightedNormSq μ ≡
        (if Even (k + 1) then
          -2 * (Nat.card F : ℤ) * m ^ 2 +
            ((Nat.card F : ℤ) + 1) * ((Nat.card F : ℤ) ^ (k + 1) + 1) * m
        else ((Nat.card F : ℤ) ^ 2 + 1) * m ^ 2) [ZMOD 2 * ((Nat.card F : ℤ) + 1)] := by
  induction k with
  | zero =>
    intro F V _ _ _ _ Q μ m hμ hQ
    classical
    have := finite_proj_of_elliptic hQ
    cases nonempty_fintype (ℙ F V)
    let q : ℕ := Nat.card F
    have hq : 2 ≤ q := Finite.one_lt_card
    have hμ_eq : ∀ P ∈ projectiveQuadric Q, μ P = m := fun P hPQ ↦ by
      have hpw : pointWeightSum μ (pointPolarHyperplane Q P : Set (ℙ F V)) = μ P := by
        rw [pointWeightSum_eq_inter_quadric hμ.1,
          singleton_inter_quadric_of_rank_one hQ hPQ, pointWeightSum_singleton]
      have hstar := hμ.2 P hPQ
      rw [hpw, pow_one] at hstar
      exact mul_left_cancel₀ (by omega : (q : ℤ) + 1 ≠ 0) (by linarith)
    have hnorm : weightedNormSq μ = ((q : ℤ) ^ 2 + 1) * m ^ 2 := by
      rw [weightedNormSq_eq_pointWeightSum_quadric hμ.1, pointWeightSum_eq_sum_filter]
      have hsum :
          (∑ _P ∈ Finset.univ.filter (· ∈ projectiveQuadric Q), m ^ 2) =
            ∑ P ∈ Finset.univ.filter (· ∈ projectiveQuadric Q), (μ P) ^ 2 :=
        Finset.sum_congr rfl fun P hP ↦ by rw [hμ_eq P (Finset.mem_filter.mp hP).2]
      rw [← hsum, Finset.sum_const, nsmul_eq_mul, card_filter_eq_ncard (projectiveQuadric Q),
        ncard_projectiveQuadric hQ, ellipticQuadricCard_one hq]
      push_cast; ring
    have hnot : ¬ Even (0 + 1 : ℕ) := by decide
    simp only [hnot, ↓reduceIte, hnorm]
    rfl
  | succ k ih =>
    intro F V _ _ _ _ Q μ m hμ hQ
    classical
    have := finite_proj_of_elliptic hQ
    cases nonempty_fintype (ℙ F V)
    let q : ℤ := Nat.card F
    obtain ⟨P₀, hP₀⟩ := exists_mem_projectiveQuadric_of_pos hQ (by omega)
    let x : ℤ := μ P₀
    have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by omega) hP₀
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at hQ'
    have hμ' := isWeightedMOvoid_quotientWeight hμ hQ (by omega) hP₀
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at hμ'
    have hih := ih hμ' hQ'
    have hrec := weightedNormSq_eq_quotient hμ hQ (by omega) hP₀
    have hsum_mod :
        (q + 1) * pointWeightSum (fun P ↦ (μ P) ^ 2)
            ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) ≡
          (q + 1) * (q ^ (k + 2) + 1) * (m - x) [ZMOD 2 * (q + 1)] := by
      let S : Set (ℙ F V) := (pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}
      have h1 : (q + 1) * pointWeightSum (fun P ↦ (μ P) ^ 2) S ≡
          (q + 1) * pointWeightSum μ S [ZMOD 2 * (q + 1)] := by
        rw [pointWeightSum_eq_sum_filter, pointWeightSum_eq_sum_filter, Finset.mul_sum,
          Finset.mul_sum]
        exact int_modEq_sum fun P _ ↦ mul_sq_modEq_mul q (μ P)
      have hP₀_H : P₀ ∈ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) :=
        mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀)
      have h2 : pointWeightSum μ S = (q ^ (k + 2) + 1) * (m - x) := by
        rw [pointWeightSum_sdiff μ (Set.singleton_subset_iff.mpr hP₀_H), pointWeightSum_singleton]
        linarith [hμ.2 P₀ hP₀]
      rwa [h2, ← mul_assoc] at h1
    by_cases hev : Even (k + 2)
    · have hnot : ¬ Even (k + 1) := fun h1 ↦ by
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := hev; omega
      simp only [hev, ↓reduceIte]; simp only [hnot, ↓reduceIte] at hih
      have h1 : weightedNormSq μ ≡
          x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
            (q ^ 2 + 1) * (m - x) ^ 2 [ZMOD 2 * (q + 1)] := by
        rw [hrec]; exact ((Int.ModEq.refl _).add hsum_mod).sub hih
      have hx_mod : (1 - q ^ 2) * x ^ 2 ≡ (1 - q ^ 2) * x [ZMOD 2 * (q + 1)] := by
        have h := (mul_sq_modEq_mul q x).mul_left (1 - q)
        rwa [show (1 - q) * ((q + 1) * x ^ 2) = (1 - q ^ 2) * x ^ 2 by ring,
          show (1 - q) * ((q + 1) * x) = (1 - q ^ 2) * x by ring] at h
      have h2m_mod : 2 * x * m * q * (q + 1) ≡ 0 [ZMOD 2 * (q + 1)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨x * m * q, by ring⟩
      have hpow_even : -x * (q + 1) * (q ^ (k + 2) + q) ≡ 0 [ZMOD 2 * (q + 1)] := by
        obtain ⟨t, ht⟩ := even_mul_pow_add_one q (k + 1)
        refine Int.modEq_zero_iff_dvd.mpr ⟨-x * t, ?_⟩
        rw [show q ^ (k + 2) + q = q * (q ^ (k + 1) + 1) by ring, ht]; ring
      have hstep :
          (1 - q ^ 2) * x ^ 2 + 2 * x * m * q * (q + 1) - x * (q + 1) * (q ^ (k + 2) + 1) ≡
            0 [ZMOD 2 * (q + 1)] := by
        have ha := (hx_mod.add h2m_mod).sub_right (x * (q + 1) * (q ^ (k + 2) + 1))
        rw [show (1 - q ^ 2) * x + 0 - x * (q + 1) * (q ^ (k + 2) + 1) =
          -x * (q + 1) * (q ^ (k + 2) + q) by ring] at ha
        exact ha.trans hpow_even
      have hdiff_mod :
          x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
              (q ^ 2 + 1) * (m - x) ^ 2 ≡
            -2 * q * m ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * m [ZMOD 2 * (q + 1)] := by
        rw [show x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
            (q ^ 2 + 1) * (m - x) ^ 2 =
          ((1 - q ^ 2) * x ^ 2 + 2 * x * m * q * (q + 1) - x * (q + 1) * (q ^ (k + 2) + 1)) +
            (-2 * q * m ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * m) by ring]
        simpa using hstep.add_right (-2 * q * m ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * m)
      exact h1.trans hdiff_mod
    · have hev' : Even (k + 1) := by
        rcases Nat.even_or_odd (k + 1) with h | ⟨a, ha⟩
        · exact h
        · exfalso; exact hev ⟨a + 1, by omega⟩
      simp only [hev, ↓reduceIte]; simp only [hev', ↓reduceIte] at hih
      have h1 : weightedNormSq μ ≡
          x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
            (-2 * q * (m - x) ^ 2 + (q + 1) * (q ^ (k + 1) + 1) * (m - x)) [ZMOD 2 * (q + 1)] := by
        rw [hrec]; exact ((Int.ModEq.refl _).add hsum_mod).sub hih
      obtain ⟨t, ht⟩ := even_pow_mul_sub_one q (n := k + 1) (by omega)
      have hdvd : 2 * (q + 1) ∣
          (x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
            (-2 * q * (m - x) ^ 2 + (q + 1) * (q ^ (k + 1) + 1) * (m - x))) -
          (q ^ 2 + 1) * m ^ 2 := ⟨x ^ 2 - x * m + t * (m - x), by
        rw [show x ^ 2 + (x + m * (q - 1)) ^ 2 + (q + 1) * (q ^ (k + 2) + 1) * (m - x) -
            (-2 * q * (m - x) ^ 2 + (q + 1) * (q ^ (k + 1) + 1) * (m - x)) - (q ^ 2 + 1) * m ^ 2 =
          2 * (q + 1) * (x ^ 2 - x * m) + (q + 1) * (q ^ (k + 1) * (q - 1)) * (m - x) by ring, ht]
        ring⟩
      exact h1.trans (Int.modEq_iff_dvd.mpr hdvd).symm

/-- **Corollary 2.4**: for any weighted `m`-ovoid `μ` of an elliptic quadric `Q` of rank `r ≥ 1`
over `F` of cardinality `q`,
`weightedNormSq μ ≡ -2 * q * m^2 + (q + 1) * (q^r + 1) * m [ZMOD 2 * (q + 1)]` when `r` is even,
and `weightedNormSq μ ≡ (q^2 + 1) * m^2 [ZMOD 2 * (q + 1)]` when `r` is odd. -/
theorem weightedNormSq_modEq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {r : ℕ} {μ : ℙ F V → ℤ} {m : ℤ}
    (hμ : IsWeightedMOvoid Q r μ m) (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    weightedNormSq μ ≡
      (if Even r then
        -2 * (Nat.card F : ℤ) * m ^ 2 +
          ((Nat.card F : ℤ) + 1) * ((Nat.card F : ℤ) ^ r + 1) * m
      else ((Nat.card F : ℤ) ^ 2 + 1) * m ^ 2) [ZMOD 2 * ((Nat.card F : ℤ) + 1)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact weightedNormSq_modEq_aux k hμ hQ

end SquaredNorm

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Every elliptic quadric of rank `1` carries a canonical weighted `1`-ovoid given by the
indicator function of `projectiveQuadric Q` (`1` on `projectiveQuadric Q`, `0` off it). -/
theorem isWeightedMOvoid_indicator_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 1 Q) :
    IsWeightedMOvoid Q 1
      (fun P ↦ by classical exact if P ∈ projectiveQuadric Q then (1 : ℤ) else 0) 1 := by
  classical
  have := finite_proj_of_elliptic hQ
  refine ⟨fun P hPQ ↦ by simp [hPQ], fun P hPQ ↦ ?_⟩
  rw [pointWeightSum_eq_inter_quadric (Q := Q) (fun R hRQ ↦ by simp [hRQ]),
    singleton_inter_quadric_of_rank_one hQ hPQ, pointWeightSum_singleton]
  simp only [hPQ, ↓reduceIte, pow_one, mul_one, one_mul]; ring

/-- Concrete non-vacuity witness on $Q^-(3, 2)$ (`stdEllipticQuadricForm 1 1 1` over `ZMod 2`):
the indicator weight `1` on `projectiveQuadric` and `0` off it is a weighted `1`-ovoid of rank
`1`, with `weightedNormSq μ = 5 ≡ (2^2 + 1) * 1^2 [ZMOD 6]`. -/
theorem isWeightedMOvoid_stdEllipticQuadricForm_zmod_two :
    let Q₀ := stdEllipticQuadricForm (K := ZMod 2) 1 1 1
    let μ : ℙ (ZMod 2) (Fin 4 → ZMod 2) → ℤ :=
      fun P ↦ by classical exact if P ∈ projectiveQuadric Q₀ then 1 else 0
    IsEllipticQuadricForm 1 Q₀ ∧ IsWeightedMOvoid Q₀ 1 μ 1 ∧ weightedNormSq μ = 5 := by
  classical
  intro Q₀ μ
  have hQ := isEllipticQuadricForm_stdEllipticQuadricForm_zmod_two
  have hμ := isWeightedMOvoid_indicator_one hQ
  refine ⟨hQ, hμ, ?_⟩
  have := finite_proj_of_elliptic hQ
  cases nonempty_fintype (ℙ (ZMod 2) (Fin 4 → ZMod 2))
  rw [weightedNormSq_eq_pointWeightSum_quadric hμ.1, pointWeightSum_eq_sum_filter]
  have hsum : (∑ _P ∈ Finset.univ.filter (· ∈ projectiveQuadric Q₀), (1 : ℤ)) =
      ∑ P ∈ Finset.univ.filter (· ∈ projectiveQuadric Q₀), (μ P) ^ 2 :=
    Finset.sum_congr rfl fun P hP ↦ by simp [μ, (Finset.mem_filter.mp hP).2]
  rw [← hsum, Finset.sum_const, nsmul_eq_mul, card_filter_eq_ncard (projectiveQuadric Q₀),
    ncard_projectiveQuadric hQ, ellipticQuadricCard_one (by rw [Nat.card_zmod]), Nat.card_zmod]
  rfl

end Witnesses

end Papers.arxiv_2111_07350
