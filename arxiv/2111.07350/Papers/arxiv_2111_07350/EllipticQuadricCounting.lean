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

public import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
public import Papers.arxiv_2111_07350.PolarQuotient

import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Exact Finite-Field Counts for Elliptic Quadrics $Q^-(2r+1, q)$

This module establishes the exact point, hyperplane-section, codimension-$2$-section, and
generator counting formulas for elliptic quadrics $Q^-(2r+1, q)$ over finite fields
$\mathbb{F}_q$ in arbitrary characteristic (including $q$ even), building on
`Papers.arxiv_2111_07350.PolarQuotient` and
`PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance`:

1. **Cardinality functions and recurrences**:
   `Papers.arxiv_2111_07350.ellipticQuadricCard` ($k_r = \frac{(q^r - 1)(q^{r+1} + 1)}{q - 1}$)
   and `Papers.arxiv_2111_07350.ellipticGeneratorCard` ($\prod_{i=0}^{r-1} (q^{i+2} + 1)$).
2. **Point and tangent hyperplane counts**:
   `Papers.arxiv_2111_07350.ncard_projectiveQuadric` and
   `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_projectiveQuadric`.
3. **Non-tangent hyperplane and codimension-$2$ section counts**:
   `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inter_projectiveQuadric`,
   `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem`,
   and `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_mem`.
4. **Generator counts**:
   `Papers.arxiv_2111_07350.ncard_isQuadricGenerator`,
   `Papers.arxiv_2111_07350.ncard_isQuadricGenerator_through_point`, and
   `Papers.arxiv_2111_07350.ncard_isQuadricGenerator_through_line`.

## Main declarations

- `Papers.arxiv_2111_07350.ellipticQuadricCard`,
  `Papers.arxiv_2111_07350.ellipticQuadricCard_def`,
  `Papers.arxiv_2111_07350.ellipticQuadricCard_zero`,
  `Papers.arxiv_2111_07350.sub_one_mul_ellipticQuadricCard`,
  `Papers.arxiv_2111_07350.ellipticQuadricCard_one`,
  `Papers.arxiv_2111_07350.ellipticQuadricCard_succ`.
- `Papers.arxiv_2111_07350.ellipticGeneratorCard`,
  `Papers.arxiv_2111_07350.ellipticGeneratorCard_def`,
  `Papers.arxiv_2111_07350.ellipticGeneratorCard_zero`,
  `Papers.arxiv_2111_07350.ellipticGeneratorCard_succ`.
- `Papers.arxiv_2111_07350.ncard_projectiveQuadric`,
  `Papers.arxiv_2111_07350.ncard_pointPolarHyperplane_inter_projectiveQuadric`,
  `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inter_projectiveQuadric`,
  `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem`,
  `Papers.arxiv_2111_07350.ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_mem`.
- `Papers.arxiv_2111_07350.ncard_isQuadricGenerator`,
  `Papers.arxiv_2111_07350.ncard_isQuadricGenerator_through_point`,
  `Papers.arxiv_2111_07350.ncard_isQuadricGenerator_through_line`.

## Source correspondence

- `text12.tex` (`\label{sect:prelim}`, lines 102–105, 192, 202):
  - Point count $k_r$: `ellipticQuadricCard`, `ncard_projectiveQuadric`.
  - Tangent and non-tangent hyperplane intersection counts:
    `ncard_pointPolarHyperplane_inter_projectiveQuadric`,
    `ncard_nonTangentHyperplane_inter_projectiveQuadric`,
    `ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem`,
    `ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_mem`.
  - Generator counts: `ellipticGeneratorCard`, `ncard_isQuadricGenerator`,
    `ncard_isQuadricGenerator_through_point`, `ncard_isQuadricGenerator_through_line`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Projectivization
open scoped LinearAlgebra.Projectivization

section FiniteFieldCounting

/-- Point cardinality of an elliptic quadric $Q^-(2r+1, q)$ of rank `r` over $\mathbb{F}_q$:
`ellipticQuadricCard q r = (q ^ r - 1) * (q ^ (r + 1) + 1) / (q - 1)`. -/
def ellipticQuadricCard (q r : ℕ) : ℕ :=
  (q ^ r - 1) * (q ^ (r + 1) + 1) / (q - 1)

/-- Definitional unfolding of `Papers.arxiv_2111_07350.ellipticQuadricCard`. -/
theorem ellipticQuadricCard_def (q r : ℕ) :
    ellipticQuadricCard q r = (q ^ r - 1) * (q ^ (r + 1) + 1) / (q - 1) := rfl

/-- At rank `0`, `ellipticQuadricCard q 0 = 0`. -/
@[simp, grind =]
theorem ellipticQuadricCard_zero (q : ℕ) : ellipticQuadricCard q 0 = 0 := by
  simp [ellipticQuadricCard_def]

/-- Fraction-free identity `(q - 1) * ellipticQuadricCard q r = (q ^ r - 1) * (q ^ (r + 1) + 1)`. -/
theorem sub_one_mul_ellipticQuadricCard (q r : ℕ) :
    (q - 1) * ellipticQuadricCard q r = (q ^ r - 1) * (q ^ (r + 1) + 1) := by
  rw [ellipticQuadricCard_def]
  have hdvd : q - 1 ∣ (q ^ r - 1) * (q ^ (r + 1) + 1) :=
    dvd_mul_of_dvd_left (by simpa using Nat.sub_dvd_pow_sub_pow q 1 r) _
  exact Nat.mul_div_cancel' hdvd

/-- At rank `1`, `ellipticQuadricCard q 1 = q ^ 2 + 1` for `2 ≤ q`. -/
theorem ellipticQuadricCard_one {q : ℕ} (hq : 2 ≤ q) : ellipticQuadricCard q 1 = q ^ 2 + 1 := by
  have h := sub_one_mul_ellipticQuadricCard q 1
  simp only [pow_one, one_add_one_eq_two] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) h

/-- Recurrence `ellipticQuadricCard q (r + 1) = 1 + q * ellipticQuadricCard q r + q ^ (2 * r + 2)`
for `2 ≤ q`. -/
theorem ellipticQuadricCard_succ {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    ellipticQuadricCard q (r + 1) = 1 + q * ellipticQuadricCard q r + q ^ (2 * r + 2) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
  rw [sub_one_mul_ellipticQuadricCard q (r + 1)]
  conv_rhs => rw [mul_add, mul_add, mul_left_comm, sub_one_mul_ellipticQuadricCard q r]
  have h1 : 1 ≤ q := by omega
  have h2 : 1 ≤ q ^ r := Nat.one_le_pow r q h1
  have h3 : 1 ≤ q ^ (r + 1) := Nat.one_le_pow (r + 1) q h1
  zify [h1, h2, h3]
  ring

/-- Generator count of an elliptic quadric $Q^-(2r+1, q)$ of rank `r` over $\mathbb{F}_q$:
`ellipticGeneratorCard q r = ∏ i ∈ Finset.range r, (q ^ (i + 2) + 1)`. -/
def ellipticGeneratorCard (q r : ℕ) : ℕ :=
  ∏ i ∈ Finset.range r, (q ^ (i + 2) + 1)

/-- Definitional unfolding of `Papers.arxiv_2111_07350.ellipticGeneratorCard`. -/
theorem ellipticGeneratorCard_def (q r : ℕ) :
    ellipticGeneratorCard q r = ∏ i ∈ Finset.range r, (q ^ (i + 2) + 1) := rfl

/-- At rank `0`, `ellipticGeneratorCard q 0 = 1`. -/
@[simp, grind =]
theorem ellipticGeneratorCard_zero (q : ℕ) : ellipticGeneratorCard q 0 = 1 := by
  simp [ellipticGeneratorCard_def]

/-- Inductive step
`ellipticGeneratorCard q (r + 1) = ellipticGeneratorCard q r * (q ^ (r + 2) + 1)`. -/
theorem ellipticGeneratorCard_succ (q r : ℕ) :
    ellipticGeneratorCard q (r + 1) = ellipticGeneratorCard q r * (q ^ (r + 2) + 1) := by
  rw [ellipticGeneratorCard_def, Finset.prod_range_succ, ellipticGeneratorCard_def]

private lemma sub_one_mul_pow_sub_one_div (q k : ℕ) :
    (q - 1) * ((q ^ k - 1) / (q - 1)) = q ^ k - 1 :=
  Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow q 1 k)

private lemma finite_subspace_of_finite {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Projectivization.Subspace F V) := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma ncard_biUnion_const {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {f : α → Set β} (hdisj : s.PairwiseDisjoint f) {k : ℕ}
    (hk : ∀ a ∈ s, (f a).ncard = k) :
    (⋃ a ∈ s, f a).ncard = s.ncard * k := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hsub : (⋃ a ∈ s, f a).toFinset = s.toFinset.biUnion (fun a ↦ (f a).toFinset) := by
    ext b; simp
  have hdisj' : (s.toFinset : Set α).PairwiseDisjoint (fun a ↦ (f a).toFinset) := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_coe, Set.mem_toFinset] at ha hb
    exact (Set.disjoint_left.mp (hdisj ha hb hne))
      (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  rw [Set.ncard_eq_toFinset_card' _, hsub, Finset.card_biUnion hdisj']
  have hsum : ∑ a ∈ s.toFinset, (f a).toFinset.card = ∑ _a ∈ s.toFinset, k := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Set.ncard_eq_toFinset_card' _]
    exact hk a (Set.mem_toFinset.mp ha)
  rw [hsum, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card' s]

private lemma double_count_ncard {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {dA dB : ℕ}
    (hA : ∀ a ∈ A, {b ∈ B | R a b}.ncard = dA)
    (hB : ∀ b ∈ B, {a ∈ A | R a b}.ncard = dB) :
    A.ncard * dA = B.ncard * dB := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hL : A.ncard * dA = ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, if R a b then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card' A, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hset : ({b ∈ B | R a b}).toFinset = B.toFinset.filter (fun b ↦ R a b) := by
      ext b; simp
    rw [← Finset.card_filter, ← hset, ← Set.ncard_eq_toFinset_card' _]
    exact (hA a (Set.mem_toFinset.mp ha)).symm
  have hR : B.ncard * dB = ∑ b ∈ B.toFinset, ∑ a ∈ A.toFinset, if R a b then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card' B, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hset : ({a ∈ A | R a b}).toFinset = A.toFinset.filter (fun a ↦ R a b) := by
      ext a; simp
    rw [← Finset.card_filter, ← hset, ← Set.ncard_eq_toFinset_card' _]
    exact (hB b (Set.mem_toFinset.mp hb)).symm
  rw [hL, hR, Finset.sum_comm]

private lemma ncard_line_sdiff_point {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℓ : Projectivization.Subspace F V}
    (hℓ : Module.finrank F ℓ.submodule = 2) {P₀ : ℙ F V} (hP₀ : P₀ ∈ ℓ) :
    ((ℓ : Set (ℙ F V)) \ {P₀}).ncard = Nat.card F := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hℓcard : (ℓ : Set (ℙ F V)).ncard = Nat.card F + 1 := by
    rw [← Nat.card_coe_set_eq, Subspace.card_eq_pow_finrank_sub_one_div, hℓ]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1)
    rw [sub_one_mul_pow_sub_one_div]
    have h1 : 1 ≤ Nat.card F := by omega
    have h2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) h1
    zify [h1, h2]; ring
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hP₀) (Set.toFinite _), hℓcard,
    Set.ncard_singleton]
  omega

private lemma pairwiseDisjoint_sdiff_point_of_through {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P₀ : ℙ F V} {S : Set (Projectivization.Subspace F V)}
    (hS : ∀ ℓ ∈ S, Module.finrank F ℓ.submodule = 2 ∧ P₀ ∈ ℓ) :
    S.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro R ⟨hR1, hRP⟩ ⟨hR2, -⟩
  have : Module.Finite F ℓ₁.submodule := Module.finite_of_finrank_pos (by rw [(hS ℓ₁ hℓ₁).1]; omega)
  have : Module.Finite F ℓ₂.submodule := Module.finite_of_finrank_pos (by rw [(hS ℓ₂ hℓ₂).1]; omega)
  have hdim : Module.finrank F (joinLine P₀ R).submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm (Set.mem_singleton_iff.not.mp hRP))
  have heq1 : joinLine P₀ R = ℓ₁ := Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨(hS ℓ₁ hℓ₁).2, hR1⟩))
      (hdim.trans (hS ℓ₁ hℓ₁).1.symm))
  have heq2 : joinLine P₀ R = ℓ₂ := Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨(hS ℓ₂ hℓ₂).2, hR2⟩))
      (hdim.trans (hS ℓ₂ hℓ₂).1.symm))
  exact hne (heq1.symm.trans heq2)

private lemma ncard_pointPolarHyperplane_inter_eq_of_ncard_lines
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      1 + Nat.card F * (quadricLinesThrough Q P₀).ncard := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
  let A : Set (ℙ F V) := (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q
  have hP₀A : P₀ ∈ A := ⟨mem_pointPolarHyperplane_iff.mpr
    (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀), hP₀⟩
  have hpart : A \ {P₀} = ⋃ ℓ ∈ quadricLinesThrough Q P₀, ((ℓ : Set (ℙ F V)) \ {P₀}) := by
    ext R
    simp only [A, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff,
      Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨⟨hRH, hRQ⟩, hne⟩ ↦ ⟨joinLine P₀ R, ?_, mem_joinLine_right P₀ R, hne⟩, ?_⟩
    · refine mem_quadricLinesThrough_iff.mpr
        ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hne), mem_joinLine_left P₀ R, ?_⟩
      exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ hRQ).mpr
        (mem_pointPolarHyperplane_iff.mp hRH)
    · rintro ⟨ℓ, hℓ, hRℓ, hne⟩
      rw [mem_quadricLinesThrough_iff] at hℓ
      exact ⟨⟨quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ hRℓ, hℓ.2.2 hRℓ⟩, hne⟩
  have hdisj : (quadricLinesThrough Q P₀).PairwiseDisjoint
      (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) :=
    pairwiseDisjoint_sdiff_point_of_through fun ℓ hℓ ↦
      ⟨(mem_quadricLinesThrough_iff.mp hℓ).1, (mem_quadricLinesThrough_iff.mp hℓ).2.1⟩
  have hfib : ∀ ℓ ∈ quadricLinesThrough Q P₀, ((ℓ : Set (ℙ F V)) \ {P₀}).ncard = Nat.card F :=
    fun ℓ hℓ ↦ ncard_line_sdiff_point (mem_quadricLinesThrough_iff.mp hℓ).1
      (mem_quadricLinesThrough_iff.mp hℓ).2.1
  have hA_diff := ncard_biUnion_const hdisj hfib
  rw [← hpart] at hA_diff
  have hsplit : A.ncard = (A \ {P₀}).ncard + 1 := by
    have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hP₀A) (Set.toFinite _)
    rw [Set.ncard_singleton] at hs
    have h1 : 1 ≤ A.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P₀, hP₀A⟩)
    omega
  rw [hsplit, hA_diff]
  ring

private lemma ncard_projectiveQuadric_sdiff_pointPolarHyperplane
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    (projectiveQuadric Q \ (pointPolarHyperplane Q P₀ : Set (ℙ F V))).ncard =
      Nat.card F ^ (2 * r) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  let v₀ : V := P₀.rep
  have hv₀Q : Q v₀ = 0 := mem_projectiveQuadric_iff_rep.mp hP₀
  obtain ⟨v₁, hv₁Q, hpol01⟩ :=
    exists_isotropic_polar_eq_one_of_ker_eq_bot hQ.ker_polarBilin_eq_bot P₀.rep_ne_zero hv₀Q
  have hpol01' : QuadraticMap.polar Q v₀ v₁ = 1 := hpol01
  set H := Submodule.span F {v₀, v₁}
  set U := polarSubmodule Q H
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q hv₀Q hv₁Q hpol01'
  have hU_dim : Module.finrank F U = 2 * r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [finrank_span_hyperbolicPair hv₀Q hv₁Q hpol01', hQ.finrank_eq] at hsum
    dsimp only [H, U] at hsum ⊢
    omega
  let B : Set (ℙ F V) := projectiveQuadric Q \ (pointPolarHyperplane Q P₀ : Set (ℙ F V))
  let f : U → ℙ F V := fun u ↦
    mk F ((-Q u.1) • v₀ + v₁ + u.1) fun h0 ↦ by
      have h1 : QuadraticMap.polar Q v₀ ((-Q u.1) • v₀ + v₁ + u.1) = 1 := by
        have hu0 : QuadraticMap.polar Q v₀ u.1 = 0 :=
          (mem_polarSubmodule_iff.mp u.2) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
        simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
          hv₀Q, hpol01', hu0]
      rw [h0, QuadraticMap.polar_zero_right] at h1
      exact one_ne_zero h1.symm
  have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp heq
    have hc_eq : (c : F) • ((-Q u₂.1) • v₀ + v₁ + u₂.1) = (-Q u₁.1) • v₀ + v₁ + u₁.1 := by
      simpa [Units.smul_def] using hc
    have hc1 : (c : F) = 1 := by
      have h := congrArg (fun z ↦ QuadraticMap.polar Q v₀ z) hc_eq
      have hu₁ : QuadraticMap.polar Q v₀ u₁.1 = 0 :=
        (mem_polarSubmodule_iff.mp u₁.2) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      have hu₂ : QuadraticMap.polar Q v₀ u₂.1 = 0 :=
        (mem_polarSubmodule_iff.mp u₂.2) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, hv₀Q, hpol01', hu₁, hu₂, smul_zero, mul_zero, smul_eq_mul,
        zero_add, add_zero] at h
      rw [mul_one] at h
      exact h
    rw [hc1, one_smul] at hc_eq
    have hdiff : u₁.1 - u₂.1 = (-Q u₂.1 - (-Q u₁.1)) • v₀ := by
      have hhc : (-Q u₁.1 • v₀ + v₁ + u₁.1) - (-Q u₂.1 • v₀ + v₁ + u₂.1) = 0 :=
        sub_eq_zero.mpr hc_eq.symm
      calc u₁.1 - u₂.1
          = ((-Q u₁.1 • v₀ + v₁ + u₁.1) - (-Q u₂.1 • v₀ + v₁ + u₂.1)) +
              (-Q u₂.1 - (-Q u₁.1)) • v₀ := by module
        _ = (-Q u₂.1 - (-Q u₁.1)) • v₀ := by rw [hhc, zero_add]
    have hmem : u₁.1 - u₂.1 ∈ H ⊓ U :=
      ⟨hdiff ▸ Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩),
        U.sub_mem u₁.2 u₂.2⟩
    rw [hcomp.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  have hf_range : Set.range f = B := by
    ext R
    constructor
    · rintro ⟨u, rfl⟩
      have hu0 : QuadraticMap.polar Q v₀ u.1 = 0 :=
        (mem_polarSubmodule_iff.mp u.2) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      have hu1 : QuadraticMap.polar Q v₁ u.1 = 0 :=
        (mem_polarSubmodule_iff.mp u.2) v₁ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
      refine ⟨(mk_mem_projectiveQuadric_iff _).mpr ?_, fun hRH ↦ ?_⟩
      · have hQ1 : Q ((-Q u.1) • v₀ + v₁) = -Q u.1 := by
          rw [QuadraticMap.map_add Q, Q.map_smul, hv₀Q, hv₁Q, QuadraticMap.polar_smul_left, hpol01']
          simp
        rw [QuadraticMap.map_add Q, hQ1, QuadraticMap.polar_add_left,
          QuadraticMap.polar_smul_left, hu0, hu1]
        simp
      · dsimp only [f] at hRH
        rw [SetLike.mem_coe, mem_pointPolarHyperplane_iff, ← P₀.mk_rep,
          arePolarOrthogonal_mk_iff] at hRH
        have h1 : QuadraticMap.polar Q v₀ ((-Q u.1) • v₀ + v₁ + u.1) = 1 := by
          simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hv₀Q, hpol01', hu0]
        exact one_ne_zero (h1.symm.trans hRH)
    · rintro ⟨hRQ, hRH⟩
      have hpol : QuadraticMap.polar Q v₀ R.rep ≠ 0 := fun h0 ↦
        hRH (mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_iff_rep.mpr h0))
      let c : F := (QuadraticMap.polar Q v₀ R.rep)⁻¹
      let z : V := c • R.rep
      have hzQ : Q z = 0 := by simp [z, Q.map_smul, mem_projectiveQuadric_iff_rep.mp hRQ]
      have hz0 : QuadraticMap.polar Q v₀ z = 1 := by
        simp [z, c, QuadraticMap.polar_smul_right, hpol]
      let a : F := QuadraticMap.polar Q v₁ z
      let u : V := z - a • v₀ - v₁
      have huU : u ∈ U := mem_polarSubmodule_iff.mpr fun x hx ↦ by
        obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
        have hxu0 : QuadraticMap.polar Q v₀ u = 0 := by
          simp [u, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hv₀Q, hz0, hpol01']
        have hxu1 : QuadraticMap.polar Q v₁ u = 0 := by
          simp [u, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hv₁Q, QuadraticMap.polar_comm Q v₁ v₀, hpol01', a]
        simp [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hxu0, hxu1]
      have ha_eq : a = -Q u := by
        have hzu : z = (a • v₀ + v₁) + u := by simp [u]
        have hu0 : QuadraticMap.polar Q v₀ u = 0 :=
          (mem_polarSubmodule_iff.mp huU) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
        have hu1 : QuadraticMap.polar Q v₁ u = 0 :=
          (mem_polarSubmodule_iff.mp huU) v₁ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
        have hQav : Q (a • v₀ + v₁) = a := by
          rw [QuadraticMap.map_add Q, Q.map_smul, hv₀Q, hv₁Q, QuadraticMap.polar_smul_left, hpol01']
          simp
        rw [hzu, QuadraticMap.map_add Q, hQav, QuadraticMap.polar_add_left,
          QuadraticMap.polar_smul_left, hu0, hu1] at hzQ
        linear_combination hzQ
      refine ⟨⟨u, huU⟩, ?_⟩
      rw [← R.mk_rep, mk_eq_mk_iff']
      refine ⟨c, ?_⟩
      dsimp only [f]
      rw [← ha_eq]; simp [u, z]
  change B.ncard = Nat.card F ^ (2 * r)
  rw [← hf_range, Set.ncard_range_of_injective hf_inj, Module.natCard_eq_pow_finrank (K := F),
    hU_dim]

private theorem ncard_quadric_and_tangent_aux (r : ℕ) :
    ∀ {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
      {Q : QuadraticForm F V}, IsEllipticQuadricForm r Q →
        (projectiveQuadric Q).ncard = ellipticQuadricCard (Nat.card F) r ∧
        (1 ≤ r → ∀ P₀ ∈ projectiveQuadric Q,
          ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
            1 + Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1)) := by
  induction r with
  | zero =>
    intro F V _ _ _ _ Q hQ
    have han := (isEllipticQuadricForm_zero_iff.mp hQ).2.2
    have h0 : projectiveQuadric Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
      P.rep_ne_zero (han P.rep (mem_projectiveQuadric_iff_rep.mp hP))
    exact ⟨by simp [h0], fun h ↦ by omega⟩
  | succ r ih =>
    intro F V _ _ _ _ Q hQ
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (ℙ F V) := Quotient.finite _
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have htan : ∀ P₀ ∈ projectiveQuadric Q,
        ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
          1 + Nat.card F * ellipticQuadricCard (Nat.card F) r := fun P₀ hP₀ ↦ by
      have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (Nat.succ_pos r) hP₀
      rw [Nat.add_sub_cancel] at hQ'
      have hih := (ih hQ').1
      have hlines : (quadricLinesThrough Q P₀).ncard =
          (projectiveQuadric (quotientQuadricForm Q P₀ hP₀)).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (quadricLinesThroughEquiv hP₀)
      rw [ncard_pointPolarHyperplane_inter_eq_of_ncard_lines hP₀, hlines, hih]
    refine ⟨?_, fun _ P₀ hP₀ ↦ by simpa using htan P₀ hP₀⟩
    obtain ⟨W₀, hW₀, hW₀dim⟩ := hQ.exists_totallyIsotropic
    obtain ⟨v₀, hv₀W, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := W₀) (fun hb ↦ by rw [hb, finrank_bot] at hW₀dim; omega)
    let P₀ : ℙ F V := mk F v₀ hv₀ne
    have hP₀ : P₀ ∈ projectiveQuadric Q :=
      (mk_mem_projectiveQuadric_iff hv₀ne).mpr (hW₀.apply_eq_zero hv₀W)
    have hpart : (projectiveQuadric Q).ncard =
        ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard +
        (projectiveQuadric Q \ (pointPolarHyperplane Q P₀ : Set (ℙ F V))).ncard := by
      rw [Set.inter_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)]
    rw [hpart, htan P₀ hP₀, ncard_projectiveQuadric_sdiff_pointPolarHyperplane hQ hP₀,
      ellipticQuadricCard_succ hq r]
    ring

/-- **Point count on $Q^-(2r+1, q)$**: for any elliptic quadric form `Q` of rank `r` over a
finite field `F` of cardinality `q`, `(projectiveQuadric Q).ncard = ellipticQuadricCard q r`. -/
theorem ncard_projectiveQuadric {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    (projectiveQuadric Q).ncard = ellipticQuadricCard (Nat.card F) r :=
  (ncard_quadric_and_tangent_aux r hQ).1

/-- **Tangent hyperplane intersection count**: for `1 ≤ r` and `P₀ ∈ projectiveQuadric Q`,
`((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = 1 + q * k_{r - 1}`. -/
theorem ncard_pointPolarHyperplane_inter_projectiveQuadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      1 + Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1) :=
  (ncard_quadric_and_tangent_aux r hQ).2 hr P₀ hP₀

/-- **Non-tangent hyperplane intersection with external point's tangent hyperplane**: if
`1 ≤ r`, `IsNonTangentHyperplane Q H`, and `P₂ ∈ projectiveQuadric Q \ H`, then
`((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = k_{r - 1}`. -/
theorem ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H)
    {P₂ : ℙ F V} (hP₂Q : P₂ ∈ projectiveQuadric Q) (hP₂H : P₂ ∉ H) :
    ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      ellipticQuadricCard (Nat.card F) (r - 1) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  obtain ⟨P₀, _, rfl⟩ :=
    (isNonTangentHyperplane_iff_exists_notMem hQ.ker_polarBilin_eq_bot).mp hH
  let v₀ : V := P₀.rep
  let v₂ : V := P₂.rep
  have hv₂Q : Q v₂ = 0 := mem_projectiveQuadric_iff_rep.mp hP₂Q
  have hpol02 : QuadraticMap.polar Q v₀ v₂ ≠ 0 := fun h0 ↦
    hP₂H (mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_iff_rep.mpr h0))
  let v₂' : V := (QuadraticMap.polar Q v₀ v₂)⁻¹ • v₂
  have hv₂'Q : Q v₂' = 0 := by simp [v₂', Q.map_smul, hv₂Q]
  have hpol02' : QuadraticMap.polar Q v₀ v₂' = 1 := by
    simp [v₂', QuadraticMap.polar_smul_right, hpol02]
  let w₀ : V := v₀ - Q v₀ • v₂'
  have hw₀Q : Q w₀ = 0 := by
    have hw₀_eq : w₀ = v₀ + (-Q v₀) • v₂' := by dsimp only [w₀]; rw [sub_eq_add_neg, neg_smul]
    rw [hw₀_eq, QuadraticMap.map_add Q, Q.map_smul (-Q v₀) v₂', hv₂'Q,
      QuadraticMap.polar_smul_right, hpol02']
    simp
  have hpol_w₀v₂' : QuadraticMap.polar Q w₀ v₂' = 1 := by
    simp [w₀, QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hv₂'Q, hpol02']
  have hspan_eq : Submodule.span F {v₀, v₂} = Submodule.span F {w₀, v₂'} := by
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    · refine ⟨?_, ?_⟩
      · rw [show v₀ = w₀ + Q v₀ • v₂' by simp [w₀]]
        exact Submodule.add_mem _ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
          (Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩))
      · have hv₂_eq : (QuadraticMap.polar Q v₀ v₂) • v₂' = v₂ := by
          dsimp only [v₂']; rw [smul_smul, mul_inv_cancel₀ hpol02, one_smul]
        rw [← hv₂_eq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
    · refine ⟨?_, ?_⟩
      · dsimp only [w₀, v₂']; rw [smul_smul]
        exact Submodule.sub_mem _ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
          (Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩))
      · dsimp only [v₂']
        exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
  let U : Submodule F V := polarSubmodule Q (Submodule.span F {w₀, v₂'})
  have hsub_eq : (pointPolarHyperplane Q P₀ ⊓ pointPolarHyperplane Q P₂).submodule = U := by
    rw [Subspace.submodule_inf, submodule_pointPolarHyperplane, submodule_pointPolarHyperplane,
      ← polarSubmodule_sup, P₀.submodule_eq, P₂.submodule_eq, ← Submodule.span_union,
      Set.singleton_union, hspan_eq]
  have hset_eq : ((pointPolarHyperplane Q P₀ ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩
      projectiveQuadric Q) = (U.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q := by
    rw [← Subspace.coe_inf,
      ← Subspace.submodule.symm_apply_apply (pointPolarHyperplane Q P₀ ⊓ pointPolarHyperplane Q P₂),
      hsub_eq]
  rw [hset_eq]
  let e : U ≃ₗ[F] U := LinearEquiv.refl F U
  have he : QuadraticMap.IsSimilitudeWith (Q.restrict U) (Q.restrict U) ((1 : Fˣ) : F)
      e.toLinearMap := fun _ ↦ by simp [e]
  rw [ncard_projectivization_inter_of_isSimilitudeWith e he]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  exact ncard_projectiveQuadric
    (isEllipticQuadricForm_restrict_polarSubmodule_span_pair hQ hw₀Q hv₂'Q hpol_w₀v₂')

private lemma exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hV : 3 ≤ Module.finrank F V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis F V
  let emb : (Fin 3 → F) →ₗ[F] V :=
    ∑ i : Fin 3, (LinearMap.proj i).smulRight (b ⟨i.1, by omega⟩)
  have hemb_inj : Function.Injective emb := (injective_iff_map_eq_zero emb).mpr fun x hx ↦ by
    have hlin := b.linearIndependent
    have hsum : ∑ i : Fin 3, x i • b ⟨i.1, by omega⟩ = 0 := by
      simpa [emb, LinearMap.sum_apply, LinearMap.smulRight_apply] using hx
    have hc : ∀ i : Fin 3, x i = 0 := fun i ↦ by
      let c : Fin (Module.finrank F V) → F := fun j ↦
        if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0
      have hsum' : ∑ j : Fin (Module.finrank F V), c j • b j = 0 := by
        have hpart : ∑ j : Fin (Module.finrank F V), c j • b j =
            ∑ i : Fin 3, x i • b ⟨i.1, by omega⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (Module.finrank F V) ↦ j.1 < 3)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank F V) ↦ ¬ j.1 < 3),
              c j • b j = 0 := Finset.sum_eq_zero fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [c, hj]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by simpa using hj⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ ↦ ⟨⟨i.1, by omega⟩, by simp, rfl⟩)
            (fun j hj ↦ by
              have hj' : j.1 < 3 := by simpa using hj
              simp [c, hj'])
        rw [hpart, hsum]
      have hc0 := Fintype.linearIndependent_iff.mp hlin c hsum' ⟨i.1, by omega⟩
      simpa [c, i.2] using hc0
    ext i; exact hc i
  let Q' : QuadraticForm F (Fin 3 → F) := Q.comp emb
  let e₀ : Fin 3 → F := Pi.single 0 (1 : F)
  let e₁ : Fin 3 → F := Pi.single 1 (1 : F)
  let e₂ : Fin 3 → F := Pi.single 2 (1 : F)
  let f : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (Q' e₀) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (Q' e₁) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (Q' e₂) * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (QuadraticMap.polar Q' e₀ e₁) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (QuadraticMap.polar Q' e₀ e₂) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (QuadraticMap.polar Q' e₁ e₂) * MvPolynomial.X 1 * MvPolynomial.X 2
  have heval : ∀ x : Fin 3 → F, MvPolynomial.eval x f = Q' x := fun x ↦ by
    have hx : x = x 0 • e₀ + (x 1 • e₁ + x 2 • e₂) := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂]
    conv_rhs => rw [hx]
    rw [QuadraticMap.map_add Q', QuadraticMap.map_add Q', Q'.map_smul, Q'.map_smul, Q'.map_smul,
      QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
    simp only [f, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
    ring
  have hterm₁ (c : F) (i : Fin 3) :
      (MvPolynomial.C c * MvPolynomial.X i ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hterm₂ (c : F) (i j : Fin 3) :
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans <|
      Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_X i).le)
        (MvPolynomial.totalDegree_X j).le
  have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    have hle : f.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le
              ((MvPolynomial.totalDegree_add _ _).trans
                (max_le (hterm₁ _ _) (hterm₁ _ _))) (hterm₁ _ _))) (hterm₂ _ _ _)))
            (hterm₂ _ _ _))) (hterm₂ _ _ _))
    omega
  cases nonempty_fintype F
  classical
  have hdvd := char_dvd_card_solutions (K := F) (ringChar F) hdeg
  let sol₀ : {x : Fin 3 → F // MvPolynomial.eval x f = 0} := ⟨0, by rw [heval, map_zero]⟩
  have hone_lt : 1 < Fintype.card {x : Fin 3 → F // MvPolynomial.eval x f = 0} :=
    (CharP.char_is_prime F (ringChar F)).one_lt.trans_le
      (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨sol₀⟩) hdvd)
  obtain ⟨⟨u, hu⟩, hu_ne⟩ := Fintype.exists_ne_of_one_lt_card hone_lt sol₀
  have hu0 : u ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  have hQu : Q (emb u) = 0 := by change Q' u = 0; rw [← heval u]; exact hu
  exact ⟨emb u, fun h0 ↦ hu0 (hemb_inj (h0.trans (map_zero emb).symm)), hQu⟩

private lemma nonTangentHyperplane_basis_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 1 Q)
    {P₀ : ℙ F V} (hP₀Q : P₀ ∉ projectiveQuadric Q) :
    ∃ z e f : V,
      z ∈ (pointPolarHyperplane Q P₀).submodule ∧
      e ∈ (pointPolarHyperplane Q P₀).submodule ∧
      f ∈ (pointPolarHyperplane Q P₀).submodule ∧
      Q z ≠ 0 ∧ Q e = 0 ∧ Q f = 0 ∧
      QuadraticMap.polar Q e f = 1 ∧
      QuadraticMap.polar Q z e = 0 ∧
      QuadraticMap.polar Q z f = 0 := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  let v₀ : V := P₀.rep
  have hv₀Q : Q v₀ ≠ 0 := fun h ↦ hP₀Q (mem_projectiveQuadric_iff_rep.mpr h)
  have hH_dim : Module.finrank F (pointPolarHyperplane Q P₀).submodule = 3 := by
    have h := finrank_submodule_pointPolarHyperplane_add_one hQ.ker_polarBilin_eq_bot P₀
    rw [hQ.finrank_eq] at h; omega
  obtain ⟨v₂, hv₂ne, hv₂Q⟩ := exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three
    (Q.restrict (pointPolarHyperplane Q P₀).submodule) (by omega)
  let e : V := v₂.1
  have heH : e ∈ (pointPolarHyperplane Q P₀).submodule := v₂.2
  have heQ : Q e = 0 := hv₂Q
  have he0 : e ≠ 0 := Subtype.coe_injective.ne hv₂ne
  by_cases h2 : (2 : F) = 0
  · have hv₀H : v₀ ∈ (pointPolarHyperplane Q P₀).submodule := by
      rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff]
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (P₀.submodule_eq ▸ hw)
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat, h2, zero_mul, smul_zero]
    have hex_y : ∃ y ∈ (pointPolarHyperplane Q P₀).submodule, QuadraticMap.polar Q e y ≠ 0 := by
      by_contra hno
      push Not at hno
      have hle : (pointPolarHyperplane Q P₀).submodule ≤ polarSubmodule Q (F ∙ e) :=
        fun y hy ↦ mem_polarSubmodule_iff.mpr fun w hw ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          rw [QuadraticMap.polar_smul_left, hno y hy, smul_zero]
      have hdim_pol : Module.finrank F (polarSubmodule Q (F ∙ e)) = 3 := by
        have h := finrank_add_finrank_polarSubmodule hQ.ker_polarBilin_eq_bot (F ∙ e)
        rw [finrank_span_singleton he0, hQ.finrank_eq] at h; omega
      have heq_sub : (pointPolarHyperplane Q P₀).submodule = polarSubmodule Q (F ∙ e) :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [hH_dim, hdim_pol])
      have heq_p := congrArg (polarSubmodule Q) heq_sub
      rw [submodule_pointPolarHyperplane, polarSubmodule_polarSubmodule hQ.ker_polarBilin_eq_bot,
        polarSubmodule_polarSubmodule hQ.ker_polarBilin_eq_bot] at heq_p
      have hv₀_mem : v₀ ∈ F ∙ e := heq_p ▸
        (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self v₀)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₀_mem
      exact hv₀Q (by rw [← hc, Q.map_smul, heQ, smul_zero])
    obtain ⟨y, hyH, hy_pol⟩ := hex_y
    let y' : V := (QuadraticMap.polar Q e y)⁻¹ • y
    have hy'H : y' ∈ (pointPolarHyperplane Q P₀).submodule := Submodule.smul_mem _ _ hyH
    have hy'_pol : QuadraticMap.polar Q e y' = 1 := by
      simp [y', QuadraticMap.polar_smul_right, hy_pol]
    let f : V := y' - Q y' • e
    have hfH : f ∈ (pointPolarHyperplane Q P₀).submodule :=
      Submodule.sub_mem _ hy'H (Submodule.smul_mem _ _ heH)
    have hfQ : Q f = 0 := by
      have hf_eq : f = y' + (-Q y') • e := by dsimp only [f]; rw [sub_eq_add_neg, neg_smul]
      rw [hf_eq, QuadraticMap.map_add Q, Q.map_smul (-Q y') e, heQ,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q y' e, hy'_pol]
      simp
    have hpol_ef : QuadraticMap.polar Q e f = 1 := by
      simp [f, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, heQ, hy'_pol]
    have hpol_ze : QuadraticMap.polar Q v₀ e = 0 := by
      have h := heH
      rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff] at h
      exact h v₀ (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self v₀)
    have hpol_zf : QuadraticMap.polar Q v₀ f = 0 := by
      rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff] at hfH
      exact hfH v₀ (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self v₀)
    exact ⟨v₀, e, f, hv₀H, heH, hfH, hv₀Q, heQ, hfQ, hpol_ef, hpol_ze, hpol_zf⟩
  · have hv₀_not : v₀ ∉ (pointPolarHyperplane Q P₀).submodule := fun hv₀H ↦ by
      rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff] at hv₀H
      have h := hv₀H v₀ (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self v₀)
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero] at h
      exact hv₀Q (h.resolve_left h2)
    have htop : P₀.submodule ⊔ (pointPolarHyperplane Q P₀).submodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        have h := Submodule.finrank_sup_span_singleton hv₀_not
        rw [P₀.submodule_eq] at ⊢; rw [sup_comm, h, hH_dim, hQ.finrank_eq]
    have hkerH :
        LinearMap.ker (Q.restrict (pointPolarHyperplane Q P₀).submodule).polarBilin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxV : (x : V) ∈ LinearMap.ker Q.polarBilin := by
        rw [LinearMap.mem_ker]; ext y
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := y))
        have hxa : QuadraticMap.polar Q (x : V) a = 0 := by
          rw [QuadraticMap.polar_comm]
          have hx2 : (x : V) ∈ polarSubmodule Q P₀.submodule :=
            (submodule_pointPolarHyperplane Q P₀) ▸ x.2
          exact (mem_polarSubmodule_iff.mp hx2) a ha
        have hxb : QuadraticMap.polar Q (x : V) b = 0 := by
          simpa [QuadraticMap.polarBilin_apply_apply, LinearMap.domRestrict₁₂_apply] using
            LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨b, hb⟩
        simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right, hxa, hxb]
      rw [hQ.ker_polarBilin_eq_bot, Submodule.mem_bot] at hxV
      exact Subtype.ext hxV
    obtain ⟨f, hfQ, hpol_ef⟩ := exists_isotropic_polar_eq_one_of_ker_eq_bot hkerH hv₂ne hv₂Q
    set H_pair := Submodule.span F {v₂, f}
    set U_H := polarSubmodule (Q.restrict (pointPolarHyperplane Q P₀).submodule) H_pair
    have hcompH := isCompl_span_hyperbolicPair_polarSubmodule
      (Q.restrict (pointPolarHyperplane Q P₀).submodule) hv₂Q hfQ hpol_ef
    have hUH_dim : Module.finrank F U_H = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompH
      rw [finrank_span_hyperbolicPair hv₂Q hfQ hpol_ef] at hsum
      dsimp only [H_pair, U_H] at hsum ⊢
      omega
    obtain ⟨z, hzU, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := U_H) (fun hb ↦ by rw [hb, finrank_bot] at hUH_dim; omega)
    have hz0 : (z : V) ≠ 0 := Subtype.coe_injective.ne hzne
    have hze : QuadraticMap.polar Q z.1 e = 0 := by
      rw [QuadraticMap.polar_comm]
      exact (mem_polarSubmodule_iff.mp hzU) v₂ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
    have hzf : QuadraticMap.polar Q z.1 f.1 = 0 := by
      rw [QuadraticMap.polar_comm]
      exact (mem_polarSubmodule_iff.mp hzU) f (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
    have hpol_ef' : QuadraticMap.polar Q e f.1 = 1 := hpol_ef
    have hzQ : Q z.1 ≠ 0 := fun h0 ↦ by
      let W₂ : Submodule F V := Submodule.span F {z.1, e}
      have hW₂_ti : Q.IsTotallyIsotropic W₂ := by
        rw [QuadraticMap.isTotallyIsotropic_iff]
        intro x hx
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
        rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, h0, heQ,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hze]
        simp
      have hli₂ : LinearIndependent F ![z.1, e] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • z.1 + c 1 • e = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 = 0 := by
          have h := congrArg (fun x ↦ QuadraticMap.polar Q f.1 x) hsum
          simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_comm Q f.1 z.1, hzf, QuadraticMap.polar_comm Q f.1 e,
            hpol_ef'] using h
        have hc0 : c 0 = 0 := by
          rw [hc1, zero_smul, add_zero, smul_eq_zero] at hsum; exact hsum.resolve_right hz0
        intro i; fin_cases i <;> assumption
      have hrg₂ : Set.range ![z.1, e] = {z.1, e} := by
        ext x; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      have hW₂_dim : Module.finrank F W₂ = 2 := by
        change Module.finrank F (Submodule.span F {z.1, e}) = 2
        rw [← hrg₂, finrank_span_eq_card hli₂, Fintype.card_fin]
      have hle1 := hQ.finrank_le hW₂_ti
      omega
    exact ⟨z.1, e, f.1, z.2, heH, f.2, hzQ, heQ, hfQ, hpol_ef', hze, hzf⟩

private lemma ncard_nonTangentHyperplane_inter_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 1 Q)
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H) :
    ((H : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = Nat.card F + 1 := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  obtain ⟨P₀, hP₀Q, rfl⟩ :=
    (isNonTangentHyperplane_iff_exists_notMem hQ.ker_polarBilin_eq_bot).mp hH
  have hH_dim : Module.finrank F (pointPolarHyperplane Q P₀).submodule = 3 := by
    have h := finrank_submodule_pointPolarHyperplane_add_one hQ.ker_polarBilin_eq_bot P₀
    rw [hQ.finrank_eq] at h; omega
  obtain ⟨z, e, f, hzH, heH, hfH, hzQ, heQ, hfQ, hpol_ef, hpol_ze, hpol_zf⟩ :=
    nonTangentHyperplane_basis_one hQ hP₀Q
  have hz0 : z ≠ 0 := fun h ↦ hzQ (by rw [h, map_zero])
  have hlin : ∀ a b c : F, a • z + b • e + c • f = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h0 ↦ by
    have hc : c = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        heQ, QuadraticMap.polar_comm Q e z, hpol_ze, hpol_ef] using
        congrArg (fun x ↦ QuadraticMap.polar Q e x) h0
    have hb : b = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hfQ, QuadraticMap.polar_comm Q f z, hpol_zf, QuadraticMap.polar_comm Q f e, hpol_ef] using
        congrArg (fun x ↦ QuadraticMap.polar Q f x) h0
    have ha : a = 0 := by
      rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at h0
      exact h0.resolve_right hz0
    exact ⟨ha, hb, hc⟩
  have hli : LinearIndependent F ![z, e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • z + c 1 • e + c 2 • f = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    obtain ⟨h0, h1, h2⟩ := hlin (c 0) (c 1) (c 2) hsum
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span F {z, e, f} = (pointPolarHyperplane Q P₀).submodule := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset hzH (Set.pair_subset heH hfH))) ?_
    have hrg : Set.range ![z, e, f] = {z, e, f} := by
      ext x; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    rw [← hrg, finrank_span_eq_card hli, Fintype.card_fin, hH_dim]
  have hQ_comb : ∀ a b c : F, Q (a • z + b • e + c • f) = a ^ 2 * Q z + b * c := fun a b c ↦ by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, Q.map_smul,
      heQ, hfQ, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol_ze, hpol_zf, hpol_ef]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; ring
  have hdecomp : ∀ w ∈ (pointPolarHyperplane Q P₀).submodule,
      ∃ a b c : F, w = a • z + b • e + c • f := fun w hw ↦ by
    rw [← hspan] at hw
    have hle : Submodule.span F {z, e, f} ≤ (F ∙ z) ⊔ ((F ∙ e) ⊔ (F ∙ f)) :=
      Submodule.span_le.mpr (Set.insert_subset (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self z)) (Set.pair_subset
        (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)))
        (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)))))
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hle hw)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨v₁, hv₁, v₂', hv₂', rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂'
    exact ⟨a, b, c, (add_assoc _ _ _).symm⟩
  have hf0 : f ≠ 0 := fun h ↦ by
    rw [h, QuadraticMap.polar_zero_right] at hpol_ef; exact one_ne_zero hpol_ef.symm
  let pf : ℙ F V := mk F f hf0
  let cMap : F → ℙ F V := fun a ↦
    mk F (a • z + (1 : F) • e + (-(a ^ 2 * Q z)) • f) (fun h ↦ one_ne_zero (hlin a 1 _ h).2.1)
  have hcMap_inj : Function.Injective cMap := fun a₁ a₂ h ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hl := hlin ((u : F) * a₂ - a₁) ((u : F) - 1)
      ((u : F) * -(a₂ ^ 2 * Q z) - -(a₁ ^ 2 * Q z)) (by
        have hu' : (u : F) • (a₂ • z + (1 : F) • e + (-(a₂ ^ 2 * Q z)) • f) -
            (a₁ • z + (1 : F) • e + (-(a₁ ^ 2 * Q z)) • f) = 0 := by
          rw [← Units.smul_def, hu, sub_self]
        convert hu' using 1; module)
    rw [sub_eq_zero.mp hl.2.1, one_mul, sub_eq_zero] at hl
    exact hl.1.symm
  have hpf_not : pf ∉ Set.range cMap := fun ⟨a, ha⟩ ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp ha
    exact neg_ne_zero.mpr one_ne_zero (hlin (-a) (-1) ((u : F) - -(a ^ 2 * Q z)) (by
      have hu' : (u : F) • f - (a • z + (1 : F) • e + (-(a ^ 2 * Q z)) • f) = 0 := by
        rw [← Units.smul_def, hu, sub_self]
      convert hu' using 1; module)).2.1
  have heq : (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ projectiveQuadric Q =
      insert pf (Set.range cMap) := by
    ext x; constructor
    · rintro ⟨hxH, hxQ⟩
      obtain ⟨a, b, c, hx_eq⟩ := hdecomp x.rep
        ((Subspace.mem_submodule_iff _ x.rep_ne_zero).mpr (by rwa [x.mk_rep]))
      have hQx : a ^ 2 * Q z + b * c = 0 := by
        rw [← hQ_comb, ← hx_eq]; exact mem_projectiveQuadric_iff_rep.mp hxQ
      by_cases hb : b = 0
      · subst hb
        have ha : a = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQx)).resolve_right hzQ)
        subst ha
        have hc : c ≠ 0 := fun hc0 ↦ x.rep_ne_zero (by simp [hx_eq, hc0])
        exact Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 c hc, by rw [hx_eq]; simp [Units.smul_def]⟩
      · refine Or.inr ⟨a / b, ?_⟩
        rw [← x.mk_rep, mk_eq_mk_iff]
        refine ⟨Units.mk0 b⁻¹ (inv_ne_zero hb), ?_⟩
        have hc_eq : b⁻¹ * c = -((a / b) ^ 2 * Q z) := by field_simp [hb]; linear_combination hQx
        rw [hx_eq]
        simp only [Units.smul_def, Units.val_mk0, smul_add, smul_smul, inv_mul_cancel₀ hb, hc_eq]
        rw [div_eq_mul_inv, mul_comm a b⁻¹]
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨(Subspace.mem_submodule_iff _ hf0).mp hfH,
          (mk_mem_projectiveQuadric_iff hf0).mpr hfQ⟩
      · exact ⟨(Subspace.mem_submodule_iff _ _).mp
          ((pointPolarHyperplane Q P₀).submodule.add_mem
            ((pointPolarHyperplane Q P₀).submodule.add_mem
              ((pointPolarHyperplane Q P₀).submodule.smul_mem _ hzH)
              ((pointPolarHyperplane Q P₀).submodule.smul_mem _ heH))
            ((pointPolarHyperplane Q P₀).submodule.smul_mem _ hfH)),
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [hQ_comb]; ring)⟩
  rw [heq, Set.ncard_insert_of_notMem hpf_not (Set.toFinite _),
    Set.ncard_range_of_injective hcMap_inj]

private lemma ncard_nonTangentHyperplane_inf_pointPolarHyperplane_of_mem_step
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm (r + 2) Q)
    {P₂ : ℙ F V} (hP₂Q : P₂ ∈ projectiveQuadric Q)
    (hIH : ∀ {Q' : QuadraticForm F (TangentQuotient Q P₂)},
      IsEllipticQuadricForm (r + 1) Q' →
      ∀ {H' : Projectivization.Subspace F (TangentQuotient Q P₂)}, IsNonTangentHyperplane Q' H' →
      ((H' : Set (ℙ F (TangentQuotient Q P₂))) ∩ projectiveQuadric Q').ncard =
        (Nat.card F ^ (2 * (r + 1)) - 1) / (Nat.card F - 1))
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H) (hP₂H : P₂ ∈ H) :
    ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (Nat.card F ^ (2 * (r + 2) - 1) - 1) / (Nat.card F - 1) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨P₀, hP₀Q, rfl⟩ :=
    (isNonTangentHyperplane_iff_exists_notMem hQ.ker_polarBilin_eq_bot).mp hH
  let Q₂ := polarSubmodule Q P₂.submodule
  let N₂ := P₂.submodule.comap Q₂.subtype
  have hP₀Q₂ : P₀.rep ∈ Q₂ := by
    have hP₀_in : P₀ ∈ pointPolarHyperplane Q P₂ :=
      mem_pointPolarHyperplane_iff.mpr
        (arePolarOrthogonal_symm (mem_pointPolarHyperplane_iff.mp hP₂H))
    have hmem : P₀.rep ∈ (pointPolarHyperplane Q P₂).submodule := by
      rw [← P₀.mk_rep, ← Subspace.mem_submodule_iff _ P₀.rep_ne_zero] at hP₀_in
      exact hP₀_in
    rwa [submodule_pointPolarHyperplane] at hmem
  have hP₀_notN : (⟨P₀.rep, hP₀Q₂⟩ : Q₂) ∉ N₂ := fun hmem ↦ by
    have heq : P₀ = P₂ := submodule_injective <| Submodule.eq_of_le_of_finrank_eq
      (by rw [P₀.submodule_eq, Submodule.span_singleton_le_iff_mem]; exact hmem)
      (P₀.finrank_submodule.trans P₂.finrank_submodule.symm)
    exact hP₀Q (heq ▸ hP₂Q)
  have hP₀'0 : (Submodule.Quotient.mk ⟨P₀.rep, hP₀Q₂⟩ : TangentQuotient Q P₂) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  let P₀' : ℙ F (TangentQuotient Q P₂) := mk F (Submodule.Quotient.mk ⟨P₀.rep, hP₀Q₂⟩) hP₀'0
  have hP₀'Q : P₀' ∉ projectiveQuadric (quotientQuadricForm Q P₂ hP₂Q) := by
    rw [mk_mem_projectiveQuadric_iff, quotientQuadricForm_mk]
    exact fun h ↦ hP₀Q (mem_projectiveQuadric_iff_rep.mpr h)
  let Q' := quotientQuadricForm Q P₂ hP₂Q
  have hQ' : IsEllipticQuadricForm (r + 1) Q' := by
    simpa using isEllipticQuadricForm_quotientQuadricForm hQ (by omega) hP₂Q
  let H' := pointPolarHyperplane Q' P₀'
  have hH' : IsNonTangentHyperplane Q' H' :=
    (isNonTangentHyperplane_iff_exists_notMem hQ'.ker_polarBilin_eq_bot).mpr ⟨P₀', hP₀'Q, rfl⟩
  have hH'_card := hIH hQ' hH'
  let S : Set (Projectivization.Subspace F V) :=
    {ℓ ∈ quadricLinesThrough Q P₂ | ℓ ≤ pointPolarHyperplane Q P₀}
  have hS_card :
      S.ncard = ((H' : Set (ℙ F (TangentQuotient Q P₂))) ∩ projectiveQuadric Q').ncard := by
    let φ : S → ↥((H' : Set (ℙ F (TangentQuotient Q P₂))) ∩ projectiveQuadric Q') := fun ℓ ↦
      ⟨quadricLinesThroughEquiv hP₂Q ⟨ℓ.1, ℓ.2.1⟩, ?_,
        (quadricLinesThroughEquiv hP₂Q ⟨ℓ.1, ℓ.2.1⟩).2⟩
    · refine Nat.card_coe_set_eq _ ▸ (Nat.card_coe_set_eq _ ▸ ?_)
      have hφ_bij : Function.Bijective φ := by
        refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
        · have := congrArg (fun z ↦ (z.1 : ℙ F (TangentQuotient Q P₂))) hab
          exact Subtype.ext (congrArg (fun z : quadricLinesThrough Q P₂ ↦ z.1)
            ((quadricLinesThroughEquiv hP₂Q).injective (Subtype.ext this)))
        · obtain ⟨ℓ, hℓ⟩ := (quadricLinesThroughEquiv hP₂Q).surjective ⟨y.1, y.2.2⟩
          have hℓ_le : ℓ.1 ≤ pointPolarHyperplane Q P₀ := by
            have hyH' := y.2.1
            rw [SetLike.mem_coe, mem_pointPolarHyperplane_iff, arePolarOrthogonal_iff] at hyH'
            rw [← Subspace.submodule.map_rel_iff, submodule_pointPolarHyperplane]
            intro v hv
            rw [mem_polarSubmodule_iff]; intro w hw
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (P₀.submodule_eq ▸ hw)
            have hvQ₂ : v ∈ Q₂ :=
              (Subspace.submodule.monotone
                (quadricLinesThrough_le_pointPolarHyperplane hP₂Q ℓ.2)).trans_eq
                (submodule_pointPolarHyperplane Q P₂) hv
            have hx_sub : (quadricLinesThroughEquiv hP₂Q ℓ : ℙ F (TangentQuotient Q P₂)) = y.1 :=
              congrArg Subtype.val hℓ
            have hv_mem : Submodule.Quotient.mk ⟨v, hvQ₂⟩ ∈ y.1.submodule := by
              rw [← hx_sub, submodule_quadricLinesThroughEquiv_apply]
              exact Submodule.mem_map_of_mem hv
            have hpol := hyH' (Submodule.Quotient.mk ⟨P₀.rep, hP₀Q₂⟩)
              (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _)
              (Submodule.Quotient.mk ⟨v, hvQ₂⟩) hv_mem
            rw [polar_quotientQuadricForm_mk] at hpol
            rw [QuadraticMap.polar_smul_left, hpol, smul_zero]
          refine ⟨⟨ℓ.1, ℓ.2, hℓ_le⟩, Subtype.ext ?_⟩
          dsimp only [φ]
          exact congrArg Subtype.val hℓ
      exact Nat.card_congr (Equiv.ofBijective φ hφ_bij)
    · rw [SetLike.mem_coe, mem_pointPolarHyperplane_iff, arePolarOrthogonal_iff]
      intro u hu v hv
      have hu' : u ∈ P₀'.submodule := hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [submodule_mk] at hu')
      rw [submodule_quadricLinesThroughEquiv_apply, Submodule.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [QuadraticMap.polar_smul_left, Submodule.mkQ_apply, polar_quotientQuadricForm_mk]
      have hwH : w.1 ∈ (pointPolarHyperplane Q P₀).submodule := Subspace.submodule.monotone ℓ.2.2 hw
      rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff] at hwH
      rw [hwH P₀.rep (P₀.submodule_eq ▸ Submodule.mem_span_singleton_self _), smul_zero]
  let A : Set (ℙ F V) := (pointPolarHyperplane Q P₀ ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩
    projectiveQuadric Q
  have hP₂A : P₂ ∈ A := ⟨⟨hP₂H, mem_pointPolarHyperplane_iff.mpr
    (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₂Q)⟩, hP₂Q⟩
  have hpart : A \ {P₂} = ⋃ ℓ ∈ S, ((ℓ : Set (ℙ F V)) \ {P₂}) := by
    ext R
    simp only [A, S, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨⟨⟨hRH, hRP⟩, hRQ⟩, hne⟩ ↦ ⟨joinLine P₂ R, ⟨?_, ?_⟩, mem_joinLine_right P₂ R, hne⟩,
      ?_⟩
    · refine mem_quadricLinesThrough_iff.mpr
        ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hne), mem_joinLine_left P₂ R, ?_⟩
      exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₂Q hRQ).mpr
        (mem_pointPolarHyperplane_iff.mp hRP)
    · exact joinLine_le_iff.mpr ⟨hP₂H, hRH⟩
    · rintro ⟨ℓ, ⟨hℓ, hℓH⟩, hRℓ, hne⟩
      have hℓ' := mem_quadricLinesThrough_iff.mp hℓ
      exact ⟨⟨⟨hℓH hRℓ, quadricLinesThrough_le_pointPolarHyperplane hP₂Q hℓ hRℓ⟩,
        hℓ'.2.2 hRℓ⟩, hne⟩
  have hdisj : S.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₂})) :=
    pairwiseDisjoint_sdiff_point_of_through fun ℓ hℓ ↦
      ⟨(mem_quadricLinesThrough_iff.mp hℓ.1).1, (mem_quadricLinesThrough_iff.mp hℓ.1).2.1⟩
  have hA_diff := ncard_biUnion_const hdisj fun ℓ hℓ ↦
    ncard_line_sdiff_point (mem_quadricLinesThrough_iff.mp hℓ.1).1
      (mem_quadricLinesThrough_iff.mp hℓ.1).2.1
  rw [← hpart] at hA_diff
  have hsplit : A.ncard = (A \ {P₂}).ncard + 1 := by
    have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hP₂A) (Set.toFinite _)
    rw [Set.ncard_singleton] at hs
    have h1 : 1 ≤ A.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P₂, hP₂A⟩)
    omega
  change A.ncard = _
  rw [hsplit, hA_diff, hS_card, hH'_card]
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1)
  rw [mul_add, mul_one, ← mul_assoc, sub_one_mul_pow_sub_one_div, sub_one_mul_pow_sub_one_div]
  have h1 : 1 ≤ Nat.card F := by omega
  have h2 : 1 ≤ Nat.card F ^ (2 * (r + 1)) := Nat.one_le_pow _ _ h1
  have h3 : 1 ≤ Nat.card F ^ (2 * (r + 2) - 1) := Nat.one_le_pow _ _ h1
  rw [show 2 * (r + 2) - 1 = 2 * (r + 1) + 1 by omega, pow_succ'] at h3 ⊢
  zify [h1, h2, h3]
  ring

private theorem ncard_nonTangent_aux (m : ℕ) :
    ∀ {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
      {Q : QuadraticForm F V}, IsEllipticQuadricForm (m + 1) Q →
      ∀ {H : Projectivization.Subspace F V}, IsNonTangentHyperplane Q H →
      ((H : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
        (Nat.card F ^ (2 * (m + 1)) - 1) / (Nat.card F - 1) ∧
      ∀ {P₂ : ℙ F V}, P₂ ∈ projectiveQuadric Q → P₂ ∈ H →
        ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
          (Nat.card F ^ (2 * (m + 1) - 1) - 1) / (Nat.card F - 1) := by
  induction m with
  | zero =>
    intro F V _ _ _ _ Q hQ H hH
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (ℙ F V) := Quotient.finite _
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have h1 := ncard_nonTangentHyperplane_inter_one hQ hH
    have heq1 : (Nat.card F ^ (2 * (0 + 1)) - 1) / (Nat.card F - 1) = Nat.card F + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1)
      rw [sub_one_mul_pow_sub_one_div]
      have hle : 1 ≤ Nat.card F := by omega
      have hle2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) hle
      zify [hle, hle2]; ring
    refine ⟨h1.trans heq1.symm, fun {P₂} hP₂Q hP₂H ↦ ?_⟩
    have htan1 : ((pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = 1 := by
      simpa using ncard_pointPolarHyperplane_inter_projectiveQuadric hQ (le_refl 1) hP₂Q
    have hsub : ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q) ⊆
        (pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q :=
      fun x hx ↦ ⟨hx.1.2, hx.2⟩
    have hmem : P₂ ∈ (H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q :=
      ⟨⟨hP₂H, mem_pointPolarHyperplane_iff.mpr
        (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₂Q)⟩, hP₂Q⟩
    have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq htan1
    have hge1 : 1 ≤ ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P₂, hmem⟩)
    have hcard_one : (Nat.card F ^ (2 * (0 + 1) - 1) - 1) / (Nat.card F - 1) = 1 := by
      simp [Nat.div_self (by omega : 0 < Nat.card F - 1)]
    omega
  | succ m ih =>
    intro F V _ _ _ _ Q hQ H hH
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (ℙ F V) := Quotient.finite _
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hC : ∀ {P₂ : ℙ F V}, P₂ ∈ projectiveQuadric Q → P₂ ∈ H →
        ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
          (Nat.card F ^ (2 * (m + 2) - 1) - 1) / (Nat.card F - 1) := fun {P₂} hP₂Q hP₂H ↦
      ncard_nonTangentHyperplane_inf_pointPolarHyperplane_of_mem_step hQ hP₂Q
        (fun {Q'} hQ' {H'} hH' ↦ (ih hQ' hH').1) hH hP₂H
    refine ⟨?_, fun hP₂Q hP₂H ↦ hC hP₂Q hP₂H⟩
    set q := Nat.card F
    let A : Set (ℙ F V) := (H : Set (ℙ F V)) ∩ projectiveQuadric Q
    let B : Set (ℙ F V) := projectiveQuadric Q \ (H : Set (ℙ F V))
    have hQ_card := ncard_projectiveQuadric hQ
    have hAB_sum : A.ncard + B.ncard = ellipticQuadricCard q (m + 2) := by
      rw [← hQ_card]
      dsimp only [A, B]
      rw [Set.inter_comm]
      exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
    let dA : ℕ := (1 + q * ellipticQuadricCard q (m + 1)) -
      (q ^ (2 * (m + 2) - 1) - 1) / (q - 1)
    let dB : ℕ := ellipticQuadricCard q (m + 1)
    have hA_deg : ∀ X ∈ A, {Y ∈ B | ArePolarOrthogonal Q X Y}.ncard = dA := fun X hX ↦ by
      let S := (pointPolarHyperplane Q X : Set (ℙ F V)) ∩ projectiveQuadric Q
      let T := (H ⊓ pointPolarHyperplane Q X : Set (ℙ F V)) ∩ projectiveQuadric Q
      have hTS : T ⊆ S := fun y hy ↦ ⟨hy.1.2, hy.2⟩
      have hset : {Y ∈ B | ArePolarOrthogonal Q X Y} = S \ T := by
        ext Y; simp only [Set.mem_ofPred_eq, B, S, T, Set.mem_sdiff, Set.mem_inter_iff,
          SetLike.mem_coe, mem_pointPolarHyperplane_iff]
        tauto
      have hS_card := ncard_pointPolarHyperplane_inter_projectiveQuadric hQ (by omega) hX.2
      have hT_card := hC hX.2 hX.1
      rw [hset, Set.ncard_sdiff hTS (Set.toFinite _), hS_card, hT_card]
      rfl
    have hB_deg : ∀ Y ∈ B, {X ∈ A | ArePolarOrthogonal Q X Y}.ncard = dB := fun Y hY ↦ by
      have hset : {X ∈ A | ArePolarOrthogonal Q X Y} =
          (H ⊓ pointPolarHyperplane Q Y : Set (ℙ F V)) ∩ projectiveQuadric Q := by
        ext X; simp only [Set.mem_ofPred_eq, A, Set.mem_inter_iff, SetLike.mem_coe,
          mem_pointPolarHyperplane_iff, arePolarOrthogonal_comm]
        tauto
      rw [hset]
      exact ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_notMem hQ (by omega) hH
        hY.1 hY.2
    have hdc := double_count_ncard A B (ArePolarOrthogonal Q) hA_deg hB_deg
    have hB_eq : B.ncard = ellipticQuadricCard q (m + 2) - A.ncard := by omega
    rw [hB_eq, Nat.sub_mul] at hdc
    have hAB_le : A.ncard * dB ≤ ellipticQuadricCard q (m + 2) * dB :=
      Nat.mul_le_mul_right dB (by omega)
    have hsum : A.ncard * (dA + dB) = ellipticQuadricCard q (m + 2) * dB := by
      rw [mul_add]; omega
    have hstep1 := congrArg ((q - 1) * ·) hsum
    have hmul_lhs : (q - 1) * (A.ncard * (dA + dB)) =
        A.ncard * ((q ^ (m + 3) + 1) * (q ^ (m + 1) - 1)) := by
      rw [mul_left_comm]
      congr 1
      dsimp only [dA, dB]
      have h1 : 1 ≤ q := by omega
      have h2 : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ _ h1
      have h3 : 1 ≤ q ^ (2 * (m + 2) - 1) := Nat.one_le_pow _ _ h1
      have hd1 : (q - 1) * ((1 + q * ellipticQuadricCard q (m + 1)) -
          (q ^ (2 * (m + 2) - 1) - 1) / (q - 1)) =
          (q - 1) + q * ((q - 1) * ellipticQuadricCard q (m + 1)) -
            (q ^ (2 * (m + 2) - 1) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_add, mul_one, ← mul_assoc,
          mul_comm (q - 1) q, mul_assoc, sub_one_mul_pow_sub_one_div]
      rw [mul_add, hd1, sub_one_mul_ellipticQuadricCard q (m + 1)]
      rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
      have hp_eq : q ^ (2 * m + 3) = q ^ (m + 1) * q ^ (m + 2) := by
        rw [← pow_add, show m + 1 + (m + 2) = 2 * m + 3 by omega]
      have hBA : q ^ (m + 2) = q * q ^ (m + 1) := by ring
      have h4 : 1 ≤ q ^ (m + 2) := Nat.one_le_pow _ _ h1
      have hle_z : q ^ (2 * m + 3) - 1 ≤
          (q - 1) + q * ((q ^ (m + 1) - 1) * (q ^ (m + 2) + 1)) := by
        have hq_ge : (2 : ℤ) ≤ q := by exact_mod_cast hq
        have hpow_ge : (1 : ℤ) ≤ q ^ (m + 1) := by exact_mod_cast h2
        rw [hp_eq, hBA]
        zify [h1, h2, Nat.one_le_pow (m + 1) q h1,
          show 1 ≤ q ^ (m + 1) * (q * q ^ (m + 1)) from
            Nat.mul_pos h2 (Nat.mul_pos (by omega) h2),
          show 1 ≤ q * q ^ (m + 1) from Nat.mul_pos (by omega) h2]
        nlinarith [mul_nonneg
          (mul_nonneg (sub_nonneg.mpr (by linarith : (1 : ℤ) ≤ q)) (by linarith : (0 : ℤ) ≤ q))
          (mul_nonneg (by linarith : (0 : ℤ) ≤ q ^ (m + 1)) (sub_nonneg.mpr hpow_ge))]
      have hm3 : q ^ (m + 3) = q * q ^ (m + 2) := by ring
      have hm12 : m + 1 + 1 = m + 2 := by omega
      rw [hp_eq, hm3, hm12]
      have h1le : 1 ≤ q ^ (m + 1) * q ^ (m + 2) := Nat.mul_pos h2 h4
      have hcast := Nat.cast_sub (R := ℤ) (hp_eq ▸ hle_z)
      zify [h1, h2, h4, h1le]
      rw [hcast]
      zify [h1, h2, h4, h1le]
      ring
    have hmul_rhs : (q - 1) * (ellipticQuadricCard q (m + 2) * dB) =
        ((q ^ (2 * (m + 2)) - 1) / (q - 1)) * ((q ^ (m + 3) + 1) * (q ^ (m + 1) - 1)) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
      have hL : (q - 1) * ((q - 1) * (ellipticQuadricCard q (m + 2) * dB)) =
          ((q - 1) * ellipticQuadricCard q (m + 2)) * ((q - 1) * dB) := by ring
      have hR : (q - 1) * (((q ^ (2 * (m + 2)) - 1) / (q - 1)) *
          ((q ^ (m + 3) + 1) * (q ^ (m + 1) - 1))) =
          ((q - 1) * ((q ^ (2 * (m + 2)) - 1) / (q - 1))) *
            ((q ^ (m + 3) + 1) * (q ^ (m + 1) - 1)) := by ring
      rw [hL, hR, sub_one_mul_ellipticQuadricCard q (m + 2),
        sub_one_mul_ellipticQuadricCard q (m + 1), sub_one_mul_pow_sub_one_div]
      have h1 : 1 ≤ q := by omega
      have h2 : 1 ≤ q ^ (m + 2) := Nat.one_le_pow _ _ h1
      have hp2 : q ^ (2 * (m + 2)) = (q ^ (m + 2)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hm3 : q ^ (m + 3) = q * q ^ (m + 2) := by ring
      have hm12 : m + 1 + 1 = m + 2 := by omega
      rw [hm12, hp2, hm3]
      zify [h1, Nat.one_le_pow (m + 1) q h1, h2, Nat.one_le_pow 2 (q ^ (m + 2)) h2]
      ring
    rw [hmul_lhs, hmul_rhs] at hstep1
    have hpos : 0 < (q ^ (m + 3) + 1) * (q ^ (m + 1) - 1) := by
      have hq1 : 2 ≤ q ^ (m + 1) := le_trans hq (Nat.le_self_pow (Nat.succ_ne_zero m) q)
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    exact Nat.eq_of_mul_eq_mul_right hpos hstep1

/-- **Non-tangent hyperplane intersection count**: for `1 ≤ r` and `IsNonTangentHyperplane Q H`,
`((H : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = (q ^ (2 * r) - 1) / (q - 1)`. -/
theorem ncard_nonTangentHyperplane_inter_projectiveQuadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H) :
    ((H : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (Nat.card F ^ (2 * r) - 1) / (Nat.card F - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact (ncard_nonTangent_aux m hQ hH).1

/-- **Non-tangent hyperplane intersection with tangent hyperplane at an internal point**: for
`1 ≤ r`, `IsNonTangentHyperplane Q H`, and `P₂ ∈ H ∩ projectiveQuadric Q`,
`((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard` equals
`(q ^ (2 * r - 1) - 1) / (q - 1)`. -/
theorem ncard_nonTangentHyperplane_inf_pointPolarHyperplane_inter_of_mem
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {H : Projectivization.Subspace F V} (hH : IsNonTangentHyperplane Q H)
    {P₂ : ℙ F V} (hP₂Q : P₂ ∈ projectiveQuadric Q) (hP₂H : P₂ ∈ H) :
    ((H ⊓ pointPolarHyperplane Q P₂ : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      (Nat.card F ^ (2 * r - 1) - 1) / (Nat.card F - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact (ncard_nonTangent_aux m hQ hH).2 hP₂Q hP₂H

private theorem ncard_generators_aux (r : ℕ) :
    ∀ {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
      {Q : QuadraticForm F V}, IsEllipticQuadricForm r Q →
        {G : Projectivization.Subspace F V | IsQuadricGenerator Q G}.ncard =
          ellipticGeneratorCard (Nat.card F) r ∧
        (1 ≤ r → ∀ {P₀ : ℙ F V}, P₀ ∈ projectiveQuadric Q →
          {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G}.ncard =
            ellipticGeneratorCard (Nat.card F) (r - 1)) := by
  induction r with
  | zero =>
    intro F V _ _ _ _ Q hQ
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
    have hset : {G : Projectivization.Subspace F V | IsQuadricGenerator Q G} = {⊥} := by
      ext G
      rw [Set.mem_ofPred_eq, isQuadricGenerator_iff_subset_and_finrank hQ, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hdim⟩ ↦ Subspace.submodule.injective (by
        rw [Subspace.submodule.map_bot]; exact Submodule.finrank_eq_zero.mp hdim),
        fun h ↦ by subst h; simp⟩
    exact ⟨by rw [hset, Set.ncard_singleton, ellipticGeneratorCard_zero], fun h ↦ by omega⟩
  | succ r ih =>
    intro F V _ _ _ _ Q hQ
    have : FiniteDimensional F V := hQ.finiteDimensional
    have : Finite V := Module.finite_of_finite F
    have : Finite (ℙ F V) := Quotient.finite _
    have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hthrough : ∀ {P₀ : ℙ F V}, P₀ ∈ projectiveQuadric Q →
        {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G}.ncard =
          ellipticGeneratorCard (Nat.card F) r := fun {P₀} hP₀ ↦ by
      have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (Nat.succ_pos r) hP₀
      rw [Nat.add_sub_cancel] at hQ'
      have hcard_eq :
          Nat.card {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G} =
            Nat.card {G' : Projectivization.Subspace F (TangentQuotient Q P₀) |
              IsQuadricGenerator (quotientQuadricForm Q P₀ hP₀) G'} :=
        Nat.card_congr (quotientGeneratorEquiv hQ hP₀)
      rw [← Nat.card_coe_set_eq, hcard_eq, Nat.card_coe_set_eq]
      exact (ih hQ').1
    refine ⟨?_, fun _ P₀ hP₀ ↦ by simpa using hthrough hP₀⟩
    let q := Nat.card F
    let A : Set (Projectivization.Subspace F V) :=
      {G : Projectivization.Subspace F V | IsQuadricGenerator Q G}
    let B : Set (ℙ F V) := projectiveQuadric Q
    let dA : ℕ := (q ^ (r + 1) - 1) / (q - 1)
    let dB : ℕ := ellipticGeneratorCard q r
    have hA_deg : ∀ G ∈ A, {P ∈ B | P ∈ G}.ncard = dA := fun G hG ↦ by
      have hG' := (isQuadricGenerator_iff_subset_and_finrank hQ).mp hG
      have hset : {P ∈ B | P ∈ G} = (G : Set (ℙ F V)) := by
        ext P; simp only [Set.mem_ofPred_eq, B, SetLike.mem_coe]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG'.1 h, h⟩⟩
      have hfin : Module.Finite F G.submodule := inferInstance
      rw [hset, ← Nat.card_coe_set_eq, Subspace.card_eq_pow_finrank_sub_one_div, hG'.2]
    have hB_deg : ∀ P ∈ B, {G ∈ A | P ∈ G}.ncard = dB := fun P hP ↦ hthrough hP
    have hdc := double_count_ncard A B (fun G P ↦ P ∈ G) hA_deg hB_deg
    rw [ncard_projectiveQuadric hQ] at hdc
    have hsplit : ellipticQuadricCard q (r + 1) = dA * (q ^ (r + 2) + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
      rw [sub_one_mul_ellipticQuadricCard q (r + 1), ← mul_assoc,
        sub_one_mul_pow_sub_one_div]
    rw [hsplit, mul_assoc, mul_comm (q ^ (r + 2) + 1) dB, ← mul_assoc, mul_comm dA dB,
      mul_assoc dB dA _, mul_comm dA _, ← mul_assoc] at hdc
    have hdA_pos : 0 < dA := by
      apply Nat.div_pos
      · have hpow : q ≤ q ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) q; omega
      · omega
    have heq := Nat.eq_of_mul_eq_mul_right hdA_pos hdc
    rw [heq, ellipticGeneratorCard_succ]

/-- **Total number of generators of $Q^-(2r+1, q)$**: for any rank `r : ℕ`,
`{G : Subspace F V | IsQuadricGenerator Q G}.ncard = ellipticGeneratorCard q r`. -/
theorem ncard_isQuadricGenerator {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    {G : Projectivization.Subspace F V | IsQuadricGenerator Q G}.ncard =
      ellipticGeneratorCard (Nat.card F) r :=
  (ncard_generators_aux r hQ).1

/-- **Generators through a point**: for `1 ≤ r` and `P₀ ∈ projectiveQuadric Q`,
`{G : Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G}.ncard = ellipticGeneratorCard q (r - 1)`. -/
theorem ncard_isQuadricGenerator_through_point
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ P₀ ∈ G}.ncard =
      ellipticGeneratorCard (Nat.card F) (r - 1) :=
  (ncard_generators_aux r hQ).2 hr hP₀

/-- **Generators containing a line**: for `2 ≤ r`, `P₀ ∈ projectiveQuadric Q`, and
`ℓ ∈ quadricLinesThrough Q P₀`,
`{G : Subspace F V | IsQuadricGenerator Q G ∧ ℓ ≤ G}.ncard = ellipticGeneratorCard q (r - 2)`. -/
theorem ncard_isQuadricGenerator_through_line
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    {ℓ : Projectivization.Subspace F V} (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
    {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ ℓ ≤ G}.ncard =
      ellipticGeneratorCard (Nat.card F) (r - 2) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show r' + 2 - 2 = r' by omega]
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by omega) hP₀
  rw [show r' + 2 - 1 = r' + 1 by omega] at hQ'
  let x : ℙ F (TangentQuotient Q P₀) := (quadricLinesThroughEquiv hP₀ ⟨ℓ, hℓ⟩).1
  have hxQ : x ∈ projectiveQuadric (quotientQuadricForm Q P₀ hP₀) :=
    (quadricLinesThroughEquiv hP₀ ⟨ℓ, hℓ⟩).2
  set Q₀ := polarSubmodule Q P₀.submodule
  have hℓ' := mem_quadricLinesThrough_iff.mp hℓ
  let φ : {G : Projectivization.Subspace F V // IsQuadricGenerator Q G ∧ ℓ ≤ G} ≃
      {G' : Projectivization.Subspace F (TangentQuotient Q P₀) //
        IsQuadricGenerator (quotientQuadricForm Q P₀ hP₀) G' ∧ x ∈ G'} :=
    { toFun := fun ⟨G, hG, hℓG⟩ ↦ by
        let G' := quotientGeneratorEquiv hQ hP₀ ⟨G, hG, hℓG hℓ'.2.1⟩
        refine ⟨G'.1, G'.2, ?_⟩
        change x ∈ (G'.1 : Set _)
        rw [← Set.singleton_subset_iff, ← Subspace.span_le_subspace_iff,
          ← Subspace.submodule.map_rel_iff, Subspace.submodule_span_singleton,
          submodule_quadricLinesThroughEquiv_apply, submodule_quotientGeneratorEquiv_apply]
        exact Submodule.map_mono (Submodule.comap_mono (Subspace.submodule.monotone hℓG))
      invFun := fun ⟨G', hG', hxG'⟩ ↦ by
        let G := (quotientGeneratorEquiv hQ hP₀).symm ⟨G', hG'⟩
        refine ⟨G.1, G.2.1, ?_⟩
        rw [← Subspace.submodule.map_rel_iff]
        have hℓQ₀ : ℓ.submodule ≤ Q₀ :=
          (Subspace.submodule.monotone
            (quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ)).trans_eq
            (submodule_pointPolarHyperplane Q P₀)
        have hx_le : x.submodule ≤ G'.submodule := submodule_le_of_mem hxG'
        rw [submodule_quadricLinesThroughEquiv_apply, Submodule.map_le_iff_le_comap] at hx_le
        rw [submodule_quotientGeneratorEquiv_symm_apply,
          ← (Submodule.map_comap_subtype Q₀ ℓ.submodule).trans (inf_eq_right.mpr hℓQ₀)]
        exact Submodule.map_mono hx_le
      left_inv := fun ⟨G, hG, hℓG⟩ ↦ Subtype.ext <| by
        simp
      right_inv := fun ⟨G', hG', hxG'⟩ ↦ Subtype.ext <| by
        simp }
  have hcard_eq : Nat.card {G : Projectivization.Subspace F V | IsQuadricGenerator Q G ∧ ℓ ≤ G} =
      Nat.card {G' : Projectivization.Subspace F (TangentQuotient Q P₀) |
        IsQuadricGenerator (quotientQuadricForm Q P₀ hP₀) G' ∧ x ∈ G'} :=
    Nat.card_congr φ
  rw [← Nat.card_coe_set_eq, hcard_eq, Nat.card_coe_set_eq]
  simpa using ncard_isQuadricGenerator_through_point hQ' (by omega) hxQ

end FiniteFieldCounting

end Papers.arxiv_2111_07350
