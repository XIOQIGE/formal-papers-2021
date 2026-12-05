module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, Michael E. Zieve, "Shared
   values of meromorphic functions on a compact Riemann surface", arXiv:2103.07917 (v1),
   https://arxiv.org/abs/2103.07917, DOI: https://doi.org/10.1080/17476933.2021.1882439.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07917.MoebiusZeroBound
public import Papers.arxiv_2103_07917.RiemannHurwitzGenus

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2103_07917.PoleDegree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

/-!
# Shared-Value Bounds for Meromorphic Functions on a Compact Riemann Surface

This module formalizes the shared-value degree-genus bounds of Zhiguo Ding and Michael E. Zieve:

1. **Finite-subset Riemann--Hurwitz bounds**: finite-target preimage bounds and the quantitative
   upper bound on `|T|` for any finite `T ⊆ sharedValues p q`, yielding finiteness of
   `sharedValues p q`.
2. **Main shared-value bound**: for distinct nonconstant meromorphic functions `p` and `q` on a
   compact connected Hausdorff Riemann surface `X` of genus `g`,
   `((sharedValues p q).ncard - 2) * max (deg p) (deg q) ≤ 2 * g - 2 + deg p + deg q`.
3. **Weakened shared-value bound**:
   `((sharedValues p q).ncard - 4) * max (deg p) (deg q) ≤ 2 * g - 2`.
4. **Algebraic obstruction for Ballico's inequality system**: showing that combining the
   finite-target Riemann--Hurwitz inequalities for `p` and `q`, Ballico's lower-bound inequality,
   and the difference-degree bound alone cannot yield any upper bound on `|T|` depending only on
   `g`, `deg p`, and `deg q`.
5. **Non-vacuity and sharpness witnesses**: concrete realizations on `OnePoint ℂ` (genus `0`) with
   equal degrees (`p = coordinate`, `q = -coordinate`, attaining equality in the main bound) and
   distinct degrees (`p = coordinate`, `q = coordinate ^ 2`).

## Main declarations

- `Papers.arxiv_2103_07917.preimage_eq_of_subset_sharedValues`: `T ⊆ sharedValues p q` implies
  `⇑p ⁻¹' T = ⇑q ⁻¹' T`.
- `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero`: finite-target
  Riemann--Hurwitz lower bound for nonconstant `MeromorphicFunction X`.
- `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_sub_ncard_preimage_le`: combined
  finite-target Riemann--Hurwitz lower bound with `max (deg p) (deg q)`.
- `Papers.arxiv_2103_07917.ncard_preimage_le_degree_add`: `(⇑p ⁻¹' T).ncard ≤ deg p + deg q`.
- `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_le_of_finite_subset`: finite-subset
  shared-value bound before passing to `sharedValues p q`.
- `Papers.arxiv_2103_07917.ncard_le_two_add_div_of_finite_subset`: rational upper bound
  `|T| ≤ 2 + (2g - 2 + deg p + deg q) / max (deg p) (deg q)`.
- `Papers.arxiv_2103_07917.sharedValues_finite`: `(sharedValues p q).Finite`.
- `Papers.arxiv_2103_07917.sharedValues_ncard_sub_two_mul_max_degree_le`: main shared-value
  degree-genus bound.
- `Papers.arxiv_2103_07917.sharedValues_ncard_sub_four_mul_max_degree_le`: weakened
  shared-value bound.
- `Papers.arxiv_2103_07917.no_upper_bound_from_ballico_inequalities`: algebraic obstruction
  for Ballico's inequality system.
- `Papers.arxiv_2103_07917.exists_sharedValues_witness_equal_degree` and
  `Papers.arxiv_2103_07917.exists_sharedValues_witness_distinct_degrees`: non-vacuity and
  sharpness witnesses on `OnePoint ℂ`.

## Source correspondence

- `main.tex` (`arXiv:2103.07917v1`):
  - Section 1 (Theorem 1.2, (1.3), lines 113–118):
    `Papers.arxiv_2103_07917.sharedValues_ncard_sub_two_mul_max_degree_le`.
  - Section 1 (Corollary 1.4, (1.5), lines 122–127):
    `Papers.arxiv_2103_07917.sharedValues_ncard_sub_four_mul_max_degree_le`.
  - Section 2 ((2.2), (2.3), (2.4), (2.5), (2.6), lines 148–198):
    `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero`,
    `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_sub_ncard_preimage_le`,
    `Papers.arxiv_2103_07917.ncard_preimage_le_degree_add`,
    `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_le_of_finite_subset`,
    `Papers.arxiv_2103_07917.ncard_le_two_add_div_of_finite_subset`,
    `Papers.arxiv_2103_07917.sharedValues_finite`.
  - Section 3 ((3.1), lines 203–215):
    `Papers.arxiv_2103_07917.no_upper_bound_from_ballico_inequalities`.
-/

public section

noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2103_07917

open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

section PreimageSharing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- If `T ⊆ sharedValues p q`, then `p` and `q` have identical preimages of `T`. -/
theorem preimage_eq_of_subset_sharedValues {p q : MeromorphicFunction X}
    {T : Set (OnePoint ℂ)} (hT : T ⊆ sharedValues p q) :
    ⇑p ⁻¹' T = ⇑q ⁻¹' T := by
  ext x
  constructor
  · intro hx
    have hsha : ⇑p ⁻¹' {p x} = ⇑q ⁻¹' {p x} := (mem_sharedValues).1 (hT hx)
    have hmem : x ∈ ⇑p ⁻¹' {p x} := rfl
    rw [hsha] at hmem
    have hxq : q x = p x := hmem
    change q x ∈ T
    rwa [hxq]
  · intro hx
    have hsha : ⇑p ⁻¹' {q x} = ⇑q ⁻¹' {q x} := (mem_sharedValues).1 (hT hx)
    have hmem : x ∈ ⇑q ⁻¹' {q x} := rfl
    rw [← hsha] at hmem
    have hxp : p x = q x := hmem
    change p x ∈ T
    rwa [hxp]

end PreimageSharing

section DifferencePreimageBound

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

private theorem degree_pos_of_nonconstant (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) : 0 < degree ⇑f := by
  let φ : FiniteHolomorphicMap X (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
  have hcoe : (⇑φ : X → OnePoint ℂ) = ⇑f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  rw [← hcoe]
  exact degree_pos φ

/-- For distinct nonconstant meromorphic functions `p` and `q` and any finite
`T ⊆ sharedValues p q`, Möbius reduction off `∞` gives `|p⁻¹(T)| ≤ deg p + deg q`. -/
theorem ncard_preimage_le_degree_add {p q : MeromorphicFunction X} (hpq : p ≠ q)
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂)
    {T : Set (OnePoint ℂ)} (hT : T.Finite) (hsub : T ⊆ sharedValues p q) :
    (⇑p ⁻¹' T).ncard ≤ degree ⇑p + degree ⇑q := by
  obtain ⟨μ, hinf⟩ := exists_psl_infty_notMem_image T hT
  let p' := pslSmulMero μ p hp
  let q' := pslSmulMero μ q hq
  let T' : Set (OnePoint ℂ) := (fun y ↦ μ • y) '' T
  have hpq' : p' ≠ q' := pslSmulMero_ne hpq μ hp hq
  have hsub' : T' ⊆ sharedValues p' q' := by
    rintro _ ⟨α, hα, rfl⟩
    exact smul_mem_sharedValues_pslSmulMero μ hp hq (hsub hα)
  have h1 : (⇑p' ⁻¹' T').ncard ≤ degree ⇑(p' - q') :=
    ncard_preimage_le_degree_sub hpq' hinf hsub'
  have h2 : degree ⇑(p' - q') ≤ degree ⇑p' + degree ⇑q' := degree_sub_le p' q'
  have hpre_card : (⇑p' ⁻¹' T').ncard = (⇑p ⁻¹' T).ncard :=
    congrArg Set.ncard (preimage_image_pslSmulMero μ p hp T)
  have hdp : degree ⇑p' = degree ⇑p := degree_pslSmulMero μ p hp
  have hdq : degree ⇑q' = degree ⇑q := degree_pslSmulMero μ q hq
  omega

end DifferencePreimageBound

section FiniteSubsetBounds

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Finite-target Riemann--Hurwitz lower bound for a nonconstant meromorphic function `f`:
`(|T| - 2) * deg f - |f⁻¹(T)| ≤ 2g - 2`. -/
theorem ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) {T : Set (OnePoint ℂ)} (hT : T.Finite) :
    ((T.ncard : ℤ) - 2) * (degree ⇑f : ℤ) - ((⇑f ⁻¹' T).ncard : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  let φ : FiniteHolomorphicMap X (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
  have hcoe : (⇑φ : X → OnePoint ℂ) = ⇑f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hrh := ncard_sub_two_mul_degree_sub_ncard_preimage_le φ hT
  simpa only [hcoe] using hrh

/-- Combined finite-target Riemann--Hurwitz lower bound for two nonconstant meromorphic functions
sharing a finite target set `T ⊆ sharedValues p q`:
`(|T| - 2) * max (deg p) (deg q) - |p⁻¹(T)| ≤ 2g - 2`. -/
theorem ncard_sub_two_mul_max_degree_sub_ncard_preimage_le {p q : MeromorphicFunction X}
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂)
    {T : Set (OnePoint ℂ)} (hT : T.Finite) (hsub : T ⊆ sharedValues p q) :
    ((T.ncard : ℤ) - 2) * (max (degree ⇑p) (degree ⇑q) : ℤ) - ((⇑p ⁻¹' T).ncard : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  rcases le_total (degree ⇑p) (degree ⇑q) with hpq | hqp
  · rw [max_eq_right (Nat.cast_le.2 hpq), preimage_eq_of_subset_sharedValues hsub]
    exact ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero q hq hT
  · rw [max_eq_left (Nat.cast_le.2 hqp)]
    exact ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero p hp hT

/-- Finite-subset shared-value inequality before passing to `sharedValues p q`:
`(|T| - 2) * max (deg p) (deg q) ≤ 2g - 2 + deg p + deg q`. -/
theorem ncard_sub_two_mul_max_degree_le_of_finite_subset {p q : MeromorphicFunction X}
    (hpq : p ≠ q) (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂)
    {T : Set (OnePoint ℂ)} (hT : T.Finite) (hsub : T ⊆ sharedValues p q) :
    ((T.ncard : ℤ) - 2) * (max (degree ⇑p) (degree ⇑q) : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 + (degree ⇑p : ℤ) + (degree ⇑q : ℤ) := by
  have hrh := ncard_sub_two_mul_max_degree_sub_ncard_preimage_le hp hq hT hsub
  have hpre := ncard_preimage_le_degree_add hpq hp hq hT hsub
  omega

/-- Quantitative upper bound on the cardinality of any finite subset `T ⊆ sharedValues p q`:
`|T| ≤ 2 + (2g - 2 + deg p + deg q) / max (deg p) (deg q)`. -/
theorem ncard_le_two_add_div_of_finite_subset {p q : MeromorphicFunction X}
    (hpq : p ≠ q) (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂)
    {T : Set (OnePoint ℂ)} (hT : T.Finite) (hsub : T ⊆ sharedValues p q) :
    (T.ncard : ℚ) ≤
      2 + (2 * (TauCeti.surfaceGenus X : ℚ) - 2 + (degree ⇑p : ℚ) + (degree ⇑q : ℚ)) /
        (max (degree ⇑p) (degree ⇑q) : ℚ) := by
  have hZ := ncard_sub_two_mul_max_degree_le_of_finite_subset hpq hp hq hT hsub
  have hQ : (((T.ncard : ℚ) - 2) * max (degree ⇑p : ℚ) (degree ⇑q : ℚ)) ≤
      2 * (TauCeti.surfaceGenus X : ℚ) - 2 + (degree ⇑p : ℚ) + (degree ⇑q : ℚ) := by
    exact_mod_cast hZ
  have hposQ : (0 : ℚ) < max (degree ⇑p : ℚ) (degree ⇑q : ℚ) :=
    lt_max_of_lt_left (Nat.cast_pos.2 (degree_pos_of_nonconstant p hp))
  rw [← sub_le_iff_le_add', le_div_iff₀ hposQ]
  linarith

/-- The shared-value set `sharedValues p q` of distinct nonconstant meromorphic functions `p`
and `q` on a compact connected Hausdorff Riemann surface `X` is finite. -/
theorem sharedValues_finite {p q : MeromorphicFunction X} (hpq : p ≠ q)
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂) :
    (sharedValues p q).Finite := by
  by_contra hinf
  have hposN : 0 < max (degree ⇑p) (degree ⇑q) :=
    lt_of_lt_of_le (degree_pos_of_nonconstant p hp) (le_max_left _ _)
  let B : ℕ := 2 + Int.toNat (2 * (TauCeti.surfaceGenus X : ℤ) - 2 + degree ⇑p + degree ⇑q)
  obtain ⟨T, hTsub, hTfin, hTcard⟩ :=
    (Set.not_finite.1 hinf).exists_subset_ncard_eq (B + 1)
  have hZ := ncard_sub_two_mul_max_degree_le_of_finite_subset hpq hp hq hTfin hTsub
  have hmul : ((T.ncard : ℤ) - 2) * 1 ≤
      ((T.ncard : ℤ) - 2) * (max (degree ⇑p) (degree ⇑q) : ℤ) := by
    refine mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

end FiniteSubsetBounds

section MainResults

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- **Shared-value degree-genus bound**: for distinct nonconstant meromorphic functions `p` and `q`
on a compact connected Hausdorff Riemann surface `X`,
`(|sharedValues p q| - 2) * max (deg p) (deg q) ≤ 2 * surfaceGenus X - 2 + deg p + deg q`. -/
theorem sharedValues_ncard_sub_two_mul_max_degree_le {p q : MeromorphicFunction X} (hpq : p ≠ q)
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂) :
    (((sharedValues p q).ncard : ℤ) - 2) * (max (degree ⇑p) (degree ⇑q) : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 + (degree ⇑p : ℤ) + (degree ⇑q : ℤ) :=
  ncard_sub_two_mul_max_degree_le_of_finite_subset hpq hp hq
    (sharedValues_finite hpq hp hq) Subset.rfl

/-- **Weakened shared-value bound**: for distinct nonconstant meromorphic functions `p` and `q`
on a compact connected Hausdorff Riemann surface `X`,
`(|sharedValues p q| - 4) * max (deg p) (deg q) ≤ 2 * surfaceGenus X - 2`. -/
theorem sharedValues_ncard_sub_four_mul_max_degree_le {p q : MeromorphicFunction X} (hpq : p ≠ q)
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂) :
    (((sharedValues p q).ncard : ℤ) - 4) * (max (degree ⇑p) (degree ⇑q) : ℤ) ≤
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  have hmain := sharedValues_ncard_sub_two_mul_max_degree_le hpq hp hq
  have hle : (degree ⇑p : ℤ) + (degree ⇑q : ℤ) ≤ 2 * (max (degree ⇑p) (degree ⇑q) : ℤ) := by
    omega
  linarith

end MainResults

section BallicoGap

/-- Algebraic obstruction for Ballico's shared-value inequality system: for any natural numbers
`g`, `dp > 0`, `dq > 0`, `ddiff` (in particular any `ddiff ≤ dp + dq`), and any proposed bound
`B : ℕ`, there exist natural numbers `t > B` and `m` satisfying the finite-target Riemann--Hurwitz
inequalities for `p` and `q` together with `-2 * ddiff + (ddiff - m) ≤ 2 * g - 2`, while
violating `(t - 4) * (dp + dq) ≤ 2 * g - 2`. -/
theorem no_upper_bound_from_ballico_inequalities (g dp dq ddiff B : ℕ)
    (hdp : 0 < dp) (hdq : 0 < dq) :
    ∃ t m : ℕ, B < t ∧
      ((t : ℤ) - 2) * (dp : ℤ) - (m : ℤ) ≤ 2 * (g : ℤ) - 2 ∧
      ((t : ℤ) - 2) * (dq : ℤ) - (m : ℤ) ≤ 2 * (g : ℤ) - 2 ∧
      -2 * (ddiff : ℤ) + ((ddiff : ℤ) - (m : ℤ)) ≤ 2 * (g : ℤ) - 2 ∧
      2 * (g : ℤ) - 2 < ((t : ℤ) - 4) * ((dp : ℤ) + (dq : ℤ)) := by
  let t : ℕ := max (B + 1) (2 * g + 5)
  let m : ℕ := t * max dp dq
  refine ⟨t, m, by omega, ?_, ?_, ?_, ?_⟩
  · have hmul : ((t : ℤ) - 2) * (dp : ℤ) ≤ ((t : ℤ) - 2) * (max dp dq : ℤ) := by
      refine mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hprod : (t : ℤ) * (max dp dq : ℤ) = (m : ℤ) := by push_cast [m]; ring
    have hmle : 1 ≤ (max dp dq : ℤ) := by omega
    nlinarith
  · have hmul : ((t : ℤ) - 2) * (dq : ℤ) ≤ ((t : ℤ) - 2) * (max dp dq : ℤ) := by
      refine mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hprod : (t : ℤ) * (max dp dq : ℤ) = (m : ℤ) := by push_cast [m]; ring
    have hmle : 1 ≤ (max dp dq : ℤ) := by omega
    nlinarith
  · have hprod : (t : ℤ) * (max dp dq : ℤ) = (m : ℤ) := by push_cast [m]; ring
    have hmle : (t : ℤ) ≤ (m : ℤ) := by
      have : 1 ≤ (max dp dq : ℤ) := by omega
      nlinarith
    omega
  · have hsum : (2 : ℤ) ≤ (dp : ℤ) + (dq : ℤ) := by omega
    have ht : (2 * (g : ℤ) + 5 : ℤ) ≤ (t : ℤ) := by omega
    nlinarith

end BallicoGap

section Witnesses

private theorem coe_neg_coordinate :
    ⇑(-coordinate : MeromorphicFunction (OnePoint ℂ)) =
      OnePoint.map (fun z : ℂ ↦ (-z : ℂ)) := by
  funext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [OnePoint.map_infty]
    by_contra hne
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hneg : (-(-coordinate : MeromorphicFunction (OnePoint ℂ))) ∞ =
        ((-a : ℂ) : OnePoint ℂ) :=
      neg_apply_of_eq_coe ha.symm
    rw [neg_neg, coordinate_apply] at hneg
    exact OnePoint.infty_ne_coe (-a) hneg
  | coe z =>
    simpa [OnePoint.map_some] using
      neg_apply_of_eq_coe (coordinate_apply (z : OnePoint ℂ))

private theorem coe_coordinate_sq :
    ⇑((coordinate : MeromorphicFunction (OnePoint ℂ)) ^ 2) =
      OnePoint.map (fun z : ℂ ↦ z ^ 2) := by
  funext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [OnePoint.map_infty]
    rw [← order_neg_iff, AddValuation.map_pow, order_coordinate_infty]
    change (2 : ℕ) • ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe]
    norm_num
  | coe z =>
    simpa [OnePoint.map_some] using
      pow_apply_of_eq_coe (coordinate_apply (z : OnePoint ℂ)) 2

/-- Non-vacuity and sharpness witness on `OnePoint ℂ` (genus `0`) with equal degrees:
`p = coordinate` and `q = -coordinate` are distinct nonconstant meromorphic functions of degree `1`
whose shared-value set is `{0, ∞}` of cardinality `2`, attaining equality in the main bound. -/
theorem exists_sharedValues_witness_equal_degree :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) 1 X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X) (p q : MeromorphicFunction X),
      p ≠ q ∧ (∃ x₁ x₂, p x₁ ≠ p x₂) ∧ (∃ x₁ x₂, q x₁ ≠ q x₂) ∧
        TauCeti.surfaceGenus X = 0 ∧ degree ⇑p = 1 ∧ degree ⇑q = 1 ∧
        sharedValues p q = {((0 : ℂ) : OnePoint ℂ), ∞} ∧
        (sharedValues p q).ncard = 2 ∧
        (((sharedValues p q).ncard : ℤ) - 2) * (max (degree ⇑p) (degree ⇑q) : ℤ) =
          2 * (TauCeti.surfaceGenus X : ℤ) - 2 + (degree ⇑p : ℤ) + (degree ⇑q : ℤ) := by
  let p : MeromorphicFunction (OnePoint ℂ) := coordinate
  let q : MeromorphicFunction (OnePoint ℂ) := -coordinate
  have hpq : p ≠ q := by
    intro h
    have h1 := DFunLike.congr_fun h ((1 : ℂ) : OnePoint ℂ)
    have hp1 : p ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := coordinate_apply _
    have hq1 : q ((1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) := by
      rw [coe_neg_coordinate, OnePoint.map_some]
    rw [hp1, hq1] at h1
    have hC : (1 : ℂ) = -1 := OnePoint.coe_injective h1
    norm_num at hC
  have hp : ∃ x₁ x₂, p x₁ ≠ p x₂ :=
    ⟨((0 : ℂ) : OnePoint ℂ), ∞, by simp [p, coordinate_apply]⟩
  have hq : ∃ x₁ x₂, q x₁ ≠ q x₂ :=
    ⟨((0 : ℂ) : OnePoint ℂ), ∞, by simp [q, coe_neg_coordinate]⟩
  have hdp : degree ⇑p = 1 := by
    have hmap : (⇑p : OnePoint ℂ → OnePoint ℂ) = OnePoint.map (fun z : ℂ ↦ z ^ 1) := by
      funext x
      induction x using OnePoint.rec with
      | infty => simp [p, coordinate_apply]
      | coe z => simp [p, coordinate_apply]
    rw [hmap]
    exact degree_onePointMap_pow (n := 1)
  have hdq : degree ⇑q = 1 := by
    have hq0 : q ≠ 0 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 ((1 : ℂ) : OnePoint ℂ)
      rw [coe_zero, coe_neg_coordinate, OnePoint.map_some] at h1
      have hc : (-1 : ℂ) = 0 := OnePoint.coe_injective h1
      norm_num at hc
    have hsupp : ∀ x : OnePoint ℂ, x ≠ ∞ → poleOrder q x = 0 := fun x hx ↦ by
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
      refine poleOrder_eq_zero_of_ne_infty ?_
      rw [coe_neg_coordinate, OnePoint.map_some]
      exact OnePoint.coe_ne_infty _
    have hinf : poleOrder q ∞ = 1 := by
      have hpo := coe_poleOrder_of_eq_infty hq0 (x := ∞) (by simp [q, coe_neg_coordinate])
      have hord : order (∞ : OnePoint ℂ) q = ((-1 : ℤ) : WithTop ℤ) := by
        change order (∞ : OnePoint ℂ) (-coordinate) = _
        rw [(order (∞ : OnePoint ℂ)).map_neg, order_coordinate_infty]
        rfl
      have hcoe : ((order (∞ : OnePoint ℂ) q).untop ((order (∞ : OnePoint ℂ)).ne_top_iff.2 hq0) :
          WithTop ℤ) = order (∞ : OnePoint ℂ) q := WithTop.coe_untop _ _
      have hneg1 : (order (∞ : OnePoint ℂ) q).untop ((order (∞ : OnePoint ℂ)).ne_top_iff.2 hq0) =
          -1 := WithTop.coe_injective (hcoe.trans hord)
      omega
    rw [degree_eq_finsum_poleOrder, finsum_eq_single _ ∞ hsupp, hinf]
  have hS : sharedValues p q = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    ext α
    rw [mem_sharedValues]
    induction α using OnePoint.rec with
    | infty =>
      refine iff_of_true ?_ (Or.inr rfl)
      ext x
      induction x using OnePoint.rec with
      | infty => simp [p, q, coordinate_apply, coe_neg_coordinate]
      | coe z => simp [p, q, coordinate_apply, coe_neg_coordinate]
    | coe a =>
      by_cases ha : a = 0
      · subst ha
        refine iff_of_true ?_ (Or.inl rfl)
        ext x
        induction x using OnePoint.rec with
        | infty => simp [p, q, coordinate_apply, coe_neg_coordinate]
        | coe z =>
          simp only [mem_preimage, mem_singleton_iff, p, q, coordinate_apply,
            coe_neg_coordinate, OnePoint.map_some]
          exact ⟨fun hz ↦ by simp [OnePoint.coe_injective hz],
            fun hz ↦ by have := OnePoint.coe_injective hz; simp_all⟩
      · refine iff_of_false ?_ ?_
        · intro heq
          have hmem : ((a : ℂ) : OnePoint ℂ) ∈ ⇑q ⁻¹' {(a : OnePoint ℂ)} := by
            rw [← heq]
            simp [p, coordinate_apply]
          simp only [mem_preimage, mem_singleton_iff, q, coe_neg_coordinate,
            OnePoint.map_some] at hmem
          have hc : -a = a := OnePoint.coe_injective hmem
          apply ha
          linear_combination -hc / 2
        · rintro (h | h)
          · exact ha (OnePoint.coe_injective h)
          · exact OnePoint.coe_ne_infty a h
  have hcard : (sharedValues p q).ncard = 2 := by
    rw [hS, Set.ncard_pair (OnePoint.coe_ne_infty 0)]
  refine ⟨OnePoint ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p, q, hpq, hp, hq, TauCeti.surfaceGenus_onePoint_complex, hdp, hdq, hS, hcard,
    ?_⟩
  rw [hcard, hdp, hdq, TauCeti.surfaceGenus_onePoint_complex]
  norm_num

/-- Non-vacuity witness on `OnePoint ℂ` (genus `0`) with distinct degrees: `p = coordinate`
(degree `1`) and `q = coordinate ^ 2` (degree `2`) share `{0, ∞}` of cardinality `2`. -/
theorem exists_sharedValues_witness_distinct_degrees :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) 1 X)
      (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X) (p q : MeromorphicFunction X),
      p ≠ q ∧ (∃ x₁ x₂, p x₁ ≠ p x₂) ∧ (∃ x₁ x₂, q x₁ ≠ q x₂) ∧
        TauCeti.surfaceGenus X = 0 ∧ degree ⇑p = 1 ∧ degree ⇑q = 2 ∧
        sharedValues p q = {((0 : ℂ) : OnePoint ℂ), ∞} ∧
        (sharedValues p q).ncard = 2 := by
  let p : MeromorphicFunction (OnePoint ℂ) := coordinate
  let q : MeromorphicFunction (OnePoint ℂ) := coordinate ^ 2
  have hpq : p ≠ q := by
    intro h
    have h2 := DFunLike.congr_fun h ((2 : ℂ) : OnePoint ℂ)
    have hp2 : p ((2 : ℂ) : OnePoint ℂ) = ((2 : ℂ) : OnePoint ℂ) := coordinate_apply _
    have hq2 : q ((2 : ℂ) : OnePoint ℂ) = ((4 : ℂ) : OnePoint ℂ) := by
      rw [coe_coordinate_sq, OnePoint.map_some]
      norm_num
    rw [hp2, hq2] at h2
    have hC : (2 : ℂ) = 4 := OnePoint.coe_injective h2
    norm_num at hC
  have hp : ∃ x₁ x₂, p x₁ ≠ p x₂ :=
    ⟨((0 : ℂ) : OnePoint ℂ), ∞, by simp [p, coordinate_apply]⟩
  have hq : ∃ x₁ x₂, q x₁ ≠ q x₂ :=
    ⟨((0 : ℂ) : OnePoint ℂ), ∞, by simp [q, coe_coordinate_sq]⟩
  have hdp : degree ⇑p = 1 := by
    have hmap : (⇑p : OnePoint ℂ → OnePoint ℂ) = OnePoint.map (fun z : ℂ ↦ z ^ 1) := by
      funext x
      induction x using OnePoint.rec with
      | infty => simp [p, coordinate_apply]
      | coe z => simp [p, coordinate_apply]
    rw [hmap]
    exact degree_onePointMap_pow (n := 1)
  have hdq : degree ⇑q = 2 := by
    rw [coe_coordinate_sq]
    exact degree_onePointMap_pow (n := 2)
  have hS : sharedValues p q = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    ext α
    rw [mem_sharedValues]
    induction α using OnePoint.rec with
    | infty =>
      refine iff_of_true ?_ (Or.inr rfl)
      ext x
      induction x using OnePoint.rec with
      | infty => simp [p, q, coordinate_apply, coe_coordinate_sq]
      | coe z => simp [p, q, coordinate_apply, coe_coordinate_sq]
    | coe a =>
      by_cases ha : a = 0
      · subst ha
        refine iff_of_true ?_ (Or.inl rfl)
        ext x
        induction x using OnePoint.rec with
        | infty => simp [p, q, coordinate_apply, coe_coordinate_sq]
        | coe z =>
          simp only [mem_preimage, mem_singleton_iff, p, q, coordinate_apply,
            coe_coordinate_sq, OnePoint.map_some]
          exact ⟨fun hz ↦ by simp [OnePoint.coe_injective hz],
            fun hz ↦ by
              have hsq : z ^ 2 = 0 := OnePoint.coe_injective hz
              simp [sq_eq_zero_iff.1 hsq]⟩
      · refine iff_of_false ?_ ?_
        · intro heq
          obtain ⟨w, hw⟩ := IsAlgClosed.isSquare a
          have hwsq : w ^ 2 = a := by rw [sq, ← hw]
          have hw_mem : ((w : ℂ) : OnePoint ℂ) ∈ ⇑q ⁻¹' {(a : OnePoint ℂ)} := by
            simp [q, coe_coordinate_sq, OnePoint.map_some, hwsq]
          have hmem_neg : ((-w : ℂ) : OnePoint ℂ) ∈ ⇑q ⁻¹' {(a : OnePoint ℂ)} := by
            simp [q, coe_coordinate_sq, OnePoint.map_some, hwsq]
          have hp_w : ((w : ℂ) : OnePoint ℂ) ∈ ⇑p ⁻¹' {(a : OnePoint ℂ)} := heq ▸ hw_mem
          have hp_neg : ((-w : ℂ) : OnePoint ℂ) ∈ ⇑p ⁻¹' {(a : OnePoint ℂ)} := heq ▸ hmem_neg
          simp only [mem_preimage, mem_singleton_iff, p, coordinate_apply] at hp_w hp_neg
          have h1 : w = a := OnePoint.coe_injective hp_w
          have h2 : -w = a := OnePoint.coe_injective hp_neg
          apply ha
          linear_combination -(h1 + h2) / 2
        · rintro (h | h)
          · exact ha (OnePoint.coe_injective h)
          · exact OnePoint.coe_ne_infty a h
  have hcard : (sharedValues p q).ncard = 2 := by
    rw [hS, Set.ncard_pair (OnePoint.coe_ne_infty 0)]
  exact ⟨OnePoint ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p, q, hpq, hp, hq, TauCeti.surfaceGenus_onePoint_complex, hdp, hdq, hS, hcard⟩

end Witnesses

end Papers.arxiv_2103_07917

end
