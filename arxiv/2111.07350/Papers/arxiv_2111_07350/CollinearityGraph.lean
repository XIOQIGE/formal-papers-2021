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

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2111_07350.MOvoid
public import Papers.arxiv_2111_07350.SpectralBound

/-!
# Collinearity Graph of $Q^-(2r+1, q)$: SRG Parameters, Spectrum, and $m$-Ovoid Characterization

This module constructs the collinearity graph `Papers.arxiv_2111_07350.ellipticCollinearityGraph`
on the point set `↥(projectiveQuadric Q)` of an elliptic quadric $Q^-(2r+1, q)$ and develops its
strongly regular parameters, connectedness, exact adjacency spectrum, Eisfeld / De Bruyn–Suzuki
bounds, and characterization of lower-bound equality via `IsMOvoid`:

1. **Collinearity graph**: `ellipticCollinearityGraph`, its adjacency characterization
   `ellipticCollinearityGraph_adj_iff_joinLine` via `joinLine`, and nonemptiness
   `nonempty_projectiveQuadric` for rank `1 ≤ r`.
2. **Strongly regular parameters and connectedness (`2 ≤ r`)**:
   `isRegularOfDegree_ellipticCollinearityGraph` (`k = q * k_{r-1}`),
   `ncard_commonNeighbors_of_not_adj` (`μ = k_{r-1}`),
   `ncard_commonNeighbors_of_adj` (`λ = q - 1 + q^2 * k_{r-2}`),
   `isSRGWith_ellipticCollinearityGraph`, and `connected_ellipticCollinearityGraph`.
3. **Exact adjacency spectrum (`2 ≤ r`)**:
   the quadratic matrix identity `adjMatrix_sub_mul_sub_eq_smul_allOnes` and the exact nontrivial
   eigenvalues `leastAdjEigenvalue_ellipticCollinearityGraph` (`-(q^r + 1)`) and
   `secondLargestAdjEigenvalue_ellipticCollinearityGraph` (`q^{r-1} - 1`).
4. **Eisfeld / De Bruyn–Suzuki bounds and `IsMOvoid` equality characterization (`2 ≤ r`)**:
   generator cliques `generatorFinset` attaining equality in the upper bound with `θ⁺`-eigenvector
   `adjMatrix_mulVec_generatorFinset_eq`, the simplified eigenvalue sandwich
   `ellipticCollinearityGraph_orderedAdjPairs_bounds`, and the equivalence
   `leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid` /
   `ellipticCollinearityGraph_lower_eq_iff_isMOvoid` showing that lower-bound equality
   characterizes `m`-ovoids over every finite field $\mathbb{F}_q$.
5. **Concrete witness on $Q^-(5, 2)$**:
   `collinearityGraph_witness_stdEllipticQuadricForm_zmod_two` on
   `stdEllipticQuadricForm (K := ZMod 2) 2 1 1`.

## Main declarations

- `Papers.arxiv_2111_07350.ellipticCollinearityGraph`, `ellipticCollinearityGraph_def`,
  `ellipticCollinearityGraph_adj`, `ellipticCollinearityGraph_adj_iff_joinLine`,
  `nonempty_projectiveQuadric`.
- `card_projectiveQuadric_eq`, `one_lt_card_projectiveQuadric`,
  `isRegularOfDegree_ellipticCollinearityGraph`, `ncard_commonNeighbors_of_not_adj`,
  `ncard_commonNeighbors_of_adj`, `isSRGWith_ellipticCollinearityGraph`,
  `connected_ellipticCollinearityGraph`.
- `adjMatrix_sub_mul_sub_eq_smul_allOnes`, `adjEigenvalues_eq_secondLargest_or_least_of_pos`,
  `leastAdjEigenvalue_ellipticCollinearityGraph`,
  `secondLargestAdjEigenvalue_ellipticCollinearityGraph`.
- `Papers.arxiv_2111_07350.generatorFinset`, `generatorFinset_def`, `mem_generatorFinset`,
  `generatorFinset_card`, `generatorFinset_nonempty`, `generatorFinset_ssubset_univ`,
  `orderedAdjPairs_generatorFinset`, `orderedAdjPairs_generatorFinset_eq_upper`,
  `adjMatrix_mulVec_generatorFinset_eq`, `ellipticCollinearityGraph_orderedAdjPairs_bounds`,
  `isMOvoid_of_leastAdjEigenvalue_mul_add_eq_orderedAdjPairs`,
  `leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_of_isMOvoid`,
  `leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid`,
  `ellipticCollinearityGraph_lower_eq_iff_isMOvoid`.
- `isEllipticQuadricForm_stdEllipticQuadricForm_two_zmod_two`,
  `collinearityGraph_witness_stdEllipticQuadricForm_zmod_two`.

## Source correspondence

- `text12.tex` (`\label{sect:intro}`, lines 10–25, `\eqref{eq:Y}`):
  - Collinearity graph $\Gamma(\mathcal{Q}^-(2r+1, q))$: `ellipticCollinearityGraph`,
    `isSRGWith_ellipticCollinearityGraph`, `connected_ellipticCollinearityGraph`,
    `leastAdjEigenvalue_ellipticCollinearityGraph`,
    `secondLargestAdjEigenvalue_ellipticCollinearityGraph`.
  - Inequality `\eqref{eq:Y}` and equality characterization of `m`-ovoids:
    `ellipticCollinearityGraph_orderedAdjPairs_bounds`,
    `leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid`,
    `ellipticCollinearityGraph_lower_eq_iff_isMOvoid`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. The collinearity graph of a projective quadric -/

section CollinearityGraphBasic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The collinearity graph on the point set `↥(projectiveQuadric Q)` of a quadratic form `Q`:
two quadric points `u, v` are adjacent if and only if they are distinct and polar-orthogonal. -/
def ellipticCollinearityGraph (Q : QuadraticForm K V) : SimpleGraph ↥(projectiveQuadric Q) where
  Adj u v := u.1 ≠ v.1 ∧ ArePolarOrthogonal Q u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, arePolarOrthogonal_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `(Papers.arxiv_2111_07350.ellipticCollinearityGraph Q).Adj`. -/
theorem ellipticCollinearityGraph_def (Q : QuadraticForm K V) :
    (ellipticCollinearityGraph Q).Adj = fun u v ↦ u.1 ≠ v.1 ∧ ArePolarOrthogonal Q u.1 v.1 :=
  rfl

/-- Adjacency characterization in `Papers.arxiv_2111_07350.ellipticCollinearityGraph Q`. -/
@[simp, grind =]
theorem ellipticCollinearityGraph_adj {Q : QuadraticForm K V} {u v : ↥(projectiveQuadric Q)} :
    (ellipticCollinearityGraph Q).Adj u v ↔ u.1 ≠ v.1 ∧ ArePolarOrthogonal Q u.1 v.1 :=
  Iff.rfl

/-- Two quadric points are adjacent in `ellipticCollinearityGraph Q` if and only if they are
distinct and the projective join line `joinLine u.1 v.1` lies inside `projectiveQuadric Q`. -/
theorem ellipticCollinearityGraph_adj_iff_joinLine {Q : QuadraticForm K V}
    {u v : ↥(projectiveQuadric Q)} :
    (ellipticCollinearityGraph Q).Adj u v ↔
      u.1 ≠ v.1 ∧ (joinLine u.1 v.1 : Set (ℙ K V)) ⊆ projectiveQuadric Q := by
  rw [ellipticCollinearityGraph_adj,
    joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal u.2 v.2]

/-- An elliptic quadric `projectiveQuadric Q` of rank `1 ≤ r` is nonempty. -/
theorem nonempty_projectiveQuadric {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    (projectiveQuadric Q).Nonempty := by
  obtain ⟨W, hWTI, hWdim⟩ := hQ.exists_totallyIsotropic
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := W) (fun hb ↦ by rw [hb, finrank_bot] at hWdim; omega)
  exact ⟨mk K v hv0, (mk_mem_projectiveQuadric_iff hv0).mpr (hWTI.apply_eq_zero hvW)⟩

end CollinearityGraphBasic

/-! ### 2. Strongly regular parameters and connectedness -/

section SRGParameters

private lemma finite_subspace_of_finite {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : Finite (Projectivization.Subspace F V) := by
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma ncard_sdiff_singleton_of_mem {α : Type*} [Finite α] {s : Set α} {a : α}
    (ha : a ∈ s) : (s \ {a}).ncard = s.ncard - 1 := by
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite _), Set.ncard_singleton]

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

private lemma pairwiseDisjoint_sdiff_point_of_through {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P₀ : ℙ F V} {S : Set (Projectivization.Subspace F V)}
    (hS : ∀ ℓ ∈ S, Module.finrank F ℓ.submodule = 2 ∧ P₀ ∈ ℓ) :
    S.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro R ⟨hR1, hRP⟩ ⟨hR2, -⟩
  have hfin1 : Module.Finite F ℓ₁.submodule :=
    Module.finite_of_finrank_pos (by rw [(hS ℓ₁ hℓ₁).1]; omega)
  have hfin2 : Module.Finite F ℓ₂.submodule :=
    Module.finite_of_finrank_pos (by rw [(hS ℓ₂ hℓ₂).1]; omega)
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

private lemma joinLine_le_polarSubspace_joinLine {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {P₀ P₁ R : ℙ K V} (hP₀ : P₀ ∈ projectiveQuadric Q)
    (hpol01 : ArePolarOrthogonal Q P₀ P₁) (hpol0R : ArePolarOrthogonal Q P₀ R)
    (hpol1R : ArePolarOrthogonal Q P₁ R) :
    joinLine P₀ R ≤ polarSubspace Q (joinLine P₀ P₁) := by
  rw [joinLine_le_iff, mem_polarSubspace_iff, mem_polarSubspace_iff]
  refine ⟨fun P hP ↦ arePolarOrthogonal_symm (mem_pointPolarHyperplane_iff.mp ?_), fun P hP ↦ ?_⟩
  · exact (joinLine_le_iff.mpr ⟨mem_pointPolarHyperplane_iff.mpr
      (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀),
      mem_pointPolarHyperplane_iff.mpr hpol01⟩) hP
  · have hle : joinLine P₀ P₁ ≤ pointPolarHyperplane Q R := joinLine_le_iff.mpr
      ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_symm hpol0R),
        mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_symm hpol1R)⟩
    exact arePolarOrthogonal_symm (mem_pointPolarHyperplane_iff.mp (hle hP))

private lemma ellipticQuadricCard_ge_five {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    5 ≤ ellipticQuadricCard q r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [ellipticQuadricCard_succ hq r']
  have hpow : 4 ≤ q ^ (2 * r' + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ (2 * r' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma finite_projective_context {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    FiniteDimensional F V ∧ Finite V ∧ Finite (ℙ F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  exact ⟨‹_›, ‹_›, Quotient.finite _⟩

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- The vertex cardinality of `ellipticCollinearityGraph Q` is `ellipticQuadricCard (Nat.card F) r`.
-/
theorem card_projectiveQuadric_eq {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) :
    Fintype.card ↥(projectiveQuadric Q) = ellipticQuadricCard (Nat.card F) r := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_projectiveQuadric hQ]

/-- When `1 ≤ r`, `projectiveQuadric Q` has strictly more than one point. -/
theorem one_lt_card_projectiveQuadric {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) :
    1 < Fintype.card ↥(projectiveQuadric Q) := by
  rw [card_projectiveQuadric_eq hQ]
  have h5 := ellipticQuadricCard_ge_five (Finite.one_lt_card (α := F)) hr
  omega

/-- For `1 ≤ r`, `ellipticCollinearityGraph Q` is regular of degree
`Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1)`. -/
theorem isRegularOfDegree_ellipticCollinearityGraph {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    [(ellipticCollinearityGraph Q).LocallyFinite] :
    (ellipticCollinearityGraph Q).IsRegularOfDegree
      (Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1)) := by
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  intro u
  rw [← (ellipticCollinearityGraph Q).ncard_neighborSet]
  have himg : Subtype.val '' ((ellipticCollinearityGraph Q).neighborSet u) =
      ((pointPolarHyperplane Q u.1 : Set (ℙ F V)) ∩ projectiveQuadric Q) \ {u.1} := by
    ext P
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, ellipticCollinearityGraph_adj,
      Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, mem_pointPolarHyperplane_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨⟨hpol, hPQ⟩, hne⟩ ↦ ⟨⟨P, hPQ⟩, ⟨Ne.symm hne, hpol⟩, rfl⟩⟩
    rintro ⟨⟨v, hv⟩, ⟨hne, hpol⟩, rfl⟩
    exact ⟨⟨hpol, hv⟩, hne.symm⟩
  have huH : u.1 ∈ (pointPolarHyperplane Q u.1 : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric u.2), u.2⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    ncard_sdiff_singleton_of_mem huH,
    ncard_pointPolarHyperplane_inter_projectiveQuadric hQ hr u.2]
  omega

/-- For `1 ≤ r`, any two distinct non-adjacent vertices of `ellipticCollinearityGraph Q` have
`ellipticQuadricCard (Nat.card F) (r - 1)` common neighbors. -/
theorem ncard_commonNeighbors_of_not_adj {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) {u v : ↥(projectiveQuadric Q)}
    (hne : u ≠ v) (hnadj : ¬(ellipticCollinearityGraph Q).Adj u v) :
    ((ellipticCollinearityGraph Q).commonNeighbors u v).ncard =
      ellipticQuadricCard (Nat.card F) (r - 1) := by
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  have hne_coe : u.1 ≠ v.1 := Subtype.coe_injective.ne hne
  have hnpol : ¬ArePolarOrthogonal Q u.1 v.1 := fun hpol ↦ hnadj ⟨hne_coe, hpol⟩
  let v₀ : V := u.1.rep
  let w₀ : V := v.1.rep
  have hv₀Q : Q v₀ = 0 := mem_projectiveQuadric_iff_rep.mp u.2
  have hw₀Q : Q w₀ = 0 := mem_projectiveQuadric_iff_rep.mp v.2
  have hpol0 : QuadraticMap.polar Q v₀ w₀ ≠ 0 := mt arePolarOrthogonal_iff_rep.mpr hnpol
  let v₁ : V := (QuadraticMap.polar Q v₀ w₀)⁻¹ • w₀
  have hv₁Q : Q v₁ = 0 := by simp [v₁, Q.map_smul, hw₀Q]
  have hpol01 : QuadraticMap.polar Q v₀ v₁ = 1 := by
    simp [v₁, QuadraticMap.polar_smul_right, hpol0]
  let U : Submodule F V := polarSubmodule Q (Submodule.span F {v₀, v₁})
  have himg : Subtype.val '' ((ellipticCollinearityGraph Q).commonNeighbors u v) =
      (U.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q := by
    ext P
    simp only [Set.mem_image, SimpleGraph.mem_commonNeighbors, Set.mem_inter_iff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨⟨P, hPQ⟩, ⟨⟨_, hpolU⟩, ⟨_, hpolV⟩⟩, rfl⟩
      dsimp only
      refine ⟨?_, hPQ⟩
      rw [← P.mk_rep, Submodule.mk_mem_projectivization_iff, mem_polarSubmodule_iff]
      intro x hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      have h1 : QuadraticMap.polar Q v₀ P.rep = 0 := arePolarOrthogonal_iff_rep.mp hpolU
      have h2w : QuadraticMap.polar Q w₀ P.rep = 0 := arePolarOrthogonal_iff_rep.mp hpolV
      have h2 : QuadraticMap.polar Q v₁ P.rep = 0 := by
        dsimp only [v₁]; rw [QuadraticMap.polar_smul_left, h2w, smul_zero]
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_left, h1, h2]
      simp
    · rintro ⟨hPU, hPQ⟩
      have hPrepU : P.rep ∈ U := by
        rwa [← P.mk_rep, Submodule.mk_mem_projectivization_iff] at hPU
      have hpolU_rep : QuadraticMap.polar Q v₀ P.rep = 0 :=
        (mem_polarSubmodule_iff.mp hPrepU) v₀ (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      have hpolV_rep : QuadraticMap.polar Q v₁ P.rep = 0 :=
        (mem_polarSubmodule_iff.mp hPrepU) v₁ (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
      have hpolU : ArePolarOrthogonal Q u.1 P := arePolarOrthogonal_iff_rep.mpr hpolU_rep
      have hpolV : ArePolarOrthogonal Q v.1 P := by
        rw [arePolarOrthogonal_iff_rep]
        have hmul : QuadraticMap.polar Q v₁ P.rep =
            (QuadraticMap.polar Q v₀ w₀)⁻¹ * QuadraticMap.polar Q w₀ P.rep := by
          simp [v₁, QuadraticMap.polar_smul_left]
        rw [hmul, mul_eq_zero, inv_eq_zero] at hpolV_rep
        exact hpolV_rep.resolve_left hpol0
      have hneU : u.1 ≠ P := by
        rintro rfl
        exact one_ne_zero (hpol01.symm.trans (by rw [QuadraticMap.polar_comm]; exact hpolV_rep))
      have hneV : v.1 ≠ P := by rintro rfl; exact hpol0 hpolU_rep
      exact ⟨⟨P, hPQ⟩, ⟨⟨hneU, hpolU⟩, ⟨hneV, hpolV⟩⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  let e : U ≃ₗ[F] U := LinearEquiv.refl F U
  have he : QuadraticMap.IsSimilitudeWith (Q.restrict U) (Q.restrict U) ((1 : Fˣ) : F)
      e.toLinearMap := fun _ ↦ by simp [e]
  rw [ncard_projectivization_inter_of_isSimilitudeWith e he]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  exact ncard_projectiveQuadric
    (isEllipticQuadricForm_restrict_polarSubmodule_span_pair hQ hv₀Q hv₁Q hpol01)

/-- For `2 ≤ r`, any two adjacent vertices of `ellipticCollinearityGraph Q` have
`Nat.card F - 1 + Nat.card F ^ 2 * ellipticQuadricCard (Nat.card F) (r - 2)` common neighbors. -/
theorem ncard_commonNeighbors_of_adj {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) {u v : ↥(projectiveQuadric Q)}
    (hadj : (ellipticCollinearityGraph Q).Adj u v) :
    ((ellipticCollinearityGraph Q).commonNeighbors u v).ncard =
      Nat.card F - 1 + Nat.card F ^ 2 * ellipticQuadricCard (Nat.card F) (r - 2) := by
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  have : Finite (Projectivization.Subspace F V) := finite_subspace_of_finite
  let P₀ : ℙ F V := u.1
  let P₁ : ℙ F V := v.1
  have hP₀ : P₀ ∈ projectiveQuadric Q := u.2
  have hne : P₀ ≠ P₁ := hadj.1
  have hpol : ArePolarOrthogonal Q P₀ P₁ := hadj.2
  let ℓ₀ : Projectivization.Subspace F V := joinLine P₀ P₁
  have hℓ₀_dim : Module.finrank F ℓ₀.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hne
  have hℓ₀_sub : (ℓ₀ : Set (ℙ F V)) ⊆ projectiveQuadric Q :=
    (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ v.2).mpr hpol
  have hℓ₀ : ℓ₀ ∈ quadricLinesThrough Q P₀ :=
    mem_quadricLinesThrough_iff.mpr ⟨hℓ₀_dim, mem_joinLine_left P₀ P₁, hℓ₀_sub⟩
  let S : Set (ℙ F V) := Subtype.val '' ((ellipticCollinearityGraph Q).commonNeighbors u v)
  have hS_mem : ∀ R : ℙ F V, R ∈ S ↔
      R ∈ projectiveQuadric Q ∧ P₀ ≠ R ∧ ArePolarOrthogonal Q P₀ R ∧
        P₁ ≠ R ∧ ArePolarOrthogonal Q P₁ R := fun R ↦ by
    simp only [S, Set.mem_image, SimpleGraph.mem_commonNeighbors, ellipticCollinearityGraph_adj]
    constructor
    · rintro ⟨⟨R, hRQ⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨hRQ, h1, h2, h3, h4⟩
    · rintro ⟨hRQ, h1, h2, h3, h4⟩; exact ⟨⟨R, hRQ⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  have hS_inter_ℓ₀ : S ∩ (ℓ₀ : Set (ℙ F V)) = (ℓ₀ : Set (ℙ F V)) \ {P₀, P₁} := by
    ext R
    simp only [Set.mem_inter_iff, hS_mem, Set.mem_sdiff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    refine ⟨fun ⟨⟨_, hne0, _, hne1, _⟩, hRℓ₀⟩ ↦ ⟨hRℓ₀, hne0.symm, hne1.symm⟩,
      fun ⟨hRℓ₀, hne0, hne1⟩ ↦ ⟨⟨hℓ₀_sub hRℓ₀, Ne.symm hne0, ?_, Ne.symm hne1, ?_⟩, hRℓ₀⟩⟩
    · exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ (hℓ₀_sub hRℓ₀)).mp
        ((SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨mem_joinLine_left P₀ P₁, hRℓ₀⟩)).trans
          hℓ₀_sub)
    · exact (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal v.2 (hℓ₀_sub hRℓ₀)).mp
        ((SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨mem_joinLine_right P₀ P₁, hRℓ₀⟩)).trans
          hℓ₀_sub)
  have hℓ₀_card : (ℓ₀ : Set (ℙ F V)).ncard = Nat.card F + 1 :=
    ncard_isQuadricLine (isQuadricLine_iff.mpr ⟨hℓ₀_dim, hℓ₀_sub⟩)
  have hpair_sub : ({P₀, P₁} : Set (ℙ F V)) ⊆ (ℓ₀ : Set (ℙ F V)) :=
    Set.insert_subset_iff.mpr ⟨mem_joinLine_left P₀ P₁,
      Set.singleton_subset_iff.mpr (mem_joinLine_right P₀ P₁)⟩
  have hS_inter_card : (S ∩ (ℓ₀ : Set (ℙ F V))).ncard = Nat.card F - 1 := by
    rw [hS_inter_ℓ₀, Set.ncard_sdiff hpair_sub (Set.toFinite _), hℓ₀_card, Set.ncard_pair hne]
    omega
  let L₀ : Set (Projectivization.Subspace F V) :=
    {ℓ ∈ quadricLinesThrough Q P₀ | ℓ ≠ ℓ₀ ∧ ℓ ≤ polarSubspace Q ℓ₀}
  have hS_diff : S \ (ℓ₀ : Set (ℙ F V)) = ⋃ ℓ ∈ L₀, ((ℓ : Set (ℙ F V)) \ {P₀}) := by
    ext R
    simp only [Set.mem_sdiff, hS_mem, Set.mem_iUnion, exists_prop, SetLike.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hRQ, hne0, hpol0, _, hpol1⟩, hRnℓ₀⟩
      refine ⟨joinLine P₀ R, ⟨mem_quadricLinesThrough_iff.mpr ?_, ?_, ?_⟩,
        mem_joinLine_right P₀ R, hne0.symm⟩
      · exact ⟨finrank_submodule_joinLine_eq_two_iff.mpr hne0, mem_joinLine_left P₀ R,
          (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀ hRQ).mpr hpol0⟩
      · intro heq; exact hRnℓ₀ (heq ▸ mem_joinLine_right P₀ R)
      · exact joinLine_le_polarSubspace_joinLine hP₀ hpol hpol0 hpol1
    · rintro ⟨ℓ, ⟨hℓQ, hℓne, hℓpol⟩, hRℓ, hRne⟩
      rw [mem_quadricLinesThrough_iff] at hℓQ
      have hRnℓ₀ : R ∉ (ℓ₀ : Set (ℙ F V)) := by
        intro hRℓ₀
        have : Module.Finite F ℓ.submodule :=
          Module.finite_of_finrank_pos (by rw [hℓQ.1]; omega)
        have : Module.Finite F ℓ₀.submodule :=
          Module.finite_of_finrank_pos (by rw [hℓ₀_dim]; omega)
        have hdim_j : Module.finrank F (joinLine P₀ R).submodule = 2 :=
          finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hRne)
        have heq1 : joinLine P₀ R = ℓ := Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hℓQ.2.1, hRℓ⟩))
            (hdim_j.trans hℓQ.1.symm))
        have heq2 : joinLine P₀ R = ℓ₀ := Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨mem_joinLine_left P₀ P₁, hRℓ₀⟩))
            (hdim_j.trans hℓ₀_dim.symm))
        exact hℓne (heq1.symm.trans heq2)
      exact ⟨⟨hℓQ.2.2 hRℓ, Ne.symm hRne,
        mem_pointPolarHyperplane_iff.mp (quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓQ hRℓ),
        fun h ↦ hRnℓ₀ (h ▸ mem_joinLine_right P₀ P₁),
        mem_polarSubspace_iff.mp (hℓpol hRℓ) P₁ (mem_joinLine_right P₀ P₁)⟩, hRnℓ₀⟩
  have hdisj : L₀.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) :=
    pairwiseDisjoint_sdiff_point_of_through fun ℓ hℓ ↦
      ⟨(mem_quadricLinesThrough_iff.mp hℓ.1).1, (mem_quadricLinesThrough_iff.mp hℓ.1).2.1⟩
  have hfib : ∀ ℓ ∈ L₀, ((ℓ : Set (ℙ F V)) \ {P₀}).ncard = Nat.card F := fun ℓ hℓ ↦ by
    have hℓm := mem_quadricLinesThrough_iff.mp hℓ.1
    have hℓ_card : (ℓ : Set (ℙ F V)).ncard = Nat.card F + 1 :=
      ncard_isQuadricLine (isQuadricLine_iff.mpr ⟨hℓm.1, hℓm.2.2⟩)
    rw [ncard_sdiff_singleton_of_mem hℓm.2.1, hℓ_card]
    omega
  let Q' := quotientQuadricForm Q P₀ hP₀
  have hQ' : IsEllipticQuadricForm (r - 1) Q' :=
    isEllipticQuadricForm_quotientQuadricForm hQ (by omega) hP₀
  have : FiniteDimensional F (TangentQuotient Q P₀) := hQ'.finiteDimensional
  have : Finite (TangentQuotient Q P₀) := Module.finite_of_finite F
  have : Finite (ℙ F (TangentQuotient Q P₀)) := Quotient.finite _
  let x₀ : ℙ F (TangentQuotient Q P₀) := (quadricLinesThroughEquiv hP₀ ⟨ℓ₀, hℓ₀⟩).1
  have hx₀Q' : x₀ ∈ projectiveQuadric Q' := (quadricLinesThroughEquiv hP₀ ⟨ℓ₀, hℓ₀⟩).2
  let T' : Set (ℙ F (TangentQuotient Q P₀)) :=
    ((pointPolarHyperplane Q' x₀ : Set (ℙ F (TangentQuotient Q P₀))) ∩ projectiveQuadric Q') \
      {x₀}
  have hL₀_eq_T' : L₀.ncard = T'.ncard := by
    let e := quadricLinesThroughEquiv hP₀
    refine Set.ncard_congr (fun ℓ hℓ ↦ (e ⟨ℓ, hℓ.1⟩).1) ?_ ?_ ?_
    · intro ℓ hℓ
      have hℓm := mem_quadricLinesThrough_iff.mp hℓ.1
      refine ⟨⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_symm ?_),
        (e ⟨ℓ, hℓ.1⟩).2⟩, fun hx ↦ hℓ.2.1 (congrArg Subtype.val (e.injective (Subtype.ext hx)))⟩
      dsimp only [e, x₀]
      rw [coe_quadricLinesThroughEquiv_apply, coe_quadricLinesThroughEquiv_apply]
      exact (tangentQuotientLineEquiv_arePolarOrthogonal_iff hP₀
        ⟨ℓ, hℓm.1, hℓm.2.1, quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ.1⟩
        ⟨ℓ₀, hℓ₀_dim, mem_joinLine_left P₀ P₁,
          quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ₀⟩).mpr hℓ.2.2
    · intro ℓ₁ _ ℓ₂ _ heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq))
    · rintro x ⟨⟨hxH, hxQ'⟩, hxne⟩
      obtain ⟨⟨ℓ, hℓ⟩, hℓx⟩ := e.surjective ⟨x, hxQ'⟩
      have hℓm := mem_quadricLinesThrough_iff.mp hℓ
      refine ⟨ℓ, ⟨hℓ, fun heq ↦ ?_, ?_⟩, congrArg Subtype.val hℓx⟩
      · subst heq; exact hxne (congrArg Subtype.val hℓx.symm)
      · refine (tangentQuotientLineEquiv_arePolarOrthogonal_iff hP₀
          ⟨ℓ, hℓm.1, hℓm.2.1, quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ⟩
          ⟨ℓ₀, hℓ₀_dim, mem_joinLine_left P₀ P₁,
            quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ₀⟩).mp ?_
        have h1 : tangentQuotientLineEquiv hP₀
            ⟨ℓ, hℓm.1, hℓm.2.1, quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ⟩ = x :=
          congrArg Subtype.val hℓx
        have h2 : tangentQuotientLineEquiv hP₀
            ⟨ℓ₀, hℓ₀_dim, mem_joinLine_left P₀ P₁,
              quadricLinesThrough_le_pointPolarHyperplane hP₀ hℓ₀⟩ = x₀ := rfl
        rw [h1, h2]
        exact arePolarOrthogonal_symm (mem_pointPolarHyperplane_iff.mp hxH)
  have hx₀H : x₀ ∈ (pointPolarHyperplane Q' x₀ : Set (ℙ F (TangentQuotient Q P₀))) ∩
      projectiveQuadric Q' :=
    ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hx₀Q'),
      hx₀Q'⟩
  have hT'_card : T'.ncard = Nat.card F * ellipticQuadricCard (Nat.card F) (r - 2) := by
    change (((pointPolarHyperplane Q' x₀ : Set (ℙ F (TangentQuotient Q P₀))) ∩
      projectiveQuadric Q') \ {x₀}).ncard = _
    rw [ncard_sdiff_singleton_of_mem hx₀H,
      ncard_pointPolarHyperplane_inter_projectiveQuadric hQ' (by omega) hx₀Q',
      show r - 1 - 1 = r - 2 by omega]
    omega
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  change S.ncard = _
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard S (ℓ₀ : Set (ℙ F V)) (Set.toFinite _),
    hS_inter_card, hS_diff, ncard_biUnion_const hdisj hfib, hL₀_eq_T', hT'_card]
  ring

/-- For `2 ≤ r`, `ellipticCollinearityGraph Q` is a strongly regular graph with parameters
`v = ellipticQuadricCard q r`, `k = q * ellipticQuadricCard q (r - 1)`,
`ℓ = q - 1 + q^2 * ellipticQuadricCard q (r - 2)`, and `μ = ellipticQuadricCard q (r - 1)`. -/
theorem isSRGWith_ellipticCollinearityGraph {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] [DecidableRel (ellipticCollinearityGraph Q).Adj]
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) :
    (ellipticCollinearityGraph Q).IsSRGWith
      (ellipticQuadricCard (Nat.card F) r)
      (Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1))
      (Nat.card F - 1 + Nat.card F ^ 2 * ellipticQuadricCard (Nat.card F) (r - 2))
      (ellipticQuadricCard (Nat.card F) (r - 1)) where
  card := card_projectiveQuadric_eq hQ
  regular := isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)
  of_adj u v hadj := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_commonNeighbors_of_adj hQ hr hadj
  of_not_adj u v hne hnadj := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_commonNeighbors_of_not_adj hQ (by omega) hne hnadj

/-- For `2 ≤ r`, `ellipticCollinearityGraph Q` is connected. -/
theorem connected_ellipticCollinearityGraph {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) :
    (ellipticCollinearityGraph Q).Connected := by
  classical
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  have hne : Nonempty ↥(projectiveQuadric Q) :=
    Set.Nonempty.to_subtype (nonempty_projectiveQuadric hQ (by omega))
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases hadj : (ellipticCollinearityGraph Q).Adj u v
    · exact hadj.reachable
    · have hcard := ncard_commonNeighbors_of_not_adj hQ (by omega) huv hadj
      have hpos : 0 < ((ellipticCollinearityGraph Q).commonNeighbors u v).ncard := by
        rw [hcard]
        have h5 := ellipticQuadricCard_ge_five (Finite.one_lt_card (α := F)) (by omega : 1 ≤ r - 1)
        omega
      obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      rw [SimpleGraph.mem_commonNeighbors] at hw
      exact hw.1.reachable.trans hw.2.symm.reachable

end SRGParameters

/-! ### 3. Exact adjacency spectrum of `ellipticCollinearityGraph Q` -/

section AdjacencySpectrum

private lemma real_sub_one_mul_ellipticQuadricCard {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ((q : ℝ) - 1) * (ellipticQuadricCard q k : ℝ) =
      ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (k + 1) + 1) := by
  have hnat := sub_one_mul_ellipticQuadricCard q k
  have hp : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  have hz := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast [hq, hp] at hz
  exact hz

private lemma two_le_real_pow_pred {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (2 : ℝ) ≤ (q : ℝ) ^ (r - 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (q : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq2 1
    _ ≤ (q : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma srg_const_identity {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) -
      ((ellipticQuadricCard q (r - 1) : ℕ) : ℝ) +
      ((q : ℝ) ^ (r - 1) - 1) * (-((q : ℝ) ^ r + 1)) = 0 := by
  have hsub := real_sub_one_mul_ellipticQuadricCard (by omega : 1 ≤ q) (r - 1)
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1] at hsub
  push_cast
  linarith

private lemma srg_linear_identity {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ((q - 1 + q ^ 2 * ellipticQuadricCard q (r - 2) : ℕ) : ℝ) -
      ((ellipticQuadricCard q (r - 1) : ℕ) : ℝ) =
      ((q : ℝ) ^ (r - 1) - 1) + (-((q : ℝ) ^ r + 1)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : 1 ≤ q := by omega
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hk1 := real_sub_one_mul_ellipticQuadricCard h1 (r' + 1)
  have hk0 := real_sub_one_mul_ellipticQuadricCard h1 r'
  apply mul_left_cancel₀ hq1
  have hr1 : r' + 2 - 1 = r' + 1 := by omega
  have hr2 : r' + 2 - 2 = r' := by omega
  rw [hr1, hr2]
  push_cast [h1]
  have hpow1 : (q : ℝ) ^ (r' + 1) = (q : ℝ) * (q : ℝ) ^ r' := by ring
  have hpow2 : (q : ℝ) ^ (r' + 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ r' := by ring
  linear_combination (q : ℝ) ^ 2 * hk0 - hk1

private lemma sub_least_div_card_eq {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) - (-((q : ℝ) ^ r + 1))) /
        ((ellipticQuadricCard q r : ℕ) : ℝ) =
      ((q : ℝ) ^ r + 1) / ((q : ℝ) ^ (r + 1) + 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hv_pos : (0 : ℝ) < ellipticQuadricCard q (r' + 2) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (ellipticQuadricCard_ge_five hq (by omega))
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (r' + 2 + 1) + 1 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hkr := real_sub_one_mul_ellipticQuadricCard (by omega : 1 ≤ q) (r' + 2)
  have hkr1 := real_sub_one_mul_ellipticQuadricCard (by omega : 1 ≤ q) (r' + 1)
  have hr1 : r' + 2 - 1 = r' + 1 := by omega
  rw [hr1, div_eq_div_iff hv_pos.ne' hden_pos.ne']
  apply mul_left_cancel₀ hq1
  have hpow : (q : ℝ) ^ (r' + 2) = (q : ℝ) * (q : ℝ) ^ (r' + 1) := by ring
  push_cast
  linear_combination ((q : ℝ) ^ (r' + 3) + 1) * (q : ℝ) * hkr1 -
    ((q : ℝ) ^ (r' + 2) + 1) * hkr +
    ((q : ℝ) ^ (r' + 3) + 1) * ((q : ℝ) ^ (r' + 2) + 1) * hpow

private lemma sub_secondLargest_div_card_eq {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    (((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) - ((q : ℝ) ^ (r - 1) - 1)) /
        ((ellipticQuadricCard q r : ℕ) : ℝ) =
      ((q : ℝ) ^ (r - 1) - 1) / ((q : ℝ) ^ r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hv_pos : (0 : ℝ) < ellipticQuadricCard q (r' + 2) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (ellipticQuadricCard_ge_five hq (by omega))
  have hqr_pos : (0 : ℝ) < (q : ℝ) ^ (r' + 2) - 1 := by
    have : (4 : ℝ) ≤ (q : ℝ) ^ (r' + 2) := by
      exact_mod_cast (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hkr := real_sub_one_mul_ellipticQuadricCard (by omega : 1 ≤ q) (r' + 2)
  have hkr1 := real_sub_one_mul_ellipticQuadricCard (by omega : 1 ≤ q) (r' + 1)
  have hr1 : r' + 2 - 1 = r' + 1 := by omega
  rw [hr1, div_eq_div_iff hv_pos.ne' hqr_pos.ne']
  apply mul_left_cancel₀ hq1
  have hpow1 : (q : ℝ) ^ (r' + 3) = (q : ℝ) * (q : ℝ) ^ (r' + 2) := by ring
  push_cast
  linear_combination ((q : ℝ) ^ (r' + 2) - 1) * (q : ℝ) * hkr1 -
    ((q : ℝ) ^ (r' + 1) - 1) * hkr +
    ((q : ℝ) ^ (r' + 2) - 1) * ((q : ℝ) ^ (r' + 1) - 1) * hpow1

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Quadratic SRG matrix identity** on `ellipticCollinearityGraph Q`: for `2 ≤ r`,
`(A - θhi • 1) * (A - θlo • 1) = (μ : ℝ) • J`, where `θhi = q^(r-1) - 1`, `θlo = -(q^r + 1)`,
`μ = ellipticQuadricCard q (r - 1)`, and `J` is the all-ones matrix. -/
theorem adjMatrix_sub_mul_sub_eq_smul_allOnes {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] [DecidableEq ↥(projectiveQuadric Q)]
    [DecidableRel (ellipticCollinearityGraph Q).Adj]
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) :
    let q : ℕ := Nat.card F
    let A := (ellipticCollinearityGraph Q).adjMatrix ℝ
    let θhi : ℝ := (q : ℝ) ^ (r - 1) - 1
    let θlo : ℝ := -((q : ℝ) ^ r + 1)
    (A - θhi • (1 : Matrix ↥(projectiveQuadric Q) ↥(projectiveQuadric Q) ℝ)) *
        (A - θlo • (1 : Matrix ↥(projectiveQuadric Q) ↥(projectiveQuadric Q) ℝ)) =
      (ellipticQuadricCard q (r - 1) : ℝ) •
        Matrix.of fun (_ _ : ↥(projectiveQuadric Q)) ↦ (1 : ℝ) := by
  intro q A θhi θlo
  have hq : 2 ≤ q := Finite.one_lt_card
  let k : ℕ := q * ellipticQuadricCard q (r - 1)
  let ℓ : ℕ := q - 1 + q ^ 2 * ellipticQuadricCard q (r - 2)
  let μ : ℕ := ellipticQuadricCard q (r - 1)
  have hmeq := (isSRGWith_ellipticCollinearityGraph hQ hr).matrix_eq (α := ℝ)
  let J : Matrix ↥(projectiveQuadric Q) ↥(projectiveQuadric Q) ℝ := Matrix.of fun _ _ ↦ 1
  have hC : (ellipticCollinearityGraph Q)ᶜ.adjMatrix ℝ = J - 1 - A := by
    ext u v
    simp only [J, A, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
    split_ifs <;> simp_all
  have hAsq : A ^ 2 = ((k : ℝ) - (μ : ℝ)) • (1 : Matrix _ _ ℝ) +
      ((ℓ : ℝ) - (μ : ℝ)) • A + (μ : ℝ) • J := by
    rw [hmeq, hC]
    simp only [← Nat.cast_smul_eq_nsmul ℝ]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [k, ℓ, μ, q]
    ring
  have hA2 : (A - θhi • (1 : Matrix _ _ ℝ)) * (A - θlo • (1 : Matrix _ _ ℝ)) =
      A ^ 2 - (θhi + θlo) • A + (θhi * θlo) • (1 : Matrix _ _ ℝ) := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, ← sq]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hc0 := srg_const_identity hq hr
  have hc1 := srg_linear_identity hq hr
  rw [hA2, hAsq]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((1 : Matrix ↥(projectiveQuadric Q) ↥(projectiveQuadric Q) ℝ) u v) * hc0 +
    (A u v) * hc1

/-- Every nontrivial real adjacency eigenvalue of `ellipticCollinearityGraph Q` (`0 < j`) equals
either `q ^ (r - 1) - 1` or `-(q ^ r + 1)` when `2 ≤ r`. -/
theorem adjEigenvalues_eq_secondLargest_or_least_of_pos {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] [DecidableEq ↥(projectiveQuadric Q)]
    [DecidableRel (ellipticCollinearityGraph Q).Adj] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {j : Fin (Fintype.card ↥(projectiveQuadric Q))} (hj : 0 < (j : ℕ)) :
    (ellipticCollinearityGraph Q).adjEigenvalues j = (Nat.card F : ℝ) ^ (r - 1) - 1 ∨
      (ellipticCollinearityGraph Q).adjEigenvalues j = -((Nat.card F : ℝ) ^ r + 1) := by
  let G := ellipticCollinearityGraph Q
  let q := Nat.card F
  let θhi : ℝ := (q : ℝ) ^ (r - 1) - 1
  let θlo : ℝ := -((q : ℝ) ^ r + 1)
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ↥(projectiveQuadric Q)))
  let b : OrthonormalBasis (Fin (Fintype.card ↥(projectiveQuadric Q))) ℝ
      (EuclideanSpace ℝ ↥(projectiveQuadric Q)) :=
    hA.eigenvectorBasis.reindex e.symm
  have hconn : G.Connected := connected_ellipticCollinearityGraph hQ hr
  have hreg : G.IsRegularOfDegree (q * ellipticQuadricCard q (r - 1)) :=
    isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)
  let i₀ : Fin (Fintype.card ↥(projectiveQuadric Q)) :=
    ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩
  have hb0_eig : G.adjMatrix ℝ *ᵥ ⇑(b i₀) =
      ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) • ⇑(b i₀) := by
    have heig : hA.eigenvalues (e i₀) = ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) := by
      simpa [Matrix.IsHermitian.eigenvalues, e, SimpleGraph.adjEigenvalues_def, i₀] using
        connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg
    simpa [b, OrthonormalBasis.reindex_apply, heig] using hA.mulVec_eigenvectorBasis (e i₀)
  obtain ⟨x₀⟩ := hconn.nonempty
  have hb0_const : ∀ x, (b i₀) x = (b i₀) x₀ := fun x ↦
    connected_eq_of_adjMatrix_mulVec_eq_degree_smul hconn hreg hb0_eig x x₀
  have hb0_ne : (b i₀) x₀ ≠ 0 := by
    intro h0
    have hn : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp_rw [hb0_const, h0] at hn
    norm_num at hn
  have horth : inner ℝ (b i₀) (b j) = 0 :=
    b.orthonormal.2 (fun h ↦ absurd (congrArg Fin.val h) hj.ne)
  have hsum_bj : ∑ x : ↥(projectiveQuadric Q), (b j) x = 0 := by
    rw [PiLp.inner_apply] at horth
    have hmul : (∑ x : ↥(projectiveQuadric Q), (b j) x) * (b i₀) x₀ = 0 := by
      simpa [RCLike.inner_apply, conj_trivial, hb0_const, Finset.sum_mul] using horth
    exact (mul_eq_zero.mp hmul).resolve_right hb0_ne
  let J : Matrix ↥(projectiveQuadric Q) ↥(projectiveQuadric Q) ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_bj : J *ᵥ ⇑(b j) = 0 := by ext x; simp [J, Matrix.mulVec, dotProduct, hsum_bj]
  have hbj_eig : G.adjMatrix ℝ *ᵥ ⇑(b j) = G.adjEigenvalues j • ⇑(b j) := by
    simpa [b, OrthonormalBasis.reindex_apply, Matrix.IsHermitian.eigenvalues, e,
      SimpleGraph.adjEigenvalues_def] using hA.mulVec_eigenvectorBasis (e j)
  have hquad := congrArg (fun M ↦ M *ᵥ ⇑(b j)) (adjMatrix_sub_mul_sub_eq_smul_allOnes hQ hr)
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec] at hquad
  dsimp only [G, q] at hbj_eig hJ_bj hquad ⊢
  have hquad' : ((ellipticCollinearityGraph Q).adjMatrix ℝ - θhi • (1 : Matrix _ _ ℝ)) *ᵥ
      (((ellipticCollinearityGraph Q).adjMatrix ℝ - θlo • (1 : Matrix _ _ ℝ)) *ᵥ ⇑(b j)) =
      (ellipticQuadricCard (Nat.card F) (r - 1) : ℝ) • (J *ᵥ ⇑(b j)) := by
    simpa only [θhi, θlo] using hquad
  have hs1 : ((ellipticCollinearityGraph Q).adjMatrix ℝ - θlo • (1 : Matrix _ _ ℝ)) *ᵥ ⇑(b j) =
      (G.adjEigenvalues j - θlo) • ⇑(b j) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hbj_eig, sub_smul]
  have hs2 : ((ellipticCollinearityGraph Q).adjMatrix ℝ - θhi • (1 : Matrix _ _ ℝ)) *ᵥ
      ((G.adjEigenvalues j - θlo) • ⇑(b j)) =
      ((G.adjEigenvalues j - θhi) * (G.adjEigenvalues j - θlo)) • ⇑(b j) := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hbj_eig, ← sub_smul, smul_smul, mul_comm]
  rw [hs1, hs2, hJ_bj, smul_zero] at hquad'
  have hbj_ne : (⇑(b j) : ↥(projectiveQuadric Q) → ℝ) ≠ 0 := fun h0 ↦
    b.orthonormal.ne_zero j (by ext x; exact congrFun h0 x)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hbj_ne
  have hx0 := congrFun hquad' x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hx0
  exact (hx0.resolve_right hx).imp sub_eq_zero.mp sub_eq_zero.mp

/-- For `2 ≤ r`, the least adjacency eigenvalue of `ellipticCollinearityGraph Q` equals
`-((Nat.card F : ℝ) ^ r + 1)`. -/
theorem leastAdjEigenvalue_ellipticCollinearityGraph {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q)) :
    leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard = -((Nat.card F : ℝ) ^ r + 1) := by
  classical
  let G := ellipticCollinearityGraph Q
  let q := Nat.card F
  let θhi : ℝ := (q : ℝ) ^ (r - 1) - 1
  let θlo : ℝ := -((q : ℝ) ^ r + 1)
  have hq : 2 ≤ q := Finite.one_lt_card
  have hθpos : 0 < θhi := by have := two_le_real_pow_pred hq hr; dsimp [θhi]; linarith
  have hθlt : θlo < θhi := by
    have : (0 : ℝ) < (q : ℝ) ^ r := by positivity
    dsimp [θlo]
    linarith
  have hconn := connected_ellipticCollinearityGraph hQ hr
  have hreg := isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)
  let i₀ : Fin (Fintype.card ↥(projectiveQuadric Q)) := ⟨0, by omega⟩
  have hex : ∃ j : Fin (Fintype.card ↥(projectiveQuadric Q)),
      0 < (j : ℕ) ∧ G.adjEigenvalues j = θlo := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ j ∈ Finset.univ.erase i₀, G.adjEigenvalues j = θhi := fun j hj ↦ by
      have hj_pos : 0 < (j : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact (adjEigenvalues_eq_secondLargest_or_least_of_pos hQ hr hj_pos).resolve_right
        (hnone j hj_pos)
    have hsum := G.sum_adjEigenvalues_eq_zero
    rw [← Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀),
      connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg,
      Finset.sum_congr rfl hall, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hk_nonneg : (0 : ℝ) ≤ ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) := by positivity
    have hcard_pos : (0 : ℝ) < ((Fintype.card ↥(projectiveQuadric Q) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hcard
    have hprod_pos := mul_pos hcard_pos hθpos
    linarith
  obtain ⟨j₀, _, hj₀⟩ := hex
  let ilast : Fin (Fintype.card ↥(projectiveQuadric Q)) :=
    ⟨Fintype.card ↥(projectiveQuadric Q) - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hle : G.adjEigenvalues ilast ≤ θlo :=
    hj₀ ▸ G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j₀.isLt))
  rcases adjEigenvalues_eq_secondLargest_or_least_of_pos hQ hr (j := ilast)
      (by dsimp [ilast]; omega) with heq | heq
  · exfalso; linarith
  · rw [leastAdjEigenvalue_eq_adjEigenvalues G hcard]; exact heq

/-- For `2 ≤ r`, the second largest adjacency eigenvalue of `ellipticCollinearityGraph Q` equals
`(Nat.card F : ℝ) ^ (r - 1) - 1`. -/
theorem secondLargestAdjEigenvalue_ellipticCollinearityGraph {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q)) :
    secondLargestAdjEigenvalue (ellipticCollinearityGraph Q) hcard =
      (Nat.card F : ℝ) ^ (r - 1) - 1 := by
  classical
  let G := ellipticCollinearityGraph Q
  let q := Nat.card F
  let θhi : ℝ := (q : ℝ) ^ (r - 1) - 1
  let θlo : ℝ := -((q : ℝ) ^ r + 1)
  have hq : 2 ≤ q := Finite.one_lt_card
  have hθlt : θlo < θhi := by
    have := two_le_real_pow_pred hq hr
    have : (0 : ℝ) < (q : ℝ) ^ r := by positivity
    dsimp [θlo, θhi]; linarith
  have hconn := connected_ellipticCollinearityGraph hQ hr
  have hreg := isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)
  let i₀ : Fin (Fintype.card ↥(projectiveQuadric Q)) := ⟨0, by omega⟩
  have hex : ∃ j : Fin (Fintype.card ↥(projectiveQuadric Q)),
      0 < (j : ℕ) ∧ G.adjEigenvalues j = θhi := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ j ∈ Finset.univ.erase i₀, G.adjEigenvalues j = θlo := fun j hj ↦ by
      have hj_pos : 0 < (j : ℕ) :=
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact (adjEigenvalues_eq_secondLargest_or_least_of_pos hQ hr hj_pos).resolve_left
        (hnone j hj_pos)
    have hsum := G.sum_adjEigenvalues_eq_zero
    rw [← Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀),
      connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg,
      Finset.sum_congr rfl hall, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hv_succ : ellipticQuadricCard q r =
        1 + q * ellipticQuadricCard q (r - 1) + q ^ (2 * (r - 1) + 2) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1, ellipticQuadricCard_succ hq (r - 1)]
    have hk_lt : ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) <
        ((Fintype.card ↥(projectiveQuadric Q) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by
        rw [card_projectiveQuadric_eq hQ, hv_succ]
        have hpow : 1 ≤ q ^ (2 * (r - 1) + 2) := Nat.one_le_pow _ q (by omega)
        omega : q * ellipticQuadricCard q (r - 1) < Fintype.card ↥(projectiveQuadric Q) - 1)
    have hqr_gt : (1 : ℝ) < (q : ℝ) ^ r + 1 := by
      have : (0 : ℝ) < (q : ℝ) ^ r := by positivity
      linarith
    have hprod_gt : ((q * ellipticQuadricCard q (r - 1) : ℕ) : ℝ) <
        ((Fintype.card ↥(projectiveQuadric Q) - 1 : ℕ) : ℝ) * ((q : ℝ) ^ r + 1) :=
      hk_lt.trans_le (le_mul_of_one_le_right (by positivity) hqr_gt.le)
    dsimp only [θlo, q] at hsum ⊢; linarith
  obtain ⟨j₁, hj₁_pos, hj₁⟩ := hex
  let i₁ : Fin (Fintype.card ↥(projectiveQuadric Q)) := ⟨1, hcard⟩
  have hge : θhi ≤ G.adjEigenvalues i₁ :=
    hj₁ ▸ G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hj₁_pos)
  rcases adjEigenvalues_eq_secondLargest_or_least_of_pos hQ hr (j := i₁) zero_lt_one with
      heq | heq
  · rw [secondLargestAdjEigenvalue_eq_adjEigenvalues G hcard]; exact heq
  · exfalso; linarith

end AdjacencySpectrum

/-! ### 4. Eisfeld / De Bruyn–Suzuki bounds and `IsMOvoid` characterization -/

section BoundsAndMOvoid

/-- The vertex `Finset` on `↥(projectiveQuadric Q)` carved out by a projective subspace
`G : Subspace K V`. -/
noncomputable def generatorFinset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} [Fintype ↥(projectiveQuadric Q)] (G : Projectivization.Subspace K V) :
    Finset ↥(projectiveQuadric Q) := by
  classical
  exact Finset.univ.filter fun x ↦ x.1 ∈ G

/-- Definitional unfolding of `Papers.arxiv_2111_07350.generatorFinset`. -/
theorem generatorFinset_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} [Fintype ↥(projectiveQuadric Q)] (G : Projectivization.Subspace K V) :
    generatorFinset (Q := Q) G =
      let _ := Classical.propDecidable
      Finset.univ.filter fun x ↦ x.1 ∈ G := rfl

/-- Membership in `Papers.arxiv_2111_07350.generatorFinset G`. -/
@[simp, grind =]
theorem mem_generatorFinset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} [Fintype ↥(projectiveQuadric Q)] (G : Projectivization.Subspace K V)
    {x : ↥(projectiveQuadric Q)} :
    x ∈ generatorFinset (Q := Q) G ↔ x.1 ∈ G := by
  classical
  simp [generatorFinset_def]

private lemma image_val_univ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) [Fintype ↥(projectiveQuadric Q)] :
    Subtype.val '' ((Finset.univ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q)) =
      projectiveQuadric Q := by
  ext P
  simp only [Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hPQ, rfl⟩ ↦ hPQ, fun hPQ ↦ ⟨P, hPQ, rfl⟩⟩

private lemma image_generatorFinset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {Q : QuadraticForm K V} [Fintype ↥(projectiveQuadric Q)]
    (hQ : IsEllipticQuadricForm r Q) {G : Projectivization.Subspace K V}
    (hG : IsQuadricGenerator Q G) :
    Subtype.val ''
        ((generatorFinset (Q := Q) G : Finset ↥(projectiveQuadric Q)) :
          Set ↥(projectiveQuadric Q)) =
      (G : Set (ℙ K V)) := by
  have hGsub : (G : Set (ℙ K V)) ⊆ projectiveQuadric Q :=
    ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).1
  ext P
  simp only [Set.mem_image, mem_generatorFinset, SetLike.mem_coe, Subtype.exists]
  exact ⟨fun ⟨_, _, hPG, rfl⟩ ↦ hPG, fun hPG ↦ ⟨P, hGsub hPG, hPG, rfl⟩⟩

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- For any generator `G` of an elliptic quadric `Q` of rank `r`, `generatorFinset G` has
cardinality `generatorPointCard (Nat.card F) r`. -/
theorem generatorFinset_card {r : ℕ} {Q : QuadraticForm F V} [Fintype ↥(projectiveQuadric Q)]
    (hQ : IsEllipticQuadricForm r Q) {G : Projectivization.Subspace F V}
    (hG : IsQuadricGenerator Q G) :
    (generatorFinset (Q := Q) G).card = generatorPointCard (Nat.card F) r := by
  have hG_ncard := (isMOvoid_projectiveQuadric hQ).2 G hG
  have hinter : (G : Set (ℙ F V)) ∩ projectiveQuadric Q = (G : Set (ℙ F V)) :=
    Set.inter_eq_left.mpr ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).1
  rw [hinter] at hG_ncard
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_generatorFinset hQ hG, hG_ncard]

/-- For `1 ≤ r` and any generator `G`, `generatorFinset G` is nonempty. -/
theorem generatorFinset_nonempty {r : ℕ} {Q : QuadraticForm F V} [Fintype ↥(projectiveQuadric Q)]
    (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r) {G : Projectivization.Subspace F V}
    (hG : IsQuadricGenerator Q G) :
    (generatorFinset (Q := Q) G).Nonempty := by
  rw [← Finset.card_pos, generatorFinset_card hQ hG]
  exact generatorPointCard_pos (Finite.one_lt_card (α := F)) hr

/-- For `2 ≤ r` and any generator `G`, `generatorFinset G` is a proper subset of `Finset.univ`. -/
theorem generatorFinset_ssubset_univ {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {G : Projectivization.Subspace F V} (hG : IsQuadricGenerator Q G) :
    generatorFinset (Q := Q) G ⊂ Finset.univ := by
  refine Finset.ssubset_univ_iff.mpr fun heq ↦ ?_
  have hcard : (generatorFinset (Q := Q) G).card = Fintype.card ↥(projectiveQuadric Q) := by
    rw [heq, Finset.card_univ]
  rw [generatorFinset_card hQ hG, card_projectiveQuadric_eq hQ] at hcard
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hmul : generatorPointCard (Nat.card F) r * (Nat.card F ^ (r + 1) + 1) =
      ellipticQuadricCard (Nat.card F) r := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1)
    rw [← mul_assoc, mul_generatorPointCard hq r, sub_one_mul_ellipticQuadricCard]
  have hpos := generatorPointCard_pos hq (by omega : 1 ≤ r)
  have hge9 : 9 ≤ Nat.card F ^ (r + 1) + 1 := by
    have hp : 2 ^ 3 ≤ Nat.card F ^ (r + 1) :=
      (Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  nlinarith

/-- Any generator `G` induces a clique in `ellipticCollinearityGraph Q`, so
`orderedAdjPairs (ellipticCollinearityGraph Q) (generatorFinset G) = g * (g - 1)`. -/
theorem orderedAdjPairs_generatorFinset {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q)
    {G : Projectivization.Subspace F V} (hG : IsQuadricGenerator Q G) :
    orderedAdjPairs (ellipticCollinearityGraph Q) (generatorFinset (Q := Q) G) =
      generatorPointCard (Nat.card F) r * (generatorPointCard (Nat.card F) r - 1) := by
  classical
  have hGti : Q.IsTotallyIsotropic G.submodule :=
    subset_projectiveQuadric_iff_isTotallyIsotropic.mp
      ((isQuadricGenerator_iff_subset_and_finrank hQ).mp hG).1
  let Y := generatorFinset (Q := Q) G
  have hfilt : (Y ×ˢ Y).filter (fun p ↦ (ellipticCollinearityGraph Q).Adj p.1 p.2) = Y.offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
      ellipticCollinearityGraph_adj, Y, mem_generatorFinset]
    refine ⟨fun ⟨⟨hu, hv⟩, hne, _⟩ ↦ ⟨hu, hv, fun h ↦ hne (congrArg Subtype.val h)⟩,
      fun ⟨hu, hv, hne⟩ ↦ ⟨⟨hu, hv⟩, Subtype.coe_injective.ne hne, ?_⟩⟩
    exact arePolarOrthogonal_iff.mpr fun x hx y hy ↦
      hGti.polar_eq_zero (submodule_le_of_mem hu hx) (submodule_le_of_mem hv hy)
  rw [orderedAdjPairs_eq_card_filter, hfilt, Finset.offDiag_card,
    generatorFinset_card hQ hG, Nat.mul_sub_one]

/-- For `2 ≤ r` and any generator `G`, `generatorFinset G` attains equality in the upper
Eisfeld / De Bruyn–Suzuki bound for `ellipticCollinearityGraph Q`. -/
theorem orderedAdjPairs_generatorFinset_eq_upper {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {G : Projectivization.Subspace F V} (hG : IsQuadricGenerator Q G)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q) :=
      one_lt_card_projectiveQuadric hQ (by omega)) :
    (orderedAdjPairs (ellipticCollinearityGraph Q) (generatorFinset (Q := Q) G) : ℝ) =
      secondLargestAdjEigenvalue (ellipticCollinearityGraph Q) hcard *
          ((generatorFinset (Q := Q) G).card : ℝ) +
        (((Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1) : ℕ) : ℝ) -
            secondLargestAdjEigenvalue (ellipticCollinearityGraph Q) hcard) /
          (Fintype.card ↥(projectiveQuadric Q) : ℝ) *
          ((generatorFinset (Q := Q) G).card : ℝ) ^ 2 := by
  let q := Nat.card F
  let g := generatorPointCard q r
  have hq : 2 ≤ q := Finite.one_lt_card
  have hg_pos : 1 ≤ g := generatorPointCard_pos hq (by omega)
  have hmul : ((q : ℝ) - 1) * (g : ℝ) = (q : ℝ) ^ r - 1 := by
    have hnat := mul_generatorPointCard hq r
    have h1 : 1 ≤ q := by omega
    have hp : 1 ≤ q ^ r := Nat.one_le_pow r q h1
    have hz := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [h1, hp] at hz
    exact hz
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hpow : (q : ℝ) ^ r = (q : ℝ) * (q : ℝ) ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hr1 : r' + 2 - 1 = r' + 1 := by omega
    rw [hr1]; ring
  rw [orderedAdjPairs_generatorFinset hQ hG, generatorFinset_card hQ hG,
    card_projectiveQuadric_eq hQ, secondLargestAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard,
    sub_secondLargest_div_card_eq hq hr]
  have hcast : ((g * (g - 1) : ℕ) : ℝ) = (g : ℝ) * ((g : ℝ) - 1) := by
    push_cast [hg_pos]; ring
  have hqr_ne : (q : ℝ) ^ r - 1 ≠ 0 := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ r := by
      exact_mod_cast (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hr)
    linarith
  have hmul' : ((q : ℝ) - 1) * (g : ℝ) = (q : ℝ) * (q : ℝ) ^ (r - 1) - 1 := hpow ▸ hmul
  dsimp only [g, q] at hmul hmul' hcast hqr_ne ⊢
  rw [hcast]
  field_simp [hqr_ne]
  rw [← hmul]
  linear_combination (generatorPointCard (Nat.card F) r : ℝ) ^ 2 * hmul'

/-- For `2 ≤ r` and any generator `G`, the centered indicator vector of `generatorFinset G` is
a `(Nat.card F ^ (r - 1) - 1)`-eigenvector of `(ellipticCollinearityGraph Q).adjMatrix ℝ`. -/
theorem adjMatrix_mulVec_generatorFinset_eq {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] [DecidableRel (ellipticCollinearityGraph Q).Adj]
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) {G : Projectivization.Subspace F V}
    (hG : IsQuadricGenerator Q G) :
    (ellipticCollinearityGraph Q).adjMatrix ℝ *ᵥ
        ((generatorFinset (Q := Q) G : Set ↥(projectiveQuadric Q)).indicator 1 -
          (((generatorFinset (Q := Q) G).card : ℝ) /
            (Fintype.card ↥(projectiveQuadric Q) : ℝ)) •
            (1 : ↥(projectiveQuadric Q) → ℝ)) =
      ((Nat.card F : ℝ) ^ (r - 1) - 1) •
        ((generatorFinset (Q := Q) G : Set ↥(projectiveQuadric Q)).indicator 1 -
          (((generatorFinset (Q := Q) G).card : ℝ) /
            (Fintype.card ↥(projectiveQuadric Q) : ℝ)) •
            (1 : ↥(projectiveQuadric Q) → ℝ)) := by
  have hcard : 1 < Fintype.card ↥(projectiveQuadric Q) :=
    one_lt_card_projectiveQuadric hQ (by omega)
  have hiff :=
    (orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff (ellipticCollinearityGraph Q)
      (connected_ellipticCollinearityGraph hQ hr)
      (isRegularOfDegree_ellipticCollinearityGraph hQ (by omega))
      (generatorFinset_nonempty hQ (by omega) hG)
      (generatorFinset_ssubset_univ hQ hr hG)).mp
      (orderedAdjPairs_generatorFinset_eq_upper hQ hr hG hcard)
  rwa [secondLargestAdjEigenvalue_ellipticCollinearityGraph hQ hr] at hiff

/-- **Eisfeld / De Bruyn–Suzuki bounds on `ellipticCollinearityGraph Q`** (`2 ≤ r`): explicit
simplified form of `\eqref{eq:Y}` for any vertex subset `Y : Finset ↥(projectiveQuadric Q)`. -/
theorem ellipticCollinearityGraph_orderedAdjPairs_bounds {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) (Y : Finset ↥(projectiveQuadric Q)) :
    (-((Nat.card F : ℝ) ^ r + 1)) * (Y.card : ℝ) +
        (((Nat.card F : ℝ) ^ r + 1) / ((Nat.card F : ℝ) ^ (r + 1) + 1)) *
          (Y.card : ℝ) ^ 2 ≤
      (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ) ∧
    (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ) ≤
      ((Nat.card F : ℝ) ^ (r - 1) - 1) * (Y.card : ℝ) +
        (((Nat.card F : ℝ) ^ (r - 1) - 1) / ((Nat.card F : ℝ) ^ r - 1)) *
          (Y.card : ℝ) ^ 2 := by
  classical
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  cases nonempty_fintype ↥(projectiveQuadric Q)
  have hcard := one_lt_card_projectiveQuadric hQ (by omega)
  obtain ⟨hlo, hhi⟩ := orderedAdjPairs_bounds_of_isRegularOfDegree (ellipticCollinearityGraph Q)
    (connected_ellipticCollinearityGraph hQ hr)
    (isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)) hcard Y
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [leastAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard, card_projectiveQuadric_eq hQ,
    sub_least_div_card_eq hq hr] at hlo
  rw [secondLargestAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard,
    card_projectiveQuadric_eq hQ, sub_secondLargest_div_card_eq hq hr] at hhi
  exact ⟨by simpa using hlo, by simpa using hhi⟩

/-- **Forward lower-bound characterization**: if `2 ≤ r` and `Y : Finset ↥(projectiveQuadric Q)`
attains equality in the lower Eisfeld / De Bruyn–Suzuki bound for `ellipticCollinearityGraph Q`,
then `Subtype.val '' (Y : Set ↥(projectiveQuadric Q))` is an `m`-ovoid of `Q` for some `m : ℕ`. -/
theorem isMOvoid_of_leastAdjEigenvalue_mul_add_eq_orderedAdjPairs {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q))
    {Y : Finset ↥(projectiveQuadric Q)}
    (heq : leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard * (Y.card : ℝ) +
        (((Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1) : ℕ) : ℝ) -
            leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard) /
          (Fintype.card ↥(projectiveQuadric Q) : ℝ) * (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ)) :
    ∃ m : ℕ, IsMOvoid Q (Subtype.val '' (Y : Set ↥(projectiveQuadric Q))) m := by
  classical
  let O_Y : Set (ℙ F V) := Subtype.val '' (Y : Set ↥(projectiveQuadric Q))
  have hO_sub : O_Y ⊆ projectiveQuadric Q := by rintro _ ⟨x, _, rfl⟩; exact x.2
  by_cases hY0 : Y = ∅
  · rw [hY0]; exact ⟨0, by simpa only [Finset.coe_empty, Set.image_empty] using isMOvoid_empty Q⟩
  · by_cases hYu : Y = Finset.univ
    · rw [hYu]
      change ∃ m, IsMOvoid Q (Subtype.val ''
        ((Finset.univ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q))) m
      rw [image_val_univ Q]
      exact ⟨generatorPointCard (Nat.card F) r, isMOvoid_projectiveQuadric hQ⟩
    · have hYne := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYss := Finset.ssubset_univ_iff.mpr hYu
      let G := ellipticCollinearityGraph Q
      let θlo : ℝ := -((Nat.card F : ℝ) ^ r + 1)
      let θhi : ℝ := (Nat.card F : ℝ) ^ (r - 1) - 1
      let v : ℝ := Fintype.card ↥(projectiveQuadric Q)
      let z_Y : ↥(projectiveQuadric Q) → ℝ :=
        (Y : Set ↥(projectiveQuadric Q)).indicator 1 -
          ((Y.card : ℝ) / v) • (1 : ↥(projectiveQuadric Q) → ℝ)
      have hz_eig : G.adjMatrix ℝ *ᵥ z_Y = θlo • z_Y := by
        have hiff := (leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff G
          (connected_ellipticCollinearityGraph hQ hr)
          (isRegularOfDegree_ellipticCollinearityGraph hQ (by omega)) hYne hYss).mp heq
        rw [leastAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard] at hiff
        exact hiff
      have hq : 2 ≤ Nat.card F := Finite.one_lt_card
      have hθne : θlo ≠ θhi := by
        have hp1 : (0 : ℝ) < (Nat.card F : ℝ) ^ r := by positivity
        have hp2 := two_le_real_pow_pred hq hr
        dsimp [θlo, θhi]; linarith
      have hv_ne : v ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hinter_eq : ∀ G_sub : Projectivization.Subspace F V, IsQuadricGenerator Q G_sub →
          ((Y ∩ generatorFinset (Q := Q) G_sub).card : ℝ) =
            (Y.card : ℝ) * (generatorPointCard (Nat.card F) r : ℝ) / v := fun G_sub hG ↦ by
        let Y_G := generatorFinset (Q := Q) G_sub
        let w_G : ↥(projectiveQuadric Q) → ℝ :=
          (Y_G : Set ↥(projectiveQuadric Q)).indicator 1 -
            ((Y_G.card : ℝ) / v) • (1 : ↥(projectiveQuadric Q) → ℝ)
        have hw_eig : G.adjMatrix ℝ *ᵥ w_G = θhi • w_G := by
          dsimp only [w_G, v, θhi, Y_G]
          exact adjMatrix_mulVec_generatorFinset_eq hQ hr hG
        have hcomm : (G.adjMatrix ℝ *ᵥ z_Y) ⬝ᵥ w_G = z_Y ⬝ᵥ (G.adjMatrix ℝ *ᵥ w_G) := by
          rw [dotProduct_comm (G.adjMatrix ℝ *ᵥ z_Y) w_G,
            (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm]
        rw [hz_eig, hw_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcomm
        have hdot0 : z_Y ⬝ᵥ w_G = 0 := by
          by_contra hnz; exact hθne (mul_right_cancel₀ hnz hcomm)
        let χ_Y : ↥(projectiveQuadric Q) → ℝ :=
          (Y : Set ↥(projectiveQuadric Q)).indicator (1 : ↥(projectiveQuadric Q) → ℝ)
        let χ_G : ↥(projectiveQuadric Q) → ℝ :=
          (Y_G : Set ↥(projectiveQuadric Q)).indicator (1 : ↥(projectiveQuadric Q) → ℝ)
        have hdot_inter : χ_Y ⬝ᵥ χ_G = ((Y ∩ Y_G).card : ℝ) := by
          simp only [dotProduct, χ_Y, χ_G, Set.indicator_apply, Pi.one_apply, Finset.mem_coe]
          calc ∑ x : ↥(projectiveQuadric Q),
              (if x ∈ Y then (1 : ℝ) else 0) * (if x ∈ Y_G then 1 else 0)
              = ∑ x : ↥(projectiveQuadric Q), if x ∈ Y ∩ Y_G then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                by_cases hx1 : x ∈ Y <;> by_cases hx2 : x ∈ Y_G <;> simp [hx1, hx2]
            _ = ((Y ∩ Y_G).card : ℝ) := by
                simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hdot_Y1 : χ_Y ⬝ᵥ (1 : ↥(projectiveQuadric Q) → ℝ) = (Y.card : ℝ) := by
          simp [dotProduct, χ_Y, Set.indicator_apply, Finset.sum_ite_mem]
        have hdot_1G : (1 : ↥(projectiveQuadric Q) → ℝ) ⬝ᵥ χ_G = (Y_G.card : ℝ) := by
          simp [dotProduct, χ_G, Set.indicator_apply, Finset.sum_ite_mem]
        have hdot_11 :
            (1 : ↥(projectiveQuadric Q) → ℝ) ⬝ᵥ (1 : ↥(projectiveQuadric Q) → ℝ) = v := by
          simp [dotProduct, v]
        have hexp : z_Y ⬝ᵥ w_G =
            χ_Y ⬝ᵥ χ_G - (Y_G.card : ℝ) / v * (χ_Y ⬝ᵥ (1 : ↥(projectiveQuadric Q) → ℝ)) -
            (Y.card : ℝ) / v * ((1 : ↥(projectiveQuadric Q) → ℝ) ⬝ᵥ χ_G) +
            (Y.card : ℝ) / v * ((Y_G.card : ℝ) / v) *
              ((1 : ↥(projectiveQuadric Q) → ℝ) ⬝ᵥ (1 : ↥(projectiveQuadric Q) → ℝ)) := by
          change (χ_Y - ((Y.card : ℝ) / v) • (1 : ↥(projectiveQuadric Q) → ℝ)) ⬝ᵥ
              (χ_G - ((Y_G.card : ℝ) / v) • (1 : ↥(projectiveQuadric Q) → ℝ)) = _
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [hdot0, hdot_inter, hdot_Y1, hdot_1G, hdot_11, generatorFinset_card hQ hG] at hexp
        have halg : ((Y ∩ Y_G).card : ℝ) -
            (Y.card : ℝ) * (generatorPointCard (Nat.card F) r : ℝ) / v = 0 := by
          have h : (Y.card : ℝ) * (generatorPointCard (Nat.card F) r : ℝ) / v =
              (generatorPointCard (Nat.card F) r : ℝ) / v * (Y.card : ℝ) +
                (Y.card : ℝ) / v * (generatorPointCard (Nat.card F) r : ℝ) -
                (Y.card : ℝ) / v * ((generatorPointCard (Nat.card F) r : ℝ) / v) * v := by
            field_simp [hv_ne]; ring
          linarith
        exact sub_eq_zero.mp halg
      have hinter_ncard : ∀ G_sub : Projectivization.Subspace F V,
          ((G_sub : Set (ℙ F V)) ∩ O_Y).ncard = (Y ∩ generatorFinset (Q := Q) G_sub).card := by
        intro G_sub
        have himg : Subtype.val '' ((Y ∩ generatorFinset (Q := Q) G_sub : Finset _) :
            Set ↥(projectiveQuadric Q)) = (G_sub : Set (ℙ F V)) ∩ O_Y := by
          ext P
          simp only [Set.mem_image, Finset.mem_inter, mem_generatorFinset,
            Set.mem_inter_iff, SetLike.mem_coe, O_Y]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨P, hPQ⟩, ⟨hP_Y, hP_G⟩, rfl⟩
            exact ⟨hP_G, ⟨P, hPQ⟩, hP_Y, rfl⟩
          · rintro ⟨hP_G, ⟨P, hPQ⟩, hP_Y, rfl⟩
            exact ⟨⟨P, hPQ⟩, ⟨hP_Y, hP_G⟩, rfl⟩
        rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      obtain ⟨W₀, hWTI₀, hWdim₀⟩ := hQ.exists_totallyIsotropic
      let G₀ : Projectivization.Subspace F V := W₀.projectivization
      have hG₀ : IsQuadricGenerator Q G₀ := by
        rw [isQuadricGenerator_iff, maximal_isTotallyIsotropic_iff_finrank_eq hQ,
          Subspace.submodule.apply_symm_apply]
        exact ⟨hWTI₀, hWdim₀⟩
      refine ⟨((G₀ : Set (ℙ F V)) ∩ O_Y).ncard, hO_sub, fun G_sub hG ↦ ?_⟩
      apply Nat.cast_injective (R := ℝ)
      rw [hinter_ncard G_sub, hinter_ncard G₀, hinter_eq G_sub hG, hinter_eq G₀ hG₀]

/-- **Backward lower-bound characterization**: if `2 ≤ r` and
`Subtype.val '' (Y : Set ↥(projectiveQuadric Q))` is an `m`-ovoid of `Q`, then `Y` attains equality
in the lower Eisfeld / De Bruyn–Suzuki bound for `ellipticCollinearityGraph Q`. -/
theorem leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_of_isMOvoid {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q))
    {Y : Finset ↥(projectiveQuadric Q)} {m : ℕ}
    (hO : IsMOvoid Q (Subtype.val '' (Y : Set ↥(projectiveQuadric Q))) m) :
    leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard * (Y.card : ℝ) +
        (((Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1) : ℕ) : ℝ) -
            leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard) /
          (Fintype.card ↥(projectiveQuadric Q) : ℝ) * (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ) := by
  classical
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  let q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let O_Y : Set (ℙ F V) := Subtype.val '' (Y : Set ↥(projectiveQuadric Q))
  have hY_card : Y.card = m * (q ^ (r + 1) + 1) := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hO.ncard_eq hQ
  rw [leastAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard, card_projectiveQuadric_eq hQ,
    sub_least_div_card_eq hq hr]
  by_cases hY0 : Y = ∅
  · subst hY0; simp
  · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
    have hm1 : 1 ≤ m := hO.one_le_of_mem hQ ⟨u₀, hu₀, rfl⟩
    have hN : orderedAdjPairs (ellipticCollinearityGraph Q) Y =
        Y.card * ((m - 1) * (q ^ r + 1)) := by
      rw [orderedAdjPairs_eq_sum_card_filter]
      have hdeg : ∀ u ∈ Y, (Y.filter ((ellipticCollinearityGraph Q).Adj u)).card =
          (m - 1) * (q ^ r + 1) := fun u hu ↦ by
        have himg : Subtype.val '' ((Y.filter ((ellipticCollinearityGraph Q).Adj u) : Finset _) :
            Set ↥(projectiveQuadric Q)) =
            ((pointPolarHyperplane Q u.1 : Set (ℙ F V)) ∩ O_Y) \ {u.1} := by
          ext P
          simp only [Set.mem_image, Finset.mem_filter, ellipticCollinearityGraph_adj,
            Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, mem_pointPolarHyperplane_iff,
            Set.mem_singleton_iff, O_Y]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨P, hPQ⟩, ⟨hP_Y, hne, hpol⟩, rfl⟩
            exact ⟨⟨hpol, ⟨P, hPQ⟩, hP_Y, rfl⟩, hne.symm⟩
          · rintro ⟨⟨hpol, ⟨P, hPQ⟩, hP_Y, rfl⟩, hne⟩
            exact ⟨⟨P, hPQ⟩, ⟨hP_Y, Ne.symm hne, hpol⟩, rfl⟩
        have huO : u.1 ∈ O_Y := ⟨u, hu, rfl⟩
        have huH : u.1 ∈ (pointPolarHyperplane Q u.1 : Set (ℙ F V)) ∩ O_Y :=
          ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric u.2),
            huO⟩
        rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
          ncard_sdiff_singleton_of_mem huH,
          ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem hQ (by omega) hO huO]
        dsimp only [q]
        omega
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
    rw [hN, hY_card]
    push_cast [hm1]
    have hden : (0 : ℝ) < (q : ℝ) ^ (r + 1) + 1 := by positivity
    field_simp [hden.ne']
    ring

/-- **Lower-bound equality iff `IsMOvoid`** (`2 ≤ r`): a vertex subset
`Y : Finset ↥(projectiveQuadric Q)` attains equality in the lower Eisfeld / De Bruyn–Suzuki bound
for `ellipticCollinearityGraph Q` if and only if `Subtype.val '' (Y : Set ↥(projectiveQuadric Q))`
is an `m`-ovoid of `Q` for some `m : ℕ`. -/
theorem leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid {r : ℕ} {Q : QuadraticForm F V}
    [Fintype ↥(projectiveQuadric Q)] (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    (hcard : 1 < Fintype.card ↥(projectiveQuadric Q))
    (Y : Finset ↥(projectiveQuadric Q)) :
    leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard * (Y.card : ℝ) +
        (((Nat.card F * ellipticQuadricCard (Nat.card F) (r - 1) : ℕ) : ℝ) -
            leastAdjEigenvalue (ellipticCollinearityGraph Q) hcard) /
          (Fintype.card ↥(projectiveQuadric Q) : ℝ) * (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ) ↔
      ∃ m : ℕ, IsMOvoid Q (Subtype.val '' (Y : Set ↥(projectiveQuadric Q))) m :=
  ⟨isMOvoid_of_leastAdjEigenvalue_mul_add_eq_orderedAdjPairs hQ hr hcard,
    fun ⟨_, hO⟩ ↦ leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_of_isMOvoid hQ hr hcard hO⟩

/-- **Explicit simplified lower-bound equality iff `IsMOvoid`** (`2 ≤ r`): without requiring a
`Fintype` instance on `↥(projectiveQuadric Q)`,
`-(q^r + 1) * |Y| + ((q^r + 1) / (q^(r+1) + 1)) * |Y|^2 = orderedAdjPairs Y`
holds if and only if `∃ m, IsMOvoid Q O_Y m`. -/
theorem ellipticCollinearityGraph_lower_eq_iff_isMOvoid {r : ℕ} {Q : QuadraticForm F V}
    (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r) (Y : Finset ↥(projectiveQuadric Q)) :
    (-((Nat.card F : ℝ) ^ r + 1)) * (Y.card : ℝ) +
        (((Nat.card F : ℝ) ^ r + 1) / ((Nat.card F : ℝ) ^ (r + 1) + 1)) *
          (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs (ellipticCollinearityGraph Q) Y : ℝ) ↔
      ∃ m : ℕ, IsMOvoid Q (Subtype.val '' (Y : Set ↥(projectiveQuadric Q))) m := by
  classical
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  cases nonempty_fintype ↥(projectiveQuadric Q)
  have hcard := one_lt_card_projectiveQuadric hQ (by omega)
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [← leastAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard,
    ← sub_least_div_card_eq hq hr,
    ← leastAdjEigenvalue_ellipticCollinearityGraph hQ hr hcard,
    ← card_projectiveQuadric_eq hQ]
  simpa using leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid hQ hr hcard Y

end BoundsAndMOvoid

/-! ### 5. Concrete witness on $Q^-(5, 2)$ -/

section Witness

/-- Concrete characteristic-`2` elliptic quadric $Q^-(5, 2)$ given by
`stdEllipticQuadricForm (K := ZMod 2) 2 1 1`. -/
theorem isEllipticQuadricForm_stdEllipticQuadricForm_two_zmod_two :
    IsEllipticQuadricForm 2 (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) := by
  have han : (anisoBinaryForm (1 : ZMod 2) 1).Anisotropic := by
    intro ⟨z, t⟩ h
    rw [anisoBinaryForm_apply] at h
    fin_cases z <;> fin_cases t <;> revert h <;> decide
  exact isEllipticQuadricForm_stdEllipticQuadricForm 2 (by decide) han

/-- Concrete witness on $Q^-(5, 2)$ (`stdEllipticQuadricForm (K := ZMod 2) 2 1 1`) verifying
SRG parameters `(27, 10, 1, 5)`, `10`-regularity, connectedness, exact extremal nontrivial
eigenvalues `θ⁺ = 1` and `θ⁻ = -5`, a generator clique of size `3` with `6` ordered adjacent pairs
giving a `1`-eigenvector, and empty/full `IsMOvoid` lower-bound equality witnesses. -/
theorem collinearityGraph_witness_stdEllipticQuadricForm_zmod_two :
    let Q := stdEllipticQuadricForm (K := ZMod 2) 2 1 1
    let G := ellipticCollinearityGraph Q
    ∃ (instF : Fintype ↥(projectiveQuadric Q)) (instD : DecidableRel G.Adj),
      let _ := instF
      let _ := instD
      let hcard : 1 < Fintype.card ↥(projectiveQuadric Q) :=
        one_lt_card_projectiveQuadric isEllipticQuadricForm_stdEllipticQuadricForm_two_zmod_two
          (by decide)
      IsEllipticQuadricForm 2 Q ∧
        Fintype.card ↥(projectiveQuadric Q) = 27 ∧
        G.IsSRGWith 27 10 1 5 ∧
        G.IsRegularOfDegree 10 ∧
        G.Connected ∧
        secondLargestAdjEigenvalue G hcard = 1 ∧
        leastAdjEigenvalue G hcard = -5 ∧
        (∃ Y_G : Finset ↥(projectiveQuadric Q),
          Y_G.card = 3 ∧ orderedAdjPairs G Y_G = 6 ∧
          G.adjMatrix ℝ *ᵥ
              ((Y_G : Set ↥(projectiveQuadric Q)).indicator 1 -
                ((Y_G.card : ℝ) / (27 : ℝ)) • (1 : ↥(projectiveQuadric Q) → ℝ)) =
            (1 : ℝ) •
              ((Y_G : Set ↥(projectiveQuadric Q)).indicator 1 -
                ((Y_G.card : ℝ) / (27 : ℝ)) • (1 : ↥(projectiveQuadric Q) → ℝ))) ∧
        (IsMOvoid Q (Subtype.val ''
            ((∅ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q))) 0 ∧
          (-5 : ℝ) * ((∅ : Finset ↥(projectiveQuadric Q)).card : ℝ) +
              ((10 : ℝ) - (-5)) / (27 : ℝ) *
                ((∅ : Finset ↥(projectiveQuadric Q)).card : ℝ) ^ 2 =
            (orderedAdjPairs G ∅ : ℝ)) ∧
        (IsMOvoid Q (Subtype.val ''
            ((Finset.univ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q))) 3 ∧
          (-5 : ℝ) * ((Finset.univ : Finset ↥(projectiveQuadric Q)).card : ℝ) +
              ((10 : ℝ) - (-5)) / (27 : ℝ) *
                ((Finset.univ : Finset ↥(projectiveQuadric Q)).card : ℝ) ^ 2 =
            (orderedAdjPairs G Finset.univ : ℝ)) := by
  classical
  intro Q G
  have hQ := isEllipticQuadricForm_stdEllipticQuadricForm_two_zmod_two
  obtain ⟨_, _, _⟩ := finite_projective_context hQ
  cases nonempty_fintype ↥(projectiveQuadric Q)
  refine ⟨‹_›, Classical.decRel _, ?_⟩
  let hcard : 1 < Fintype.card ↥(projectiveQuadric Q) :=
    one_lt_card_projectiveQuadric hQ (by decide)
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hk0 : ellipticQuadricCard 2 0 = 0 := by simp
  have hk1 : ellipticQuadricCard 2 1 = 5 := by decide
  have hk2 : ellipticQuadricCard 2 2 = 27 := by decide
  have hg2 : generatorPointCard 2 2 = 3 := by decide
  have hVcard : Fintype.card ↥(projectiveQuadric Q) = 27 := by
    rw [card_projectiveQuadric_eq hQ, hq, hk2]
  have hsrg : G.IsSRGWith 27 10 1 5 := by
    simpa [hq, hk0, hk1, hk2] using isSRGWith_ellipticCollinearityGraph hQ (by decide)
  have hθhi : secondLargestAdjEigenvalue G hcard = 1 := by
    rw [secondLargestAdjEigenvalue_ellipticCollinearityGraph hQ (by decide) hcard, hq]; norm_num
  have hθlo : leastAdjEigenvalue G hcard = -5 := by
    rw [leastAdjEigenvalue_ellipticCollinearityGraph hQ (by decide) hcard, hq]; norm_num
  obtain ⟨W, hWTI, hWdim⟩ := hQ.exists_totallyIsotropic
  let G_sub : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2) := W.projectivization
  have hG_gen : IsQuadricGenerator Q G_sub := by
    rw [isQuadricGenerator_iff, maximal_isTotallyIsotropic_iff_finrank_eq hQ,
      Subspace.submodule.apply_symm_apply]
    exact ⟨hWTI, hWdim⟩
  have hYG_card : (generatorFinset (Q := Q) G_sub).card = 3 := by
    rw [generatorFinset_card hQ hG_gen, hq, hg2]
  have hYG_pairs : orderedAdjPairs G (generatorFinset (Q := Q) G_sub) = 6 := by
    rw [orderedAdjPairs_generatorFinset hQ hG_gen, hq, hg2]
  have hYG_eig : G.adjMatrix ℝ *ᵥ
      ((generatorFinset (Q := Q) G_sub : Set ↥(projectiveQuadric Q)).indicator 1 -
        (((generatorFinset (Q := Q) G_sub).card : ℝ) / (27 : ℝ)) •
          (1 : ↥(projectiveQuadric Q) → ℝ)) =
      (1 : ℝ) • ((generatorFinset (Q := Q) G_sub : Set ↥(projectiveQuadric Q)).indicator 1 -
        (((generatorFinset (Q := Q) G_sub).card : ℝ) / (27 : ℝ)) •
          (1 : ↥(projectiveQuadric Q) → ℝ)) := by
    have h := adjMatrix_mulVec_generatorFinset_eq hQ (by decide) hG_gen
    rw [hq, hVcard] at h
    norm_num at h
    simpa [Q, G] using h
  have hO₀ : IsMOvoid Q (Subtype.val ''
      ((∅ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q))) 0 := by
    simpa only [Finset.coe_empty, Set.image_empty] using isMOvoid_empty Q
  have hO₃ : IsMOvoid Q (Subtype.val ''
      ((Finset.univ : Finset ↥(projectiveQuadric Q)) : Set ↥(projectiveQuadric Q))) 3 := by
    rw [image_val_univ Q]
    simpa [hq, hg2] using isMOvoid_projectiveQuadric hQ
  have h10 : ((2 * 5 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
  have heq0 : (-5 : ℝ) * ((∅ : Finset ↥(projectiveQuadric Q)).card : ℝ) +
      ((10 : ℝ) - (-5)) / (27 : ℝ) * ((∅ : Finset ↥(projectiveQuadric Q)).card : ℝ) ^ 2 =
      (orderedAdjPairs G ∅ : ℝ) := by
    have h :=
      (leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid hQ (by decide) hcard ∅).mpr
        ⟨0, hO₀⟩
    rwa [hθlo, hVcard, hq, hk1, h10] at h
  have heqU : (-5 : ℝ) * ((Finset.univ : Finset ↥(projectiveQuadric Q)).card : ℝ) +
      ((10 : ℝ) - (-5)) / (27 : ℝ) *
        ((Finset.univ : Finset ↥(projectiveQuadric Q)).card : ℝ) ^ 2 =
      (orderedAdjPairs G Finset.univ : ℝ) := by
    have h :=
      (leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff_isMOvoid hQ (by decide) hcard
        Finset.univ).mpr ⟨3, hO₃⟩
    rwa [hθlo, hVcard, hq, hk1, h10] at h
  exact ⟨hQ, hVcard, hsrg, hsrg.regular, connected_ellipticCollinearityGraph hQ (by decide),
    hθhi, hθlo, ⟨generatorFinset (Q := Q) G_sub, hYG_card, hYG_pairs, hYG_eig⟩,
    ⟨hO₀, heq0⟩, ⟨hO₃, heqU⟩⟩

end Witness

end Papers.arxiv_2111_07350
