module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Saucan, "Hypernetworks: From Posets to
   Geometry", arXiv:2101.06429, https://arxiv.org/abs/2101.06429. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Order.Interval.ShellablePoset
public import Papers.arxiv_2101_06429.Posets
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Complexes, Combinatorial Euler Characteristic, and Barycentric Subdivision

Formalization of Section 2.3 ("Simplicial Complexes and the Euler Characteristic") of Emil
Saucan, *Hypernetworks: From Posets to Geometry* (`arXiv:2101.06429`).

Using chains `p_0 < p_1 < ... < p_m` (`TauCeti.AbstractSimplicialComplex.orderComplex P`) instead
of covering chains `p_0 ⋖ p_1 ⋖ ... ⋖ p_m` yields a genuine simplicial complex `Δ(P)` whose
combinatorial and CW Euler characteristics coincide (`posetEulerChar`, `posetEulerChar_eq_cw`).
We also formalize the graded combinatorial Euler characteristic `gradedEulerChar` (`χ_g`), prove
that in general `χ_g(P) ≠ χ(P)` even on finite ranked posets, establish that on the face poset
`TauCeti.SetLike.Face K` of any finite abstract simplicial complex `K` the order complex is
`barycentricSubdivision K` and all three Euler characteristics agree (`χ(Face K) = χ(K) =
χ_g(Face K)`), and formalize the `2`-skeleton `(orderComplex P).skeleton 2`.

## Main declarations

- `Papers.arxiv_2101_06429.posetEulerChar`,
  `Papers.arxiv_2101_06429.posetEulerChar_eq_cw`,
  `Papers.arxiv_2101_06429.posetEulerChar_eq_alternating`: order complex Euler characteristic,
  equivalence with the CW Euler characteristic of `Realization (orderComplex P)`, and alternating
  chain-count expansion.
- `Papers.arxiv_2101_06429.gradedEulerChar`,
  `Papers.arxiv_2101_06429.exists_gradedEulerChar_ne_posetEulerChar`: combinatorial graded
  Euler characteristic `χ_g(P)` and finite ranked poset witness where `χ_g(P) ≠ χ(P)`.
- `Papers.arxiv_2101_06429.face_poset_isRanked`,
  `Papers.arxiv_2101_06429.orderComplex_face_eq_barycentricSubdivision`,
  `Papers.arxiv_2101_06429.posetEulerChar_face_eq_eulerChar`,
  `Papers.arxiv_2101_06429.gradedEulerChar_face_eq_eulerChar`: face-poset invariance and
  agreement of `χ(Δ(Face K))`, `χ_g(Face K)`, and `χ(K)` for finite simplicial complexes.
- `Papers.arxiv_2101_06429.orderComplexTwoSkeleton`,
  `Papers.arxiv_2101_06429.mem_orderComplexTwoSkeleton_iff`,
  `Papers.arxiv_2101_06429.triple_mem_orderComplexTwoSkeleton`: `2`-skeleton of the order
  complex of a finite poset.
- `Papers.arxiv_2101_06429.Hypernetwork.eulerChar_models_eq`,
  `Papers.arxiv_2101_06429.Hypernetwork.sampleHypernetwork_eulerChar_eq_one`: invariance of the
  Euler characteristic across hypernetwork poset, order-complex, graded, simplicial, supported,
  and CW models, and evaluation on `sampleHypernetwork`.

## Source correspondence

- `main.tex` (§2.3, lines 157–191):
  - Repaired order complex `Δ(P)` (line 157): `TauCeti.AbstractSimplicialComplex.orderComplex P`,
    `mem_orderComplex_iff_strict_chain`.
  - `` (lines 159–165): `posetEulerChar`, `posetEulerChar_eq_cw`,
    `posetEulerChar_eq_alternating`.
  - `` (lines 174–178): `gradedEulerChar`.
  - Separation `χ_g ≠ χ` vs coincidence on simplicial complexes & hypernetwork model invariance
    (lines 180–186): `exists_gradedEulerChar_ne_posetEulerChar`,
    `posetEulerChar_face_eq_eulerChar`, `gradedEulerChar_face_eq_eulerChar`,
    `posetEulerChar_orderIso_eq`, `Hypernetwork.eulerChar_models_eq`.
  - `2`-skeleton `Δ^2(P)` (lines 189–190): `orderComplexTwoSkeleton`.

## Formalization Notes

- `main.tex` line 157 defines simplices of `Δ(P)` via covering chains `p_0 ⋖ ... ⋖ p_m`, which
  fails downward closure under taking nonempty faces (`Fin 3` gives `{0, 1, 2}` as a simplex
  without `{0, 2}`); repaired here by `TauCeti.AbstractSimplicialComplex.orderComplex P`. See
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
- `main.tex` line 189 writes `\Delta(\mathcal{P}^2)` as a typo for the `2`-skeleton
  `\Delta^2(\mathcal{P})` introduced earlier on the same line.
-/

@[expose] public section

namespace Papers.arxiv_2101_06429

open TauCeti TauCeti.AbstractSimplicialComplex TauCeti.SetLike

section OrderComplexEulerChar

/-- The *order-complex Euler characteristic* `χ(P) = χ(Δ(P))` of a poset `P`. -/
noncomputable def posetEulerChar (P : Type*) [PartialOrder P] : ℤ :=
  (orderComplex P).eulerChar

/-- Definitional unfolding of `posetEulerChar`. -/
lemma posetEulerChar_def (P : Type*) [PartialOrder P] :
    posetEulerChar P = (orderComplex P).eulerChar := rfl

/-- On any finite poset `P`, `orderComplex P` has finitely many faces. -/
theorem finite_faces_orderComplex {P : Type*} [PartialOrder P] [Finite P] :
    (orderComplex P).faces.Finite := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  exact Set.toFinite _

/-- On any finite poset `P`, `posetEulerChar P` equals the topological CW Euler characteristic of
its geometric realization `_root_.AbstractSimplicialComplex.Realization (orderComplex P)`. -/
theorem posetEulerChar_eq_cw (P : Type*) [PartialOrder P] [Finite P] :
    @TauCeti.eulerChar (_root_.AbstractSimplicialComplex.Realization (orderComplex P)) inferInstance
      (_root_.AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces
        (finite_faces_orderComplex (P := P))) = posetEulerChar P :=
  _root_.AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar_of_finite
    (finite_faces_orderComplex (P := P))

section WithPoset

variable {P : Type*} [PartialOrder P]

/-- A finite set `σ : Finset P` is a face of `orderComplex P` iff it is nonempty and every pair of
distinct elements in `σ` is strictly comparable (`p < q ∨ q < p`). -/
theorem mem_orderComplex_iff_strict_chain {σ : Finset P} :
    σ ∈ orderComplex P ↔ σ.Nonempty ∧ IsChain (· < ·) (σ : Set P) := by
  rw [mem_orderComplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h _ hp _ hq hne ↦ ?_, fun h _ hp _ hq hne ↦ ?_⟩
  · exact (h hp hq hne).imp (fun le ↦ lt_of_le_of_ne le hne)
      (fun le ↦ lt_of_le_of_ne le hne.symm)
  · exact (h hp hq hne).imp le_of_lt le_of_lt

/-- Alternating chain-count formula for `posetEulerChar P` over `k < Nat.card P`. -/
theorem posetEulerChar_eq_alternating [Finite P] :
    posetEulerChar P =
      ∑ k ∈ Finset.range (Nat.card P), (-1 : ℤ) ^ k * ((orderComplex P).faceCount k : ℤ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rw [posetEulerChar_def, Nat.card_eq_fintype_card]
  exact _root_.AbstractSimplicialComplex.eulerChar_eq_sum_faceCount
    (finite_faces_orderComplex (P := P)) fun σ _ ↦ Finset.card_le_univ σ

/-- Order-isomorphic finite posets have equal order-complex Euler characteristics. -/
theorem posetEulerChar_orderIso_eq {Q : Type*} [PartialOrder Q] [Finite P] [Finite Q]
    (e : P ≃o Q) : posetEulerChar P = posetEulerChar Q := by
  classical
  have hmap : (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex :=
    Order.OrderIso.map_orderComplex e
  have hbij :
      (∑ σ ∈ (finite_faces_orderComplex (P := P)).toFinset, (-1 : ℤ) ^ (σ.card + 1)) =
        ∑ τ ∈ (finite_faces_orderComplex (P := Q)).toFinset, (-1 : ℤ) ^ (τ.card + 1) := by
    refine Finset.sum_bij (fun σ _ ↦ σ.image e) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Set.Finite.mem_toFinset] at hσ ⊢
      change σ.image e ∈ (orderComplex Q).toPreAbstractSimplicialComplex
      rw [← hmap, _root_.PreAbstractSimplicialComplex.mem_map_iff]
      exact ⟨σ, hσ, rfl⟩
    · intro σ₁ _ σ₂ _ hEq
      exact Finset.image_injective e.injective hEq
    · intro τ hτ
      rw [Set.Finite.mem_toFinset] at hτ
      change τ ∈ (orderComplex Q).toPreAbstractSimplicialComplex at hτ
      rw [← hmap, _root_.PreAbstractSimplicialComplex.mem_map_iff] at hτ
      obtain ⟨σ, hσ, hEq⟩ := hτ
      exact ⟨σ, (Set.Finite.mem_toFinset _).mpr hσ, hEq⟩
    · intro σ _
      rw [Finset.card_image_of_injective _ e.injective]
  rw [posetEulerChar_def, posetEulerChar_def,
    _root_.AbstractSimplicialComplex.eulerChar_def,
    _root_.AbstractSimplicialComplex.eulerChar_def,
    _root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset
      (finite_faces_orderComplex (P := P)),
    _root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset
      (finite_faces_orderComplex (P := Q)),
    hbij]

end WithPoset

end OrderComplexEulerChar

section GradedEulerChar

/-- The combinatorial *graded Euler characteristic*
`χ_g(P) = ∑ j ∈ Finset.range (r(P) + 1), (-1)^j * F_j` of a ranked poset `P`. -/
noncomputable def gradedEulerChar (P : Type*) [PartialOrder P] (hP : IsRanked P) : ℤ :=
  ∑ j ∈ Finset.range (posetRank P hP + 1), (-1 : ℤ) ^ j * (rankLevelCard P hP j : ℤ)

/-- Definitional unfolding of `gradedEulerChar`. -/
lemma gradedEulerChar_def (P : Type*) [PartialOrder P] (hP : IsRanked P) :
    gradedEulerChar P hP =
      ∑ j ∈ Finset.range (posetRank P hP + 1), (-1 : ℤ) ^ j * (rankLevelCard P hP j : ℤ) := rfl

/-- In a finite ranked poset `P`, `gradedEulerChar P hP` can be written as a sum over `P` of
`(-1)^(rankFunction P hP p)`. -/
theorem gradedEulerChar_eq_sum_neg_one_pow (P : Type*) [PartialOrder P] [Finite P]
    (hP : IsRanked P) :
    gradedEulerChar P hP =
      ∑ᶠ p : P, (-1 : ℤ) ^ (rankFunction P hP p) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rw [gradedEulerChar_def, finsum_eq_sum_of_fintype]
  have hmaps : ∀ p ∈ (Finset.univ : Finset P),
      rankFunction P hP p ∈ Finset.range (posetRank P hP + 1) := fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (rankFunction_le_posetRank P hP p))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p : P ↦ (-1 : ℤ) ^ (rankFunction P hP p))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ p ∈ Finset.univ.filter (fun p : P ↦ rankFunction P hP p = j),
      (-1 : ℤ) ^ (rankFunction P hP p) = (-1 : ℤ) ^ j := fun p hp ↦ by
    rw [(Finset.mem_filter.mp hp).2]
  have hcard : rankLevelCard P hP j =
      (Finset.univ.filter fun p : P ↦ rankFunction P hP p = j).card := by
    rw [rankLevelCard_def, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [rankLevel_def]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]

/-- Separation witness: on `Fin 2` (`0 < 1`), which is a finite ranked poset of rank `1`,
`χ_g(Fin 2) = 1 - 1 = 0` whereas `χ(Fin 2) = χ(Δ(Fin 2)) = 1` (since `Δ(Fin 2)` is a `1`-simplex,
which has `2` vertices and `1` edge). -/
theorem exists_gradedEulerChar_ne_posetEulerChar :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (hP : IsRanked P),
      gradedEulerChar P hP ≠ posetEulerChar P := by
  have hr : IsRankFunction (fun x : Fin 2 ↦ (x : ℕ)) := by
    refine ⟨fun q hq ↦ ?_, fun q p hqp ↦ ?_⟩
    · fin_cases q
      · rfl
      · exact False.elim (not_lt_of_ge (hq (Fin.zero_lt_one.le)) Fin.zero_lt_one)
    · fin_cases q <;> fin_cases p
      · exact False.elim (lt_irrefl _ hqp.lt)
      · rfl
      · exact False.elim (not_lt_of_ge (le_of_lt hqp.lt) (by decide : (0 : Fin 2) < 1))
      · exact False.elim (lt_irrefl _ hqp.lt)
  have hranked : IsRanked (Fin 2) := ⟨fun x ↦ x.val, hr⟩
  have hrf : rankFunction (Fin 2) hranked = fun x ↦ x.val :=
    rankFunction_eq_of_isRankFunction (Fin 2) hranked hr
  have hchi_g : gradedEulerChar (Fin 2) hranked = 0 := by
    rw [gradedEulerChar_eq_sum_neg_one_pow, finsum_eq_sum_of_fintype, Fin.sum_univ_two, hrf]
    norm_num
  have hchi_delta : posetEulerChar (Fin 2) = 1 := by
    rw [posetEulerChar_def, _root_.AbstractSimplicialComplex.eulerChar_def, orderComplex_eq_top,
      show (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex =
        _root_.PreAbstractSimplicialComplex.simplex Finset.univ by
          ext σ
          change σ ∈ (⊤ : AbstractSimplicialComplex (Fin 2)) ↔
            σ ∈ _root_.PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2))
          rw [TauCeti.AbstractSimplicialComplex.mem_top_iff,
            _root_.PreAbstractSimplicialComplex.mem_simplex]
          simp [Finset.subset_univ],
      _root_.PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty]
  refine ⟨Fin 2, inferInstance, inferInstance, hranked, ?_⟩
  rw [hchi_g, hchi_delta]
  decide

end GradedEulerChar

section FacePosetInvariance

variable {ι : Type*}

private lemma face_lt_iff {K : AbstractSimplicialComplex ι} {σ τ : Face K} :
    σ < τ ↔ σ.1 ⊂ τ.1 := by
  rw [lt_iff_le_and_ne, face_le_iff, ne_eq, Subtype.ext_iff, Finset.ssubset_iff_subset_ne]

/-- On the face poset `Face K` of an abstract simplicial complex `K`, `σ ⋖ τ` holds iff
`σ ⊂ τ` and `τ.1.card = σ.1.card + 1`. -/
theorem covBy_face_iff {K : AbstractSimplicialComplex ι} {σ τ : Face K} :
    σ ⋖ τ ↔ σ.1 ⊂ τ.1 ∧ τ.1.card = σ.1.card + 1 := by
  classical
  constructor
  · intro hcov
    have hlt : σ.1 ⊂ τ.1 := face_lt_iff.mp hcov.lt
    obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset hlt
    have heq : τ.1.erase x = σ.1 := by
      have hsub : σ.1 ⊆ τ.1.erase x := Finset.subset_erase.mpr ⟨hlt.le, hxσ⟩
      have hmemK : τ.1.erase x ∈ K := by
        apply (K.isRelLowerSet_faces τ.2).2 (Finset.erase_subset x τ.1)
        exact Finset.Nonempty.mono hsub (K.isRelLowerSet_faces σ.2).1
      let ω : Face K := ⟨τ.1.erase x, hmemK⟩
      have hσω : σ ≤ ω := face_le_iff.mpr hsub
      have hωτ : ω < τ := face_lt_iff.mpr (Finset.erase_ssubset hxτ)
      exact congrArg Subtype.val (hσω.eq_of_not_lt (fun hlt' ↦ hcov.2 hlt' hωτ)).symm
    refine ⟨hlt, ?_⟩
    rw [← heq, Finset.card_erase_add_one hxτ]
  · intro ⟨hsub, hcard⟩
    refine covBy_iff_lt_and_not_exists_between.mpr ⟨face_lt_iff.mpr hsub, ?_⟩
    rintro ⟨ω, hσω, hωτ⟩
    have hc1 : σ.1.card < ω.1.card := Finset.card_lt_card (face_lt_iff.mp hσω)
    have hc2 : ω.1.card < τ.1.card := Finset.card_lt_card (face_lt_iff.mp hωτ)
    omega

/-- Minimal elements of the face poset `Face K` are precisely the `0`-simplices (cardinality `1`).
-/
theorem isMin_face_iff_card_eq_one {K : AbstractSimplicialComplex ι} {σ : Face K} :
    IsMin σ ↔ σ.1.card = 1 := by
  classical
  constructor
  · intro hmin
    have hpos : 0 < σ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
    by_contra hne
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces σ.2).1
    let vface : Face K := ⟨{v}, K.singleton_mem v⟩
    have hle : vface ≤ σ := face_le_iff.mpr (Finset.singleton_subset_iff.mpr hv)
    have hσv : σ ≤ vface := hmin hle
    have hc := Finset.card_le_card (face_le_iff.mp hσv)
    rw [Finset.card_singleton] at hc
    omega
  · intro hc τ hle
    exact face_le_iff.mpr (Finset.eq_of_subset_of_card_le (face_le_iff.mp hle)
      (by rw [hc]; exact Finset.card_pos.mpr (K.isRelLowerSet_faces τ.2).1)).ge

/-- The dimension function `σ ↦ σ.1.card - 1` is a valid rank function on `Face K`. -/
theorem isRankFunction_face_dim (K : AbstractSimplicialComplex ι) :
    IsRankFunction (fun σ : Face K ↦ σ.1.card - 1) := by
  refine ⟨fun q hq ↦ ?_, fun q p hqp ↦ ?_⟩
  · have hc : q.1.card = 1 := isMin_face_iff_card_eq_one.mp hq
    dsimp only
    rw [hc]
  · obtain ⟨_, hc⟩ := covBy_face_iff.mp hqp
    have hpos : 0 < q.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces q.2).1
    dsimp only
    omega

/-- The face poset `Face K` of any abstract simplicial complex `K` is ranked. -/
theorem face_poset_isRanked (K : AbstractSimplicialComplex ι) : IsRanked (Face K) :=
  ⟨fun σ ↦ σ.1.card - 1, isRankFunction_face_dim K⟩

/-- For any finite complex `K`, the canonical rank function on `Face K` equals `σ ↦ σ.1.card - 1`.
-/
theorem rankFunction_face_eq_dim {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    rankFunction (Face K) (face_poset_isRanked K) = fun σ : Face K ↦ σ.1.card - 1 := by
  have : Finite (Face K) := hK
  exact rankFunction_eq_of_isRankFunction (Face K) (face_poset_isRanked K)
    (isRankFunction_face_dim K)

/-- The order complex `orderComplex (Face K)` of the face poset of `K` equals the first
barycentric subdivision `barycentricSubdivision K.toPreAbstractSimplicialComplex`. -/
theorem orderComplex_face_eq_barycentricSubdivision (K : AbstractSimplicialComplex ι) :
    orderComplex (Face K) =
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex :=
  rfl

/-- Topological and combinatorial invariance (`eq:CHI-Delta` + `barycentricSubdivision`): for any
finite abstract simplicial complex `K`, `χ(Face K) = χ(Δ(Face K)) = χ(K)` (both via CW realization
homeomorphism and directly combinatorially). -/
theorem posetEulerChar_face_eq_eulerChar (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    posetEulerChar (Face K) = K.eulerChar := by
  have : Finite (Face K) := hK
  have hfinSub :
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).faces.Finite :=
    finite_faces_orderComplex (P := Face K)
  have : Finite (Face (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) := hfinSub
  have heq1 := _root_.AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex)
  have heq2 := _root_.AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar K
  have hcw :
      TauCeti.eulerChar (_root_.AbstractSimplicialComplex.Realization
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K.toPreAbstractSimplicialComplex)) =
        TauCeti.eulerChar (_root_.AbstractSimplicialComplex.Realization K) :=
    (_root_.AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).eulerChar_eq
  rw [posetEulerChar_def, orderComplex_face_eq_barycentricSubdivision]
  exact_mod_cast (heq1.symm.trans (hcw.trans heq2))

/-- For any finite abstract simplicial complex `K`, the combinatorial graded Euler characteristic
`χ_g(Face K)` equals `K.eulerChar`. -/
theorem gradedEulerChar_face_eq_eulerChar (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    gradedEulerChar (Face K) (face_poset_isRanked K) = K.eulerChar := by
  have : Finite (Face K) := hK
  let _ : Fintype (Face K) := Fintype.ofFinite (Face K)
  rw [gradedEulerChar_eq_sum_neg_one_pow, finsum_eq_sum_of_fintype,
    rankFunction_face_eq_dim hK,
    _root_.AbstractSimplicialComplex.eulerChar_def,
    _root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hK]
  refine Finset.sum_bij (fun (σ : Face K) _ ↦ σ.1)
    (fun σ _ ↦ hK.mem_toFinset.mpr σ.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, hK.mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩)
    (fun σ _ ↦ ?_)
  have hpos : 0 < σ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
  have hpow : (-1 : ℤ) ^ (σ.1.card - 1) = (-1 : ℤ) ^ (σ.1.card + 1) := by
    have hadd : σ.1.card + 1 = (σ.1.card - 1) + 2 := by omega
    rw [hadd, pow_add]
    norm_num
  exact hpow

/-- Coincidence summary: on the face poset of any finite simplicial complex `K`, `χ(Δ(Face K))`,
`χ_g(Face K)`, and `χ(K)` all agree. -/
theorem posetEulerChar_face_eq_gradedEulerChar (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    posetEulerChar (Face K) = gradedEulerChar (Face K) (face_poset_isRanked K) :=
  (posetEulerChar_face_eq_eulerChar K hK).trans (gradedEulerChar_face_eq_eulerChar K hK).symm

end FacePosetInvariance

section TwoSkeleton

variable (P : Type*) [PartialOrder P]

/-- The `2`-skeleton `Δ^2(P)` of the order complex of `P`, retaining chains of length at most `3`
(simplices of dimension `≤ 2`). -/
noncomputable def orderComplexTwoSkeleton : AbstractSimplicialComplex P :=
  (orderComplex P).skeleton 2

/-- Definitional unfolding of `orderComplexTwoSkeleton`. -/
lemma orderComplexTwoSkeleton_def :
    orderComplexTwoSkeleton P = (orderComplex P).skeleton 2 := rfl

/-- Membership characterization for `orderComplexTwoSkeleton P`. -/
@[simp, grind =]
theorem mem_orderComplexTwoSkeleton_iff {σ : Finset P} :
    σ ∈ orderComplexTwoSkeleton P ↔
      σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set P) ∧ σ.card ≤ 3 := by
  rw [orderComplexTwoSkeleton_def, _root_.AbstractSimplicialComplex.mem_skeleton,
    mem_orderComplex_iff, and_assoc]

/-- Every face of `orderComplexTwoSkeleton P` has cardinality at most `3` (dimension `≤ 2`). -/
theorem card_le_three_of_mem_orderComplexTwoSkeleton {σ : Finset P}
    (hσ : σ ∈ orderComplexTwoSkeleton P) : σ.card ≤ 3 :=
  (mem_orderComplexTwoSkeleton_iff P).mp hσ |>.2.2

/-- Every `3`-element chain `{p₀, p₁, p₂}` (`p₀ < p₁ < p₂`) spans a `2`-face of
`orderComplexTwoSkeleton P`. -/
theorem triple_mem_orderComplexTwoSkeleton [DecidableEq P] {p₀ p₁ p₂ : P}
    (h01 : p₀ < p₁) (h12 : p₁ < p₂) :
    ({p₀, p₁, p₂} : Finset P) ∈ orderComplexTwoSkeleton P := by
  refine (mem_orderComplexTwoSkeleton_iff P).mpr ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl h01.le
    · exact Or.inl (h01.trans h12).le
    · exact Or.inr h01.le
    · exact (hne rfl).elim
    · exact Or.inl h12.le
    · exact Or.inr (h01.trans h12).le
    · exact Or.inr h12.le
    · exact (hne rfl).elim
  · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))

end TwoSkeleton

section HypernetworkEulerInvariance

variable {α ι E : Type*}

/-- For any hypernetwork `H`, the order-complex Euler characteristic of the face poset
`Face H.baseComplex` agrees with `H.baseComplex.eulerChar`. -/
theorem Hypernetwork.posetEulerChar_face_baseComplex_eq (H : Hypernetwork α ι E) :
    posetEulerChar (Face H.baseComplex) = H.baseComplex.eulerChar :=
  posetEulerChar_face_eq_eulerChar H.baseComplex H.finite_faces_baseComplex

/-- For any hypernetwork `H`, the combinatorial graded Euler characteristic of `Face H.baseComplex`
agrees with `H.baseComplex.eulerChar`. -/
theorem Hypernetwork.gradedEulerChar_face_baseComplex_eq (H : Hypernetwork α ι E) :
    gradedEulerChar (Face H.baseComplex) (face_poset_isRanked H.baseComplex) =
      H.baseComplex.eulerChar :=
  gradedEulerChar_face_eq_eulerChar H.baseComplex H.finite_faces_baseComplex

/-- For any hypernetwork `H`, the topological CW Euler characteristic of
`Realization H.baseComplex` agrees with `H.baseComplex.eulerChar`. -/
theorem Hypernetwork.cwEulerChar_baseComplex_eq (H : Hypernetwork α ι E) :
    @TauCeti.eulerChar (_root_.AbstractSimplicialComplex.Realization H.baseComplex) inferInstance
      (_root_.AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces
        H.finite_faces_baseComplex) = H.baseComplex.eulerChar :=
  _root_.AbstractSimplicialComplex.eulerChar_realization_eq_eulerChar_of_finite
    H.finite_faces_baseComplex

/-- For any hypernetwork `H`, the topological CW Euler characteristic of the geometric realization
of `orderComplex (Face H.baseComplex)` agrees with `H.baseComplex.eulerChar`. -/
theorem Hypernetwork.cwEulerChar_orderComplex_face_baseComplex_eq (H : Hypernetwork α ι E) :
    @TauCeti.eulerChar
        (_root_.AbstractSimplicialComplex.Realization (orderComplex (Face H.baseComplex)))
        inferInstance
        (_root_.AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces
          (finite_faces_orderComplex (P := Face H.baseComplex))) =
      H.baseComplex.eulerChar :=
  (posetEulerChar_eq_cw (Face H.baseComplex)).trans H.posetEulerChar_face_baseComplex_eq

/-- For any hypernetwork `H`, the supported clique precomplex `H.supportedComplex` on `α` has the
same Euler characteristic as `H.baseComplex`. -/
theorem Hypernetwork.supportedComplex_eulerChar_eq_baseComplex
    (H : Hypernetwork α ι E) : H.supportedComplex.eulerChar = H.baseComplex.eulerChar := by
  classical
  have hfinB := H.finite_faces_baseComplex
  have hfinS := H.finite_faces_supportedComplex
  have hmap := H.baseComplex_map_eq_supportedComplex
  rw [_root_.AbstractSimplicialComplex.eulerChar_def,
    _root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfinS,
    _root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfinB]
  refine (Finset.sum_bij (fun (τ : Finset (H.baseVerts : Set α)) _ ↦ τ.image Subtype.val)
    ?_ ?_ ?_ ?_).symm
  · intro τ hτ
    rw [Set.Finite.mem_toFinset] at hτ ⊢
    change τ.image Subtype.val ∈ H.supportedComplex
    rw [← hmap, _root_.PreAbstractSimplicialComplex.mem_map_iff]
    exact ⟨τ, hτ, rfl⟩
  · intro τ₁ _ τ₂ _ hEq
    exact Finset.image_injective Subtype.val_injective hEq
  · intro σ hσ
    rw [Set.Finite.mem_toFinset] at hσ
    change σ ∈ H.supportedComplex at hσ
    rw [← hmap, _root_.PreAbstractSimplicialComplex.mem_map_iff] at hσ
    obtain ⟨τ, hτ, hEq⟩ := hσ
    exact ⟨τ, hfinB.mem_toFinset.mpr hτ, hEq⟩
  · intro τ _
    rw [Finset.card_image_of_injective _ Subtype.val_injective]

/-- **Well-definedness of the hypernetwork Euler characteristic (`main.tex` §2.3, lines
180–186)**: the order-complex Euler characteristic `χ(Δ(Face H.baseComplex))`, graded poset Euler
characteristic `χ_g(Face H.baseComplex)`, supported clique-precomplex Euler characteristic
`χ(H.supportedComplex)`, CW Euler characteristic of `Realization H.baseComplex`, and CW Euler
characteristic of `Realization (orderComplex (Face H.baseComplex))` all coincide with
`H.baseComplex.eulerChar`. -/
theorem Hypernetwork.eulerChar_models_eq (H : Hypernetwork α ι E) :
    posetEulerChar (Face H.baseComplex) = H.baseComplex.eulerChar ∧
      gradedEulerChar (Face H.baseComplex) (face_poset_isRanked H.baseComplex) =
        H.baseComplex.eulerChar ∧
      H.supportedComplex.eulerChar = H.baseComplex.eulerChar ∧
      @TauCeti.eulerChar (_root_.AbstractSimplicialComplex.Realization H.baseComplex) inferInstance
        (_root_.AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces
          H.finite_faces_baseComplex) = H.baseComplex.eulerChar ∧
      @TauCeti.eulerChar
          (_root_.AbstractSimplicialComplex.Realization (orderComplex (Face H.baseComplex)))
          inferInstance
          (_root_.AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces
            (finite_faces_orderComplex (P := Face H.baseComplex))) = H.baseComplex.eulerChar :=
  ⟨H.posetEulerChar_face_baseComplex_eq,
   H.gradedEulerChar_face_baseComplex_eq,
   H.supportedComplex_eulerChar_eq_baseComplex,
   H.cwEulerChar_baseComplex_eq,
   H.cwEulerChar_orderComplex_face_baseComplex_eq⟩

private lemma sampleHypernetwork_primalGraph_adj (u v : Fin 4) :
    Hypernetwork.sampleHypernetwork.primalGraph.Adj u v ↔
      u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) := by
  rw [Hypernetwork.primalGraph_adj]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, hu, hv⟩
    rcases (Hypernetwork.mem_toBaseHypergraph_edgeSet_iff _ _).mp hs |>.2 with
      ⟨i, _, rfl⟩ | ⟨e, _, rfl⟩
    · fin_cases i <;> fin_cases u <;> fin_cases v <;>
        simp [Hypernetwork.sampleHypernetwork_nodeSet] at hu hv ⊢
    · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff] at hu hv
      fin_cases e
      · obtain ⟨i, hi, hui⟩ := hu
        obtain ⟨j, hj, hvj⟩ := hv
        have hi' : i = 0 ∨ i = 1 := by
          simpa [Hypernetwork.sampleHypernetwork_hypergraph_inc] using hi
        have hj' : j = 0 ∨ j = 1 := by
          simpa [Hypernetwork.sampleHypernetwork_hypergraph_inc] using hj
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
          fin_cases u <;> fin_cases v <;>
          simp [Hypernetwork.sampleHypernetwork_nodeSet] at hui hvj ⊢
      · obtain ⟨i, hi, hui⟩ := hu
        obtain ⟨j, hj, hvj⟩ := hv
        have hi' : i = 1 ∨ i = 2 := by
          simpa [Hypernetwork.sampleHypernetwork_hypergraph_inc] using hi
        have hj' : j = 1 ∨ j = 2 := by
          simpa [Hypernetwork.sampleHypernetwork_hypergraph_inc] using hj
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
          fin_cases u <;> fin_cases v <;>
          simp [Hypernetwork.sampleHypernetwork_nodeSet] at hui hvj ⊢
  · intro h
    have hcases : (u ∈ ({0, 1, 2} : Finset (Fin 4)) ∧ v ∈ ({0, 1, 2} : Finset (Fin 4))) ∨
        (u ∈ ({1, 2, 3} : Finset (Fin 4)) ∧ v ∈ ({1, 2, 3} : Finset (Fin 4))) := by
      fin_cases u <;> fin_cases v <;> simp_all
    rcases hcases with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
    · have h0mem : (0 : Fin 4) ∈ Hypernetwork.sampleHypernetwork.edgeNodeFinset 0 :=
        (Hypernetwork.mem_edgeNodeFinset_iff _ _ _).mpr ⟨0,
          by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
          by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
      refine ⟨(Hypernetwork.sampleHypernetwork.edgeNodeFinset 0 : Set (Fin 4)),
        Hypernetwork.edgeNodeFinset_mem_toBaseHypergraph_edgeSet (e := 0)
          (by rw [Hypernetwork.sampleHypernetwork_hypergraph_edges]; exact Finset.mem_univ _)
          ⟨0, h0mem⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff]
        rcases (by simpa using hu0 : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
        · exact ⟨0, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨0, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
      · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff]
        rcases (by simpa using hv0 : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
        · exact ⟨0, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨0, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
    · have h1mem : (1 : Fin 4) ∈ Hypernetwork.sampleHypernetwork.edgeNodeFinset 1 :=
        (Hypernetwork.mem_edgeNodeFinset_iff _ _ _).mpr ⟨1,
          by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
          by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
      refine ⟨(Hypernetwork.sampleHypernetwork.edgeNodeFinset 1 : Set (Fin 4)),
        Hypernetwork.edgeNodeFinset_mem_toBaseHypergraph_edgeSet (e := 1)
          (by rw [Hypernetwork.sampleHypernetwork_hypergraph_edges]; exact Finset.mem_univ _)
          ⟨1, h1mem⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff]
        rcases (by simpa using hu1 : u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨2, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
      · rw [Finset.mem_coe, Hypernetwork.mem_edgeNodeFinset_iff]
        rcases (by simpa using hv1 : v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨1, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩
        · exact ⟨2, by simp [Hypernetwork.sampleHypernetwork_hypergraph_inc],
            by simp [Hypernetwork.sampleHypernetwork_nodeSet]⟩

/-- Concrete Euler characteristic computation for `Hypernetwork.sampleHypernetwork`: all models
(`baseComplex`, `supportedComplex`, `posetEulerChar (Face _)`, and `gradedEulerChar (Face _)`)
evaluate to `1`. -/
theorem Hypernetwork.sampleHypernetwork_eulerChar_eq_one :
    sampleHypernetwork.baseComplex.eulerChar = 1 ∧
      posetEulerChar (Face sampleHypernetwork.baseComplex) = 1 ∧
      gradedEulerChar (Face sampleHypernetwork.baseComplex)
        (face_poset_isRanked sampleHypernetwork.baseComplex) = 1 ∧
      sampleHypernetwork.supportedComplex.eulerChar = 1 := by
  have hfin := sampleHypernetwork.finite_faces_supportedComplex
  have hset : hfin.toFinset =
      Finset.univ.filter fun σ : Finset (Fin 4) ↦ σ.Nonempty ∧ ¬ (0 ∈ σ ∧ 3 ∈ σ) := by
    ext σ
    simp only [hfin.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    change σ ∈ sampleHypernetwork.supportedComplex ↔ _
    rw [Hypernetwork.mem_supportedComplex_iff]
    refine ⟨fun ⟨hne, _, hcl⟩ ↦ ⟨hne, fun ⟨h0, h3⟩ ↦ ?_⟩, fun ⟨hne, hno⟩ ↦ ⟨hne, ?_, ?_⟩⟩
    · have hadj := hcl h0 h3 (by decide)
      exact ((sampleHypernetwork_primalGraph_adj 0 3).mp hadj).2 (Or.inl ⟨rfl, rfl⟩)
    · intro x _
      simp [Hypernetwork.sampleHypernetwork_baseVerts]
    · intro u hu v hv huv
      rw [sampleHypernetwork_primalGraph_adj]
      refine ⟨huv, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hno ⟨hu, hv⟩
      · exact hno ⟨hv, hu⟩
  have hsum :
      (∑ σ ∈ Finset.univ.filter (fun σ : Finset (Fin 4) ↦ σ.Nonempty ∧ ¬ (0 ∈ σ ∧ 3 ∈ σ)),
        (-1 : ℤ) ^ (σ.card + 1)) = 1 := by decide
  have hsup : sampleHypernetwork.supportedComplex.eulerChar = 1 := by
    rw [_root_.PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin, hset, hsum]
  have hbase : sampleHypernetwork.baseComplex.eulerChar = 1 :=
    sampleHypernetwork.supportedComplex_eulerChar_eq_baseComplex.symm.trans hsup
  exact ⟨hbase,
    sampleHypernetwork.posetEulerChar_face_baseComplex_eq.trans hbase,
    sampleHypernetwork.gradedEulerChar_face_baseComplex_eq.trans hbase,
    hsup⟩

end HypernetworkEulerInvariance

end Papers.arxiv_2101_06429
