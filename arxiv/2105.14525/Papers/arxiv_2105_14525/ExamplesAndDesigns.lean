module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Braun, Dean Crnković, Maarten De
   Boeck, Vedrana Mikulić Crnković, Andrea Švob, "q-analogs of strongly regular graphs",
   arXiv:2105.14525, https://arxiv.org/abs/2105.14525, DOI:
   https://doi.org/10.1016/j.laa.2023.11.001. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SubspaceDesign
public import PaperLib.LinearAlgebra.BilinearForm.NullPolarity
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Papers.arxiv_2105_14525.QGraph

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Examples of Strongly Regular `q`-ary Graphs and Neighborhood Subspace Designs

This module formalizes the three canonical families of regular and strongly regular `q`-ary graphs
and the neighborhood subspace design construction from Section 3 of Braun, Crnković, De Boeck,
Mikulić Crnković, and Švob, *q-analogs of strongly regular graphs* (`arXiv:2105.14525`), proved
under standard Lean axioms on `QGraph`, `Projectivization.IsSpread`, `LinearMap.BilinForm`,
`Submodule.IsSubspaceDesign`, `Submodule.IsSymmetricSubspaceDesign`, and `Finset.IsTDesign`.

## Main declarations & source correspondence (`main.tex`)

- `` (L238–242): `QGraph.complete_adj_iff`,
  `QGraph.not_exists_not_adj_complete`, `QGraph.vectorNeighborhood_complete`,
  `QGraph.neighborSubmodule_complete`, `QGraph.isRegular_complete`, `QGraph.isRGWith_complete`,
  `QGraph.isSRGWith_complete`.
- Spread construction & `RG(v, 1; q) = SRG(v, 1, q - 1, 0; q)` (L244–247):
  `isSpread_iff_forall_finrank_one_existsUnique`, `exists_isSpread_iff_dvd`,
  `ncard_mul_of_isSpread`, `ncard_of_isSpread`, `isSpread_singleton_top`, `isSpread_vertexSet`,
  `QGraph.vectorNeighborhood_ofSpread`, `QGraph.neighborSubmodule_ofSpread`,
  `QGraph.isRegular_ofSpread`, `QGraph.isRGWith_ofSpread`, `QGraph.isSRGWith_ofSpread`,
  `QGraph.ofSpread_singleton_top`, `QGraph.ofSpread_vertexSet`, `QGraph.ofSpread_edgeSet_self`,
  `QGraph.isRegular_one_iff_isSpread_edgeSet`, `QGraph.IsRGWith.isSpread_edgeSet`,
  `QGraph.IsRGWith.even_of_one`, `QGraph.isRGWith_one_iff_isSRGWith`.
- `` (L249–251) & dimension-`2` boundary analysis:
  `QGraph.vectorNeighborhood_ofSymplecticForm`, `QGraph.neighborSubmodule_ofSymplecticForm`,
  `QGraph.isRegular_ofSymplecticForm`, `QGraph.isRGWith_ofSymplecticForm`,
  `QGraph.two_le_qBinom_sub_two_of_four_le`, `QGraph.isSRGWith_ofSymplecticForm`,
  `QGraph.ofSymplecticForm_edgeSet_eq_empty_of_finrank_eq_two`,
  `symplectic_fin2_zmod2_counterexample`.
- Subspace designs, `` & projective block reduction (L255–282):
  `QGraph.neighborhoodSubspaceBlocks`, `QGraph.IsSRGWith.eq_of_neighborSubmodule_eq`,
  `QGraph.IsSRGWith.card_neighborhoodSubspaceBlocks`,
  `QGraph.IsSRGWith.isSubspaceDesign_neighborhoodSubspaceBlocks`,
  `QGraph.IsSRGWith.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks`,
  `isTDesign_projectiveBlockFamily_of_isSubspaceDesign`,
  `QGraph.IsSRGWith.isSymmetricBIBD_projectiveBlockFamily_neighborhoodSubspaceBlocks`,
  `complete_fin3_zmod2_counterexample`, `symplectic_fin4_zmod2_isSRGWith_and_design`,
  `exists_spread_isSRGWith_fin4_zmod2`.
-/

public section

namespace Papers.arxiv_2105_14525

open scoped Finset LinearAlgebra.Projectivization

section HelperLemmas
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma finiteDimensional_of_pos {U : Submodule F W} (hU : 0 < Module.finrank F U) :
    FiniteDimensional F U := Module.finite_of_finrank_pos hU
private lemma eq_of_le_of_finrank_eq_pos {U V : Submodule F W} (hle : U ≤ V)
    (hV : 0 < Module.finrank F V) (heq : Module.finrank F U = Module.finrank F V) : U = V :=
  have : FiniteDimensional F V := finiteDimensional_of_pos hV
  Submodule.eq_of_le_of_finrank_eq hle heq
private lemma exists_ne_zero_of_finrank_eq_one {X : Submodule F W}
    (hX : Module.finrank F X = 1) : ∃ x ∈ X, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
    rw [hbot, finrank_bot] at hX; exact zero_ne_one hX
private lemma exists_complement_one_of_le_two {X M : Submodule F W}
    (hX : Module.finrank F X = 1) (hM : Module.finrank F M = 2) (hXM : X ≤ M) :
    ∃ Y : Submodule F W, Module.finrank F Y = 1 ∧ X ≠ Y ∧ Y ≤ M ∧ X ⊔ Y = M := by
  rcases QGraph.exists_finrank_one_sup_eq_of_finrank_eq_two hM with ⟨A, B, hA, hB, hAB, hAM, hBM, _⟩
  rcases (if hXA : X = A then ⟨B, hB, hXA ▸ hAB, hBM⟩ else ⟨A, hA, hXA, hAM⟩ :
      ∃ Y : Submodule F W, Module.finrank F Y = 1 ∧ X ≠ Y ∧ Y ≤ M) with ⟨Y, hY, hXY, hYM⟩
  exact ⟨Y, hY, hXY, hYM, eq_of_le_of_finrank_eq_pos (sup_le hXM hYM) (by omega)
    (((QGraph.finrank_sup_eq_two_iff_ne hX hY).mpr hXY).trans hM.symm)⟩
private lemma finite_submodule_of_finite [Finite F] [FiniteDimensional F W] :
    Finite (Submodule F W) :=
  have : Finite W := Module.finite_of_finite F
  Finite.of_injective (SetLike.coe : Submodule F W → Set W) SetLike.coe_injective
private lemma qBinom_strictMono_middle {q a b : ℕ} (hq : 1 ≤ q) (hab : a < b) :
    qBinom q a 1 < qBinom q b 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  have hmem : a ∈ Finset.range b \ Finset.range a := by simp [hab]
  have hpow : 0 < q ^ a := Nat.pow_pos hq
  have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i)
    (Finset.insert_subset (Finset.mem_sdiff.mp hmem).1 (Finset.range_mono hab.le))
  rw [Finset.sum_insert (Finset.mem_sdiff.mp hmem).2] at hle; omega
private lemma ncard_sdiff_pair_of_adj [Finite F] [FiniteDimensional F W] {E : QGraph F W}
    {X Y : Submodule F W} (hadj : E.Adj X Y) :
    ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard =
      (E.neighborVertices X ∩ E.neighborVertices Y).ncard - 2 := by
  have : Finite (Submodule F W) := finite_submodule_of_finite
  have hsub : ({X, Y} : Set (Submodule F W)) ⊆ E.neighborVertices X ∩ E.neighborVertices Y :=
    Set.pair_subset
      ⟨QGraph.self_mem_neighborVertices hadj.finrank_left,
        QGraph.mem_neighborVertices_iff.mpr ⟨hadj.finrank_left, Or.inr hadj.symm⟩⟩
      ⟨QGraph.mem_neighborVertices_iff.mpr ⟨hadj.finrank_right, Or.inr hadj⟩,
        QGraph.self_mem_neighborVertices hadj.finrank_right⟩
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  rw [Set.ncard_pair hadj.ne] at hadd; omega
private lemma ncard_sdiff_pair_of_not_adj {E : QGraph F W} {X Y : Submodule F W}
    (hne : X ≠ Y) (hnadj : ¬ E.Adj X Y) :
    ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard =
      (E.neighborVertices X ∩ E.neighborVertices Y).ncard := by
  congr 1; ext Z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  rintro ⟨hZX, hZY⟩ (rfl | rfl)
  · exact (QGraph.mem_neighborVertices_iff.mp hZY).2.elim hne fun h ↦ hnadj h.symm
  · exact (QGraph.mem_neighborVertices_iff.mp hZX).2.elim (hne ∘ Eq.symm) hnadj
end HelperLemmas

namespace QGraph

/-! ### Complete `q`-ary Graphs -/

section Complete
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- Two `1`-spaces `X` and `Y` are adjacent in `QGraph.complete F W` if and only if `X ≠ Y`. -/
theorem complete_adj_iff {X Y : Submodule F W} :
    (complete F W).Adj X Y ↔ Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ≠ Y := by
  rw [adj_iff, mem_complete_edgeSet_iff]
  exact ⟨fun ⟨hX, hY, h2⟩ ↦ ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mp h2⟩,
    fun ⟨hX, hY, hne⟩ ↦ ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mpr hne⟩⟩

/-- There are no two distinct non-adjacent `1`-dimensional subspaces in `QGraph.complete F W`. -/
theorem not_exists_not_adj_complete :
    ¬ ∃ X Y : Submodule F W,
      Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ≠ Y ∧ ¬ (complete F W).Adj X Y :=
  fun ⟨_, _, hX, hY, hne, hnadj⟩ ↦ hnadj (complete_adj_iff.mpr ⟨hX, hY, hne⟩)

/-- Every `1`-space `X` has `vectorNeighborhood` equal to `Set.univ` in `QGraph.complete F W`. -/
@[simp] theorem vectorNeighborhood_complete {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (complete F W).vectorNeighborhood X = Set.univ := by
  ext w; simp only [mem_vectorNeighborhood_iff, Set.mem_univ, iff_true]
  by_cases hwX : w ∈ X
  · exact ⟨X, self_mem_neighborVertices hX, hwX⟩
  · have hw0 : w ≠ 0 := fun h0 ↦ hwX (h0 ▸ X.zero_mem)
    have hY : Module.finrank F (F ∙ w) = 1 := finrank_span_singleton hw0
    have hne : X ≠ (F ∙ w) := fun heq ↦ hwX (heq ▸ Submodule.mem_span_singleton_self w)
    exact ⟨F ∙ w, mem_neighborVertices_iff.mpr ⟨hY, Or.inr (complete_adj_iff.mpr ⟨hX, hY, hne⟩)⟩,
      Submodule.mem_span_singleton_self w⟩
/-- Every `1`-space `X` has `neighborSubmodule` equal to `⊤` in `QGraph.complete F W`. -/
@[simp] theorem neighborSubmodule_complete {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (complete F W).neighborSubmodule X = ⊤ := by
  rw [Submodule.eq_top_iff']; intro w
  have hsub := vectorNeighborhood_subset_neighborSubmodule (complete F W) X
  rw [vectorNeighborhood_complete hX] at hsub; exact hsub (Set.mem_univ w)
/-- When `Module.finrank F W = v` and `1 ≤ v`, `QGraph.complete F W` is `(v - 1)`-regular. -/
theorem isRegular_complete {v : ℕ} (hv_eq : Module.finrank F W = v) (hv : 1 ≤ v) :
    (complete F W).IsRegular (v - 1) := by
  rw [isRegular_iff]; intro X hX
  rw [neighborSubmodule_complete hX, vectorNeighborhood_complete hX, Submodule.top_coe,
    finrank_top, hv_eq]
  exact ⟨rfl, by omega⟩
/-- When `Module.finrank F W = v` and `1 ≤ v`, `QGraph.complete F W` lies in `RG(v, v - 1; q)`. -/
theorem isRGWith_complete {v : ℕ} (hv_eq : Module.finrank F W = v) (hv : 1 ≤ v) :
    (complete F W).IsRGWith v (v - 1) :=
  isRGWith_iff.mpr ⟨hv_eq, isRegular_complete hv_eq hv⟩
/-- When `Module.finrank F W = v` and `2 ≤ v`, `QGraph.complete F W` belongs to
`SRG(v, v - 1, [v]_q - 2, μ; q)` for every `μ : ℕ`. -/
theorem isSRGWith_complete [Fintype F] [FiniteDimensional F W] {v : ℕ}
    (hv_eq : Module.finrank F W = v) (hv : 2 ≤ v) (μ : ℕ) :
    (complete F W).IsSRGWith v (v - 1) (qBinom (Fintype.card F) v 1 - 2) μ := by
  have hRG := isRGWith_complete hv_eq (by omega)
  refine isSRGWith_iff.mpr ⟨hRG, fun X Y hX hY hne ↦ ?_⟩
  have hadj : (complete F W).Adj X Y := complete_adj_iff.mpr ⟨hX, hY, hne⟩
  rw [ncard_sdiff_pair_of_adj hadj, hRG.isRegular.ncard_neighborVertices_inter hX hY,
    neighborSubmodule_complete hX, neighborSubmodule_complete hY, top_inf_eq, finrank_top, hv_eq]
  split_ifs; rfl
end Complete
end QGraph

/-! ### Spreads and `RG(v, 1; q) = SRG(v, 1, q - 1, 0; q)` -/

section SpreadCharacterization
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- A family `S` of `t`-dimensional subspaces of `W` is a `(t - 1)`-spread (`IsSpread t S`) if and
only if every `1`-dimensional subspace of `W` is contained in a unique member of `S`. -/
theorem isSpread_iff_forall_finrank_one_existsUnique {t : ℕ} {S : Set (Submodule F W)} :
    Projectivization.IsSpread t S ↔
      (∀ U ∈ S, Module.finrank F U = t) ∧
        ∀ X : Submodule F W, Module.finrank F X = 1 → ∃! U, U ∈ S ∧ X ≤ U := by
  rw [Projectivization.isSpread_iff, Projectivization.isPartialSpread_iff]
  constructor
  · rintro ⟨⟨hdim, hdisj⟩, hcov⟩; refine ⟨hdim, fun X hX ↦ ?_⟩
    rcases exists_ne_zero_of_finrank_eq_one hX with ⟨x, hxX, hx0⟩
    rcases hcov x hx0 with ⟨U, hUS, hxU⟩
    have hXspan : X = F ∙ x := (eq_of_le_of_finrank_eq_pos
      ((Submodule.span_singleton_le_iff_mem x X).mpr hxX) (by omega)
      ((finrank_span_singleton hx0).trans hX.symm)).symm
    refine ⟨U, ⟨hUS, hXspan ▸ (Submodule.span_singleton_le_iff_mem x U).mpr hxU⟩,
      fun U' ⟨hU'S, hXU'⟩ ↦ ?_⟩
    by_contra hne
    exact hx0 (Submodule.disjoint_def.mp (hdisj hU'S hUS hne) x (hXU' hxX) hxU)
  · rintro ⟨hdim, huniq⟩
    refine ⟨⟨hdim, fun U₁ hU₁ U₂ hU₂ hne ↦ Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_⟩,
      fun w hw0 ↦ ?_⟩
    · by_contra hx0
      rcases huniq (F ∙ x) (finrank_span_singleton hx0) with ⟨U, _, hUeq⟩
      have h₁ := hUeq U₁ ⟨hU₁, (Submodule.span_singleton_le_iff_mem x U₁).mpr hx₁⟩
      have h₂ := hUeq U₂ ⟨hU₂, (Submodule.span_singleton_le_iff_mem x U₂).mpr hx₂⟩
      exact hne (h₁.trans h₂.symm)
    · rcases huniq (F ∙ w) (finrank_span_singleton hw0) with ⟨U, ⟨hUS, hle⟩, -⟩
      exact ⟨U, hUS, hle (Submodule.mem_span_singleton_self w)⟩

/-- Over a finite field `F` with `Module.finrank F W = v` and `1 ≤ t`, a `(t - 1)`-spread of `W`
exists if and only if `t ∣ v`. -/
theorem exists_isSpread_iff_dvd [Finite F] [FiniteDimensional F W] {v t : ℕ}
    (hv : Module.finrank F W = v) (ht : 1 ≤ t) :
    (∃ S : Set (Submodule F W), Projectivization.IsSpread t S) ↔ t ∣ v :=
  hv ▸ Projectivization.exists_isSpread_iff_dvd_finrank (F := F) (V := W) ht

/-- Multiplicative cardinality identity `|S| * (q ^ t - 1) = q ^ v - 1` for a `(t - 1)`-spread `S`
on a `v`-dimensional space over `F`. -/
theorem ncard_mul_of_isSpread [Fintype F] [FiniteDimensional F W] {v t : ℕ}
    (hv : Module.finrank F W = v) {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) :
    S.ncard * (Fintype.card F ^ t - 1) = Fintype.card F ^ v - 1 := by
  have h := (Projectivization.isSpread_iff_ncard_mul_eq (Projectivization.isSpread_iff.mp hS).1).mp
    hS
  rwa [hv] at h

/-- Exact cardinality `|S| = (q ^ v - 1) / (q ^ t - 1)` of a `(t - 1)`-spread `S` (`1 ≤ t`) on a
`v`-dimensional space over `F`. -/
theorem ncard_of_isSpread [Fintype F] [FiniteDimensional F W] {v t : ℕ}
    (hv : Module.finrank F W = v) (ht : 1 ≤ t) {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) :
    S.ncard = (Fintype.card F ^ v - 1) / (Fintype.card F ^ t - 1) := by
  have hpos : 0 < Fintype.card F ^ t - 1 := by
    have : 1 < Fintype.card F ^ t := one_lt_pow₀ (Fintype.one_lt_card (α := F)) (by omega)
    omega
  rw [← ncard_mul_of_isSpread hv hS, Nat.mul_div_cancel _ hpos]

/-- The singleton `{⊤}` is a `(v - 1)`-spread (`IsSpread v {⊤}`) when `Module.finrank F W = v`. -/
theorem isSpread_singleton_top {v : ℕ} (hv : Module.finrank F W = v) :
    Projectivization.IsSpread v ({⊤} : Set (Submodule F W)) := by
  rw [Projectivization.isSpread_iff, Projectivization.isPartialSpread_iff]
  refine ⟨⟨fun U hU ↦ ?_, Set.pairwise_singleton _ _⟩, fun _ _ ↦ ⟨⊤, rfl, Submodule.mem_top⟩⟩
  rw [Set.mem_singleton_iff.mp hU, finrank_top, hv]

/-- The set `QGraph.vertexSet F W` of all `1`-dimensional subspaces forms a `0`-spread
(`IsSpread 1`). -/
theorem isSpread_vertexSet : Projectivization.IsSpread 1 (QGraph.vertexSet F W) := by
  rw [isSpread_iff_forall_finrank_one_existsUnique]
  refine ⟨fun U hU ↦ QGraph.mem_vertexSet_iff.mp hU,
    fun X hX ↦ ⟨X, ⟨QGraph.mem_vertexSet_iff.mpr hX, le_rfl⟩, ?_⟩⟩
  rintro U ⟨hU1, hXU⟩; have hU1' := QGraph.mem_vertexSet_iff.mp hU1
  exact (eq_of_le_of_finrank_eq_pos hXU (by omega) (hX.trans hU1'.symm)).symm

end SpreadCharacterization

namespace QGraph

section SpreadGraph
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma vectorNeighborhood_ofPartialSpread {t : ℕ} {S : Set (Submodule F W)}
    (hS : Projectivization.IsPartialSpread t S) {X U : Submodule F W}
    (hX : Module.finrank F X = 1) (hUS : U ∈ S) (hXU : X ≤ U) :
    (ofSpread S).vectorNeighborhood X = (U : Set W) := by
  rcases exists_ne_zero_of_finrank_eq_one hX with ⟨x, hxX, hx0⟩
  have hdisj := (Projectivization.isPartialSpread_iff.mp hS).2
  ext w; simp only [mem_vectorNeighborhood_iff, SetLike.mem_coe]
  refine ⟨?_, fun hwU ↦ ?_⟩
  · rintro ⟨Y, hY, hwY⟩
    rcases (mem_neighborVertices_iff.mp hY).2 with rfl | hadj
    · exact hXU hwY
    · rcases (ofSpread_adj_iff.mp hadj).2.2.2 with ⟨U', hU'S, hXU', hYU'⟩
      have hU'eq : U' = U := by
        by_contra hne
        exact hx0 (Submodule.disjoint_def.mp (hdisj hU'S hUS hne) x (hXU' hxX) (hXU hxX))
      exact hU'eq ▸ hYU' hwY
  · by_cases hwX : w ∈ X
    · exact ⟨X, self_mem_neighborVertices hX, hwX⟩
    · have hw0 : w ≠ 0 := fun h0 ↦ hwX (h0 ▸ X.zero_mem)
      have hY : Module.finrank F (F ∙ w) = 1 := finrank_span_singleton hw0
      have hne : X ≠ (F ∙ w) := fun heq ↦ hwX (heq ▸ Submodule.mem_span_singleton_self w)
      have hYU : (F ∙ w) ≤ U := (Submodule.span_singleton_le_iff_mem w U).mpr hwU
      exact ⟨F ∙ w, mem_neighborVertices_iff.mpr
        ⟨hY, Or.inr (ofSpread_adj_iff.mpr ⟨hX, hY, hne, U, hUS, hXU, hYU⟩)⟩,
        Submodule.mem_span_singleton_self w⟩

/-- For a `(t - 1)`-spread `S`, a `1`-space `X`, and `U ∈ S` with `X ≤ U`, the vector neighborhood
of `X` in `QGraph.ofSpread S` equals `(U : Set W)`. -/
theorem vectorNeighborhood_ofSpread {t : ℕ} {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) {X U : Submodule F W}
    (hX : Module.finrank F X = 1) (hUS : U ∈ S) (hXU : X ≤ U) :
    (ofSpread S).vectorNeighborhood X = (U : Set W) :=
  vectorNeighborhood_ofPartialSpread (Projectivization.isSpread_iff.mp hS).1 hX hUS hXU

/-- For a `(t - 1)`-spread `S`, a `1`-space `X`, and `U ∈ S` with `X ≤ U`, the neighborhood
submodule of `X` in `QGraph.ofSpread S` equals `U`. -/
theorem neighborSubmodule_ofSpread {t : ℕ} {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) {X U : Submodule F W}
    (hX : Module.finrank F X = 1) (hUS : U ∈ S) (hXU : X ≤ U) :
    (ofSpread S).neighborSubmodule X = U := by
  have hvec := vectorNeighborhood_ofSpread hS hX hUS hXU
  refine le_antisymm ?_ fun w hwU ↦ ?_
  · rw [neighborSubmodule_def]; refine sSup_le fun Y hY w hwY ↦ ?_
    rw [← SetLike.mem_coe, ← hvec]; exact mem_vectorNeighborhood_iff.mpr ⟨Y, hY, hwY⟩
  · have hsub := vectorNeighborhood_subset_neighborSubmodule (ofSpread S) X
    rw [hvec] at hsub; exact hsub hwU

/-- If `1 ≤ t` and `S` is a `(t - 1)`-spread, then `QGraph.ofSpread S` is `(t - 1)`-regular. -/
theorem isRegular_ofSpread {t : ℕ} (ht : 1 ≤ t) {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) : (ofSpread S).IsRegular (t - 1) := by
  rw [isRegular_iff]; intro X hX
  rcases (isSpread_iff_forall_finrank_one_existsUnique.mp hS).2 X hX with ⟨U, ⟨hUS, hXU⟩, -⟩
  rw [neighborSubmodule_ofSpread hS hX hUS hXU, vectorNeighborhood_ofSpread hS hX hUS hXU,
    (isSpread_iff_forall_finrank_one_existsUnique.mp hS).1 U hUS]
  exact ⟨rfl, by omega⟩

/-- If `Module.finrank F W = v`, `1 ≤ t`, and `S` is a `(t - 1)`-spread of `W`, then
`QGraph.ofSpread S` belongs to `RG(v, t - 1; q)`. -/
theorem isRGWith_ofSpread {v t : ℕ} (hv : Module.finrank F W = v) (ht : 1 ≤ t)
    {S : Set (Submodule F W)} (hS : Projectivization.IsSpread t S) :
    (ofSpread S).IsRGWith v (t - 1) :=
  isRGWith_iff.mpr ⟨hv, isRegular_ofSpread ht hS⟩

/-- If `Module.finrank F W = v`, `2 ≤ t`, and `S` is a `(t - 1)`-spread of `W`, then
`QGraph.ofSpread S` belongs to `SRG(v, t - 1, [t]_q - 2, 0; q)`. -/
theorem isSRGWith_ofSpread [Fintype F] [FiniteDimensional F W] {v t : ℕ}
    (hv : Module.finrank F W = v) (ht : 2 ≤ t) {S : Set (Submodule F W)}
    (hS : Projectivization.IsSpread t S) :
    (ofSpread S).IsSRGWith v (t - 1) (qBinom (Fintype.card F) t 1 - 2) 0 := by
  have hRG := isRGWith_ofSpread hv (by omega) hS
  have hchar := isSpread_iff_forall_finrank_one_existsUnique.mp hS
  have hdisj := (Projectivization.isPartialSpread_iff.mp (Projectivization.isSpread_iff.mp hS).1).2
  refine isSRGWith_iff.mpr ⟨hRG, fun X Y hX hY hne ↦ ?_⟩
  rcases hchar.2 X hX with ⟨UX, ⟨hUXS, hXUX⟩, hUXuniq⟩
  rcases hchar.2 Y hY with ⟨UY, ⟨hUYS, hYUY⟩, hUYuniq⟩
  have hNX := neighborSubmodule_ofSpread hS hX hUXS hXUX
  have hNY := neighborSubmodule_ofSpread hS hY hUYS hYUY
  by_cases hadj : (ofSpread S).Adj X Y
  · rcases (ofSpread_adj_iff.mp hadj).2.2.2 with ⟨U, hUS, hXU, hYU⟩
    have hNXY : UX = UY := (hUXuniq U ⟨hUS, hXU⟩).symm.trans (hUYuniq U ⟨hUS, hYU⟩)
    rw [ncard_sdiff_pair_of_adj hadj, hRG.isRegular.ncard_neighborVertices_inter hX hY,
      hNX, hNY, ← hNXY, inf_idem, hchar.1 UX hUXS]
    split_ifs; rfl
  · have hUXY_ne : UX ≠ UY := fun heq ↦
      hadj (ofSpread_adj_iff.mpr ⟨hX, hY, hne, UX, hUXS, hXUX, heq ▸ hYUY⟩)
    rw [ncard_sdiff_pair_of_not_adj hne hadj, hRG.isRegular.ncard_neighborVertices_inter hX hY,
      hNX, hNY, (hdisj hUXS hUYS hUXY_ne).eq_bot, finrank_bot, qBinom_zero_left_succ]
    split_ifs; rfl

/-- At `t = v` with `S = {⊤}`, `QGraph.ofSpread {⊤}` recovers `QGraph.complete F W`. -/
@[simp]
theorem ofSpread_singleton_top : ofSpread ({⊤} : Set (Submodule F W)) = complete F W := by
  ext e; simp

/-- At `t = 1` with `S = QGraph.vertexSet F W`, `QGraph.ofSpread (QGraph.vertexSet F W)` is `⊥`. -/
@[simp]
theorem ofSpread_vertexSet : ofSpread (vertexSet F W) = (⊥ : QGraph F W) := by
  ext e
  simp only [mem_ofSpread_edgeSet_iff, mem_vertexSet_iff, bot_edgeSet, Set.mem_empty_iff_false,
    iff_false, not_and, not_exists]
  rintro he2 U hU1 heU
  have : FiniteDimensional F U := finiteDimensional_of_pos (by omega)
  have := Submodule.finrank_mono heU; omega

/-- Every `q`-ary graph `E` satisfies `QGraph.ofSpread E.edgeSet = E`. -/
@[simp]
theorem ofSpread_edgeSet_self (E : QGraph F W) : ofSpread E.edgeSet = E := by
  ext e; simp only [mem_ofSpread_edgeSet_iff]
  refine ⟨fun ⟨he2, U, hUE, heU⟩ ↦ ?_, fun heE ↦ ⟨E.finrank_eq_two e heE, e, heE, le_rfl⟩⟩
  exact eq_of_le_of_finrank_eq_pos heU (by have := E.finrank_eq_two U hUE; omega)
    (he2.trans (E.finrank_eq_two U hUE).symm) ▸ hUE

/-- A `q`-ary graph `E` is `1`-regular if and only if its edge set `E.edgeSet` forms a `1`-spread
(`Projectivization.IsSpread 2 E.edgeSet`) of `2`-dimensional subspaces. -/
theorem isRegular_one_iff_isSpread_edgeSet {E : QGraph F W} :
    E.IsRegular 1 ↔ Projectivization.IsSpread 2 E.edgeSet := by
  refine ⟨fun hReg ↦ isSpread_iff_forall_finrank_one_existsUnique.mpr
    ⟨E.finrank_eq_two, fun X hX ↦ ?_⟩,
    fun hS ↦ ofSpread_edgeSet_self E ▸ isRegular_ofSpread (by decide : 1 ≤ 2) hS⟩
  have hN2 : Module.finrank F (E.neighborSubmodule X) = 2 := hReg.finrank_neighborSubmodule hX
  rcases exists_complement_one_of_le_two hX hN2 (self_le_neighborSubmodule hX) with
    ⟨Y, hY, hXY, hYN, hsup_eq⟩
  have hN_mem : E.neighborSubmodule X ∈ E.edgeSet :=
    hsup_eq ▸ (hReg.sup_mem_edgeSet_iff hX hY hXY).mpr hYN
  refine ⟨E.neighborSubmodule X, ⟨hN_mem, self_le_neighborSubmodule hX⟩, fun e ⟨heE, hXe⟩ ↦ ?_⟩
  have he2 : Module.finrank F e = 2 := E.finrank_eq_two e heE
  rcases exists_complement_one_of_le_two hX he2 hXe with ⟨Z, hZ, hXZ, _, hsupZ⟩
  have hZN : Z ≤ E.neighborSubmodule X :=
    (hReg.sup_mem_edgeSet_iff hX hZ hXZ).mp (hsupZ.symm ▸ heE)
  exact eq_of_le_of_finrank_eq_pos (hsupZ ▸ sup_le (self_le_neighborSubmodule hX) hZN)
    (by omega) (he2.trans hN2.symm)

/-- If `E ∈ RG(v, 1; q)`, then `E.edgeSet` is a `1`-spread (`IsSpread 2 E.edgeSet`). -/
theorem IsRGWith.isSpread_edgeSet {E : QGraph F W} {v : ℕ} (h : E.IsRGWith v 1) :
    Projectivization.IsSpread 2 E.edgeSet :=
  isRegular_one_iff_isSpread_edgeSet.mp h.isRegular

/-- Over a finite field, if `E ∈ RG(v, 1; q)` on a finite-dimensional space, then `Even v`. -/
theorem IsRGWith.even_of_one [Finite F] [FiniteDimensional F W] {E : QGraph F W} {v : ℕ}
    (h : E.IsRGWith v 1) : Even v := by
  have hdvd : 2 ∣ Module.finrank F W := h.isSpread_edgeSet.dvd_finrank (by decide : 1 ≤ 2)
  exact even_iff_two_dvd.mpr (h.finrank_eq ▸ hdvd)

/-- Identity `RG(v, 1; q) = SRG(v, 1, q - 1, 0; q)`: a `q`-ary graph `E` belongs to `RG(v, 1; q)`
if and only if `E` belongs to `SRG(v, 1, |F| - 1, 0; q)`. -/
theorem isRGWith_one_iff_isSRGWith [Fintype F] [FiniteDimensional F W] {E : QGraph F W} {v : ℕ} :
    E.IsRGWith v 1 ↔ E.IsSRGWith v 1 (Fintype.card F - 1) 0 := by
  refine ⟨fun h ↦ ?_, IsSRGWith.isRGWith⟩
  have hsrg := isSRGWith_ofSpread h.finrank_eq (by decide : 2 ≤ 2) h.isSpread_edgeSet
  rw [ofSpread_edgeSet_self E] at hsrg
  have hq : qBinom (Fintype.card F) 2 1 - 2 = Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]; omega
  rwa [show 2 - 1 = 1 from rfl, hq] at hsrg

end SpreadGraph

/-! ### Symplectic Polarity `q`-ary Graphs and Dimension-`2` Sharpness -/

section SymplecticGraph
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- For a nondegenerate alternating bilinear form `B` on a space of dimension at least `4`, the
vector neighborhood of every `1`-space `X` in `QGraph.ofSymplecticForm B` equals
`(B.orthogonal X : Set W)`. -/
theorem vectorNeighborhood_ofSymplecticForm {B : LinearMap.BilinForm F W}
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) (hdim : 4 ≤ Module.finrank F W)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (ofSymplecticForm B).vectorNeighborhood X = (B.orthogonal X : Set W) := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (R := F) (M := W) (by omega)
  have hNP := hAlt.isNullPolarity_orthogonal hNd
  have hnotle : ¬ B.orthogonal X ≤ X := fun hle ↦ by
    have := hNP.finrank_add_one hX; have := Submodule.finrank_mono hle; omega
  rcases Set.not_subset.mp hnotle with ⟨w, hwOrth, hwNotX⟩
  have hw0 : w ≠ 0 := fun h0 ↦ hwNotX (h0 ▸ X.zero_mem)
  have hY : Module.finrank F (F ∙ w) = 1 := finrank_span_singleton hw0
  have hne : X ≠ (F ∙ w) := fun heq ↦ hwNotX (heq ▸ Submodule.mem_span_singleton_self w)
  have hiso := (hAlt.isIsotropic_sup_iff_le_orthogonal hX hY).mpr
    ((Submodule.span_singleton_le_iff_mem w (B.orthogonal X)).mpr hwOrth)
  rw [vectorNeighborhood_eq_biUnion_of_exists_adj hX
      ⟨F ∙ w, ofSymplecticForm_adj_iff.mpr ⟨hX, hY, hne, hiso⟩⟩,
    hAlt.orthogonal_eq_biUnion_isotropic_planes hNd hdim hX]
  ext u; simp only [Set.mem_iUnion, mem_ofSymplecticForm_edgeSet_iff, SetLike.mem_coe, exists_prop]
  tauto

/-- For a nondegenerate alternating bilinear form `B` on a space of dimension at least `4`, the
neighborhood submodule of every `1`-space `X` in `QGraph.ofSymplecticForm B` is the orthogonal
hyperplane `B.orthogonal X`. -/
theorem neighborSubmodule_ofSymplecticForm {B : LinearMap.BilinForm F W}
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) (hdim : 4 ≤ Module.finrank F W)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (ofSymplecticForm B).neighborSubmodule X = B.orthogonal X := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (R := F) (M := W) (by omega)
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [neighborSubmodule_def]; refine sSup_le fun Y hY ↦ ?_
    rcases (mem_neighborVertices_iff.mp hY).2 with rfl | hadj
    · exact (hAlt.isNullPolarity_orthogonal hNd).le_self hX
    · exact (hAlt.isIsotropic_sup_iff_le_orthogonal hX hadj.finrank_right).mp
        (ofSymplecticForm_adj_iff.mp hadj).2.2.2
  · have hsub := vectorNeighborhood_subset_neighborSubmodule (ofSymplecticForm B) X
    rw [vectorNeighborhood_ofSymplecticForm hAlt hNd hdim hX] at hsub; exact hsub hu

/-- For a nondegenerate alternating bilinear form `B` on a `v`-dimensional space with `4 ≤ v`,
`QGraph.ofSymplecticForm B` is `(v - 2)`-regular. -/
theorem isRegular_ofSymplecticForm {B : LinearMap.BilinForm F W}
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) {v : ℕ}
    (hv_eq : Module.finrank F W = v) (hv : 4 ≤ v) :
    (ofSymplecticForm B).IsRegular (v - 2) := by
  have hdim : 4 ≤ Module.finrank F W := hv_eq ▸ hv
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (R := F) (M := W) (by omega)
  rw [isRegular_iff]; intro X hX
  rw [neighborSubmodule_ofSymplecticForm hAlt hNd hdim hX,
    vectorNeighborhood_ofSymplecticForm hAlt hNd hdim hX]
  have hfin := (hAlt.isNullPolarity_orthogonal hNd).finrank_add_one hX
  rw [hv_eq] at hfin; exact ⟨rfl, by omega⟩

/-- For a nondegenerate alternating bilinear form `B` on a `v`-dimensional space with `4 ≤ v`,
`QGraph.ofSymplecticForm B` belongs to `RG(v, v - 2; q)`. -/
theorem isRGWith_ofSymplecticForm {B : LinearMap.BilinForm F W}
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) {v : ℕ}
    (hv_eq : Module.finrank F W = v) (hv : 4 ≤ v) :
    (ofSymplecticForm B).IsRGWith v (v - 2) :=
  isRGWith_iff.mpr ⟨hv_eq, isRegular_ofSymplecticForm hAlt hNd hv_eq hv⟩

variable (F) in
/-- Over any finite field `F` and for `4 ≤ v`, the symplectic parameter `μ = [v - 2]_q` satisfies
`2 ≤ μ`. -/
theorem two_le_qBinom_sub_two_of_four_le [Fintype F] {v : ℕ} (hv : 4 ≤ v) :
    2 ≤ qBinom (Fintype.card F) (v - 2) 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hmono : qBinom (Fintype.card F) 2 1 ≤ qBinom (Fintype.card F) (v - 2) 1 := by
    rcases eq_or_lt_of_le (by omega : 2 ≤ v - 2) with heq | hlt
    · rw [← heq]
    · exact (qBinom_strictMono_middle (by omega) hlt).le
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hmono
  omega

/-- For a nondegenerate alternating bilinear form `B` on a `v`-dimensional space over `F` with
`4 ≤ v`, `Even v` holds and `QGraph.ofSymplecticForm B` belongs to
`SRG(v, v - 2, μ - 2, μ; q)` where `μ = [v - 2]_q ≥ 2`. -/
theorem isSRGWith_ofSymplecticForm [Fintype F] {B : LinearMap.BilinForm F W}
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) {v : ℕ}
    (hv_eq : Module.finrank F W = v) (hv : 4 ≤ v) :
    Even v ∧
      (ofSymplecticForm B).IsSRGWith v (v - 2)
        (qBinom (Fintype.card F) (v - 2) 1 - 2) (qBinom (Fintype.card F) (v - 2) 1) := by
  have hdim : 4 ≤ Module.finrank F W := hv_eq ▸ hv
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (R := F) (M := W) (by omega)
  have hNP := hAlt.isNullPolarity_orthogonal hNd
  have hRG := isRGWith_ofSymplecticForm hAlt hNd hv_eq hv
  refine ⟨hv_eq ▸ hNP.even_finrank, isSRGWith_iff.mpr ⟨hRG, fun X Y hX hY hne ↦ ?_⟩⟩
  have hOrthNe : B.orthogonal X ≠ B.orthogonal Y := fun heq ↦ hne (hNP.eq_of_eq hX hY heq)
  have hOX : Module.finrank F (B.orthogonal X) = v - 1 := by have := hNP.finrank_add_one hX; omega
  have hOY : Module.finrank F (B.orthogonal Y) = v - 1 := by have := hNP.finrank_add_one hY; omega
  have hlt : B.orthogonal X < B.orthogonal X ⊔ B.orthogonal Y :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hOrthNe
      (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans heq.symm.le) (hOY.trans hOX.symm)).symm
  have hsupDim : Module.finrank F ↥(B.orthogonal X ⊔ B.orthogonal Y) = v := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_le (B.orthogonal X ⊔ B.orthogonal Y); omega
  have hinfDim : Module.finrank F ↥(B.orthogonal X ⊓ B.orthogonal Y) = v - 2 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal X) (B.orthogonal Y)
    rw [hsupDim, hOX, hOY] at hgrass
    change v + Module.finrank F ↥(B.orthogonal X ⊓ B.orthogonal Y) = (v - 1) + (v - 1) at hgrass
    omega
  have hinter := hRG.isRegular.ncard_neighborVertices_inter hX hY
  rw [neighborSubmodule_ofSymplecticForm hAlt hNd hdim hX,
    neighborSubmodule_ofSymplecticForm hAlt hNd hdim hY, hinfDim] at hinter
  by_cases hadj : (ofSymplecticForm B).Adj X Y
  · rw [ncard_sdiff_pair_of_adj hadj, hinter]; split_ifs; rfl
  · rw [ncard_sdiff_pair_of_not_adj hne hadj, hinter]; split_ifs; rfl

/-- On a `2`-dimensional space, a nondegenerate bilinear form `B` has no `2`-dimensional totally
isotropic subspaces, so `(QGraph.ofSymplecticForm B).edgeSet = ∅`. -/
theorem ofSymplecticForm_edgeSet_eq_empty_of_finrank_eq_two {B : LinearMap.BilinForm F W}
    (hNd : B.Nondegenerate) (hdim : Module.finrank F W = 2) :
    (ofSymplecticForm B).edgeSet = ∅ := by
  rw [ofSymplecticForm_edgeSet]
  exact LinearMap.BilinForm.isEmpty_isotropic_planes_of_finrank_eq_two hNd hdim

end SymplecticGraph
end QGraph

/-- Concrete dimension-`2` counterexample on `Fin 2 → ZMod 2` with
`B = LinearMap.BilinForm.skewSymmFinTwo (ZMod 2)`: `B` is alternating and nondegenerate on an
even-dimensional nontrivial vector space, yet `(QGraph.ofSymplecticForm B).edgeSet = ∅`, the union
of totally isotropic `2`-spaces through any `1`-space `X` is `∅` rather than the hyperplane
`B.orthogonal X`, and `[2 - 2]_2 = 0 < 2`. -/
theorem symplectic_fin2_zmod2_counterexample :
    let B := LinearMap.BilinForm.skewSymmFinTwo (ZMod 2)
    B.IsAlt ∧ B.Nondegenerate ∧
      Even (Module.finrank (ZMod 2) (Fin 2 → ZMod 2)) ∧
      Nontrivial (Fin 2 → ZMod 2) ∧
      (QGraph.ofSymplecticForm B).edgeSet = ∅ ∧
      (∀ X : Submodule (ZMod 2) (Fin 2 → ZMod 2), Module.finrank (ZMod 2) X = 1 →
        (⋃ (e ∈ (QGraph.ofSymplecticForm B).edgeSet) (_ : X ≤ e),
          (e : Set (Fin 2 → ZMod 2))) = ∅ ∧
        (B.orthogonal X : Set (Fin 2 → ZMod 2)) ≠ ∅) ∧
      qBinom (Fintype.card (ZMod 2)) (2 - 2) 1 = 0 ∧
      qBinom (Fintype.card (ZMod 2)) (2 - 2) 1 < 2 := by
  dsimp only
  have hNd := LinearMap.BilinForm.nondegenerate_skewSymmFinTwo (ZMod 2)
  have hdim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := Module.finrank_fin_fun (ZMod 2)
  have hedge := QGraph.ofSymplecticForm_edgeSet_eq_empty_of_finrank_eq_two hNd hdim
  refine ⟨LinearMap.BilinForm.isAlt_skewSymmFinTwo (ZMod 2), hNd, by rw [hdim]; exact ⟨1, rfl⟩,
    inferInstance, hedge, fun X _ ↦ ⟨by simp [hedge], ?_⟩, qBinom_zero_left_succ _ 0, ?_⟩
  · exact Set.nonempty_iff_ne_empty.mp
      ⟨0, ((LinearMap.BilinForm.skewSymmFinTwo (ZMod 2)).orthogonal X).zero_mem⟩
  · rw [show 2 - 2 = 0 from rfl, qBinom_zero_left_succ]; decide

/-! ### Neighborhood Subspace Designs and Projective Reduction -/

namespace QGraph
section SubspaceDesign
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- For a non-complete `E ∈ SRG(v, k, μ - 2, μ; q)` (`2 ≤ μ`, `k + 1 < v`), the neighborhood map
`X ↦ E.neighborSubmodule X` is injective on `1`-dimensional subspaces. -/
theorem IsSRGWith.eq_of_neighborSubmodule_eq [Finite F] {E : QGraph F W} {v k μ : ℕ}
    (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1)
    (hEq : E.neighborSubmodule X = E.neighborSubmodule Y) : X = Y := by
  let _ : Fintype F := Fintype.ofFinite F
  by_contra hne
  have hadj : E.Adj X Y := (h.isRegular.adj_iff_le_neighborSubmodule hX hY hne).mpr
    (hEq ▸ self_le_neighborSubmodule hY)
  have hqinf := h.qBinom_finrank_inf_of_adj hadj
  rw [← hEq, inf_idem, h.isRegular.finrank_neighborSubmodule hX, Nat.sub_add_cancel hμ] at hqinf
  have hparam := h.param_eq (by omega : 0 < v)
  have hzero_factor : ((qBinom (Fintype.card F) (k + 1) 1 : ℤ) - 2 - ((μ - 2 : ℕ) : ℤ)) = 0 := by
    have hcast : qBinom (Fintype.card F : ℤ) (k + 1) 1 =
        ((qBinom (Fintype.card F) (k + 1) 1 : ℕ) : ℤ) := by
      simpa using ((Nat.castRingHom ℤ).map_qBinom (Fintype.card F) (k + 1) 1).symm
    rw [hcast, hqinf]; omega
  rw [hzero_factor, mul_zero] at hparam
  have hdiff0 : (qBinom (Fintype.card F) v 1 : ℤ) - qBinom (Fintype.card F) (k + 1) 1 = 0 :=
    (mul_eq_zero.mp hparam.symm).resolve_right (by omega : (μ : ℤ) ≠ 0)
  have hcast_v : qBinom (Fintype.card F : ℤ) v 1 = ((qBinom (Fintype.card F) v 1 : ℕ) : ℤ) := by
    simpa using ((Nat.castRingHom ℤ).map_qBinom (Fintype.card F) v 1).symm
  rw [hcast_v] at hdiff0
  exact (qBinom_strictMono_middle (Fintype.one_lt_card (α := F)).le hkv).ne (by omega)

private lemma neighborSubmodule_proj_injective [Finite F] {E : QGraph F W} {v k μ : ℕ}
    (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    Function.Injective (fun p : ℙ F W ↦ E.neighborSubmodule p.submodule) :=
  fun p r hpr ↦ Projectivization.submodule_injective
    (h.eq_of_neighborSubmodule_eq hμ hkv p.finrank_submodule r.finrank_submodule hpr)

variable [Fintype F]

/-- The finite family `B_E = {N_E(X) | dim_F X = 1}` of closed neighborhood subspaces of `E`. -/
noncomputable def neighborhoodSubspaceBlocks (E : QGraph F W) : Finset (Submodule F W) :=
  by classical exact Finset.univ.image (fun p : ℙ F W ↦ E.neighborSubmodule p.submodule)
/-- Explicit definition of `QGraph.neighborhoodSubspaceBlocks`. -/
lemma neighborhoodSubspaceBlocks_def (E : QGraph F W) :
    E.neighborhoodSubspaceBlocks =
      by classical exact Finset.univ.image (fun p : ℙ F W ↦ E.neighborSubmodule p.submodule) :=
  by rfl
/-- Membership characterization for `QGraph.neighborhoodSubspaceBlocks`. -/
@[simp, grind =] lemma mem_neighborhoodSubspaceBlocks_iff {E : QGraph F W} {U : Submodule F W} :
    U ∈ E.neighborhoodSubspaceBlocks ↔
      ∃ X : Submodule F W, Module.finrank F X = 1 ∧ E.neighborSubmodule X = U := by
  classical
  rw [neighborhoodSubspaceBlocks_def, Finset.mem_image]
  exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p.submodule, p.finrank_submodule, hp⟩,
    fun ⟨X, hX, hXU⟩ ↦ ⟨Projectivization.mk'' X hX, Finset.mem_univ _,
      by rwa [Projectivization.submodule_mk'']⟩⟩

/-- For `E ∈ SRG(v, k, μ - 2, μ; q)` (`2 ≤ μ`, `k + 1 < v`), `#E.neighborhoodSubspaceBlocks`
equals `[v]_q`. -/
theorem IsSRGWith.card_neighborhoodSubspaceBlocks {E : QGraph F W} {v k μ : ℕ}
    (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    #(E.neighborhoodSubspaceBlocks) = qBinom (Fintype.card F) v 1 := by
  classical
  rw [neighborhoodSubspaceBlocks_def,
    Finset.card_image_of_injective _ (neighborSubmodule_proj_injective h hμ hkv),
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Projectivization.equivSubmodule F W), Submodule.natCard_finrank_eq 1,
    Nat.card_eq_fintype_card, h.finrank_eq]

/-- Neighborhood subspace design theorem: if `E ∈ SRG(v, k, μ - 2, μ; q)` with `2 ≤ μ` and
`k + 1 < v`, then `E.neighborhoodSubspaceBlocks` forms a `2`-`(v, k + 1, μ; q)` subspace design. -/
theorem IsSRGWith.isSubspaceDesign_neighborhoodSubspaceBlocks {E : QGraph F W} {v k μ : ℕ}
    (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    Submodule.IsSubspaceDesign 2 v (k + 1) μ E.neighborhoodSubspaceBlocks := by
  classical
  rw [Submodule.isSubspaceDesign_iff]
  refine ⟨h.finrank_eq, fun K hK ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases mem_neighborhoodSubspaceBlocks_iff.mp hK with ⟨X, hX, rfl⟩
    exact h.isRegular.finrank_neighborSubmodule hX
  · rcases exists_finrank_one_sup_eq_of_finrank_eq_two hσ with ⟨X, Y, hX, hY, hne, _, _, rfl⟩
    have hfilt : (E.neighborhoodSubspaceBlocks).filter (X ⊔ Y ≤ ·) =
        ((E.neighborSubmodule X ⊓ E.neighborSubmodule Y).projectiveBlock).image
          (fun p : ℙ F W ↦ E.neighborSubmodule p.submodule) := by
      rw [neighborhoodSubspaceBlocks_def, Finset.filter_image]; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff,
        Submodule.mem_projectiveBlock_iff, le_inf_iff]
      rw [h.isRegular.le_neighborSubmodule_comm p.finrank_submodule hX,
        h.isRegular.le_neighborSubmodule_comm p.finrank_submodule hY]
    rw [hfilt, Finset.card_image_of_injective _ (neighborSubmodule_proj_injective h hμ hkv),
      Submodule.card_projectiveBlock]
    by_cases hadj : E.Adj X Y
    · exact (h.qBinom_finrank_inf_of_adj hadj).trans (Nat.sub_add_cancel hμ)
    · exact h.qBinom_finrank_inf_of_not_adj hX hY hne hadj

/-- Symmetric neighborhood subspace design theorem: if `E ∈ SRG(v, k, μ - 2, μ; q)` with `2 ≤ μ`
and `k + 1 < v`, then `E.neighborhoodSubspaceBlocks` forms a symmetric `2`-`(v, k + 1, μ; q)`
subspace design of `[v]_q` blocks. -/
theorem IsSRGWith.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks {E : QGraph F W}
    {v k μ : ℕ} (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ) (hkv : k + 1 < v) :
    Submodule.IsSymmetricSubspaceDesign 2 v (k + 1) μ E.neighborhoodSubspaceBlocks :=
  Submodule.isSymmetricSubspaceDesign_iff.mpr
    ⟨h.isSubspaceDesign_neighborhoodSubspaceBlocks hμ hkv,
      h.card_neighborhoodSubspaceBlocks hμ hkv⟩

/-- Projective reduction of `E.neighborhoodSubspaceBlocks` for `E ∈ SRG(v, k, μ - 2, μ; q)`
(`2 ≤ μ`, `k + 1 < v`) yields a symmetric `([v]_q, [k + 1]_q, μ)`-BIBD on `ℙ F W`. -/
theorem IsSRGWith.isSymmetricBIBD_projectiveBlockFamily_neighborhoodSubspaceBlocks
    {E : QGraph F W} {v k μ : ℕ} (h : E.IsSRGWith v k (μ - 2) μ) (hμ : 2 ≤ μ)
    (hkv : k + 1 < v) :
    (Submodule.projectiveBlockFamily E.neighborhoodSubspaceBlocks).IsSymmetricBIBD
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) (k + 1) 1) μ :=
  (h.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks hμ
    hkv).isSymmetricBIBD_projectiveBlockFamily (by omega : 0 < μ)

end SubspaceDesign
end QGraph

/-- Every `2`-`(v, k, l; q)` subspace design `B` with `0 < l` induces a `2`-`([v]_q, [k]_q, l)`
block design on `ℙ F W`. -/
theorem isTDesign_projectiveBlockFamily_of_isSubspaceDesign {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {v k l : ℕ}
    {B : Finset (Submodule F W)} (hB : Submodule.IsSubspaceDesign 2 v k l B) (hl : 0 < l) :
    (Submodule.projectiveBlockFamily B).IsTDesign 2
      (qBinom (Fintype.card F) v 1) (qBinom (Fintype.card F) k 1) l :=
  hB.isTDesign_projectiveBlockFamily hl

/-! ### Sharpness Counterexample (`v = 3`) and Joint Satisfiability Witnesses (`v = 4`) -/

/-- Counterexample at `k + 1 = v` on `Fin 3 → ZMod 2` (`(v, k, l, μ) = (3, 2, 5, 7)`):
`QGraph.complete (ZMod 2) (Fin 3 → ZMod 2)` lies in `SRG(3, 2, 7 - 2, 7; 2)`, yet
`neighborhoodSubspaceBlocks = {⊤}` has size `1` and is not a `2`-`(3, 3, 7; 2)` subspace design. -/
theorem complete_fin3_zmod2_counterexample :
    let E := QGraph.complete (ZMod 2) (Fin 3 → ZMod 2)
    E.IsSRGWith 3 2 (7 - 2) 7 ∧ #(E.neighborhoodSubspaceBlocks) = 1 ∧
      ¬ Submodule.IsSubspaceDesign 2 3 3 7 E.neighborhoodSubspaceBlocks := by
  dsimp only; let E := QGraph.complete (ZMod 2) (Fin 3 → ZMod 2)
  have hdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hsrg : E.IsSRGWith 3 2 (7 - 2) 7 := by
    have h := QGraph.isSRGWith_complete hdim (by decide : 2 ≤ 3) 7
    rwa [ZMod.card 2, qBinom_two_three_one] at h
  have hblocks : E.neighborhoodSubspaceBlocks = {⊤} := by
    ext U; simp only [QGraph.mem_neighborhoodSubspaceBlocks_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hX, hU⟩ ↦ hU ▸ QGraph.neighborSubmodule_complete hX, fun hU ↦ hU ▸ ?_⟩
    have hX : Module.finrank (ZMod 2) (ZMod 2 ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) = 1 :=
      finrank_span_singleton fun h ↦ one_ne_zero (congrFun h 0)
    exact ⟨ZMod 2 ∙ ![1, 0, 0], hX, QGraph.neighborSubmodule_complete hX⟩
  have hcard : #(E.neighborhoodSubspaceBlocks) = 1 := by rw [hblocks, Finset.card_singleton]
  refine ⟨hsrg, hcard, fun hD ↦ ?_⟩; classical
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (h := 2)
      (by rw [finrank_top, hdim]; decide) with ⟨T, _, hT⟩
  have hle := Finset.card_filter_le E.neighborhoodSubspaceBlocks (T ≤ ·)
  rw [hD.card_filter_le_eq hT, hcard] at hle; omega

/-- Joint satisfiability witness on `Fin 4 → ZMod 2` (`(v, k, l, μ) = (4, 2, 1, 3)`): the
symplectic `q`-ary graph of `symplecticFinFour (ZMod 2)` belongs to `SRG(4, 2, 3 - 2, 3; 2)` and
induces both a symmetric `2`-`(4, 3, 3; 2)` subspace design and a symmetric `(15, 7, 3)`-BIBD. -/
theorem symplectic_fin4_zmod2_isSRGWith_and_design :
    let B := LinearMap.BilinForm.symplecticFinFour (ZMod 2)
    let E := QGraph.ofSymplecticForm B
    E.IsSRGWith 4 2 (3 - 2) 3 ∧ (2 : ℕ) ≤ 3 ∧ 2 + 1 < 4 ∧
      Submodule.IsSymmetricSubspaceDesign 2 4 3 3 E.neighborhoodSubspaceBlocks ∧
      (Submodule.projectiveBlockFamily E.neighborhoodSubspaceBlocks).IsSymmetricBIBD 15 7 3 := by
  dsimp only
  have hAlt := LinearMap.BilinForm.isAlt_symplecticFinFour (ZMod 2)
  have hNd := LinearMap.BilinForm.nondegenerate_symplecticFinFour (ZMod 2)
  have hdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  have hsrg := (QGraph.isSRGWith_ofSymplecticForm hAlt hNd hdim le_rfl).2
  have hq221 : qBinom (Fintype.card (ZMod 2)) (4 - 2) 1 = 3 := by
    rw [ZMod.card 2, show 4 - 2 = 2 from rfl, qBinom_one_right]; decide
  rw [hq221, show 4 - 2 = 2 from rfl] at hsrg
  have hbibd := hsrg.isSymmetricBIBD_projectiveBlockFamily_neighborhoodSubspaceBlocks
    (by decide : 2 ≤ 3) (by decide : 2 + 1 < 4)
  have hq4 : qBinom (Fintype.card (ZMod 2)) 4 1 = 15 := by
    rw [ZMod.card 2, qBinom_one_right]; decide
  rw [hq4, show qBinom (Fintype.card (ZMod 2)) (2 + 1) 1 = 7 by
    rw [ZMod.card 2, qBinom_two_three_one]] at hbibd
  exact ⟨hsrg, by decide, by decide,
    hsrg.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks (by decide) (by decide), hbibd⟩

/-- Concrete spread witness on `Fin 4 → ZMod 2`: there exists a `1`-spread `S` of `5` planes in
`Fin 4 → ZMod 2` such that `QGraph.ofSpread S` belongs to `RG(4, 1; 2) = SRG(4, 1, 1, 0; 2)`. -/
theorem exists_spread_isSRGWith_fin4_zmod2 :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      Projectivization.IsSpread 2 S ∧ S.ncard = 5 ∧
      (QGraph.ofSpread S).IsRGWith 4 1 ∧ (QGraph.ofSpread S).IsSRGWith 4 1 1 0 := by
  have hdim : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  rcases (exists_isSpread_iff_dvd hdim (by decide : 1 ≤ 2)).mpr ⟨2, rfl⟩ with ⟨S, hS⟩
  have hRG := QGraph.isRGWith_ofSpread hdim (by decide : 1 ≤ 2) hS
  have hSRG := QGraph.isRGWith_one_iff_isSRGWith.mp hRG; rw [ZMod.card 2] at hSRG
  refine ⟨S, hS, ?_, hRG, hSRG⟩
  rw [ncard_of_isSpread hdim (by decide : 1 ≤ 2) hS, ZMod.card 2]; decide

end Papers.arxiv_2105_14525
