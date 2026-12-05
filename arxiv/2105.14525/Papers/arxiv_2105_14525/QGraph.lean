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

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.Ring

/-!
# Regular and Strongly Regular `q`-ary Graphs

Core theory of `q`-ary graphs, regular `q`-ary graphs `RG(v, k; q)`, and strongly regular `q`-ary
graphs `SRG(v, k, l, μ; q)` from Section 3 of Braun, Crnković, De Boeck, Mikulić Crnković, and
Švob, *q-analogs of strongly regular graphs* (`arXiv:2105.14525`), proved under standard Lean
axioms on `Submodule F W`, `Projectivization` (`ℙ F W`), `Projectivization.Subspace`,
`SimpleGraph`, `SimpleGraph.IsSRGWith`, and `qBinom`.

## Main declarations & source correspondence (`main.tex`)

- `` & `` (L159–165): `QGraph`, `QGraph.vertexSet`,
  `QGraph.Adj`, `QGraph.projGraph`, `QGraph.projectiveLines`, `QGraph.equivProjectiveLineSubsets`.
- Neighborhoods & `RG(v, k; q)` (L169–187): `QGraph.neighborVertices`, `QGraph.vectorNeighborhood`,
  `QGraph.neighborSubmodule`, `QGraph.IsRegular`, `QGraph.IsRGWith`, `regularQGraphEquivMap`.
- `SRG(v, k, λ, μ; q)`, ``, `` & constructors (L191–289):
  `QGraph.IsSRGWith`, `QGraph.IsSRGWith.param_eq`, `qParam_eq_at_one`,
  `QGraph.IsSRGWith.projGraph_isSRGWith`, `QGraph.complete`, `QGraph.ofSpread`,
  `QGraph.ofSymplecticForm`.
-/

public section

namespace LinearMap.BilinForm
export PaperLib.LinearMap.BilinForm (IsIsotropic)
end LinearMap.BilinForm

namespace Papers.arxiv_2105_14525

open scoped Finset LinearAlgebra.Projectivization

/-- Scoped `Fintype` instance on `ℙ F W` for a finite-dimensional space over a finite field. -/
noncomputable scoped instance instFintypeProjectivization (F W : Type*) [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] : Fintype (ℙ F W) :=
  have : Finite W := Module.finite_of_finite F
  Fintype.ofFinite (ℙ F W)

/-- A `q`-ary graph on `W` over `F`, given by a set of `2`-dimensional subspaces of `W`. -/
@[ext]
structure QGraph (F W : Type*) [Field F] [AddCommGroup W] [Module F W] where
  /-- The set of `2`-dimensional subspaces of `W` forming the edges of the `q`-ary graph. -/
  edgeSet : Set (Submodule F W)
  /-- Every edge in `edgeSet` has dimension `2` over `F`. -/
  finrank_eq_two : ∀ e ∈ edgeSet, Module.finrank F e = 2

namespace QGraph

section Basic

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma finiteDimensional_of_finrank_pos {U : Submodule F W} (hU : 0 < Module.finrank F U) :
    FiniteDimensional F U := Module.finite_of_finrank_pos hU
private lemma eq_of_le_of_finrank_eq_pos {U V : Submodule F W} (hle : U ≤ V)
    (hV : 0 < Module.finrank F V) (heq : Module.finrank F U = Module.finrank F V) : U = V :=
  have : FiniteDimensional F V := finiteDimensional_of_finrank_pos hV
  Submodule.eq_of_le_of_finrank_eq hle heq
private lemma span_singleton_le {U : Submodule F W} {w : W} (hw : w ∈ U) : (F ∙ w) ≤ U :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)

theorem finrank_sup_eq_two_iff_ne {X Y : Submodule F W} (hX : Module.finrank F X = 1)
    (hY : Module.finrank F Y = 1) : Module.finrank F ↥(X ⊔ Y) = 2 ↔ X ≠ Y := by
  let p : ℙ F W := Projectivization.mk'' X hX; let r : ℙ F W := Projectivization.mk'' Y hY
  have hp := Projectivization.submodule_mk'' X hX; have hr := Projectivization.submodule_mk'' Y hY
  rw [← hp, ← hr, ← Projectivization.submodule_joinLine,
    Projectivization.finrank_submodule_joinLine_eq_two_iff]
  exact ⟨fun hne hXY ↦ hne (Projectivization.submodule_injective hXY),
    fun hne hpr ↦ hne (hpr ▸ rfl)⟩

theorem exists_finrank_one_sup_eq_of_finrank_eq_two {e : Submodule F W}
    (he : Module.finrank F e = 2) : ∃ X Y : Submodule F W,
      Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ≠ Y ∧ X ≤ e ∧ Y ≤ e ∧ X ⊔ Y = e := by
  have : FiniteDimensional F e := finiteDimensional_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) F e := Module.finBasisOfFinrankEq F e he
  let X : Submodule F W := F ∙ (b 0 : W); let Y : Submodule F W := F ∙ (b 1 : W)
  have hX : Module.finrank F X = 1 := finrank_span_singleton fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hY : Module.finrank F Y = 1 := finrank_span_singleton fun h1 ↦ b.ne_zero 1 (Subtype.ext h1)
  have hXe : X ≤ e := span_singleton_le (b 0).2; have hYe : Y ≤ e := span_singleton_le (b 1).2
  have hne : X ≠ Y := fun hXY ↦ by
    have hmem : (b 1 : W) ∈ X := hXY ▸ Submodule.mem_span_singleton_self (b 1 : W)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc' : c • b 0 = b 1 := Subtype.ext hc
    have hsum : ∑ i : Fin 2, (![c, -1] i) • b i = 0 := by simp [Fin.sum_univ_two, hc']
    simpa using Fintype.linearIndependent_iff.mp b.linearIndependent ![c, -1] hsum 1
  exact ⟨X, Y, hX, hY, hne, hXe, hYe, eq_of_le_of_finrank_eq_pos (sup_le hXe hYe) (by omega)
    (((finrank_sup_eq_two_iff_ne hX hY).mpr hne).trans he.symm)⟩
instance instPartialOrder : PartialOrder (QGraph F W) :=
  PartialOrder.lift edgeSet fun _ _ ↦ QGraph.ext
@[simp, grind =] lemma le_iff {E₁ E₂ : QGraph F W} : E₁ ≤ E₂ ↔ E₁.edgeSet ⊆ E₂.edgeSet := by rfl
instance instOrderBot : OrderBot (QGraph F W) where
  bot := ⟨∅, by simp⟩; bot_le _ := Set.empty_subset _
@[simp, grind =] lemma bot_edgeSet : (⊥ : QGraph F W).edgeSet = ∅ := by rfl
instance instOrderTop : OrderTop (QGraph F W) where
  top := ⟨{e : Submodule F W | Module.finrank F e = 2}, fun _ h ↦ h⟩
  le_top E _ he := E.finrank_eq_two _ he
@[simp, grind =] lemma top_edgeSet :
    (⊤ : QGraph F W).edgeSet = {e : Submodule F W | Module.finrank F e = 2} := by rfl
variable (F W) in
/-- The complete `q`-ary graph on `W` over `F`, whose edges are all `2`-dimensional subspaces. -/
def complete : QGraph F W := ⊤
variable (F W) in lemma complete_def : complete F W = (⊤ : QGraph F W) := by rfl
lemma complete_edgeSet :
    (complete F W).edgeSet = {e : Submodule F W | Module.finrank F e = 2} := by rfl
@[simp, grind =] lemma mem_complete_edgeSet_iff {e : Submodule F W} :
    e ∈ (complete F W).edgeSet ↔ Module.finrank F e = 2 := by rfl
lemma le_complete (E : QGraph F W) : E ≤ complete F W := le_top
variable (F W) in
/-- The vertex set of `q`-ary graphs on `W` over `F`, consisting of all `1`-spaces of `W`. -/
def vertexSet : Set (Submodule F W) := {X : Submodule F W | Module.finrank F X = 1}
variable (F W) in
lemma vertexSet_def : vertexSet F W = {X : Submodule F W | Module.finrank F X = 1} := by rfl
@[simp, grind =] lemma mem_vertexSet_iff {X : Submodule F W} :
    X ∈ vertexSet F W ↔ Module.finrank F X = 1 := by rfl
theorem ncard_vertexSet [Fintype F] [FiniteDimensional F W] :
    (vertexSet F W).ncard = qBinom (Fintype.card F) (Module.finrank F W) 1 := by
  rw [← Nat.card_coe_set_eq, vertexSet_def]
  exact (Submodule.natCard_finrank_eq (F := F) (V := W) 1).trans (by rw [Nat.card_eq_fintype_card])
/-- Two `1`-spaces `X` and `Y` of `W` are adjacent in `E` if `X ⊔ Y ∈ E.edgeSet`. -/
def Adj (E : QGraph F W) (X Y : Submodule F W) : Prop :=
  Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ⊔ Y ∈ E.edgeSet
lemma adj_def (E : QGraph F W) (X Y : Submodule F W) :
    E.Adj X Y = (Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ⊔ Y ∈ E.edgeSet) := by rfl
@[simp, grind =] lemma adj_iff {E : QGraph F W} {X Y : Submodule F W} :
    E.Adj X Y ↔ Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ⊔ Y ∈ E.edgeSet := by rfl
lemma Adj.finrank_left {E : QGraph F W} {X Y} (h : E.Adj X Y) : Module.finrank F X = 1 := h.1
lemma Adj.finrank_right {E : QGraph F W} {X Y} (h : E.Adj X Y) : Module.finrank F Y = 1 := h.2.1
lemma Adj.sup_mem {E : QGraph F W} {X Y} (h : E.Adj X Y) : X ⊔ Y ∈ E.edgeSet := h.2.2
lemma Adj.ne {E : QGraph F W} {X Y : Submodule F W} (h : E.Adj X Y) : X ≠ Y := fun hXY ↦ by
  have h2 := E.finrank_eq_two _ h.sup_mem; rw [hXY, sup_idem, h.finrank_right] at h2; omega
lemma Adj.symm {E : QGraph F W} {X Y : Submodule F W} (h : E.Adj X Y) : E.Adj Y X :=
  ⟨h.finrank_right, h.finrank_left, sup_comm X Y ▸ h.sup_mem⟩
lemma adj_comm {E : QGraph F W} {X Y} : E.Adj X Y ↔ E.Adj Y X := ⟨Adj.symm, Adj.symm⟩
lemma not_adj_self (E : QGraph F W) (X : Submodule F W) : ¬ E.Adj X X := fun h ↦ h.ne rfl
/-- The classical simple graph on `ℙ F W` induced by a `q`-ary graph `E`. -/
def projGraph (E : QGraph F W) : SimpleGraph (ℙ F W) where
  Adj p r := p.submodule ⊔ r.submodule ∈ E.edgeSet
  symm := ⟨fun _ _ h ↦ by rwa [sup_comm]⟩
  loopless := ⟨fun p h ↦ by
    have h2 := E.finrank_eq_two _ h; rw [sup_idem, p.finrank_submodule] at h2; omega⟩
@[simp, grind =] lemma projGraph_adj {E : QGraph F W} {p r : ℙ F W} :
    E.projGraph.Adj p r ↔ p.submodule ⊔ r.submodule ∈ E.edgeSet := by rfl
lemma projGraph_adj_iff_adj {E : QGraph F W} {p r : ℙ F W} :
    E.projGraph.Adj p r ↔ E.Adj p.submodule r.submodule := by
  simp [adj_iff, p.finrank_submodule, r.finrank_submodule]
/-- The set of projective lines in `Projectivization.Subspace F W` corresponding to `E.edgeSet`. -/
def projectiveLines (E : QGraph F W) : Set (Projectivization.Subspace F W) :=
  {L : Projectivization.Subspace F W | L.submodule ∈ E.edgeSet}
lemma projectiveLines_def (E : QGraph F W) :
    E.projectiveLines = {L : Projectivization.Subspace F W | L.submodule ∈ E.edgeSet} := by rfl
@[simp, grind =] lemma mem_projectiveLines_iff {E : QGraph F W}
    {L : Projectivization.Subspace F W} : L ∈ E.projectiveLines ↔ L.submodule ∈ E.edgeSet := by rfl
lemma joinLine_mem_projectiveLines_iff {E : QGraph F W} {p r : ℙ F W} :
    Projectivization.joinLine p r ∈ E.projectiveLines ↔ E.projGraph.Adj p r := by
  rw [mem_projectiveLines_iff, Projectivization.submodule_joinLine, projGraph_adj]
private lemma commonNeighbors_projGraph_eq (E : QGraph F W) (p r : ℙ F W) :
    E.projGraph.commonNeighbors p r =
      {x : ℙ F W | Projectivization.joinLine x p ∈ E.projectiveLines ∧
        Projectivization.joinLine x r ∈ E.projectiveLines} := by
  ext x; simp [SimpleGraph.mem_commonNeighbors, Projectivization.submodule_joinLine, sup_comm]
variable (F W) in
/-- Equivalence identifying `q`-ary graphs on `W` with subsets of projective lines. -/
def equivProjectiveLineSubsets :
    QGraph F W ≃ {S : Set (Projectivization.Subspace F W) //
      ∀ L ∈ S, Module.finrank F L.submodule = 2} where
  toFun E := ⟨E.projectiveLines, fun L hL ↦ E.finrank_eq_two L.submodule hL⟩
  invFun S := ⟨{e : Submodule F W | e.projectivization ∈ S.1}, fun e he ↦ by
    have h := S.2 e.projectivization he
    rwa [Projectivization.Subspace.submodule.apply_symm_apply] at h⟩
  left_inv E := by ext e; simp [mem_projectiveLines_iff]
  right_inv S := by ext L; simp [mem_projectiveLines_iff]
@[simp] lemma coe_equivProjectiveLineSubsets_apply (E : QGraph F W) :
    ((equivProjectiveLineSubsets F W E) : Set (Projectivization.Subspace F W)) =
      E.projectiveLines := by rfl
/-- The closed vertex neighborhood `N_E(X)` of `X` (`X` together with vertices adjacent to `X`). -/
def neighborVertices (E : QGraph F W) (X : Submodule F W) : Set (Submodule F W) :=
  {Y : Submodule F W | Module.finrank F Y = 1 ∧ (Y = X ∨ E.Adj X Y)}
lemma neighborVertices_def (E : QGraph F W) (X : Submodule F W) :
    E.neighborVertices X =
      {Y : Submodule F W | Module.finrank F Y = 1 ∧ (Y = X ∨ E.Adj X Y)} := by rfl
@[simp, grind =] lemma mem_neighborVertices_iff {E : QGraph F W} {X Y : Submodule F W} :
    Y ∈ E.neighborVertices X ↔ Module.finrank F Y = 1 ∧ (Y = X ∨ E.Adj X Y) := by rfl
lemma self_mem_neighborVertices {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) : X ∈ E.neighborVertices X := ⟨hX, Or.inl rfl⟩
lemma mem_neighborVertices_comm {E : QGraph F W} {X Y : Submodule F W}
    (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) :
    Y ∈ E.neighborVertices X ↔ X ∈ E.neighborVertices Y := by
  rw [mem_neighborVertices_iff, mem_neighborVertices_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hX, h.imp Eq.symm Adj.symm⟩, fun ⟨_, h⟩ ↦ ⟨hY, h.imp Eq.symm Adj.symm⟩⟩
/-- The vector neighborhood of `X` in `E`, defined as `⋃ Y ∈ E.neighborVertices X, (Y : Set W)`. -/
def vectorNeighborhood (E : QGraph F W) (X : Submodule F W) : Set W :=
  ⋃ Y ∈ E.neighborVertices X, (Y : Set W)
lemma vectorNeighborhood_def (E : QGraph F W) (X : Submodule F W) :
    E.vectorNeighborhood X = ⋃ Y ∈ E.neighborVertices X, (Y : Set W) := by rfl
@[simp, grind =] lemma mem_vectorNeighborhood_iff {E : QGraph F W} {X : Submodule F W} {w : W} :
    w ∈ E.vectorNeighborhood X ↔ ∃ Y ∈ E.neighborVertices X, w ∈ Y := by
  simp [vectorNeighborhood_def]
/-- The subspace spanned by the closed vertex neighborhood `E.neighborVertices X`. -/
def neighborSubmodule (E : QGraph F W) (X : Submodule F W) : Submodule F W :=
  sSup (E.neighborVertices X)
lemma neighborSubmodule_def (E : QGraph F W) (X : Submodule F W) :
    E.neighborSubmodule X = sSup (E.neighborVertices X) := by rfl
lemma le_neighborSubmodule_of_mem {E : QGraph F W} {X Y : Submodule F W}
    (hY : Y ∈ E.neighborVertices X) : Y ≤ E.neighborSubmodule X := by
  rw [neighborSubmodule_def]; exact le_sSup hY
lemma self_le_neighborSubmodule {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) : X ≤ E.neighborSubmodule X :=
  le_neighborSubmodule_of_mem (self_mem_neighborVertices hX)
lemma vectorNeighborhood_subset_neighborSubmodule (E : QGraph F W) (X : Submodule F W) :
    E.vectorNeighborhood X ⊆ (E.neighborSubmodule X : Set W) := by
  rintro w hw; rcases mem_vectorNeighborhood_iff.mp hw with ⟨Y, hY, hwY⟩
  exact (le_neighborSubmodule_of_mem hY : (Y : Set W) ⊆ _) hwY
theorem neighborVertices_eq_singleton_of_isolated {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) (hiso : ∀ Y, ¬ E.Adj X Y) : E.neighborVertices X = {X} := by
  ext Y; simp only [mem_neighborVertices_iff, Set.mem_singleton_iff, hiso Y, or_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hX, h⟩⟩
theorem vectorNeighborhood_eq_of_isolated {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) (hiso : ∀ Y, ¬ E.Adj X Y) :
    E.vectorNeighborhood X = (X : Set W) := by
  rw [vectorNeighborhood_def, neighborVertices_eq_singleton_of_isolated hX hiso,
    Set.biUnion_singleton]
theorem neighborSubmodule_eq_of_isolated {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) (hiso : ∀ Y, ¬ E.Adj X Y) : E.neighborSubmodule X = X := by
  rw [neighborSubmodule_def, neighborVertices_eq_singleton_of_isolated hX hiso, sSup_singleton]
theorem vectorNeighborhood_eq_biUnion_of_exists_adj {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) (hex : ∃ Y, E.Adj X Y) :
    E.vectorNeighborhood X = ⋃ (e ∈ E.edgeSet) (_ : X ≤ e), (e : Set W) := by
  rcases hex with ⟨Y₀, hY₀⟩
  ext w; simp only [mem_vectorNeighborhood_iff, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  refine ⟨fun ⟨Y, hY, hw⟩ ↦ (mem_neighborVertices_iff.mp hY).2.elim
    (fun hYX ↦ ⟨X ⊔ Y₀, hY₀.sup_mem, le_sup_left, Submodule.mem_sup_left (hYX ▸ hw)⟩)
    (fun hadj ↦ ⟨X ⊔ Y, hadj.sup_mem, le_sup_left, Submodule.mem_sup_right hw⟩),
    fun ⟨e, he, hXe, hwe⟩ ↦ ?_⟩
  by_cases hwX : w ∈ X
  · exact ⟨X, self_mem_neighborVertices hX, hwX⟩
  · have hw0 : w ≠ 0 := fun h0 ↦ hwX (h0 ▸ X.zero_mem)
    have hY : Module.finrank F (F ∙ w) = 1 := finrank_span_singleton hw0
    have hYX : (F ∙ w) ≠ X := fun heq ↦ hwX (heq ▸ Submodule.mem_span_singleton_self w)
    have hsup : X ⊔ (F ∙ w) = e := eq_of_le_of_finrank_eq_pos (sup_le hXe (span_singleton_le hwe))
      (by have := E.finrank_eq_two e he; omega)
      (((finrank_sup_eq_two_iff_ne hX hY).mpr hYX.symm).trans (E.finrank_eq_two e he).symm)
    exact ⟨F ∙ w, ⟨hY, Or.inr ⟨hX, hY, hsup.symm ▸ he⟩⟩, Submodule.mem_span_singleton_self w⟩
theorem neighborSubmodule_eq_biSup_of_exists_adj {E : QGraph F W} {X : Submodule F W}
    (hX : Module.finrank F X = 1) (hex : ∃ Y, E.Adj X Y) :
    E.neighborSubmodule X = ⨆ (e ∈ E.edgeSet) (_ : X ≤ e), e := by
  rcases hex with ⟨Y₀, hY₀⟩; rw [neighborSubmodule_def]; apply le_antisymm
  · refine sSup_le fun Y hY ↦ (mem_neighborVertices_iff.mp hY).2.elim (fun hYX ↦ ?_) fun hadj ↦
      le_iSup₂_of_le (X ⊔ Y) hadj.sup_mem (le_iSup_of_le le_sup_left le_sup_right)
    rw [hYX]; exact le_iSup₂_of_le (X ⊔ Y₀) hY₀.sup_mem (le_iSup_of_le le_sup_left le_sup_left)
  · refine iSup₂_le fun e he ↦ iSup_le fun hXe w hwe ↦
      vectorNeighborhood_subset_neighborSubmodule E X (by
        rw [vectorNeighborhood_eq_biUnion_of_exists_adj hX ⟨Y₀, hY₀⟩]
        exact Set.mem_biUnion he (Set.mem_iUnion.mpr ⟨hXe, hwe⟩))

/-- A `q`-ary graph `E` is `k`-regular if every `1`-space `X` has subspace neighborhood of
dimension `k + 1`. -/
def IsRegular (E : QGraph F W) (k : ℕ) : Prop :=
  ∀ X : Submodule F W, Module.finrank F X = 1 →
    (E.neighborSubmodule X : Set W) = E.vectorNeighborhood X ∧
      Module.finrank F (E.neighborSubmodule X) = k + 1
lemma isRegular_def (E : QGraph F W) (k : ℕ) :
    E.IsRegular k = (∀ X : Submodule F W, Module.finrank F X = 1 →
      (E.neighborSubmodule X : Set W) = E.vectorNeighborhood X ∧
        Module.finrank F (E.neighborSubmodule X) = k + 1) := by rfl
@[simp, grind =] lemma isRegular_iff {E : QGraph F W} {k : ℕ} :
    E.IsRegular k ↔ ∀ X : Submodule F W, Module.finrank F X = 1 →
      (E.neighborSubmodule X : Set W) = E.vectorNeighborhood X ∧
        Module.finrank F (E.neighborSubmodule X) = k + 1 := by rfl
lemma IsRegular.coe_neighborSubmodule {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (E.neighborSubmodule X : Set W) = E.vectorNeighborhood X := (h X hX).1
lemma IsRegular.finrank_neighborSubmodule {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    Module.finrank F (E.neighborSubmodule X) = k + 1 := (h X hX).2
lemma IsRegular.finiteDimensional_neighborSubmodule {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    FiniteDimensional F (E.neighborSubmodule X) :=
  finiteDimensional_of_finrank_pos (by rw [h.finrank_neighborSubmodule hX]; omega)

theorem IsRegular.le_neighborSubmodule_iff {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) :
    Y ≤ E.neighborSubmodule X ↔ Y ∈ E.neighborVertices X := by
  refine ⟨fun hle ↦ ?_, le_neighborSubmodule_of_mem⟩
  let p : ℙ F W := Projectivization.mk'' Y hY
  have hpY : p.submodule = Y := Projectivization.submodule_mk'' Y hY
  have hrepY : p.rep ∈ Y := by
    rw [← hpY, Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self p.rep
  have hrepV : p.rep ∈ E.vectorNeighborhood X := by
    rw [← h.coe_neighborSubmodule hX]; exact hle hrepY
  rcases mem_vectorNeighborhood_iff.mp hrepV with ⟨Z, hZ, hrepZ⟩
  have hYZ : Y ≤ Z := hpY ▸ Projectivization.submodule_eq p ▸ span_singleton_le hrepZ
  have hZdim : Module.finrank F Z = 1 := (mem_neighborVertices_iff.mp hZ).1
  exact eq_of_le_of_finrank_eq_pos hYZ (by omega) (hY.trans hZdim.symm) ▸ hZ

theorem IsRegular.neighborVertices_eq_setOf_le {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    E.neighborVertices X =
      {Y : Submodule F W | Module.finrank F Y = 1 ∧ Y ≤ E.neighborSubmodule X} :=
  Set.ext fun _ ↦ ⟨fun hY ↦ ⟨(mem_neighborVertices_iff.mp hY).1, le_neighborSubmodule_of_mem hY⟩,
    fun ⟨hY, hle⟩ ↦ (h.le_neighborSubmodule_iff hX hY).mp hle⟩
theorem IsRegular.neighborVertices_inter_eq_setOf_le_inf {E : QGraph F W} {k : ℕ}
    (h : E.IsRegular k) {X Y : Submodule F W} (hX : Module.finrank F X = 1)
    (hY : Module.finrank F Y = 1) :
    E.neighborVertices X ∩ E.neighborVertices Y = {Z : Submodule F W |
      Module.finrank F Z = 1 ∧ Z ≤ E.neighborSubmodule X ⊓ E.neighborSubmodule Y} := by
  ext Z; simp only [Set.mem_inter_iff, h.neighborVertices_eq_setOf_le hX,
    h.neighborVertices_eq_setOf_le hY, Set.mem_ofPred, le_inf_iff]; tauto
theorem IsRegular.le_neighborSubmodule_comm {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1) :
    Y ≤ E.neighborSubmodule X ↔ X ≤ E.neighborSubmodule Y := by
  rw [h.le_neighborSubmodule_iff hX hY, h.le_neighborSubmodule_iff hY hX,
    mem_neighborVertices_comm hX hY]
theorem IsRegular.adj_iff_le_neighborSubmodule {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1)
    (hne : X ≠ Y) : E.Adj X Y ↔ Y ≤ E.neighborSubmodule X := by
  rw [h.le_neighborSubmodule_iff hX hY, mem_neighborVertices_iff]; simp [hY, hne.symm]
theorem IsRegular.sup_mem_edgeSet_iff {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1)
    (hne : X ≠ Y) : X ⊔ Y ∈ E.edgeSet ↔ Y ≤ E.neighborSubmodule X := by
  rw [← h.adj_iff_le_neighborSubmodule hX hY hne, adj_iff]; simp [hX, hY]
theorem IsRegular.finrank_quotient_neighborSubmodule {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    Module.finrank F (E.neighborSubmodule X ⧸ X.comap (E.neighborSubmodule X).subtype) = k := by
  have : FiniteDimensional F (E.neighborSubmodule X) := h.finiteDimensional_neighborSubmodule hX
  have htot := Submodule.finrank_quotient_add_finrank (X.comap (E.neighborSubmodule X).subtype)
  have hcomap : Module.finrank F (X.comap (E.neighborSubmodule X).subtype) = 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (self_le_neighborSubmodule hX)), hX]
  rw [h.finrank_neighborSubmodule hX, hcomap] at htot; omega

private lemma mem_singleton_union_projectiveLines_iff (E : QGraph F W) (p r : ℙ F W) :
    r ∈ ({p} ∪ ⋃ (L ∈ E.projectiveLines) (_ : p ∈ L), (L : Set (ℙ F W))) ↔
      r.submodule ∈ E.neighborVertices p.submodule := by
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, SetLike.mem_coe, exists_prop,
    mem_neighborVertices_iff, r.finrank_submodule, true_and, ← projGraph_adj_iff_adj]
  refine ⟨?_, fun h ↦ h.imp (fun heq ↦ Projectivization.submodule_injective heq) fun hadj ↦
    ⟨Projectivization.joinLine p r, joinLine_mem_projectiveLines_iff.mpr hadj,
      Projectivization.mem_joinLine_left p r, Projectivization.mem_joinLine_right p r⟩⟩
  rintro (rfl | ⟨L, hL, hpL, hrL⟩); · exact Or.inl rfl
  by_cases hrp : r = p; · exact Or.inl (congrArg _ hrp)
  have hjoin : Projectivization.joinLine p r = L := Projectivization.Subspace.submodule.injective
    (eq_of_le_of_finrank_eq_pos (Projectivization.Subspace.submodule.monotone
      (Projectivization.joinLine_le_iff.mpr ⟨hpL, hrL⟩)) (by have := E.finrank_eq_two _ hL; omega)
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hrp)).trans
        (E.finrank_eq_two _ hL).symm))
  exact Or.inr (joinLine_mem_projectiveLines_iff.mp (hjoin.symm ▸ hL))

theorem isRegular_iff_projective {E : QGraph F W} {k : ℕ} :
    E.IsRegular k ↔ ∀ p : ℙ F W,
      ({p} ∪ ⋃ (L ∈ E.projectiveLines) (_ : p ∈ L), (L : Set (ℙ F W))) =
        ((E.neighborSubmodule p.submodule).projectivization : Set (ℙ F W)) ∧
        Module.finrank F (E.neighborSubmodule p.submodule) = k + 1 := by
  refine ⟨fun h p ↦ ⟨Set.ext fun r ↦ ?_, h.finrank_neighborSubmodule p.finrank_submodule⟩, ?_⟩
  · rw [mem_singleton_union_projectiveLines_iff, SetLike.mem_coe,
      Submodule.mem_projectivization_iff_submodule_le,
      h.le_neighborSubmodule_iff p.finrank_submodule r.finrank_submodule]
  · intro h X hX
    let p : ℙ F W := Projectivization.mk'' X hX
    have hpX : p.submodule = X := Projectivization.submodule_mk'' X hX
    rcases h p with ⟨hset, hdim⟩; rw [hpX] at hset hdim
    refine ⟨Set.Subset.antisymm (fun w hw ↦ ?_) (vectorNeighborhood_subset_neighborSubmodule E X),
      hdim⟩
    by_cases hw0 : w = 0
    · exact mem_vectorNeighborhood_iff.mpr ⟨X, self_mem_neighborVertices hX, hw0 ▸ X.zero_mem⟩
    · let r : ℙ F W := Projectivization.mk F w hw0
      have hr : r.submodule ∈ E.neighborVertices X := by
        rw [← hpX, ← mem_singleton_union_projectiveLines_iff, hset]
        exact (Submodule.mk_mem_projectivization_iff _ hw0).mpr hw
      exact mem_vectorNeighborhood_iff.mpr ⟨r.submodule, hr,
        by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self w⟩

/-- The `q`-ary graph whose edges are all `2`-spaces contained in at least one member of `S`. -/
def ofSpread (S : Set (Submodule F W)) : QGraph F W where
  edgeSet := {e : Submodule F W | Module.finrank F e = 2 ∧ ∃ U ∈ S, e ≤ U}
  finrank_eq_two _ he := he.1
lemma ofSpread_def (S : Set (Submodule F W)) :
    ofSpread S =
      ⟨{e : Submodule F W | Module.finrank F e = 2 ∧ ∃ U ∈ S, e ≤ U}, fun _ he ↦ he.1⟩ := by rfl
lemma ofSpread_edgeSet (S : Set (Submodule F W)) :
    (ofSpread S).edgeSet = {e : Submodule F W | Module.finrank F e = 2 ∧ ∃ U ∈ S, e ≤ U} := by rfl
@[simp, grind =] lemma mem_ofSpread_edgeSet_iff {S : Set (Submodule F W)} {e : Submodule F W} :
    e ∈ (ofSpread S).edgeSet ↔ Module.finrank F e = 2 ∧ ∃ U ∈ S, e ≤ U := by rfl
lemma ofSpread_adj_iff {S : Set (Submodule F W)} {X Y : Submodule F W} :
    (ofSpread S).Adj X Y ↔
      Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ≠ Y ∧ ∃ U ∈ S, X ≤ U ∧ Y ≤ U := by
  rw [adj_iff, mem_ofSpread_edgeSet_iff]
  exact ⟨fun ⟨hX, hY, h2, U, hU, hle⟩ ↦ ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mp h2,
      U, hU, le_sup_left.trans hle, le_sup_right.trans hle⟩,
    fun ⟨hX, hY, hne, U, hU, hXU, hYU⟩ ↦
      ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mpr hne, U, hU, sup_le hXU hYU⟩⟩

/-- The `q`-ary graph whose edges are the totally isotropic `2`-spaces of a bilinear form `B`. -/
def ofSymplecticForm (B : LinearMap.BilinForm F W) : QGraph F W where
  edgeSet := {e : Submodule F W | Module.finrank F e = 2 ∧ B.IsIsotropic e}
  finrank_eq_two _ he := he.1
lemma ofSymplecticForm_def (B : LinearMap.BilinForm F W) :
    ofSymplecticForm B =
      ⟨{e : Submodule F W | Module.finrank F e = 2 ∧ B.IsIsotropic e}, fun _ he ↦ he.1⟩ := by rfl
lemma ofSymplecticForm_edgeSet (B : LinearMap.BilinForm F W) :
    (ofSymplecticForm B).edgeSet =
      {e : Submodule F W | Module.finrank F e = 2 ∧ B.IsIsotropic e} := by rfl
@[simp, grind =] lemma mem_ofSymplecticForm_edgeSet_iff {B : LinearMap.BilinForm F W}
    {e : Submodule F W} :
    e ∈ (ofSymplecticForm B).edgeSet ↔ Module.finrank F e = 2 ∧ B.IsIsotropic e := by rfl
lemma ofSymplecticForm_adj_iff {B : LinearMap.BilinForm F W} {X Y : Submodule F W} :
    (ofSymplecticForm B).Adj X Y ↔
      Module.finrank F X = 1 ∧ Module.finrank F Y = 1 ∧ X ≠ Y ∧ B.IsIsotropic (X ⊔ Y) := by
  rw [adj_iff, mem_ofSymplecticForm_edgeSet_iff]
  exact ⟨fun ⟨hX, hY, h2, hiso⟩ ↦ ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mp h2, hiso⟩,
    fun ⟨hX, hY, hne, hiso⟩ ↦ ⟨hX, hY, (finrank_sup_eq_two_iff_ne hX hY).mpr hne, hiso⟩⟩

/-- Membership in `RG(v, k; q)`: `dim_F(W) = v` and `E` is `k`-regular. -/
def IsRGWith (E : QGraph F W) (v k : ℕ) : Prop := Module.finrank F W = v ∧ E.IsRegular k
lemma isRGWith_def (E : QGraph F W) (v k : ℕ) :
    E.IsRGWith v k = (Module.finrank F W = v ∧ E.IsRegular k) := by rfl
@[simp, grind =] lemma isRGWith_iff {E : QGraph F W} {v k : ℕ} :
    E.IsRGWith v k ↔ Module.finrank F W = v ∧ E.IsRegular k := by rfl
lemma IsRGWith.finrank_eq {E : QGraph F W} {v k : ℕ} (h : E.IsRGWith v k) :
    Module.finrank F W = v := h.1
lemma IsRGWith.isRegular {E : QGraph F W} {v k : ℕ} (h : E.IsRGWith v k) : E.IsRegular k := h.2
lemma IsRGWith.add_one_le {E : QGraph F W} {v k : ℕ} (h : E.IsRGWith v k) (hv : 0 < v) :
    k + 1 ≤ v := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (h.finrank_eq.symm ▸ hv)
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W) (h := 1)
      (by rw [finrank_top, h.finrank_eq]; omega) with ⟨X, _, hX⟩
  have hle := Submodule.finrank_le (E.neighborSubmodule X)
  rw [h.isRegular.finrank_neighborSubmodule hX, h.finrank_eq] at hle; exact hle

/-- Membership in `SRG(v, k, l, μ; q)` via closed-neighborhood intersection counts. -/
def IsSRGWith (E : QGraph F W) (v k l μ : ℕ) : Prop :=
  E.IsRGWith v k ∧ ∀ X Y : Submodule F W, Module.finrank F X = 1 → Module.finrank F Y = 1 →
    X ≠ Y → ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard =
      @ite ℕ (E.Adj X Y) (Classical.dec _) l μ
lemma isSRGWith_def (E : QGraph F W) (v k l μ : ℕ) :
    E.IsSRGWith v k l μ = (E.IsRGWith v k ∧ ∀ X Y : Submodule F W, Module.finrank F X = 1 →
      Module.finrank F Y = 1 → X ≠ Y →
        ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard =
          @ite ℕ (E.Adj X Y) (Classical.dec _) l μ) := by rfl
@[simp, grind =] lemma isSRGWith_iff {E : QGraph F W} {v k l μ : ℕ} :
    E.IsSRGWith v k l μ ↔ E.IsRGWith v k ∧ ∀ X Y : Submodule F W, Module.finrank F X = 1 →
      Module.finrank F Y = 1 → X ≠ Y →
        ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard =
          @ite ℕ (E.Adj X Y) (Classical.dec _) l μ := by rfl
lemma IsSRGWith.isRGWith {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ) :
    E.IsRGWith v k := h.1
lemma IsSRGWith.isRegular {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ) :
    E.IsRegular k := h.1.isRegular
lemma IsSRGWith.finrank_eq {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ) :
    Module.finrank F W = v := h.1.finrank_eq
lemma IsSRGWith.ncard_sdiff_of_adj {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ)
    {X Y : Submodule F W} (hadj : E.Adj X Y) :
    ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard = l := by
  have h2 := (isSRGWith_iff.mp h).2 X Y hadj.finrank_left hadj.finrank_right hadj.ne
  split_ifs at h2; exact h2
lemma IsSRGWith.ncard_sdiff_of_not_adj {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ)
    {X Y : Submodule F W} (hX : Module.finrank F X = 1) (hY : Module.finrank F Y = 1)
    (hne : X ≠ Y) (hnadj : ¬ E.Adj X Y) :
    ((E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y}).ncard = μ := by
  have h2 := (isSRGWith_iff.mp h).2 X Y hX hY hne; split_ifs at h2; exact h2

theorem IsSRGWith.ncard_neighborVertices_inter_of_not_adj {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) {X Y : Submodule F W} (hX : Module.finrank F X = 1)
    (hY : Module.finrank F Y = 1) (hne : X ≠ Y) (hnadj : ¬ E.Adj X Y) :
    (E.neighborVertices X ∩ E.neighborVertices Y).ncard = μ := by
  have hsdiff : (E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y} =
      E.neighborVertices X ∩ E.neighborVertices Y := by
    ext Z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro ⟨hZX, hZY⟩ (rfl | rfl)
    · exact (mem_neighborVertices_iff.mp hZY).2.elim hne fun hadj ↦ hnadj hadj.symm
    · exact (mem_neighborVertices_iff.mp hZX).2.elim (hne ∘ Eq.symm) hnadj
  rw [← hsdiff, h.ncard_sdiff_of_not_adj hX hY hne hnadj]

private lemma commonNeighbors_sdiff_eq (E : QGraph F W) (X Y : Submodule F W) :
    (E.neighborVertices X ∩ E.neighborVertices Y) \ {X, Y} =
      {Z : Submodule F W | E.Adj X Z ∧ E.Adj Y Z} := by
  ext Z; simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborVertices_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred]
  refine ⟨?_, fun ⟨hXZ, hYZ⟩ ↦ ⟨⟨⟨hXZ.finrank_right, Or.inr hXZ⟩, ⟨hYZ.finrank_right, Or.inr hYZ⟩⟩,
    fun h ↦ h.elim (hXZ.ne ∘ Eq.symm) (hYZ.ne ∘ Eq.symm)⟩⟩
  rintro ⟨⟨⟨_, rfl | hXZ⟩, ⟨_, rfl | hYZ⟩⟩, hne⟩ <;>
    first | exact (hne (Or.inl rfl)).elim | exact (hne (Or.inr rfl)).elim | exact ⟨hXZ, hYZ⟩

theorem isSRGWith_iff_ncard_projective {E : QGraph F W} {v k l μ : ℕ} :
    E.IsSRGWith v k l μ ↔ E.IsRGWith v k ∧ ∀ y z : ℙ F W, y ≠ z →
      {x : ℙ F W | Projectivization.joinLine x y ∈ E.projectiveLines ∧
          Projectivization.joinLine x z ∈ E.projectiveLines}.ncard =
        @ite ℕ (Projectivization.joinLine y z ∈ E.projectiveLines) (Classical.dec _) l μ := by
  classical
  have hpt (y z : ℙ F W) :
      ({x : ℙ F W | Projectivization.joinLine x y ∈ E.projectiveLines ∧
          Projectivization.joinLine x z ∈ E.projectiveLines}.ncard =
        @ite ℕ (Projectivization.joinLine y z ∈ E.projectiveLines) (Classical.dec _) l μ) ↔
      ((E.neighborVertices y.submodule ∩ E.neighborVertices z.submodule) \
        {y.submodule, z.submodule}).ncard =
        @ite ℕ (E.Adj y.submodule z.submodule) (Classical.dec _) l μ := by
    have himg : Projectivization.submodule ''
        {x : ℙ F W | Projectivization.joinLine x y ∈ E.projectiveLines ∧
          Projectivization.joinLine x z ∈ E.projectiveLines} =
        {Z : Submodule F W | E.Adj y.submodule Z ∧ E.Adj z.submodule Z} := by
      ext Z; simp only [Set.mem_image, Set.mem_ofPred, joinLine_mem_projectiveLines_iff,
        projGraph_adj_iff_adj]
      exact ⟨fun ⟨x, h, hxZ⟩ ↦ hxZ ▸ ⟨h.1.symm, h.2.symm⟩, fun ⟨hyZ, hzZ⟩ ↦
        ⟨Projectivization.mk'' Z hyZ.finrank_right,
          ⟨by rw [Projectivization.submodule_mk'']; exact ⟨hyZ.symm, hzZ.symm⟩,
            Projectivization.submodule_mk'' Z hyZ.finrank_right⟩⟩⟩
    rw [commonNeighbors_sdiff_eq, ← himg,
      Set.ncard_image_of_injective _ Projectivization.submodule_injective,
      if_congr (joinLine_mem_projectiveLines_iff.trans projGraph_adj_iff_adj) rfl rfl]
  rw [isSRGWith_iff]; refine and_congr_right fun _ ↦
    ⟨fun h y z hyz ↦ (hpt y z).mpr (h _ _ y.finrank_submodule z.finrank_submodule
      fun heq ↦ hyz (Projectivization.submodule_injective heq)), fun h X Y hX hY hXY ↦ ?_⟩
  let y : ℙ F W := Projectivization.mk'' X hX; let z : ℙ F W := Projectivization.mk'' Y hY
  have hy : y.submodule = X := Projectivization.submodule_mk'' X hX
  have hz : z.submodule = Y := Projectivization.submodule_mk'' Y hY
  have h' := (hpt y z).mp (h y z fun heq ↦ hXY (by rw [← hy, ← hz, heq])); rwa [hy, hz] at h'

end Basic
section FiniteDim
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem two_le_finrank_inf_of_adj {E : QGraph F W} {X Y : Submodule F W} (hadj : E.Adj X Y) :
    2 ≤ Module.finrank F ↥(E.neighborSubmodule X ⊓ E.neighborSubmodule Y) := by
  have hle : X ⊔ Y ≤ E.neighborSubmodule X ⊓ E.neighborSubmodule Y :=
    le_inf (sup_le (self_le_neighborSubmodule hadj.finrank_left)
        (le_neighborSubmodule_of_mem ⟨hadj.finrank_right, Or.inr hadj⟩))
      (sup_le (le_neighborSubmodule_of_mem ⟨hadj.finrank_left, Or.inr hadj.symm⟩)
        (self_le_neighborSubmodule hadj.finrank_right))
  exact (finrank_sup_eq_two_iff_ne hadj.finrank_left hadj.finrank_right).mpr hadj.ne ▸
    Submodule.finrank_mono hle

private lemma finite_submodule [Finite F] : Finite (Submodule F W) :=
  have : Finite W := Module.finite_of_finite F
  Finite.of_injective (SetLike.coe : Submodule F W → Set W) SetLike.coe_injective

theorem ncard_setOf_finrank_eq_and_le [Fintype F] (U : Submodule F W) (d : ℕ) :
    {Z : Submodule F W | Module.finrank F Z = d ∧ Z ≤ U}.ncard =
      qBinom (Fintype.card F) (Module.finrank F U) d := by
  have hset : {Z : Submodule F W | Module.finrank F Z = d ∧ Z ≤ U} =
      {Z : Submodule F W | Z ≤ U ∧ Module.finrank F Z = d} := Set.ext fun _ ↦ and_comm
  rw [hset, ← Nat.card_coe_set_eq]
  exact (Submodule.natCard_le_and_finrank_eq U d).trans (by rw [Nat.card_eq_fintype_card])

theorem IsRegular.ncard_neighborVertices [Fintype F] {E : QGraph F W} {k : ℕ} (h : E.IsRegular k)
    {X : Submodule F W} (hX : Module.finrank F X = 1) :
    (E.neighborVertices X).ncard = qBinom (Fintype.card F) (k + 1) 1 := by
  rw [h.neighborVertices_eq_setOf_le hX, ncard_setOf_finrank_eq_and_le,
    h.finrank_neighborSubmodule hX]
theorem IsRegular.ncard_neighborVertices_inter [Fintype F] {E : QGraph F W} {k : ℕ}
    (h : E.IsRegular k) {X Y : Submodule F W} (hX : Module.finrank F X = 1)
    (hY : Module.finrank F Y = 1) :
    (E.neighborVertices X ∩ E.neighborVertices Y).ncard = qBinom (Fintype.card F)
      (Module.finrank F ↥(E.neighborSubmodule X ⊓ E.neighborSubmodule Y)) 1 := by
  rw [h.neighborVertices_inter_eq_setOf_le_inf hX hY, ncard_setOf_finrank_eq_and_le]
theorem IsSRGWith.ncard_neighborVertices_inter_of_adj [Finite F] {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) {X Y : Submodule F W} (hadj : E.Adj X Y) :
    (E.neighborVertices X ∩ E.neighborVertices Y).ncard = l + 2 := by
  have : Finite (Submodule F W) := finite_submodule
  have hsub : ({X, Y} : Set (Submodule F W)) ⊆ E.neighborVertices X ∩ E.neighborVertices Y :=
    Set.pair_subset
      ⟨self_mem_neighborVertices hadj.finrank_left, hadj.finrank_left, Or.inr hadj.symm⟩
      ⟨⟨hadj.finrank_right, Or.inr hadj⟩, self_mem_neighborVertices hadj.finrank_right⟩
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  rw [h.ncard_sdiff_of_adj hadj, Set.ncard_pair hadj.ne] at hadd; exact hadd.symm
theorem IsSRGWith.qBinom_finrank_inf_of_adj [Fintype F] {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) {X Y : Submodule F W} (hadj : E.Adj X Y) :
    qBinom (Fintype.card F)
        (Module.finrank F ↥(E.neighborSubmodule X ⊓ E.neighborSubmodule Y)) 1 = l + 2 := by
  rw [← h.isRegular.ncard_neighborVertices_inter hadj.finrank_left hadj.finrank_right,
    h.ncard_neighborVertices_inter_of_adj hadj]
theorem IsSRGWith.qBinom_finrank_inf_of_not_adj [Fintype F] {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) {X Y : Submodule F W} (hX : Module.finrank F X = 1)
    (hY : Module.finrank F Y = 1) (hne : X ≠ Y) (hnadj : ¬ E.Adj X Y) :
    qBinom (Fintype.card F)
        (Module.finrank F ↥(E.neighborSubmodule X ⊓ E.neighborSubmodule Y)) 1 = μ := by
  rw [← h.isRegular.ncard_neighborVertices_inter hX hY,
    h.ncard_neighborVertices_inter_of_not_adj hX hY hne hnadj]

/-- Every `E ∈ SRG(v, k, l, μ; q)` induces `E.projGraph ∈ SRG([v]_q, [k+1]_q - 1, l, μ)` on
`ℙ F W`. -/
theorem IsSRGWith.projGraph_isSRGWith [Fintype F] {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) [DecidableRel E.projGraph.Adj] :
    E.projGraph.IsSRGWith (qBinom (Fintype.card F) v 1)
      (qBinom (Fintype.card F) (k + 1) 1 - 1) l μ := by
  have hcn (p r : ℙ F W) (hne : p ≠ r) : Fintype.card (E.projGraph.commonNeighbors p r) =
      if E.projGraph.Adj p r then l else μ := by
    classical
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, commonNeighbors_projGraph_eq,
      (isSRGWith_iff_ncard_projective.mp h).2 p r hne]
    exact if_congr joinLine_mem_projectiveLines_iff rfl rfl
  refine ⟨?_, fun p ↦ ?_, fun p r hadj ↦ ?_, fun p r hne hnadj ↦ ?_⟩
  · rw [← Nat.card_eq_fintype_card, Nat.card_congr (Projectivization.equivSubmodule F W),
      Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card, h.finrank_eq]
  · change #(E.projGraph.neighborFinset p) = qBinom (Fintype.card F) (k + 1) 1 - 1
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset,
      ← Set.ncard_image_of_injective _ Projectivization.submodule_injective]
    have himg : Projectivization.submodule '' E.projGraph.neighborSet p =
        E.neighborVertices p.submodule \ {p.submodule} := by
      ext Z; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, projGraph_adj_iff_adj,
        Set.mem_sdiff, mem_neighborVertices_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨r, hadj, hrZ⟩ ↦ hrZ ▸ ⟨⟨r.finrank_submodule, Or.inr hadj⟩, hadj.ne.symm⟩,
        fun ⟨⟨hZ, h⟩, hne⟩ ↦ ⟨Projectivization.mk'' Z hZ,
          ⟨by rw [Projectivization.submodule_mk'']; exact h.resolve_left hne,
            Projectivization.submodule_mk'' Z hZ⟩⟩⟩
    have : Finite (Submodule F W) := finite_submodule
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (self_mem_neighborVertices p.finrank_submodule))
      (Set.toFinite (E.neighborVertices p.submodule))
    rw [himg]; rw [h.isRegular.ncard_neighborVertices p.finrank_submodule, Set.ncard_singleton]
      at hdiff; omega
  · have hc := hcn p r hadj.ne; split_ifs at hc; exact hc
  · have hc := hcn p r hne; split_ifs at hc; exact hc

/-- Parameter equation for `E ∈ SRG(v, k, l, μ; q)` (`0 < v`), proved by double counting pairs
`(X, Y)` of vertices with `P ~ X ~ Y` and `P ≁ Y` relative to a fixed vertex `P`. -/
theorem IsSRGWith.param_eq [Fintype F] {E : QGraph F W} {v k l μ : ℕ} (h : E.IsSRGWith v k l μ)
    (hv : 0 < v) :
    ((qBinom (Fintype.card F) (k + 1) 1 : ℤ) - 1) *
        ((qBinom (Fintype.card F) (k + 1) 1 : ℤ) - 2 - l) =
      ((qBinom (Fintype.card F) v 1 : ℤ) - qBinom (Fintype.card F) (k + 1) 1) * μ := by
  classical
  let q : ℕ := Fintype.card F
  have hcast (n : ℕ) : qBinom (q : ℤ) n 1 = ((qBinom q n 1 : ℕ) : ℤ) := by
    simpa using ((Nat.castRingHom ℤ).map_qBinom q n 1).symm
  rw [hcast (k + 1), hcast v]
  let G := E.projGraph; have hsrg := h.projGraph_isSRGWith
  have hkpos : 1 ≤ qBinom q (k + 1) 1 := Nat.qBinom_pos q (by omega)
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F W) (h := 1)
      (by rw [finrank_top, h.finrank_eq]; omega) with ⟨P₀, _, hP₀⟩
  let P : ℙ F W := Projectivization.mk'' P₀ hP₀
  let Nopen : Finset (ℙ F W) := G.neighborFinset P; let Mnon : Finset (ℙ F W) := (insert P Nopen)ᶜ
  have hcardN : #Nopen + 1 = qBinom q (k + 1) 1 := by
    have hr : #Nopen = qBinom q (k + 1) 1 - 1 := hsrg.regular P; omega
  have hcardM : qBinom q (k + 1) 1 + #Mnon = qBinom q v 1 := by
    have hc := Finset.card_add_card_compl (insert P Nopen)
    rwa [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self P), hcardN, hsrg.card] at hc
  have hcn (a b : ℙ F W) : #(G.neighborFinset a ∩ G.neighborFinset b) =
      Fintype.card (G.commonNeighbors a b) := by
    rw [← Set.toFinset_card]; congr 1; ext z; simp [SimpleGraph.mem_commonNeighbors]
  have hL (x : ℙ F W) (hx : x ∈ Nopen) : ((#(Mnon.filter fun y ↦ G.Adj x y) : ℕ) : ℤ) =
      ((qBinom q (k + 1) 1 : ℕ) : ℤ) - 2 - l := by
    have hPx : G.Adj P x := (G.mem_neighborFinset P x).mp hx
    let C := G.neighborFinset P ∩ G.neighborFinset x
    have hsdiff : Mnon.filter (fun y ↦ G.Adj x y) = G.neighborFinset x \ insert P C := by
      ext y; simp only [Mnon, Nopen, C, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; tauto
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.insert_subset ((G.mem_neighborFinset x P).mpr hPx.symm) Finset.inter_subset_right :
        insert P C ⊆ G.neighborFinset x)
    rw [← hsdiff, Finset.card_insert_of_notMem
      (fun hm ↦ G.notMem_neighborFinset_self P (Finset.mem_inter.mp hm).1),
      (hcn P x).trans (hsrg.of_adj P x hPx)] at hc
    have hrx : #(G.neighborFinset x) = qBinom q (k + 1) 1 - 1 := hsrg.regular x; omega
  have hR (y : ℙ F W) (hy : y ∈ Mnon) : ((#(Nopen.filter fun x ↦ G.Adj x y) : ℕ) : ℤ) = μ := by
    simp only [Mnon, Nopen, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      not_or] at hy
    have heq : Nopen.filter (fun x ↦ G.Adj x y) = G.neighborFinset P ∩ G.neighborFinset y := by
      ext x; simp [Nopen, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    norm_cast; rw [heq, hcn P y, hsrg.of_not_adj (Ne.symm hy.1) hy.2]
  have hsum : (∑ x ∈ Nopen, ((#(Mnon.filter fun y ↦ G.Adj x y) : ℕ) : ℤ)) =
      ∑ y ∈ Mnon, ((#(Nopen.filter fun x ↦ G.Adj x y) : ℕ) : ℤ) := by
    norm_cast; simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [Finset.sum_congr rfl hL, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_congr rfl hR, Finset.sum_const, nsmul_eq_mul,
    show (#Nopen : ℤ) = ((qBinom q (k + 1) 1 : ℕ) : ℤ) - 1 by omega,
    show (#Mnon : ℤ) = ((qBinom q v 1 : ℕ) : ℤ) - (qBinom q (k + 1) 1 : ℕ) by omega] at hsum
  exact hsum

end FiniteDim
end QGraph

section MapAndLimit
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private def regularQGraphOfMap {k : ℕ}
    (φ : {X : Submodule F W // Module.finrank F X = 1} →
      {U : Submodule F W // Module.finrank F U = k + 1}) : QGraph F W where
  edgeSet := {e : Submodule F W | Module.finrank F e = 2 ∧
    ∀ X : {X : Submodule F W // Module.finrank F X = 1}, X.1 ≤ e → e ≤ (φ X).1}
  finrank_eq_two _ he := he.1

private lemma regularQGraphOfMap_neighborSubmodule_and_vector {k : ℕ}
    (φ : {X : Submodule F W // Module.finrank F X = 1} →
      {U : Submodule F W // Module.finrank F U = k + 1})
    (hrefl : ∀ X, X.1 ≤ (φ X).1) (hsymm : ∀ X Y, X.1 ≤ (φ Y).1 ↔ Y.1 ≤ (φ X).1)
    (X : {X : Submodule F W // Module.finrank F X = 1}) :
    (regularQGraphOfMap φ).vectorNeighborhood X.1 = ((φ X).1 : Set W) ∧
      (regularQGraphOfMap φ).neighborSubmodule X.1 = (φ X).1 := by
  have hsub_le : (regularQGraphOfMap φ).neighborSubmodule X.1 ≤ (φ X).1 := by
    rw [QGraph.neighborSubmodule_def]
    exact sSup_le fun Y hY ↦ (QGraph.mem_neighborVertices_iff.mp hY).2.elim (· ▸ hrefl X)
      fun hadj ↦ le_sup_right.trans (hadj.sup_mem.2 X le_sup_left)
  have hcoe_sub : ((φ X).1 : Set W) ⊆ (regularQGraphOfMap φ).vectorNeighborhood X.1 := fun w hw ↦ by
    by_cases hwX : w ∈ X.1
    · exact QGraph.mem_vectorNeighborhood_iff.mpr ⟨X.1, QGraph.self_mem_neighborVertices X.2, hwX⟩
    · let Y : {Z : Submodule F W // Module.finrank F Z = 1} :=
        ⟨F ∙ w, finrank_span_singleton fun h0 ↦ hwX (h0 ▸ X.1.zero_mem)⟩
      have hXY : X.1 ≠ Y.1 := fun heq ↦ hwX (heq.symm ▸ Submodule.mem_span_singleton_self w)
      have hYle : Y.1 ≤ (φ X).1 := QGraph.span_singleton_le hw
      have h2 := (QGraph.finrank_sup_eq_two_iff_ne X.2 Y.2).mpr hXY
      refine QGraph.mem_vectorNeighborhood_iff.mpr ⟨Y.1, ⟨Y.2, Or.inr ⟨X.2, Y.2, h2, fun Z hZle ↦
        if hZX : Z.1 = X.1 then by rw [Subtype.ext hZX]; exact sup_le (hrefl X) hYle else ?_⟩⟩,
        Submodule.mem_span_singleton_self w⟩
      have hsup := QGraph.eq_of_le_of_finrank_eq_pos (sup_le le_sup_left hZle) (by omega)
        (((QGraph.finrank_sup_eq_two_iff_ne X.2 Z.2).mpr (Ne.symm hZX)).trans h2.symm)
      exact hsup ▸ sup_le ((hsymm X Z).mpr (hZle.trans (sup_le (hrefl X) hYle))) (hrefl Z)
  exact ⟨Set.Subset.antisymm ((QGraph.vectorNeighborhood_subset_neighborSubmodule _ _).trans
    hsub_le) hcoe_sub, le_antisymm hsub_le
    (hcoe_sub.trans (QGraph.vectorNeighborhood_subset_neighborSubmodule _ _))⟩

variable (F W) in
/-- Equivalence identifying `k`-regular `q`-ary graphs on `W` with reflexive symmetric maps from
`1`-spaces of `W` to `(k + 1)`-spaces of `W` sending each vertex `X` to `N_E(X)`. -/
def regularQGraphEquivMap (k : ℕ) :
    {E : QGraph F W // E.IsRegular k} ≃
      {φ : {X : Submodule F W // Module.finrank F X = 1} →
          {U : Submodule F W // Module.finrank F U = k + 1} //
        (∀ X, X.1 ≤ (φ X).1) ∧ ∀ X Y, X.1 ≤ (φ Y).1 ↔ Y.1 ≤ (φ X).1} where
  toFun E := ⟨fun X ↦ ⟨E.1.neighborSubmodule X.1, E.2.finrank_neighborSubmodule X.2⟩,
    fun X ↦ QGraph.self_le_neighborSubmodule X.2, fun X Y ↦ E.2.le_neighborSubmodule_comm Y.2 X.2⟩
  invFun φ := ⟨regularQGraphOfMap φ.1, fun X hX ↦ by
    rcases regularQGraphOfMap_neighborSubmodule_and_vector φ.1 φ.2.1 φ.2.2 ⟨X, hX⟩ with ⟨hv, hs⟩
    exact ⟨hs ▸ hv.symm, hs ▸ (φ.1 ⟨X, hX⟩).2⟩⟩
  left_inv := by
    rintro ⟨E, hE⟩; apply Subtype.ext; ext e
    by_cases h2 : Module.finrank F e = 2
    · rcases QGraph.exists_finrank_one_sup_eq_of_finrank_eq_two h2 with
        ⟨A, B, hA, hB, hAB, hAe, hBe, rfl⟩
      refine ⟨fun ⟨_, hall⟩ ↦ (hE.sup_mem_edgeSet_iff hA hB hAB).mpr (hBe.trans (hall ⟨A, hA⟩ hAe)),
        fun he ↦ ⟨h2, fun X hXe ↦ ?_⟩⟩
      have hstep {C : Submodule F W} (hC : Module.finrank F C = 1) (hCe : C ≤ A ⊔ B)
          (hXC : X.1 ≠ C) : A ⊔ B ≤ E.neighborSubmodule X.1 := by
        have hs := QGraph.eq_of_le_of_finrank_eq_pos (sup_le hXe hCe) (by omega)
          (((QGraph.finrank_sup_eq_two_iff_ne X.2 hC).mpr hXC).trans h2.symm)
        exact hs ▸ sup_le (QGraph.self_le_neighborSubmodule X.2)
          ((hE.sup_mem_edgeSet_iff X.2 hC hXC).mp (hs.symm ▸ he))
      exact if hXA : X.1 = A then hstep hB le_sup_right (hXA ▸ hAB) else hstep hA le_sup_left hXA
    · exact ⟨fun h ↦ (h2 h.1).elim, fun he ↦ (h2 (E.finrank_eq_two e he)).elim⟩
  right_inv := by
    rintro ⟨φ, hrefl, hsymm⟩; apply Subtype.ext; funext X; apply Subtype.ext
    exact (regularQGraphOfMap_neighborSubmodule_and_vector φ hrefl hsymm X).2
@[simp] lemma regularQGraphEquivMap_apply (k : ℕ) (E : {E : QGraph F W // E.IsRegular k})
    (X : {X : Submodule F W // Module.finrank F X = 1}) :
    ((regularQGraphEquivMap F W k E).1 X).1 = E.1.neighborSubmodule X.1 := by rfl

/-- Evaluating the `q`-ary strongly regular graph parameter equation at `q = 1` recovers the
classical equation `k * (k - 1 - l) = (v - k - 1) * μ`. -/
theorem qParam_eq_at_one (v k l μ : ℕ) :
    ((qBinom (1 : ℤ) (k + 1) 1 - 1) * (qBinom (1 : ℤ) (k + 1) 1 - 2 - l) =
        (qBinom (1 : ℤ) v 1 - qBinom (1 : ℤ) (k + 1) 1) * μ) ↔
      (k : ℤ) * ((k : ℤ) - 1 - l) = ((v : ℤ) - k - 1) * μ := by
  simp [qBinom_one_right]; ring_nf

end MapAndLimit
end Papers.arxiv_2105_14525
