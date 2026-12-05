module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "Perfect Roman domination in
   middle graphs", arXiv:2106.01539, https://arxiv.org/abs/2106.01539. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MiddleGraph
public import PaperLib.Combinatorics.Domination.RomanDomination
public import PaperLib.Combinatorics.Domination.PerfectRoman
public import PaperLib.Combinatorics.Domination.Product

import Mathlib.Data.Finset.Card

/-!
# Middle Roman Domination: Core Definitions and Order Theorem

Core definitions and APIs for middle Roman dominating functions (`IsMiddleRomanDom`), perfect
middle Roman dominating functions (`IsPerfectMiddleRomanDom`), ordered level partitions
(`vertexLevel`, `edgeLevel`), the middle and perfect middle Roman domination numbers
`middleRomanDomNumber` ($\gamma_R^\star(G)$) and `perfectMiddleRomanDomNumber`
($\gamma_{pR}^\star(G)$), vertex-set deletion `deleteVertices` ($G - S$), bridges to
`SimpleGraph.middleGraph`, and the order theorem $\gamma_R(M(G)) = |V(G)|$ under standard Lean
axioms.

## Main declarations

- **Functions and level sets**: `IsMiddleRomanDom`, `IsPerfectMiddleRomanDom`,
  `isMiddleRomanDom_iff_isRomanDomination`,
  `isPerfectMiddleRomanDom_iff_isPerfectRomanDomination`, `vertexLevel`, `edgeLevel`,
  `middleWeight`.
- **Domination numbers and minimizers**: `middleRomanDomNumber`,
  `perfectMiddleRomanDomNumber`, `IsMinMiddleRomanDom`, `IsMinPerfectMiddleRomanDom`,
  `deleteVertices`, `deleteVerticesIso`, `deleteVerticesEdgeLift`.
- **Order theorem**: `middleRomanDomNumber_eq_card`, `romanDominationNumber_middleGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.01539v1`, Section 1 and
Section 2 up to Theorem 1.1):
- Section 1 (`main.tex` L104–123): middle graph (`SimpleGraph.middleGraph`), Roman domination
  (`SimpleGraph.IsRomanDomination`, `SimpleGraph.romanDominationNumber`), and perfect Roman
  domination (`SimpleGraph.IsPerfectRomanDomination`, `SimpleGraph.perfectRomanDominationNumber`).
- Theorem 1.1 (`\label{main:graphn}`, `main.tex` L129–132): `romanDominationNumber_middleGraph`
  and `middleRomanDomNumber_eq_card`.
- Section 2 (`main.tex` L145–155): `IsMiddleRomanDom`, `IsPerfectMiddleRomanDom`,
  `vertexLevel`, `edgeLevel`, `middleWeight`, `middleRomanDomNumber`,
  `perfectMiddleRomanDomNumber`, `IsMinMiddleRomanDom`, `deleteVertices`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_01539

open SimpleGraph

/-! ### 1. Middle Roman and Perfect Middle Roman Dominating Functions -/

section Functions

variable {V W : Type*}

/-- A function `f : V ⊕ G.edgeSet → ℕ` is a **middle Roman dominating function** (MRDF) on `G` if
every value is at most `2`, every vertex assigned `0` is incident to an edge assigned `2`, and
every edge assigned `0` is incident to a vertex or adjacent to an edge assigned `2`. -/
def IsMiddleRomanDom (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  (∀ x, f x ≤ 2) ∧
    (∀ v : V, f (.inl v) = 0 → ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
    (∀ e : G.edgeSet, f (.inr e) = 0 →
      (∃ v : V, v ∈ (e : Sym2 V) ∧ f (.inl v) = 2) ∨
        ∃ e' : G.edgeSet, e ≠ e' ∧ (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧
          f (.inr e') = 2)

lemma isMiddleRomanDom_def (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMiddleRomanDom G f =
      ((∀ x, f x ≤ 2) ∧
        (∀ v : V, f (.inl v) = 0 → ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
        (∀ e : G.edgeSet, f (.inr e) = 0 →
          (∃ v : V, v ∈ (e : Sym2 V) ∧ f (.inl v) = 2) ∨
            ∃ e' : G.edgeSet, e ≠ e' ∧ (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧
              f (.inr e') = 2)) := by rfl

lemma isMiddleRomanDom_iff (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMiddleRomanDom G f ↔
      (∀ x, f x ≤ 2) ∧
        (∀ v : V, f (.inl v) = 0 → ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
        (∀ e : G.edgeSet, f (.inr e) = 0 →
          (∃ v : V, v ∈ (e : Sym2 V) ∧ f (.inl v) = 2) ∨
            ∃ e' : G.edgeSet, e ≠ e' ∧ (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧
              f (.inr e') = 2) := Iff.rfl

/-- Bridge showing that `IsMiddleRomanDom G f` coincides with `G.middleGraph.IsRomanDomination f`.
-/
theorem isMiddleRomanDom_iff_isRomanDomination (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMiddleRomanDom G f ↔ G.middleGraph.IsRomanDomination f := by
  rw [isMiddleRomanDom_iff, SimpleGraph.isRomanDomination_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hv, he⟩ (v | e) h0
    · obtain ⟨e, hve, he2⟩ := hv v h0
      exact ⟨.inr e, he2, (G.middleGraph_adj_inl_inr v e).mpr hve⟩
    · rcases he e h0 with ⟨v, hve, hv2⟩ | ⟨e', hne, hinc, he'2⟩
      · exact ⟨.inl v, hv2, (G.middleGraph_adj_inr_inl e v).mpr hve⟩
      · exact ⟨.inr e', he'2, (G.middleGraph_adj_inr_inr e e').mpr ⟨hne, hinc⟩⟩
  · intro h
    refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨y, hy2, hadj⟩ := h (.inl v) hv
      rcases y with u | e
      · exact False.elim ((G.middleGraph_adj_inl_inl v u).mp hadj)
      · exact ⟨e, (G.middleGraph_adj_inl_inr v e).mp hadj, hy2⟩
    · obtain ⟨y, hy2, hadj⟩ := h (.inr e) he
      rcases y with v | e'
      · exact Or.inl ⟨v, (G.middleGraph_adj_inr_inl e v).mp hadj, hy2⟩
      · obtain ⟨hne, hinc⟩ := (G.middleGraph_adj_inr_inr e e').mp hadj
        exact Or.inr ⟨e', hne, hinc, hy2⟩

lemma IsMiddleRomanDom.le_two {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ}
    (hf : IsMiddleRomanDom G f) (x : V ⊕ G.edgeSet) : f x ≤ 2 := hf.1 x

lemma IsMiddleRomanDom.exists_incident_eq_two {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ}
    (hf : IsMiddleRomanDom G f) {v : V} (hv : f (.inl v) = 0) :
    ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2 := hf.2.1 v hv

lemma IsMiddleRomanDom.exists_incident_or_adj_eq_two {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ}
    (hf : IsMiddleRomanDom G f) {e : G.edgeSet} (he : f (.inr e) = 0) :
    (∃ v : V, v ∈ (e : Sym2 V) ∧ f (.inl v) = 2) ∨
      ∃ e' : G.edgeSet, e ≠ e' ∧ (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧
        f (.inr e') = 2 := hf.2.2 e he

lemma IsMiddleRomanDom.isRomanDomination {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ}
    (hf : IsMiddleRomanDom G f) : G.middleGraph.IsRomanDomination f :=
  (isMiddleRomanDom_iff_isRomanDomination G f).mp hf

/-- A function `f : V ⊕ G.edgeSet → ℕ` is a **perfect middle Roman dominating function** (PMRDF)
on `G` if every value is at most `2`, every vertex assigned `0` is incident to a unique edge
assigned `2`, and every edge assigned `0` is adjacent or incident in `M(G)` to a unique element
assigned `2`. -/
def IsPerfectMiddleRomanDom (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  (∀ x, f x ≤ 2) ∧
    (∀ v : V, f (.inl v) = 0 → ∃! e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
    (∀ e : G.edgeSet, f (.inr e) = 0 →
      ∃! y : V ⊕ G.edgeSet, G.middleGraph.Adj (.inr e) y ∧ f y = 2)

lemma isPerfectMiddleRomanDom_def (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsPerfectMiddleRomanDom G f =
      ((∀ x, f x ≤ 2) ∧
        (∀ v : V, f (.inl v) = 0 → ∃! e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
        (∀ e : G.edgeSet, f (.inr e) = 0 →
          ∃! y : V ⊕ G.edgeSet, G.middleGraph.Adj (.inr e) y ∧ f y = 2)) := by rfl

lemma isPerfectMiddleRomanDom_iff (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsPerfectMiddleRomanDom G f ↔
      (∀ x, f x ≤ 2) ∧
        (∀ v : V, f (.inl v) = 0 → ∃! e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2) ∧
        (∀ e : G.edgeSet, f (.inr e) = 0 →
          ∃! y : V ⊕ G.edgeSet, G.middleGraph.Adj (.inr e) y ∧ f y = 2) := Iff.rfl

/-- Bridge showing that `IsPerfectMiddleRomanDom G f` coincides with
`G.middleGraph.IsPerfectRomanDomination f`. -/
theorem isPerfectMiddleRomanDom_iff_isPerfectRomanDomination (G : SimpleGraph V)
    (f : V ⊕ G.edgeSet → ℕ) :
    IsPerfectMiddleRomanDom G f ↔ G.middleGraph.IsPerfectRomanDomination f := by
  rw [isPerfectMiddleRomanDom_iff, SimpleGraph.isPerfectRomanDomination_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hv, he⟩ (v | e) h0
    · obtain ⟨e, ⟨hve, he2⟩, huniq⟩ := hv v h0
      refine ⟨.inr e, ⟨he2, (G.middleGraph_adj_inl_inr v e).mpr hve⟩, ?_⟩
      rintro (u | e') ⟨hy2, hadj⟩
      · exact False.elim ((G.middleGraph_adj_inl_inl v u).mp hadj)
      · exact congrArg Sum.inr (huniq e' ⟨(G.middleGraph_adj_inl_inr v e').mp hadj, hy2⟩)
    · obtain ⟨y, ⟨hadj, hy2⟩, huniq⟩ := he e h0
      exact ⟨y, ⟨hy2, hadj⟩, fun y' ⟨hy'2, hadj'⟩ ↦ huniq y' ⟨hadj', hy'2⟩⟩
  · intro h
    refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨y, ⟨hy2, hadj⟩, huniq⟩ := h (.inl v) hv
      rcases y with u | e
      · exact False.elim ((G.middleGraph_adj_inl_inl v u).mp hadj)
      · refine ⟨e, ⟨(G.middleGraph_adj_inl_inr v e).mp hadj, hy2⟩, fun e' ⟨hve', he'2⟩ ↦ ?_⟩
        exact Sum.inr.inj (huniq (.inr e') ⟨he'2, (G.middleGraph_adj_inl_inr v e').mpr hve'⟩)
    · obtain ⟨y, ⟨hy2, hadj⟩, huniq⟩ := h (.inr e) he
      exact ⟨y, ⟨hadj, hy2⟩, fun y' ⟨hadj', hy'2⟩ ↦ huniq y' ⟨hy'2, hadj'⟩⟩

lemma IsPerfectMiddleRomanDom.le_two {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ}
    (hf : IsPerfectMiddleRomanDom G f) (x : V ⊕ G.edgeSet) : f x ≤ 2 := hf.1 x

lemma IsPerfectMiddleRomanDom.existsUnique_incident_eq_two {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom G f) {v : V} (hv : f (.inl v) = 0) :
    ∃! e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f (.inr e) = 2 := hf.2.1 v hv

lemma IsPerfectMiddleRomanDom.existsUnique_adj_middleGraph_eq_two {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom G f) {e : G.edgeSet}
    (he : f (.inr e) = 0) :
    ∃! y : V ⊕ G.edgeSet, G.middleGraph.Adj (.inr e) y ∧ f y = 2 := hf.2.2 e he

lemma IsPerfectMiddleRomanDom.isPerfectRomanDomination {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom G f) :
    G.middleGraph.IsPerfectRomanDomination f :=
  (isPerfectMiddleRomanDom_iff_isPerfectRomanDomination G f).mp hf

/-- Every perfect middle Roman dominating function is a middle Roman dominating function. -/
theorem IsPerfectMiddleRomanDom.isMiddleRomanDom {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom G f) :
    IsMiddleRomanDom G f :=
  (isMiddleRomanDom_iff_isRomanDomination G f).mpr hf.isPerfectRomanDomination.isRomanDomination

lemma isMiddleRomanDom_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (g : W ⊕ H.edgeSet → ℕ) :
    IsMiddleRomanDom G (g ∘ e.middleGraph) ↔ IsMiddleRomanDom H g := by
  rw [isMiddleRomanDom_iff_isRomanDomination, isMiddleRomanDom_iff_isRomanDomination]
  exact e.middleGraph.isRomanDomination_comp_iff g

lemma isPerfectMiddleRomanDom_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (g : W ⊕ H.edgeSet → ℕ) :
    IsPerfectMiddleRomanDom G (g ∘ e.middleGraph) ↔ IsPerfectMiddleRomanDom H g := by
  rw [isPerfectMiddleRomanDom_iff_isPerfectRomanDomination,
    isPerfectMiddleRomanDom_iff_isPerfectRomanDomination]
  exact e.middleGraph.isPerfectRomanDomination_comp_iff g

end Functions

/-! ### 2. Level Sets, Weights, and Middle Roman Domination Numbers -/

section Numbers

variable {V W : Type*}

/-- The vertex level set $V_i^f = \{v \in V \mid f(v) = i\}$. -/
def vertexLevel {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) : Set V :=
  {v | f (.inl v) = i}

lemma vertexLevel_def {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) :
    vertexLevel f i = {v | f (.inl v) = i} := by rfl

@[simp, grind =]
lemma mem_vertexLevel_iff {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) (v : V) :
    v ∈ vertexLevel f i ↔ f (.inl v) = i := Iff.rfl

/-- The edge level set $E_i^f = \{e \in E(G) \mid f(e) = i\}$. -/
def edgeLevel {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) : Set G.edgeSet :=
  {e | f (.inr e) = i}

lemma edgeLevel_def {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) :
    edgeLevel f i = {e | f (.inr e) = i} := by rfl

@[simp, grind =]
lemma mem_edgeLevel_iff {G : SimpleGraph V} (f : V ⊕ G.edgeSet → ℕ) (i : ℕ) (e : G.edgeSet) :
    e ∈ edgeLevel f i ↔ f (.inr e) = i := Iff.rfl

/-- Total weight $\omega(f) = \sum_{x \in V \cup E} f(x)$ of a labeling `f : V ⊕ G.edgeSet → ℕ`. -/
noncomputable def middleWeight [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  ∑ x : V ⊕ G.edgeSet, f x

lemma middleWeight_eq_sum [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) :
    middleWeight G f = ∑ x : V ⊕ G.edgeSet, f x := by
  dsimp [middleWeight]
  convert rfl

lemma middleWeight_eq_sum_add [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) :
    middleWeight G f = ∑ v : V, f (.inl v) + ∑ e : G.edgeSet, f (.inr e) := by
  rw [middleWeight_eq_sum, Fintype.sum_sum_type]

lemma middleWeight_comp_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W ⊕ H.edgeSet → ℕ) :
    middleWeight G (g ∘ e.middleGraph) = middleWeight H g := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [middleWeight_eq_sum, middleWeight_eq_sum]
  exact Fintype.sum_equiv e.middleGraph.toEquiv _ g fun _ ↦ rfl

/-- The **middle Roman domination number** $\gamma_R^\star(G) = \gamma_R(M(G))$. -/
noncomputable def middleRomanDomNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  G.middleGraph.romanDominationNumber

lemma middleRomanDomNumber_eq_romanDominationNumber [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    middleRomanDomNumber G = G.middleGraph.romanDominationNumber := by
  dsimp [middleRomanDomNumber]
  convert rfl

/-- The **perfect middle Roman domination number** $\gamma_{pR}^\star(G) = \gamma_{pR}(M(G))$. -/
noncomputable def perfectMiddleRomanDomNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  G.middleGraph.perfectRomanDominationNumber

lemma perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    perfectMiddleRomanDomNumber G = G.middleGraph.perfectRomanDominationNumber := by
  dsimp [perfectMiddleRomanDomNumber]
  convert rfl

lemma middleRomanDomNumber_le_of_isMiddleRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMiddleRomanDom G f) :
    middleRomanDomNumber G ≤ middleWeight G f := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [middleRomanDomNumber_eq_romanDominationNumber, middleWeight_eq_sum]
  exact G.middleGraph.romanDominationNumber_le_of_isRomanDomination hf.isRomanDomination

lemma exists_isMiddleRomanDom_weight_eq [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ⊕ G.edgeSet → ℕ, IsMiddleRomanDom G f ∧ middleWeight G f = middleRomanDomNumber G := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨f, hf, hsum⟩ := G.middleGraph.exists_isRomanDomination_sum_eq_romanDominationNumber
  refine ⟨f, (isMiddleRomanDom_iff_isRomanDomination G f).mpr hf, ?_⟩
  rw [middleWeight_eq_sum, middleRomanDomNumber_eq_romanDominationNumber, hsum]

lemma perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom G f) :
    perfectMiddleRomanDomNumber G ≤ middleWeight G f := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber, middleWeight_eq_sum]
  exact G.middleGraph.perfectRomanDominationNumber_le_of_isPerfectRomanDomination
    hf.isPerfectRomanDomination

lemma exists_isPerfectMiddleRomanDom_weight_eq [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ⊕ G.edgeSet → ℕ,
      IsPerfectMiddleRomanDom G f ∧ middleWeight G f = perfectMiddleRomanDomNumber G := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨f, hf, hsum⟩ :=
    G.middleGraph.exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
  refine ⟨f, (isPerfectMiddleRomanDom_iff_isPerfectRomanDomination G f).mpr hf, ?_⟩
  rw [middleWeight_eq_sum, perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber, hsum]

theorem middleRomanDomNumber_le_perfectMiddleRomanDomNumber [Fintype V] (G : SimpleGraph V) :
    middleRomanDomNumber G ≤ perfectMiddleRomanDomNumber G := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [middleRomanDomNumber_eq_romanDominationNumber,
    perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber]
  exact G.middleGraph.romanDominationNumber_le_perfectRomanDominationNumber

theorem middleRomanDomNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    middleRomanDomNumber G = middleRomanDomNumber H := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [middleRomanDomNumber_eq_romanDominationNumber,
    middleRomanDomNumber_eq_romanDominationNumber]
  exact e.middleGraph.romanDominationNumber_eq

theorem perfectMiddleRomanDomNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    perfectMiddleRomanDomNumber G = perfectMiddleRomanDomNumber H := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber,
    perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber]
  exact e.middleGraph.perfectRomanDominationNumber_eq

/-- A `γ_R^\star(G)`-function: an MRDF of `G` achieving minimum weight `middleRomanDomNumber G`. -/
def IsMinMiddleRomanDom [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  IsMiddleRomanDom G f ∧ middleWeight G f = middleRomanDomNumber G

lemma isMinMiddleRomanDom_def [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMinMiddleRomanDom G f =
      (IsMiddleRomanDom G f ∧ middleWeight G f = middleRomanDomNumber G) := by rfl

@[simp, grind =]
lemma isMinMiddleRomanDom_iff [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMinMiddleRomanDom G f ↔
      IsMiddleRomanDom G f ∧ middleWeight G f = middleRomanDomNumber G := Iff.rfl

lemma IsMinMiddleRomanDom.isMiddleRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinMiddleRomanDom G f) : IsMiddleRomanDom G f := hf.1

lemma IsMinMiddleRomanDom.weight_eq [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinMiddleRomanDom G f) :
    middleWeight G f = middleRomanDomNumber G := hf.2

lemma exists_isMinMiddleRomanDom [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ⊕ G.edgeSet → ℕ, IsMinMiddleRomanDom G f :=
  exists_isMiddleRomanDom_weight_eq G

/-- A `γ_{pR}^\star(G)`-function: a PMRDF of `G` achieving minimum weight
`perfectMiddleRomanDomNumber G`. -/
def IsMinPerfectMiddleRomanDom [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  IsPerfectMiddleRomanDom G f ∧ middleWeight G f = perfectMiddleRomanDomNumber G

lemma isMinPerfectMiddleRomanDom_def [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMinPerfectMiddleRomanDom G f =
      (IsPerfectMiddleRomanDom G f ∧ middleWeight G f = perfectMiddleRomanDomNumber G) := by rfl

@[simp, grind =]
lemma isMinPerfectMiddleRomanDom_iff [Fintype V] (G : SimpleGraph V) (f : V ⊕ G.edgeSet → ℕ) :
    IsMinPerfectMiddleRomanDom G f ↔
      IsPerfectMiddleRomanDom G f ∧ middleWeight G f = perfectMiddleRomanDomNumber G := Iff.rfl

lemma IsMinPerfectMiddleRomanDom.isPerfectMiddleRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinPerfectMiddleRomanDom G f) :
    IsPerfectMiddleRomanDom G f := hf.1

lemma IsMinPerfectMiddleRomanDom.weight_eq [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinPerfectMiddleRomanDom G f) :
    middleWeight G f = perfectMiddleRomanDomNumber G := hf.2

lemma exists_isMinPerfectMiddleRomanDom [Fintype V] (G : SimpleGraph V) :
    ∃ f : V ⊕ G.edgeSet → ℕ, IsMinPerfectMiddleRomanDom G f :=
  exists_isPerfectMiddleRomanDom_weight_eq G

/-- Deleting a vertex subset `S : Set V` and all incident edges from `G` yields `G - S`, realized
as `G.induce Sᶜ`. -/
def deleteVertices (G : SimpleGraph V) (S : Set V) : SimpleGraph {v : V // v ∉ S} :=
  G.induce Sᶜ

lemma deleteVertices_def (G : SimpleGraph V) (S : Set V) :
    deleteVertices G S = G.induce Sᶜ := by rfl

@[simp, grind =]
lemma deleteVertices_adj (G : SimpleGraph V) (S : Set V) (x y : {v : V // v ∉ S}) :
    (deleteVertices G S).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Canonical isomorphism between `G.deleteVertices ∅` and `G`. -/
def deleteVerticesEmptyIso (G : SimpleGraph V) : deleteVertices G ∅ ≃g G where
  toFun x := x.1
  invFun v := ⟨v, Set.notMem_empty v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma deleteVerticesEmptyIso_apply (G : SimpleGraph V) (x : {v : V // v ∉ (∅ : Set V)}) :
    deleteVerticesEmptyIso G x = x.1 := by rfl

@[simp, grind =]
lemma deleteVerticesEmptyIso_symm_apply (G : SimpleGraph V) (v : V) :
    (deleteVerticesEmptyIso G).symm v = ⟨v, Set.notMem_empty v⟩ := by rfl

/-- Graph isomorphisms restrict to vertex-subset-deleted subgraphs. -/
def deleteVerticesIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    deleteVertices G S ≃g deleteVertices H (e '' S) where
  toFun x := ⟨e x.1, fun ⟨_v, hvS, hveq⟩ ↦ x.2 (e.injective hveq ▸ hvS)⟩
  invFun y := ⟨e.symm y.1, fun hmem ↦ y.2 ⟨e.symm y.1, hmem, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

@[simp, grind =]
lemma deleteVerticesIso_apply_coe {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (x : {v : V // v ∉ S}) :
    (deleteVerticesIso e S x).1 = e x.1 := by rfl

@[simp, grind =]
lemma deleteVerticesIso_symm_apply_coe {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (y : {w : W // w ∉ e '' S}) :
    ((deleteVerticesIso e S).symm y).1 = e.symm y.1 := by rfl

/-- Canonical lifting of an edge of `deleteVertices G S` to an edge of `G`. -/
def deleteVerticesEdgeLift (G : SimpleGraph V) (S : Set V)
    (e : (deleteVertices G S).edgeSet) : G.edgeSet :=
  ⟨e.1.map Subtype.val, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    simpa [deleteVertices] using hs⟩

@[simp, grind =]
lemma deleteVerticesEdgeLift_coe (G : SimpleGraph V) (S : Set V)
    (e : (deleteVertices G S).edgeSet) :
    (deleteVerticesEdgeLift G S e : Sym2 V) = e.1.map Subtype.val := by rfl

lemma deleteVerticesEdgeLift_injective (G : SimpleGraph V) (S : Set V) :
    Function.Injective (deleteVerticesEdgeLift G S) := by
  intro e₁ e₂ h
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  have hval : s₁.map Subtype.val = s₂.map Subtype.val := congrArg Subtype.val h
  exact Subtype.ext ((Sym2.map.injective Subtype.val_injective) hval)

lemma mem_deleteVerticesEdgeLift_iff {G : SimpleGraph V} {S : Set V}
    (e : (deleteVertices G S).edgeSet) (x : {v : V // v ∉ S}) :
    x.1 ∈ (deleteVerticesEdgeLift G S e : Sym2 V) ↔ x ∈ (e : Sym2 {v : V // v ∉ S}) := by
  simp only [deleteVerticesEdgeLift_coe, Sym2.mem_map, Subtype.coe_inj]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

lemma notMem_of_mem_deleteVerticesEdgeLift {G : SimpleGraph V} {S : Set V}
    {e : (deleteVertices G S).edgeSet} {z : V}
    (hz : z ∈ (deleteVerticesEdgeLift G S e : Sym2 V)) : z ∉ S := by
  simp only [deleteVerticesEdgeLift_coe, Sym2.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.2

lemma exists_deleteVerticesEdgeLift_of_forall {G : SimpleGraph V} {S : Set V}
    (e : G.edgeSet) (he : ∀ z ∈ (e : Sym2 V), z ∉ S) :
    ∃ e' : (deleteVertices G S).edgeSet, deleteVerticesEdgeLift G S e' = e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have ha : a ∉ S := he a (by simp)
  have hb : b ∉ S := he b (by simp)
  refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simpa [deleteVertices] using hs⟩, ?_⟩
  exact Subtype.ext rfl

end Numbers

/-! ### 3. Theorem 1.1: $\gamma_R(M(G)) = |V(G)|$ -/

section OrderTheorem

private lemma card_filter_mem_sym2_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (s : Sym2 V) : (Finset.univ.filter fun v : V ↦ v ∈ s).card ≤ 2 := by
  induction s using Sym2.ind with | _ a b =>
  have hsub : Finset.univ.filter (fun v : V ↦ v ∈ s(a, b)) ⊆ ({a, b} : Finset V) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases Sym2.mem_iff.mp hv.2 with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Lower bound on the middle Roman domination number: every middle Roman dominating function
on a finite graph `G` has weight at least `|V(G)|`. -/
theorem IsMiddleRomanDom.card_le_weight {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMiddleRomanDom G f) :
    Fintype.card V ≤ middleWeight G f := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let V₀ : Finset V := Finset.univ.filter fun v : V ↦ f (.inl v) = 0
  let E₂ : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ f (.inr e) = 2
  have hV₀_le : V₀.card ≤ 2 * E₂.card := by
    by_cases he : Nonempty G.edgeSet
    · have hchoose : ∀ v : V, ∃ e : G.edgeSet, v ∈ V₀ → v ∈ (e : Sym2 V) ∧ e ∈ E₂ := by
        intro v
        by_cases hv : v ∈ V₀
        · obtain ⟨e, hve, he2⟩ := hf.exists_incident_eq_two (Finset.mem_filter.mp hv).2
          exact ⟨e, fun _ ↦ ⟨hve, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2⟩⟩⟩
        · exact ⟨Classical.arbitrary G.edgeSet, fun h ↦ absurd h hv⟩
      choose witness hwitness using hchoose
      have hpart : V₀.card = ∑ e ∈ E₂, (V₀.filter fun v ↦ witness v = e).card := by
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hv ↦ ⟨witness v, (hwitness v hv).2, ⟨hv, rfl⟩⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      rw [hpart, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hsub : (V₀.filter fun v ↦ witness v = e) ⊆
          Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V) := by
        intro v hv
        obtain ⟨hv₀, hwe⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        rw [← hwe]
        exact (hwitness v hv₀).1
      exact (Finset.card_le_card hsub).trans (card_filter_mem_sym2_le_two e.1)
    · have hV₀_empty : V₀ = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
        obtain ⟨e, _, _⟩ := hf.exists_incident_eq_two (Finset.mem_filter.mp hv).2
        exact he ⟨e⟩
      rw [hV₀_empty, Finset.card_empty]
      exact Nat.zero_le _
  have hV_sum : Fintype.card V - V₀.card ≤ ∑ v : V, f (.inl v) := by
    have hdiff : Fintype.card V - V₀.card = (Finset.univ \ V₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₀), Finset.card_univ]
    rw [hdiff]
    calc (Finset.univ \ V₀).card = ∑ _ ∈ Finset.univ \ V₀, 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ \ V₀, f (.inl v) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have h0 : f (.inl v) ≠ 0 := fun h ↦
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          omega
      _ ≤ ∑ v : V, f (.inl v) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hE_sum : 2 * E₂.card ≤ ∑ e : G.edgeSet, f (.inr e) := by
    calc 2 * E₂.card = ∑ _ ∈ E₂, 2 := by simp [mul_comm]
      _ = ∑ e ∈ E₂, f (.inr e) :=
          Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2.symm
      _ ≤ ∑ e : G.edgeSet, f (.inr e) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hV₀_le_card : V₀.card ≤ Fintype.card V := Finset.card_le_univ V₀
  rw [middleWeight_eq_sum_add]
  omega

private theorem exists_isMiddleRomanDom_weight_eq_card_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V], Fintype.card V = n → ∀ (G : SimpleGraph V),
      ∃ f : V ⊕ G.edgeSet → ℕ, IsMiddleRomanDom G f ∧ middleWeight G f = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hn G
    classical
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    by_cases hadj : ∃ u v : V, G.Adj u v
    · obtain ⟨u, v, huv⟩ := hadj
      let S : Set V := {u, v}
      let V' := {x : V // x ∉ S}
      let G' : SimpleGraph V' := deleteVertices G S
      let _ : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
      have hcard' : Fintype.card V' = n - 2 := by
        have hsub : Finset.univ.filter (fun x : V ↦ x ∉ S) =
            (Finset.univ.erase u).erase v := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          tauto
        rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
        · rw [Finset.card_univ, hn]
          omega
        · exact Finset.mem_univ u
        · exact Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩
      have hpos : 2 ≤ n := hn ▸ Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
      have hlt : Fintype.card V' < n := by omega
      obtain ⟨g', hg', hwg'⟩ := ih (Fintype.card V') hlt V' rfl G'
      let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      let f : V ⊕ G.edgeSet → ℕ
        | .inl x => if hx : x ∉ S then g' (.inl ⟨x, hx⟩) else 0
        | .inr e =>
            if e = e₀ then 2
            else if he : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e then
              g' (.inr he.choose)
            else 0
      have hf_lift : ∀ e' : G'.edgeSet,
          f (.inr (deleteVerticesEdgeLift G S e')) = g' (.inr e') := by
        intro e'
        have hne0 : deleteVerticesEdgeLift G S e' ≠ e₀ := fun heq ↦ by
          have hu : u ∈ (deleteVerticesEdgeLift G S e' : Sym2 V) := by
            rw [heq]
            simp [e₀]
          exact notMem_of_mem_deleteVerticesEdgeLift hu (by simp [S])
        dsimp only [f]
        split_ifs with h0 hex
        · exact absurd h0 hne0
        · exact congrArg (fun x ↦ g' (.inr x))
            (deleteVerticesEdgeLift_injective G S hex.choose_spec)
        · exact absurd ⟨e', rfl⟩ hex
      refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
      · rintro (x | e)
        · dsimp only [f]
          split_ifs <;> first | omega | exact hg'.le_two _
        · dsimp only [f]
          split_ifs <;> first | omega | exact hg'.le_two _
      · intro x hx0
        by_cases hxS : x ∈ S
        · refine ⟨e₀, ?_, ?_⟩
          · rcases hxS with rfl | rfl <;> simp [e₀]
          · simp [f]
        · have hxg' : g' (.inl ⟨x, hxS⟩) = 0 := by simpa [f, hxS] using hx0
          obtain ⟨e', hxe', he'2⟩ := hg'.exists_incident_eq_two hxg'
          refine ⟨deleteVerticesEdgeLift G S e',
            (mem_deleteVerticesEdgeLift_iff e' ⟨x, hxS⟩).mpr hxe', ?_⟩
          rw [hf_lift e', he'2]
      · intro e he0
        by_cases he₀ : e = e₀
        · subst he₀; simp [f] at he0
        · by_cases hex : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e
          · obtain ⟨e', rfl⟩ := hex
            have he'0 : g' (.inr e') = 0 := by simpa [hf_lift] using he0
            rcases hg'.2.2 e' he'0 with ⟨x', hx', hx'2⟩ | ⟨e'', hne, ⟨x', hx'₁, hx'₂⟩, he''2⟩
            · refine Or.inl ⟨x'.1, (mem_deleteVerticesEdgeLift_iff e' x').mpr hx', ?_⟩
              simpa [f, x'.2] using hx'2
            · refine Or.inr ⟨deleteVerticesEdgeLift G S e'', ?_, ?_, ?_⟩
              · exact fun h ↦ hne (deleteVerticesEdgeLift_injective G S h)
              · exact ⟨x'.1, (mem_deleteVerticesEdgeLift_iff e' x').mpr hx'₁,
                  (mem_deleteVerticesEdgeLift_iff e'' x').mpr hx'₂⟩
              · rw [hf_lift e'', he''2]
          · have hex_z : ∃ z ∈ (e : Sym2 V), z ∈ S := by
              by_contra! hall
              exact hex (exists_deleteVerticesEdgeLift_of_forall e hall)
            obtain ⟨z, hze, hzS⟩ := hex_z
            refine Or.inr ⟨e₀, he₀, ⟨z, hze, ?_⟩, by simp [f]⟩
            rcases hzS with rfl | rfl <;> simp [e₀]
      · rw [middleWeight_eq_sum_add]
        have hVsum : ∑ x : V, f (.inl x) = ∑ x' : V', g' (.inl x') := by
          have hsub : ∑ x : V, f (.inl x) =
              ∑ x ∈ Finset.univ.image (Subtype.val : V' → V), f (.inl x) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
            have hxS : x ∈ S := by
              by_contra hxn
              exact hx (Finset.mem_image.mpr ⟨⟨x, hxn⟩, Finset.mem_univ _, rfl⟩)
            simp [f, hxS]
          rw [hsub, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          simp [f, x'.2]
        have hEsum : ∑ e : G.edgeSet, f (.inr e) = 2 + ∑ e' : G'.edgeSet, g' (.inr e') := by
          have hsplit : ∀ e : G.edgeSet, f (.inr e) =
              (if e = e₀ then 2 else 0) +
                (if he : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e then
                  g' (.inr he.choose) else 0) := by
            intro e
            by_cases he₀ : e = e₀
            · subst he₀
              have hnot : ¬ ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e₀ := by
                rintro ⟨e', heq⟩
                have hu : u ∈ (deleteVerticesEdgeLift G S e' : Sym2 V) := heq ▸ by simp [e₀]
                exact notMem_of_mem_deleteVerticesEdgeLift hu (by simp [S])
              simp [f, hnot]
            · simp [f, he₀]
          simp_rw [hsplit, Finset.sum_add_distrib]
          have h1 : ∑ e : G.edgeSet, (if e = e₀ then 2 else 0) = 2 := by simp
          have h2 : ∑ e : G.edgeSet,
              (if he : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e then
                g' (.inr he.choose) else 0) =
              ∑ e' : G'.edgeSet, g' (.inr e') := by
            have hsub : ∑ e : G.edgeSet,
                (if he : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e then
                  g' (.inr he.choose) else 0) =
                ∑ e ∈ Finset.univ.image (deleteVerticesEdgeLift G S),
                  (if he : ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e then
                    g' (.inr he.choose) else 0) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
              have hnot : ¬ ∃ e' : G'.edgeSet, deleteVerticesEdgeLift G S e' = e :=
                fun ⟨e', heq⟩ ↦ he (Finset.mem_image.mpr ⟨e', Finset.mem_univ e', heq⟩)
              simp [hnot]
            rw [hsub, Finset.sum_image (fun a _ b _ h ↦ deleteVerticesEdgeLift_injective G S h)]
            refine Finset.sum_congr rfl fun e' _ ↦ ?_
            split_ifs with hex
            · exact congrArg (fun x ↦ g' (.inr x))
                (deleteVerticesEdgeLift_injective G S hex.choose_spec)
            · exact absurd ⟨e', rfl⟩ hex
          rw [h1, h2]
        rw [hVsum, hEsum]
        have hwg'_add : middleWeight G' g' =
            ∑ x' : V', g' (.inl x') + ∑ e' : G'.edgeSet, g' (.inr e') :=
          middleWeight_eq_sum_add G' g'
        omega
    · refine ⟨fun | .inl _ => 1 | .inr _ => 0, ?_, ?_⟩
      · refine ⟨fun x ↦ by rcases x with v | e <;> simp, fun v hv ↦ by simp at hv,
            fun e _ ↦ ?_⟩
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ a b =>
        exact False.elim (hadj ⟨a, b, hs⟩)
      · rw [middleWeight_eq_sum_add]
        have he_empty : IsEmpty G.edgeSet := by
          refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
          induction s using Sym2.ind with | _ a b =>
          exact hadj ⟨a, b, hs⟩
        simp [hn]

/-- Middle-function form of the middle-graph Roman domination order theorem: for every finite
graph `G` on `V`, $\gamma_R^\star(G) = |V(G)|$. -/
theorem middleRomanDomNumber_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    middleRomanDomNumber G = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hwf⟩ := exists_isMiddleRomanDom_weight_eq_card_aux (Fintype.card V) V rfl G
    exact (middleRomanDomNumber_le_of_isMiddleRomanDom hf).trans_eq hwf
  · obtain ⟨f, hf, hwf⟩ := exists_isMiddleRomanDom_weight_eq G
    exact hf.card_le_weight.trans_eq hwf

/-- Middle-graph Roman domination order theorem: for every finite graph `G` of order `n`,
$\gamma_R(M(G)) = |V(G)|$. -/
theorem romanDominationNumber_middleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    G.middleGraph.romanDominationNumber = Fintype.card V := by
  dsimp only
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [← middleRomanDomNumber_eq_romanDominationNumber]
  exact middleRomanDomNumber_eq_card G

lemma isMinMiddleRomanDom_iff_weight_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} :
    IsMinMiddleRomanDom G f ↔ IsMiddleRomanDom G f ∧ middleWeight G f = Fintype.card V := by
  rw [isMinMiddleRomanDom_iff, middleRomanDomNumber_eq_card]

lemma romanDominationNumber_middleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.middleGraph.romanDominationNumber = Fintype.card V := by
  rw [← middleRomanDomNumber_eq_romanDominationNumber]
  exact middleRomanDomNumber_eq_card G

end OrderTheorem

end Papers.arxiv_2106_01539
