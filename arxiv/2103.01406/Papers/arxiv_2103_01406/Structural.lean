module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Rat.Floor
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Secure Domination, Möbius Ladders, Symmetries, and Modification Lemmas

Foundational definitions, graph symmetries, modification/trimming/smoothing lemmas, and column-type
counting identities for secure domination on Cartesian products of graphs with paths and cycles and
on Möbius ladder graphs, formalized in Lean with standard Lean axioms.

## Main declarations

- **Secure domination**: `Guards`, `IsSecureDominatingSet`, `secureDominationNumber`,
  `secureDominationNumber_sum`, `isSecureDominatingSet_of_local`.
- **Möbius ladders and symmetries**: `mobiusLadder`, `mobiusLadderCycle`, `mobiusLadderCycleIso`,
  `mobiusShiftIso`, `rowFlipIso`, `rowRevIso`, `pathRevIso`, `cycleRotIso`, `cycleRevIso`.
- **Modification, balance, and trimming**: `IsSecureDominatingSet.of_le`,
  `IsSecureDominatingSet.deleteEdges_of_mem`, `IsSecureDominatingSet.induce_of_subset`,
  `IsSecureDominatingSet.deleteEdges_singleton_of_notMem`,
  `secureDominationNumber_induce_compl_add_card_le`, `colFinset`, `colType`, `typeCount`,
  `balance_fin2`, `balance_fin3`, `path_trim_block`, `cycle_trim_block`, `cycle_smooth_block`.

## Source correspondence

- Section 1 (Introduction): `Guards`, `IsSecureDominatingSet`, `secureDominationNumber`,
  `mobiusLadder`, `mobiusLadderCycleIso`.
- Section 2 (`\label{sec-notation}`): `\label{thm-mods}`, `\label{thm-mods2}`, `\label{cor-trim}`,
  `\label{eq-balance}`, `\label{lem-smoothing}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 0. Ceiling Arithmetic Bridges -/

section CeilHelpers

private lemma nat_ceil_div_eq {a b q : ℚ} (hb : 0 < b) {k : ℕ} (hk : (k : ℚ) = q)
    (hle : a ≤ b * q) (hgt : k = 0 ∨ b * ((k - 1 : ℕ) : ℚ) < a) : ⌈a / b⌉₊ = k := by
  refine le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ hb).mpr (by nlinarith))) ?_
  rcases hgt with rfl | hlt
  · omega
  · have : k - 1 < ⌈a / b⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hb).mpr (by nlinarith))
    omega

lemma ceil_three_mul_add_one_div_four (n : ℕ) :
    ⌈(3 * (n : ℚ) + 1) / 4⌉₊ = (3 * n + 4) / 4 :=
  nat_ceil_div_eq (by norm_num) rfl
    (by exact_mod_cast (show 3 * n + 1 ≤ 4 * ((3 * n + 4) / 4) by omega))
    (by by_cases h : (3 * n + 4) / 4 = 0 <;> [exact Or.inl h;
      exact Or.inr (by exact_mod_cast (show 4 * ((3 * n + 4) / 4 - 1) < 3 * n + 1 by omega))])

lemma ceil_div_three (n : ℕ) : ⌈(n : ℚ) / 3⌉₊ = (n + 2) / 3 :=
  nat_ceil_div_eq (by norm_num) rfl (by exact_mod_cast (show n ≤ 3 * ((n + 2) / 3) by omega))
    (by by_cases h : (n + 2) / 3 = 0 <;> [exact Or.inl h;
      exact Or.inr (by exact_mod_cast (show 3 * ((n + 2) / 3 - 1) < n by omega))])

lemma ceil_div_four (n : ℕ) : ⌈(n : ℚ) / 4⌉₊ = (n + 3) / 4 :=
  nat_ceil_div_eq (by norm_num) rfl (by exact_mod_cast (show n ≤ 4 * ((n + 3) / 4) by omega))
    (by by_cases h : (n + 3) / 4 = 0 <;> [exact Or.inl h;
      exact Or.inr (by exact_mod_cast (show 4 * ((n + 3) / 4 - 1) < n by omega))])

lemma ceil_three_mul_sub_three_div_four {k : ℕ} (hk : 1 ≤ k) :
    ⌈(3 * (k : ℚ) - 3) / 4⌉₊ = 3 * k / 4 :=
  nat_ceil_div_eq (by norm_num) rfl
    (by have hq : (3 * (k : ℚ)) ≤ 4 * ((3 * k / 4 : ℕ) : ℚ) + 3 :=
          by exact_mod_cast (show 3 * k ≤ 4 * (3 * k / 4) + 3 by omega)
        linarith)
    (by by_cases h : 3 * k / 4 = 0 <;> [exact Or.inl h;
      exact Or.inr (by
        have hq : 4 * ((3 * k / 4 - 1 : ℕ) : ℚ) + 3 < 3 * (k : ℚ) :=
          by exact_mod_cast (show 4 * (3 * k / 4 - 1) + 3 < 3 * k by omega)
        linarith)])

end CeilHelpers

/-! ### 1. Guards, Secure Dominating Sets, and Secure Domination Number -/

section SecureDomination
variable {V W : Type*}

/-- Vertex `w` **guards** vertex `v` with respect to `S` in `G` if `w ∈ S`, `v` is adjacent to `w`,
and replacing `w` by `v` in `S` yields a dominating set of `G`. -/
def Guards (G : SimpleGraph V) (S : Set V) (w v : V) : Prop :=
  w ∈ S ∧ G.Adj v w ∧ G.IsDominatingSet ((S \ {w}) ∪ {v})

lemma guards_def (G : SimpleGraph V) (S : Set V) (w v : V) :
    Guards G S w v = (w ∈ S ∧ G.Adj v w ∧ G.IsDominatingSet ((S \ {w}) ∪ {v})) := rfl

@[simp, grind =] lemma guards_iff (G : SimpleGraph V) (S : Set V) (w v : V) :
    Guards G S w v ↔ w ∈ S ∧ G.Adj v w ∧ G.IsDominatingSet ((S \ {w}) ∪ {v}) := Iff.rfl

/-- Local characterization of `Guards` when `S` is already dominating. -/
theorem guards_iff_of_isDominatingSet {G : SimpleGraph V} {S : Set V} (hdom : G.IsDominatingSet S)
    {w v : V} : Guards G S w v ↔ w ∈ S ∧ G.Adj v w ∧
      ∀ z, G.Adj z w → z ≠ w → z ∉ S → z = v ∨ G.Adj z v ∨ ∃ u ∈ S, u ≠ w ∧ G.Adj z u := by
  rw [guards_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun hvw ↦
    ⟨fun h z hzw _ hzS ↦ ?_, fun h z hz ↦ ?_⟩
  · by_cases hzv : z = v
    · exact Or.inl hzv
    · obtain ⟨u, (⟨huS, huw⟩ | rfl), hzu⟩ := h z (by simp [hzS, hzv])
      · exact Or.inr (Or.inr ⟨u, huS, huw, hzu⟩)
      · exact Or.inr (Or.inl hzu)
  · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and,
      Classical.not_not] at hz
    by_cases hzS : z ∈ S
    · have := hz.1 hzS; subst this; exact ⟨v, Or.inr rfl, hvw.symm⟩
    · obtain ⟨u, huS, hzu⟩ := hdom z hzS
      by_cases huw : u = w
      · subst huw
        rcases h z hzu (fun hzw ↦ hzS (hzw ▸ hw)) hzS with rfl | hzv' | ⟨u', hu'S, hu'w, hzu'⟩
        · exact absurd rfl hz.2
        · exact ⟨v, Or.inr rfl, hzv'⟩
        · exact ⟨u', Or.inl ⟨hu'S, hu'w⟩, hzu'⟩
      · exact ⟨u, Or.inl ⟨huS, huw⟩, hzu⟩

/-- A vertex subset `S` is a **secure dominating set** of `G` if `S` dominates `G` and every vertex
outside `S` is guarded by some vertex in `S`. -/
def IsSecureDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∀ v, v ∉ S → ∃ w, Guards G S w v

lemma isSecureDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsSecureDominatingSet G S = (G.IsDominatingSet S ∧ ∀ v, v ∉ S → ∃ w, Guards G S w v) := rfl

lemma IsSecureDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) : G.IsDominatingSet S := hS.1

theorem isSecureDominatingSet_iff_forall_notMem (G : SimpleGraph V) (S : Set V) :
    IsSecureDominatingSet G S ↔
      ∀ v, v ∉ S → ∃ w ∈ S, G.Adj v w ∧ G.IsDominatingSet ((S \ {w}) ∪ {v}) :=
  ⟨fun ⟨_, h⟩ v hv ↦ let ⟨w, hwS, hvw, hd⟩ := h v hv; ⟨w, hwS, hvw, hd⟩,
    fun h ↦ ⟨fun v hv ↦ let ⟨w, hwS, hvw, _⟩ := h v hv; ⟨w, hwS, hvw⟩,
      fun v hv ↦ let ⟨w, hwS, hvw, hd⟩ := h v hv; ⟨w, hwS, hvw, hd⟩⟩⟩

@[simp] lemma isSecureDominatingSet_univ (G : SimpleGraph V) : IsSecureDominatingSet G Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ hv ↦ absurd (Set.mem_univ _) hv⟩

@[simp] lemma isSecureDominatingSet_empty_iff (G : SimpleGraph V) :
    IsSecureDominatingSet G ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.1,
    fun h ↦ ⟨G.isDominatingSet_empty_iff.mpr h, fun v _ ↦ isEmptyElim v⟩⟩

lemma Iso.guards_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (w v : V) : Guards H (e '' S) (e w) (e v) ↔ Guards G S w v := by
  have himg : ((e '' S) \ {e w}) ∪ {e v} = e '' ((S \ {w}) ∪ {v}) := by
    ext y; refine ⟨?_, ?_⟩
    · rintro (⟨⟨x, hx, rfl⟩, hxw⟩ | rfl) <;>
        [exact ⟨x, Or.inl ⟨hx, fun h ↦ hxw (congrArg e h)⟩, rfl⟩; exact ⟨v, Or.inr rfl, rfl⟩]
    · rintro ⟨x, (⟨hx, hxw⟩ | rfl), rfl⟩ <;>
        [exact Or.inl ⟨⟨x, hx, rfl⟩, fun h ↦ hxw (e.injective h)⟩; exact Or.inr rfl]
  rw [guards_iff, guards_iff, e.injective.mem_set_image, e.map_adj_iff, himg,
    e.isDominatingSet_image_iff]

lemma Iso.isSecureDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsSecureDominatingSet H (e '' S) ↔ IsSecureDominatingSet G S := by
  refine ⟨fun ⟨hdom, hsec⟩ ↦ ⟨(e.isDominatingSet_image_iff S).mp hdom, fun v hv ↦ ?_⟩,
    fun ⟨hdom, hsec⟩ ↦ ⟨(e.isDominatingSet_image_iff S).mpr hdom, fun y hy ↦ ?_⟩⟩
  · obtain ⟨w', hw'⟩ := hsec (e v) (e.injective.mem_set_image.not.mpr hv)
    obtain ⟨w, _, rfl⟩ := hw'.1; exact ⟨w, (Iso.guards_image_iff e S w v).mp hw'⟩
  · obtain ⟨v, rfl⟩ := e.surjective y
    obtain ⟨w, hw⟩ := hsec v (fun hvS ↦ hy ⟨v, hvS, rfl⟩)
    exact ⟨e w, (Iso.guards_image_iff e S w v).mpr hw⟩

instance decidableIsSecureDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsSecureDominatingSet G (S : Set V)) := by
  refine decidable_of_iff' (∀ v : V, v ∉ S →
    ∃ w ∈ S, G.Adj v w ∧ G.IsDominatingSet ((insert v (S.erase w) : Finset V) : Set V)) ?_
  rw [isSecureDominatingSet_iff_forall_notMem]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [show ((insert v (S.erase w) : Finset V) : Set V) = ((S : Set V) \ {w}) ∪ {v} by ext; simp]
  simp

/-- Local neighbor criterion for `IsSecureDominatingSet`: every `v ∉ S` has a neighbor `w ∈ S`
such that every other neighbor `z ∉ S` of `w` is adjacent to `v` or to some `u ∈ S \ {w}`. -/
theorem isSecureDominatingSet_of_local {G : SimpleGraph V} {S : Set V}
    (hguard : ∀ v, v ∉ S → ∃ w ∈ S, G.Adj v w ∧
      ∀ z, z ∉ S → z ≠ v → G.Adj z w → G.Adj z v ∨ ∃ u ∈ S, u ≠ w ∧ G.Adj z u) :
    IsSecureDominatingSet G S := by
  rw [isSecureDominatingSet_iff_forall_notMem]
  intro v hv; obtain ⟨w, hwS, hvw, hz_guard⟩ := hguard v hv
  refine ⟨w, hwS, hvw, fun z hz ↦ ?_⟩
  by_cases hzw_eq : z = w
  · subst z; exact ⟨v, Or.inr rfl, hvw.symm⟩
  · have hzS : z ∉ S := fun h ↦ hz (Or.inl ⟨h, hzw_eq⟩)
    by_cases hzw : G.Adj z w
    · exact (hz_guard z hzS (fun h ↦ hz (Or.inr h)) hzw).elim (fun h ↦ ⟨v, Or.inr rfl, h⟩)
        fun ⟨u, huS, huw, hzu⟩ ↦ ⟨u, Or.inl ⟨huS, huw⟩, hzu⟩
    · obtain ⟨u, huS, hzu, _⟩ := hguard z hzS
      exact ⟨u, Or.inl ⟨huS, fun h ↦ hzw (h ▸ hzu)⟩, hzu⟩

/-- The **secure domination number** $\gamma_s(G)$ of a finite graph `G`. -/
noncomputable def secureDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k}

lemma secureDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    secureDominationNumber G =
      sInf {k | ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [secureDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

theorem exists_isSecureDominatingSet_card_eq [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = secureDominationNumber G := by
  rw [secureDominationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma secureDominationNumber_le_of_isSecureDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsSecureDominatingSet G (S : Set V)) :
    secureDominationNumber G ≤ S.card := by
  rw [secureDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma card_le_of_isSecureDominatingSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsSecureDominatingSet G (S : Set V)) :
    secureDominationNumber G ≤ S.card := secureDominationNumber_le_of_isSecureDominatingSet hS

lemma dominationNumber_le_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ secureDominationNumber G := by
  obtain ⟨S, hS, hc⟩ := exists_isSecureDominatingSet_card_eq G
  exact hc ▸ G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet

lemma secureDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    secureDominationNumber G ≤ Fintype.card V :=
  (secureDominationNumber_le_of_isSecureDominatingSet (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

lemma one_le_secureDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ secureDominationNumber G :=
  G.one_le_dominationNumber_of_nonempty.trans (dominationNumber_le_secureDominationNumber G)

@[simp] lemma secureDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    secureDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((secureDominationNumber_le_card G).trans_eq Fintype.card_eq_zero)

lemma Iso.secureDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : secureDominationNumber G = secureDominationNumber H := by
  rw [secureDominationNumber_def, secureDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩ <;>
  [exact (by simpa [Finset.coe_map] using (Iso.isSecureDominatingSet_image_iff e _).mpr hS);
   exact (by simpa [Finset.coe_map] using (Iso.isSecureDominatingSet_image_iff e.symm _).mpr hT)]

@[simp] theorem isSecureDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) : IsSecureDominatingSet (G ⊕g H) S ↔
      IsSecureDominatingSet G (Sum.inl ⁻¹' S) ∧ IsSecureDominatingSet H (Sum.inr ⁻¹' S) := by
  simp only [isSecureDominatingSet_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hG, hH⟩ x hx ↦ ?_⟩
  · obtain ⟨w | w, hyS, hadj, hdom⟩ := h (.inl u) hu
    · have hL := ((G.isDominatingSet_sum_iff H _).mp hdom).1
      exact ⟨w, hyS, sum_adj_inl.mp hadj, by rwa [show Sum.inl ⁻¹' ((S \ {Sum.inl w}) ∪
        {Sum.inl u}) = ((Sum.inl ⁻¹' S) \ {w}) ∪ {u} by ext; simp] at hL⟩
    · simp at hadj
  · obtain ⟨w | w, hyS, hadj, hdom⟩ := h (.inr v) hv
    · simp at hadj
    · have hR := ((G.isDominatingSet_sum_iff H _).mp hdom).2
      exact ⟨w, hyS, sum_adj_inr.mp hadj, by rwa [show Sum.inr ⁻¹' ((S \ {Sum.inr w}) ∪
        {Sum.inr v}) = ((Sum.inr ⁻¹' S) \ {w}) ∪ {v} by ext; simp] at hR⟩
  · rcases x with u | v
    · obtain ⟨w, hwS, hadj, hdom⟩ := hG u hx
      refine ⟨.inl w, hwS, sum_adj_inl.mpr hadj, (G.isDominatingSet_sum_iff H _).mpr ⟨?_, ?_⟩⟩
      · rwa [show Sum.inl ⁻¹' ((S \ {Sum.inl w}) ∪ {Sum.inl u}) = ((Sum.inl ⁻¹' S) \ {w}) ∪ {u}
          by ext; simp]
      · rw [show Sum.inr ⁻¹' ((S \ {Sum.inl w}) ∪ {Sum.inl u}) = Sum.inr ⁻¹' S by ext; simp]
        exact fun z hz ↦ let ⟨w', hw', hadj', _⟩ := hH z hz; ⟨w', hw', hadj'⟩
    · obtain ⟨w, hwS, hadj, hdom⟩ := hH v hx
      refine ⟨.inr w, hwS, sum_adj_inr.mpr hadj, (G.isDominatingSet_sum_iff H _).mpr ⟨?_, ?_⟩⟩
      · rw [show Sum.inl ⁻¹' ((S \ {Sum.inr w}) ∪ {Sum.inr v}) = Sum.inl ⁻¹' S by ext; simp]
        exact fun z hz ↦ let ⟨w', hw', hadj', _⟩ := hG z hz; ⟨w', hw', hadj'⟩
      · rwa [show Sum.inr ⁻¹' ((S \ {Sum.inr w}) ∪ {Sum.inr v}) = ((Sum.inr ⁻¹' S) \ {w}) ∪ {v}
          by ext; simp]

/-- Additivity of the secure domination number over binary disjoint sums. -/
theorem secureDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    secureDominationNumber (G ⊕g H) = secureDominationNumber G + secureDominationNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hc₁⟩ := exists_isSecureDominatingSet_card_eq G
    obtain ⟨S₂, hS₂, hc₂⟩ := exists_isSecureDominatingSet_card_eq H
    have hsec : IsSecureDominatingSet (G ⊕g H)
        ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isSecureDominatingSet_sum_iff,
        show Sum.inl ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₁ : Set V)
          by ext; simp,
        show Sum.inr ⁻¹' ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) = (S₂ : Set W)
          by ext; simp]
      exact ⟨hS₁, hS₂⟩
    exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq
      (by rw [Finset.card_disjSum, hc₁, hc₂])
  · obtain ⟨S, hS, hc⟩ := exists_isSecureDominatingSet_card_eq (G ⊕g H)
    have hLR := (isSecureDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    rw [show Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) by ext; simp,
      show Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) by ext; simp] at hLR
    rw [← hc, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (secureDominationNumber_le_of_isSecureDominatingSet hLR.1)
      (secureDominationNumber_le_of_isSecureDominatingSet hLR.2)

end SecureDomination

/-! ### 2. Möbius Ladder Graph and Graph Symmetries -/

section MobiusAndSymmetries

/-- Congruence of Cartesian box products along graph isomorphisms. -/
@[simps!] def boxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := eG.toEquiv.prodCongr eH.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    change G₂.Adj (eG u₁) (eG u₂) ∧ eH w₁ = eH w₂ ∨ H₂.Adj (eH w₁) (eH w₂) ∧ eG u₁ = eG u₂ ↔
      G₁.Adj u₁ u₂ ∧ w₁ = w₂ ∨ H₁.Adj w₁ w₂ ∧ u₁ = u₂
    rw [eG.map_adj_iff, eH.map_adj_iff, eG.injective.eq_iff, eH.injective.eq_iff]

/-- Reversal automorphism `i ↦ Fin.rev i` of `pathGraph n`. -/
@[simps!] def pathRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by
    have := u.isLt; have := v.isLt
    change (pathGraph n).Adj u.rev v.rev ↔ (pathGraph n).Adj u v
    simp only [pathGraph_adj, Fin.val_rev]; omega

/-- Row-swap automorphism of `pathGraph 2`. -/
abbrev rowFlipIso : pathGraph 2 ≃g pathGraph 2 := pathRevIso 2

/-- Row-reversal automorphism of `pathGraph 3`. -/
abbrev rowRevIso : pathGraph 3 ≃g pathGraph 3 := pathRevIso 3

lemma fin_sub_val_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (x y : Fin m) :
    (x - y).val = 1 ↔ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = m - 1) := by
  have := x.isLt; have := y.isLt; by_cases hlt : x < y
  · rw [Fin.coe_sub_iff_lt.mpr hlt]; rw [Fin.lt_def] at hlt; omega
  · rw [Fin.sub_val_of_le (not_lt.mp hlt)]; rw [Fin.lt_def] at hlt; omega

lemma cycleGraph_adj_val_iff {q : ℕ} (hq : 3 ≤ q) (i j : Fin q) :
    (cycleGraph q).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = q - 1 ∧ j.val = 0) ∨ (j.val = q - 1 ∧ i.val = 0) := by
  match q with
  | 0 | 1 | 2 => omega
  | m + 3 =>
    have := i.isLt; have := j.isLt
    rw [cycleGraph_adj', fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
    omega

/-- Cyclic rotation automorphism of `cycleGraph n` by `k` steps (`i ↦ (i + k) mod n`). -/
def cycleRotIso (n k : ℕ) : cycleGraph n ≃g cycleGraph n where
  toEquiv :=
    if hn : 0 < n then
      { toFun := fun i ↦ ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
        invFun := fun i ↦ ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
        left_inv := fun i ↦ by
          ext; dsimp only; have hkm := Nat.mod_lt k hn; have hk := (Nat.div_add_mod' k n).symm
          rw [Nat.mod_add_mod, show i.val + k + (n - k % n) = i.val + (k / n + 1) * n by
            rw [show i.val + k + (n - k % n) = i.val + (k / n * n + n) by omega]; congr 1; ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i ↦ by
          ext; dsimp only; have hkm := Nat.mod_lt k hn; have hk := (Nat.div_add_mod' k n).symm
          rw [Nat.mod_add_mod, show i.val + (n - k % n) + k = i.val + (k / n + 1) * n by
            rw [show i.val + (n - k % n) + k = i.val + (k / n * n + n) by omega]; congr 1; ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt] }
    else Equiv.refl (Fin n)
  map_rel_iff' {u v} := by
    match n with
    | 0 => exact u.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      have hm : 0 < m + 2 := by omega
      simp only [hm, dite_true, Equiv.coe_fn_mk, cycleGraph_adj]
      let k' : Fin (m + 2) := ⟨k % (m + 2), Nat.mod_lt _ hm⟩
      rw [(by ext; simp [k', Fin.val_add, Nat.add_mod] :
            (⟨(u.val + k) % (m + 2), Nat.mod_lt _ hm⟩ : Fin (m + 2)) = u + k'),
          (by ext; simp [k', Fin.val_add, Nat.add_mod] :
            (⟨(v.val + k) % (m + 2), Nat.mod_lt _ hm⟩ : Fin (m + 2)) = v + k'),
          add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

@[simp] lemma cycleRotIso_val {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    (cycleRotIso n k i).val = (i.val + k) % n := by simp [cycleRotIso, hn]

/-- Reflection automorphism `i ↦ Fin.rev i` of `cycleGraph n`. -/
@[simps!] def cycleRevIso (n : ℕ) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by
    match n with
    | 0 => exact u.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      have := u.isLt; have := v.isLt
      change (cycleGraph (m + 2)).Adj u.rev v.rev ↔ (cycleGraph (m + 2)).Adj u v
      rw [cycleGraph_adj', cycleGraph_adj', fin_sub_val_eq_one_iff (by omega),
        fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega),
        fin_sub_val_eq_one_iff (by omega)]
      simp only [Fin.val_rev]; omega

/-- The **Möbius ladder graph** $M_{2n}$ on `Fin 2 × Fin n`. -/
def mobiusLadder (n : ℕ) : SimpleGraph (Fin 2 × Fin n) where
  Adj x y := (pathGraph 2 □ pathGraph n).Adj x y ∨
    (2 ≤ n ∧ x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = n - 1) ∨ (x.2.val = n - 1 ∧ y.2.val = 0)))
  symm := ⟨fun _ _ h ↦ h.imp Adj.symm fun ⟨hn, hne, htw⟩ ↦
    ⟨hn, hne.symm, htw.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (pathGraph 2 □ pathGraph n).irrefl fun ⟨_, hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelMobiusLadderAdj (n : ℕ) : DecidableRel (mobiusLadder n).Adj :=
  fun x y ↦ decidable_of_iff'
    (((pathGraph 2).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (pathGraph n).Adj x.2 y.2 ∧ x.1 = y.1) ∨
      (2 ≤ n ∧ x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = n - 1) ∨ (x.2.val = n - 1 ∧ y.2.val = 0))))
    Iff.rfl

@[simp] lemma mobiusLadder_adj {n : ℕ} {x y : Fin 2 × Fin n} :
    (mobiusLadder n).Adj x y ↔ (pathGraph 2 □ pathGraph n).Adj x y ∨
      (2 ≤ n ∧ x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = n - 1) ∨ (x.2.val = n - 1 ∧ y.2.val = 0))) :=
  Iff.rfl

lemma pathGraph_boxProd_le_mobiusLadder (n : ℕ) : pathGraph 2 □ pathGraph n ≤ mobiusLadder n :=
  fun _ _ h ↦ Or.inl h

private lemma add_half_mod {n x : ℕ} (hx : x < 2 * n) :
    (x + n) % (2 * n) = if x < n then x + n else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + n = (x - n) + 1 * (2 * n) by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]

/-- The $2n$-cycle presentation of the Möbius ladder $M_{2n}$ on `Fin (2 * n)`. -/
def mobiusLadderCycle (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := (cycleGraph (2 * n)).Adj u v ∨ (2 ≤ n ∧ (u.val + n) % (2 * n) = v.val)
  symm := ⟨fun u v h ↦ h.imp Adj.symm fun ⟨hn, hch⟩ ↦ ⟨hn, by
    have := u.isLt; have := v.isLt; rw [add_half_mod u.isLt] at hch
    rw [add_half_mod v.isLt]; split_ifs at hch ⊢ <;> omega⟩⟩
  loopless := ⟨fun u h ↦ h.elim (cycleGraph (2 * n)).irrefl fun ⟨_, hch⟩ ↦ by
    have := u.isLt; rw [add_half_mod u.isLt] at hch; split_ifs at hch <;> omega⟩

instance instDecidableRelMobiusLadderCycleAdj (n : ℕ) : DecidableRel (mobiusLadderCycle n).Adj :=
  fun u v ↦ decidable_of_iff'
    ((cycleGraph (2 * n)).Adj u v ∨ (2 ≤ n ∧ (u.val + n) % (2 * n) = v.val)) Iff.rfl

@[simp] lemma mobiusLadderCycle_adj {n : ℕ} {u v : Fin (2 * n)} :
    (mobiusLadderCycle n).Adj u v ↔
      (cycleGraph (2 * n)).Adj u v ∨ (2 ≤ n ∧ (u.val + n) % (2 * n) = v.val) := Iff.rfl

/-- Canonical isomorphism `mobiusLadder n ≃g mobiusLadderCycle n` for `2 ≤ n`. -/
def mobiusLadderCycleIso {n : ℕ} (hn : 2 ≤ n) : mobiusLadder n ≃g mobiusLadderCycle n where
  toFun x := ⟨x.1.val * n + x.2.val, by have := x.1.isLt; have := x.2.isLt; nlinarith⟩
  invFun u := (⟨u.val / n, by have := u.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩,
    ⟨u.val % n, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨r, c⟩ ↦ by
    have hc := c.isLt; ext <;> dsimp only
    · rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_zero_iff.mpr (Or.inr hc), zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  right_inv u := by ext; exact Nat.div_add_mod' u.val n
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    have := r₁.isLt; have := r₂.isLt; have := c₁.isLt; have := c₂.isLt
    let u : Fin (2 * n) := ⟨r₁.val * n + c₁.val, by nlinarith⟩
    let v : Fin (2 * n) := ⟨r₂.val * n + c₂.val, by nlinarith⟩
    change (mobiusLadderCycle n).Adj u v ↔ (mobiusLadder n).Adj (r₁, c₁) (r₂, c₂)
    rw [mobiusLadderCycle_adj, cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) u v,
      fin_sub_val_eq_one_iff (by omega) v u, mobiusLadder_adj, boxProd_adj, pathGraph_adj,
      pathGraph_adj]
    have hch : (u.val + n) % (2 * n) = v.val ↔ r₁.val ≠ r₂.val ∧ c₁.val = c₂.val := by
      rw [add_half_mod u.isLt]; simp only [u, v]
      rcases (show r₁.val = 0 ∨ r₁.val = 1 by omega) with h1 | h1 <;>
        rcases (show r₂.val = 0 ∨ r₂.val = 1 by omega) with h2 | h2 <;>
        simp only [h1, h2] <;> split_ifs <;> omega
    change (_ ∨ _) ∨ (2 ≤ n ∧ (u.val + n) % (2 * n) = v.val) ↔ _
    rw [hch]; simp only [u, v, hn, true_and, Fin.ext_iff]
    rcases (show r₁.val = 0 ∨ r₁.val = 1 by omega) with h1 | h1 <;>
      rcases (show r₂.val = 0 ∨ r₂.val = 1 by omega) with h2 | h2 <;> rw [h1, h2] <;> omega

@[simp] lemma mobiusLadderCycleIso_apply_val {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 × Fin n) :
    (mobiusLadderCycleIso hn x).val = x.1.val * n + x.2.val := rfl

/-- One-step twist-relocation shift automorphism of `mobiusLadder n`. -/
def mobiusShiftIso (n : ℕ) : mobiusLadder n ≃g mobiusLadder n where
  toEquiv :=
    if hn : 2 ≤ n then
      { toFun := fun x ↦
          if hc : x.2.val + 1 < n then (x.1, ⟨x.2.val + 1, hc⟩) else (x.1.rev, ⟨0, by omega⟩)
        invFun := fun x ↦
          if _ : x.2.val = 0 then (x.1.rev, ⟨n - 1, by omega⟩) else (x.1, ⟨x.2.val - 1, by omega⟩)
        left_inv := fun ⟨_, c⟩ ↦ by
          have := c.isLt; dsimp only
          by_cases h1 : c.val + 1 < n
          · simp only [h1, dite_true, show c.val + 1 ≠ 0 by omega, dite_false]; ext <;> simp
          · simp only [h1, dite_false, dite_true, Fin.rev_rev]; ext <;> [rfl; (dsimp only; omega)]
        right_inv := fun ⟨_, c⟩ ↦ by
          have := c.isLt; dsimp only
          by_cases h1 : c.val = 0
          · simp only [h1, dite_true, show ¬ (n - 1) + 1 < n by omega, dite_false, Fin.rev_rev]
            ext <;> [rfl; (dsimp only; omega)]
          · simp only [h1, dite_false, show (c.val - 1) + 1 < n by omega, dite_true]
            ext <;> [rfl; (dsimp only; omega)] }
    else Equiv.refl _
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    by_cases hn : 2 ≤ n
    · let e := mobiusLadderCycleIso hn; let rot := cycleRotIso (2 * n) 1
      have hrot : ∀ u v : Fin (2 * n),
          (mobiusLadderCycle n).Adj (rot u) (rot v) ↔ (mobiusLadderCycle n).Adj u v := fun u v ↦ by
        have := u.isLt; have := v.isLt
        rw [mobiusLadderCycle_adj, mobiusLadderCycle_adj, rot.map_rel_iff]
        refine or_congr_right (and_congr_right fun _ ↦ ?_)
        rw [add_half_mod (rot u).isLt, add_half_mod u.isLt]
        simp only [rot, cycleRotIso_val (by omega : 0 < 2 * n)]
        by_cases hu1 : u.val + 1 < 2 * n <;> by_cases hv1 : v.val + 1 < 2 * n
        · simp only [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1]; split_ifs <;> omega
        · simp only [Nat.mod_eq_of_lt hu1, show v.val + 1 = 2 * n by omega, Nat.mod_self]
          split_ifs <;> omega
        · simp only [show u.val + 1 = 2 * n by omega, Nat.mod_self, Nat.mod_eq_of_lt hv1]
          split_ifs <;> omega
        · simp only [show u.val + 1 = 2 * n by omega, show v.val + 1 = 2 * n by omega, Nat.mod_self]
          split_ifs <;> omega
      have heq : ∀ (r : Fin 2) (c : Fin n),
          e (if hc : c.val + 1 < n then (r, ⟨c.val + 1, hc⟩) else (r.rev, ⟨0, by omega⟩)) =
            rot (e (r, c)) := fun r c ↦ by
        have := r.isLt; have := c.isLt; ext; dsimp only [e, rot]
        rw [cycleRotIso_val (by omega : 0 < 2 * n), mobiusLadderCycleIso_apply_val]
        by_cases hlt : c.val + 1 < n
        · simp only [hlt, dite_true, mobiusLadderCycleIso_apply_val]
          have hlt2 : r.val * n + c.val + 1 < 2 * n := by
            rcases (show r.val = 0 ∨ r.val = 1 by omega) with h | h <;> rw [h] <;> omega
          rw [Nat.mod_eq_of_lt hlt2]; omega
        · simp only [hlt, dite_false, mobiusLadderCycleIso_apply_val, Fin.val_rev]
          rcases (show r.val = 0 ∨ r.val = 1 by omega) with h | h <;> rw [h]
          · simp only [zero_add, Nat.reduceSub, one_mul, zero_mul, add_zero,
              show c.val = n - 1 by omega]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · simp [show c.val = n - 1 by omega, show n + (n - 1) + 1 = 2 * n by omega]
      simp only [hn, dite_true, Equiv.coe_fn_mk]
      rw [← e.map_rel_iff, ← e.map_rel_iff (a := (r₁, c₁)), heq, heq, hrot]
    · simp [hn]

lemma mobiusShiftIso_apply_of_lt {n : ℕ} (hn : 2 ≤ n) (r : Fin 2) (c : Fin n)
    (hc : c.val + 1 < n) :
    mobiusShiftIso n (r, c) = (r, ⟨c.val + 1, hc⟩) := by simp [mobiusShiftIso, hn, hc]

lemma mobiusShiftIso_apply_of_last {n : ℕ} (hn : 2 ≤ n) (r : Fin 2) (c : Fin n)
    (hc : c.val + 1 = n) :
    mobiusShiftIso n (r, c) = (Fin.rev r, ⟨0, by omega⟩) := by
  simp [mobiusShiftIso, hn, show ¬ c.val + 1 < n by omega]

lemma mobiusShiftIso_snd_val {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 × Fin n) :
    (mobiusShiftIso n x).2.val = (x.2.val + 1) % n := by
  rcases x with ⟨r, c⟩; by_cases hlt : c.val + 1 < n
  · rw [mobiusShiftIso_apply_of_lt hn r c hlt, Nat.mod_eq_of_lt hlt]
  · have heq : c.val + 1 = n := by have := c.isLt; omega
    rw [mobiusShiftIso_apply_of_last hn r c heq, heq, Nat.mod_self]

/-- Row-flip automorphism of `mobiusLadder n`. -/
@[simps!] def mobiusRowFlipIso (n : ℕ) : mobiusLadder n ≃g mobiusLadder n where
  toEquiv := Fin.revPerm.prodCongr (Equiv.refl (Fin n))
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩; have := r₁.isLt; have := r₂.isLt
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Fin.revPerm_apply,
      mobiusLadder_adj, boxProd_adj, pathGraph_adj, ne_eq, Fin.ext_iff, Fin.val_rev]; omega

/-- Column-reversal automorphism of `mobiusLadder n`. -/
@[simps!] def mobiusRevIso (n : ℕ) : mobiusLadder n ≃g mobiusLadder n where
  toEquiv := (Equiv.refl (Fin 2)).prodCongr Fin.revPerm
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩; have := c₁.isLt; have := c₂.isLt
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Fin.revPerm_apply,
      mobiusLadder_adj, boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_rev]; omega

end MobiusAndSymmetries

/-! ### 3. Graph Modification Lemmas, Column Balance, Trimming, and Smoothing -/

section ModificationsAndTrimming
variable {V W : Type*}

theorem IsSecureDominatingSet.of_le {G H : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) (hGH : G ≤ H) : IsSecureDominatingSet H S := by
  rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  intro v hv; obtain ⟨w, hwS, hvw, hdom⟩ := hS v hv; exact ⟨w, hwS, hGH hvw, hdom.of_le hGH⟩

theorem secureDominationNumber_anti [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    secureDominationNumber H ≤ secureDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq G
  exact hcard ▸ secureDominationNumber_le_of_isSecureDominatingSet (hS.of_le hGH)

lemma boxProd_mono {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : G₁ □ H₁ ≤ G₂ □ H₂ :=
  fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨hG h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨hH h1, h2⟩)

theorem secureDominationNumber_boxProd_cycleGraph_le_pathGraph [Fintype V] (G : SimpleGraph V)
    (n : ℕ) :
    secureDominationNumber (G □ cycleGraph n) ≤ secureDominationNumber (G □ pathGraph n) :=
  secureDominationNumber_anti (boxProd_mono le_rfl pathGraph_le_cycleGraph)

theorem secureDominationNumber_mobiusLadder_le_boxProd_pathGraph (n : ℕ) :
    secureDominationNumber (mobiusLadder n) ≤ secureDominationNumber (pathGraph 2 □ pathGraph n) :=
  secureDominationNumber_anti (pathGraph_boxProd_le_mobiusLadder n)

/-- Simultaneous edge deletion preserving secure domination. -/
theorem IsSecureDominatingSet.deleteEdges_of_iff_and_no_common {G : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) {E : Set (Sym2 V)}
    (hiff : ∀ a b, G.Adj a b → s(a, b) ∈ E → (a ∈ S ↔ b ∈ S))
    (hnocom : ∀ a b, G.Adj a b → s(a, b) ∈ E → a ∉ S → ¬ ∃ c ∈ S, G.Adj a c ∧ G.Adj b c) :
    IsSecureDominatingSet (G.deleteEdges E) S := by
  have hdomS := hS.isDominatingSet; rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  intro x hx; obtain ⟨a, haS, hxa, hdom⟩ := hS x hx
  have hxaE : s(x, a) ∉ E := fun hE ↦ hx ((hiff x a hxa hE).mpr haS)
  refine ⟨a, haS, deleteEdges_adj.mpr ⟨hxa, hxaE⟩, fun z hz ↦ ?_⟩
  by_cases hza : z = a
  · subst z; exact ⟨x, Or.inr rfl, deleteEdges_adj.mpr ⟨hxa.symm, by rwa [Sym2.eq_swap]⟩⟩
  · have hzS : z ∉ S := fun hz' ↦ hz (Or.inl ⟨hz', hza⟩)
    obtain ⟨u, (⟨huS, hua⟩ | hux), hzu⟩ := hdom z hz
    · exact ⟨u, Or.inl ⟨huS, hua⟩,
        deleteEdges_adj.mpr ⟨hzu, fun hE ↦ hzS ((hiff z u hzu hE).mpr huS)⟩⟩
    · rw [Set.mem_singleton_iff] at hux; subst u
      by_cases hzxE : s(z, x) ∈ E
      · obtain ⟨c, hcS, hzc⟩ := hdomS z hzS
        exact ⟨c, Or.inl ⟨hcS, fun hca ↦ hnocom z x hzu hzxE hzS ⟨a, haS, hca ▸ hzc, hxa⟩⟩,
          deleteEdges_adj.mpr ⟨hzc, fun hE ↦ hzS ((hiff z c hzc hE).mpr hcS)⟩⟩
      · exact ⟨x, Or.inr rfl, deleteEdges_adj.mpr ⟨hzu, hzxE⟩⟩

theorem IsSecureDominatingSet.deleteEdges_of_mem {G : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) {E : Set (Sym2 V)} (hE : ∀ e ∈ E, ∀ x ∈ e, x ∈ S) :
    IsSecureDominatingSet (G.deleteEdges E) S :=
  hS.deleteEdges_of_iff_and_no_common
    (fun a b _ he ↦ ⟨fun _ ↦ hE _ he b (by simp), fun _ ↦ hE _ he a (by simp)⟩)
    (fun a _ _ he haS ↦ absurd (hE _ he a (by simp)) haS)

theorem IsSecureDominatingSet.deleteEdges_singleton_of_mem {G : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    IsSecureDominatingSet (G.deleteEdges {s(v, w)}) S :=
  hS.deleteEdges_of_mem fun _ he x hx ↦ by
    rw [Set.mem_singleton_iff] at he; subst he
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

theorem IsSecureDominatingSet.induce_compl_of_boundary_notMem {G : SimpleGraph V} {S U : Set V}
    (hS : IsSecureDominatingSet G S) (hU : ∀ a ∈ U, ∀ b ∉ U, G.Adj a b → a ∉ S) :
    IsSecureDominatingSet (G.induce Uᶜ) (Subtype.val ⁻¹' S) := by
  rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  rintro ⟨v, hvU⟩ hvS; obtain ⟨w, hwS, hvw, hdom⟩ := hS v hvS
  refine ⟨⟨w, fun hwU' ↦ hU w hwU' v hvU hvw.symm hwS⟩, hwS, hvw, fun ⟨z, hzU⟩ hz ↦ ?_⟩
  have hz' : z ∉ (S \ {w}) ∪ {v} := by
    rintro (⟨hzS, hzw⟩ | hzv)
    · exact hz (Or.inl ⟨hzS, fun h ↦ hzw (congrArg Subtype.val h)⟩)
    · rw [Set.mem_singleton_iff] at hzv; subst z; exact hz (Or.inr rfl)
  obtain ⟨u, (⟨huS, huw⟩ | huv), hzu⟩ := hdom z hz'
  · exact ⟨⟨u, fun huU' ↦ hU u huU' z hzU hzu.symm huS⟩,
      Or.inl ⟨huS, fun h ↦ huw (congrArg Subtype.val h)⟩, hzu⟩
  · rw [Set.mem_singleton_iff] at huv; subst u; exact ⟨⟨v, hvU⟩, Or.inr rfl, hzu⟩

theorem IsSecureDominatingSet.induce_of_subset {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) (hS : IsSecureDominatingSet G S) :
    IsSecureDominatingSet (G.induce T) (Subtype.val ⁻¹' S) := by
  rw [← compl_compl T]
  exact hS.induce_compl_of_boundary_notMem (U := Tᶜ) fun a haT _ _ _ haS ↦ haT (hST haS)

/-- Deleting an edge `vw` between outside vertices when both have `> 1` neighbor in `S` or their
common neighborhood in `S` does not have size `1`. -/
theorem IsSecureDominatingSet.deleteEdges_singleton_of_notMem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : IsSecureDominatingSet G (S : Set V)) {v w : V} (hv : v ∉ S) (hw : w ∉ S)
    (hcond : (1 < (G.neighborFinset v ∩ S).card ∧ 1 < (G.neighborFinset w ∩ S).card) ∨
      (G.neighborFinset v ∩ G.neighborFinset w ∩ S).card ≠ 1) :
    IsSecureDominatingSet (G.deleteEdges {s(v, w)}) (S : Set V) := by
  have hdomS := hS.isDominatingSet
  have hexists : ∀ x y : V, (x = v ∧ y = w ∨ x = w ∧ y = v) →
      ∀ a ∈ S, G.Adj x a → ∃ a' ∈ S, a' ≠ a ∧ G.Adj y a' := fun x y hxy a haS hxa ↦ by
    have hyS : y ∉ (S : Set V) := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa
    rcases hcond with ⟨_, _⟩ | hne1
    · have hcard : 1 < (G.neighborFinset y ∩ S).card := by
        rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      obtain ⟨a', ha'mem, ha'ne⟩ := Finset.exists_mem_ne hcard a
      rw [Finset.mem_inter, mem_neighborFinset] at ha'mem; exact ⟨a', ha'mem.2, ha'ne, ha'mem.1⟩
    · by_cases hya : G.Adj y a
      · have hmem : a ∈ G.neighborFinset v ∩ G.neighborFinset w ∩ S := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [haS, hxa, hya]
        obtain ⟨a', ha'mem, ha'ne⟩ := Finset.exists_mem_ne
          (Nat.lt_of_le_of_ne (Finset.card_pos.mpr ⟨a, hmem⟩) hne1.symm) a
        simp only [Finset.mem_inter, mem_neighborFinset] at ha'mem
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact ⟨a', ha'mem.2, ha'ne, ha'mem.1.2⟩; exact ⟨a', ha'mem.2, ha'ne, ha'mem.1.1⟩]
      · obtain ⟨a', ha'S, hya'⟩ := hdomS y hyS; exact ⟨a', ha'S, fun h ↦ hya (h ▸ hya'), hya'⟩
  rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  intro x hx; obtain ⟨a, haS, hxa, hdom⟩ := hS x hx
  have hxaE : s(x, a) ≠ s(v, w) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd haS (by assumption)
  refine ⟨a, haS, deleteEdges_adj.mpr ⟨hxa, by simpa using hxaE⟩, fun z hz ↦ ?_⟩
  by_cases hza : z = a
  · subst z
    exact ⟨x, Or.inr rfl, deleteEdges_adj.mpr ⟨hxa.symm, by simpa [Sym2.eq_swap] using hxaE⟩⟩
  · obtain ⟨u, (⟨huS, hua⟩ | hux), hzu⟩ := hdom z hz
    · have hzuE : s(z, u) ≠ s(v, w) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd huS (by assumption)
      exact ⟨u, Or.inl ⟨huS, hua⟩, deleteEdges_adj.mpr ⟨hzu, by simpa using hzuE⟩⟩
    · rw [Set.mem_singleton_iff] at hux; subst u
      by_cases hzxE : s(z, x) = s(v, w)
      · have hxy : x = v ∧ z = w ∨ x = w ∧ z = v :=
          (Sym2.eq_iff.mp hzxE).elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
            fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩
        obtain ⟨a', ha'S, ha'ne, hza'⟩ := hexists x z hxy a haS hxa
        have hza'E : s(z, a') ≠ s(v, w) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd ha'S (by assumption)
        exact ⟨a', Or.inl ⟨ha'S, ha'ne⟩, deleteEdges_adj.mpr ⟨hza', by simpa using hza'E⟩⟩
      · exact ⟨x, Or.inr rfl, deleteEdges_adj.mpr ⟨hzu, by simpa using hzxE⟩⟩

/-- Boundary-isolated vertex trimming: $\gamma_s(G[V \setminus U]) + |U \cap S| \le |S|$. -/
theorem secureDominationNumber_induce_compl_add_card_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S U : Finset V}
    (hS : IsSecureDominatingSet G (S : Set V)) (hU : ∀ a ∈ U, ∀ b ∉ U, G.Adj a b → a ∉ S) :
    secureDominationNumber (G.induce ((U : Set V)ᶜ)) + (U ∩ S).card ≤ S.card := by
  have hsec := hS.induce_compl_of_boundary_notMem (U := (U : Set V)) hU
  let S' : Finset ↑((U : Set V)ᶜ) := Finset.univ.filter fun x ↦ x.1 ∈ S
  rw [show Subtype.val ⁻¹' (S : Set V) = (S' : Set ↑((U : Set V)ᶜ)) by ext; simp [S']] at hsec
  have hle := secureDominationNumber_le_of_isSecureDominatingSet hsec
  have hbij : S'.card = (S \ U).card := Finset.card_bij (fun x _ ↦ x.1)
    (fun ⟨x, hxU⟩ hxS ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hxS).2, hxU⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, by simp [S', (Finset.mem_sdiff.mp hx).1], rfl⟩)
  have := Finset.card_sdiff_add_card_inter S U; rw [Finset.inter_comm] at this; omega

end ModificationsAndTrimming

/-! ### 4. Column Types, Balance Equations, and Specialized Trimming / Smoothing -/

section ColumnCountingAndBlocks
variable {V : Type*} {n : ℕ}

/-- The slice of `S` in column `i`. -/
def colFinset [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) : Finset V :=
  Finset.univ.filter fun v ↦ (v, i) ∈ S

@[simp, grind =]
lemma mem_colFinset [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) (v : V) :
    v ∈ colFinset S i ↔ (v, i) ∈ S := by simp [colFinset]

/-- The number of vertices of `S` in column `i` (the column type). -/
def colType [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) : ℕ :=
  (colFinset S i).card

lemma colType_def [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) :
    colType S i = (colFinset S i).card := rfl

lemma colType_le_card [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) :
    colType S i ≤ Fintype.card V := (colFinset S i).card_le_univ

@[simp] lemma colType_eq_zero_iff [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (i : Fin n) :
    colType S i = 0 ↔ ∀ v : V, (v, i) ∉ S := by
  simp [colType, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

/-- The count $m_t$ of columns of type `t` in `S`. -/
def typeCount [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ colType S i = t).card

lemma typeCount_def [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) (t : ℕ) :
    typeCount S t = (Finset.univ.filter fun i : Fin n ↦ colType S i = t).card := rfl

/-- Sum of column types equals `S.card`. -/
theorem sum_colType_eq_card [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) :
    ∑ i : Fin n, colType S i = S.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_bij (fun v _ ↦ (v, i))
    (fun v hv ↦ Finset.mem_filter.mpr ⟨(mem_colFinset S i v).mp hv, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun ⟨v, _⟩ hvj ↦ let ⟨hmem, h⟩ := Finset.mem_filter.mp hvj
      ⟨v, (mem_colFinset S i v).mpr (h ▸ hmem), Prod.ext rfl h.symm⟩)

lemma card_filter_snd_eq_sum_colType [Fintype V] [DecidableEq V] (S : Finset (V × Fin n))
    (P : Fin n → Prop) [DecidablePred P] :
    (S.filter fun x ↦ P x.2).card = ∑ i ∈ Finset.univ.filter P, colType S i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ.filter P)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
  exact Finset.sum_congr rfl fun i hi ↦ (Finset.card_bij (fun v _ ↦ (v, i))
    (fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(mem_colFinset S i v).mp hv, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun ⟨v, _⟩ hvj ↦ let ⟨hmem, h⟩ := Finset.mem_filter.mp hvj
      ⟨v, (mem_colFinset S i v).mpr (h ▸ (Finset.mem_filter.mp hmem).1), Prod.ext rfl h.symm⟩)).symm

private lemma sum_range_typeCount [Fintype V] [DecidableEq V] (S : Finset (V × Fin n)) :
    (∑ t ∈ Finset.range (Fintype.card V + 1), typeCount S t = n) ∧
      (∑ t ∈ Finset.range (Fintype.card V + 1), t * typeCount S t = S.card) := by
  have hmem : ∀ i : Fin n, colType S i ∈ Finset.range (Fintype.card V + 1) := fun i ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (colType_le_card S i))
  refine ⟨by simpa [typeCount_def] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (f := colType S)
      (t := Finset.range (Fintype.card V + 1)) (fun i _ ↦ hmem i)).symm, ?_⟩
  rw [← sum_colType_eq_card S, ← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hmem i)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
    smul_eq_mul, mul_comm, typeCount_def]

theorem typeCount_sum_fin2 {n : ℕ} (S : Finset (Fin 2 × Fin n)) :
    typeCount S 0 + typeCount S 1 + typeCount S 2 = n := by
  have h := (sum_range_typeCount S).1
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h; omega

theorem card_eq_typeCount_fin2 {n : ℕ} (S : Finset (Fin 2 × Fin n)) :
    typeCount S 1 + 2 * typeCount S 2 = S.card := by
  have h := (sum_range_typeCount S).2
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero] at h; omega

/-- Column balance identity for `Fin 2 × Fin n`: $m_0 + |S| = n + m_2$. -/
theorem balance_fin2 {n : ℕ} (S : Finset (Fin 2 × Fin n)) :
    typeCount S 0 + S.card = n + typeCount S 2 := by
  have := typeCount_sum_fin2 S; have := card_eq_typeCount_fin2 S; omega

theorem typeCount_sum_fin3 {n : ℕ} (S : Finset (Fin 3 × Fin n)) :
    typeCount S 0 + typeCount S 1 + typeCount S 2 + typeCount S 3 = n := by
  have h := (sum_range_typeCount S).1
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h; omega

theorem card_eq_typeCount_fin3 {n : ℕ} (S : Finset (Fin 3 × Fin n)) :
    typeCount S 1 + 2 * typeCount S 2 + 3 * typeCount S 3 = S.card := by
  have h := (sum_range_typeCount S).2
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero] at h; omega

/-- Column balance identity for `Fin 3 × Fin n`: $m_0 + |S| = n + m_2 + 2 m_3$. -/
theorem balance_fin3 {n : ℕ} (S : Finset (Fin 3 × Fin n)) :
    typeCount S 0 + S.card = n + typeCount S 2 + 2 * typeCount S 3 := by
  have := typeCount_sum_fin3 S; have := card_eq_typeCount_fin3 S; omega

private def induceCongrIso {α : Type*} {G : SimpleGraph α} {s t : Set α} (h : s = t) :
    G.induce s ≃g G.induce t := h ▸ Iso.refl

private def pathInduceComplIntervalIso (G : SimpleGraph V) {k a l : ℕ}
    (hl : 1 ≤ l) (hal : a + l ≤ k) :
    (G □ pathGraph k).induce {x : V × Fin k | ¬ (a ≤ x.2.val ∧ x.2.val < a + l)} ≃g
      (G □ pathGraph a) ⊕g (G □ pathGraph (k - (a + l))) where
  toFun x :=
    if hlt : x.1.2.val < a then .inl (x.1.1, ⟨x.1.2.val, hlt⟩)
    else .inr (x.1.1, ⟨x.1.2.val - (a + l),
      by have := x.1.2.isLt; have := x.2; dsimp at this; omega⟩)
  invFun
    | .inl (u, i) => ⟨(u, ⟨i.val, by omega⟩), by dsimp; omega⟩
    | .inr (u, j) => ⟨(u, ⟨a + l + j.val, by omega⟩), by dsimp; omega⟩
  left_inv := fun ⟨⟨_, c⟩, hc⟩ ↦ by
    dsimp at hc ⊢; by_cases hlt : c.val < a <;>
      [simp [hlt]; (simp only [hlt, dite_false]; ext <;> [rfl; (dsimp only; omega)])]
  right_inv := by
    rintro (⟨u, i⟩ | ⟨u, j⟩) <;> [simp [i.isLt];
      (simp only [show ¬ a + l + j.val < a by omega, dite_false, Sum.inr.injEq, Prod.mk.injEq,
        true_and]; ext; dsimp only; omega)]
  map_rel_iff' := by
    rintro ⟨⟨u₁, c₁⟩, hc₁⟩ ⟨⟨u₂, c₂⟩, hc₂⟩; dsimp at hc₁ hc₂
    by_cases h1 : c₁.val < a <;> by_cases h2 : c₂.val < a
    · simp only [Equiv.coe_fn_mk, h1, h2, dite_true, sum_adj_inl, boxProd_adj, pathGraph_adj,
        comap_adj, Function.Embedding.coe_subtype, Fin.ext_iff]
    · simp only [Equiv.coe_fn_mk, h1, h2, dite_true, dite_false, sum_adj, false_iff,
        comap_adj, Function.Embedding.coe_subtype, boxProd_adj, pathGraph_adj, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, h1, h2, dite_true, dite_false, sum_adj, false_iff,
        comap_adj, Function.Embedding.coe_subtype, boxProd_adj, pathGraph_adj, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, h1, h2, dite_false, sum_adj_inr, boxProd_adj, pathGraph_adj,
        comap_adj, Function.Embedding.coe_subtype, Fin.ext_iff]
      exact or_congr ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩, fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩⟩
        (and_congr_left fun _ ↦ by omega)

private lemma path_trim_interval_aux [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k a l : ℕ}
    (hl : 1 ≤ l) (hal : a + l ≤ k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ pathGraph k) (S : Set (V × Fin k)))
    (ha0 : 0 < a → colType S ⟨a, by omega⟩ = 0)
    (hal0 : a + l < k → colType S ⟨a + l - 1, by omega⟩ = 0) :
    secureDominationNumber (G □ pathGraph a) +
      secureDominationNumber (G □ pathGraph (k - (a + l))) +
      ∑ j : Fin l, colType S ⟨a + j.val, by omega⟩ ≤ S.card := by
  let U : Finset (V × Fin k) := Finset.univ.filter fun x ↦ a ≤ x.2.val ∧ x.2.val < a + l
  have hU : ∀ x ∈ U, ∀ y ∉ U, (G □ pathGraph k).Adj x y → x ∉ S := by
    intro x hx y hy hadj; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨hp, _⟩
    · exact absurd (heq ▸ hx) hy
    · rw [pathGraph_adj] at hp; by_cases hy_lt : y.2.val < a
      · have h0 := ha0 (by omega); rw [← (Fin.ext (by dsimp; omega) : x.2 = ⟨a, by omega⟩)] at h0
        exact (colType_eq_zero_iff S x.2).mp h0 x.1
      · have h0 := hal0 (lt_of_le_of_lt (by omega) y.2.isLt)
        rw [← (Fin.ext (by dsimp; omega) : x.2 = ⟨a + l - 1, by omega⟩)] at h0
        exact (colType_eq_zero_iff S x.2).mp h0 x.1
  have htrim := secureDominationNumber_induce_compl_add_card_le (U := U) hS hU
  rw [Iso.secureDominationNumber_eq ((induceCongrIso (by ext x; simp [U])).trans
    (pathInduceComplIntervalIso G hl hal)), secureDominationNumber_sum] at htrim
  have hcard : (U ∩ S).card = ∑ j : Fin l, colType S ⟨a + j.val, by omega⟩ := by
    rw [show U ∩ S = S.filter (fun x ↦ a ≤ x.2.val ∧ x.2.val < a + l) by ext x; simp [U, and_comm],
      card_filter_snd_eq_sum_colType S (fun c ↦ a ≤ c.val ∧ c.val < a + l)]
    exact (Finset.sum_bij (fun (j : Fin l) _ ↦ (⟨a + j.val, by omega⟩ : Fin k))
      (fun j _ ↦ by simp [j.isLt])
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
      (fun i hi ↦ ⟨⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)).symm
  rwa [hcard] at htrim

theorem path_trim_block [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k a l : ℕ}
    (hl : 1 ≤ l) (hal : a + l ≤ k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ pathGraph k) (S : Set (V × Fin k)))
    (ha0 : colType S ⟨a, by omega⟩ = 0) (hal0 : colType S ⟨a + l - 1, by omega⟩ = 0) :
    secureDominationNumber (G □ pathGraph a) +
      secureDominationNumber (G □ pathGraph (k - (a + l))) +
      ∑ j : Fin l, colType S ⟨a + j.val, by omega⟩ ≤ S.card :=
  path_trim_interval_aux hl hal hS (fun _ ↦ ha0) (fun _ ↦ hal0)

theorem path_trim_prefix [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ pathGraph k) (S : Set (V × Fin k)))
    (hl0 : colType S ⟨l - 1, by omega⟩ = 0) :
    secureDominationNumber (G □ pathGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨j.val, by omega⟩ ≤ S.card := by
  have h := path_trim_interval_aux (a := 0) hl (by omega) hS (by intro h0; omega)
    (fun _ ↦ by simpa using hl0)
  have : IsEmpty (V × Fin 0) := ⟨fun x ↦ x.2.elim0⟩
  simp only [secureDominationNumber_of_isEmpty, zero_add] at h
  exact le_trans (le_of_eq (congrArg₂ (· + ·) (by rw [zero_add])
    (Finset.sum_congr rfl fun j _ ↦ congrArg (colType S) (Fin.ext (by simp))))) h

theorem path_trim_suffix [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l ≤ k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ pathGraph k) (S : Set (V × Fin k)))
    (hl0 : colType S ⟨k - l, by omega⟩ = 0) :
    secureDominationNumber (G □ pathGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨k - l + j.val, by omega⟩ ≤ S.card := by
  have h := path_trim_interval_aux (a := k - l) hl (by omega) hS (fun _ ↦ hl0) (by intro _; omega)
  rw [show k - (k - l + l) = 0 by omega] at h
  have : IsEmpty (V × Fin 0) := ⟨fun x ↦ x.2.elim0⟩
  simpa only [secureDominationNumber_of_isEmpty, add_zero] using h

theorem path_split_empty_col [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k m : ℕ}
    (hm : m < k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ pathGraph k) (S : Set (V × Fin k)))
    (hm0 : colType S ⟨m, hm⟩ = 0) :
    secureDominationNumber (G □ pathGraph m) +
      secureDominationNumber (G □ pathGraph (k - 1 - m)) ≤ S.card := by
  have h := path_trim_block (a := m) (l := 1) (by omega) (by omega) hS hm0 (by simpa using hm0)
  have hsum : (∑ j : Fin 1, colType S ⟨m + j.val, by omega⟩) = 0 := by
    rw [Fin.sum_univ_one]; simpa using hm0
  rwa [hsum, add_zero, show k - (m + 1) = k - 1 - m by omega] at h

private def cycleInduceComplPrefixIso (G : SimpleGraph V) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (G □ cycleGraph k).induce {x : V × Fin k | ¬ x.2.val < l} ≃g G □ pathGraph (k - l) where
  toFun x := (x.1.1, ⟨x.1.2.val - l, by have := x.1.2.isLt; have := x.2; dsimp at this; omega⟩)
  invFun y := ⟨(y.1, ⟨y.2.val + l, by omega⟩), by dsimp; omega⟩
  left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦ by dsimp at hc ⊢; ext <;> [rfl; (dsimp only; omega)]
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> [rfl; (dsimp only; omega)]
  map_rel_iff' := by
    rintro ⟨⟨u₁, c₁⟩, hc₁⟩ ⟨⟨u₂, c₂⟩, hc₂⟩; dsimp at hc₁ hc₂; have := c₁.isLt; have := c₂.isLt
    simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, comap_adj,
      Function.Embedding.coe_subtype, Fin.ext_iff]
    refine or_congr ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩, fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩⟩
      (and_congr_left fun _ ↦ ?_)
    match k with
    | 0 => exact c₁.elim0
    | 1 => omega
    | m + 2 =>
      rw [cycleGraph_adj', fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]
      omega

theorem cycle_trim_block [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k l : ℕ}
    (hk : 0 < k) (hl : 1 ≤ l) (hlk : l ≤ k) (s : ℕ) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ cycleGraph k) (S : Set (V × Fin k)))
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ hk⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ hk⟩ = 0) :
    secureDominationNumber (G □ pathGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩ ≤ S.card := by
  let rot := boxProdCongr (Iso.refl : G ≃g G) (cycleRotIso k s).symm
  let S' : Finset (V × Fin k) := S.map rot.toEquiv.toEmbedding
  have hS' : IsSecureDominatingSet (G □ cycleGraph k) (S' : Set (V × Fin k)) := by
    simpa [S', Finset.coe_map] using
      (Iso.isSecureDominatingSet_image_iff rot (S : Set (V × Fin k))).mpr hS
  have hrot_symm : ∀ (v : V) (j : Fin k),
      rot.symm (v, j) = (v, ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩) := fun v j ↦ by
    ext <;> [rfl; (change (cycleRotIso k s j).val = _; rw [cycleRotIso_val hk s j, add_comm])]
  have hcolS' : ∀ j : Fin k, colType S' j = colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩ := by
    intro j; rw [colType_def, colType_def]; congr 1; ext v
    simp only [mem_colFinset, S', Finset.mem_map]
    refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_, fun hv ↦ ⟨rot.symm (v, j), by rwa [hrot_symm], by simp⟩⟩
    have hx' : x = rot.symm (v, j) := rot.toEquiv.eq_symm_apply.mpr hx
    rwa [← hrot_symm, ← hx']
  let U : Finset (V × Fin k) := Finset.univ.filter fun x ↦ x.2.val < l
  have hU : ∀ x ∈ U, ∀ y ∉ U, (G □ cycleGraph k).Adj x y → x ∉ S' := by
    intro x hx y hy hadj; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨hc, _⟩
    · exact absurd (heq ▸ hx) hy
    · have hk2 : 2 ≤ k := by have := y.2.isLt; omega
      rw [cycleGraph_adj', fin_sub_val_eq_one_iff hk2, fin_sub_val_eq_one_iff hk2] at hc
      have := x.2.isLt; have := y.2.isLt
      by_cases hx0 : x.2.val = 0
      · have h0 : colType S' ⟨0, hk⟩ = 0 := by rw [hcolS', add_zero]; exact hs0
        rw [← (Fin.ext hx0 : x.2 = ⟨0, hk⟩)] at h0; exact (colType_eq_zero_iff S' x.2).mp h0 x.1
      · have h0 : colType S' ⟨l - 1, by omega⟩ = 0 := by
          rw [hcolS']; simpa [show s + (l - 1) = s + l - 1 by omega] using hsl0
        rw [← (Fin.ext (by dsimp; omega) : x.2 = ⟨l - 1, by omega⟩)] at h0
        exact (colType_eq_zero_iff S' x.2).mp h0 x.1
  have htrim := secureDominationNumber_induce_compl_add_card_le (U := U) hS' hU
  rw [Iso.secureDominationNumber_eq ((induceCongrIso (by ext x; simp [U])).trans
    (cycleInduceComplPrefixIso G hl hlk)), Finset.card_map] at htrim
  have hcard : (U ∩ S').card = ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩ := by
    rw [show U ∩ S' = S'.filter (fun x ↦ x.2.val < l) by ext x; simp [U, and_comm],
      card_filter_snd_eq_sum_colType S' (fun c ↦ c.val < l)]
    exact (Finset.sum_bij (fun (j : Fin l) _ ↦ (⟨j.val, by omega⟩ : Fin k))
      (fun j _ ↦ by simp [j.isLt]) (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ (hcolS' ⟨j.val, by omega⟩).symm)).symm
  rwa [hcard] at htrim

theorem cycle_smooth_block [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k l : ℕ}
    (hk : 0 < k) (hl : 1 ≤ l) (hlk : l ≤ k) (s : ℕ) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ cycleGraph k) (S : Set (V × Fin k)))
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ hk⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ hk⟩ = 0) :
    secureDominationNumber (G □ cycleGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩ ≤ S.card := by
  have := cycle_trim_block hk hl hlk s hS hs0 hsl0
  have := secureDominationNumber_boxProd_cycleGraph_le_pathGraph G (k - l); omega

theorem cycle_smooth_single [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ cycleGraph k) (S : Set (V × Fin k)))
    (i : Fin k) (hi0 : colType S i = 0) :
    secureDominationNumber (G □ cycleGraph (k - 1)) ≤ S.card := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi_eq : (⟨i.val % k, Nat.mod_lt _ hk⟩ : Fin k) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h := cycle_smooth_block hk (l := 1) le_rfl hk i.val hS
    (by rwa [hi_eq]) (by simpa [hi_eq] using hi0)
  have hsum : (∑ j : Fin 1, colType S ⟨(i.val + j.val) % k, Nat.mod_lt _ hk⟩) = 0 := by
    rw [Fin.sum_univ_one]; simpa [hi_eq] using hi0
  omega

end ColumnCountingAndBlocks

end Papers.arxiv_2103_01406
