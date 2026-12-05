module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.DPColoring
public import PaperLib.Probability.Concentration.NegativeCorrelation

/-!
# Core Definitions and Preliminaries for Packing List-Colourings

This module defines proper list-packings, the list packing number `χ_ℓ⋆(G)`, proper
correspondence (DP) packings, and the correspondence packing number `χ_c⋆(G)` on canonical
`SimpleGraph` and `SimpleGraph.DPCover` carriers, together with the basic comparison inequalities
and two preliminary lemmas from Section 1.5 (`listpack.tex`):
- Lemma `le:distinctrepr` (Frobenius–König criterion for a `1`-transversal / nonzero permanent);
- Lemma `lem:negcorr` (negative correlation of mutually exclusive `{0,1}`-valued random variables
  and their complements).
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph Finset MeasureTheory ProbabilityTheory

section ListPackingDefs

variable {V W : Type*}

/-- A family `c : Fin k → V → ℕ` is a proper `L`-packing of `G` of size `k` if each `c i` is a
proper `L`-colouring of `G` and the colourings are pairwise disjoint at every vertex. -/
def IsProperListPacking (G : SimpleGraph V) (L : V → Finset ℕ) (k : ℕ)
    (c : Fin k → V → ℕ) : Prop :=
  (∀ i : Fin k, G.IsListColoring L (c i)) ∧ ∀ v : V, Function.Injective (fun i ↦ c i v)

theorem isProperListPacking_def (G : SimpleGraph V) (L : V → Finset ℕ) (k : ℕ)
    (c : Fin k → V → ℕ) :
    IsProperListPacking G L k c =
      ((∀ i : Fin k, G.IsListColoring L (c i)) ∧
        ∀ v : V, Function.Injective (fun i ↦ c i v)) := by
  rfl

@[simp]
theorem isProperListPacking_iff {G : SimpleGraph V} {L : V → Finset ℕ} {k : ℕ}
    {c : Fin k → V → ℕ} :
    IsProperListPacking G L k c ↔
      (∀ i : Fin k, G.IsListColoring L (c i)) ∧
        ∀ v : V, Function.Injective (fun i ↦ c i v) := by
  rfl

/-- `G` admits a proper `L`-packing of size `k`. -/
def HasProperListPacking (G : SimpleGraph V) (L : V → Finset ℕ) (k : ℕ) : Prop :=
  ∃ c : Fin k → V → ℕ, IsProperListPacking G L k c

theorem hasProperListPacking_def (G : SimpleGraph V) (L : V → Finset ℕ) (k : ℕ) :
    HasProperListPacking G L k = ∃ c : Fin k → V → ℕ, IsProperListPacking G L k c := by
  rfl

@[simp]
theorem hasProperListPacking_iff {G : SimpleGraph V} {L : V → Finset ℕ} {k : ℕ} :
    HasProperListPacking G L k ↔ ∃ c : Fin k → V → ℕ, IsProperListPacking G L k c := by
  rfl

/-- `G` is `k`-list-packable if every `k`-list-assignment `L` admits a proper `L`-packing of
size `k`. -/
def IsListPackable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = k) → HasProperListPacking G L k

theorem isListPackable_def (G : SimpleGraph V) (k : ℕ) :
    IsListPackable G k =
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = k) → HasProperListPacking G L k := by
  rfl

@[simp]
theorem isListPackable_iff {G : SimpleGraph V} {k : ℕ} :
    IsListPackable G k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = k) → HasProperListPacking G L k := by
  rfl

/-- The list (chromatic) packing number `χ_ℓ⋆(G)`: the least positive integer `k` such that `G`
admits a proper `L`-packing of size `k` for every `k`-list-assignment `L`. -/
noncomputable def listPackingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsListPackable G k}

theorem listPackingNumber_def (G : SimpleGraph V) :
    listPackingNumber G = sInf {k : ℕ | 0 < k ∧ IsListPackable G k} := by
  rfl

theorem listPackingNumber_le_of_isListPackable {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (h : IsListPackable G k) : listPackingNumber G ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

theorem IsProperListPacking.mono_graph {G H : SimpleGraph V} (hHG : H ≤ G)
    {L : V → Finset ℕ} {k : ℕ} {c : Fin k → V → ℕ} (hc : IsProperListPacking G L k c) :
    IsProperListPacking H L k c :=
  ⟨fun i ↦ ⟨(hc.1 i).1, fun _ _ huv ↦ (hc.1 i).2 (hHG huv)⟩, hc.2⟩

theorem HasProperListPacking.mono_graph {G H : SimpleGraph V} (hHG : H ≤ G)
    {L : V → Finset ℕ} {k : ℕ} (h : HasProperListPacking G L k) :
    HasProperListPacking H L k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono_graph hHG⟩

theorem IsListPackable.mono_graph {G H : SimpleGraph V} (hHG : H ≤ G) {k : ℕ}
    (h : IsListPackable G k) : IsListPackable H k :=
  fun L hL ↦ (h L hL).mono_graph hHG

theorem isListPackable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    IsListPackable G k ↔ IsListPackable H k := by
  constructor
  · intro hG L hL
    obtain ⟨c, hc⟩ := hG (fun v ↦ L (e v)) (fun v ↦ hL (e v))
    refine ⟨fun i w ↦ c i (e.symm w), fun i ↦ ⟨fun w ↦ ?_, fun u v huv ↦ ?_⟩, fun w i j hij ↦ ?_⟩
    · simpa using (hc.1 i).1 (e.symm w)
    · exact (hc.1 i).2 ((e.symm.map_rel_iff).mpr huv)
    · exact hc.2 (e.symm w) hij
  · intro hH L hL
    obtain ⟨c, hc⟩ := hH (fun w ↦ L (e.symm w)) (fun w ↦ hL (e.symm w))
    refine ⟨fun i v ↦ c i (e v), fun i ↦ ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun v i j hij ↦ ?_⟩
    · simpa using (hc.1 i).1 (e v)
    · exact (hc.1 i).2 ((e.map_rel_iff).mpr huv)
    · exact hc.2 (e v) hij

theorem listPackingNumber_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    listPackingNumber G = listPackingNumber H := by
  simp only [listPackingNumber_def, isListPackable_iso_iff e]

theorem isChoosable_of_isListPackable {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (h : IsListPackable G k) : G.IsChoosable k := by
  rw [SimpleGraph.isChoosable_iff]
  intro L hL
  have hex : ∀ v : V, ∃ s : Finset ℕ, s ⊆ L v ∧ s.card = k :=
    fun v ↦ Finset.exists_subset_card_eq (hL v)
  choose L' hL'sub hL'card using hex
  obtain ⟨c, hc⟩ := h L' hL'card
  refine ⟨c ⟨0, hk⟩, fun v ↦ hL'sub v ((hc.1 ⟨0, hk⟩).1 v), (hc.1 ⟨0, hk⟩).2⟩

theorem listChromaticNumber_le_listPackingNumber_of_exists {G : SimpleGraph V}
    (hex : ∃ k : ℕ, 0 < k ∧ IsListPackable G k) :
    G.listChromaticNumber ≤ listPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsListPackable G k} : Set ℕ).Nonempty := hex
  have hmem : listPackingNumber G ∈ {k : ℕ | 0 < k ∧ IsListPackable G k} := Nat.sInf_mem hne
  rw [SimpleGraph.listChromaticNumber_def]
  exact Nat.sInf_le (isChoosable_of_isListPackable hmem.1 hmem.2)

theorem listPackingNumber_pos_of_exists {G : SimpleGraph V}
    (hex : ∃ k : ℕ, 0 < k ∧ IsListPackable G k) : 0 < listPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsListPackable G k} : Set ℕ).Nonempty := hex
  exact (Nat.sInf_mem hne).1

theorem isListPackable_listPackingNumber_of_exists {G : SimpleGraph V}
    (hex : ∃ k : ℕ, 0 < k ∧ IsListPackable G k) :
    IsListPackable G (listPackingNumber G) := by
  have hne : ({k : ℕ | 0 < k ∧ IsListPackable G k} : Set ℕ).Nonempty := hex
  exact (Nat.sInf_mem hne).2

theorem listPackingNumber_mono_graph_of_exists {G H : SimpleGraph V} (hHG : H ≤ G)
    (hex : ∃ k : ℕ, 0 < k ∧ IsListPackable G k) :
    listPackingNumber H ≤ listPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsListPackable G k} : Set ℕ).Nonempty := hex
  have hmem := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨hmem.1, hmem.2.mono_graph hHG⟩

end ListPackingDefs

section DPPackingDefs

variable {V W : Type*}

/-- A `k`-fold correspondence packing (IT packing) of a `k`-fold `DPCover` `C` is a family of `k`
pairwise-disjoint independent transversals `c : Fin k → V → Fin k`. -/
def IsProperDPPacking {G : SimpleGraph V} {k : ℕ} (C : G.DPCover (fun _ ↦ k))
    (c : Fin k → V → Fin k) : Prop :=
  (∀ i : Fin k, ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c i u⟩ ⟨v, c i v⟩) ∧
    ∀ v : V, Function.Injective (fun i ↦ c i v)

theorem isProperDPPacking_def {G : SimpleGraph V} {k : ℕ} (C : G.DPCover (fun _ ↦ k))
    (c : Fin k → V → Fin k) :
    IsProperDPPacking C c =
      ((∀ i : Fin k, ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c i u⟩ ⟨v, c i v⟩) ∧
        ∀ v : V, Function.Injective (fun i ↦ c i v)) := by
  rfl

@[simp]
theorem isProperDPPacking_iff {G : SimpleGraph V} {k : ℕ} {C : G.DPCover (fun _ ↦ k)}
    {c : Fin k → V → Fin k} :
    IsProperDPPacking C c ↔
      (∀ i : Fin k, ∀ ⦃u v : V⦄, G.Adj u v → ¬ C.graph.Adj ⟨u, c i u⟩ ⟨v, c i v⟩) ∧
        ∀ v : V, Function.Injective (fun i ↦ c i v) := by
  rfl

/-- `C` admits a `k`-fold correspondence packing. -/
def HasProperDPPacking {G : SimpleGraph V} {k : ℕ} (C : G.DPCover (fun _ ↦ k)) : Prop :=
  ∃ c : Fin k → V → Fin k, IsProperDPPacking C c

theorem hasProperDPPacking_def {G : SimpleGraph V} {k : ℕ} (C : G.DPCover (fun _ ↦ k)) :
    HasProperDPPacking C = ∃ c : Fin k → V → Fin k, IsProperDPPacking C c := by
  rfl

@[simp]
theorem hasProperDPPacking_iff {G : SimpleGraph V} {k : ℕ} {C : G.DPCover (fun _ ↦ k)} :
    HasProperDPPacking C ↔ ∃ c : Fin k → V → Fin k, IsProperDPPacking C c := by
  rfl

/-- `G` is `k`-correspondence-packable if every `k`-fold `DPCover` of `G` admits a `k`-fold
correspondence packing. -/
def IsDPPackable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : G.DPCover (fun _ ↦ k), HasProperDPPacking C

theorem isDPPackable_def (G : SimpleGraph V) (k : ℕ) :
    IsDPPackable G k = ∀ C : G.DPCover (fun _ ↦ k), HasProperDPPacking C := by
  rfl

@[simp]
theorem isDPPackable_iff {G : SimpleGraph V} {k : ℕ} :
    IsDPPackable G k ↔ ∀ C : G.DPCover (fun _ ↦ k), HasProperDPPacking C := by
  rfl

/-- The correspondence (chromatic) packing number `χ_c⋆(G)`: the least positive integer `k` such
that every `k`-fold correspondence-cover of `G` admits a `k`-fold correspondence packing. -/
noncomputable def dpPackingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsDPPackable G k}

theorem dpPackingNumber_def (G : SimpleGraph V) :
    dpPackingNumber G = sInf {k : ℕ | 0 < k ∧ IsDPPackable G k} := by
  rfl

theorem dpPackingNumber_le_of_isDPPackable {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (h : IsDPPackable G k) : dpPackingNumber G ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

/-- The list-cover `H_ℓ(G, L)` associated to a `k`-list-assignment `L`, as a `DPCover`. -/
noncomputable def listCoverOfListAssignment (G : SimpleGraph V) (L : V → Finset ℕ) (k : ℕ)
    (hL : ∀ v : V, (L v).card = k) : G.DPCover (fun _ ↦ k) :=
  let e : ∀ v : V, Fin k ≃ L v := fun v ↦
    (Equiv.cast (congrArg Fin (hL v))).symm.trans (L v).equivFin.symm
  { graph :=
      { Adj := fun p q ↦ G.Adj p.1 q.1 ∧ (e p.1 p.2 : ℕ) = (e q.1 q.2 : ℕ)
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun p ⟨h1, _⟩ ↦ G.loopless.irrefl p.1 h1⟩ }
    not_adj_same_fiber := fun v _ _ ⟨h1, _⟩ ↦ G.loopless.irrefl v h1
    not_adj_of_not_adj := fun _ _ hnot ⟨h1, _⟩ ↦ hnot h1
    adj_unique_right := fun _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
      (e _).injective (Subtype.ext (h1.symm.trans h2)) }

theorem isListPackable_of_isDPPackable {G : SimpleGraph V} {k : ℕ}
    (h : IsDPPackable G k) : IsListPackable G k := by
  intro L hL
  let e : ∀ v : V, Fin k ≃ L v := fun v ↦
    (Equiv.cast (congrArg Fin (hL v))).symm.trans (L v).equivFin.symm
  let C : G.DPCover (fun _ ↦ k) :=
    { graph :=
        { Adj := fun p q ↦ G.Adj p.1 q.1 ∧ (e p.1 p.2 : ℕ) = (e q.1 q.2 : ℕ)
          symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun p ⟨h1, _⟩ ↦ G.loopless.irrefl p.1 h1⟩ }
      not_adj_same_fiber := fun v _ _ ⟨h1, _⟩ ↦ G.loopless.irrefl v h1
      not_adj_of_not_adj := fun _ _ hnot ⟨h1, _⟩ ↦ hnot h1
      adj_unique_right := fun _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
        (e _).injective (Subtype.ext (h1.symm.trans h2)) }
  obtain ⟨c, hc_ind, hc_inj⟩ := h C
  refine ⟨fun i v ↦ (e v (c i v) : ℕ), fun i ↦ ⟨fun v ↦ (e v (c i v)).2, fun u v huv heq ↦ ?_⟩,
    fun v i j hij ↦ ?_⟩
  · exact hc_ind i huv ⟨huv, heq⟩
  · exact hc_inj v ((e v).injective (Subtype.ext hij))

theorem listPackingNumber_le_dpPackingNumber_of_exists {G : SimpleGraph V}
    (hex : ∃ k : ℕ, 0 < k ∧ IsDPPackable G k) :
    listPackingNumber G ≤ dpPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsDPPackable G k} : Set ℕ).Nonempty := hex
  have hmem := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨hmem.1, isListPackable_of_isDPPackable hmem.2⟩

theorem isDPColorable_of_isDPPackable {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (h : IsDPPackable G k) : G.IsDPColorable (fun _ ↦ k) := by
  rw [SimpleGraph.isDPColorable_iff]
  intro C
  obtain ⟨c, hc_ind, _⟩ := h C
  exact ⟨c ⟨0, hk⟩, hc_ind ⟨0, hk⟩⟩

theorem dpChromaticNumber_le_dpPackingNumber_of_exists {G : SimpleGraph V}
    (hex : ∃ k : ℕ, 0 < k ∧ IsDPPackable G k) :
    G.dpChromaticNumber ≤ dpPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsDPPackable G k} : Set ℕ).Nonempty := hex
  have hmem := Nat.sInf_mem hne
  rw [SimpleGraph.dpChromaticNumber_def]
  exact Nat.sInf_le (isDPColorable_of_isDPPackable hmem.1 hmem.2)

theorem IsDPPackable.mono_graph {G H : SimpleGraph V} (hHG : H ≤ G) {k : ℕ}
    (h : IsDPPackable G k) : IsDPPackable H k := by
  intro C
  let C' : G.DPCover (fun _ ↦ k) :=
    { graph := C.graph
      not_adj_same_fiber := C.not_adj_same_fiber
      not_adj_of_not_adj := fun i j hnot ↦ C.not_adj_of_not_adj i j (fun hH ↦ hnot (hHG hH))
      adj_unique_right := fun {u v} _ i j₁ j₂ h₁ h₂ ↦ by
        by_cases hH : H.Adj u v
        · exact C.adj_unique_right hH i j₁ j₂ h₁ h₂
        · exact False.elim (C.not_adj_of_not_adj i j₁ hH h₁) }
  obtain ⟨c, hc_ind, hc_inj⟩ := h C'
  exact ⟨c, fun i u v huv ↦ hc_ind i (hHG huv), hc_inj⟩

theorem isDPPackable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    IsDPPackable G k ↔ IsDPPackable H k := by
  constructor
  · intro hG C
    obtain ⟨c, hc_ind, hc_inj⟩ := hG (C.comapIso e)
    refine ⟨fun i w ↦ c i (e.symm w), fun i u v huv h_adj ↦ ?_, fun w i j hij ↦ hc_inj _ hij⟩
    have h_adj' :
        (C.comapIso e).graph.Adj ⟨e.symm u, c i (e.symm u)⟩ ⟨e.symm v, c i (e.symm v)⟩ := by
      simpa [DPCover.comapIso_graph_adj] using h_adj
    exact hc_ind i ((e.symm.map_rel_iff).mpr huv) h_adj'
  · intro hH C
    obtain ⟨c, hc_ind, hc_inj⟩ := hH (C.comapIso e.symm)
    refine ⟨fun i v ↦ c i (e v), fun i u v huv h_adj ↦ ?_, fun v i j hij ↦ hc_inj _ hij⟩
    have h_adj' :
        (C.comapIso e.symm).graph.Adj ⟨e u, c i (e u)⟩ ⟨e v, c i (e v)⟩ := by
      simpa [DPCover.comapIso_graph_adj] using h_adj
    exact hc_ind i ((e.map_rel_iff).mpr huv) h_adj'

theorem dpPackingNumber_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    dpPackingNumber G = dpPackingNumber H := by
  simp only [dpPackingNumber_def, isDPPackable_iso_iff e]

theorem dpPackingNumber_mono_graph_of_exists {G H : SimpleGraph V} (hHG : H ≤ G)
    (hex : ∃ k : ℕ, 0 < k ∧ IsDPPackable G k) :
    dpPackingNumber H ≤ dpPackingNumber G := by
  have hne : ({k : ℕ | 0 < k ∧ IsDPPackable G k} : Set ℕ).Nonempty := hex
  have hmem := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨hmem.1, hmem.2.mono_graph hHG⟩

end DPPackingDefs

section TransversalsAndFrobeniusKonig

variable {ι R : Type*}

/-- A square matrix `A : Matrix ι ι R` has a `1`-transversal if there is a permutation `σ` of `ι`
with `A i (σ i) = 1` for all `i`. -/
def HasOneTransversal [One R] (A : Matrix ι ι R) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 1

theorem hasOneTransversal_def [One R] (A : Matrix ι ι R) :
    HasOneTransversal A = ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 1 := by
  rfl

@[simp]
theorem hasOneTransversal_iff [One R] {A : Matrix ι ι R} :
    HasOneTransversal A ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 1 := by
  rfl

/-- A square matrix `A : Matrix ι ι R` has a `0`-transversal if there is a permutation `σ` of `ι`
with `A i (σ i) = 0` for all `i`. -/
def HasZeroTransversal [Zero R] (A : Matrix ι ι R) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 0

theorem hasZeroTransversal_def [Zero R] (A : Matrix ι ι R) :
    HasZeroTransversal A = ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 0 := by
  rfl

@[simp]
theorem hasZeroTransversal_iff [Zero R] {A : Matrix ι ι R} :
    HasZeroTransversal A ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) = 0 := by
  rfl

/-- For a binary matrix over `ℕ`, having a `1`-transversal is equivalent to having nonzero
permanent (`listpack.tex:243`). -/
theorem hasOneTransversal_iff_permanent_ne_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℕ} (hbin : ∀ i j, A i j = 0 ∨ A i j = 1) :
    HasOneTransversal A ↔ A.permanent ≠ 0 := by
  rw [Matrix.permanent]
  constructor
  · rintro ⟨σ, hσ⟩ hzero
    have hterm : ∏ i : ι, A (σ.symm i) i = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simpa using hσ (σ.symm i)
    have h0 : ∏ i : ι, A (σ.symm i) i = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero) σ.symm (Finset.mem_univ σ.symm)
    omega
  · intro hne
    by_contra hno
    apply hne
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnot : ¬ ∀ i : ι, A i (σ.symm i) = 1 := fun h ↦ hno ⟨σ.symm, h⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hzero : A (σ (σ.symm i)) (σ.symm i) = 0 := by
      simpa using (hbin i (σ.symm i)).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) hzero

/-- **Frobenius–König theorem** (Lemma `le:distinctrepr`, `listpack.tex:473-483`):
a `k × k` binary matrix `A` has no `1`-transversal if and only if there exist row and column
subsets `S, T` with `#S + #T > Fintype.card ι` such that `A` vanishes on `S × T`. -/
theorem not_hasOneTransversal_iff_exists_zero_submatrix [Fintype ι]
    {A : Matrix ι ι ℕ} (hbin : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ¬ HasOneTransversal A ↔
      ∃ (S T : Finset ι), Fintype.card ι < S.card + T.card ∧
        ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := by
  classical
  let R : ι → Finset ι := fun j ↦ Finset.univ.filter fun i ↦ A i j = 1
  have hSDR : HasOneTransversal A ↔ ∃ f : ι → ι, Function.Injective f ∧ ∀ j, f j ∈ R j := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ.symm, σ.symm.injective, fun j ↦ ?_⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hσ (σ.symm j)
    · rintro ⟨f, hfinj, hfR⟩
      let σ : Equiv.Perm ι := (Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)).symm
      refine ⟨σ, fun i ↦ ?_⟩
      have hmem := hfR (σ i)
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hfs : f (σ i) = i := (Equiv.ofBijective f _).apply_symm_apply i
      rwa [hfs] at hmem
  rw [hSDR, ← Finset.all_card_le_biUnion_card_iff_existsInjective']
  push Not
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨Finset.univ \ T.biUnion R, T, ?_, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hle : (T.biUnion R).card ≤ Fintype.card ι := Finset.card_le_univ _
      omega
    · intro i hi j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists,
        not_and] at hi
      have hne1 : A i j ≠ 1 := by
        intro h1
        exact hi j hj (by simp [R, h1])
      exact (hbin i j).resolve_right hne1
  · rintro ⟨S, T, hcard, hzero⟩
    refine ⟨T, ?_⟩
    have hsub : T.biUnion R ⊆ Finset.univ \ S := by
      intro i hi
      simp only [Finset.mem_biUnion] at hi
      obtain ⟨j, hj, hij⟩ := hi
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hiS
      have h0 := hzero i hiS j hj
      omega
    have hle : (T.biUnion R).card ≤ Fintype.card ι - S.card := by
      calc (T.biUnion R).card ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
        _ = Fintype.card ι - S.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hSle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    omega

end TransversalsAndFrobeniusKonig

section NegativeCorrelationLemma

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma one_sub_sum_le_prod_one_sub {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ p a := (hp a (Finset.mem_insert_self a s)).1
    have ha1 : p a ≤ 1 := (hp a (Finset.mem_insert_self a s)).2
    have ih' := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, p i :=
      Finset.sum_nonneg fun i hi ↦ (hp i (Finset.mem_insert_of_mem hi)).1
    calc 1 - (p a + ∑ i ∈ s, p i)
        ≤ (1 - p a) * (1 - ∑ i ∈ s, p i) := by nlinarith
      _ ≤ (1 - p a) * ∏ i ∈ s, (1 - p i) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)

/-- **Lemma `lem:negcorr`** (`listpack.tex:507-519`):
if `X : ι → Ω → ℝ` are `{0,1}`-valued random variables such that
`P.real {ω | X i ω = 1 ∧ X j ω = 1} = 0` for all `i ≠ j`, then `X` is negatively correlated in
both `1` and `0` (`IsNegativelyCorrelatedBool`), i.e. both `X` and `1 - X` are negatively
correlated. -/
theorem isNegativelyCorrelatedBool_of_pairwise_disjoint {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, MeasurableSet {ω | X i ω = 1})
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → P.real {ω | X i ω = 1 ∧ X j ω = 1} = 0) :
    IsNegativelyCorrelatedBool P X := by
  classical
  rw [isNegativelyCorrelatedBool_iff]
  intro S b
  cases b with
  | true =>
    simp only [↓reduceIte]
    by_cases hcard : S.card ≤ 1
    · have hsub := Finset.card_le_one.mp hcard
      by_cases hS : S = ∅
      · subst hS; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hSeq : S = {a} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx ↦ hsub x hx a ha⟩
        subst hSeq; simp
    · push Not at hcard
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
      have hsub : {ω | ∀ k ∈ S, X k ω = 1} ⊆ {ω | X i ω = 1 ∧ X j ω = 1} :=
        fun ω hω ↦ ⟨hω i hi, hω j hj⟩
      have hle : P.real {ω | ∀ k ∈ S, X k ω = 1} ≤ P.real {ω | X i ω = 1 ∧ X j ω = 1} :=
        measureReal_mono hsub
      rw [hdisj hij] at hle
      exact hle.trans (Finset.prod_nonneg fun k _ ↦ measureReal_nonneg)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hunion_eq : P.real (⋃ i ∈ S, {ω | X i ω = 1}) = ∑ i ∈ S, P.real {ω | X i ω = 1} := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hms : MeasurableSet (⋃ i ∈ s, {ω | X i ω = 1}) :=
          s.measurableSet_biUnion fun i _ ↦ hmeas i
        have hinter0 : P.real ({ω | X a ω = 1} ∩ ⋃ i ∈ s, {ω | X i ω = 1}) = 0 := by
          apply le_antisymm _ measureReal_nonneg
          calc P.real ({ω | X a ω = 1} ∩ ⋃ i ∈ s, {ω | X i ω = 1})
              = P.real (⋃ i ∈ s, ({ω | X a ω = 1} ∩ {ω | X i ω = 1})) := by
                  rw [Set.inter_iUnion₂]
            _ ≤ ∑ i ∈ s, P.real ({ω | X a ω = 1} ∩ {ω | X i ω = 1}) :=
                  measureReal_biUnion_finset_le s _
            _ = 0 := Finset.sum_eq_zero fun i hi ↦ hdisj (fun h ↦ ha (h ▸ hi))
        have hadd := measureReal_union_add_inter (μ := P) (s := {ω | X a ω = 1})
          (t := ⋃ i ∈ s, {ω | X i ω = 1}) hms (measure_ne_top P _) (measure_ne_top P _)
        linarith [ih]
    have hcomp_eq : {ω | ∀ i ∈ S, X i ω = 0} = (⋃ i ∈ S, {ω | X i ω = 1})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h i hi h1; have h0 := h i hi; linarith
      · intro h i hi; exact (h01 i ω).resolve_right (h i hi)
    have hmeasU : MeasurableSet (⋃ i ∈ S, {ω | X i ω = 1}) :=
      S.measurableSet_biUnion fun i _ ↦ hmeas i
    have hprob_compl :
        P.real {ω | ∀ i ∈ S, X i ω = 0} = 1 - P.real (⋃ i ∈ S, {ω | X i ω = 1}) := by
      rw [hcomp_eq, probReal_compl_eq_one_sub hmeasU]
    have h0_eq : ∀ i : ι, P.real {ω | X i ω = 0} = 1 - P.real {ω | X i ω = 1} := by
      intro i
      have hset : {ω | X i ω = 0} = {ω | X i ω = 1}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact ⟨fun h0 h1 ↦ by linarith, fun h1 ↦ (h01 i ω).resolve_right h1⟩
      rw [hset, probReal_compl_eq_one_sub (hmeas i)]
    rw [hprob_compl, hunion_eq]
    simp_rw [h0_eq]
    exact one_sub_sum_le_prod_one_sub fun i _ ↦
      ⟨measureReal_nonneg, measureReal_le_one (μ := P)⟩

end NegativeCorrelationLemma

end Papers.arxiv_2110_05230
