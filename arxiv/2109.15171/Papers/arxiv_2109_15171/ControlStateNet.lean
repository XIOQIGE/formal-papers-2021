module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_15171.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Ring

/-!
# Petri Nets with Control-States, Euler's Lemma, and Total Cycles

This module formalizes Petri nets with control-states, path/cycle decompositions, Euler's lemma
(`lem:euler`), and short total cycles (`lem:total`) from Section 7 (`sec:PNS`, `main.tex:376-392`)
of Jérôme Leroux, *"State Complexity of Protocols With Leaders"* (`arXiv:2109.15171`).

## Main definitions

* `ControlStatePetriNet`: a `P`-Petri net with control-states `(S, T, E)`.
* `IsPath`, `IsCycle`, `IsSimpleCycle`, `IsElementaryPath`, `IsStronglyConnected`: path and cycle
  predicates via `Cslib.LTS`.
* `parikh`, `pathDisp`, `IsMulticycle`, `multicycleLength`, `multicycleParikh`, `multicycleDisp`,
  `IsTotalCycle`, `IsTotalMulticycle`: Parikh images, displacements, and multicycles.

## Main results

* `ControlStatePetriNet.IsPath.decompose_multicycle_elementary`: Parikh-preserving decomposition of
  a path into a multicycle and an elementary path.
* `ControlStatePetriNet.IsCycle.decompose_simple`: Parikh-preserving decomposition of a cycle into
  simple cycles.
* `euler_lemma` (`lem:euler`, `main.tex:382-384`): every total multicycle in a strongly connected
  Petri net with control-states has the same Parikh image as a total cycle.
* `exists_total_cycle_le` (`lem:total`, `main.tex:387-392`): every strongly connected Petri net
  with control-states admits a total cycle of length at most `|E| · |S|`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u v

/-! ### Core Definitions for Petri Nets with Control-States -/

/-- A `P`-Petri net with control-states `(S, T, E)` where `S` is a finite nonempty type of
control-states, `T` is a `P`-Petri net, and `E ⊆ S × T × S` (`main.tex:377`). -/
@[ext]
structure ControlStatePetriNet (P : Type u) (S : Type v) where
  /-- Underlying `P`-Petri net `T`. -/
  net : PetriNet P
  /-- Set of directed edges `E ⊆ S × T × S`. -/
  edges : Set (S × Transition P × S)
  /-- Every edge transition belongs to `T`. -/
  edges_subset : ∀ e ∈ edges, e.2.1 ∈ net.transitions

/-- Finiteness of the edge set `E` when the control-state type `S` is finite. -/
theorem ControlStatePetriNet.edges_finite {P : Type u} {S : Type v} [Finite S]
    (G : ControlStatePetriNet P S) :
    G.edges.Finite := by
  have hprod : ((Set.univ : Set S) ×ˢ (G.net.transitions ×ˢ (Set.univ : Set S))).Finite :=
    (Set.toFinite _).prod (G.net.finite.prod (Set.toFinite _))
  refine hprod.subset ?_
  intro e he
  exact ⟨Set.mem_univ _, G.edges_subset e he, Set.mem_univ _⟩

/-- Labeled transition system on control-states `S` induced by `G`, instantiating `Cslib.LTS`. -/
def ControlStatePetriNet.lts {P : Type u} {S : Type v} (G : ControlStatePetriNet P S) :
    Cslib.LTS S (S × Transition P × S) where
  Tr s e s' := e ∈ G.edges ∧ e.1 = s ∧ e.2.2 = s'

/-- Path from control-state `s` to `s'` in `G`, via `Cslib.LTS.MTr`. -/
def ControlStatePetriNet.IsPath {P : Type u} {S : Type v} (G : ControlStatePetriNet P S)
    (s : S) (π : List (S × Transition P × S)) (s' : S) : Prop :=
  G.lts.MTr s π s'

/-- A cycle in `G` at control-state `s` is a path from `s` to `s`. -/
def ControlStatePetriNet.IsCycle {P : Type u} {S : Type v} (G : ControlStatePetriNet P S)
    (s : S) (θ : List (S × Transition P × S)) : Prop :=
  G.IsPath s θ s

/-- A cycle `θ = e₁…e_k` is simple if the target control-states `s₁, …, s_k` are distinct. -/
def ControlStatePetriNet.IsSimpleCycle {P : Type u} {S : Type v} (G : ControlStatePetriNet P S)
    (s : S) (θ : List (S × Transition P × S)) : Prop :=
  G.IsCycle s θ ∧ (θ.map fun e ↦ e.2.2).Nodup

/-- An elementary path `π` from `s` to `s'` visits distinct control-states `s, s₁, …, s_k`. -/
def ControlStatePetriNet.IsElementaryPath {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) (s : S) (π : List (S × Transition P × S)) (s' : S) : Prop :=
  G.IsPath s π s' ∧ (s :: π.map fun e ↦ e.2.2).Nodup

/-- Strong connectivity of a Petri net with control-states. -/
def ControlStatePetriNet.IsStronglyConnected {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) : Prop :=
  ∀ s s' : S, ∃ π : List (S × Transition P × S), G.IsPath s π s'

/-- Transition label sequence `σ ∈ T*` of an edge word `π`. -/
def pathLabel {P : Type u} {S : Type v} (π : List (S × Transition P × S)) :
    List (Transition P) :=
  π.map fun e ↦ e.2.1

/-- Parikh image `#π(e)` counting occurrences of edge `e` in `π`. -/
noncomputable def parikh {P : Type u} {S : Type v}
    (π : List (S × Transition P × S)) (e : S × Transition P × S) : ℕ := by
  classical
  exact π.count e

/-- Displacement `Δ(e) = Δ(t)` of an edge `e = (s, t, s')`. -/
def edgeDisp {P : Type u} {S : Type v} (e : S × Transition P × S) : P → ℤ :=
  e.2.1.displacement

/-- Displacement `Δ(π) = ∑_{e ∈ π} Δ(e)` of an edge word `π`. -/
def pathDisp {P : Type u} {S : Type v} (π : List (S × Transition P × S)) : P → ℤ :=
  fun p ↦ (π.map fun e ↦ edgeDisp e p).sum

/-- A multicycle `Θ` is a finite sequence (list) of cycles of `G`. -/
def ControlStatePetriNet.IsMulticycle {P : Type u} {S : Type v} (G : ControlStatePetriNet P S)
    (Θ : List (List (S × Transition P × S))) : Prop :=
  ∀ θ ∈ Θ, ∃ s : S, G.IsCycle s θ

/-- Total length `|Θ| = ∑_{θ ∈ Θ} |θ|` of a multicycle `Θ`. -/
def multicycleLength {P : Type u} {S : Type v}
    (Θ : List (List (S × Transition P × S))) : ℕ :=
  (Θ.map List.length).sum

/-- Total Parikh image `#Θ = ∑_{θ ∈ Θ} #θ` of a multicycle `Θ`. -/
noncomputable def multicycleParikh {P : Type u} {S : Type v}
    (Θ : List (List (S × Transition P × S))) (e : S × Transition P × S) : ℕ :=
  (Θ.map fun θ ↦ parikh θ e).sum

/-- Total displacement `Δ(Θ) = ∑_{θ ∈ Θ} Δ(θ)` of a multicycle `Θ`. -/
def multicycleDisp {P : Type u} {S : Type v}
    (Θ : List (List (S × Transition P × S))) : P → ℤ :=
  fun p ↦ (Θ.map fun θ ↦ pathDisp θ p).sum

/-- A cycle `θ` is total if `#θ(e) > 0` for every `e ∈ E`. -/
def ControlStatePetriNet.IsTotalCycle {P : Type u} {S : Type v} (G : ControlStatePetriNet P S)
    (s : S) (θ : List (S × Transition P × S)) : Prop :=
  G.IsCycle s θ ∧ ∀ e ∈ G.edges, 0 < parikh θ e

/-- A multicycle `Θ` is total if `#Θ(e) > 0` for every `e ∈ E`. -/
def ControlStatePetriNet.IsTotalMulticycle {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) (Θ : List (List (S × Transition P × S))) : Prop :=
  G.IsMulticycle Θ ∧ ∀ e ∈ G.edges, 0 < multicycleParikh Θ e

/-! ### Path, Cycle, Parikh, and Displacement API -/

/-- Characterization of `ControlStatePetriNet.IsCycle`. -/
theorem ControlStatePetriNet.isCycle_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)} :
    G.IsCycle s θ ↔ G.IsPath s θ s := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsSimpleCycle`. -/
theorem ControlStatePetriNet.isSimpleCycle_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)} :
    G.IsSimpleCycle s θ ↔ G.IsCycle s θ ∧ (θ.map fun e ↦ e.2.2).Nodup := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsElementaryPath`. -/
theorem ControlStatePetriNet.isElementaryPath_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)} :
    G.IsElementaryPath s π s' ↔ G.IsPath s π s' ∧ (s :: π.map fun e ↦ e.2.2).Nodup := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsMulticycle`. -/
theorem ControlStatePetriNet.isMulticycle_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {Θ : List (List (S × Transition P × S))} :
    G.IsMulticycle Θ ↔ ∀ θ ∈ Θ, ∃ s : S, G.IsCycle s θ := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsTotalCycle`. -/
theorem ControlStatePetriNet.isTotalCycle_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)} :
    G.IsTotalCycle s θ ↔ G.IsCycle s θ ∧ ∀ e ∈ G.edges, 0 < parikh θ e := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsTotalMulticycle`. -/
theorem ControlStatePetriNet.isTotalMulticycle_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {Θ : List (List (S × Transition P × S))} :
    G.IsTotalMulticycle Θ ↔ G.IsMulticycle Θ ∧ ∀ e ∈ G.edges, 0 < multicycleParikh Θ e := by
  rfl

/-- Characterization of `ControlStatePetriNet.IsStronglyConnected`. -/
theorem ControlStatePetriNet.isStronglyConnected_iff {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} :
    G.IsStronglyConnected ↔ ∀ s s' : S, ∃ π : List (S × Transition P × S), G.IsPath s π s' := by
  rfl

@[simp]
theorem ControlStatePetriNet.isPath_nil_iff {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) {s s' : S} :
    G.IsPath s [] s' ↔ s = s' :=
  Cslib.LTS.MTr.nil_iff (lts := G.lts) s s'

/-- Cons characterization of `ControlStatePetriNet.IsPath`. -/
theorem ControlStatePetriNet.isPath_cons_iff {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) {s s' : S} {e : S × Transition P × S}
    {π : List (S × Transition P × S)} :
    G.IsPath s (e :: π) s' ↔ e ∈ G.edges ∧ e.1 = s ∧ G.IsPath e.2.2 π s' := by
  unfold ControlStatePetriNet.IsPath
  rw [Cslib.LTS.MTr.cons_iff]
  constructor
  · rintro ⟨m, ⟨he, h1, h2⟩, hrest⟩
    exact ⟨he, h1, h2 ▸ hrest⟩
  · rintro ⟨he, h1, hrest⟩
    exact ⟨e.2.2, ⟨he, h1, rfl⟩, hrest⟩

/-- Append characterization of `ControlStatePetriNet.IsPath`. -/
theorem ControlStatePetriNet.isPath_append_iff {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) {s s' : S} {π₁ π₂ : List (S × Transition P × S)} :
    G.IsPath s (π₁ ++ π₂) s' ↔ ∃ m : S, G.IsPath s π₁ m ∧ G.IsPath m π₂ s' :=
  Cslib.LTS.MTr.append_iff (lts := G.lts)

/-- Empty path at control-state `s`. -/
theorem ControlStatePetriNet.IsPath.refl {P : Type u} {S : Type v}
    (G : ControlStatePetriNet P S) (s : S) : G.IsPath s [] s :=
  Cslib.LTS.MTr.refl (lts := G.lts)

/-- Concatenation of two paths in `G`. -/
theorem ControlStatePetriNet.IsPath.comp {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s m s' : S} {π₁ π₂ : List (S × Transition P × S)}
    (h₁ : G.IsPath s π₁ m) (h₂ : G.IsPath m π₂ s') :
    G.IsPath s (π₁ ++ π₂) s' :=
  Cslib.LTS.MTr.comp (lts := G.lts) h₁ h₂

/-- Every edge appearing in a path belongs to `G.edges`. -/
theorem ControlStatePetriNet.IsPath.mem_edges {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') : ∀ e ∈ π, e ∈ G.edges := by
  induction π generalizing s with
  | nil => intro _ hmem; nomatch hmem
  | cons e π ih =>
    rw [G.isPath_cons_iff] at h
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htail
    · exact h.1
    · exact ih h.2.2 e' htail

/-- Every transition in `pathLabel π` belongs to `G.net.transitions`. -/
theorem ControlStatePetriNet.IsPath.label_mem_net {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') : ∀ t ∈ pathLabel π, t ∈ G.net.transitions := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨e, he, rfl⟩
  exact G.edges_subset e (h.mem_edges e he)

@[simp]
theorem pathLabel_nil {P : Type u} {S : Type v} :
    pathLabel ([] : List (S × Transition P × S)) = [] := by
  rfl

@[simp]
theorem pathLabel_cons {P : Type u} {S : Type v} (e : S × Transition P × S)
    (π : List (S × Transition P × S)) :
    pathLabel (e :: π) = e.2.1 :: pathLabel π := by
  rfl

@[simp]
theorem pathLabel_append {P : Type u} {S : Type v}
    (π₁ π₂ : List (S × Transition P × S)) :
    pathLabel (π₁ ++ π₂) = pathLabel π₁ ++ pathLabel π₂ :=
  List.map_append ..

@[simp]
theorem pathLabel_length {P : Type u} {S : Type v}
    (π : List (S × Transition P × S)) :
    (pathLabel π).length = π.length :=
  List.length_map ..

@[simp]
theorem parikh_nil {P : Type u} {S : Type v} (e : S × Transition P × S) :
    parikh ([] : List (S × Transition P × S)) e = 0 := by
  classical
  simp [parikh]

@[simp]
theorem parikh_append {P : Type u} {S : Type v}
    (π₁ π₂ : List (S × Transition P × S)) (e : S × Transition P × S) :
    parikh (π₁ ++ π₂) e = parikh π₁ e + parikh π₂ e := by
  classical
  simp [parikh, List.count_append]

/-- Positivity of `parikh π e` is equivalent to membership `e ∈ π`. -/
theorem parikh_pos_iff_mem {P : Type u} {S : Type v}
    {π : List (S × Transition P × S)} {e : S × Transition P × S} :
    0 < parikh π e ↔ e ∈ π := by
  classical
  simp [parikh, List.count_pos_iff]

@[simp]
theorem pathDisp_nil {P : Type u} {S : Type v} (p : P) :
    pathDisp ([] : List (S × Transition P × S)) p = 0 := by
  rfl

@[simp]
theorem pathDisp_cons {P : Type u} {S : Type v} (e : S × Transition P × S)
    (π : List (S × Transition P × S)) (p : P) :
    pathDisp (e :: π) p = edgeDisp e p + pathDisp π p := by
  rfl

@[simp]
theorem pathDisp_append {P : Type u} {S : Type v}
    (π₁ π₂ : List (S × Transition P × S)) (p : P) :
    pathDisp (π₁ ++ π₂) p = pathDisp π₁ p + pathDisp π₂ p := by
  simp [pathDisp]

/-- Path displacement coincides with `wordDisp` of its transition label. -/
theorem pathDisp_eq_wordDisp_pathLabel {P : Type u} {S : Type v}
    (π : List (S × Transition P × S)) (p : P) :
    pathDisp π p = wordDisp (pathLabel π) p := by
  induction π with
  | nil => simp
  | cons e π ih => simp [edgeDisp, ih]

@[simp]
theorem multicycleLength_nil {P : Type u} {S : Type v} :
    multicycleLength ([] : List (List (S × Transition P × S))) = 0 := by
  rfl

@[simp]
theorem multicycleLength_cons {P : Type u} {S : Type v}
    (θ : List (S × Transition P × S)) (Θ : List (List (S × Transition P × S))) :
    multicycleLength (θ :: Θ) = θ.length + multicycleLength Θ := by
  rfl

@[simp]
theorem multicycleLength_append {P : Type u} {S : Type v}
    (Θ₁ Θ₂ : List (List (S × Transition P × S))) :
    multicycleLength (Θ₁ ++ Θ₂) = multicycleLength Θ₁ + multicycleLength Θ₂ := by
  simp [multicycleLength]

@[simp]
theorem multicycleParikh_nil {P : Type u} {S : Type v} (e : S × Transition P × S) :
    multicycleParikh ([] : List (List (S × Transition P × S))) e = 0 := by
  rfl

@[simp]
theorem multicycleParikh_cons {P : Type u} {S : Type v}
    (θ : List (S × Transition P × S)) (Θ : List (List (S × Transition P × S)))
    (e : S × Transition P × S) :
    multicycleParikh (θ :: Θ) e = parikh θ e + multicycleParikh Θ e := by
  rfl

@[simp]
theorem multicycleParikh_append {P : Type u} {S : Type v}
    (Θ₁ Θ₂ : List (List (S × Transition P × S))) (e : S × Transition P × S) :
    multicycleParikh (Θ₁ ++ Θ₂) e = multicycleParikh Θ₁ e + multicycleParikh Θ₂ e := by
  simp [multicycleParikh]

@[simp]
theorem multicycleDisp_nil {P : Type u} {S : Type v} (p : P) :
    multicycleDisp ([] : List (List (S × Transition P × S))) p = 0 := by
  rfl

@[simp]
theorem multicycleDisp_cons {P : Type u} {S : Type v}
    (θ : List (S × Transition P × S)) (Θ : List (List (S × Transition P × S))) (p : P) :
    multicycleDisp (θ :: Θ) p = pathDisp θ p + multicycleDisp Θ p := by
  rfl

@[simp]
theorem multicycleDisp_append {P : Type u} {S : Type v}
    (Θ₁ Θ₂ : List (List (S × Transition P × S))) (p : P) :
    multicycleDisp (Θ₁ ++ Θ₂) p = multicycleDisp Θ₁ p + multicycleDisp Θ₂ p := by
  simp [multicycleDisp]

/-- Length of a path equals the sum of its Parikh counts over `E`. -/
theorem ControlStatePetriNet.IsPath.length_eq_sum_parikh {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') :
    π.length = ∑ e ∈ G.edges_finite.toFinset, parikh π e := by
  classical
  induction π generalizing s with
  | nil => simp
  | cons e π ih =>
    rw [G.isPath_cons_iff] at h
    have hmem : e ∈ G.edges_finite.toFinset := G.edges_finite.mem_toFinset.mpr h.1
    rw [List.length_cons, ih h.2.2]
    have hstep : ∀ e' : S × Transition P × S,
        parikh (e :: π) e' = (if e' = e then 1 else 0) + parikh π e' := by
      intro e'
      simp only [parikh, List.count_cons, beq_iff_eq]
      by_cases he' : e = e'
      · subst he'; simp [Nat.add_comm]
      · have hne : e' ≠ e := fun h' ↦ he' h'.symm
        simp [he', hne]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' G.edges_finite.toFinset e (fun _ ↦ 1)]
    simp only [hmem, ↓reduceIte]
    omega

/-- Displacement of a path equals the Parikh-weighted sum of edge displacements. -/
theorem ControlStatePetriNet.IsPath.pathDisp_eq_sum_parikh {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') (p : P) :
    pathDisp π p = ∑ e ∈ G.edges_finite.toFinset, (parikh π e : ℤ) * edgeDisp e p := by
  classical
  induction π generalizing s with
  | nil => simp
  | cons e π ih =>
    rw [G.isPath_cons_iff] at h
    have hmem : e ∈ G.edges_finite.toFinset := G.edges_finite.mem_toFinset.mpr h.1
    rw [pathDisp_cons, ih h.2.2]
    have hstep : ∀ e' : S × Transition P × S,
        (parikh (e :: π) e' : ℤ) * edgeDisp e' p =
        (if e' = e then edgeDisp e' p else 0) + (parikh π e' : ℤ) * edgeDisp e' p := by
      intro e'
      simp only [parikh, List.count_cons, beq_iff_eq]
      by_cases he' : e = e'
      · subst he'; simp [add_mul, add_comm]
      · have hne : e' ≠ e := fun h' ↦ he' h'.symm
        simp [he', hne]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' G.edges_finite.toFinset e (fun e' ↦ edgeDisp e' p)]
    simp only [hmem, ↓reduceIte]

/-- Length of a multicycle equals the sum of its Parikh counts over `E`. -/
theorem ControlStatePetriNet.IsMulticycle.length_eq_sum_parikh {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {Θ : List (List (S × Transition P × S))}
    (h : G.IsMulticycle Θ) :
    multicycleLength Θ = ∑ e ∈ G.edges_finite.toFinset, multicycleParikh Θ e := by
  induction Θ with
  | nil => simp
  | cons θ Θ ih =>
    rcases h θ (List.mem_cons_self ..) with ⟨s, hs⟩
    have hrest : G.IsMulticycle Θ := fun θ' hθ' ↦ h θ' (List.mem_cons_of_mem _ hθ')
    rw [multicycleLength_cons, ih hrest, hs.length_eq_sum_parikh, ← Finset.sum_add_distrib]
    rfl

/-- Displacement of a multicycle equals the Parikh-weighted sum of edge displacements. -/
theorem ControlStatePetriNet.IsMulticycle.disp_eq_sum_parikh {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {Θ : List (List (S × Transition P × S))}
    (h : G.IsMulticycle Θ) (p : P) :
    multicycleDisp Θ p =
      ∑ e ∈ G.edges_finite.toFinset, (multicycleParikh Θ e : ℤ) * edgeDisp e p := by
  induction Θ with
  | nil => simp
  | cons θ Θ ih =>
    rcases h θ (List.mem_cons_self ..) with ⟨s, hs⟩
    have hrest : G.IsMulticycle Θ := fun θ' hθ' ↦ h θ' (List.mem_cons_of_mem _ hθ')
    rw [multicycleDisp_cons, ih hrest, hs.pathDisp_eq_sum_parikh p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [multicycleParikh_cons, add_mul]

/-- Equal Parikh images imply equal lengths for cycles and multicycles. -/
theorem ControlStatePetriNet.length_eq_of_parikh_eq {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    {Θ : List (List (S × Transition P × S))}
    (hθ : G.IsCycle s θ) (hΘ : G.IsMulticycle Θ)
    (hpar : ∀ e, parikh θ e = multicycleParikh Θ e) :
    θ.length = multicycleLength Θ := by
  rw [hθ.length_eq_sum_parikh, hΘ.length_eq_sum_parikh]
  exact Finset.sum_congr rfl fun e _ ↦ hpar e

/-- Equal Parikh images imply equal displacements for cycles and multicycles. -/
theorem ControlStatePetriNet.disp_eq_of_parikh_eq {P : Type u} {S : Type v} [Finite S]
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    {Θ : List (List (S × Transition P × S))}
    (hθ : G.IsCycle s θ) (hΘ : G.IsMulticycle Θ)
    (hpar : ∀ e, parikh θ e = multicycleParikh Θ e) (p : P) :
    pathDisp θ p = multicycleDisp Θ p := by
  rw [hθ.pathDisp_eq_sum_parikh p, hΘ.disp_eq_sum_parikh p]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [hpar e]

/-- Simple cycles have length at most `|S|`. -/
theorem ControlStatePetriNet.IsSimpleCycle.length_le_card {P : Type u} {S : Type v} [Fintype S]
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    (h : G.IsSimpleCycle s θ) :
    θ.length ≤ Fintype.card S := by
  have hlen : (θ.map fun e ↦ e.2.2).length = θ.length := List.length_map ..
  rw [← hlen]
  exact h.2.length_le_card

/-- In a simple cycle, every edge occurs at most once. -/
theorem ControlStatePetriNet.IsSimpleCycle.parikh_le_one {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    (h : G.IsSimpleCycle s θ) (e : S × Transition P × S) :
    parikh θ e ≤ 1 := by
  classical
  have hnodup : θ.Nodup := List.Nodup.of_map (fun e ↦ e.2.2) h.2
  rw [parikh]
  exact List.nodup_iff_count_le_one.mp hnodup e

/-- Every simple cycle has coordinatewise displacement magnitude at most `|S| · ‖T‖_∞`. -/
theorem ControlStatePetriNet.IsSimpleCycle.disp_natAbs_le {P : Type u} {S : Type v}
    [Fintype P] [Fintype S] {G : ControlStatePetriNet P S} {s : S}
    {θ : List (S × Transition P × S)} (h : G.IsSimpleCycle s θ) (p : P) :
    (pathDisp θ p).natAbs ≤ Fintype.card S * G.net.infNorm := by
  have hsum : (pathDisp θ p).natAbs ≤ θ.length * G.net.infNorm := by
    have hmem := h.1.mem_edges
    clear h
    induction θ with
    | nil => simp
    | cons e θ ih =>
      have he : e.2.1 ∈ G.net.transitions := G.edges_subset e (hmem e (List.mem_cons_self ..))
      have h1 : (edgeDisp e p).natAbs ≤ G.net.infNorm :=
        le_trans (e.2.1.displacement_natAbs_le p) (G.net.le_infNorm he)
      have h2 := ih (fun e' he' ↦ hmem e' (List.mem_cons_of_mem _ he'))
      rw [pathDisp_cons, List.length_cons]
      calc
        (edgeDisp e p + pathDisp θ p).natAbs
            ≤ (edgeDisp e p).natAbs + (pathDisp θ p).natAbs := Int.natAbs_add_le _ _
        _ ≤ G.net.infNorm + θ.length * G.net.infNorm := Nat.add_le_add h1 h2
        _ = (θ.length + 1) * G.net.infNorm := by ring
  exact le_trans hsum (Nat.mul_le_mul_right _ h.length_le_card)

/-- Elementary paths have length strictly less than `|S|`. -/
theorem ControlStatePetriNet.IsElementaryPath.length_lt_card {P : Type u} {S : Type v} [Fintype S]
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsElementaryPath s π s') :
    π.length < Fintype.card S := by
  have hle := h.2.length_le_card
  simp only [List.length_cons, List.length_map] at hle
  omega

/-- Elementary paths have `L¹` displacement bounded by `|P| · |S| · ‖T‖_∞`. -/
theorem ControlStatePetriNet.IsElementaryPath.actionL1Norm_le {P : Type u} {S : Type v}
    [Fintype P] [Fintype S] {G : ControlStatePetriNet P S} {s s' : S}
    {π : List (S × Transition P × S)} (h : G.IsElementaryPath s π s') :
    actionL1Norm (pathDisp π) ≤ Fintype.card P * Fintype.card S * G.net.infNorm := by
  have hcoord : ∀ p : P, (pathDisp π p).natAbs ≤ π.length * G.net.infNorm := by
    intro p
    have hmem := h.1.mem_edges
    clear h
    induction π with
    | nil => simp
    | cons e π ih =>
      have he : e.2.1 ∈ G.net.transitions := G.edges_subset e (hmem e (List.mem_cons_self ..))
      have h1 : (edgeDisp e p).natAbs ≤ G.net.infNorm :=
        le_trans (e.2.1.displacement_natAbs_le p) (G.net.le_infNorm he)
      have h2 := ih (fun e' he' ↦ hmem e' (List.mem_cons_of_mem _ he'))
      rw [pathDisp_cons, List.length_cons]
      calc
        (edgeDisp e p + pathDisp π p).natAbs
            ≤ (edgeDisp e p).natAbs + (pathDisp π p).natAbs := Int.natAbs_add_le _ _
        _ ≤ G.net.infNorm + π.length * G.net.infNorm := Nat.add_le_add h1 h2
        _ = (π.length + 1) * G.net.infNorm := by ring
  have hlen : π.length ≤ Fintype.card S := Nat.le_of_lt h.length_lt_card
  calc
    actionL1Norm (pathDisp π) = ∑ p : P, (pathDisp π p).natAbs := actionL1Norm_eq_sum _
    _ ≤ ∑ _p : P, Fintype.card S * G.net.infNorm :=
      Finset.sum_le_sum fun p _ ↦ le_trans (hcoord p) (Nat.mul_le_mul_right _ hlen)
    _ = Fintype.card P * Fintype.card S * G.net.infNorm := by
      simp [mul_assoc]

/-! ### Path Splitting, Cycle Rotation, and Cycle Decomposition -/

/-- Splitting a path at any visited vertex `v ∈ s :: π.map (·.2.2)`. -/
private theorem ControlStatePetriNet.IsPath.split_at_vertex {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') {v : S} (hv : v ∈ s :: π.map fun e ↦ e.2.2) :
    ∃ π₁ π₂ : List (S × Transition P × S),
      π = π₁ ++ π₂ ∧ G.IsPath s π₁ v ∧ G.IsPath v π₂ s' := by
  induction π generalizing s with
  | nil =>
    rw [G.isPath_nil_iff] at h
    subst h
    simp only [List.map_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨[], [], rfl, ControlStatePetriNet.IsPath.refl G _, ControlStatePetriNet.IsPath.refl G _⟩
  | cons e π ih =>
    rw [G.isPath_cons_iff] at h
    rcases List.mem_cons.mp hv with rfl | htail
    · exact ⟨[], e :: π, rfl, ControlStatePetriNet.IsPath.refl G _, G.isPath_cons_iff.mpr h⟩
    · rcases ih h.2.2 htail with ⟨π₁, π₂, rfl, h1, h2⟩
      exact ⟨e :: π₁, π₂, rfl, G.isPath_cons_iff.mpr ⟨h.1, h.2.1, h1⟩, h2⟩

/-- Splitting a path at the source of any edge `e ∈ π`. -/
private theorem ControlStatePetriNet.IsPath.split_at_edge {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') {e : S × Transition P × S} (he : e ∈ π) :
    ∃ π₁ π₂ : List (S × Transition P × S),
      π = π₁ ++ e :: π₂ ∧ G.IsPath s π₁ e.1 ∧ G.IsPath e.2.2 π₂ s' := by
  induction π generalizing s with
  | nil => nomatch he
  | cons e' π ih =>
    rw [G.isPath_cons_iff] at h
    rcases List.mem_cons.mp he with rfl | htail
    · exact ⟨[], π, rfl, h.2.1 ▸ ControlStatePetriNet.IsPath.refl G _, h.2.2⟩
    · rcases ih h.2.2 htail with ⟨π₁, π₂, rfl, h1, h2⟩
      exact ⟨e' :: π₁, π₂, rfl, G.isPath_cons_iff.mpr ⟨h.1, h.2.1, h1⟩, h2⟩

/-- Rotating a cycle at `s` to any control-state `v` visited by the cycle preserves the Parikh
image. -/
theorem ControlStatePetriNet.IsCycle.rotate_at {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    (h : G.IsCycle s θ) {v : S} (hv : v ∈ s :: θ.map fun e ↦ e.2.2) :
    ∃ θ' : List (S × Transition P × S),
      G.IsCycle v θ' ∧ ∀ e, parikh θ' e = parikh θ e := by
  rcases h.split_at_vertex hv with ⟨π₁, π₂, rfl, h1, h2⟩
  refine ⟨π₂ ++ π₁, h2.comp h1, fun e ↦ ?_⟩
  rw [parikh_append, parikh_append, Nat.add_comm]

/-- Extracting a nonempty cycle from a path whose vertex list `s :: π.map (·.2.2)` has a
duplicate. -/
private theorem ControlStatePetriNet.IsPath.extract_cycle_of_not_nodup {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') (hnd : ¬ (s :: π.map fun e ↦ e.2.2).Nodup) :
    ∃ (π₁ θ π₂ : List (S × Transition P × S)) (v : S),
      π = π₁ ++ θ ++ π₂ ∧ 0 < θ.length ∧ G.IsCycle v θ ∧ G.IsPath s (π₁ ++ π₂) s' := by
  induction π generalizing s with
  | nil =>
    exact (hnd (List.nodup_singleton s)).elim
  | cons e π ih =>
    rw [G.isPath_cons_iff] at h
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hs : s ∈ e.2.2 :: π.map fun e' ↦ e'.2.2
    · rcases h.2.2.split_at_vertex hs with ⟨u, w, rfl, hu, hw⟩
      refine ⟨[], e :: u, w, s, by simp, Nat.succ_pos _,
        G.isPath_cons_iff.mpr ⟨h.1, h.2.1, hu⟩, by simpa using hw⟩
    · have hnd' : ¬ (e.2.2 :: π.map fun e' ↦ e'.2.2).Nodup := fun h' ↦ hnd ⟨hs, h'⟩
      rcases ih h.2.2 hnd' with ⟨π₁, θ, π₂, v, hEq, hpos, hcyc, hshort⟩
      refine ⟨e :: π₁, θ, π₂, v, by simp [hEq], hpos, hcyc,
        G.isPath_cons_iff.mpr ⟨h.1, h.2.1, hshort⟩⟩

/-- Every path decomposes (preserving Parikh image) into a multicycle and an elementary path
(`main.tex:502`). -/
theorem ControlStatePetriNet.IsPath.decompose_multicycle_elementary {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s s' : S} {π : List (S × Transition P × S)}
    (h : G.IsPath s π s') :
    ∃ (Θ : List (List (S × Transition P × S))) (π₀ : List (S × Transition P × S)),
      G.IsMulticycle Θ ∧ G.IsElementaryPath s π₀ s' ∧
      ∀ e, parikh π e = multicycleParikh Θ e + parikh π₀ e := by
  suffices ∀ n : ℕ, ∀ π : List (S × Transition P × S), π.length = n → G.IsPath s π s' →
      ∃ (Θ : List (List (S × Transition P × S))) (π₀ : List (S × Transition P × S)),
        G.IsMulticycle Θ ∧ G.IsElementaryPath s π₀ s' ∧
        ∀ e, parikh π e = multicycleParikh Θ e + parikh π₀ e from
    this π.length π rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro π hlen hpath
    by_cases hnd : (s :: π.map fun e ↦ e.2.2).Nodup
    · exact ⟨[], π, by simp [ControlStatePetriNet.isMulticycle_iff], ⟨hpath, hnd⟩, by simp⟩
    · rcases hpath.extract_cycle_of_not_nodup hnd with ⟨π₁, θ, π₂, v, rfl, hpos, hcyc, hshort⟩
      have hlt : (π₁ ++ π₂).length < n := by
        simp only [List.length_append] at hlen ⊢
        omega
      rcases ih (π₁ ++ π₂).length hlt (π₁ ++ π₂) rfl hshort with ⟨Θ, π₀, hΘ, hπ₀, hpar⟩
      refine ⟨θ :: Θ, π₀, ?_, hπ₀, fun e ↦ ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | htail
        · exact ⟨v, hcyc⟩
        · exact hΘ c htail
      · have h1 := hpar e
        simp only [parikh_append, multicycleParikh_cons] at h1 ⊢
        omega

/-- Every cycle decomposes (preserving Parikh image) into a list of simple cycles
(`main.tex:415`). -/
theorem ControlStatePetriNet.IsCycle.decompose_simple {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    (h : G.IsCycle s θ) :
    ∃ Θ : List (List (S × Transition P × S)),
      (∀ c ∈ Θ, ∃ v : S, G.IsSimpleCycle v c) ∧
      ∀ e, parikh θ e = multicycleParikh Θ e := by
  suffices ∀ n : ℕ, ∀ (s : S) (θ : List (S × Transition P × S)),
      θ.length = n → G.IsCycle s θ →
      ∃ Θ : List (List (S × Transition P × S)),
        (∀ c ∈ Θ, ∃ v : S, G.IsSimpleCycle v c) ∧
        ∀ e, parikh θ e = multicycleParikh Θ e from
    this θ.length s θ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s θ hlen hcyc
    cases θ with
    | nil =>
      exact ⟨[], by simp, by simp⟩
    | cons e θ =>
      by_cases hnd : ((e :: θ).map fun e' ↦ e'.2.2).Nodup
      · refine ⟨[e :: θ], ?_, by simp⟩
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact ⟨s, hcyc, hnd⟩
      · rw [G.isCycle_iff, G.isPath_cons_iff] at hcyc
        have hnd' : ¬ (e.2.2 :: θ.map fun e' ↦ e'.2.2).Nodup := by
          simpa [List.map_cons] using hnd
        rcases hcyc.2.2.extract_cycle_of_not_nodup hnd' with
          ⟨π₁, c, π₂, v, hEq, hpos, hccyc, hshort⟩
        have hclen : c.length < n := by
          have : c.length ≤ θ.length := by
            rw [hEq]
            simp only [List.length_append]
            omega
          simp only [List.length_cons] at hlen
          omega
        have hrest_cyc : G.IsCycle s (e :: (π₁ ++ π₂)) :=
          G.isPath_cons_iff.mpr ⟨hcyc.1, hcyc.2.1, hshort⟩
        have hrest_len : (e :: (π₁ ++ π₂)).length < n := by
          rw [hEq] at hlen
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        rcases ih c.length hclen v c rfl hccyc with ⟨Θ₁, hΘ₁, hpar₁⟩
        rcases ih (e :: (π₁ ++ π₂)).length hrest_len s (e :: (π₁ ++ π₂)) rfl hrest_cyc with
          ⟨Θ₂, hΘ₂, hpar₂⟩
        refine ⟨Θ₁ ++ Θ₂, fun d hd ↦ (List.mem_append.mp hd).elim (hΘ₁ d) (hΘ₂ d), fun e' ↦ ?_⟩
        have h1 := hpar₁ e'
        have h2 := hpar₂ e'
        have hcons : ∀ l : List (S × Transition P × S),
            parikh (e :: l) e' = parikh [e] e' + parikh l e' := fun l ↦ by
          simpa using parikh_append [e] l e'
        rw [hEq, multicycleParikh_append, ← h1, ← h2, hcons (π₁ ++ c ++ π₂), hcons (π₁ ++ π₂)]
        simp only [parikh_append]
        omega

/-! ### Lemma `lem:euler` and Lemma `lem:total` (`main.tex:382-392`) -/

/-- Vertices visited by a cycle (as edge endpoints). -/
private def cycleVertices {P : Type u} {S : Type v} (θ : List (S × Transition P × S)) : Set S :=
  {v | ∃ e ∈ θ, e.1 = v ∨ e.2.2 = v}

/-- Every vertex in `cycleVertices θ` belongs to `s :: θ.map (·.2.2)` when `G.IsCycle s θ`. -/
private theorem ControlStatePetriNet.IsCycle.mem_vertices_of_mem_cycleVertices {P : Type u}
    {S : Type v} {G : ControlStatePetriNet P S} {s : S} {θ : List (S × Transition P × S)}
    (h : G.IsCycle s θ) {v : S} (hv : v ∈ cycleVertices θ) :
    v ∈ s :: θ.map fun e ↦ e.2.2 := by
  rcases hv with ⟨e, he, rfl | rfl⟩
  · rcases h.split_at_edge he with ⟨π₁, π₂, rfl, h1, h2⟩
    cases π₁ with
    | nil =>
      rw [G.isPath_nil_iff] at h1
      rw [h1]
      exact List.mem_cons_self ..
    | cons e₁ π₁' =>
      have hlast : e.1 ∈ (e₁ :: π₁').map fun x ↦ x.2.2 := by
        clear h h2 he
        induction π₁' generalizing s e₁ with
        | nil =>
          rw [G.isPath_cons_iff, G.isPath_nil_iff] at h1
          simp [h1.2.2]
        | cons e₂ π₁'' ih =>
          rw [G.isPath_cons_iff] at h1
          exact List.mem_cons_of_mem _ (ih (s := e₁.2.2) (e₁ := e₂) h1.2.2)
      exact List.mem_cons_of_mem _ (by rw [List.map_append]; exact List.mem_append_left _ hlast)
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Lemma `lem:euler` (`main.tex:382-384`): for every total multicycle `Θ` in a strongly connected
Petri net with control-states, there exists a total cycle `θ` with `#θ = #Θ`. -/
theorem euler_lemma {P : Type u} {S : Type v} [Nonempty S]
    (G : ControlStatePetriNet P S) (hsc : G.IsStronglyConnected)
    {Θ : List (List (S × Transition P × S))} (htot : G.IsTotalMulticycle Θ) :
    ∃ (s : S) (θ : List (S × Transition P × S)),
      G.IsTotalCycle s θ ∧ ∀ e, parikh θ e = multicycleParikh Θ e := by
  classical
  -- Drop empty cycles without changing the Parikh image or totality.
  let Θ' := Θ.filter fun θ ↦ !θ.isEmpty
  have hpar_filter : ∀ (L : List (List (S × Transition P × S))) e,
      multicycleParikh (L.filter fun θ ↦ !θ.isEmpty) e = multicycleParikh L e := by
    intro L e
    induction L with
    | nil => simp
    | cons θ l ih =>
      cases θ with
      | nil => simpa using ih
      | cons e₀ θ₀ =>
        simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
          multicycleParikh_cons, ih]
  have hpar' : ∀ e, multicycleParikh Θ' e = multicycleParikh Θ e := fun e ↦ hpar_filter Θ e
  have hmc' : G.IsMulticycle Θ' := fun θ hθ ↦ htot.1 θ (List.mem_filter.mp hθ).1
  have hne' : ∀ θ ∈ Θ', θ ≠ [] := by
    intro θ hθ
    have := (List.mem_filter.mp hθ).2
    cases θ with
    | nil => simp at this
    | cons _ _ => exact List.cons_ne_nil _ _
  -- Induct on the number of nonempty cycles.
  suffices ∀ n : ℕ, ∀ L : List (List (S × Transition P × S)),
      L.length = n → G.IsTotalMulticycle L → (∀ θ ∈ L, θ ≠ []) →
      ∃ (s : S) (θ : List (S × Transition P × S)),
        G.IsTotalCycle s θ ∧ ∀ e, parikh θ e = multicycleParikh L e by
    have htot' : G.IsTotalMulticycle Θ' := ⟨hmc', fun e he ↦ hpar' e ▸ htot.2 e he⟩
    rcases this Θ'.length Θ' rfl htot' hne' with ⟨s, θ, hcyc, hpar⟩
    exact ⟨s, θ, hcyc, fun e ↦ (hpar e).trans (hpar' e)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen htotL hneL
    cases L with
    | nil =>
      obtain ⟨s₀⟩ := ‹Nonempty S›
      refine ⟨s₀, [], ⟨ControlStatePetriNet.IsPath.refl G s₀, fun e he ↦ ?_⟩, fun _ ↦ rfl⟩
      have hpos := htotL.2 e he
      simp at hpos
    | cons θ₁ Lrest =>
      cases Lrest with
      | nil =>
        rcases htotL.1 θ₁ (List.mem_cons_self ..) with ⟨s₁, hs₁⟩
        refine ⟨s₁, θ₁, ⟨hs₁, fun e he ↦ ?_⟩, fun e ↦ by simp⟩
        simpa using htotL.2 e he
      | cons θ₂ Ltail =>
        rcases htotL.1 θ₁ (List.mem_cons_self ..) with ⟨s₁, hs₁⟩
        -- Find a cycle in `θ₂ :: Ltail` sharing a vertex with `θ₁`.
        have hshare : ∃ (a b : List (List (S × Transition P × S)))
            (θ' : List (S × Transition P × S)) (v : S),
            θ₂ :: Ltail = a ++ θ' :: b ∧ v ∈ cycleVertices θ₁ ∧ v ∈ cycleVertices θ' := by
          have hV₁_ne : (cycleVertices θ₁).Nonempty := by
            cases hθ₁ : θ₁ with
            | nil => exact (hneL θ₁ (List.mem_cons_self ..) hθ₁).elim
            | cons e₀ _ => exact ⟨e₀.1, e₀, by simp, Or.inl rfl⟩
          by_cases hV₂ : ∃ v, v ∈ cycleVertices θ₁ ∧ v ∈ cycleVertices θ₂
          · rcases hV₂ with ⟨v, hv₁, hv₂⟩
            exact ⟨[], Ltail, θ₂, v, rfl, hv₁, hv₂⟩
          · -- Pick any vertex of `θ₂`, which lies outside `cycleVertices θ₁`.
            have hV₂_ne : (cycleVertices θ₂).Nonempty := by
              cases hθ₂ : θ₂ with
              | nil => exact (hneL θ₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hθ₂).elim
              | cons e₀ _ => exact ⟨e₀.1, e₀, by simp, Or.inl rfl⟩
            rcases hV₁_ne with ⟨u, hu⟩
            rcases hV₂_ne with ⟨w, hw⟩
            have hw_out : w ∉ cycleVertices θ₁ := fun h ↦ hV₂ ⟨w, h, hw⟩
            rcases hsc u w with ⟨π, hπ⟩
            -- Find the first edge of `π` leaving `cycleVertices θ₁`.
            have hexit : ∃ e ∈ G.edges, e.1 ∈ cycleVertices θ₁ ∧ e.2.2 ∉ cycleVertices θ₁ := by
              clear htotL hneL hlen hV₂
              induction π generalizing u with
              | nil =>
                rw [G.isPath_nil_iff] at hπ
                subst hπ
                exact (hw_out hu).elim
              | cons e π ihπ =>
                rw [G.isPath_cons_iff] at hπ
                by_cases hnext : e.2.2 ∈ cycleVertices θ₁
                · exact ihπ e.2.2 hnext hπ.2.2
                · exact ⟨e, hπ.1, hπ.2.1 ▸ hu, hnext⟩
            rcases hexit with ⟨e, heE, he1, he2⟩
            have he_not1 : e ∉ θ₁ := fun hmem ↦ he2 ⟨e, hmem, Or.inr rfl⟩
            have hpos : 0 < multicycleParikh (θ₁ :: θ₂ :: Ltail) e := htotL.2 e heE
            have hpar1 : parikh θ₁ e = 0 := by
              by_contra hne0
              exact he_not1 (parikh_pos_iff_mem.mp (Nat.pos_of_ne_zero hne0))
            rw [multicycleParikh_cons, hpar1, zero_add] at hpos
            -- Locate a cycle `θ'` in `θ₂ :: Ltail` containing `e`.
            have hfind : ∀ M : List (List (S × Transition P × S)),
                0 < multicycleParikh M e →
                ∃ a b θ', M = a ++ θ' :: b ∧ e ∈ θ' := by
              intro M
              induction M with
              | nil => simp
              | cons c M ihM =>
                intro hp
                rw [multicycleParikh_cons] at hp
                by_cases hc : 0 < parikh c e
                · exact ⟨[], M, c, rfl, parikh_pos_iff_mem.mp hc⟩
                · rcases ihM (by omega) with ⟨a, b, θ', rfl, hmem⟩
                  exact ⟨c :: a, b, θ', rfl, hmem⟩
            rcases hfind (θ₂ :: Ltail) hpos with ⟨a, b, θ', heq, hemem⟩
            exact ⟨a, b, θ', e.1, heq, he1, ⟨e, hemem, Or.inl rfl⟩⟩
        rcases hshare with ⟨a, b, θ', v, hEq, hv₁, hv'⟩
        have hθ'mem : θ' ∈ θ₁ :: θ₂ :: Ltail := by
          rw [hEq]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
        rcases htotL.1 θ' hθ'mem with ⟨s', hs'⟩
        rcases hs₁.rotate_at (hs₁.mem_vertices_of_mem_cycleVertices hv₁) with ⟨θ₁', hθ₁'cyc, hpar₁⟩
        rcases hs'.rotate_at (hs'.mem_vertices_of_mem_cycleVertices hv') with ⟨θ'', hθ''cyc, hpar'⟩
        let merged := θ₁' ++ θ''
        let Lnew := merged :: (a ++ b)
        have hLnew_len : Lnew.length < n := by
          have h1 : Ltail.length + 1 = a.length + 1 + b.length := by
            have := congr_arg List.length hEq
            simp only [List.length_cons, List.length_append] at this
            omega
          simp only [Lnew, List.length_cons, List.length_append] at hlen ⊢
          omega
        have hpar_eq : ∀ e, multicycleParikh Lnew e = multicycleParikh (θ₁ :: θ₂ :: Ltail) e := by
          intro e
          rw [hEq]
          simp only [Lnew, merged, multicycleParikh_cons, multicycleParikh_append, parikh_append,
            hpar₁ e, hpar' e]
          omega
        have hLnew_mc : G.IsMulticycle Lnew := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hrest
          · exact ⟨v, hθ₁'cyc.comp hθ''cyc⟩
          · have hmem : c ∈ θ₂ :: Ltail := by
              rw [hEq]
              rcases List.mem_append.mp hrest with ha | hb
              · exact List.mem_append_left _ ha
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
            exact htotL.1 c (List.mem_cons_of_mem _ hmem)
        have hLnew_ne : ∀ c ∈ Lnew, c ≠ [] := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hrest
          · intro hemp
            have hθ₁'_nil : θ₁' = [] := (List.append_eq_nil_iff.mp hemp).1
            have hθ₁_nil : θ₁ = [] := by
              cases h : θ₁ with
              | nil => rfl
              | cons e₀ _ =>
                have hpos : 0 < parikh θ₁ e₀ := parikh_pos_iff_mem.mpr (by simp [h])
                rw [← hpar₁ e₀, hθ₁'_nil, parikh_nil] at hpos
                omega
            exact hneL θ₁ (List.mem_cons_self ..) hθ₁_nil
          · have hmem : c ∈ θ₂ :: Ltail := by
              rw [hEq]
              rcases List.mem_append.mp hrest with ha | hb
              · exact List.mem_append_left _ ha
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
            exact hneL c (List.mem_cons_of_mem _ hmem)
        have hLnew_tot : G.IsTotalMulticycle Lnew :=
          ⟨hLnew_mc, fun e he ↦ hpar_eq e ▸ htotL.2 e he⟩
        rcases ih Lnew.length hLnew_len Lnew rfl hLnew_tot hLnew_ne with ⟨s, θ, hcyc, hpar⟩
        exact ⟨s, θ, hcyc, fun e ↦ (hpar e).trans (hpar_eq e)⟩

/-- Rotating a total cycle in a strongly connected Petri net with control-states to start and end
at any specified control-state `s₀` (`main.tex:487, 535`). -/
theorem ControlStatePetriNet.IsTotalCycle.rotate_to {P : Type u} {S : Type v}
    {G : ControlStatePetriNet P S} (hsc : G.IsStronglyConnected)
    {s : S} {θ : List (S × Transition P × S)} (htot : G.IsTotalCycle s θ) (s₀ : S) :
    ∃ θ' : List (S × Transition P × S),
      G.IsTotalCycle s₀ θ' ∧ ∀ e, parikh θ' e = parikh θ e := by
  by_cases hss : s = s₀
  · subst hss; exact ⟨θ, htot, fun _ ↦ rfl⟩
  · rcases hsc s₀ s with ⟨π, hπ⟩
    cases π with
    | nil =>
      rw [G.isPath_nil_iff] at hπ
      exact (hss hπ.symm).elim
    | cons e π' =>
      rw [G.isPath_cons_iff] at hπ
      have he_mem : e ∈ θ := parikh_pos_iff_mem.mp (htot.2 e hπ.1)
      have hv : s₀ ∈ cycleVertices θ := ⟨e, he_mem, Or.inl hπ.2.1⟩
      rcases htot.1.rotate_at (htot.1.mem_vertices_of_mem_cycleVertices hv) with ⟨θ', hcyc', hpar'⟩
      exact ⟨θ', ⟨hcyc', fun e' he' ↦ hpar' e' ▸ htot.2 e' he'⟩, hpar'⟩

/-- Lemma `lem:total` (`main.tex:387-392`): every strongly connected Petri net with control-states
admits a total cycle of length at most `|E| · |S|`. -/
theorem exists_total_cycle_le {P : Type u} {S : Type v} [Fintype S] [Nonempty S]
    (G : ControlStatePetriNet P S) (hsc : G.IsStronglyConnected) :
    ∃ (s : S) (θ : List (S × Transition P × S)),
      G.IsTotalCycle s θ ∧ θ.length ≤ G.edges.ncard * Fintype.card S := by
  classical
  have hcyc_edge : ∀ e : S × Transition P × S, e ∈ G.edges →
      ∃ θ : List (S × Transition P × S),
        G.IsCycle e.1 θ ∧ e ∈ θ ∧ θ.length ≤ Fintype.card S := by
    intro e he
    rcases hsc e.2.2 e.1 with ⟨π, hπ⟩
    rcases hπ.decompose_multicycle_elementary with ⟨_, π₀, _, hElem, _⟩
    refine ⟨e :: π₀, G.isPath_cons_iff.mpr ⟨he, rfl, hElem.1⟩, List.mem_cons_self .., ?_⟩
    have hlt := hElem.length_lt_card
    simp only [List.length_cons]
    omega
  let edgeList : List (S × Transition P × S) := G.edges_finite.toFinset.toList
  have hEdgeList_mem : ∀ e, e ∈ edgeList ↔ e ∈ G.edges := by
    intro e
    simp [edgeList, G.edges_finite.mem_toFinset]
  have hEdgeList_len : edgeList.length = G.edges.ncard := by
    rw [Finset.length_toList, Set.ncard_eq_toFinset_card _ G.edges_finite]
  -- Build a multicycle `Θ` containing one short cycle for each edge in `edgeList`.
  have hbuild : ∀ l : List (S × Transition P × S), (∀ e ∈ l, e ∈ G.edges) →
      ∃ Θ : List (List (S × Transition P × S)),
        G.IsMulticycle Θ ∧
        (∀ e ∈ l, 0 < multicycleParikh Θ e) ∧
        multicycleLength Θ ≤ l.length * Fintype.card S := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp [ControlStatePetriNet.isMulticycle_iff], by simp, by simp⟩
    | cons e l ih =>
      intro hl
      rcases hcyc_edge e (hl e (List.mem_cons_self ..)) with ⟨θe, hθe_cyc, he_mem, hθe_len⟩
      rcases ih (fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he')) with ⟨Θ, hΘmc, hΘcov, hΘlen⟩
      refine ⟨θe :: Θ, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | htail
        · exact ⟨e.1, hθe_cyc⟩
        · exact hΘmc c htail
      · intro e' he'
        rw [multicycleParikh_cons]
        rcases List.mem_cons.mp he' with rfl | htail
        · have hpos : 0 < parikh θe e' := parikh_pos_iff_mem.mpr he_mem
          omega
        · have hpos := hΘcov e' htail
          omega
      · rw [multicycleLength_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
  rcases hbuild edgeList (fun e he ↦ (hEdgeList_mem e).mp he) with ⟨Θ, hΘmc, hΘcov, hΘlen⟩
  have htot : G.IsTotalMulticycle Θ :=
    ⟨hΘmc, fun e he ↦ hΘcov e ((hEdgeList_mem e).mpr he)⟩
  rcases euler_lemma G hsc htot with ⟨s, θ, hcyc, hpar⟩
  refine ⟨s, θ, hcyc, ?_⟩
  rw [G.length_eq_of_parikh_eq hcyc.1 hΘmc hpar, ← hEdgeList_len]
  exact hΘlen

end Papers.arxiv_2109_15171
