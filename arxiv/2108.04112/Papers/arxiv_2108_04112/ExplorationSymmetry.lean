module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.BalancedMatching

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exploration Process and Partial-Matching Fiber Symmetry

Breadth-first exploration process `(R_l, A_l, U_l)` and exact partial-matching fiber symmetry on
macroscopically balanced matchings for Ivan Kryven and Rik Versendaal, *Giant component in the
configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. **BFS exploration `(R_l, A_l, U_l)`**: `initAOfVertex`, `initUOfVertex`, `explorationNext`,
   `explorationTriple`, `explorationR`, `explorationA`, `explorationU`, `explorationExposed`,
   `totalActiveNorm`, `explorationA_eq_empty_of_ge_card`, `biUnion_explorationR_eq_componentFinset`.
2. **Fiber symmetry**: `AgreesOn`, `unexposedComp`, `unexposedDest`, conjugation invariance,
   `compartmentModelMeasure_real_agreesOn_bal_apply_eq`, `card_unexposedDest_mul_measureReal_mem`,
   `compartmentModelMeasure_real_agreesOn_bal_dest_eq`, `_ge`, and `_le`.
3. **Sequential disjoint-set bound**: `agreesOn_bal_no_edge_le_exp`.

## Source correspondence & errata
`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4, Subsection 4.1 ``). Errata: None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. BFS exploration process `(R_l, A_l, U_l)` -/

/-- Initial active compartment family `{v}` in compartment `v.1` and `∅` elsewhere. -/
def initAOfVertex {d k m : ℕ} (v : CompartmentVertex d k m) (i : CompartmentIdx d k) :
    Finset (CompartmentVertex d k m) := if i = v.1 then {v} else ∅
theorem initAOfVertex_def {d k m : ℕ} (v : CompartmentVertex d k m) (i : CompartmentIdx d k) :
    initAOfVertex v i = if i = v.1 then {v} else ∅ := by rfl
@[simp, grind =] theorem mem_initAOfVertex {d k m : ℕ} {v w : CompartmentVertex d k m}
    {i : CompartmentIdx d k} : w ∈ initAOfVertex v i ↔ i = v.1 ∧ w = v := by
  rw [initAOfVertex_def]; split_ifs with h <;> simp [h]
private lemma initAOfVertex_sub {d k m : ℕ} (v : CompartmentVertex d k m) (i : CompartmentIdx d k) :
    initAOfVertex v i ⊆ compartmentFinset d k m i := fun _ hw ↦ by
  rw [mem_initAOfVertex] at hw; rw [mem_compartmentFinset, hw.2, hw.1]
/-- Initial unseen compartment family `C_i \ {v}`. -/
def initUOfVertex {d k m : ℕ} (v : CompartmentVertex d k m) (i : CompartmentIdx d k) :
    Finset (CompartmentVertex d k m) := compartmentFinset d k m i \ initAOfVertex v i
theorem initUOfVertex_def {d k m : ℕ} (v : CompartmentVertex d k m) (i : CompartmentIdx d k) :
    initUOfVertex v i = compartmentFinset d k m i \ initAOfVertex v i := by rfl
@[simp, grind =] theorem mem_initUOfVertex {d k m : ℕ} {v w : CompartmentVertex d k m}
    {i : CompartmentIdx d k} : w ∈ initUOfVertex v i ↔ w.1 = i ∧ w ≠ v := by
  rw [initUOfVertex_def, Finset.mem_sdiff, mem_compartmentFinset, mem_initAOfVertex]
  exact ⟨fun ⟨h, n⟩ ↦ ⟨h, fun e ↦ n ⟨(e ▸ h).symm, e⟩⟩, fun ⟨h, e⟩ ↦ ⟨h, (e ·.2)⟩⟩

section BFS
variable {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
  (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
  (initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m))
local notation "CompFam" => CompartmentIdx d k → Finset (CompartmentVertex d k m)

/-- One-step update `(R, A, U) ↦ (R ∪ A, A', U \ A')` of the BFS exploration process. -/
noncomputable def explorationNext (state : CompFam × CompFam × CompFam) :
    CompFam × CompFam × CompFam :=
  let A' := fun i ↦ @Finset.filter _ (fun w ↦ ∃ j, ∃ u ∈ state.2.1 j,
    (toCompartmentGraph σ).Adj u w) (Classical.decPred _) (state.2.2 i)
  (fun i ↦ state.1 i ∪ state.2.1 i, A', fun i ↦ state.2.2 i \ A' i)
theorem explorationNext_def (state : CompFam × CompFam × CompFam) :
    explorationNext σ state =
      let A' := fun i ↦ @Finset.filter _ (fun w ↦ ∃ j, ∃ u ∈ state.2.1 j,
        (toCompartmentGraph σ).Adj u w) (Classical.decPred _) (state.2.2 i)
      (fun i ↦ state.1 i ∪ state.2.1 i, A', fun i ↦ state.2.2 i \ A' i) := by rfl
/-- Recursive triple `(R_l, A_l, U_l)` of the BFS exploration process. -/
noncomputable def explorationTriple : ℕ → CompFam × CompFam × CompFam
  | 0 => (initR, initA, fun i ↦ compartmentFinset d k m i \ (initR i ∪ initA i))
  | l + 1 => explorationNext σ (explorationTriple l)
theorem explorationTriple_zero : explorationTriple σ initR initA 0 =
    (initR, initA, fun i ↦ compartmentFinset d k m i \ (initR i ∪ initA i)) := by rfl
theorem explorationTriple_succ (l : ℕ) : explorationTriple σ initR initA (l + 1) =
    explorationNext σ (explorationTriple σ initR initA l) := by rfl
/-- Explored vertex family `R_l`. -/
noncomputable def explorationR (l : ℕ) : CompFam := (explorationTriple σ initR initA l).1
theorem explorationR_def (l : ℕ) :
    explorationR σ initR initA l = (explorationTriple σ initR initA l).1 := by rfl
/-- Active vertex family `A_l`. -/
noncomputable def explorationA (l : ℕ) : CompFam := (explorationTriple σ initR initA l).2.1
theorem explorationA_def (l : ℕ) :
    explorationA σ initR initA l = (explorationTriple σ initR initA l).2.1 := by rfl
/-- Unseen vertex family `U_l`. -/
noncomputable def explorationU (l : ℕ) : CompFam := (explorationTriple σ initR initA l).2.2
theorem explorationU_def (l : ℕ) :
    explorationU σ initR initA l = (explorationTriple σ initR initA l).2.2 := by rfl
/-- Exposed vertex family `R_l(i) ∪ A_l(i)`. -/
noncomputable def explorationExposed (l : ℕ) (i : CompartmentIdx d k) :
    Finset (CompartmentVertex d k m) :=
  explorationR σ initR initA l i ∪ explorationA σ initR initA l i
theorem explorationExposed_def (l : ℕ) (i : CompartmentIdx d k) :
    explorationExposed σ initR initA l i =
      explorationR σ initR initA l i ∪ explorationA σ initR initA l i := by rfl
@[simp] theorem explorationR_zero : explorationR σ initR initA 0 = initR := by rfl
@[simp] theorem explorationA_zero : explorationA σ initR initA 0 = initA := by rfl
@[simp] theorem explorationU_zero : explorationU σ initR initA 0 =
    fun i ↦ compartmentFinset d k m i \ (initR i ∪ initA i) := by rfl
theorem explorationU_zero_of_vertex (v : CompartmentVertex d k m) :
    explorationU σ (fun _ ↦ ∅) (initAOfVertex v) 0 = initUOfVertex v := by
  ext i w; simp [initUOfVertex_def]
@[simp] theorem explorationR_succ (l : ℕ) (i : CompartmentIdx d k) :
    explorationR σ initR initA (l + 1) i =
      explorationR σ initR initA l i ∪ explorationA σ initR initA l i := by rfl
@[simp] theorem explorationA_succ (l : ℕ) (i : CompartmentIdx d k) :
    explorationA σ initR initA (l + 1) i =
      @Finset.filter _ (fun w ↦ ∃ j, ∃ u ∈ explorationA σ initR initA l j,
        (toCompartmentGraph σ).Adj u w) (Classical.decPred _)
        (explorationU σ initR initA l i) := by rfl
@[simp] theorem explorationU_succ (l : ℕ) (i : CompartmentIdx d k) :
    explorationU σ initR initA (l + 1) i =
      explorationU σ initR initA l i \ explorationA σ initR initA (l + 1) i := by rfl

theorem explorationExposed_disjoint_explorationU (l : ℕ) (i : CompartmentIdx d k) :
    Disjoint (explorationExposed σ initR initA l i) (explorationU σ initR initA l i) := by
  induction l with
  | zero => simp [explorationExposed_def, disjoint_sdiff_self_right]
  | succ l ih =>
    rw [explorationExposed_def, explorationR_succ, explorationU_succ, Finset.disjoint_union_left]
    exact ⟨ih.mono_right Finset.sdiff_subset, disjoint_sdiff_self_right⟩
theorem explorationR_mono {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) (i : CompartmentIdx d k) :
    explorationR σ initR initA l₁ i ⊆ explorationR σ initR initA l₂ i := by
  induction hle with
  | refl => rfl
  | step _ ih => exact ih.trans (explorationR_succ σ initR initA _ i ▸ Finset.subset_union_left)
theorem explorationExposed_mono {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) (i : CompartmentIdx d k) :
    explorationExposed σ initR initA l₁ i ⊆ explorationExposed σ initR initA l₂ i := by
  induction hle with
  | refl => rfl
  | step _ ih =>
    refine ih.trans ?_; rw [explorationExposed_def, explorationExposed_def, explorationR_succ]
    exact Finset.subset_union_left
end BFS

section
variable {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
@[simp, grind =] theorem mem_explorationExposed {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)}
    {l : ℕ} {i : CompartmentIdx d k} {w : CompartmentVertex d k m} :
    w ∈ explorationExposed σ initR initA l i ↔
      w ∈ explorationR σ initR initA l i ∨ w ∈ explorationA σ initR initA l i := by
  rw [explorationExposed_def, Finset.mem_union]
theorem mem_explorationA_succ {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)}
    {l : ℕ} {i : CompartmentIdx d k} {w : CompartmentVertex d k m} :
    w ∈ explorationA σ initR initA (l + 1) i ↔ w ∈ explorationU σ initR initA l i ∧
      ∃ j, ∃ u ∈ explorationA σ initR initA l j, (toCompartmentGraph σ).Adj u w := by
  rw [explorationA_succ]; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
theorem explorationR_disjoint_explorationA (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    {initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)}
    (hdisj : ∀ i, Disjoint (initR i) (initA i)) (l : ℕ) (i : CompartmentIdx d k) :
    Disjoint (explorationR σ initR initA l i) (explorationA σ initR initA l i) := by
  cases l with
  | zero => exact hdisj i
  | succ l =>
    exact (explorationExposed_disjoint_explorationU σ initR initA l i).mono_right
      fun _ hw ↦ (mem_explorationA_succ.mp hw).1
theorem explorationExposed_union_explorationU (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    {initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)}
    (hR : ∀ i, initR i ⊆ compartmentFinset d k m i)
    (hA : ∀ i, initA i ⊆ compartmentFinset d k m i) (l : ℕ) (i : CompartmentIdx d k) :
    explorationExposed σ initR initA l i ∪ explorationU σ initR initA l i =
      compartmentFinset d k m i := by
  induction l with
  | zero => simpa [explorationExposed_def] using
      Finset.union_sdiff_of_subset (Finset.union_subset (hR i) (hA i))
  | succ l ih =>
    rw [explorationExposed_def, explorationR_succ, explorationU_succ, Finset.union_assoc,
      Finset.union_sdiff_of_subset (fun _ hw ↦ (mem_explorationA_succ.mp hw).1),
      ← explorationExposed_def, ih]
end

section BFSFinite
variable {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}

/-- Total active count `‖A_l‖ = ∑ i, |A_l(i)|`. -/
noncomputable def totalActiveNorm (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)) (l : ℕ) : ℕ :=
  ∑ i : CompartmentIdx d k, #(explorationA σ initR initA l i)
theorem totalActiveNorm_def (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m)) (l : ℕ) :
    totalActiveNorm σ initR initA l =
      ∑ i : CompartmentIdx d k, #(explorationA σ initR initA l i) := by rfl

theorem explorationExposed_subset_componentFinset (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) (l : ℕ) (i : CompartmentIdx d k) :
    explorationExposed σ (fun _ ↦ ∅) (initAOfVertex v) l i ⊆ componentFinset σ v := by
  induction l generalizing i with
  | zero =>
    intro w hw; simp only [mem_explorationExposed, explorationR_zero, explorationA_zero,
      Finset.notMem_empty, mem_initAOfVertex, false_or] at hw
    exact hw.2 ▸ self_mem_componentFinset σ v
  | succ l ih =>
    intro w hw; rw [explorationExposed_def, explorationR_succ, Finset.mem_union] at hw
    rcases hw with h | h; · exact ih i h
    obtain ⟨-, j, u, hu, _, he⟩ := mem_explorationA_succ.mp h
    exact mem_componentFinset.mpr
      ((mem_componentFinset.mp (ih j (Finset.mem_union_right _ hu))).trans he.reachable)
theorem explorationR_subset_componentFinset (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) (l : ℕ) (i : CompartmentIdx d k) :
    explorationR σ (fun _ ↦ ∅) (initAOfVertex v) l i ⊆ componentFinset σ v :=
  Finset.Subset.trans Finset.subset_union_left (explorationExposed_subset_componentFinset σ v l i)
theorem explorationA_subset_componentFinset (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) (l : ℕ) (i : CompartmentIdx d k) :
    explorationA σ (fun _ ↦ ∅) (initAOfVertex v) l i ⊆ componentFinset σ v :=
  Finset.Subset.trans Finset.subset_union_right (explorationExposed_subset_componentFinset σ v l i)

/-- On any finite compartment graph (`[NeZero k]`), `A_l` vanishes for all `l ≥ k ^ d * m`. -/
theorem explorationA_eq_empty_of_ge_card (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) {l : ℕ} (hl : k ^ d * m ≤ l) (i : CompartmentIdx d k) :
    explorationA σ (fun _ ↦ ∅) (initAOfVertex v) l i = ∅ := by
  let initR : CompartmentIdx d k → Finset (CompartmentVertex d k m) := fun _ ↦ ∅
  let initA := initAOfVertex v
  have hdisj : ∀ c, Disjoint (initR c) (initA c) := fun _ ↦ Finset.disjoint_empty_left _
  have hprev : ∀ {l₀ l'}, (∀ c, explorationA σ initR initA l₀ c = ∅) → l₀ ≤ l' →
      ∀ c, explorationA σ initR initA l' c = ∅ := fun hemp hle c ↦ by
    induction hle generalizing c with | refl => exact hemp c | step _ ih => ext w; simp [ih]
  have hsum_le : ∀ r, (∑ c, #(explorationR σ initR initA r c)) +
      totalActiveNorm σ initR initA r ≤ k ^ d * m := fun r ↦ by
    rw [totalActiveNorm_def, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by simp :
      ∑ c : CompartmentIdx d k, #(compartmentFinset d k m c) = k ^ d * m)
    rw [← Finset.card_union_of_disjoint (explorationR_disjoint_explorationA σ hdisj r c),
      ← explorationExposed_def]
    exact Finset.card_le_card ((explorationExposed_union_explorationU σ
      (fun _ ↦ Finset.empty_subset _) (initAOfVertex_sub v) r c) ▸ Finset.subset_union_left)
  by_contra hne
  have hpos : ∀ r ≤ k ^ d * m, 0 < totalActiveNorm σ initR initA r := fun r hr ↦
    Nat.pos_of_ne_zero fun h0 ↦ hne (hprev (fun c ↦ Finset.card_eq_zero.mp
      (Finset.sum_eq_zero_iff.mp h0 c (Finset.mem_univ c))) (hr.trans hl) i)
  have hR_ge : ∀ r ≤ k ^ d * m, r ≤ ∑ c, #(explorationR σ initR initA r c) := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := hpos r (Nat.le_of_succ_le hr); have h2 := ih (Nat.le_of_succ_le hr)
      have hsucc : ∑ c, #(explorationR σ initR initA (r + 1) c) =
          (∑ c, #(explorationR σ initR initA r c)) + totalActiveNorm σ initR initA r := by
        rw [totalActiveNorm_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [explorationR_succ,
          Finset.card_union_of_disjoint (explorationR_disjoint_explorationA σ hdisj r c)]
      omega
  have := hR_ge (k ^ d * m) le_rfl; have := hsum_le (k ^ d * m)
  have := hpos (k ^ d * m) le_rfl; omega

/-- Existence form of BFS exploration termination on finite compartment graphs. -/
theorem exists_explorationA_eq_empty (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) :
    ∃ l ≤ k ^ d * m, ∀ i, explorationA σ (fun _ ↦ ∅) (initAOfVertex v) l i = ∅ :=
  ⟨k ^ d * m, le_rfl, explorationA_eq_empty_of_ge_card σ v le_rfl⟩

/-- Whenever `A_l` vanishes across all compartments, `⋃ i, R_l(i) = componentFinset σ v`. -/
theorem biUnion_explorationR_eq_componentFinset {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {v : CompartmentVertex d k m} {l : ℕ}
    (hempty : ∀ i, explorationA σ (fun _ ↦ ∅) (initAOfVertex v) l i = ∅) :
    Finset.univ.biUnion (explorationR σ (fun _ ↦ ∅) (initAOfVertex v) l) =
      componentFinset σ v := by
  let initR : CompartmentIdx d k → Finset (CompartmentVertex d k m) := fun _ ↦ ∅
  let initA := initAOfVertex v
  have hmemR : ∀ l' i u, u ∈ explorationR σ initR initA l' i ↔
      ∃ r < l', u ∈ explorationA σ initR initA r i := fun l' i u ↦ by
    induction l' with
    | zero => simp [initR]
    | succ l' ih =>
      rw [explorationR_succ, Finset.mem_union, ih]
      exact ⟨fun h ↦ h.elim (fun ⟨r, hr, hu⟩ ↦ ⟨r, Nat.lt_succ_of_lt hr, hu⟩)
          (fun hu ↦ ⟨l', Nat.lt_succ_self l', hu⟩), fun ⟨r, hr, hu⟩ ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun h ↦ .inl ⟨r, h, hu⟩) (fun e ↦ .inr (e ▸ hu))⟩
  refine Finset.Subset.antisymm (fun w hw ↦ let ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    explorationR_subset_componentFinset σ v l i hwi) ?_
  have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun hlz ↦ by
    subst hlz; exact Finset.notMem_empty v (hempty v.1 ▸ (by simp))
  let S := Finset.univ.biUnion (explorationR σ initR initA l)
  have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _,
    explorationR_mono σ initR initA hl_pos v.1 (by simp [initA])⟩
  have hclosed : ∀ u w, u ∈ S → (toCompartmentGraph σ).Adj u w → w ∈ S := fun u w hu hadj ↦ by
    obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp hu; obtain ⟨r, hr, hur⟩ := (hmemR l i u).mp hui
    have hwc := mem_compartmentFinset.mpr (rfl : w.1 = w.1)
    rw [← explorationExposed_union_explorationU σ (fun _ ↦ Finset.empty_subset _)
      (initAOfVertex_sub v) r w.1, Finset.mem_union] at hwc
    refine Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_univ _, hwc.elim (fun h ↦
      explorationR_mono σ initR initA hr w.1 (by rwa [explorationR_succ, ← explorationExposed_def]))
      fun hu ↦ ?_⟩
    have hn := mem_explorationA_succ.mpr ⟨hu, i, u, hur, hadj⟩
    exact (Nat.lt_or_eq_of_le hr).elim (fun hlt ↦ explorationR_mono σ initR initA hlt w.1
      (explorationR_succ σ initR initA (r + 1) w.1 ▸ Finset.mem_union_right _ hn))
      fun e ↦ (Finset.notMem_empty w (hempty w.1 ▸ e ▸ hn)).elim
  have hwalk : ∀ {u w}, (toCompartmentGraph σ).Walk u w → u ∈ S → w ∈ S := fun p hu ↦ by
    induction p with | nil => exact hu | cons _ hl _ ih => exact ih (hclosed _ _ hu ⟨_, hl⟩)
  exact fun w hw ↦ let ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (mem_componentFinset.mp hw); hwalk p hvS
end BFSFinite

/-! ### 2. Partial-matching fiber symmetry on `IsMacroBalancedMatching` -/

/-- Agreement predicate `σ h = f h` for all `h ∈ A`. -/
def AgreesOn {α β : Type*} (A : Finset α) (f σ : α → β) : Prop := ∀ h ∈ A, σ h = f h
theorem agreesOn_def {α β : Type*} (A : Finset α) (f σ : α → β) :
    AgreesOn A f σ = (∀ h ∈ A, σ h = f h) := by rfl
@[simp, grind =] theorem agreesOn_iff {α β : Type*} {A : Finset α} {f σ : α → β} :
    AgreesOn A f σ ↔ ∀ h ∈ A, σ h = f h := by rfl
/-- Decidability of `AgreesOn A f σ`. -/
instance instDecidableAgreesOn {α β : Type*} [DecidableEq β] (A : Finset α) (f σ : α → β) :
    Decidable (AgreesOn A f σ) := decidable_of_iff' _ agreesOn_iff

private lemma conj_iff_of_compartmentPreserving {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (P : Equiv.Perm (SimpleGraph.HalfEdge deg) → Prop)
    (hstep : ∀ {σ₀ π₀ : Equiv.Perm (SimpleGraph.HalfEdge deg)}, (∀ h, (π₀ h).1.1 = h.1.1) →
      (∀ h, (π₀.symm h).1.1 = h.1.1) → P σ₀ → P (π₀ * σ₀ * π₀⁻¹))
    {σ π : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hπ : ∀ h, (π h).1.1 = h.1.1) :
    P (π * σ * π⁻¹) ↔ P σ :=
  have hπs : ∀ h, (π.symm h).1.1 = h.1.1 := fun h ↦ by simpa using (hπ (π.symm h)).symm
  ⟨fun h ↦ by
    have hi := hstep hπs (fun h ↦ by simpa using hπ h) h
    rwa [show π.symm * (π * σ * π⁻¹) * (π.symm)⁻¹ = σ by
      change π⁻¹ * (π * σ * π⁻¹) * (π⁻¹)⁻¹ = σ; group] at hi, hstep hπ hπs⟩
private lemma isAllowedPartialMatching_conj {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ π : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hπ : ∀ h, (π h).1.1 = h.1.1) :
    IsAllowedPartialMatching (π * σ * π⁻¹) ↔ IsAllowedPartialMatching σ :=
  conj_iff_of_compartmentPreserving _ (fun {σ₀ π₀} hπ₀ hπ₀s hσ₀ ↦
    isAllowedPartialMatching_iff.mpr ⟨fun h ↦ by
      change π₀ (σ₀ (π₀.symm (π₀ (σ₀ (π₀.symm h))))) = h
      rw [π₀.symm_apply_apply, (isAllowedPartialMatching_iff.mp hσ₀).1, π₀.apply_symm_apply],
    fun h hne ↦ by
      have := (isAllowedPartialMatching_iff.mp hσ₀).2 (π₀.symm h) fun e ↦
        hne (by change π₀ (σ₀ (π₀.symm h)) = h; simp [e])
      change AreAllowedCompartments h.1.1 (π₀ (σ₀ (π₀.symm h))).1.1; rwa [hπ₀, ← hπ₀s h]⟩) hπ
/-- Conjugating `σ` by a compartment-preserving half-edge permutation `π` preserves
`IsMaximalAllowedMatching`. -/
theorem isMaximalAllowedMatching_conj_of_compartmentPreserving {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {σ π : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hπ : ∀ h, (π h).1.1 = h.1.1) :
    IsMaximalAllowedMatching (π * σ * π⁻¹) ↔ IsMaximalAllowedMatching σ := by
  refine conj_iff_of_compartmentPreserving _ (fun {σ₀ π₀} hπ₀ hπ₀s hσ₀ ↦ ?_) hπ
  rw [isMaximalAllowedMatching_iff] at hσ₀ ⊢
  refine ⟨(isAllowedPartialMatching_conj hπ₀).mpr hσ₀.1, fun h₁ h₂ hf₁ hf₂ hall ↦ ?_⟩
  have hf (h) (hf : (π₀ * σ₀ * π₀⁻¹) h = h) : σ₀ (π₀.symm h) = π₀.symm h :=
    π₀.injective (by simpa [Equiv.Perm.mul_apply] using hf)
  exact hσ₀.2 _ _ (hf h₁ hf₁) (hf h₂ hf₂) (by
    simpa [areAllowedHalfEdges_iff, π₀.symm.injective.ne_iff, hπ₀s] using hall)
/-- Conjugating `σ` by `Equiv.swap u v` with `u, v ∉ A` preserves `AgreesOn A f σ` when
`f '' A ⊆ A`. -/
theorem agreesOn_conj_of_swap {α : Type*} [DecidableEq α] {A : Finset α} {f : α → α}
    {σ : Equiv.Perm α} {u v : α} (hu : u ∉ A) (hv : v ∉ A) (hfA : ∀ h ∈ A, f h ∈ A) :
    AgreesOn A f (Equiv.swap u v * σ * (Equiv.swap u v)⁻¹) ↔ AgreesOn A f σ := by
  simp only [agreesOn_iff]; refine forall₂_congr fun h hh ↦ ?_
  have hs : ∀ x ∈ A, Equiv.swap u v x = x := fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun e ↦ hu (e ▸ hx)) (fun e ↦ hv (e ▸ hx))
  change Equiv.swap u v (σ (Equiv.swap u v h)) = f h ↔ σ h = f h
  have hfix := hs (f h) (hfA h hh); rw [hs h hh]
  exact ⟨fun e ↦ (Equiv.swap u v).injective (e.trans hfix.symm), fun e ↦ by rw [e, hfix]⟩

private lemma swap_compartmentPreserving {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {u v : SimpleGraph.HalfEdge deg} {j : CompartmentIdx d k} (hu : u.1.1 = j) (hv : v.1.1 = j) :
    ∀ h, (Equiv.swap u v h).1.1 = h.1.1 := fun h ↦ by
  by_cases h1 : h = u <;> by_cases h2 : h = v <;> simp [Equiv.swap_apply_def, h1, h2, hu, hv]
private lemma inv_notMem_of_agreesOn {α : Type*} {A : Finset α} {f : α → α} {σ : Equiv.Perm α}
    (hinv : Function.Involutive σ) (hagr : AgreesOn A f σ) (hfA : ∀ h ∈ A, f h ∈ A)
    {h' : α} (hh' : h' ∉ A) : σ h' ∉ A :=
  fun hm ↦ hh' (((hinv h').symm.trans (hagr (σ h') hm)) ▸ hfA (σ h') hm)
private lemma measureReal_biUnion_discrete {α ι : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Set α) (hd : (↑s : Set ι).PairwiseDisjoint f) :
    μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) :=
  measureReal_biUnion_finset hd (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
private lemma sum_indicator_mul_le {α : Type*} [Fintype α] (E : Set α) (g₁ g₂ p : α → ℝ)
    (hp : ∀ σ, 0 ≤ p σ) (h : ∀ σ ∈ E, g₁ σ ≤ g₂ σ) :
    ∑ σ, E.indicator (fun σ ↦ g₁ σ * p σ) σ ≤ ∑ σ, E.indicator (fun σ ↦ g₂ σ * p σ) σ := by
  classical exact Finset.sum_le_sum fun σ _ ↦ if hσ : σ ∈ E then
    (by simpa [hσ] using mul_le_mul_of_nonneg_right (h σ hσ) (hp σ)) else (by simp [hσ])

section ModelSymmetry
variable {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
local notation "HE" => SimpleGraph.HalfEdge deg

private abbrev balSet (θ : ℝ) (A : Finset HE) (f : HE → HE) : Set (Equiv.Perm HE) :=
  {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ}
private abbrev balEv (θ : ℝ) (A : Finset HE) (f : HE → HE) (P : Equiv.Perm HE → Prop) :
    Set (Equiv.Perm HE) := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ P σ}

/-- Unexposed half-edges in compartment `i` outside `A`. -/
def unexposedComp (A : Finset (SimpleGraph.HalfEdge deg)) (i : CompartmentIdx d k) :
    Finset (SimpleGraph.HalfEdge deg) :=
  Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ h ∉ A)
theorem unexposedComp_def (A : Finset (SimpleGraph.HalfEdge deg)) (i : CompartmentIdx d k) :
    unexposedComp A i =
      Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦ h.1.1 = i ∧ h ∉ A) := by rfl
@[simp, grind =] theorem mem_unexposedComp {A : Finset (SimpleGraph.HalfEdge deg)}
    {i : CompartmentIdx d k} {h : SimpleGraph.HalfEdge deg} :
    h ∈ unexposedComp A i ↔ h.1.1 = i ∧ h ∉ A := by simp [unexposedComp_def]

/-- Unexposed candidate partner half-edges in `j` outside `A` and distinct from `h'`. -/
def unexposedDest (A : Finset (SimpleGraph.HalfEdge deg)) (h' : SimpleGraph.HalfEdge deg)
    (j : CompartmentIdx d k) : Finset (SimpleGraph.HalfEdge deg) :=
  Finset.univ.filter (fun u : SimpleGraph.HalfEdge deg ↦ u.1.1 = j ∧ u ∉ A ∧ u ≠ h')
theorem unexposedDest_def (A : Finset (SimpleGraph.HalfEdge deg)) (h' : SimpleGraph.HalfEdge deg)
    (j : CompartmentIdx d k) : unexposedDest A h' j = Finset.univ.filter
      (fun u : SimpleGraph.HalfEdge deg ↦ u.1.1 = j ∧ u ∉ A ∧ u ≠ h') := by rfl
@[simp, grind =] theorem mem_unexposedDest {A : Finset (SimpleGraph.HalfEdge deg)}
    {h' u : SimpleGraph.HalfEdge deg} {j : CompartmentIdx d k} :
    u ∈ unexposedDest A h' j ↔ u.1.1 = j ∧ u ∉ A ∧ u ≠ h' := by simp [unexposedDest_def]

private lemma bal_inv {θ : ℝ} {σ : Equiv.Perm HE} (hbal : IsMacroBalancedMatching deg θ σ) :
    Function.Involutive σ := (isAllowedPartialMatching_iff.mp
  (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1).1
private lemma card_filter_comp_le (S : Finset HE) (c : CompartmentIdx d k)
    (hS : ∀ u ∈ S, u.1.1 = c) : (#S : ℝ) ≤ 2 * halfTotalDeg deg c := by
  rw [← card_halfEdge_compartment_eq deg c]
  exact Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ by simp [hS u hu])

/-- Conjugating `σ` by a compartment-preserving half-edge permutation `π` preserves
`IsMacroBalancedMatching deg θ`. -/
theorem isMacroBalancedMatching_conj_of_compartmentPreserving {θ : ℝ}
    {σ π : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hπ : ∀ h, (π h).1.1 = h.1.1) :
    IsMacroBalancedMatching deg θ (π * σ * π⁻¹) ↔ IsMacroBalancedMatching deg θ σ := by
  simp only [isMacroBalancedMatching_iff,
    isMaximalAllowedMatching_conj_of_compartmentPreserving hπ,
    directedStubCount_conj_of_compartmentPreserving hπ]

private lemma measureReal_map_conj_eq {π : Equiv.Perm HE} (hπ : ∀ h, (π h).1.1 = h.1.1)
    (S : Set (Equiv.Perm HE)) : (compartmentModelMeasure deg).real S =
      (compartmentModelMeasure deg).real ((fun σ ↦ π * σ * π⁻¹) ⁻¹' S) := by
  rw [← congrArg (fun μ : Measure _ ↦ μ.real S)
    (compartmentModelMeasure_map_conj_of_compartmentPreserving hπ), measureReal_def,
    measureReal_def, Measure.map_apply Measurable.of_discrete .of_discrete]
private lemma measureReal_balEv_swap_eq {θ : ℝ} {A : Finset HE} {f : HE → HE} {u v : HE}
    {j : CompartmentIdx d k} (hu : u.1.1 = j) (hv : v.1.1 = j) (huA : u ∉ A) (hvA : v ∉ A)
    (hfA : ∀ h ∈ A, f h ∈ A) {P Q : Equiv.Perm HE → Prop}
    (hPQ : ∀ σ, P (Equiv.swap u v * σ * (Equiv.swap u v)⁻¹) ↔ Q σ) :
    (compartmentModelMeasure deg).real (balEv θ A f P) =
      (compartmentModelMeasure deg).real (balEv θ A f Q) := by
  have hπ := swap_compartmentPreserving hu hv; rw [measureReal_map_conj_eq hπ]; congr 1; ext σ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hPQ,
    isMacroBalancedMatching_conj_of_compartmentPreserving hπ, agreesOn_conj_of_swap huA hvA hfA]

/-- Exact destination-stub uniformity over `u, v ∈ unexposedDest A h' j`. -/
theorem compartmentModelMeasure_real_agreesOn_bal_apply_eq {θ : ℝ}
    {A : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    {h' u v : SimpleGraph.HalfEdge deg} {j : CompartmentIdx d k}
    (_hh' : h' ∉ A) (hfA : ∀ h ∈ A, f h ∈ A)
    (hu : u ∈ unexposedDest A h' j) (hv : v ∈ unexposedDest A h' j) :
    (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ σ h' = u} =
      (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ σ h' = v} := by
  obtain ⟨huj, huA, huh'⟩ := mem_unexposedDest.mp hu
  obtain ⟨hvj, hvA, hvh'⟩ := mem_unexposedDest.mp hv
  refine measureReal_balEv_swap_eq huj hvj huA hvA hfA fun σ ↦ ?_
  change Equiv.swap u v (σ (Equiv.swap u v h')) = u ↔ σ h' = v
  have hvu := Equiv.swap_apply_right u v; rw [Equiv.swap_apply_of_ne_of_ne huh'.symm hvh'.symm]
  exact ⟨fun e ↦ (Equiv.swap u v).injective (e.trans hvu.symm), fun e ↦ by rw [e, hvu]⟩

/-- Exact conditional proportion identity over `S ⊆ unexposedDest A h' j`. -/
theorem card_unexposedDest_mul_measureReal_mem {θ : ℝ}
    {A S : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    {h' : SimpleGraph.HalfEdge deg} {j : CompartmentIdx d k}
    (hh' : h' ∉ A) (hfA : ∀ h ∈ A, f h ∈ A) (hS : S ⊆ unexposedDest A h' j) :
    (#(unexposedDest A h' j) : ℝ) *
        (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ σ h' ∈ S} =
      (#S : ℝ) *
        (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧
            σ h' ≠ h' ∧ (σ h').1.1 = j} := by
  let μ := compartmentModelMeasure deg; let F := fun u : HE ↦ balEv θ A f (fun σ ↦ σ h' = u)
  have hdisj (T : Finset HE) : (↑T : Set HE).PairwiseDisjoint F :=
    fun _ _ _ _ huv ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.2.2.symm.trans h2.2.2)
  have hall : balEv θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j) =
      ⋃ u ∈ unexposedDest A h' j, F u := by
    ext σ; simp only [F, Set.mem_ofPred_eq, Set.mem_iUnion, mem_unexposedDest, exists_prop]
    exact ⟨fun ⟨hb, ha, hne, hj⟩ ↦ ⟨σ h', ⟨hj, inv_notMem_of_agreesOn (bal_inv hb) ha hfA hh',
      hne⟩, hb, ha, rfl⟩, fun ⟨u, ⟨hj, _, hne⟩, hb, ha, e⟩ ↦ ⟨hb, ha, e ▸ hne, e ▸ hj⟩⟩
  change (#(unexposedDest A h' j) : ℝ) * μ.real (balEv θ A f (fun σ ↦ σ h' ∈ S)) =
    (#S : ℝ) * μ.real (balEv θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j))
  rw [show balEv θ A f (fun σ ↦ σ h' ∈ S) = ⋃ u ∈ S, F u from by ext σ; simp [F, and_assoc],
    measureReal_biUnion_discrete μ S F (hdisj S), hall,
    measureReal_biUnion_discrete μ _ F (hdisj _), Finset.mul_sum, Finset.mul_sum]
  simp_rw [← nsmul_eq_mul, ← Finset.sum_const]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦
    compartmentModelMeasure_real_agreesOn_bal_apply_eq hh' hfA (hS hu) hv

/-- Exact source-stub symmetry across `h', h'' ∈ unexposedComp A i`. -/
theorem compartmentModelMeasure_real_agreesOn_bal_dest_eq {θ : ℝ}
    {A : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    {h' h'' : SimpleGraph.HalfEdge deg} {i j : CompartmentIdx d k}
    (hh' : h' ∈ unexposedComp A i) (hh'' : h'' ∈ unexposedComp A i)
    (hfA : ∀ h ∈ A, f h ∈ A) :
    (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ σ h' ≠ h' ∧ (σ h').1.1 = j} =
      (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧
          σ h'' ≠ h'' ∧ (σ h'').1.1 = j} := by
  obtain ⟨hi', hh'A⟩ := mem_unexposedComp.mp hh'; obtain ⟨hi'', hh''A⟩ := mem_unexposedComp.mp hh''
  refine measureReal_balEv_swap_eq hi' hi'' hh'A hh''A hfA fun σ ↦ ?_
  change (Equiv.swap h' h'' (σ (Equiv.swap h' h'' h')) ≠ h' ∧
    (Equiv.swap h' h'' (σ (Equiv.swap h' h'' h'))).1.1 = j) ↔ σ h'' ≠ h'' ∧ (σ h'').1.1 = j
  have hr := Equiv.swap_apply_right h' h''
  rw [Equiv.swap_apply_left, swap_compartmentPreserving hi' hi'']
  exact and_congr (not_congr ⟨fun e ↦ (Equiv.swap h' h'').injective (e.trans hr.symm),
    fun e ↦ by rw [e, hr]⟩) Iff.rfl

private lemma measureReal_eq_sum_fintype (S : Set (Equiv.Perm HE)) :
    (compartmentModelMeasure deg).real S =
      ∑ σ : Equiv.Perm HE, S.indicator (fun σ ↦ (compartmentModelPMF deg σ).toReal) σ := by
  classical rw [Measure.real, compartmentModelMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete, PMF.toOuterMeasure_apply,
    tsum_fintype, ENNReal.toReal_sum fun σ _ ↦ by
      by_cases hσ : σ ∈ S <;> simp [hσ, PMF.apply_ne_top]]
  exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : σ ∈ S <;> simp [hσ]

private lemma sum_measureReal_unexposedComp {θ : ℝ} {A : Finset HE} {f : HE → HE} {h' : HE}
    {i j : CompartmentIdx d k} (hh' : h' ∈ unexposedComp A i) (hfA : ∀ h ∈ A, f h ∈ A) :
    (#(unexposedComp A i) : ℝ) *
        (compartmentModelMeasure deg).real (balEv θ A f (fun σ ↦ σ h' ≠ h' ∧ (σ h').1.1 = j)) =
      ∑ σ : Equiv.Perm HE, (balSet θ A f).indicator (fun σ ↦
        (#((unexposedComp A i).filter (fun h ↦ σ h ≠ h ∧ (σ h).1.1 = j)) : ℝ) *
          (compartmentModelPMF deg σ).toReal) σ := by
  classical
  let D (x : HE) : Set (Equiv.Perm HE) := balEv θ A f (fun σ ↦ σ x ≠ x ∧ (σ x).1.1 = j)
  have hsum : (#(unexposedComp A i) : ℝ) * (compartmentModelMeasure deg).real (D h') =
      ∑ h'' ∈ unexposedComp A i, (compartmentModelMeasure deg).real (D h'') := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun h'' hh'' ↦
      (compartmentModelMeasure_real_agreesOn_bal_dest_eq hh'' hh' hfA).symm
  rw [hsum]; simp_rw [measureReal_eq_sum_fintype]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσE : σ ∈ balSet θ A f
  · simp only [D, Set.indicator_of_mem hσE, Set.indicator_apply, Set.mem_ofPred_eq,
      show ∀ x, (IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ σ x ≠ x ∧
        (σ x).1.1 = j) ↔ (σ x ≠ x ∧ (σ x).1.1 = j) from fun _ ↦ ⟨(·.2.2), (⟨hσE.1, hσE.2, ·⟩)⟩,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  · rw [Set.indicator_of_notMem hσE]
    exact Finset.sum_eq_zero fun x _ ↦
      Set.indicator_of_notMem (show σ ∉ D x from fun hm ↦ hσE ⟨hm.1, hm.2.1⟩) _

/-- Lower bound on the conditional probability of an unexposed stub `h' ∈ unexposedComp A i`
matching into an allowed compartment `j`. -/
theorem compartmentModelMeasure_real_agreesOn_bal_dest_ge {θ : ℝ}
    {A : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    {h' : SimpleGraph.HalfEdge deg} {i j : CompartmentIdx d k}
    (hh' : h' ∈ unexposedComp A i) (hfA : ∀ h ∈ A, f h ∈ A) (hij : AreAllowedCompartments i j) :
    ((1 - θ) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) -
        (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
          h.1.1 = i ∧ h ∈ A)) : ℝ)) / #(unexposedComp A i) *
        (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ≤
      (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧
          σ h' ≠ h' ∧ (σ h').1.1 = j} := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨h', hh'⟩)),
    mul_comm _ (#(unexposedComp A i) : ℝ), sum_measureReal_unexposedComp hh' hfA,
    measureReal_eq_sum_fintype, Finset.mul_sum]
  simp_rw [← Set.indicator_const_mul]
  refine sum_indicator_mul_le (balSet θ A f) _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) fun σ hσ ↦ ?_
  have hcard : (directedStubCount σ i j : ℝ) ≤
      (#((unexposedComp A i).filter (fun h ↦ σ h ≠ h ∧ (σ h).1.1 = j)) : ℝ) +
        (#(Finset.univ.filter (fun h : HE ↦ h.1.1 = i ∧ h ∈ A)) : ℝ) := by
    rw [directedStubCount_def]; exact_mod_cast (Finset.card_le_card fun h hh ↦ by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        mem_unexposedComp] at hh ⊢; tauto).trans (Finset.card_union_le _ _)
  linarith [(isMacroBalancedMatching_iff.mp hσ.1).2 i j hij]

/-- Upper bound on the conditional probability of an unexposed stub `h' ∈ unexposedComp A i`
matching into an allowed compartment `j` when `3 ≤ k`. -/
theorem compartmentModelMeasure_real_agreesOn_bal_dest_le (hk : 3 ≤ k) {θ : ℝ}
    {A : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    {h' : SimpleGraph.HalfEdge deg} {i j : CompartmentIdx d k}
    (hh' : h' ∈ unexposedComp A i) (hfA : ∀ h ∈ A, f h ∈ A) (hij : AreAllowedCompartments i j) :
    (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧
          σ h' ≠ h' ∧ (σ h').1.1 = j} ≤
      ((1 + 2 * (d : ℝ) * θ) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) /
          #(unexposedComp A i)) *
        (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨h', hh'⟩)),
    mul_comm _ (#(unexposedComp A i) : ℝ), sum_measureReal_unexposedComp hh' hfA,
    measureReal_eq_sum_fintype, Finset.mul_sum]
  simp_rw [← Set.indicator_const_mul]
  refine sum_indicator_mul_le (balSet θ A f) _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) fun σ hσ ↦ ?_
  refine le_trans (by
    rw [directedStubCount_def]; exact Nat.cast_le.mpr (Finset.card_le_card fun h hh ↦ by
      rw [Finset.mem_filter] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_unexposedComp.mp hh.1).1, hh.2⟩))
    (directedStubCount_le_of_isMacroBalancedMatching hk hσ.1 hij)

/-! ### 3. Sequential conditional disjoint-set connection bound -/

private lemma part_agreesOn_insert {θ : ℝ} {A' S_B : Finset HE} {f' : HE → HE}
    (hf'A' : ∀ x ∈ A', f' x ∈ A') {h : HE} (hhA' : h ∉ A') (P : Equiv.Perm HE → Prop)
    (hP : ∀ σ, IsMacroBalancedMatching deg θ σ → AgreesOn A' f' σ → P σ → σ h ∉ S_B) :
    let W := (Finset.univ \ A') \ S_B; let extA := fun w : HE ↦ insert h (insert w A')
    let extf := fun w x ↦ if x = h then w else if x = w then h else f' x
    balEv θ A' f' P = ⋃ w ∈ W, balEv θ (extA w) (extf w) P ∧
      (↑W : Set HE).PairwiseDisjoint (fun w ↦ balEv θ (extA w) (extf w) P) := by
  intro W extA extf
  refine ⟨?_, fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun σ h1 h2 ↦ hne ?_⟩
  · ext σ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hb, ha, hp⟩ ↦ ?_, fun ⟨w, hwW, hb, ha, hp⟩ ↦ ⟨hb, fun x hx ↦ ?_, hp⟩⟩
    · have hσh := inv_notMem_of_agreesOn (bal_inv hb) ha hf'A' hhA'
      refine ⟨σ h, by simp [W, hσh, hP σ hb ha hp], hb, fun x hx ↦ ?_, hp⟩
      simp only [extA, Finset.mem_insert] at hx; rcases hx with rfl | rfl | hxA'; · simp [extf]
      · by_cases h1 : σ h = h <;> simp [extf, h1, bal_inv hb h]
      · simp [extf, show x ≠ h from (hhA' <| · ▸ hxA'),
          show x ≠ σ h from (hσh <| · ▸ hxA'), ha x hxA']
    · have hwA' : w ∉ A' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwW).1).2
      simpa [extf, show x ≠ h from (hhA' <| · ▸ hx), show x ≠ w from (hwA' <| · ▸ hx)] using
        ha x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  · exact (by simpa [extf] using h1.2.1 h (Finset.mem_insert_self h _) : σ h = w₁).symm.trans
      (by simpa [extf] using h2.2.1 h (Finset.mem_insert_self h _))

private lemma agreesOn_bal_no_edge_aux {θ : ℝ} {A : Finset HE} {i j : CompartmentIdx d k}
    (hij : AreAllowedCompartments i j) {S_A S_B : Finset HE} (hdisj : Disjoint S_A S_B)
    (hSA : S_A ⊆ unexposedComp A i) (hSB : S_B ⊆ unexposedComp A j) (hSB_ne : S_B.Nonempty)
    (hc_nn : 0 ≤ 1 - θ) (hi_cap : (#(Finset.univ.filter (fun h : HE ↦ h.1.1 = i ∧ h ∈ A)) : ℝ) +
      2 * (#S_A : ℝ) ≤ (1 - θ) / (2 * (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)) :
    ∀ (n : ℕ) (A' : Finset HE) (f' : HE → HE), #(S_A \ A') = n → A ⊆ A' →
      (∀ x ∈ A', f' x ∈ A') → Disjoint A' S_B → #(A' \ A) ≤ 2 * (#S_A - #(S_A \ A')) →
      (compartmentModelMeasure deg).real (balEv θ A' f' (fun σ ↦ ∀ x ∈ S_A, σ x ∉ S_B)) ≤
        Real.exp (-((1 - θ) / (4 * (2 * (d : ℝ) + 1))) * (#(S_A \ A') : ℝ) * (#S_B : ℝ) /
            (2 * halfTotalDeg deg j)) *
          (compartmentModelMeasure deg).real (balSet θ A' f') := by
  let μ := compartmentModelMeasure deg; let cPair : ℝ := (1 - θ) / (4 * (2 * (d : ℝ) + 1))
  let pMin : ℝ := ((1 - θ) / (2 * (2 * (d : ℝ) + 1))) * (#S_B : ℝ) / (2 * halfTotalDeg deg j)
  have hcPair_nn : 0 ≤ cPair := div_nonneg hc_nn (by positivity)
  have hj_pos : 0 < 2 * halfTotalDeg deg j := (Nat.cast_pos.mpr (Finset.card_pos.mpr
    hSB_ne)).trans_le (card_filter_comp_le S_B j fun _ u ↦ (mem_unexposedComp.mp (hSB u)).1)
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A' f' hn hAA' hf'A' hdisjB hA'card
    by_cases hrem : S_A \ A' = ∅
    · rw [hrem]; simp only [Finset.card_empty, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div,
        Real.exp_zero, one_mul]; exact measureReal_mono fun _ hσ ↦ ⟨hσ.1, hσ.2.1⟩
    obtain ⟨h, hhSA⟩ := Finset.nonempty_iff_ne_empty.mpr hrem
    have hh_mem := Finset.mem_sdiff.mp hhSA; let W := (Finset.univ \ A') \ S_B
    let extA := fun w : HE ↦ insert h (insert w A')
    let extf := fun w x ↦ if x = h then w else if x = w then h else f' x
    let q : ℝ := -cPair * (#(S_A \ A') : ℝ) * (#S_B : ℝ) / (2 * halfTotalDeg deg j)
    obtain ⟨hpart_E, hdisj_E⟩ := part_agreesOn_insert (θ := θ) hf'A' hh_mem.2
      (fun σ ↦ ∀ x ∈ S_A, σ x ∉ S_B) (fun _ _ _ hno ↦ hno h hh_mem.1)
    obtain ⟨hpart_base, hdisj_base⟩ := part_agreesOn_insert (θ := θ) hf'A' hh_mem.2
      (fun σ ↦ σ h ∉ S_B) (fun _ _ _ hno ↦ hno)
    have hclean : ∀ w ∈ W, balEv θ (extA w) (extf w) (fun σ ↦ σ h ∉ S_B) =
        balSet θ (extA w) (extf w) := fun w hwW ↦ by
      ext σ; simp only [Set.mem_ofPred_eq]; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, (by simpa [extf] using h2 h (Finset.mem_insert_self h _) : σ h = w) ▸
          (Finset.mem_sdiff.mp hwW).2⟩⟩
    have hstep_ih : ∀ w ∈ W, μ.real (balEv θ (extA w) (extf w) (fun σ ↦ ∀ x ∈ S_A, σ x ∉ S_B)) ≤
        Real.exp (q + pMin) * μ.real (balSet θ (extA w) (extf w)) := fun w hwW ↦ by
      have hs : S_A \ extA w = ((S_A \ A').erase h).erase w := by
        simp only [extA]; rw [Finset.insert_comm, Finset.sdiff_insert, Finset.sdiff_insert]
      have hlt : #(S_A \ extA w) < n := by
        rw [← hn, hs]; exact Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem hhSA)
      have h_disj_w : Disjoint (extA w) S_B := Finset.disjoint_insert_left.mpr
        ⟨Finset.disjoint_left.mp hdisj hh_mem.1,
          Finset.disjoint_insert_left.mpr ⟨(Finset.mem_sdiff.mp hwW).2, hdisjB⟩⟩
      have hclosed_w : ∀ x ∈ extA w, extf w x ∈ extA w := fun x hx ↦ by
        dsimp only [extf]; split_ifs with h1 h2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self w A')
        · exact Finset.mem_insert_self h _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hf'A' x (by simpa [extA, h1, h2] using hx)))
      have hcard_w : #(extA w \ A) ≤ 2 * (#S_A - #(S_A \ extA w)) ∧
          #(S_A \ A') ≤ #(S_A \ extA w) + 2 := by
        have := (Finset.card_le_card (show extA w \ A ⊆ insert h (insert w (A' \ A)) from
          fun x hx ↦ by simp only [extA, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢; tauto)).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
        have := (Finset.card_erase_add_one hhSA).symm
        have := hs ▸ Finset.pred_card_le_card_erase (s := (S_A \ A').erase h) (a := w)
        have := hs ▸ Finset.card_erase_le (s := (S_A \ A').erase h) (a := w)
        have := Finset.card_le_card (Finset.sdiff_subset : S_A \ A' ⊆ S_A); omega
      refine (ih #(S_A \ extA w) hlt (extA w) (extf w) rfl (hAA'.trans fun _ hx ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hclosed_w h_disj_w
        hcard_w.1).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg)
      have hdiff : (q + pMin) - -cPair * (#(S_A \ extA w) : ℝ) * (#S_B : ℝ) /
          (2 * halfTotalDeg deg j) = cPair * (#S_B : ℝ) / (2 * halfTotalDeg deg j) *
          (#(S_A \ extA w) + 2 - #(S_A \ A')) := by simp only [q, pMin, cPair]; field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_w.2 :
        (#(S_A \ A') : ℝ) ≤ #(S_A \ extA w) + 2)
        (div_nonneg (mul_nonneg hcPair_nn (Nat.cast_nonneg #S_B)) hj_pos.le)]
    have hcomp_le : (#(Finset.univ.filter (fun x : HE ↦ x.1.1 = i ∧ x ∈ A')) : ℝ) ≤
        (#(Finset.univ.filter (fun x : HE ↦ x.1.1 = i ∧ x ∈ A)) : ℝ) + 2 * (#S_A : ℝ) := by
      exact_mod_cast (Finset.card_le_card (show Finset.univ.filter (fun x : HE ↦
        x.1.1 = i ∧ x ∈ A') ⊆ Finset.univ.filter (fun x : HE ↦ x.1.1 = i ∧ x ∈ A) ∪ (A' \ A)
        from fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hx ⊢; tauto)).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (hA'card.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))) _))
    have hbase_le : μ.real (balEv θ A' f' (fun σ ↦ σ h ∉ S_B)) ≤
        Real.exp (-pMin) * μ.real (balSet θ A' f') := by
      let E := balSet θ A' f'; let D_B := balEv θ A' f' (fun σ ↦ σ h ∈ S_B)
      have hh_un : h ∈ unexposedComp A' i :=
        mem_unexposedComp.mpr ⟨(mem_unexposedComp.mp (hSA hh_mem.1)).1, hh_mem.2⟩
      have hS_sub : S_B ⊆ unexposedDest A' h j := fun u hu ↦ mem_unexposedDest.mpr
        ⟨(mem_unexposedComp.mp (hSB hu)).1, Finset.disjoint_right.mp hdisjB hu,
          fun e ↦ Finset.disjoint_left.mp hdisj hh_mem.1 (e ▸ hu)⟩
      have hfrac_ge : (1 - θ) / (2 * (2 * (d : ℝ) + 1)) ≤ ((1 - θ) / (2 * (d : ℝ) + 1) *
          (2 * halfTotalDeg deg i) - (#(Finset.univ.filter (fun x : HE ↦
          x.1.1 = i ∧ x ∈ A')) : ℝ)) / #(unexposedComp A' i) := by
        have halg : (1 - θ) / (2 * (d : ℝ) + 1) * (2 * halfTotalDeg deg i) =
            2 * ((1 - θ) / (2 * (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)) := by
          field_simp [(show (0 : ℝ) < 2 * (d : ℝ) + 1 by positivity).ne']
        have h1 := mul_le_mul_of_nonneg_left (card_filter_comp_le (unexposedComp A' i) i
          fun _ x ↦ (mem_unexposedComp.mp x).1)
          (div_nonneg hc_nn (by positivity : (0 : ℝ) ≤ 2 * (2 * (d : ℝ) + 1)))
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨h, hh_un⟩))]
        linarith [hcomp_le.trans hi_cap]
      have hstep_prob : pMin * μ.real E ≤ μ.real D_B := by
        simp only [pMin]; rw [div_mul_eq_mul_div, div_le_iff₀ hj_pos]
        have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hfrac_ge
          measureReal_nonneg).trans (compartmentModelMeasure_real_agreesOn_bal_dest_ge hh_un
            hf'A' hij)) (Nat.cast_nonneg #S_B)
        have h2 := mul_le_mul_of_nonneg_left (card_filter_comp_le (unexposedDest A' h j) j
          fun _ u ↦ (mem_unexposedDest.mp u).1) (measureReal_nonneg : 0 ≤ μ.real D_B)
        linarith [card_unexposedDest_mul_measureReal_mem (deg := deg) (θ := θ) hh_mem.2 hf'A'
          hS_sub]
      rw [show balEv θ A' f' (fun σ ↦ σ h ∉ S_B) = E \ D_B from by
          ext σ; simp only [E, D_B, Set.mem_ofPred_eq, Set.mem_sdiff]; tauto,
        measureReal_sdiff (show D_B ⊆ E from fun _ hσ ↦ ⟨hσ.1, hσ.2.1⟩)
          .of_discrete (measure_ne_top _ _)]
      exact (show μ.real E - μ.real D_B ≤ (1 - pMin) * μ.real E by linarith).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-pMin)]) measureReal_nonneg)
    rw [hpart_E, measureReal_biUnion_discrete μ W _ hdisj_E]
    refine ((Finset.sum_le_sum hstep_ih).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_congr rfl (fun w hwW ↦ congrArg μ.real (hclean w hwW).symm),
        ← measureReal_biUnion_discrete μ W _ hdisj_base, ← hpart_base])).trans ?_
    refine (mul_le_mul_of_nonneg_left hbase_le (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; simp only [q, cPair, pMin]; field_simp; ring

/-- Non-asymptotic sequential conditional disjoint-set connection bound: conditioned on
`IsMacroBalancedMatching deg θ` and partial matching agreement `AgreesOn A f` (with
`f '' A ⊆ A`), the probability that no half-edge in `S_A` matches into `S_B` decays
exponentially in `#S_A * #S_B / (2 * halfTotalDeg deg j)`. -/
theorem agreesOn_bal_no_edge_le_exp {θ : ℝ} {A : Finset (SimpleGraph.HalfEdge deg)}
    {f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (hfA : ∀ h ∈ A, f h ∈ A) {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j)
    {S_A S_B : Finset (SimpleGraph.HalfEdge deg)}
    (hSA : S_A ⊆ unexposedComp A i) (hSB : S_B ⊆ unexposedComp A j) (hdisj : Disjoint S_A S_B)
    (hi_cap : (#(Finset.univ.filter (fun h : SimpleGraph.HalfEdge deg ↦
      h.1.1 = i ∧ h ∈ A)) : ℝ) + 2 * (#S_A : ℝ) ≤
      (1 - θ) / (2 * (2 * (d : ℝ) + 1)) * (2 * halfTotalDeg deg i)) :
    (compartmentModelMeasure deg).real
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ ∧ ∀ h ∈ S_A, σ h ∉ S_B} ≤
      Real.exp (-((1 - θ) / (4 * (2 * (d : ℝ) + 1))) * (#S_A : ℝ) * (#S_B : ℝ) /
          (2 * halfTotalDeg deg j)) *
        (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} := by
  rcases S_A.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩; · simp
  rcases S_B.eq_empty_or_nonempty with rfl | hSB_ne; · simp
  have hc_nn : 0 ≤ 1 - θ := by
    have hi_pos : 0 < 2 * halfTotalDeg deg i := card_halfEdge_compartment_eq deg i ▸
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨h₀, by simp [(mem_unexposedComp.mp (hSA hh₀)).1]⟩)
    by_contra hlt; linarith [mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (not_le.mp hlt)
      (by positivity : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1))) hi_pos,
      (by positivity : (0 : ℝ) ≤ #(Finset.univ.filter (fun h : HE ↦ h.1.1 = i ∧ h ∈ A)) +
        2 * #S_A)]
  have hsdiff : S_A \ A = S_A := Finset.sdiff_eq_self_iff_disjoint.mpr
    (Finset.disjoint_left.mpr fun x hxA hx_in ↦ (mem_unexposedComp.mp (hSA hxA)).2 hx_in)
  simpa only [hsdiff] using agreesOn_bal_no_edge_aux hij hdisj hSA hSB hSB_ne hc_nn hi_cap
    #(S_A \ A) A f rfl Finset.Subset.rfl hfA (Finset.disjoint_left.mpr fun x hxA hxB ↦
      (mem_unexposedComp.mp (hSB hxB)).2 hxA) (by simp)
end ModelSymmetry
end Papers.arxiv_2108_04112
