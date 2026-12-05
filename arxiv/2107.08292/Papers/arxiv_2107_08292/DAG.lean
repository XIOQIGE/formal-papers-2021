module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.Defs

import Mathlib.Tactic.Tauto

/-!
# Anti Tai Mappings on Directed Acyclic Graphs (Section 3.2)

This module formalizes Section 3.2 of *Anti Tai Mapping for Unordered Labeled Trees*
(`arXiv:2107.08292`) using `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) and
`Relation.Acyclic` (`Cslib.Foundations.Relation.Defs`):

- **Reachability partial order on DAGs**: `dagReach` (`Relation.ReflTransGen G.Adj`),
  `dagStrictReach` (`Relation.TransGen G.Adj`), `isPartialOrder_dagReach`, and
  `IsTopologicalOrdering`.
- **Observation 3.1 (`tm:DAG_lowerbound`, `main.tex:434-438`)**: `deltaDP` defines the grid
  dynamic program `δ(u_i, v_j)` along a chain DAG `G₁` and an arbitrary topological ordering
  `(v₁, ..., vₘ)` of a DAG `G₂`, and `dag_lowerbound` proves `δ(uₙ, v₁) ≤ maxWeightDagAntiTai`.
- **Observation 3.2 (`tm:DAG_antichain`, `main.tex:441-444`)**: `dagStrictProduct` defines the
  strict product DAG `G = (V₁ × V₂, E)` with `E = {((u, v), (u', v')) | u < u' ∧ v < v'}`,
  proves `G` is acyclic and transitively closed, proves
  `isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct`, and concludes `dag_antichain`:
  when `G₁` is linearly ordered (`u₁ < ... < uₙ`), the optimal anti Tai mapping weight equals
  the maximum weight of an antichain in `G`.
-/

public section

namespace Papers.arxiv_2107_08292

/-! ### DAG Reachability Order and Topological Orderings -/

section DagOrder

variable {V V₁ V₂ : Type*}

/-- Reflexive-transitive reachability relation `x ≤ y` in a directed graph `G`. -/
@[expose] def dagReach (G : Digraph V) : V → V → Prop :=
  Relation.ReflTransGen G.Adj

/-- Strict reachability relation `x < y` (existence of a nonempty directed path) in `G`. -/
@[expose] def dagStrictReach (G : Digraph V) : V → V → Prop :=
  Relation.TransGen G.Adj

/-- On an acyclic digraph (`Relation.Acyclic G.Adj`), `dagStrictReach G x y` holds iff
`dagReach G x y ∧ x ≠ y`. -/
theorem dagStrictReach_iff {G : Digraph V} (hG : Relation.Acyclic G.Adj) {x y : V} :
    dagStrictReach G x y ↔ dagReach G x y ∧ x ≠ y := by
  constructor
  · intro h
    refine ⟨Relation.TransGen.to_reflTransGen h, ?_⟩
    rintro rfl
    exact hG.irrefl x h
  · rintro ⟨h, hne⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
    · exact (hne rfl).elim
    · exact ht

/-- On an acyclic digraph, `dagReach G` is a partial order. -/
theorem isPartialOrder_dagReach {G : Digraph V} (hG : Relation.Acyclic G.Adj) :
    IsPartialOrder V (dagReach G) where
  refl := fun _ ↦ Relation.ReflTransGen.refl
  trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
  antisymm := fun x y hxy hyx ↦ by
    by_contra hne
    have h1 : dagStrictReach G x y := (dagStrictReach_iff hG).mpr ⟨hxy, hne⟩
    have h2 : dagStrictReach G y x := (dagStrictReach_iff hG).mpr ⟨hyx, Ne.symm hne⟩
    exact hG.irrefl x (Relation.TransGen.trans h1 h2)

/-- Anti Tai mapping between two directed acyclic graphs `G₁` and `G₂` under their reachability
orders. -/
@[expose] def IsDagAntiTaiMapping (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (M : Set (V₁ × V₂)) : Prop :=
  IsAntiTaiMappingOn (dagReach G₁) (dagReach G₂) M

/-- Maximum weight of an anti Tai mapping between two finite DAGs `G₁` and `G₂`. -/
noncomputable def maxWeightDagAntiTai [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) (w : V₁ → V₂ → R) : R :=
  maxWeightOver (fun M ↦ IsDagAntiTaiMapping G₁ G₂ (M : Set (V₁ × V₂))) w

/-- A bijection `v : Fin m ≃ V` is a topological ordering of `G` if every directed edge
`(v i, v j)` satisfies `i < j`. -/
@[expose] def IsTopologicalOrdering (G : Digraph V) {m : ℕ} (v : Fin m ≃ V) : Prop :=
  ∀ i j : Fin m, G.Adj (v i) (v j) → i < j

/-- In a topological ordering, any nonempty directed path goes strictly forward in index. -/
theorem IsTopologicalOrdering.lt_of_dagStrictReach {G : Digraph V} {m : ℕ} {v : Fin m ≃ V}
    (hv : IsTopologicalOrdering G v) {i j : Fin m} (h : dagStrictReach G (v i) (v j)) :
    i < j := by
  have hgen : ∀ a b : V, Relation.TransGen G.Adj a b → v.symm a < v.symm b := by
    intro a b hab
    induction hab with
    | @single b hstep =>
      have h' : G.Adj (v (v.symm a)) (v (v.symm b)) := by simpa using hstep
      exact hv (v.symm a) (v.symm b) h'
    | @tail b c _ hstep ih =>
      have h' : G.Adj (v (v.symm b)) (v (v.symm c)) := by simpa using hstep
      exact lt_trans ih (hv (v.symm b) (v.symm c) h')
  simpa using hgen (v i) (v j) h

/-- In a topological ordering, if `i < j` then `v j` cannot reach `v i` (`main.tex:437`). -/
theorem IsTopologicalOrdering.not_dagReach_of_lt {G : Digraph V} {m : ℕ} {v : Fin m ≃ V}
    (hv : IsTopologicalOrdering G v) {i j : Fin m} (hij : i < j) :
    ¬ dagReach G (v j) (v i) := by
  intro hji
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hji with heq | ht
  · exact (ne_of_lt hij) (v.injective heq)
  · exact not_lt_of_gt hij (hv.lt_of_dagStrictReach ht)

/-- Any digraph admitting a topological ordering is acyclic. -/
theorem IsTopologicalOrdering.acyclic {G : Digraph V} {m : ℕ} {v : Fin m ≃ V}
    (hv : IsTopologicalOrdering G v) : Relation.Acyclic G.Adj :=
  ⟨fun x hx ↦ by
    have h : dagStrictReach G (v (v.symm x)) (v (v.symm x)) := by
      change Relation.TransGen G.Adj _ _
      simpa using hx
    exact lt_irrefl _ (hv.lt_of_dagStrictReach h)⟩

end DagOrder

/-! ### Observation 3.1 (`tm:DAG_lowerbound`): Topological-Ordering Grid DP -/

section DagLowerBound

variable {V₁ V₂ R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Grid dynamic programming table `δ(u_i, v_j)` of Observation 3.1 (`main.tex:435`), indexed
0-based on `Fin n × Fin m` (`u_0 < ... < u_{n-1}` and topological order `(v_0, ..., v_{m-1})`). -/
def deltaDP {n m : ℕ} (w : Fin n → Fin m → R) (i : Fin n) (j : Fin m) : R :=
  w i j +
    if hi : i.val = 0 then
      if hj : j.val + 1 < m then
        deltaDP w i ⟨j.val + 1, hj⟩
      else
        0
    else
      if hj : j.val + 1 < m then
        max (deltaDP w ⟨i.val - 1, by omega⟩ j) (deltaDP w i ⟨j.val + 1, hj⟩)
      else
        deltaDP w ⟨i.val - 1, by omega⟩ j
termination_by i.val + (m - 1 - j.val)
decreasing_by
  · omega
  · omega
  · omega
  · omega

/-- Unfolding equation for `deltaDP` at the terminal corner `(0, m - 1)`. -/
theorem deltaDP_corner {n m : ℕ} (w : Fin n → Fin m → R) (i : Fin n) (j : Fin m)
    (hi : i.val = 0) (hj : ¬ j.val + 1 < m) :
    deltaDP w i j = w i j := by
  rw [deltaDP]
  simp [hi, hj]

/-- Unfolding equation for `deltaDP` along the top boundary `i = 0, j + 1 < m`. -/
theorem deltaDP_top {n m : ℕ} (w : Fin n → Fin m → R) (i : Fin n) (j : Fin m)
    (hi : i.val = 0) (hj : j.val + 1 < m) :
    deltaDP w i j = w i j + deltaDP w i ⟨j.val + 1, hj⟩ := by
  rw [deltaDP]
  simp [hi, hj]

/-- Unfolding equation for `deltaDP` along the right boundary `i ≠ 0, j + 1 = m`. -/
theorem deltaDP_right {n m : ℕ} (w : Fin n → Fin m → R) (i : Fin n) (j : Fin m)
    (hi : i.val ≠ 0) (hj : ¬ j.val + 1 < m) :
    deltaDP w i j = w i j + deltaDP w ⟨i.val - 1, by omega⟩ j := by
  rw [deltaDP]
  simp [hi, hj]

/-- Unfolding equation for `deltaDP` at an interior state `i ≠ 0, j + 1 < m`. -/
theorem deltaDP_interior {n m : ℕ} (w : Fin n → Fin m → R) (i : Fin n) (j : Fin m)
    (hi : i.val ≠ 0) (hj : j.val + 1 < m) :
    deltaDP w i j =
      w i j + max (deltaDP w ⟨i.val - 1, by omega⟩ j) (deltaDP w i ⟨j.val + 1, hj⟩) := by
  rw [deltaDP]
  simp [hi, hj]

/-- Helper: every grid state `(i, j)` realizes `deltaDP` via a valid DAG anti Tai mapping
supported on `{u_a | a ≤ i} × {v_b | j ≤ b}`. -/
private theorem exists_dagAntiTai_eq_deltaDP
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (hG₁ : Relation.Acyclic G₁.Adj)
    {n m : ℕ} (u : Fin n ≃ V₁) (v : Fin m ≃ V₂)
    (hu : ∀ a b : Fin n, a < b → dagStrictReach G₁ (u a) (u b))
    (hv : IsTopologicalOrdering G₂ v)
    (w : V₁ → V₂ → R) :
    ∀ (i : Fin n) (j : Fin m),
      ∃ M : Finset (V₁ × V₂),
        IsDagAntiTaiMapping G₁ G₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, u.symm p.1 ≤ i ∧ j ≤ v.symm p.2) ∧
        mappingWeight w M = deltaDP (fun a b ↦ w (u a) (v b)) i j := by
  classical
  have hu_le : ∀ a b : Fin n, a ≤ b → dagReach G₁ (u a) (u b) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact Relation.TransGen.to_reflTransGen (hu a b hlt)
  have hu_not_le : ∀ a b : Fin n, a < b → ¬ dagReach G₁ (u b) (u a) := by
    intro a b hab hba
    have h1 := hu a b hab
    exact hG₁.irrefl (u a) (Relation.TransGen.trans h1
      ((dagStrictReach_iff hG₁).mpr ⟨hba, fun h ↦ (ne_of_lt hab) (u.injective h).symm⟩))
  have pair_anti : ∀ (i a : Fin n) (j b : Fin m),
      a ≤ i → j ≤ b → (u a, v b) ≠ (u i, v j) →
      ((dagReach G₁ (u a) (u i) ↔ ¬ dagReach G₂ (v b) (v j)) ∨
        (dagReach G₁ (u i) (u a) ↔ ¬ dagReach G₂ (v j) (v b))) := by
    intro i a j b hai hjb hne
    rcases eq_or_lt_of_le hjb with rfl | hlt_j
    · have hne_a : a ≠ i := fun h ↦ hne (Prod.ext (congrArg u h) rfl)
      have hlt_a : a < i := lt_of_le_of_ne hai hne_a
      exact Or.inr ⟨fun h ↦ (hu_not_le a i hlt_a h).elim,
        fun h ↦ (h Relation.ReflTransGen.refl).elim⟩
    · exact Or.inl ⟨fun _ ↦ hv.not_dagReach_of_lt hlt_j, fun _ ↦ hu_le a i hai⟩
  suffices h : ∀ k (i : Fin n) (j : Fin m), i.val + (m - 1 - j.val) = k →
      ∃ M : Finset (V₁ × V₂),
        IsDagAntiTaiMapping G₁ G₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, u.symm p.1 ≤ i ∧ j ≤ v.symm p.2) ∧
        mappingWeight w M = deltaDP (fun a b ↦ w (u a) (v b)) i j by
    intro i j
    exact h _ i j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i j hk
    have step_down : ∀ (hi : i.val ≠ 0),
        ∃ M : Finset (V₁ × V₂),
          IsDagAntiTaiMapping G₁ G₂ (M : Set (V₁ × V₂)) ∧
          (∀ p ∈ M, u.symm p.1 ≤ i ∧ j ≤ v.symm p.2) ∧
          mappingWeight w M =
            w (u i) (v j) + deltaDP (fun a b ↦ w (u a) (v b)) ⟨i.val - 1, by omega⟩ j := by
      intro hi
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hlt : i'.val + (m - 1 - j.val) < k := by dsimp only [i']; omega
      obtain ⟨M', hM', hM'sub, hM'w⟩ := ih _ hlt i' j rfl
      have hnot : (u i, v j) ∉ M' := by
        intro hmem
        have hle := (hM'sub (u i, v j) hmem).1
        simp only [Equiv.symm_apply_apply, i', Fin.le_def] at hle
        omega
      refine ⟨insert (u i, v j) M', ?_, ?_, ?_⟩
      · dsimp only [IsDagAntiTaiMapping]
        rw [isAntiTaiMappingOn_iff]
        intro p hp q hq hpq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
        · exact (hpq rfl).elim
        · have hsub := hM'sub q hq'
          have hq1 : u (u.symm q.1) = q.1 := u.apply_symm_apply q.1
          have hq2 : v (v.symm q.2) = q.2 := v.apply_symm_apply q.2
          have hle1 : u.symm q.1 ≤ i := le_trans hsub.1 (by dsimp only [i']; rw [Fin.le_def]; omega)
          have hpair := pair_anti i (u.symm q.1) j (v.symm q.2) hle1 hsub.2
            (by rw [hq1, hq2]; exact Ne.symm hpq)
          rw [hq1, hq2] at hpair
          exact hpair.symm
        · have hsub := hM'sub p hp'
          have hp1 : u (u.symm p.1) = p.1 := u.apply_symm_apply p.1
          have hp2 : v (v.symm p.2) = p.2 := v.apply_symm_apply p.2
          have hle1 : u.symm p.1 ≤ i := le_trans hsub.1 (by dsimp only [i']; rw [Fin.le_def]; omega)
          have hpair := pair_anti i (u.symm p.1) j (v.symm p.2) hle1 hsub.2
            (by rw [hp1, hp2]; exact hpq)
          rw [hp1, hp2] at hpair
          exact hpair
        · exact (isAntiTaiMappingOn_iff.mp hM') hp' hq' hpq
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · have hsub := hM'sub p hp'
          exact ⟨le_trans hsub.1 (by dsimp only [i']; rw [Fin.le_def]; omega), hsub.2⟩
      · rw [mappingWeight_insert w hnot, hM'w]
    have step_right : ∀ (hj : j.val + 1 < m),
        ∃ M : Finset (V₁ × V₂),
          IsDagAntiTaiMapping G₁ G₂ (M : Set (V₁ × V₂)) ∧
          (∀ p ∈ M, u.symm p.1 ≤ i ∧ j ≤ v.symm p.2) ∧
          mappingWeight w M =
            w (u i) (v j) + deltaDP (fun a b ↦ w (u a) (v b)) i ⟨j.val + 1, hj⟩ := by
      intro hj
      let j' : Fin m := ⟨j.val + 1, hj⟩
      have hlt : i.val + (m - 1 - j'.val) < k := by dsimp only [j']; omega
      obtain ⟨M', hM', hM'sub, hM'w⟩ := ih _ hlt i j' rfl
      have hnot : (u i, v j) ∉ M' := by
        intro hmem
        have hle := (hM'sub (u i, v j) hmem).2
        simp only [Equiv.symm_apply_apply, j', Fin.le_def] at hle
        omega
      refine ⟨insert (u i, v j) M', ?_, ?_, ?_⟩
      · dsimp only [IsDagAntiTaiMapping]
        rw [isAntiTaiMappingOn_iff]
        intro p hp q hq hpq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
        · exact (hpq rfl).elim
        · have hsub := hM'sub q hq'
          have hq1 : u (u.symm q.1) = q.1 := u.apply_symm_apply q.1
          have hq2 : v (v.symm q.2) = q.2 := v.apply_symm_apply q.2
          have hle2 : j ≤ v.symm q.2 := le_trans (by dsimp only [j']; rw [Fin.le_def]; omega) hsub.2
          have hpair := pair_anti i (u.symm q.1) j (v.symm q.2) hsub.1 hle2
            (by rw [hq1, hq2]; exact Ne.symm hpq)
          rw [hq1, hq2] at hpair
          exact hpair.symm
        · have hsub := hM'sub p hp'
          have hp1 : u (u.symm p.1) = p.1 := u.apply_symm_apply p.1
          have hp2 : v (v.symm p.2) = p.2 := v.apply_symm_apply p.2
          have hle2 : j ≤ v.symm p.2 := le_trans (by dsimp only [j']; rw [Fin.le_def]; omega) hsub.2
          have hpair := pair_anti i (u.symm p.1) j (v.symm p.2) hsub.1 hle2
            (by rw [hp1, hp2]; exact hpq)
          rw [hp1, hp2] at hpair
          exact hpair
        · exact (isAntiTaiMappingOn_iff.mp hM') hp' hq' hpq
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · have hsub := hM'sub p hp'
          exact ⟨hsub.1, le_trans (by dsimp only [j']; rw [Fin.le_def]; omega) hsub.2⟩
      · rw [mappingWeight_insert w hnot, hM'w]
    by_cases hi : i.val = 0
    · by_cases hj : j.val + 1 < m
      · rw [deltaDP_top _ i j hi hj]
        exact step_right hj
      · rw [deltaDP_corner _ i j hi hj]
        refine ⟨{(u i, v j)}, ?_, ?_, by simp⟩
        · dsimp only [IsDagAntiTaiMapping]
          rw [isAntiTaiMappingOn_iff]
          intro p hp q hq hpq
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp hq
          exact (hpq (hp.trans hq.symm)).elim
        · intro p hp
          rw [Finset.mem_singleton.mp hp]
          simp
    · by_cases hj : j.val + 1 < m
      · rw [deltaDP_interior _ i j hi hj]
        rcases le_total
            (deltaDP (fun a b ↦ w (u a) (v b)) ⟨i.val - 1, by omega⟩ j)
            (deltaDP (fun a b ↦ w (u a) (v b)) i ⟨j.val + 1, hj⟩) with hle | hle
        · rw [max_eq_right hle]
          exact step_right hj
        · rw [max_eq_left hle]
          exact step_down hi
      · rw [deltaDP_right _ i j hi hj]
        exact step_down hi

/-- **Observation 3.1 (`tm:DAG_lowerbound`, `main.tex:434-438`)**: Let `G₁` and `G₂` be finite
DAGs where `G₁` is linearly ordered `u₀ < ... < u_{n-1}` (`n > 0`) and `(v₀, ..., v_{m-1})`
(`m > 0`) is an arbitrary topological ordering of `G₂`. Then the optimal anti Tai mapping weight
satisfies `deltaDP (fun i j ↦ w (u i) (v j)) ⟨n - 1, _⟩ ⟨0, hm⟩ ≤ maxWeightDagAntiTai G₁ G₂ w`. -/
theorem dag_lowerbound [Fintype V₁] [Fintype V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (hG₁ : Relation.Acyclic G₁.Adj)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin n ≃ V₁) (v : Fin m ≃ V₂)
    (hu : ∀ a b : Fin n, a < b → dagStrictReach G₁ (u a) (u b))
    (hv : IsTopologicalOrdering G₂ v)
    (w : V₁ → V₂ → R) :
    deltaDP (fun a b ↦ w (u a) (v b)) ⟨n - 1, by omega⟩ ⟨0, hm⟩ ≤
      maxWeightDagAntiTai G₁ G₂ w := by
  classical
  obtain ⟨M, hM, _, hMw⟩ := exists_dagAntiTai_eq_deltaDP hG₁ u v hu hv w ⟨n - 1, by omega⟩ ⟨0, hm⟩
  rw [← hMw]
  exact mappingWeight_le_maxWeightOver w hM

end DagLowerBound

/-! ### Observation 3.2 (`tm:DAG_antichain`): Product DAG Antichain Characterization -/

section DagAntichain

variable {V₁ V₂ : Type*}

/-- The strict product digraph `G = (V₁ × V₂, E)` of Observation 3.2 (`main.tex:442`), where
`((u, v), (u', v')) ∈ E` iff `u < u'` in `G₁` and `v < v'` in `G₂`. -/
def dagStrictProduct (G₁ : Digraph V₁) (G₂ : Digraph V₂) : Digraph (V₁ × V₂) where
  Adj p q := dagStrictReach G₁ p.1 q.1 ∧ dagStrictReach G₂ p.2 q.2

/-- Adjacency characterization of `dagStrictProduct`. -/
theorem dagStrictProduct_adj_iff (G₁ : Digraph V₁) (G₂ : Digraph V₂) (p q : V₁ × V₂) :
    (dagStrictProduct G₁ G₂).Adj p q ↔
      dagStrictReach G₁ p.1 q.1 ∧ dagStrictReach G₂ p.2 q.2 := by
  rfl

/-- `dagStrictProduct G₁ G₂` is transitively closed (`main.tex:444`). -/
theorem dagStrictProduct_transitive (G₁ : Digraph V₁) (G₂ : Digraph V₂) :
    IsTrans (V₁ × V₂) (dagStrictProduct G₁ G₂).Adj :=
  ⟨fun _ _ _ h₁ h₂ ↦ ⟨Relation.TransGen.trans h₁.1 h₂.1, Relation.TransGen.trans h₁.2 h₂.2⟩⟩

/-- `dagStrictProduct G₁ G₂` is acyclic whenever `G₁` is acyclic (`main.tex:444`). -/
theorem dagStrictProduct_acyclic {G₁ : Digraph V₁} (G₂ : Digraph V₂)
    (hG₁ : Relation.Acyclic G₁.Adj) :
    Relation.Acyclic (dagStrictProduct G₁ G₂).Adj := by
  refine ⟨fun p hp ↦ ?_⟩
  have h1 : ∀ a b, Relation.TransGen (dagStrictProduct G₁ G₂).Adj a b →
      dagStrictReach G₁ a.1 b.1 := by
    intro a b hab
    induction hab with
    | single hstep => exact hstep.1
    | tail _ hstep ih => exact Relation.TransGen.trans ih hstep.1
  exact hG₁.irrefl p.1 (h1 p p hp)

/-- **Pairwise equivalence for Observation 3.2 (`main.tex:444`)**: when `G₁` is a linearly ordered
DAG (`u₀ < ... < u_{n-1}`) and `G₂` is an acyclic digraph, a relation `M ⊆ V₁ × V₂` is an anti
Tai mapping of `G₁` and `G₂` if and only if `M` is an antichain in `dagStrictProduct G₁ G₂`. -/
theorem isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    (hG₁ : Relation.Acyclic G₁.Adj) (hG₂ : Relation.Acyclic G₂.Adj)
    {n : ℕ} (u : Fin n ≃ V₁)
    (hu : ∀ a b : Fin n, a < b → dagStrictReach G₁ (u a) (u b))
    (M : Set (V₁ × V₂)) :
    IsDagAntiTaiMapping G₁ G₂ M ↔ IsAntichain (dagStrictProduct G₁ G₂).Adj M := by
  have hpo₁ := isPartialOrder_dagReach hG₁
  have hpo₂ := isPartialOrder_dagReach hG₂
  have hlin₁ : ∀ x y : V₁, dagReach G₁ x y ∨ dagReach G₁ y x := by
    intro x y
    rcases lt_trichotomy (u.symm x) (u.symm y) with hlt | heq | hgt
    · exact Or.inl (by
        change Relation.ReflTransGen G₁.Adj x y
        simpa using Relation.TransGen.to_reflTransGen (hu _ _ hlt))
    · have : x = y := u.symm.injective heq
      subst this
      exact Or.inl (hpo₁.refl x)
    · exact Or.inr (by
        change Relation.ReflTransGen G₁.Adj y x
        simpa using Relation.TransGen.to_reflTransGen (hu _ _ hgt))
  constructor
  · intro hM p hp q hq hpq hadj
    rw [dagStrictProduct_adj_iff] at hadj
    obtain ⟨h1, h2⟩ := hadj
    have h1_le : dagReach G₁ p.1 q.1 := Relation.TransGen.to_reflTransGen h1
    have h2_le : dagReach G₂ p.2 q.2 := Relation.TransGen.to_reflTransGen h2
    have h1_not : ¬ dagReach G₁ q.1 p.1 := fun hqp ↦
      ((dagStrictReach_iff hG₁).mp h1).2 (hpo₁.antisymm _ _ h1_le hqp)
    have h2_not : ¬ dagReach G₂ q.2 p.2 := fun hqp ↦
      ((dagStrictReach_iff hG₂).mp h2).2 (hpo₂.antisymm _ _ h2_le hqp)
    rcases (isAntiTaiMappingOn_iff.mp hM) hp hq hpq with hc | hc <;> tauto
  · intro hanti
    dsimp only [IsDagAntiTaiMapping]
    rw [isAntiTaiMappingOn_iff]
    intro p hp q hq hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
      by_cases hle2 : dagReach G₂ p.2 q.2
      · have hnot2 : ¬ dagReach G₂ q.2 p.2 := fun hqp ↦ h2 (hpo₂.antisymm _ _ hle2 hqp)
        exact Or.inr ⟨fun _ ↦ hnot2, fun _ ↦ h1 ▸ hpo₁.refl p.1⟩
      · exact Or.inl ⟨fun _ ↦ hle2, fun _ ↦ h1 ▸ hpo₁.refl p.1⟩
    · rcases hlin₁ p.1 q.1 with hle1 | hle1
      · have hlt1 : dagStrictReach G₁ p.1 q.1 := (dagStrictReach_iff hG₁).mpr ⟨hle1, h1⟩
        have hnot1 : ¬ dagReach G₁ q.1 p.1 := fun hqp ↦ h1 (hpo₁.antisymm _ _ hle1 hqp)
        have hnot_lt2 : ¬ dagStrictReach G₂ p.2 q.2 := fun hlt2 ↦
          hanti hp hq hpq ((dagStrictProduct_adj_iff G₁ G₂ p q).mpr ⟨hlt1, hlt2⟩)
        by_cases hle2 : dagReach G₂ p.2 q.2
        · have heq2 : p.2 = q.2 := by
            by_contra hne2
            exact hnot_lt2 ((dagStrictReach_iff hG₂).mpr ⟨hle2, hne2⟩)
          exact Or.inr ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h (heq2 ▸ hpo₂.refl p.2)).elim⟩
        · exact Or.inl ⟨fun _ ↦ hle2, fun _ ↦ hle1⟩
      · have hlt1 : dagStrictReach G₁ q.1 p.1 := (dagStrictReach_iff hG₁).mpr ⟨hle1, Ne.symm h1⟩
        have hnot1 : ¬ dagReach G₁ p.1 q.1 := fun hpq1 ↦ h1 (hpo₁.antisymm _ _ hpq1 hle1)
        have hnot_lt2 : ¬ dagStrictReach G₂ q.2 p.2 := fun hlt2 ↦
          hanti hq hp (Ne.symm hpq) ((dagStrictProduct_adj_iff G₁ G₂ q p).mpr ⟨hlt1, hlt2⟩)
        by_cases hle2 : dagReach G₂ q.2 p.2
        · have heq2 : q.2 = p.2 := by
            by_contra hne2
            exact hnot_lt2 ((dagStrictReach_iff hG₂).mpr ⟨hle2, hne2⟩)
          exact Or.inl ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h (heq2 ▸ hpo₂.refl q.2)).elim⟩
        · exact Or.inr ⟨fun _ ↦ hle2, fun _ ↦ hle1⟩

/-- **Observation 3.2 (`tm:DAG_antichain`, `main.tex:441-444`)**: Let `G₁` and `G₂` be finite
DAGs where `G₁` is linearly ordered `u₀ < ... < u_{n-1}`. Then the maximum weight of an anti Tai
mapping of `G₁` and `G₂` equals the maximum weight of an antichain in `dagStrictProduct G₁ G₂`. -/
theorem dag_antichain [Fintype V₁] [Fintype V₂]
    {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    (hG₁ : Relation.Acyclic G₁.Adj) (hG₂ : Relation.Acyclic G₂.Adj)
    {n : ℕ} (u : Fin n ≃ V₁)
    (hu : ∀ a b : Fin n, a < b → dagStrictReach G₁ (u a) (u b))
    (w : V₁ → V₂ → R) :
    maxWeightDagAntiTai G₁ G₂ w =
      maxWeightOver (fun M ↦ IsAntichain (dagStrictProduct G₁ G₂).Adj (M : Set (V₁ × V₂))) w := by
  unfold maxWeightDagAntiTai
  congr 1
  funext M
  exact propext (isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct hG₁ hG₂ u hu _)

end DagAntichain

end Papers.arxiv_2107_08292
