module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.WedgeGenus
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Shared Paper Definitions for "Embedding Grid Graphs on Surfaces"

Defines the shared paper-level objects and predicates for `Papers.arxiv_2104_12270` on top of
canonical `PaperLib` and `Mathlib` carriers:

- `Papers.arxiv_2104_12270.IsPositiveGridParam`: positive grid parameter predicate `1 ≤ α i`.
- `Papers.arxiv_2104_12270.k33Graph`, `Papers.arxiv_2104_12270.chainK33CopyMap`,
  `Papers.arxiv_2104_12270.chainK33Graph`, `Papers.arxiv_2104_12270.chainK33CopyEmb`:
  the chain `T_n` of `n` copies of `K_{3,3}` glued sequentially at single vertices, together with
  its one-point union decomposition, connectedness, and copy intersection characterizations.
- `Papers.arxiv_2104_12270.outerPerimeter`: outer face perimeter `P(α)` for 3-dimensional grid
  graphs.
- `Papers.arxiv_2104_12270.minimalGenusGridParams`: the collection `𝒞_g` of grid parameters whose
  grid graph minimally embeds on the closed orientable surface of genus `g`.
- `Papers.arxiv_2104_12270.threeDimEvenGridGenusConjecture`: Conjecture 1 asserting sharpness of
  the three parity-case genus upper bounds for 3-dimensional grid graphs with an even parameter.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section PositiveGridParams

/-- Positivity predicate on grid parameters: every side length satisfies `1 ≤ α i`, matching the
source paper convention that grid parameters are positive integers. -/
def IsPositiveGridParam {k : ℕ} (α : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, 1 ≤ α i

/-- Definitional unfolding of `IsPositiveGridParam`. -/
theorem isPositiveGridParam_def {k : ℕ} (α : Fin k → ℕ) :
    IsPositiveGridParam α = ∀ i : Fin k, 1 ≤ α i := by
  rfl

/-- Characterization of `IsPositiveGridParam`. -/
@[simp, grind =]
theorem isPositiveGridParam_iff {k : ℕ} (α : Fin k → ℕ) :
    IsPositiveGridParam α ↔ ∀ i : Fin k, 1 ≤ α i :=
  Iff.rfl

/-- Extracting `1 ≤ α i` from `IsPositiveGridParam α`. -/
theorem IsPositiveGridParam.one_le {k : ℕ} {α : Fin k → ℕ}
    (hα : IsPositiveGridParam α) (i : Fin k) : 1 ≤ α i :=
  hα i

/-- Extracting `0 < α i` from `IsPositiveGridParam α`. -/
theorem IsPositiveGridParam.pos {k : ℕ} {α : Fin k → ℕ}
    (hα : IsPositiveGridParam α) (i : Fin k) : 0 < α i :=
  hα i

/-- Reindexing preserves `IsPositiveGridParam`. -/
theorem IsPositiveGridParam.comp {k m : ℕ} {α : Fin k → ℕ}
    (hα : IsPositiveGridParam α) (f : Fin m → Fin k) : IsPositiveGridParam (α ∘ f) :=
  fun i ↦ hα (f i)

/-- Characterization of `IsPositiveGridParam` on length-2 vectors. -/
theorem isPositiveGridParam_vec2 (a b : ℕ) :
    IsPositiveGridParam ![a, b] ↔ 1 ≤ a ∧ 1 ≤ b := by
  simp only [isPositiveGridParam_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Characterization of `IsPositiveGridParam` on length-3 vectors. -/
theorem isPositiveGridParam_vec3 (a b c : ℕ) :
    IsPositiveGridParam ![a, b, c] ↔ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c := by
  simp only [isPositiveGridParam_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

/-- Any nonempty positive-parameter grid graph has a nontrivial vertex type. -/
theorem nontrivial_gridGraph_vertex {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℕ}
    (hα : IsPositiveGridParam α) : Nontrivial (∀ i : Fin k, Fin (α i + 1)) := by
  let i₀ : Fin k := ⟨0, hk⟩
  have h1 : 1 < α i₀ + 1 := Nat.lt_succ_of_le (hα i₀)
  refine ⟨⟨fun _ ↦ 0, Function.update (fun _ ↦ 0) i₀ ⟨1, h1⟩, fun heq ↦ ?_⟩⟩
  have hval := congrArg (fun f ↦ (f i₀).val) heq
  simp [Function.update_self] at hval

end PositiveGridParams

section ChainK33

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3`. -/
abbrev k33Graph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)

/-- Vertex placement of the `j`-th copy of `K_{3,3}` inside `Fin (5 * n + 1)`.
Copy `j` maps `Sum.inl 0 ↦ 5 * j`, `Sum.inl 1 ↦ 5 * j + 1`, `Sum.inl 2 ↦ 5 * j + 5` (which
coincides with `Sum.inl 0` of copy `j + 1`), and `Sum.inr r ↦ 5 * j + 2 + r`. -/
def chainK33CopyMap (n : ℕ) (j : Fin n) (a : Fin 3 ⊕ Fin 3) : Fin (5 * n + 1) :=
  ⟨5 * j.val +
    Sum.elim (fun i : Fin 3 ↦ if i.val = 0 then 0 else if i.val = 1 then 1 else 5)
      (fun r : Fin 3 ↦ 2 + r.val) a,
    by
      have hj := j.isLt
      rcases a with i | r
      · have hi := i.isLt
        dsimp only [Sum.elim_inl]
        split_ifs <;> omega
      · have hr := r.isLt
        dsimp only [Sum.elim_inr]
        omega⟩

/-- Definitional unfolding of `(chainK33CopyMap n j a).val`. -/
theorem chainK33CopyMap_val (n : ℕ) (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    (chainK33CopyMap n j a).val =
      5 * j.val +
        Sum.elim (fun i : Fin 3 ↦ if i.val = 0 then 0 else if i.val = 1 then 1 else 5)
          (fun r : Fin 3 ↦ 2 + r.val) a := by
  rfl

@[simp, grind =]
theorem chainK33CopyMap_inl_zero (n : ℕ) (j : Fin n) :
    (chainK33CopyMap n j (.inl 0)).val = 5 * j.val := by
  simp [chainK33CopyMap_val]

@[simp, grind =]
theorem chainK33CopyMap_inl_one (n : ℕ) (j : Fin n) :
    (chainK33CopyMap n j (.inl 1)).val = 5 * j.val + 1 := by
  simp [chainK33CopyMap_val]

@[simp, grind =]
theorem chainK33CopyMap_inl_two (n : ℕ) (j : Fin n) :
    (chainK33CopyMap n j (.inl 2)).val = 5 * j.val + 5 := by
  simp [chainK33CopyMap_val]

@[simp, grind =]
theorem chainK33CopyMap_inr (n : ℕ) (j : Fin n) (r : Fin 3) :
    (chainK33CopyMap n j (.inr r)).val = 5 * j.val + 2 + r.val := by
  simp [chainK33CopyMap_val, add_assoc]

/-- Lower bound `5 * j ≤ chainK33CopyMap n j a`. -/
theorem chainK33CopyMap_ge (n : ℕ) (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    5 * j.val ≤ (chainK33CopyMap n j a).val := by
  rw [chainK33CopyMap_val]
  omega

/-- Upper bound `chainK33CopyMap n j a ≤ 5 * j + 5`. -/
theorem chainK33CopyMap_le (n : ℕ) (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    (chainK33CopyMap n j a).val ≤ 5 * j.val + 5 := by
  rw [chainK33CopyMap_val]
  rcases a with i | r
  · dsimp only [Sum.elim_inl]
    split_ifs <;> omega
  · have hr := r.isLt
    dsimp only [Sum.elim_inr]
    omega

/-- The right endpoint `Sum.inl 2` of copy `j` coincides with `Sum.inl 0` of copy `j + 1`. -/
theorem chainK33CopyMap_inl_two_eq_inl_zero_succ (n : ℕ) (j : Fin n) (hj : j.val + 1 < n) :
    chainK33CopyMap n j (.inl 2) = chainK33CopyMap n ⟨j.val + 1, hj⟩ (.inl 0) := by
  ext
  simp
  omega

/-- Each copy map `chainK33CopyMap n j` is injective. -/
theorem chainK33CopyMap_injective (n : ℕ) (j : Fin n) :
    Function.Injective (chainK33CopyMap n j) := by
  intro a b hab
  have hval : (chainK33CopyMap n j a).val = (chainK33CopyMap n j b).val := congrArg Fin.val hab
  rw [chainK33CopyMap_val, chainK33CopyMap_val] at hval
  rcases a with i₁ | r₁ <;> rcases b with i₂ | r₂
  · have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    dsimp only [Sum.elim_inl] at hval
    split_ifs at hval <;> exact congrArg Sum.inl (Fin.ext (by omega))
  · have hi₁ := i₁.isLt
    have hr₂ := r₂.isLt
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hval
    split_ifs at hval <;> omega
  · have hr₁ := r₁.isLt
    have hi₂ := i₂.isLt
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hval
    split_ifs at hval <;> omega
  · dsimp only [Sum.elim_inr] at hval
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- The graph `T_n` constructed by gluing `n` copies of `K_{3,3}` sequentially along shared
vertices, realized on `Fin (5 * n + 1)`. -/
def chainK33Graph (n : ℕ) : SimpleGraph (Fin (5 * n + 1)) where
  Adj u v :=
    ∃ (j : Fin n) (a b : Fin 3 ⊕ Fin 3),
      chainK33CopyMap n j a = u ∧ chainK33CopyMap n j b = v ∧
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b
  symm.symm _ _ := fun ⟨j, a, b, ha, hb, hadj⟩ ↦ ⟨j, b, a, hb, ha, hadj.symm⟩
  loopless.irrefl _ := fun ⟨j, _a, _b, ha, hb, hadj⟩ ↦
    hadj.ne (chainK33CopyMap_injective n j (ha.trans hb.symm))

/-- Definitional unfolding of `chainK33Graph`. -/
theorem chainK33Graph_def (n : ℕ) :
    chainK33Graph n =
      { Adj := fun u v ↦
          ∃ (j : Fin n) (a b : Fin 3 ⊕ Fin 3),
            chainK33CopyMap n j a = u ∧ chainK33CopyMap n j b = v ∧
              (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b
        symm.symm := fun _ _ ⟨j, a, b, ha, hb, hadj⟩ ↦ ⟨j, b, a, hb, ha, hadj.symm⟩
        loopless.irrefl := fun _ ⟨j, _a, _b, ha, hb, hadj⟩ ↦
          hadj.ne (chainK33CopyMap_injective n j (ha.trans hb.symm)) } := by
  rfl

/-- Adjacency characterization in `chainK33Graph n`. -/
theorem chainK33Graph_adj {n : ℕ} {u v : Fin (5 * n + 1)} :
    (chainK33Graph n).Adj u v ↔
      ∃ (j : Fin n) (a b : Fin 3 ⊕ Fin 3),
        chainK33CopyMap n j a = u ∧ chainK33CopyMap n j b = v ∧
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b :=
  Iff.rfl

/-- Adjacency in `chainK33Graph n` is decidable. -/
instance instDecidableRelChainK33GraphAdj (n : ℕ) : DecidableRel (chainK33Graph n).Adj :=
  fun u v ↦
    let _ : ∀ a b : Fin 3 ⊕ Fin 3,
        Decidable ((completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b) :=
      fun a b ↦ decidable_of_iff (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft)
        (by simp [completeBipartiteGraph])
    inferInstanceAs
      (Decidable
        (∃ (j : Fin n) (a b : Fin 3 ⊕ Fin 3),
          chainK33CopyMap n j a = u ∧ chainK33CopyMap n j b = v ∧
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b))

/-- `T_0` is the empty graph on a single vertex. -/
theorem chainK33Graph_zero : chainK33Graph 0 = (⊥ : SimpleGraph (Fin 1)) := by
  ext u v
  simp [chainK33Graph_adj]

/-- Induced subgraph embedding of the `j`-th copy of `K_{3,3}` into `chainK33Graph n`. -/
def chainK33CopyEmb (n : ℕ) (j : Fin n) :
    completeBipartiteGraph (Fin 3) (Fin 3) ↪g chainK33Graph n where
  toFun := chainK33CopyMap n j
  inj' := chainK33CopyMap_injective n j
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun hadj ↦ ⟨j, a, b, rfl, rfl, hadj⟩⟩
    obtain ⟨k, a', b', ha', hb', hadj⟩ := chainK33Graph_adj.mp h
    have hne : (chainK33CopyMap n k a').val ≠ (chainK33CopyMap n k b').val := fun heq ↦
      hadj.ne (chainK33CopyMap_injective n k (Fin.ext heq))
    have hja := chainK33CopyMap_ge n j a
    have hjb := chainK33CopyMap_ge n j b
    have hJa := chainK33CopyMap_le n j a
    have hJb := chainK33CopyMap_le n j b
    have hka := chainK33CopyMap_ge n k a'
    have hkb := chainK33CopyMap_ge n k b'
    have hKa := chainK33CopyMap_le n k a'
    have hKb := chainK33CopyMap_le n k b'
    have hva : (chainK33CopyMap n k a').val = (chainK33CopyMap n j a).val :=
      congrArg Fin.val ha'
    have hvb : (chainK33CopyMap n k b').val = (chainK33CopyMap n j b).val :=
      congrArg Fin.val hb'
    have hjk : j = k := Fin.ext (by omega)
    subst hjk
    have haeq : a' = a := chainK33CopyMap_injective n j ha'
    have hbeq : b' = b := chainK33CopyMap_injective n j hb'
    subst haeq; subst hbeq
    exact hadj

/-- Application lemma for `chainK33CopyEmb`. -/
@[simp, grind =]
theorem chainK33CopyEmb_apply (n : ℕ) (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    chainK33CopyEmb n j a = chainK33CopyMap n j a := by
  rfl

private def chainK33TailVert (d : ℕ) : Fin 3 ⊕ Fin 3 :=
  if d = 0 then .inl 0
  else if d = 1 then .inl 1
  else if d = 2 then .inr 0
  else if d = 3 then .inr 1
  else if d = 4 then .inr 2
  else .inl 2

private lemma chainK33CopyMap_tailVert {n : ℕ} (j : Fin n) {d : ℕ} (hd : d ≤ 5) :
    (chainK33CopyMap n j (chainK33TailVert d)).val = 5 * j.val + d := by
  simp only [chainK33TailVert]
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · interval_cases d <;> simp
  · simp

private lemma chainK33TailVert_copyMap {n : ℕ} (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    chainK33TailVert ((chainK33CopyMap n j a).val - 5 * j.val) = a := by
  rcases a with i | r
  · have hi := i.isLt
    interval_cases h : i.val
    · have : i = 0 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inl 0)).val - 5 * j.val = 0 := by simp
      rw [hsub]; rfl
    · have : i = 1 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inl 1)).val - 5 * j.val = 1 := by simp
      rw [hsub]; rfl
    · have : i = 2 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inl 2)).val - 5 * j.val = 5 := by simp
      rw [hsub]; rfl
  · have hr := r.isLt
    interval_cases h : r.val
    · have : r = 0 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inr 0)).val - 5 * j.val = 2 := by simp
      rw [hsub]; rfl
    · have : r = 1 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inr 1)).val - 5 * j.val = 3 := by simp; omega
      rw [hsub]; rfl
    · have : r = 2 := Fin.ext h; subst this
      have hsub : (chainK33CopyMap n j (.inr 2)).val - 5 * j.val = 4 := by simp; omega
      rw [hsub]; rfl

/-- Exact vertex-image characterization of copy `j` inside `chainK33Graph n`. -/
theorem mem_range_chainK33CopyEmb_iff (n : ℕ) (j : Fin n) (u : Fin (5 * n + 1)) :
    u ∈ Set.range (chainK33CopyEmb n j) ↔ 5 * j.val ≤ u.val ∧ u.val ≤ 5 * j.val + 5 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨chainK33CopyMap_ge n j a, chainK33CopyMap_le n j a⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨chainK33TailVert (u.val - 5 * j.val), Fin.ext ?_⟩
    simp only [chainK33CopyEmb_apply]
    rw [chainK33CopyMap_tailVert j (by omega)]
    omega

/-- Intersection of vertex images of distinct copies `j < k` inside `chainK33Graph n`. -/
theorem mem_range_chainK33CopyEmb_inter_iff {n : ℕ} {j k : Fin n} (hjk : j < k)
    (u : Fin (5 * n + 1)) :
    u ∈ Set.range (chainK33CopyEmb n j) ∩ Set.range (chainK33CopyEmb n k) ↔
      k.val = j.val + 1 ∧ u.val = 5 * (j.val + 1) := by
  simp only [Set.mem_inter_iff, mem_range_chainK33CopyEmb_iff]
  have hlt : j.val < k.val := hjk
  omega

/-- Adjacent copies `j` and `j + 1` share only the vertex `5 * (j + 1)`. -/
theorem range_chainK33CopyEmb_inter_succ (n : ℕ) (j : Fin n) (hj : j.val + 1 < n) :
    Set.range (chainK33CopyEmb n j) ∩ Set.range (chainK33CopyEmb n ⟨j.val + 1, hj⟩) =
      {⟨5 * (j.val + 1), by omega⟩} := by
  ext u
  rw [mem_range_chainK33CopyEmb_inter_iff (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))]
  simp [Fin.ext_iff]

/-- Non-adjacent copies `j` and `k` (`j + 1 < k`) have disjoint vertex images. -/
theorem disjoint_range_chainK33CopyEmb_of_lt {n : ℕ} {j k : Fin n} (hjk : j.val + 1 < k.val) :
    Disjoint (Set.range (chainK33CopyEmb n j)) (Set.range (chainK33CopyEmb n k)) := by
  rw [Set.disjoint_left]
  intro u huj huk
  have hlt : j < k := Fin.lt_def.mpr (by omega)
  have hmem := (mem_range_chainK33CopyEmb_inter_iff hlt u).mp ⟨huj, huk⟩
  omega

/-- `T_1` is isomorphic to `K_{3,3}`. -/
def chainK33Graph_one_iso_k33 :
    chainK33Graph 1 ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toFun u := chainK33TailVert u.val
  invFun := chainK33CopyMap 1 0
  left_inv u := Fin.ext (by
    have hu := u.isLt
    simpa using chainK33CopyMap_tailVert (0 : Fin 1) (by omega : u.val ≤ 5))
  right_inv a := by
    simpa using chainK33TailVert_copyMap (0 : Fin 1) a
  map_rel_iff' {u v} := by
    have hl : chainK33CopyMap 1 0 (chainK33TailVert u.val) = u := Fin.ext (by
      have hu := u.isLt
      simpa using chainK33CopyMap_tailVert (0 : Fin 1) (by omega : u.val ≤ 5))
    have hr : chainK33CopyMap 1 0 (chainK33TailVert v.val) = v := Fin.ext (by
      have hv := v.isLt
      simpa using chainK33CopyMap_tailVert (0 : Fin 1) (by omega : v.val ≤ 5))
    change (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (chainK33TailVert u.val)
        (chainK33TailVert v.val) ↔ (chainK33Graph 1).Adj u v
    rw [← (chainK33CopyEmb 1 0).map_rel_iff, chainK33CopyEmb_apply, chainK33CopyEmb_apply, hl, hr]

/-- `T_{n + 1}` is isomorphic to the binary one-point union of `T_n` at vertex `5 * n` and
`K_{3,3}` at vertex `Sum.inl 0`. -/
def chainK33Graph_succ_iso_onePointUnionPair (n : ℕ) :
    chainK33Graph (n + 1) ≃g
      SimpleGraph.onePointUnionPair (chainK33Graph n)
        (completeBipartiteGraph (Fin 3) (Fin 3)) ⟨5 * n, by omega⟩ (Sum.inl 0) :=
  let baseL : Fin (5 * n + 1) := ⟨5 * n, by omega⟩
  let baseR : Fin 3 ⊕ Fin 3 := Sum.inl 0
  let φ := SimpleGraph.onePointUnionPairIso (chainK33Graph n)
    (completeBipartiteGraph (Fin 3) (Fin 3)) baseL baseR
  let toF : Fin (5 * (n + 1) + 1) → SimpleGraph.GluingVertex φ := fun u ↦
    if hu : u.val ≤ 5 * n then SimpleGraph.gluingInl φ ⟨u.val, by omega⟩
    else SimpleGraph.gluingInr φ (chainK33TailVert (u.val - 5 * n))
  let lastJ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let invF : SimpleGraph.GluingVertex φ → Fin (5 * (n + 1) + 1) :=
    SimpleGraph.onePointUnionPairLift
      (G₁ := chainK33Graph n) (G₂ := completeBipartiteGraph (Fin 3) (Fin 3))
      (x₁ := baseL) (x₂ := baseR)
      (fun v ↦ ⟨v.val, by omega⟩) (chainK33CopyMap (n + 1) lastJ)
      (Fin.ext (by simp [baseL, baseR, lastJ]))
  have hinv_inl : ∀ v : Fin (5 * n + 1),
      invF (SimpleGraph.gluingInl φ v) = ⟨v.val, by omega⟩ := fun _ ↦ rfl
  have hinv_inr : ∀ a : Fin 3 ⊕ Fin 3,
      invF (SimpleGraph.gluingInr φ a) = chainK33CopyMap (n + 1) lastJ a := fun _ ↦ rfl
  { toFun := toF
    invFun := invF
    left_inv := fun u ↦ by
      dsimp only [toF]
      split_ifs with hu
      · rw [hinv_inl]
      · rw [hinv_inr]
        refine Fin.ext ?_
        have hlt := u.isLt
        rw [chainK33CopyMap_tailVert lastJ (by omega)]
        dsimp only [lastJ]
        omega
    right_inv := fun w ↦ by
      dsimp only [toF]
      obtain ⟨v, rfl⟩ | ⟨a, rfl⟩ := SimpleGraph.gluingVertex_eq_inl_or_inr φ w
      · rw [hinv_inl]
        have hv : v.val ≤ 5 * n := Nat.le_of_lt_succ v.isLt
        split_ifs with hv'
        · rfl
        · exact absurd hv hv'
      · rw [hinv_inr]
        by_cases ha : a = Sum.inl 0
        · subst ha
          have hle : (chainK33CopyMap (n + 1) lastJ (Sum.inl 0)).val ≤ 5 * n := by simp [lastJ]
          split_ifs
          have heq : (⟨(chainK33CopyMap (n + 1) lastJ (Sum.inl 0)).val, by omega⟩ :
              Fin (5 * n + 1)) = baseL := Fin.ext (by simp [baseL, lastJ])
          rw [heq]
          exact SimpleGraph.gluingInl_onePointUnionPair_basepoint (chainK33Graph n)
            (completeBipartiteGraph (Fin 3) (Fin 3)) baseL baseR
        · have hgt : ¬ (chainK33CopyMap (n + 1) lastJ a).val ≤ 5 * n := by
            rcases a with i | r
            · have hi := i.isLt
              interval_cases h : i.val
              · exact absurd (congrArg Sum.inl (Fin.ext h)) ha
              · have : i = 1 := Fin.ext h; subst this; simp [lastJ]
              · have : i = 2 := Fin.ext h; subst this; simp [lastJ]
            · have hr := r.isLt; simp [lastJ]; omega
          split_ifs
          congr 1
          simpa [lastJ] using chainK33TailVert_copyMap lastJ a
    map_rel_iff' := fun {u v} ↦ by
      suffices h : ∀ w₁ w₂ : SimpleGraph.GluingVertex φ,
          (chainK33Graph (n + 1)).Adj (invF w₁) (invF w₂) ↔
            (SimpleGraph.onePointUnionPair (chainK33Graph n)
              (completeBipartiteGraph (Fin 3) (Fin 3)) baseL baseR).Adj w₁ w₂ by
        have h1 := h (toF u) (toF v)
        have hlr : ∀ x : Fin (5 * (n + 1) + 1), invF (toF x) = x := fun x ↦ by
          dsimp only [toF]
          split_ifs with hx
          · rw [hinv_inl]
          · rw [hinv_inr]
            refine Fin.ext ?_
            have hlt := x.isLt
            rw [chainK33CopyMap_tailVert lastJ (by omega)]
            dsimp only [lastJ]
            omega
        rw [hlr u, hlr v] at h1
        exact h1.symm
      have hleft : ∀ v₁ v₂ : Fin (5 * n + 1),
          (chainK33Graph (n + 1)).Adj ⟨v₁.val, by omega⟩ ⟨v₂.val, by omega⟩ ↔
            (chainK33Graph n).Adj v₁ v₂ := by
        intro v₁ v₂
        constructor
        · rintro ⟨j, a, b, ha, hb, hadj⟩
          have hva : (chainK33CopyMap (n + 1) j a).val = v₁.val := congrArg Fin.val ha
          have hvb : (chainK33CopyMap (n + 1) j b).val = v₂.val := congrArg Fin.val hb
          by_cases hj : j.val < n
          · exact ⟨⟨j.val, hj⟩, a, b, Fin.ext hva, Fin.ext hvb, hadj⟩
          · have hjn : j.val = n := by have := j.isLt; omega
            have hga := chainK33CopyMap_ge (n + 1) j a
            have hgb := chainK33CopyMap_ge (n + 1) j b
            have hv₁ := v₁.isLt; have hv₂ := v₂.isLt
            exact False.elim (hadj.ne (chainK33CopyMap_injective (n + 1) j
              (Fin.ext (by omega))))
        · rintro ⟨j, a, b, ha, hb, hadj⟩
          have hva : (chainK33CopyMap n j a).val = v₁.val := congrArg Fin.val ha
          have hvb : (chainK33CopyMap n j b).val = v₂.val := congrArg Fin.val hb
          exact ⟨⟨j.val, by omega⟩, a, b, Fin.ext hva, Fin.ext hvb, hadj⟩
      intro w₁ w₂
      obtain ⟨v₁, rfl⟩ | ⟨a₁, rfl⟩ := SimpleGraph.gluingVertex_eq_inl_or_inr φ w₁ <;>
        obtain ⟨v₂, rfl⟩ | ⟨a₂, rfl⟩ := SimpleGraph.gluingVertex_eq_inl_or_inr φ w₂
      · rw [hinv_inl, hinv_inl]
        dsimp only [φ]
        rw [SimpleGraph.glue_adj_inl_inl]
        exact hleft v₁ v₂
      · rw [hinv_inl, hinv_inr]
        dsimp only [φ]
        rw [SimpleGraph.onePointUnionPair_adj_inl_inr_iff]
        by_cases hv₁ : v₁ = baseL
        · subst hv₁
          have hbase : (⟨baseL.val, by omega⟩ : Fin (5 * (n + 1) + 1)) =
              chainK33CopyMap (n + 1) lastJ baseR :=
            Fin.ext (by simp [baseL, baseR, lastJ])
          rw [hbase, ← chainK33CopyEmb_apply (n + 1) lastJ baseR,
            ← chainK33CopyEmb_apply (n + 1) lastJ a₂,
            (chainK33CopyEmb (n + 1) lastJ).map_rel_iff]
          constructor
          · exact fun h ↦ Or.inl ⟨rfl, h⟩
          · rintro (⟨_, h⟩ | ⟨rfl, h⟩)
            · exact h
            · exact False.elim ((chainK33Graph n).loopless.irrefl _ h)
        · by_cases ha₂ : a₂ = baseR
          · subst ha₂
            have hbase : chainK33CopyMap (n + 1) lastJ baseR = ⟨baseL.val, by omega⟩ :=
              Fin.ext (by simp [baseL, baseR, lastJ])
            rw [hbase, hleft v₁ baseL]
            constructor
            · exact fun h ↦ Or.inr ⟨rfl, h⟩
            · rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd h hv₁
              · exact h
          · constructor
            · rintro ⟨j, a, b, ha, hb, hadj⟩
              have hv₁_lt : v₁.val < 5 * n := by
                have := v₁.isLt; exact lt_of_le_of_ne (by omega) fun h ↦ hv₁ (Fin.ext h)
              have ha₂_gt : 5 * n < (chainK33CopyMap (n + 1) lastJ a₂).val := by
                rcases a₂ with i | r
                · have hi := i.isLt
                  interval_cases h : i.val
                  · exact absurd (congrArg Sum.inl (Fin.ext h)) ha₂
                  · have : i = 1 := Fin.ext h; subst this; simp [lastJ]
                  · have : i = 2 := Fin.ext h; subst this; simp [lastJ]
                · have hr := r.isLt; simp [lastJ]; omega
              have hga := chainK33CopyMap_ge (n + 1) j a
              have hLa := chainK33CopyMap_le (n + 1) j a
              have hgb := chainK33CopyMap_ge (n + 1) j b
              have hLb := chainK33CopyMap_le (n + 1) j b
              have hva : (chainK33CopyMap (n + 1) j a).val = v₁.val := congrArg Fin.val ha
              have hvb : (chainK33CopyMap (n + 1) j b).val =
                  (chainK33CopyMap (n + 1) lastJ a₂).val := congrArg Fin.val hb
              omega
            · rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact absurd h hv₁
              · exact absurd h ha₂
      · rw [hinv_inr, hinv_inl, SimpleGraph.adj_comm (G := chainK33Graph (n + 1)),
          SimpleGraph.adj_comm (G := SimpleGraph.onePointUnionPair _ _ _ _)]
        dsimp only [φ]
        rw [SimpleGraph.onePointUnionPair_adj_inl_inr_iff]
        by_cases hv₂ : v₂ = baseL
        · subst hv₂
          have hbase : (⟨baseL.val, by omega⟩ : Fin (5 * (n + 1) + 1)) =
              chainK33CopyMap (n + 1) lastJ baseR :=
            Fin.ext (by simp [baseL, baseR, lastJ])
          rw [hbase, ← chainK33CopyEmb_apply (n + 1) lastJ baseR,
            ← chainK33CopyEmb_apply (n + 1) lastJ a₁,
            (chainK33CopyEmb (n + 1) lastJ).map_rel_iff]
          constructor
          · exact fun h ↦ Or.inl ⟨rfl, h⟩
          · rintro (⟨_, h⟩ | ⟨rfl, h⟩)
            · exact h
            · exact False.elim ((chainK33Graph n).loopless.irrefl _ h)
        · by_cases ha₁ : a₁ = baseR
          · subst ha₁
            have hbase : chainK33CopyMap (n + 1) lastJ baseR = ⟨baseL.val, by omega⟩ :=
              Fin.ext (by simp [baseL, baseR, lastJ])
            rw [hbase, hleft v₂ baseL]
            constructor
            · exact fun h ↦ Or.inr ⟨rfl, h⟩
            · rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd h hv₂
              · exact h
          · constructor
            · rintro ⟨j, a, b, ha, hb, hadj⟩
              have hv₂_lt : v₂.val < 5 * n := by
                have := v₂.isLt; exact lt_of_le_of_ne (by omega) fun h ↦ hv₂ (Fin.ext h)
              have ha₁_gt : 5 * n < (chainK33CopyMap (n + 1) lastJ a₁).val := by
                rcases a₁ with i | r
                · have hi := i.isLt
                  interval_cases h : i.val
                  · exact absurd (congrArg Sum.inl (Fin.ext h)) ha₁
                  · have : i = 1 := Fin.ext h; subst this; simp [lastJ]
                  · have : i = 2 := Fin.ext h; subst this; simp [lastJ]
                · have hr := r.isLt; simp [lastJ]; omega
              have hga := chainK33CopyMap_ge (n + 1) j a
              have hLa := chainK33CopyMap_le (n + 1) j a
              have hgb := chainK33CopyMap_ge (n + 1) j b
              have hLb := chainK33CopyMap_le (n + 1) j b
              have hva : (chainK33CopyMap (n + 1) j a).val = v₂.val := congrArg Fin.val ha
              have hvb : (chainK33CopyMap (n + 1) j b).val =
                  (chainK33CopyMap (n + 1) lastJ a₁).val := congrArg Fin.val hb
              omega
            · rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact absurd h hv₂
              · exact absurd h ha₁
      · rw [hinv_inr, hinv_inr]
        dsimp only [φ]
        rw [SimpleGraph.glue_adj_inr_inr]
        exact (chainK33CopyEmb (n + 1) lastJ).map_rel_iff }

private lemma reachable_k33 (a b : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable a b := by
  rcases a with i₁ | r₁ <;> rcases b with i₂ | r₂
  · exact (SimpleGraph.Adj.reachable (v := Sum.inr 0) (by simp)).trans
      (SimpleGraph.Adj.reachable (by simp))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (v := Sum.inl 0) (by simp)).trans
      (SimpleGraph.Adj.reachable (by simp))

/-- Every `T_n` (`chainK33Graph n`) is connected. -/
theorem chainK33Graph_connected (n : ℕ) : (chainK33Graph n).Connected := by
  have hzero : ∀ u : Fin (5 * n + 1), (chainK33Graph n).Reachable ⟨0, by omega⟩ u := by
    induction n with
    | zero =>
      intro u
      have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hu
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hlft : ∀ v : Fin (5 * m + 1),
          (chainK33Graph (m + 1)).Reachable ⟨0, by omega⟩ ⟨v.val, by omega⟩ := by
        intro v
        let emb : chainK33Graph m ↪g chainK33Graph (m + 1) :=
          { toFun := fun x ↦ ⟨x.val, by omega⟩
            inj' := fun x y h ↦ Fin.ext (congrArg (Fin.val (n := 5 * (m + 1) + 1)) h)
            map_rel_iff' := by
              intro x y
              constructor
              · rintro ⟨j, a, b, ha, hb, hadj⟩
                have hva : (chainK33CopyMap (m + 1) j a).val = x.val := congrArg Fin.val ha
                have hvb : (chainK33CopyMap (m + 1) j b).val = y.val := congrArg Fin.val hb
                by_cases hj : j.val < m
                · exact ⟨⟨j.val, hj⟩, a, b, Fin.ext hva, Fin.ext hvb, hadj⟩
                · have hjn : j.val = m := by have := j.isLt; omega
                  have := chainK33CopyMap_ge (m + 1) j a
                  have := chainK33CopyMap_ge (m + 1) j b
                  have := x.isLt; have := y.isLt
                  exact False.elim (hadj.ne (chainK33CopyMap_injective (m + 1) j
                    (Fin.ext (by omega))))
              · rintro ⟨j, a, b, ha, hb, hadj⟩
                have hva : (chainK33CopyMap m j a).val = x.val := congrArg Fin.val ha
                have hvb : (chainK33CopyMap m j b).val = y.val := congrArg Fin.val hb
                exact ⟨⟨j.val, by omega⟩, a, b, Fin.ext hva, Fin.ext hvb, hadj⟩ }
        exact (ih v).map emb.toHom
      intro u
      by_cases hu : u.val ≤ 5 * m
      · have heq : (⟨u.val, by omega⟩ : Fin (5 * (m + 1) + 1)) = u := Fin.ext rfl
        exact heq ▸ hlft ⟨u.val, by omega⟩
      · have hreachBase := hlft ⟨5 * m, by omega⟩
        let lastJ : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hlt := u.isLt
        let a : Fin 3 ⊕ Fin 3 := chainK33TailVert (u.val - 5 * m)
        have ha : chainK33CopyMap (m + 1) lastJ a = u := Fin.ext (by
          rw [chainK33CopyMap_tailVert lastJ (by omega)]
          dsimp only [lastJ]
          omega)
        have hbase : chainK33CopyMap (m + 1) lastJ (.inl 0) = ⟨5 * m, by omega⟩ :=
          Fin.ext (by simp [lastJ])
        have hcopy : (chainK33Graph (m + 1)).Reachable ⟨5 * m, by omega⟩ u := by
          rw [← hbase, ← ha]
          exact (reachable_k33 (.inl 0) a).map (chainK33CopyEmb (m + 1) lastJ).toHom
        exact hreachBase.trans hcopy
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v ↦ (hzero u).symm.trans (hzero v), ⟨⟨0, by omega⟩⟩⟩

end ChainK33

section OuterPerimeter

/-- The outer boundary perimeter $P(\alpha)$ of the surface embedding constructed in
Proposition `prop:3dcase3` for a 3-dimensional grid graph $G(\alpha_0, \alpha_1, \alpha_2)$:
`0` if all three parameters are odd, `2 * (α_i + α_j)` if exactly one parameter is even
(summing the two odd parameters), and `2 * (α_0 + α_1 + α_2)` if at least two parameters are
even. -/
def outerPerimeter (α : Fin 3 → ℕ) : ℕ :=
  if (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card = 0 then 0
  else if (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card = 1 then
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 1), α i
  else 2 * (α 0 + α 1 + α 2)

/-- Definitional unfolding of `outerPerimeter`. -/
theorem outerPerimeter_def (α : Fin 3 → ℕ) :
    outerPerimeter α =
      if (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card = 0 then 0
      else if (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card = 1 then
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 1), α i
      else 2 * (α 0 + α 1 + α 2) := by
  rfl

/-- `outerPerimeter` vanishes when all three parameters are odd. -/
@[simp, grind =]
theorem outerPerimeter_all_odd {α : Fin 3 → ℕ} (h : ∀ i : Fin 3, α i % 2 = 1) :
    outerPerimeter α = 0 := by
  have hempty : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0) = ∅ := by
    ext i
    simp [h i]
  simp [outerPerimeter_def, hempty]

/-- `outerPerimeter` when the third parameter is the unique even parameter. -/
@[simp, grind =]
theorem outerPerimeter_one_even {α : Fin 3 → ℕ} (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1)
    (h2 : α 2 % 2 = 0) :
    outerPerimeter α = 2 * α 0 + 2 * α 1 := by
  have heven : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0) = {2} := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  have hodd : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 1) = {0, 1} := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [outerPerimeter_def, heven, hodd]
  simp
  omega

/-- `outerPerimeter` for an arbitrary unique even parameter index `k : Fin 3`. -/
theorem outerPerimeter_one_even_of_unique {α : Fin 3 → ℕ} {k : Fin 3} (hk : α k % 2 = 0)
    (hodd : ∀ i : Fin 3, i ≠ k → α i % 2 = 1) :
    outerPerimeter α = 2 * ∑ i ∈ Finset.univ.erase k, α i := by
  have heven : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have := hodd i hne
      omega
    · rintro rfl; exact hk
  have hoddSet : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 1) = Finset.univ.erase k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    constructor
    · intro hi heq; subst heq; omega
    · intro hne; exact hodd i hne
  rw [outerPerimeter_def, heven, hoddSet]
  simp

/-- `outerPerimeter` when at least two parameters are even. -/
@[simp, grind =]
theorem outerPerimeter_two_or_three_even {α : Fin 3 → ℕ}
    (h : 2 ≤ (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card) :
    outerPerimeter α = 2 * α 0 + 2 * α 1 + 2 * α 2 := by
  rw [outerPerimeter_def]
  split_ifs <;> omega

/-- `outerPerimeter` when the first parameter is odd and the remaining two are even. -/
theorem outerPerimeter_two_even {α : Fin 3 → ℕ} (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0)
    (h2 : α 2 % 2 = 0) :
    outerPerimeter α = 2 * α 0 + 2 * α 1 + 2 * α 2 := by
  refine outerPerimeter_two_or_three_even ?_
  have heven : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0) = {1, 2} := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [heven]
  decide

/-- `outerPerimeter` when all three parameters are even. -/
theorem outerPerimeter_all_even {α : Fin 3 → ℕ} (h : ∀ i : Fin 3, α i % 2 = 0) :
    outerPerimeter α = 2 * α 0 + 2 * α 1 + 2 * α 2 := by
  refine outerPerimeter_two_or_three_even ?_
  have heven : Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0) = Finset.univ := by
    ext i
    simp [h i]
  rw [heven, Finset.card_univ, Fintype.card_fin]
  decide

/-- `outerPerimeter` is invariant under permuting the three coordinates. -/
theorem outerPerimeter_comp (α : Fin 3 → ℕ) (e : Fin 3 ≃ Fin 3) :
    outerPerimeter (α ∘ e) = outerPerimeter α := by
  have hcard : (Finset.univ.filter (fun i : Fin 3 ↦ (α ∘ e) i % 2 = 0)).card =
      (Finset.univ.filter (fun i : Fin 3 ↦ α i % 2 = 0)).card := by
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
    · simpa using hi
    · simpa using hj
  have hsumOdd : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (α ∘ e) i % 2 = 1), (α ∘ e) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ α j % 2 = 1), α j := by
    refine Finset.sum_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩) (fun _ _ ↦ rfl)
    · simpa using hi
    · simpa using hj
  have hsumAll : (α ∘ e) 0 + (α ∘ e) 1 + (α ∘ e) 2 = α 0 + α 1 + α 2 := by
    have h1 : (α ∘ e) 0 + (α ∘ e) 1 + (α ∘ e) 2 = ∑ i : Fin 3, (α ∘ e) i := by
      simp [Fin.sum_univ_three, add_assoc]
    have h2 : α 0 + α 1 + α 2 = ∑ i : Fin 3, α i := by
      simp [Fin.sum_univ_three, add_assoc]
    rw [h1, h2, Function.comp_def]
    exact Equiv.sum_comp e α
  simp only [outerPerimeter_def, hcard, hsumOdd, hsumAll]

end OuterPerimeter

section MinimalGenusGridCollection

/-- The collection $\mathscr{C}_g$ of positive-parameter grid graph parameter tuples whose
grid graph minimally embeds on the closed orientable surface of genus `g`. -/
def minimalGenusGridParams (g : ℕ) :
    Set (Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :=
  {p | (Combinatorics.Grid.gridGraph p.2.1).graphGenus = g}

/-- Definitional unfolding of `minimalGenusGridParams`. -/
theorem minimalGenusGridParams_def (g : ℕ) :
    minimalGenusGridParams g =
      {p : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α} |
        (Combinatorics.Grid.gridGraph p.2.1).graphGenus = g} := by
  rfl

/-- Membership characterization in `minimalGenusGridParams g`. -/
@[simp, grind =]
theorem mem_minimalGenusGridParams_iff (g : ℕ)
    (p : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :
    p ∈ minimalGenusGridParams g ↔ (Combinatorics.Grid.gridGraph p.2.1).graphGenus = g :=
  Iff.rfl

/-- Surface-embedding characterization of membership in `minimalGenusGridParams g`:
`gridGraph p.2.1` embeds orientably on $S_g$ and on no closed orientable surface of smaller
genus `g' < g`. -/
theorem mem_minimalGenusGridParams_iff_embeds (g : ℕ)
    (p : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :
    p ∈ minimalGenusGridParams g ↔
      (Combinatorics.Grid.gridGraph p.2.1).HasOrientableEmbedding g ∧
        ∀ g' < g, ¬ (Combinatorics.Grid.gridGraph p.2.1).HasOrientableEmbedding g' := by
  have _ : Nontrivial (∀ i : Fin p.1, Fin (p.2.1 i + 1)) :=
    nontrivial_gridGraph_vertex p.2.2.1 p.2.2.2
  have horient : (Combinatorics.Grid.gridGraph p.2.1).orientableGenus =
      ((Combinatorics.Grid.gridGraph p.2.1).graphGenus : ℕ∞) :=
    SimpleGraph.orientableGenus_eq_graphGenus (Combinatorics.Grid.connected_gridGraph p.2.1)
  rw [mem_minimalGenusGridParams_iff]
  constructor
  · intro hgen
    refine ⟨?_, fun g' hg' hhas ↦ ?_⟩
    · rw [← SimpleGraph.orientableGenus_le_iff, horient, hgen]
    · rw [← SimpleGraph.orientableGenus_le_iff, horient, hgen, Nat.cast_le] at hhas
      omega
  · rintro ⟨hhas, hno⟩
    rw [← SimpleGraph.orientableGenus_le_iff, horient, Nat.cast_le] at hhas
    refine le_antisymm hhas ?_
    by_contra hlt
    push Not at hlt
    refine hno (Combinatorics.Grid.gridGraph p.2.1).graphGenus hlt ?_
    rw [← SimpleGraph.orientableGenus_le_iff, horient]

/-- For `1 ≤ g`, membership in `minimalGenusGridParams g` is equivalent to orientably embedding
on $S_g$ and not on $S_{g - 1}$. -/
theorem mem_minimalGenusGridParams_iff_embeds_of_pos {g : ℕ} (hg : 1 ≤ g)
    (p : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :
    p ∈ minimalGenusGridParams g ↔
      (Combinatorics.Grid.gridGraph p.2.1).HasOrientableEmbedding g ∧
        ¬ (Combinatorics.Grid.gridGraph p.2.1).HasOrientableEmbedding (g - 1) := by
  rw [mem_minimalGenusGridParams_iff_embeds]
  constructor
  · rintro ⟨hhas, hno⟩
    exact ⟨hhas, hno (g - 1) (by omega)⟩
  · rintro ⟨hhas, hno⟩
    refine ⟨hhas, fun g' hg' hhas' ↦ ?_⟩
    obtain ⟨Φ, ho, hΦ⟩ := (SimpleGraph.hasOrientableEmbedding_iff _ _).mp hhas'
    exact hno ((SimpleGraph.hasOrientableEmbedding_iff _ _).mpr ⟨Φ, ho, hΦ.trans (by omega)⟩)

end MinimalGenusGridCollection

section Conjecture1

/-- Open conjecture on the exact orientable genus of 3-dimensional grid graphs with at least one
even parameter (`conjecture1`): the three parity-case upper bounds for 1, 2, or 3 even parameters
are all equalities. -/
def threeDimEvenGridGenusConjecture : Prop :=
  ∀ α : Fin 3 → ℕ, IsPositiveGridParam α →
    (∀ e : Fin 3 ≃ Fin 3,
      (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 1 → (α ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph α).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(α ∘ e) 0, (α ∘ e) 1, (α ∘ e) 2 - 1]).graphGenus +
            ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + 1) / 4 - 1) ∧
    (∀ e : Fin 3 ≃ Fin 3,
      (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 0 → (α ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph α).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(α ∘ e) 0, (α ∘ e) 1 - 1, (α ∘ e) 2 - 1]).graphGenus +
            ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + (α ∘ e) 2) / 4 - 1) ∧
    ((∀ i : Fin 3, α i % 2 = 0) →
      (Combinatorics.Grid.gridGraph α).graphGenus =
        (Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
          (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1)

/-- Definitional unfolding of `threeDimEvenGridGenusConjecture`. -/
theorem threeDimEvenGridGenusConjecture_def :
    threeDimEvenGridGenusConjecture =
      ∀ α : Fin 3 → ℕ, IsPositiveGridParam α →
        (∀ e : Fin 3 ≃ Fin 3,
          (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 1 → (α ∘ e) 2 % 2 = 0 →
            (Combinatorics.Grid.gridGraph α).graphGenus =
              (Combinatorics.Grid.gridGraph
                ![(α ∘ e) 0, (α ∘ e) 1, (α ∘ e) 2 - 1]).graphGenus +
                ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + 1) / 4 - 1) ∧
        (∀ e : Fin 3 ≃ Fin 3,
          (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 0 → (α ∘ e) 2 % 2 = 0 →
            (Combinatorics.Grid.gridGraph α).graphGenus =
              (Combinatorics.Grid.gridGraph
                ![(α ∘ e) 0, (α ∘ e) 1 - 1, (α ∘ e) 2 - 1]).graphGenus +
                ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + (α ∘ e) 2) / 4 - 1) ∧
        ((∀ i : Fin 3, α i % 2 = 0) →
          (Combinatorics.Grid.gridGraph α).graphGenus =
            (Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
              (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1) := by
  rfl

/-- Logical equivalence unfolding `threeDimEvenGridGenusConjecture`. -/
theorem threeDimEvenGridGenusConjecture_iff :
    threeDimEvenGridGenusConjecture ↔
      ∀ α : Fin 3 → ℕ, IsPositiveGridParam α →
        (∀ e : Fin 3 ≃ Fin 3,
          (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 1 → (α ∘ e) 2 % 2 = 0 →
            (Combinatorics.Grid.gridGraph α).graphGenus =
              (Combinatorics.Grid.gridGraph
                ![(α ∘ e) 0, (α ∘ e) 1, (α ∘ e) 2 - 1]).graphGenus +
                ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + 1) / 4 - 1) ∧
        (∀ e : Fin 3 ≃ Fin 3,
          (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 0 → (α ∘ e) 2 % 2 = 0 →
            (Combinatorics.Grid.gridGraph α).graphGenus =
              (Combinatorics.Grid.gridGraph
                ![(α ∘ e) 0, (α ∘ e) 1 - 1, (α ∘ e) 2 - 1]).graphGenus +
                ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + (α ∘ e) 2) / 4 - 1) ∧
        ((∀ i : Fin 3, α i % 2 = 0) →
          (Combinatorics.Grid.gridGraph α).graphGenus =
            (Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
              (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1) :=
  Iff.rfl

end Conjecture1

end Papers.arxiv_2104_12270
