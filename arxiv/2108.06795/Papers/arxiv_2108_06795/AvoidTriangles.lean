module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.VPlus10
public import Papers.arxiv_2108_06795.SmallGirthEight

/-!
# Characterization of Triangle-Free Symmetric Configurations (`v = 15` or `v ≥ 17`)

Formalization in Lean under standard Lean axioms of the complete Section 2 existence spectrum
for triangle-free symmetric configurations $v_3$ from Erskine, Griggs, and Širáň,
*"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795v1`,
`arXiv:2108.06795`).

Combining the small-order impossibility theorems (`15 ≤ v` and `v ≠ 16`) from
`Papers.arxiv_2108_06795.SmallGirthEight`, the `15_3` Cremona–Richmond configuration from
`Papers.arxiv_2108_06795.BipartiteGirthEight`, the recursive `v ↦ v + 5` Levi-graph gadget from
`Papers.arxiv_2108_06795.VPlus10`, and all six explicit base configurations displayed in Section 2
of `arXiv:2108.06795v1` (`v = 17`, all three configurations for `v = 18`, `v = 19`, and `v = 21`),
we establish that a symmetric configuration $v_3$ with no triangles exists if and only if
`v = 15 ∨ 17 ≤ v`.

## Main declarations

- `Papers.arxiv_2108_06795.BlockPoint`, `Papers.arxiv_2108_06795.BlockLine`:
  type-distinct finite point and line carriers on `v` elements induced by a `3`-element block table
  `Fin v → Fin 3 → Fin v`.
- `Papers.arxiv_2108_06795.exists_connected_triangleFree_seventeen`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_eighteen`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_eighteen_second`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_eighteen_third`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_nineteen`,
  `Papers.arxiv_2108_06795.exists_connected_triangleFree_twentyOne`:
  verified connected, triangle-free `3`-symmetric configurations whose Levi incidence graphs have
  extended girth `8` and contain an embedded `10`-cycle for all six explicit block tables in the
  paper (`v = 17`, the three `v = 18` tables, `v = 19`, and `v = 21`).
- `Papers.arxiv_2108_06795.avoidtri`:
  there exists a connected symmetric configuration $v_3$ with no triangles if and only if
  `v = 15 ∨ 17 ≤ v`.
- `Papers.arxiv_2108_06795.avoidtri_triangleCount`:
  reformulation of `avoidtri` in terms of `triangleCount P L = 0`.
- `Papers.arxiv_2108_06795.avoidtri_any`:
  characterization for arbitrary (not necessarily connected) nonempty finite partial linear
  `3`-symmetric configurations $v_3$.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`), Section
  ``:
  - Theorem `` (`Fragments.tex`, lines 123–153): complete characterization
    `v = 15` or `v ≥ 17`, together with the six explicit block tables on lines 133–150 (`17_3`,
    the three `18_3` configurations, `19_3`, and `21_3`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

/-! ### Verified block-table builder for explicit symmetric configurations $v_3$ -/

section BlockTableBuilder

/-- Point carrier of an explicit block-table configuration on `v` points. -/
@[ext]
structure BlockPoint (v : ℕ) where
  /-- Underlying index in `Fin v`. -/
  idx : Fin v
  deriving DecidableEq

/-- Line carrier of an explicit block-table configuration on `v` blocks of size `3`. -/
@[ext]
structure BlockLine {v : ℕ} (_blocks : Fin v → Fin 3 → Fin v) where
  /-- Underlying block index in `Fin v`. -/
  idx : Fin v
  deriving DecidableEq

/-- Canonical equivalence `BlockPoint v ≃ Fin v`. -/
@[expose] def blockPointEquiv (v : ℕ) : BlockPoint v ≃ Fin v :=
  ⟨BlockPoint.idx, BlockPoint.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence `BlockLine blocks ≃ Fin v`. -/
@[expose] def blockLineEquiv {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    BlockLine blocks ≃ Fin v :=
  ⟨BlockLine.idx, BlockLine.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite type instance on `BlockPoint v`. -/
instance instFintypeBlockPoint (v : ℕ) : Fintype (BlockPoint v) :=
  Fintype.ofEquiv (Fin v) (blockPointEquiv v).symm

/-- Finite type instance on `BlockLine blocks`. -/
instance instFintypeBlockLine {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    Fintype (BlockLine blocks) :=
  Fintype.ofEquiv (Fin v) (blockLineEquiv blocks).symm

/-- `BlockPoint v` has cardinality `v`. -/
@[simp] lemma card_blockPoint (v : ℕ) : Fintype.card (BlockPoint v) = v :=
  (Fintype.card_congr (blockPointEquiv v)).trans (Fintype.card_fin v)

/-- `BlockLine blocks` has cardinality `v`. -/
@[simp] lemma card_blockLine {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    Fintype.card (BlockLine blocks) = v :=
  (Fintype.card_congr (blockLineEquiv blocks)).trans (Fintype.card_fin v)

/-- Boolean incidence test for a `3`-element block table `blocks : Fin v → Fin 3 → Fin v`. -/
@[expose] def blockIncB {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) (p l : Fin v) : Bool :=
  blocks l 0 == p || blocks l 1 == p || blocks l 2 == p

/-- Definitional unfolding of `blockIncB`. -/
lemma blockIncB_def {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    blockIncB blocks = fun p l ↦ (blocks l 0 == p || blocks l 1 == p || blocks l 2 == p) := by
  rfl

/-- Evaluation of `blockIncB`. -/
@[simp, grind =] lemma blockIncB_apply {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) (p l : Fin v) :
    blockIncB blocks p l = (blocks l 0 == p || blocks l 1 == p || blocks l 2 == p) := by
  rfl

/-- Point-line incidence on `(BlockPoint v, BlockLine blocks)` given by occurrence in the `3`-tuple
`blocks l.idx`. -/
instance instMembershipBlock {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    Membership (BlockPoint v) (BlockLine blocks) :=
  ⟨fun l p ↦ blockIncB blocks p.idx l.idx = true⟩

/-- Decidable point-line incidence on `(BlockPoint v, BlockLine blocks)`. -/
instance instDecidableMemBlock {v : ℕ} (blocks : Fin v → Fin 3 → Fin v)
    (p : BlockPoint v) (l : BlockLine blocks) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (blockIncB blocks p.idx l.idx = true))

/-- Explicit characterization of point-line incidence on `(BlockPoint v, BlockLine blocks)`. -/
lemma block_mem_iff {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    {p : BlockPoint v} {l : BlockLine blocks} :
    p ∈ l ↔ blockIncB blocks p.idx l.idx = true := Iff.rfl

private def anyFinB : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f 0 || anyFinB n (fun i ↦ f i.succ)

private lemma anyFinB_eq_true :
    ∀ {n : ℕ} {f : Fin n → Bool}, anyFinB n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by simp [anyFinB]
  | n + 1, f => by
    simp only [anyFinB, Bool.or_eq_true, anyFinB_eq_true]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩),
      fun ⟨i, hi⟩ ↦ Fin.cases (Or.inl ·) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi⟩

private def allFinB (n : ℕ) (f : Fin n → Bool) : Bool :=
  !(anyFinB n (fun i ↦ !(f i)))

private lemma allFinB_eq_true {n : ℕ} {f : Fin n → Bool} :
    allFinB n f = true ↔ ∀ i : Fin n, f i = true := by
  rw [allFinB, Bool.not_eq_true', Bool.eq_false_iff, Ne, anyFinB_eq_true]
  simp

private def countFinB : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => (if f 0 then 1 else 0) + countFinB n (fun i ↦ f i.succ)

private lemma countFinB_eq_card_filter :
    ∀ (n : ℕ) (f : Fin n → Bool),
      countFinB n f = ((Finset.univ : Finset (Fin n)).filter (fun i ↦ f i = true)).card
  | 0, f => by simp [countFinB]
  | n + 1, f => by
    rw [countFinB, countFinB_eq_card_filter n, Fin.univ_succ, Finset.filter_cons]
    split_ifs with h0
    · rw [Finset.card_cons, add_comm, Finset.filter_map, Finset.card_map]; rfl
    · rw [zero_add, Finset.filter_map, Finset.card_map]; rfl

/-- Boolean check for `PartialLinear` and `IsSymmetricConfig _ _ 3`: every point lies on `3`
blocks, every block has `3` points, and no two distinct blocks share `2` distinct points. -/
private def validSymm3B {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) : Bool :=
  allFinB v (fun p ↦ countFinB v (fun l ↦ blockIncB blocks p l) == 3) &&
  allFinB v (fun l ↦ countFinB v (fun p ↦ blockIncB blocks p l) == 3) &&
  allFinB v (fun l₁ ↦ allFinB v (fun l₂ ↦
    l₁ == l₂ || countFinB v (fun p ↦ blockIncB blocks p l₁ && blockIncB blocks p l₂) ≤ 1))

private lemma partialLinear_of_validSymm3B {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    (hv : validSymm3B blocks = true) :
    Configuration.PartialLinear (BlockPoint v) (BlockLine blocks) := by
  simp only [validSymm3B, Bool.and_eq_true, allFinB_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hv
  refine ⟨fun {p₁ p₂ l₁ l₂} hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂ ↦ ?_⟩
  rw [or_iff_not_imp_right]
  intro hne
  have hle1 : countFinB v (fun p ↦ blockIncB blocks p l₁.idx && blockIncB blocks p l₂.idx) ≤ 1 :=
    (hv.2 l₁.idx l₂.idx).resolve_left (fun h ↦ hne (BlockLine.ext h))
  rw [countFinB_eq_card_filter] at hle1
  have hm₁ : p₁.idx ∈ Finset.univ.filter
      (fun p ↦ (blockIncB blocks p l₁.idx && blockIncB blocks p l₂.idx) = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr ⟨hp₁l₁, hp₁l₂⟩⟩
  have hm₂ : p₂.idx ∈ Finset.univ.filter
      (fun p ↦ (blockIncB blocks p l₁.idx && blockIncB blocks p l₂.idx) = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr ⟨hp₂l₁, hp₂l₂⟩⟩
  exact BlockPoint.ext (Finset.card_le_one_iff.mp hle1 hm₁ hm₂)

private lemma isSymmetricConfig_of_validSymm3B {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    (hv : validSymm3B blocks = true) :
    Configuration.IsSymmetricConfig (BlockPoint v) (BlockLine blocks) 3 := by
  simp only [validSymm3B, Bool.and_eq_true, allFinB_eq_true, beq_iff_eq] at hv
  rw [Configuration.isSymmetricConfig_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun p ↦ ?_⟩, ⟨fun _ ↦ inferInstance, fun l ↦ ?_⟩⟩
  · have hc := hv.1.1 p.idx
    rw [countFinB_eq_card_filter] at hc
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, ← hc, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun ⟨l, hl⟩ ↦ ⟨l.idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩,
       fun ⟨j, hj⟩ ↦ ⟨⟨j⟩, (Finset.mem_filter.mp hj).2⟩,
       fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  · have hc := hv.1.2 l.idx
    rw [countFinB_eq_card_filter] at hc
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, ← hc, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩,
       fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, (Finset.mem_filter.mp hi).2⟩,
       fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Fast Boolean check for triangle-freeness: for every pair of distinct blocks `l₁, l₂` and every
point `p₁ = blocks l₁ a` also lying on `l₂`, no other point `p₂ = blocks l₁ b` (`p₂ ≠ p₁`) and
point `p₃ = blocks l₂ c` (`p₃ ≠ p₁, p₂`) lie on a common third block `l₃`. -/
private def noTrianglesB {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) : Bool :=
  allFinB v (fun l₁ ↦ allFinB v (fun l₂ ↦
    l₁ == l₂ ||
    allFinB 3 (fun a ↦
      let p₁ := blocks l₁ a
      !(blockIncB blocks p₁ l₂) ||
      allFinB 3 (fun b ↦
        let p₂ := blocks l₁ b
        p₂ == p₁ ||
        allFinB 3 (fun c ↦
          let p₃ := blocks l₂ c
          p₃ == p₁ || p₃ == p₂ ||
          allFinB v (fun l₃ ↦
            l₃ == l₁ || l₃ == l₂ || !(blockIncB blocks p₂ l₃ && blockIncB blocks p₃ l₃)))))))

private lemma mem_blocks_of_incB {v : ℕ} {blocks : Fin v → Fin 3 → Fin v} {p l : Fin v}
    (h : blockIncB blocks p l = true) : ∃ a : Fin 3, blocks l a = p := by
  simp only [blockIncB, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h0 | h1) | h2
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

private lemma hasNoTriangles_of_noTrianglesB {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    (hntB : noTrianglesB blocks = true) :
    Configuration.HasNoTriangles (BlockPoint v) (BlockLine blocks) := by
  rw [Configuration.hasNoTriangles_iff]
  intro p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
  simp only [noTrianglesB, allFinB_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hntB
  obtain ⟨a, ha⟩ := mem_blocks_of_incB (block_mem_iff.mp h₂₁)
  obtain ⟨b, hb⟩ := mem_blocks_of_incB (block_mem_iff.mp h₁₁)
  obtain ⟨c, hc⟩ := mem_blocks_of_incB (block_mem_iff.mp h₃₂)
  have hstep1 := (hntB l₁.idx l₂.idx).resolve_left (fun h ↦ hl₁₂ (BlockLine.ext h)) a
  rw [ha] at hstep1
  have h22' : blockIncB blocks p₂.idx l₂.idx = true := block_mem_iff.mp h₂₂
  have hstep2 := (hstep1.resolve_left (by rw [h22']; decide)) b
  rw [hb] at hstep2
  have hstep3 := (hstep2.resolve_left (fun h ↦ hp₁₂ (BlockPoint.ext h))) c
  rw [hc] at hstep3
  have hstep4 := (hstep3.resolve_left fun h ↦ h.elim
    (fun h2 ↦ hp₂₃.symm (BlockPoint.ext h2)) (fun h1 ↦ hp₁₃.symm (BlockPoint.ext h1))) l₃.idx
  have hstep5 := hstep4.resolve_left fun h ↦ h.elim
    (fun h1 ↦ hl₁₃.symm (BlockLine.ext h1)) (fun h2 ↦ hl₂₃.symm (BlockLine.ext h2))
  have hboth : (blockIncB blocks p₁.idx l₃.idx && blockIncB blocks p₃.idx l₃.idx) = true :=
    Bool.and_eq_true_iff.mpr ⟨h₁₃, h₃₃⟩
  exact Bool.false_ne_true (hstep5.symm.trans hboth)

private def blockAdjB {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    Fin v ⊕ Fin v → Fin v ⊕ Fin v → Bool
  | Sum.inl p, Sum.inr l => blockIncB blocks p l
  | Sum.inr l, Sum.inl p => blockIncB blocks p l
  | _, _ => false

private lemma blockAdjB_adj {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    {u w : Fin v ⊕ Fin v} (h : blockAdjB blocks u w = true) :
    (Configuration.leviGraph (BlockPoint v) (BlockLine blocks)).Adj
      (Sum.map BlockPoint.mk BlockLine.mk u) (Sum.map BlockPoint.mk BlockLine.mk w) := by
  rcases u with p | l <;> rcases w with q | m
  · simp [blockAdjB] at h
  · exact Configuration.leviGraph_adj_inl_inr.mpr h
  · exact Configuration.leviGraph_adj_inr_inl.mpr h
  · simp [blockAdjB] at h

private def blockStepB {v : ℕ} (blocks : Fin v → Fin 3 → Fin v) :
    ℕ → Fin v ⊕ Fin v → Fin v ⊕ Fin v → Bool
  | 0, u, w => u == w
  | k + 1, u, w =>
      blockStepB blocks k u w ||
      anyFinB v (fun p ↦ blockStepB blocks k u (Sum.inl p) && blockAdjB blocks (Sum.inl p) w) ||
      anyFinB v (fun l ↦ blockStepB blocks k u (Sum.inr l) && blockAdjB blocks (Sum.inr l) w)

private lemma blockStepB_reachable {v : ℕ} {blocks : Fin v → Fin 3 → Fin v} :
    ∀ {k : ℕ} {u w : Fin v ⊕ Fin v}, blockStepB blocks k u w = true →
      (Configuration.leviGraph (BlockPoint v) (BlockLine blocks)).Reachable
        (Sum.map BlockPoint.mk BlockLine.mk u) (Sum.map BlockPoint.mk BlockLine.mk w)
  | 0, u, w, h => by
    rw [blockStepB, beq_iff_eq] at h; subst h; exact SimpleGraph.Reachable.refl _
  | k + 1, u, w, h => by
    simp only [blockStepB, Bool.or_eq_true, anyFinB_eq_true, Bool.and_eq_true] at h
    rcases h with (hk | ⟨p, hp1, hp2⟩) | ⟨l, hl1, hl2⟩
    · exact blockStepB_reachable hk
    · exact (blockStepB_reachable hp1).trans (blockAdjB_adj hp2).reachable
    · exact (blockStepB_reachable hl1).trans (blockAdjB_adj hl2).reachable

private def connectedFromZeroB {v : ℕ} [NeZero v] (blocks : Fin v → Fin 3 → Fin v)
    (depth : ℕ) : Bool :=
  allFinB v (fun p ↦ blockStepB blocks depth (Sum.inl 0) (Sum.inl p)) &&
  allFinB v (fun l ↦ blockStepB blocks depth (Sum.inl 0) (Sum.inr l))

private lemma connected_leviGraph_of_connectedFromZeroB {v : ℕ} [NeZero v]
    {blocks : Fin v → Fin 3 → Fin v} {depth : ℕ}
    (hc : connectedFromZeroB blocks depth = true) :
    (Configuration.leviGraph (BlockPoint v) (BlockLine blocks)).Connected := by
  simp only [connectedFromZeroB, Bool.and_eq_true, allFinB_eq_true] at hc
  have _ : Nonempty (BlockPoint v ⊕ BlockLine blocks) := ⟨Sum.inl ⟨0⟩⟩
  have hr0 : ∀ u : BlockPoint v ⊕ BlockLine blocks,
      (Configuration.leviGraph (BlockPoint v) (BlockLine blocks)).Reachable (Sum.inl ⟨0⟩) u := by
    intro u
    cases u with
    | inl pt =>
      cases pt with
      | mk p => exact blockStepB_reachable (u := Sum.inl 0) (w := Sum.inl p) (hc.1 p)
    | inr ln =>
      cases ln with
      | mk l => exact blockStepB_reachable (u := Sum.inl 0) (w := Sum.inr l) (hc.2 l)
  exact ⟨fun u w ↦ (hr0 u).symm.trans (hr0 w)⟩

private def validTenCycleB {v : ℕ} (blocks : Fin v → Fin 3 → Fin v)
    (cyc : Fin 10 → Fin v ⊕ Fin v) : Bool :=
  allFinB 10 (fun i ↦ allFinB 10 (fun j ↦ i == j || !(cyc i == cyc j))) &&
  allFinB 10 (fun i ↦ blockAdjB blocks (cyc i) (cyc (i + 1)))

private lemma hasTenCycle_of_validTenCycleB {v : ℕ} {blocks : Fin v → Fin 3 → Fin v}
    {cyc : Fin 10 → Fin v ⊕ Fin v} (h : validTenCycleB blocks cyc = true) :
    HasTenCycle (Configuration.leviGraph (BlockPoint v) (BlockLine blocks)) := by
  simp only [validTenCycleB, Bool.and_eq_true, allFinB_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  refine ⟨fun i ↦ Sum.map BlockPoint.mk BlockLine.mk (cyc i), fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_contra hne
    have hmap_inj : Function.Injective
        (Sum.map (BlockPoint.mk (v := v)) (BlockLine.mk (_blocks := blocks))) :=
      Function.Injective.sumMap (fun _ _ h' ↦ congrArg BlockPoint.idx h')
        (fun _ _ h' ↦ congrArg BlockLine.idx h')
    exact (h.1 i j).resolve_left hne (hmap_inj hij)
  · exact blockAdjB_adj (h.2 i)

/-- Combined verification package producing a connected, triangle-free `3`-symmetric configuration
on `v` points and `v` lines whose Levi graph has extended girth `8` and contains a `10`-cycle. -/
private lemma exists_base_config_of_table {v : ℕ} [NeZero v]
    (blocks : Fin v → Fin 3 → Fin v) (depth : ℕ) (cyc : Fin 10 → Fin v ⊕ Fin v)
    (hvalid : validSymm3B blocks = true) (hntB : noTrianglesB blocks = true)
    (hconnB : connectedFromZeroB blocks depth = true)
    (hcycB : validTenCycleB blocks cyc = true) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = v ∧
      Fintype.card L = v ∧
      IsConnectedSymmetricConfig P L ∧
      Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) := by
  have hpl := partialLinear_of_validSymm3B hvalid
  have hsym := isSymmetricConfig_of_validSymm3B hvalid
  exact ⟨BlockPoint v, BlockLine blocks, inferInstance, inferInstance, inferInstance,
    card_blockPoint v, card_blockLine blocks,
    ⟨hpl, hsym, connected_leviGraph_of_connectedFromZeroB hconnB⟩,
    hasNoTriangles_of_noTrianglesB hntB,
    hasTenCycle_of_validTenCycleB hcycB⟩

end BlockTableBuilder

/-! ### Explicit base configurations for `v = 17, 18, 19, 21` from Section 2 -/

section ExplicitBaseConfigurations

/-- Block table for the unique triangle-free configuration $17_3$ (`Fragments.tex`, line 133):
`012 034 056 178 19a 2bc 2de 37b 39d 48e 4af 58c 5df 6ab 6eg 7fg 9cg`. -/
private def blocks17 : Fin 17 → Fin 3 → Fin 17 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 14], ![4, 10, 15], ![5, 8, 12],
    ![5, 13, 15], ![6, 10, 11], ![6, 14, 16], ![7, 15, 16], ![9, 12, 16]]

private def cyc17 : Fin 10 → Fin 17 ⊕ Fin 17 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 3, Sum.inl 7,
    Sum.inr 7, Sum.inl 11, Sum.inr 13, Sum.inl 6, Sum.inr 2]

/-- Existence of a connected, triangle-free `3`-symmetric configuration on `17` points whose Levi
graph contains a `10`-cycle (`17_3`). -/
theorem exists_connected_triangleFree_seventeen :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 17 ∧ Fintype.card L = 17 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks17 5 cyc17 (by decide) (by decide) (by decide) (by decide)

/-- First block table for $18_3$ (`Fragments.tex`, line 135):
`012 034 056 178 19a 2bc 2de 37b 39d 48c 4af 58g 5ae 6ch 6df 7eh 9gh bfg`. -/
private def blocks18First : Fin 18 → Fin 3 → Fin 18 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 12], ![4, 10, 15], ![5, 8, 16],
    ![5, 10, 14], ![6, 12, 17], ![6, 13, 15], ![7, 14, 17], ![9, 16, 17], ![11, 15, 16]]

private def cyc18First : Fin 10 → Fin 18 ⊕ Fin 18 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 3, Sum.inl 7,
    Sum.inr 15, Sum.inl 14, Sum.inr 12, Sum.inl 5, Sum.inr 2]

/-- Existence of a connected, triangle-free `3`-symmetric configuration on `18` points whose Levi
graph contains a `10`-cycle (first `18_3` configuration, `Fragments.tex`, line 135). -/
theorem exists_connected_triangleFree_eighteen :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 18 ∧ Fintype.card L = 18 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks18First 5 cyc18First
    (by decide) (by decide) (by decide) (by decide)

/-- Second block table for $18_3$ (`Fragments.tex`, line 137):
`012 034 056 178 19a 2bc 2de 37b 39d 48c 4fg 58e 59f 6ch 6dg 7fh abg aeh`. -/
private def blocks18Second : Fin 18 → Fin 3 → Fin 18 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 12], ![4, 15, 16], ![5, 8, 14],
    ![5, 9, 15], ![6, 12, 17], ![6, 13, 16], ![7, 15, 17], ![10, 11, 16], ![10, 14, 17]]

private def cyc18Second : Fin 10 → Fin 18 ⊕ Fin 18 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 3, Sum.inl 7,
    Sum.inr 15, Sum.inl 15, Sum.inr 10, Sum.inl 4, Sum.inr 1]

/-- Verification of the second explicit `18_3` configuration (`Fragments.tex`, line 137). -/
theorem exists_connected_triangleFree_eighteen_second :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 18 ∧ Fintype.card L = 18 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks18Second 5 cyc18Second
    (by decide) (by decide) (by decide) (by decide)

/-- Third block table for $18_3$ (`Fragments.tex`, line 139):
`012 034 056 178 19a 2bc 2de 37b 39d 48e 4af 57g 5df 68c 69h acg bfh egh`. -/
private def blocks18Third : Fin 18 → Fin 3 → Fin 18 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 14], ![4, 10, 15], ![5, 7, 16],
    ![5, 13, 15], ![6, 8, 12], ![6, 9, 17], ![10, 12, 16], ![11, 15, 17], ![14, 16, 17]]

private def cyc18Third : Fin 10 → Fin 18 ⊕ Fin 18 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 4, Sum.inl 9,
    Sum.inr 8, Sum.inl 13, Sum.inr 12, Sum.inl 5, Sum.inr 2]

/-- Verification of the third explicit `18_3` configuration (`Fragments.tex`, line 139). -/
theorem exists_connected_triangleFree_eighteen_third :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 18 ∧ Fintype.card L = 18 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks18Third 5 cyc18Third
    (by decide) (by decide) (by decide) (by decide)

/-- Block table for $19_3$ (`Fragments.tex`, line 147):
`012 034 056 178 19a 2bc 2de 37b 39d 48c 4af 57e 5ag 68h 69i bfh cgi dgh efi`. -/
private def blocks19 : Fin 19 → Fin 3 → Fin 19 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 12], ![4, 10, 15], ![5, 7, 14],
    ![5, 10, 16], ![6, 8, 17], ![6, 9, 18], ![11, 15, 17], ![12, 16, 18],
    ![13, 16, 17], ![14, 15, 18]]

private def cyc19 : Fin 10 → Fin 19 ⊕ Fin 19 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 5, Sum.inl 11,
    Sum.inr 7, Sum.inl 7, Sum.inr 11, Sum.inl 5, Sum.inr 2]

/-- Existence of a connected, triangle-free `3`-symmetric configuration on `19` points whose Levi
graph contains a `10`-cycle (`19_3`). -/
theorem exists_connected_triangleFree_nineteen :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 19 ∧ Fintype.card L = 19 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks19 5 cyc19 (by decide) (by decide) (by decide) (by decide)

/-- Block table for $21_3$ (`Fragments.tex`, line 149):
`012 034 056 178 19a 2bc 2de 37b 39d 48c 4af 57e 5gh 68i 6fj 9gk ahi bfg cjk dhj eik`. -/
private def blocks21 : Fin 21 → Fin 3 → Fin 21 :=
  ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 7, 8], ![1, 9, 10], ![2, 11, 12],
    ![2, 13, 14], ![3, 7, 11], ![3, 9, 13], ![4, 8, 12], ![4, 10, 15], ![5, 7, 14],
    ![5, 16, 17], ![6, 8, 18], ![6, 15, 19], ![9, 16, 20], ![10, 17, 18],
    ![11, 15, 16], ![12, 19, 20], ![13, 17, 19], ![14, 18, 20]]

private def cyc21 : Fin 10 → Fin 21 ⊕ Fin 21 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 4, Sum.inl 9,
    Sum.inr 15, Sum.inl 16, Sum.inr 12, Sum.inl 5, Sum.inr 2]

/-- Existence of a connected, triangle-free `3`-symmetric configuration on `21` points whose Levi
graph contains a `10`-cycle (`21_3`). -/
theorem exists_connected_triangleFree_twentyOne :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 21 ∧ Fintype.card L = 21 ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  exists_base_config_of_table blocks21 6 cyc21 (by decide) (by decide) (by decide) (by decide)

end ExplicitBaseConfigurations

/-! ### Recursive `+ 5` existence and complete characterization (`avoidtri`) -/

section AvoidTrianglesTheorem

/-- Inductive existence across all residue classes modulo `5`: for every `v` satisfying
`v = 15 ∨ 17 ≤ v`, there exists a connected, triangle-free `3`-symmetric configuration on `v`
points and `v` lines whose Levi incidence graph contains an embedded `10`-cycle. -/
theorem exists_connected_triangleFree_with_tenCycle {v : ℕ} (hv : v = 15 ∨ 17 ≤ v) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = v ∧ Fintype.card L = v ∧
      IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) := by
  induction v using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 15 with rfl | hne15
    · exact exists_connected_triangleFree_fifteen
    · have hn17 : 17 ≤ n := hv.resolve_left hne15
      by_cases hlt22 : n < 22
      · interval_cases n
        · exact exists_connected_triangleFree_seventeen
        · exact exists_connected_triangleFree_eighteen
        · exact exists_connected_triangleFree_nineteen
        · obtain ⟨P, L, _, _, _, hpl, hsym, hp, hl, hconn, hnt, hten⟩ :=
            exists_connected_triangleFree_twenty
          exact ⟨P, L, inferInstance, inferInstance, inferInstance, hp, hl,
            ⟨hpl, hsym, hconn⟩, hnt, hten⟩
        · exact exists_connected_triangleFree_twentyOne
      · have hprev : n - 5 = 15 ∨ 17 ≤ n - 5 := by omega
        obtain ⟨P₀, L₀, _, _, _, hp₀, hl₀, hconn₀, hnt₀, hten₀⟩ :=
          ih (n - 5) (by omega) hprev
        have _ := hconn₀.partialLinear
        have _ := hconn₀.isSymmetricConfig
        obtain ⟨P', L', _, _, _, hpl', hsym', hp', hl', hc', hnt', hten'⟩ :=
          exists_connected_triangleFree_add_five hp₀ hl₀ hconn₀.connected_leviGraph hnt₀ hten₀
        have hadd : n - 5 + 5 = n := by omega
        exact ⟨P', L', inferInstance, inferInstance, inferInstance, hadd ▸ hp', hadd ▸ hl',
          ⟨hpl', hsym', hc'⟩, hnt', hten'⟩

/-- Main existence characterization of Section 2 (``): there exists a connected
symmetric configuration $v_3$ with no triangles if and only if `v = 15` or `17 ≤ v`. -/
theorem avoidtri (v : ℕ) :
    (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = v ∧ IsConnectedSymmetricConfig P L ∧ Configuration.HasNoTriangles P L) ↔
      v = 15 ∨ 17 ≤ v := by
  constructor
  · rintro ⟨P, L, _, _, _, rfl, hconn, hnt⟩
    have _ := hconn.partialLinear
    have _ := hconn.isSymmetricConfig
    have _ := hconn.nonempty_points
    have h15 : 15 ≤ Fintype.card P := fifteen_le_card_points_of_hasNoTriangles hnt
    have hne16 : Fintype.card P ≠ 16 := card_points_ne_sixteen_of_hasNoTriangles hnt
    omega
  · intro hv
    obtain ⟨P, L, _, _, _, hp, _, hconn, hnt, _⟩ := exists_connected_triangleFree_with_tenCycle hv
    exact ⟨P, L, inferInstance, inferInstance, inferInstance, hp, hconn, hnt⟩

/-- Reformulation of `avoidtri` in terms of `triangleCount P L = 0` (`t = 0`). -/
theorem avoidtri_triangleCount (v : ℕ) :
    (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : DecidableEq P) (_ : DecidableEq L) (_ : ∀ p : P, ∀ l : L, Decidable (p ∈ l)),
      Fintype.card P = v ∧ IsConnectedSymmetricConfig P L ∧ triangleCount P L = 0) ↔
      v = 15 ∨ 17 ≤ v := by
  rw [← avoidtri v]
  constructor
  · rintro ⟨P, L, _, _, _, _, _, _, hp, hconn, ht0⟩
    have _ := hconn.partialLinear
    exact ⟨P, L, inferInstance, inferInstance, inferInstance, hp, hconn,
      triangleCount_eq_zero_iff_hasNoTriangles.mp ht0⟩
  · rintro ⟨P, L, _, _, _, hp, hconn, hnt⟩
    classical
    have _ := hconn.partialLinear
    exact ⟨P, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hp, hconn, triangleCount_eq_zero_iff_hasNoTriangles.mpr hnt⟩

/-- Characterization for arbitrary (not necessarily connected) nonempty finite partial linear
`3`-symmetric configurations $v_3$: since neither `15 ≤ v` nor `v ≠ 16` requires connectivity, the
existence spectrum is identical (`v = 15 ∨ 17 ≤ v`). -/
theorem avoidtri_any (v : ℕ) :
    (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (_ : Nonempty P)
      (_ : Configuration.PartialLinear P L) (_ : Configuration.IsSymmetricConfig P L 3),
      Fintype.card P = v ∧ Configuration.HasNoTriangles P L) ↔
      v = 15 ∨ 17 ≤ v := by
  constructor
  · rintro ⟨P, L, _, _, _, _, _, _, rfl, hnt⟩
    have h15 : 15 ≤ Fintype.card P := fifteen_le_card_points_of_hasNoTriangles hnt
    have hne16 : Fintype.card P ≠ 16 := card_points_ne_sixteen_of_hasNoTriangles hnt
    omega
  · intro hv
    obtain ⟨P, L, _, _, _, hp, hconn, hnt⟩ := (avoidtri v).mpr hv
    exact ⟨P, L, inferInstance, inferInstance, inferInstance, hconn.nonempty_points,
      hconn.partialLinear, hconn.isSymmetricConfig, hp, hnt⟩

end AvoidTrianglesTheorem

end Papers.arxiv_2108_06795

end
