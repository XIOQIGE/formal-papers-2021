module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.Defs
public import Papers.arxiv_2111_05780.DisjointBST
public import Papers.arxiv_2111_05780.TreeCubeHamiltonian
public import Papers.arxiv_2111_05780.TreeTwoSplit
public import Papers.arxiv_2111_05780.TreeThreePartition

/-!
# Balanced Tree Partitioning Theorem (Section 4.2, Theorem 9)

This module combines the `k = 2` split (`TreeTwoSplit`), `k = 3` partition (`TreeThreePartition`),
and `k ≥ 4` tree-cube Hamiltonian slicing (`TreeCubeHamiltonian`) into **Theorem 9**
(`\label{partitioning-thr}`, `main.tex:449-530`) together with its matching tightness lower bounds
on `K_{1, 3}`, `K_{1, 5}`, and `spiderTree k`.
-/

public section

namespace Papers.arxiv_2111_05780

/-- Approximation / tree-distance factor `α(k)` from Theorems 8 and 9: `2` for `k ≤ 3` and `3`
for `k ≥ 4`. -/
@[expose] def pbstApproxFactor (k : ℕ) : ℕ :=
  if k ≤ 3 then 2 else 3

theorem pbstApproxFactor_of_le_three {k : ℕ} (hk : k ≤ 3) : pbstApproxFactor k = 2 :=
  ite_eq_left hk

theorem pbstApproxFactor_of_four_le {k : ℕ} (hk : 4 ≤ k) : pbstApproxFactor k = 3 :=
  ite_eq_right (by omega)

theorem two_le_pbstApproxFactor (k : ℕ) : 2 ≤ pbstApproxFactor k := by
  unfold pbstApproxFactor; split_ifs <;> omega

theorem pbstApproxFactor_le_three (k : ℕ) : pbstApproxFactor k ≤ 3 := by
  unfold pbstApproxFactor; split_ifs <;> omega

/-- **Theorem 9 (`k ≥ 4` case, `main.tex:475`)**: Slicing the Hamiltonian ordering of `T³`
(`TreeCubeHamiltonian.exists_tree_cube_hamiltonian_order`) into `k` contiguous blocks of size `n`
yields `k` disjoint trees of size `n` whose edges all have length at most `3` in `T`. -/
theorem exists_tree_cube_partition {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k n : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = k * n) :
    ∃ sol : PBSTSolution V k n,
      ∀ c : Fin k, ∀ x y : sol.verts c, (sol.tree c).Adj x y → T.dist x.1 y.1 ≤ 3 := by
  classical
  obtain ⟨L, _, hL_nd, hL_mem, hL_chain, _⟩ := exists_tree_cube_hamiltonian_order hT
  have hL_len : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hL_nd,
      show L.toFinset = Finset.univ by ext x; simp [hL_mem x], Finset.card_univ]
  have hL_step : ∀ (i : ℕ) (hi : i + 1 < L.length), T.dist L[i] L[i + 1] ≤ 3 :=
    List.isChain_iff_getElem.mp hL_chain
  have hL_kn : L.length = k * n := hL_len.trans hcard
  let block : Fin k → List V := fun c => (L.drop (c.1 * n)).take n
  have hblock_len : ∀ c : Fin k, (block c).length = n := by
    intro c
    dsimp only [block]
    rw [List.length_take, List.length_drop, hL_kn]
    have hc : c.1 + 1 ≤ k := c.2
    have hmul : (c.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n hc
    have hmul' : c.1 * n + n ≤ k * n := by linarith
    omega
  have hblock_nd : ∀ c : Fin k, (block c).Nodup := fun c =>
    hL_nd.drop.take
  have hblock_get : ∀ (c : Fin k) (i : ℕ) (hi : i < n),
      (block c)[i]'(by rw [hblock_len c]; exact hi) =
        L[c.1 * n + i]'(by
          have : (c.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n c.2
          have : c.1 * n + n ≤ k * n := by linarith
          omega) := by
    intro c i hi
    simp only [block, List.getElem_take, List.getElem_drop]
  let verts : Fin k → Finset V := fun c => (block c).toFinset
  have hverts_card : ∀ c : Fin k, (verts c).card = n := fun c => by
    rw [List.toFinset_card_of_nodup (hblock_nd c), hblock_len c]
  have hverts_disj : Pairwise fun c₁ c₂ : Fin k => Disjoint (verts c₁) (verts c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx₁)
    obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx₂)
    rw [hblock_len c₁] at hi₁; rw [hblock_len c₂] at hi₂
    rw [hblock_get c₁ i₁ hi₁] at hEq₁; rw [hblock_get c₂ i₂ hi₂] at hEq₂
    have hidx : c₁.1 * n + i₁ = c₂.1 * n + i₂ :=
      (List.Nodup.getElem_inj_iff hL_nd).mp (hEq₁.trans hEq₂.symm)
    have hdiv : c₁.1 = c₂.1 := by
      have h1 : (c₁.1 * n + i₁) / n = c₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₁, zero_add]
      have h2 : (c₂.1 * n + i₂) / n = c₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₂, zero_add]
      rw [← h1, ← h2, hidx]
    exact hne (Fin.ext hdiv)
  -- For each block `c`, connect `block c` into a path using parent pointers by position.
  let idxOf : ∀ (c : Fin k), verts c → Fin n := fun c x =>
    ⟨(block c).idxOf x.1, by
      rw [← hblock_len c]
      exact List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp x.2)⟩
  have hidx_get : ∀ (c : Fin k) (x : verts c),
      (block c)[(idxOf c x).1]'(by rw [hblock_len c]; exact (idxOf c x).2) = x.1 := fun c x =>
    List.getElem_idxOf _
  have hidx_inj : ∀ c : Fin k, Function.Injective (idxOf c) := by
    intro c x y hEq
    apply Subtype.ext
    rw [← hidx_get c x, ← hidx_get c y]
    congr 1
    exact congrArg Fin.val hEq
  let rootB : ∀ c : Fin k, verts c := fun c =>
    ⟨(block c)[0]'(by rw [hblock_len c]; omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let pB : ∀ c : Fin k, verts c → verts c := fun c x =>
    if h : (idxOf c x).1 = 0 then rootB c
    else ⟨(block c)[(idxOf c x).1 - 1]'(by rw [hblock_len c]; have := (idxOf c x).2; omega),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hidx_root : ∀ c : Fin k, (idxOf c (rootB c)).1 = 0 := fun c => by
    have h1 := hidx_get c (rootB c)
    have h2 : (block c)[(idxOf c (rootB c)).1]'(by rw [hblock_len c]; exact (idxOf c _).2) =
        (block c)[0]'(by rw [hblock_len c]; omega) := h1
    exact (List.Nodup.getElem_inj_iff (hblock_nd c)).mp h2
  have htree : ∀ c : Fin k, (SimpleGraph.parentGraph (pB c)).IsTree := by
    intro c
    refine isTree_parentGraph_of_rank_lt (rootB c) (pB c) (fun x => (idxOf c x).1)
      (by simp [pB, hidx_root c]) ?_
    intro x hx
    have hne0 : (idxOf c x).1 ≠ 0 := fun h =>
      hx (hidx_inj c (Fin.ext (h.trans (hidx_root c).symm)))
    simp only [pB, hne0, ↓reduceDIte]
    have hpos : (idxOf c ⟨(block c)[(idxOf c x).1 - 1]'(by rw [hblock_len c]; omega),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩).1 =
        (idxOf c x).1 - 1 := by
      have h1 := hidx_get c ⟨(block c)[(idxOf c x).1 - 1]'(by rw [hblock_len c]; omega),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩
      exact (List.Nodup.getElem_inj_iff (hblock_nd c)).mp h1
    rw [hpos]
    omega
  refine ⟨⟨verts, fun c => SimpleGraph.parentGraph (pB c), htree, hverts_disj, hverts_card⟩, ?_⟩
  intro c x y hxy
  have hstep : ∀ a : verts c, (idxOf c a).1 ≠ 0 → T.dist a.1 (pB c a).1 ≤ 3 := by
    intro a ha0
    simp only [pB, ha0, ↓reduceDIte]
    have ha_eq : a.1 = L[c.1 * n + (idxOf c a).1]'(by
        have h1 := (idxOf c a).2
        have h2 : (c.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n c.2
        have h3 : c.1 * n + n ≤ k * n := by linarith
        omega) := by
      rw [← hidx_get c a, hblock_get c (idxOf c a).1 (idxOf c a).2]
    have hp_eq : (block c)[(idxOf c a).1 - 1]'(by rw [hblock_len c]; have := (idxOf c a).2; omega) =
        L[c.1 * n + ((idxOf c a).1 - 1)]'(by
          have h1 := (idxOf c a).2
          have h2 : (c.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n c.2
          have h3 : c.1 * n + n ≤ k * n := by linarith
          omega) :=
      hblock_get c ((idxOf c a).1 - 1) (by have := (idxOf c a).2; omega)
    rw [ha_eq, hp_eq, SimpleGraph.dist_comm]
    have hstep_i := hL_step (c.1 * n + ((idxOf c a).1 - 1)) (by
      have h1 := (idxOf c a).2
      have h2 : (c.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n c.2
      have h3 : c.1 * n + n ≤ k * n := by linarith
      omega)
    convert hstep_i using 2
    congr 1
    omega
  rcases SimpleGraph.parentGraph_adj.mp hxy with ⟨hne, hEq | hEq⟩
  · subst hEq
    by_cases hx0 : (idxOf c x).1 = 0
    · exfalso; apply hne; apply hidx_inj c; apply Fin.ext
      simp only [pB, hx0, ↓reduceDIte, hidx_root c]
    · exact hstep x hx0
  · subst hEq
    rw [SimpleGraph.dist_comm]
    by_cases hy0 : (idxOf c y).1 = 0
    · exfalso; apply hne; apply hidx_inj c; apply Fin.ext
      simp only [pB, hy0, ↓reduceDIte, hidx_root c]
    · exact hstep y hy0

/-- **Theorem 9 (`\label{partitioning-thr}`, upper bounds)**: Given a finite tree `T` on `k * n`
vertices (`k ≥ 1`, `n ≥ 1`), there exists a partition into `k` disjoint trees of size `n` whose
edges all have length at most `pbstApproxFactor k` in `T` (`2` for `k ≤ 3`, `3` for `k ≥ 4`). -/
theorem balanced_tree_partition {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = k * n) :
    ∃ sol : PBSTSolution V k n,
      ∀ c : Fin k, ∀ x y : sol.verts c, (sol.tree c).Adj x y →
        T.dist x.1 y.1 ≤ pbstApproxFactor k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    let U : Finset V := Finset.univ
    let eqv : U ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
    refine ⟨⟨fun _ => U, fun _ => T.comap eqv, ?_, ?_, ?_⟩, ?_⟩
    · intro _
      obtain ⟨r⟩ := hT.connected.nonempty
      let p : U → U := fun x => ⟨hT.parent r x.1, Finset.mem_univ _⟩
      have hpt : (SimpleGraph.parentGraph p).IsTree := by
        refine isTree_parentGraph_of_rank_lt ⟨r, Finset.mem_univ r⟩ p
          (fun x => rootedDepth hT r x.1) (by apply Subtype.ext; exact hT.parent_self r) ?_
        intro x hx
        have hxr : x.1 ≠ r := fun h => hx (Subtype.ext h)
        have hpar := rootedDepth_parent hT r hxr
        simp only [p]; omega
      have hEq : T.comap eqv = SimpleGraph.parentGraph p := by
        ext x y
        simp only [SimpleGraph.comap_adj, SimpleGraph.parentGraph_adj, hT.adj_iff_parent r, eqv,
          Equiv.subtypeUnivEquiv_apply]
        constructor
        · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
          · exact ⟨fun h => (hT.adj_parent r hx).ne (hpx.trans (congrArg Subtype.val h).symm).symm,
              Or.inl (Subtype.ext hpx)⟩
          · exact ⟨fun h => (hT.adj_parent r hy).ne (hpy.trans (congrArg Subtype.val h)).symm,
              Or.inr (Subtype.ext hpy)⟩
        · rintro ⟨hne, h1 | h2⟩
          · have hx : x.1 ≠ r := fun h => hne (by
              rw [← h1]; apply Subtype.ext; simp [p, h])
            exact Or.inl ⟨hx, congrArg Subtype.val h1⟩
          · have hy : y.1 ≠ r := fun h => hne (by
              rw [← h2]; apply Subtype.ext; simp [p, h])
            exact Or.inr ⟨hy, congrArg Subtype.val h2⟩
      rw [hEq]; exact hpt
    · intro a b hab; exact absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) hab
    · intro _; rw [Finset.card_univ, hcard]; omega
    · intro _ x y hxy
      exact (gdist_one hT.connected hxy).le.trans (by simp [pbstApproxFactor])
  · by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨r, b, _, _, hch⟩ := exists_leaf_unique_child hT (by omega)
      obtain ⟨R, B, TR, TB, hRB, _, _, _, hRc, hBc, hTR, hTB, hdR, hdB⟩ :=
        exists_tree_two_split hT hch hn hn (by omega)
      let verts : Fin 2 → Finset V | ⟨0, _⟩ => R | ⟨1, _⟩ => B
      let tree : ∀ c : Fin 2, SimpleGraph (verts c) | ⟨0, _⟩ => TR | ⟨1, _⟩ => TB
      refine ⟨⟨verts, tree, ?_, ?_, ?_⟩, ?_⟩
      · intro c; fin_cases c <;> assumption
      · intro a b hab
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact hRB
        · exact hRB.symm
        · exact absurd rfl hab
      · intro c; fin_cases c <;> assumption
      · intro c
        fin_cases c
        · simpa [pbstApproxFactor] using hdR
        · simpa [pbstApproxFactor] using hdB
    · by_cases hk3 : k = 3
      · subst hk3
        obtain ⟨sol, hd⟩ := exists_tree_three_partition hT hn hcard
        exact ⟨sol, fun c x y hxy => by simpa [pbstApproxFactor] using hd c x y hxy⟩
      · have hk4 : 4 ≤ k := by omega
        obtain ⟨sol, hd⟩ := exists_tree_cube_partition hT hk hn hcard
        refine ⟨sol, fun c x y hxy => ?_⟩
        have hf : pbstApproxFactor k = 3 := by simp [pbstApproxFactor]; omega
        rw [hf]
        exact hd c x y hxy

/-! ### Theorem 9: Tightness Lower Bounds (`main.tex:460-473`) -/

/-- The star graph `K_{1, m}` on `Option (Fin m)`: center `none` adjacent to all `m` leaves. -/
def starGraph (m : ℕ) : SimpleGraph (Option (Fin m)) :=
  SimpleGraph.parentGraph fun _ => none

theorem isTree_starGraph (m : ℕ) : (starGraph m).IsTree := by
  let rk : Option (Fin m) → ℕ | none => 0 | some _ => 1
  refine isTree_parentGraph_of_rank_lt none (fun _ => none) rk rfl ?_
  intro v hv
  cases v with
  | none => exact absurd rfl hv
  | some _ => simp [rk]

private theorem starGraph_leaf_dist_ge_two {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    2 ≤ (starGraph m).dist (some i) (some j) := by
  by_contra hlt
  have hle1 : (starGraph m).dist (some i) (some j) ≤ 1 := by omega
  obtain ⟨p, hp⟩ := ((isTree_starGraph m).connected (some i) (some j)).exists_walk_length_eq_dist
  cases p with
  | nil => exact hne rfl
  | @cons _ b _ h1 q =>
    cases q with
    | nil =>
      rcases (SimpleGraph.parentGraph_adj.mp h1).2 with h | h <;> cases h
    | @cons _ _ _ _ q' =>
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

/-- **Theorem 9 tightness for `k = 2` (`main.tex:461`)**: On the star `K_{1, 3}` (4 vertices),
every balanced 2-partition into trees of size 2 has an edge of length at least `2` in `K_{1, 3}`. -/
theorem tree_partition_two_tight (sol : PBSTSolution (Option (Fin 3)) 2 2) :
    ∃ c : Fin 2, ∃ x y : sol.verts c, (sol.tree c).Adj x y ∧ 2 ≤ (starGraph 3).dist x.1 y.1 := by
  have hno_center : ∃ c : Fin 2, (none : Option (Fin 3)) ∉ sol.verts c := by
    by_cases h0 : (none : Option (Fin 3)) ∈ sol.verts 0
    · exact ⟨1, Finset.disjoint_left.mp (sol.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)) h0⟩
    · exact ⟨0, h0⟩
  obtain ⟨c, hc⟩ := hno_center
  have hcard2 : 2 ≤ (sol.verts c).card := by rw [sol.cardVerts c]
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (sol.verts c).card)
  obtain ⟨p⟩ := (sol.isTree c).connected ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hxy_ne
  | @cons _ b _ hab _ =>
    cases hx' : x with
    | none => exact absurd (hx' ▸ hx) hc
    | some i =>
      cases hb' : b.1 with
      | none => exact absurd (hb' ▸ b.2) hc
      | some j =>
        have hij : i ≠ j := fun h => hab.ne (Subtype.ext (by dsimp only; rw [hx', hb', h]))
        exact ⟨c, ⟨x, hx⟩, b, hab, by
          dsimp only; rw [hx', hb']; exact starGraph_leaf_dist_ge_two hij⟩

/-- **Theorem 9 tightness for `k = 3` (`main.tex:461`)**: On the star `K_{1, 5}` (6 vertices),
every balanced 3-partition into trees of size 2 has an edge of length at least `2` in `K_{1, 5}`. -/
theorem tree_partition_three_tight (sol : PBSTSolution (Option (Fin 5)) 3 2) :
    ∃ c : Fin 3, ∃ x y : sol.verts c, (sol.tree c).Adj x y ∧ 2 ≤ (starGraph 5).dist x.1 y.1 := by
  have hno_center : ∃ c : Fin 3, (none : Option (Fin 5)) ∉ sol.verts c := by
    by_cases h0 : (none : Option (Fin 5)) ∈ sol.verts 0
    · exact ⟨1, Finset.disjoint_left.mp (sol.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1)) h0⟩
    · exact ⟨0, h0⟩
  obtain ⟨c, hc⟩ := hno_center
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by rw [sol.cardVerts c]; omega)
  obtain ⟨p⟩ := (sol.isTree c).connected ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hxy_ne
  | @cons _ b _ hab _ =>
    cases hx' : x with
    | none => exact absurd (hx' ▸ hx) hc
    | some i =>
      cases hb' : b.1 with
      | none => exact absurd (hb' ▸ b.2) hc
      | some j =>
        have hij : i ≠ j := fun h => hab.ne (Subtype.ext (by dsimp only; rw [hx', hb', h]))
        exact ⟨c, ⟨x, hx⟩, b, hab, by
          dsimp only; rw [hx', hb']; exact starGraph_leaf_dist_ge_two hij⟩

/-- **Theorem 9 tightness for `k ≥ 4` (`main.tex:473`)**: On the spider tree `spiderTree k` with
`k + 1` legs of length `k - 1` (`k²` vertices), every balanced `k`-partition into trees of size
`k` has an edge of length at least `3` in `spiderTree k`. -/
theorem tree_partition_ge_four_tight {k : ℕ} (hk : 4 ≤ k)
    (sol : PBSTSolution (SpiderVert k) k k) :
    ∃ c : Fin k, ∃ x y : sol.verts c,
      (sol.tree c).Adj x y ∧ 3 ≤ (spiderTree k).dist x.1 y.1 := by
  classical
  by_contra hle2
  push Not at hle2
  -- Set `R` of the `k + 1` representatives `some (i, ⟨0, _⟩)`.
  let R : Finset (SpiderVert k) :=
    Finset.univ.image fun i : Fin (k + 1) => (some (i, ⟨0, by omega⟩) : SpiderVert k)
  have hR_card : R.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      injection h with h'; exact congrArg Prod.fst h'), Finset.card_univ, Fintype.card_fin]
  -- Every tree `c` NOT containing `none` must contain at least `2` vertices of `R`.
  have htwo_R : ∀ c : Fin k, (none : SpiderVert k) ∉ sol.verts c →
      2 ≤ (sol.verts c ∩ R).card := by
    intro c hnc
    -- Since `|sol.verts c| = k` and each leg has `k - 1` vertices, `sol.verts c` meets `≥ 2` legs.
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [sol.cardVerts c]; omega : 0 < (sol.verts c).card)
    cases hx₀' : x₀ with
    | none => exact absurd (hx₀' ▸ hx₀) hnc
    | some ij₀ =>
      rcases ij₀ with ⟨i₀, j₀⟩
      have hex_other : ∃ y ∈ sol.verts c, ∃ i₁ j₁, y = some (i₁, j₁) ∧ i₁ ≠ i₀ := by
        by_contra hall
        push Not at hall
        have hsub : sol.verts c ⊆ Finset.univ.image (fun j : Fin (k - 1) => some (i₀, j)) := by
          intro y hy
          cases hy' : y with
          | none => exact absurd (hy' ▸ hy) hnc
          | some ij =>
            rcases ij with ⟨i, j⟩
            have hi : i = i₀ := hall y hy i j hy'
            subst hi
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [sol.cardVerts c, Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨y₀, hy₀, i₁, j₁, hy₀', hi₁₀⟩ := hex_other
      -- Follow a walk in `sol.tree c` from `x₀` (leg `i₀`) to `y₀` (leg `i₁ ≠ i₀`).
      have hcross : ∀ {u v : sol.verts c} (p : (sol.tree c).Walk u v),
          (∃ j, u.1 = some (i₀, j)) → (∃ i j, v.1 = some (i, j) ∧ i ≠ i₀) →
          ∃ a b : sol.verts c, (sol.tree c).Adj a b ∧
            ∃ ia ja ib jb, a.1 = some (ia, ja) ∧ b.1 = some (ib, jb) ∧ ia ≠ ib := by
        intro u v p
        induction p with
        | nil =>
          rintro ⟨j, h1⟩ ⟨i, j', h2, hne⟩
          have := h1.symm.trans h2
          injection this with hp
          exact absurd (congrArg Prod.fst hp).symm hne
        | @cons a b d hab q ih =>
          rintro ⟨ja, ha⟩ hd
          cases hb : b.1 with
          | none => exact absurd (hb ▸ b.2) hnc
          | some ijb =>
            rcases ijb with ⟨ib, jb⟩
            by_cases hib : ib = i₀
            · exact ih ⟨jb, hib ▸ hb⟩ hd
            · exact ⟨a, b, hab, i₀, ja, ib, jb, ha, hb, Ne.symm hib⟩
      obtain ⟨p⟩ := (sol.isTree c).connected ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
      obtain ⟨a, b, hab, ia, ja, ib, jb, ha, hb, hiab⟩ :=
        hcross p ⟨j₀, hx₀'⟩ ⟨i₁, j₁, hy₀', hi₁₀⟩
      have hd_lt : (spiderTree k).dist a.1 b.1 < 3 := hle2 c a b hab
      have hd_ge := spiderTree_dist_legs (j₁ := ja) (j₂ := jb) hiab
      rw [← ha, ← hb] at hd_ge
      have hja0 : ja = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hjb0 : jb = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have ha_in : a.1 ∈ sol.verts c ∩ R := Finset.mem_inter.mpr
        ⟨a.2, Finset.mem_image.mpr ⟨ia, Finset.mem_univ ia, by rw [ha, hja0]⟩⟩
      have hb_in : b.1 ∈ sol.verts c ∩ R := Finset.mem_inter.mpr
        ⟨b.2, Finset.mem_image.mpr ⟨ib, Finset.mem_univ ib, by rw [hb, hjb0]⟩⟩
      have hab_ne : a.1 ≠ b.1 := fun h => hab.ne (Subtype.ext h)
      have hpair_sub : ({a.1, b.1} : Finset (SpiderVert k)) ⊆ sol.verts c ∩ R :=
        Finset.insert_subset ha_in (Finset.singleton_subset_iff.mpr hb_in)
      have hc2 := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hab_ne] at hc2
      exact hc2
  -- At most one tree contains `none`, so `≥ k - 1` avoid `none`, forcing `2(k - 1) ≤ k + 1`.
  let avoid : Finset (Fin k) := Finset.univ.filter fun c => (none : SpiderVert k) ∉ sol.verts c
  have havoid_card : k - 1 ≤ avoid.card := by
    have hcomp : avoidᶜ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c₁ hc₁ c₂ hc₂
      have h1 : (none : SpiderVert k) ∈ sol.verts c₁ := by simpa [avoid] using hc₁
      have h2 : (none : SpiderVert k) ∈ sol.verts c₂ := by simpa [avoid] using hc₂
      by_contra hne
      exact Finset.disjoint_left.mp (sol.pairwiseDisjoint hne) h1 h2
    have hsum := Finset.card_compl avoid
    rw [Fintype.card_fin] at hsum
    omega
  have hsum_le : ∑ c ∈ avoid, (sol.verts c ∩ R).card ≤ R.card := by
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne =>
      (sol.pairwiseDisjoint hne).mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hsum_ge : 2 * avoid.card ≤ ∑ c ∈ avoid, (sol.verts c ∩ R).card := by
    calc 2 * avoid.card = ∑ _ ∈ avoid, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ avoid, (sol.verts c ∩ R).card :=
        Finset.sum_le_sum fun c hc => htwo_R c (Finset.mem_filter.mp hc).2
  omega

end Papers.arxiv_2111_05780
