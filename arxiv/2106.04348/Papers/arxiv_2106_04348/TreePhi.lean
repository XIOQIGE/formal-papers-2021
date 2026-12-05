module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2106_04348.Defs
public import Papers.arxiv_2106_04348.TreeDefs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Multiset.Replicate

/-!
# The Yan-Zhu Tree-to-Permutation Bijection $\phi$ and Five-Statistic Preservation

This module formalizes under standard Lean axioms the recursive bijection $\phi$ between Yan-Zhu
ordered labeled trees $\mathcal{T}_{\mathcal{M}}$ and quasi-Stirling permutations
$\overline{\mathcal{Q}}_{\mathcal{M}}$, together with its explicit inverse $\phi^{-1}$, preservation
of $(\mathrm{cdes}, \mathrm{casc}, \mathrm{eleaf}, \mathrm{first}, \mathrm{last}) \mapsto
(\mathrm{des}, \mathrm{asc}, \mathrm{plat}, \mathrm{first}, \mathrm{last})$, and the worked multiset
tree example on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$.

## Main declarations

* `Papers.arxiv_2106_04348.treeToPerm`: recursive map $\phi : \mathcal{T}_{\mathcal{M}} \to
  \overline{\mathcal{Q}}_{\mathcal{M}}$, together with `treeToPerm_def`, `treeToPerm_node_nil`,
  `treeToPerm_leaf_cons`, and `treeToPerm_cons`.
* `Papers.arxiv_2106_04348.permToTree`: inverse block-splitting map $\phi^{-1} :
  \overline{\mathcal{Q}}_{\mathcal{M}} \to \mathcal{T}_{\mathcal{M}}$, together with
  `permToTree_def`, `permToTree_nil`, `permToTree_cons`, and `permToTree_assembleBlocks`.
* `Papers.arxiv_2106_04348.treeToPerm_mem_quasiStirlingPerms`,
  `Papers.arxiv_2106_04348.isYanZhuTree_permToTree`,
  `Papers.arxiv_2106_04348.permToTree_treeToPerm`,
  `Papers.arxiv_2106_04348.treeToPerm_permToTree`,
  `Papers.arxiv_2106_04348.phiEquiv`: mutual inverse proofs and bundled equivalence
  `YanZhuTree M ≃ { π // π ∈ quasiStirlingPerms M }`.
* `Papers.arxiv_2106_04348.cdes_eq_des_phiEquiv`,
  `Papers.arxiv_2106_04348.treeFirst_eq_wordFirst_phiEquiv`,
  `Papers.arxiv_2106_04348.treeLast_eq_wordLast_phiEquiv`,
  `Papers.arxiv_2106_04348.phiEquiv_cdes_first_last`: preservation of cyclic descents, leftmost
  entry, and rightmost entry under $\phi$.
* `Papers.arxiv_2106_04348.casc_eq_asc_phiEquiv`,
  `Papers.arxiv_2106_04348.eleaf_eq_plat_phiEquiv`,
  `Papers.arxiv_2106_04348.phiEquiv_stats`: preservation of cyclic ascents, even-level leaves, and
  the full five-tuple of statistics under $\phi$.
* `Papers.arxiv_2106_04348.fig1Multiset`, `Papers.arxiv_2106_04348.fig1Tree`,
  `Papers.arxiv_2106_04348.fig1Tree_benchmark`: worked example on
  $\mathcal{M} = \{1, 2, 3^2, 4, 5^3, 6, 7^2\}$ with image $27475633515$.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`), Section 2:
  construction of $\phi$ (lines 247–261), Theorem `` (lines 265–268), Theorem
  `` (lines 272–345), and Figure `` example (lines 211, 243, 260).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Recursive Map $\phi$ (`treeToPerm`) and Structural Equations -/

/-- The Yan-Zhu recursive map $\phi$ sending an ordered labeled tree to a word over `ℕ`.
On a single-vertex tree it returns `[]`; otherwise, if the leftmost child of the root is
`.node r grandcs` with remaining root children `rest`, it assembles the relabeled grandchild words
`grandcs.map (fun g ↦ treeToPerm (g.relabelRoot 0))` and `treeToPerm (.node lbl rest)` around `r`.
-/
def treeToPerm : OrderedTree ℕ → List ℕ
  | .node _ [] => []
  | .node lbl (.node r grandcs :: rest) =>
    assembleBlocks r
      (grandcs.attach.map fun x ↦ treeToPerm (x.1.relabelRoot 0))
      (treeToPerm (.node lbl rest))
termination_by T => T.nodeCount
decreasing_by
  · have hle : x.1.nodeCount ≤ (grandcs.map OrderedTree.nodeCount).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem x.2)
    simp only [OrderedTree.nodeCount_relabelRoot, OrderedTree.nodeCount_node,
      List.map_cons, List.sum_cons]
    omega
  · simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons]
    omega

/-- Unfolding equation for `treeToPerm` on a single-vertex tree. -/
@[simp, grind =]
theorem treeToPerm_node_nil (lbl : ℕ) : treeToPerm (.node lbl []) = [] := by
  rw [treeToPerm]

/-- General step equation for `treeToPerm` when the leftmost child of the root has child list
`grandcs` and root label `r`. -/
theorem treeToPerm_cons (lbl r : ℕ) (grandcs rest : List (OrderedTree ℕ)) :
    treeToPerm (.node lbl (.node r grandcs :: rest)) =
      assembleBlocks r (grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0))
        (treeToPerm (.node lbl rest)) := by
  rw [treeToPerm]
  simp

/-- Leaf-child step equation for `treeToPerm` when the leftmost child of the root is a leaf
labeled `r`. -/
@[simp, grind =]
theorem treeToPerm_leaf_cons (lbl r : ℕ) (rest : List (OrderedTree ℕ)) :
    treeToPerm (.node lbl (.node r [] :: rest)) = r :: treeToPerm (.node lbl rest) := by
  rw [treeToPerm_cons]
  simp

/-- Pattern-matching characterization of `treeToPerm`. -/
theorem treeToPerm_def (T : OrderedTree ℕ) :
    treeToPerm T = match T with
      | .node _ [] => []
      | .node lbl (.node r grandcs :: rest) =>
        assembleBlocks r (grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0))
          (treeToPerm (.node lbl rest)) := by
  rcases T with ⟨lbl, _ | ⟨⟨r, grandcs⟩, rest⟩⟩
  · exact treeToPerm_node_nil lbl
  · exact treeToPerm_cons lbl r grandcs rest

/-- `treeToPerm T` is empty if and only if `T` has no children. -/
@[simp]
theorem treeToPerm_eq_nil_iff (T : OrderedTree ℕ) :
    treeToPerm T = [] ↔ T.children = [] := by
  rcases T with ⟨lbl, _ | ⟨⟨r, grandcs⟩, rest⟩⟩
  · simp
  · simp [treeToPerm_cons]

private theorem treeToPerm_relabelRoot_eq_nil_iff (a : ℕ) (g : OrderedTree ℕ) :
    treeToPerm (g.relabelRoot a) = [] ↔ g.nodeCount = 1 := by
  rw [treeToPerm_eq_nil_iff, OrderedTree.children_relabelRoot,
    ← OrderedTree.nodeCount_eq_one_iff]

private theorem one_lt_nodeCount_iff {α : Type*} (T : OrderedTree α) :
    1 < T.nodeCount ↔ T.children ≠ [] := by
  have h1 : 1 ≤ T.nodeCount := T.one_le_nodeCount
  have h2 := T.nodeCount_eq_one_iff
  constructor <;> intro h
  · intro hcs
    have := h2.mpr hcs
    omega
  · by_contra hle
    exact h (h2.mp (by omega))

private theorem treeToPerm_relabelRoot_ne_nil_iff (a : ℕ) (g : OrderedTree ℕ) :
    treeToPerm (g.relabelRoot a) ≠ [] ↔ 1 < g.nodeCount := by
  rw [one_lt_nodeCount_iff, ne_eq, ne_eq, treeToPerm_eq_nil_iff,
    OrderedTree.children_relabelRoot]

private theorem treeToPerm_node_label_irrel (a b : ℕ) (cs : List (OrderedTree ℕ)) :
    treeToPerm (.node a cs) = treeToPerm (.node b cs) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rcases c with ⟨r, grandcs⟩
    rw [treeToPerm_cons, treeToPerm_cons, ih]

private theorem treeToPerm_relabelRoot (a : ℕ) (T : OrderedTree ℕ) :
    treeToPerm (T.relabelRoot a) = treeToPerm T := by
  rcases T with ⟨lbl, cs⟩
  rw [OrderedTree.relabelRoot_node]
  exact treeToPerm_node_label_irrel a lbl cs

/-! ### Inverse Map $\phi^{-1}$ (`permToTree`) and Structural Equations -/

private theorem length_mem_fst_disassembleBlocks_lt (r : ℕ) (tail : List ℕ)
    {b : List ℕ} (hb : b ∈ (disassembleBlocks r tail).1) :
    b.length < (r :: tail).length := by
  have h := congrArg List.length (disassembleBlocks_flatMap_append r tail)
  rw [List.length_append, List.length_flatMap] at h
  have hle : (b ++ [r]).length ≤
      ((disassembleBlocks r tail).1.map fun b' ↦ (b' ++ [r]).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hb)
  simp only [List.length_append, List.length_cons] at h hle ⊢
  omega

private theorem length_snd_disassembleBlocks_lt (r : ℕ) (tail : List ℕ) :
    (disassembleBlocks r tail).2.length < (r :: tail).length := by
  have h := congrArg List.length (disassembleBlocks_flatMap_append r tail)
  rw [List.length_append] at h
  simp only [List.length_cons]
  omega

/-- Inverse map $\phi^{-1}$ reconstructing an ordered labeled tree with root `0` from a word `π`
by splitting `tail` at every occurrence of the first letter `r` via `disassembleBlocks r tail`. -/
def permToTree : List ℕ → OrderedTree ℕ
  | [] => .node 0 []
  | r :: tail =>
    let p := disassembleBlocks r tail
    .node 0
      (.node r (p.1.attach.map fun x ↦ (permToTree x.1).relabelRoot r) ::
        (permToTree p.2).children)
termination_by π => π.length
decreasing_by
  · exact length_mem_fst_disassembleBlocks_lt r tail x.2
  · exact length_snd_disassembleBlocks_lt r tail

/-- Unfolding equation for `permToTree` on the empty word. -/
@[simp, grind =]
theorem permToTree_nil : permToTree [] = .node 0 [] := by
  rw [permToTree]

/-- Step equation for `permToTree` on a nonempty word `r :: tail`. -/
theorem permToTree_cons (r : ℕ) (tail : List ℕ) :
    permToTree (r :: tail) =
      .node 0
        (.node r ((disassembleBlocks r tail).1.map fun b ↦ (permToTree b).relabelRoot r) ::
          (permToTree (disassembleBlocks r tail).2).children) := by
  rw [permToTree]
  simp

/-- Pattern-matching characterization of `permToTree`. -/
theorem permToTree_def (π : List ℕ) :
    permToTree π = match π with
      | [] => .node 0 []
      | r :: tail =>
        .node 0
          (.node r ((disassembleBlocks r tail).1.map fun b ↦ (permToTree b).relabelRoot r) ::
            (permToTree (disassembleBlocks r tail).2).children) := by
  rcases π with _ | ⟨r, tail⟩
  · exact permToTree_nil
  · exact permToTree_cons r tail

/-- Every tree produced by `permToTree` has root label `0`. -/
@[simp]
theorem rootLabel_permToTree (π : List ℕ) : (permToTree π).label = 0 := by
  rcases π with _ | ⟨r, tail⟩
  · simp
  · rw [permToTree_cons]
    simp

/-- Action of `permToTree` on `assembleBlocks r blocks α₀` when `r` is absent from all `blocks`
and from `α₀`. -/
theorem permToTree_assembleBlocks {r : ℕ} {blocks : List (List ℕ)} {α₀ : List ℕ}
    (hbs : ∀ b ∈ blocks, r ∉ b) (hα : r ∉ α₀) :
    permToTree (assembleBlocks r blocks α₀) =
      .node 0
        (.node r (blocks.map fun b ↦ (permToTree b).relabelRoot r) ::
          (permToTree α₀).children) := by
  rw [assembleBlocks_def, permToTree_cons, disassembleBlocks_flatMap_of_not_mem hbs hα]

/-! ### Mutual Inverse Properties and Bijection `phiEquiv` -/

private theorem multiset_count_listSum_local (Ms : List (Multiset ℕ)) (x : ℕ) :
    Ms.sum.count x = (Ms.map (Multiset.count x)).sum := by
  induction Ms with
  | nil => simp
  | cons A As ih => simp [ih]

private theorem mem_of_mem_listSum_local {x : ℕ} {Mᵢ : Multiset ℕ} {Ms : List (Multiset ℕ)}
    (hMᵢ : Mᵢ ∈ Ms) (hx : x ∈ Mᵢ) : x ∈ Ms.sum := by
  induction Ms with
  | nil => nomatch hMᵢ
  | cons A As ih =>
    rcases List.mem_cons.mp hMᵢ with rfl | hmem
    · exact Multiset.mem_add.mpr (Or.inl hx)
    · exact Multiset.mem_add.mpr (Or.inr (ih hmem))

private theorem pos_Ms_of_eq {M M₀ : Multiset ℕ} {k r : ℕ} {Ms : List (Multiset ℕ)}
    (hpos : ∀ x ∈ M, 0 < x) (hM_eq : M = Multiset.replicate k r + Ms.sum + M₀) :
    (∀ Mᵢ ∈ Ms, ∀ x ∈ Mᵢ, 0 < x) ∧ (∀ x ∈ M₀, 0 < x) := by
  refine ⟨fun Mᵢ hMᵢ x hx ↦ hpos x ?_, fun x hx ↦ hpos x ?_⟩
  · rw [hM_eq]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inr (mem_of_mem_listSum_local hMᵢ hx))))
  · rw [hM_eq]
    exact Multiset.mem_add.mpr (Or.inr hx)

private theorem nodeCount_grandchild_le {lbl r n : ℕ}
    {grandcs rest : List (OrderedTree ℕ)}
    (hle : (OrderedTree.node lbl (.node r grandcs :: rest)).nodeCount ≤ n + 1)
    {i : ℕ} (hi : i < grandcs.length) :
    (grandcs[i].relabelRoot 0).nodeCount ≤ n := by
  have hle_sum : grandcs[i].nodeCount ≤ (grandcs.map OrderedTree.nodeCount).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
  simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hle
  rw [OrderedTree.nodeCount_relabelRoot]
  omega

private theorem nodeCount_rest_le {lbl r n : ℕ}
    {grandcs rest : List (OrderedTree ℕ)}
    (hle : (OrderedTree.node lbl (.node r grandcs :: rest)).nodeCount ≤ n + 1) :
    (OrderedTree.node lbl rest).nodeCount ≤ n := by
  simp only [OrderedTree.nodeCount_node, List.map_cons, List.sum_cons] at hle ⊢
  omega

/-- `treeToPerm` maps every Yan-Zhu tree on a positive multiset `M` to a quasi-Stirling permutation
of `M`. -/
theorem treeToPerm_mem_quasiStirlingPerms {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hpos : ∀ x ∈ M, 0 < x) (hT : IsYanZhuTree M T) :
    treeToPerm T ∈ quasiStirlingPerms M := by
  suffices ∀ (n : ℕ) {M : Multiset ℕ} {T : OrderedTree ℕ},
      T.nodeCount ≤ n → (∀ x ∈ M, 0 < x) → IsYanZhuTree M T →
      treeToPerm T ∈ quasiStirlingPerms M from
    this T.nodeCount le_rfl hpos hT
  intro n
  induction n with
  | zero =>
    intro M T hle _ _
    exact absurd hle (by have := T.one_le_nodeCount; omega)
  | succ n ih =>
    intro M T hle hpos hT
    rcases T with ⟨lbl, cs⟩
    have hlbl : lbl = 0 := by simpa using hT.rootLabel_eq
    subst hlbl
    rcases cs with _ | ⟨⟨r, grandcs⟩, rest⟩
    · have hM0 : M = 0 := by simpa using hT.sum_children_labels.symm
      subst hM0
      simp
    · rcases (isYanZhuTree_node_zero_cons_iff hpos).mp hT with
        ⟨hr_mem, hlen_g, _, hM_eq, hr_Ms, hr_M₀, hdisj_Ms, hdisj_M₀, hTi, hT₀⟩
      let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
      let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
      have hM_eq' : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := hM_eq
      rcases pos_Ms_of_eq hpos hM_eq' with ⟨hpos_Ms, hpos_M₀⟩
      let blocks : List (List ℕ) := grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0)
      let α₀ : List ℕ := treeToPerm (.node 0 rest)
      have hbi_mem : ∀ (i : ℕ) (hi : i < grandcs.length),
          treeToPerm (grandcs[i].relabelRoot 0) ∈
            quasiStirlingPerms ((grandcs[i].relabelRoot 0).labels.erase 0) := fun i hi ↦
        ih (nodeCount_grandchild_le hle hi)
          (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))) (hTi i hi)
      have hα₀_mem : α₀ ∈ quasiStirlingPerms M₀ :=
        ih (nodeCount_rest_le hle) hpos_M₀ hT₀
      have hbs_not_r : ∀ b ∈ blocks, r ∉ b := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
        rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
        rw [mem_of_mem_quasiStirlingPerms (hbi_mem i hi)]
        exact hr_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))
      have hα₀_not_r : r ∉ α₀ := by
        rw [mem_of_mem_quasiStirlingPerms hα₀_mem]
        exact hr_M₀
      rw [treeToPerm_cons, mem_quasiStirlingPerms_iff]
      change ((assembleBlocks r blocks α₀ : List ℕ) : Multiset ℕ) = M ∧
        IsQuasiStirling (assembleBlocks r blocks α₀)
      refine ⟨?_, ?_⟩
      · ext x
        rw [Multiset.coe_count]
        by_cases hxr : x = r
        · subst hxr
          rw [count_self_assembleBlocks hbs_not_r hα₀_not_r]
          have hrc : 1 ≤ M.count x := Multiset.count_pos.mpr hr_mem
          simp only [blocks, List.length_map, hlen_g]
          omega
        · rw [count_assembleBlocks_of_ne hxr, hM_eq', Multiset.count_add, Multiset.count_add,
            Multiset.count_replicate, multiset_count_listSum_local]
          simp only [Ne.symm hxr, ↓reduceIte, Nat.zero_add]
          have hmap_cnt : (blocks.map fun b ↦ b.count x) = Ms.map (Multiset.count x) := by
            apply List.ext_getElem (by simp [blocks, Ms])
            intro i h₁ _
            have hi_g : i < grandcs.length := by simpa [blocks] using h₁
            simp only [blocks, Ms, List.getElem_map]
            exact count_of_mem_quasiStirlingPerms (hbi_mem i hi_g) x
          rw [hmap_cnt, count_of_mem_quasiStirlingPerms hα₀_mem x]
      · rw [isQuasiStirling_assembleBlocks_iff hbs_not_r hα₀_not_r]
        refine ⟨?_, (mem_quasiStirlingPerms_iff.mp hα₀_mem).2, ?_, ?_⟩
        · intro b hb
          rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
          rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
          exact (mem_quasiStirlingPerms_iff.mp (hbi_mem i hi)).2
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij x hxi hxj
          have hi_g : i < grandcs.length := by simpa [blocks] using hi
          have hj_g : j < grandcs.length := by simpa [blocks] using hj
          simp only [blocks, List.getElem_map] at hxi hxj
          have hi_Ms : i < Ms.length := by simpa [Ms] using hi_g
          have hj_Ms : j < Ms.length := by simpa [Ms] using hj_g
          have hxi_M : (Ms[i]'hi_Ms).count x ≠ 0 := by
            simpa [Ms] using Multiset.count_ne_zero.mpr
              ((mem_of_mem_quasiStirlingPerms (hbi_mem i hi_g)).mp hxi)
          have hxj_M : (Ms[j]'hj_Ms).count x ≠ 0 := by
            simpa [Ms] using Multiset.count_ne_zero.mpr
              ((mem_of_mem_quasiStirlingPerms (hbi_mem j hj_g)).mp hxj)
          exact hxj_M (hdisj_Ms i j hi_Ms hj_Ms (by omega) x hxi_M)
        · intro b hb x hxb hxα
          rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
          rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
          have hxi_M : ((grandcs[i].relabelRoot 0).labels.erase 0).count x ≠ 0 :=
            Multiset.count_ne_zero.mpr ((mem_of_mem_quasiStirlingPerms (hbi_mem i hi)).mp hxb)
          have hx_M₀ : M₀.count x ≠ 0 :=
            Multiset.count_ne_zero.mpr ((mem_of_mem_quasiStirlingPerms hα₀_mem).mp hxα)
          exact hx_M₀ (hdisj_M₀ _ (List.mem_map_of_mem (List.getElem_mem hi)) x hxi_M)

/-- `permToTree` maps every quasi-Stirling permutation of `M` to a Yan-Zhu tree on `M`. -/
theorem isYanZhuTree_permToTree {M : Multiset ℕ} {π : List ℕ}
    (hπ : π ∈ quasiStirlingPerms M) : IsYanZhuTree M (permToTree π) := by
  suffices ∀ (n : ℕ) {M : Multiset ℕ} {π : List ℕ},
      π.length ≤ n → π ∈ quasiStirlingPerms M → IsYanZhuTree M (permToTree π) from
    this π.length le_rfl hπ
  intro n
  induction n with
  | zero =>
    intro M π hlen hπ
    have hnil : π = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rcases mem_quasiStirlingPerms_iff.mp hπ with ⟨hM, _⟩
    simp only [Multiset.coe_nil] at hM
    subst hM
    simp
  | succ n ih =>
    intro M π hlen hπ
    rcases π with _ | ⟨r, tail⟩
    · rcases mem_quasiStirlingPerms_iff.mp hπ with ⟨hM, _⟩
      simp only [Multiset.coe_nil] at hM
      subst hM
      simp
    · rcases mem_quasiStirlingPerms_iff.mp hπ with ⟨hcoe, hqs⟩
      let blocks := (disassembleBlocks r tail).1
      let α₀ := (disassembleBlocks r tail).2
      have hab : assembleBlocks r blocks α₀ = r :: tail :=
        assembleBlocks_disassembleBlocks r tail
      rcases disassembleBlocks_not_mem r tail with ⟨hbs_not_r, hα₀_not_r⟩
      have hqs_ab : IsQuasiStirling (assembleBlocks r blocks α₀) := hab.symm ▸ hqs
      rcases (isQuasiStirling_assembleBlocks_iff hbs_not_r hα₀_not_r).mp hqs_ab with
        ⟨hb_qs, hα₀_qs, hpw, hdisj₀⟩
      let Ms : List (Multiset ℕ) := blocks.map Multiset.ofList
      let T's : List (OrderedTree ℕ) := blocks.map permToTree
      let M₀ : Multiset ℕ := (α₀ : Multiset ℕ)
      have hT's : ∀ (i : ℕ) (hi : i < T's.length),
          IsYanZhuTree (Ms[i]'(by simpa [Ms, T's] using hi)) T's[i] := by
        intro i hi
        have hi_b : i < blocks.length := by simpa [T's] using hi
        have hlt := length_mem_fst_disassembleBlocks_lt r tail (List.getElem_mem hi_b)
        simp only [List.length_cons] at hlen hlt
        simp only [Ms, T's, List.getElem_map]
        exact ih (by omega) (mem_quasiStirlingPerms_iff.mpr
          ⟨rfl, hb_qs blocks[i] (List.getElem_mem hi_b)⟩)
      have hT₀ : IsYanZhuTree M₀ (permToTree α₀) := by
        have hlt : α₀.length < (r :: tail).length := length_snd_disassembleBlocks_lt r tail
        simp only [List.length_cons] at hlen hlt
        exact ih (by omega) (mem_quasiStirlingPerms_iff.mpr ⟨rfl, hα₀_qs⟩)
      have hr_Ms : ∀ Mᵢ ∈ Ms, r ∉ Mᵢ := by
        intro Mᵢ hMᵢ
        rcases List.mem_map.mp hMᵢ with ⟨b, hb, rfl⟩
        simpa using hbs_not_r b hb
      have hr_M₀ : r ∉ M₀ := by simpa [M₀] using hα₀_not_r
      have hdisj_Ms : ∀ (i j : ℕ) (hi : i < Ms.length) (hj : Ms.length > j),
          i ≠ j → ∀ x, Ms[i].count x ≠ 0 → Ms[j].count x = 0 := by
        intro i j hi hj hij x hxi
        have hi_b : i < blocks.length := by simpa [Ms] using hi
        have hj_b : j < blocks.length := by simpa [Ms] using hj
        have hxi_mem : x ∈ blocks[i] := by
          simpa [Ms] using Multiset.count_ne_zero.mp hxi
        have hdisj_ij : List.Disjoint blocks[i] blocks[j] := by
          rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hpw) i j hi_b hj_b hlt
          · exact ((List.pairwise_iff_getElem.mp hpw) j i hj_b hi_b hgt).symm
        simpa [Ms] using List.count_eq_zero.mpr (hdisj_ij hxi_mem)
      have hdisj_M₀ : ∀ Mᵢ ∈ Ms, ∀ x, Mᵢ.count x ≠ 0 → M₀.count x = 0 := by
        intro Mᵢ hMᵢ x hxi
        rcases List.mem_map.mp hMᵢ with ⟨b, hb, rfl⟩
        have hxb : x ∈ b := Multiset.mem_coe.mp (Multiset.count_ne_zero.mp hxi)
        simpa [M₀] using List.count_eq_zero.mpr (hdisj₀ b hb hxb)
      have hmk := IsYanZhuTree.mk_cons (r := r) (Ms := Ms) (T's := T's) (M₀ := M₀)
        (T₀ := permToTree α₀) (by simp [Ms, T's]) hT's hT₀ hr_Ms hr_M₀ hdisj_Ms hdisj_M₀
      have hM_sum : Multiset.replicate (T's.length + 1) r + Ms.sum + M₀ = M := by
        ext x
        rw [← hcoe, ← hab, Multiset.coe_count, Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate, multiset_count_listSum_local]
        by_cases hxr : x = r
        · subst hxr
          have hz_Ms : (Ms.map (Multiset.count x)).sum = 0 :=
            List.sum_eq_zero fun v hv ↦ by
              rcases List.mem_map.mp hv with ⟨Mᵢ, hMᵢ, rfl⟩
              exact Multiset.count_eq_zero.mpr (hr_Ms Mᵢ hMᵢ)
          have hz_M₀ : M₀.count x = 0 := Multiset.count_eq_zero.mpr hr_M₀
          rw [hz_Ms, hz_M₀, count_self_assembleBlocks hbs_not_r hα₀_not_r]
          simp [T's, blocks]
        · rw [count_assembleBlocks_of_ne hxr]
          simp only [Ne.symm hxr, ↓reduceIte, Nat.zero_add]
          have hmap_eq : Ms.map (Multiset.count x) = blocks.map (fun b ↦ b.count x) := by
            simp [Ms]
          rw [hmap_eq]
          simp [M₀]
      have htree_eq : OrderedTree.node 0 (.node r (T's.map (·.relabelRoot r)) ::
          (permToTree α₀).children) = permToTree (r :: tail) := by
        rw [permToTree_cons]
        simp [T's, blocks, α₀, List.map_map]
      rwa [hM_sum, htree_eq] at hmk

/-- `permToTree` is a left inverse to `treeToPerm` on all Yan-Zhu trees over positive multisets. -/
theorem permToTree_treeToPerm {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hpos : ∀ x ∈ M, 0 < x) (hT : IsYanZhuTree M T) :
    permToTree (treeToPerm T) = T := by
  suffices ∀ (n : ℕ) {M : Multiset ℕ} {T : OrderedTree ℕ},
      T.nodeCount ≤ n → (∀ x ∈ M, 0 < x) → IsYanZhuTree M T →
      permToTree (treeToPerm T) = T from
    this T.nodeCount le_rfl hpos hT
  intro n
  induction n with
  | zero =>
    intro M T hle _ _
    exact absurd hle (by have := T.one_le_nodeCount; omega)
  | succ n ih =>
    intro M T hle hpos hT
    rcases T with ⟨lbl, cs⟩
    have hlbl : lbl = 0 := by simpa using hT.rootLabel_eq
    subst hlbl
    rcases cs with _ | ⟨⟨r, grandcs⟩, rest⟩
    · simp
    · rcases (isYanZhuTree_node_zero_cons_iff hpos).mp hT with
        ⟨_, _, hg_root, hM_eq, hr_Ms, hr_M₀, _, _, hTi, hT₀⟩
      let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
      let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
      have hM_eq' : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := hM_eq
      rcases pos_Ms_of_eq hpos hM_eq' with ⟨hpos_Ms, hpos_M₀⟩
      let blocks : List (List ℕ) := grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0)
      let α₀ : List ℕ := treeToPerm (.node 0 rest)
      have hbs_not_r : ∀ b ∈ blocks, r ∉ b := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
        rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
        have hmem_qs := treeToPerm_mem_quasiStirlingPerms
          (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))) (hTi i hi)
        rw [mem_of_mem_quasiStirlingPerms hmem_qs]
        exact hr_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))
      have hα₀_not_r : r ∉ α₀ := by
        have hmem_qs := treeToPerm_mem_quasiStirlingPerms hpos_M₀ hT₀
        rw [mem_of_mem_quasiStirlingPerms hmem_qs]
        exact hr_M₀
      rw [treeToPerm_cons]
      change permToTree (assembleBlocks r blocks α₀) = _
      rw [permToTree_assembleBlocks hbs_not_r hα₀_not_r]
      have hgrand_eq : (blocks.map fun b ↦ (permToTree b).relabelRoot r) = grandcs := by
        apply List.ext_getElem (by simp [blocks])
        intro i h₁ h₂
        simp only [blocks, List.getElem_map]
        rw [ih (nodeCount_grandchild_le hle h₂)
            (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem h₂))) (hTi i h₂),
          OrderedTree.relabelRoot_relabelRoot, ← hg_root grandcs[i] (List.getElem_mem h₂),
          OrderedTree.relabelRoot_label]
      have hrest_eq : (permToTree α₀).children = rest := by
        rw [ih (nodeCount_rest_le hle) hpos_M₀ hT₀, OrderedTree.children_node]
      rw [hgrand_eq, hrest_eq]

/-- `treeToPerm` is a left inverse to `permToTree` on every word `π : List ℕ`. -/
@[simp]
theorem treeToPerm_permToTree (π : List ℕ) : treeToPerm (permToTree π) = π := by
  suffices ∀ (n : ℕ) (π : List ℕ), π.length ≤ n → treeToPerm (permToTree π) = π from
    this π.length π le_rfl
  intro n
  induction n with
  | zero =>
    intro π hlen
    have hnil : π = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp
  | succ n ih =>
    intro π hlen
    rcases π with _ | ⟨r, tail⟩
    · simp
    · rw [permToTree_cons, treeToPerm_cons]
      have hblocks :
          (((disassembleBlocks r tail).1.map fun b ↦ (permToTree b).relabelRoot r).map
            fun g ↦ treeToPerm (g.relabelRoot 0)) = (disassembleBlocks r tail).1 := by
        rw [List.map_map]
        refine (List.map_congr_left fun b hb ↦ ?_).trans (List.map_id _)
        have hlt := length_mem_fst_disassembleBlocks_lt r tail hb
        simp only [List.length_cons] at hlen hlt
        simp only [Function.comp_apply, OrderedTree.relabelRoot_relabelRoot, id_eq]
        rw [← rootLabel_permToTree b, OrderedTree.relabelRoot_label]
        exact ih b (by omega)
      have hα₀ : treeToPerm (.node 0 (permToTree (disassembleBlocks r tail).2).children) =
          (disassembleBlocks r tail).2 := by
        have hlt := length_snd_disassembleBlocks_lt r tail
        simp only [List.length_cons] at hlen hlt
        have hnode : OrderedTree.node 0 (permToTree (disassembleBlocks r tail).2).children =
            permToTree (disassembleBlocks r tail).2 := by
          conv_lhs => rw [← rootLabel_permToTree (disassembleBlocks r tail).2]
          exact OrderedTree.node_label_children _
        rw [hnode]
        exact ih _ (by omega)
      rw [hblocks, hα₀, assembleBlocks_disassembleBlocks]

/-- The Yan-Zhu bijection $\phi : \mathcal{T}_{\mathcal{M}} \simeq
\overline{\mathcal{Q}}_{\mathcal{M}}$ between Yan-Zhu ordered labeled trees and quasi-Stirling
permutations on a multiset `M` of positive integers. -/
def phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) :
    YanZhuTree M ≃ { π // π ∈ quasiStirlingPerms M } where
  toFun T := ⟨treeToPerm T.1, treeToPerm_mem_quasiStirlingPerms hpos T.2⟩
  invFun π := ⟨permToTree π.1, isYanZhuTree_permToTree π.2⟩
  left_inv T := Subtype.ext (permToTree_treeToPerm hpos T.2)
  right_inv π := Subtype.ext (treeToPerm_permToTree π.1)

/-- Underlying word of `phiEquiv hpos T`. -/
@[simp, grind =]
theorem phiEquiv_apply_val {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) (T : YanZhuTree M) :
    (phiEquiv hpos T).1 = treeToPerm T.1 := by rfl

/-- Underlying tree of `(phiEquiv hpos).symm π`. -/
@[simp, grind =]
theorem phiEquiv_symm_apply_val {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (π : { π // π ∈ quasiStirlingPerms M }) :
    ((phiEquiv hpos).symm π).1 = permToTree π.1 := by rfl

/-! ### Statistic Preservation under $\phi$: `(cdes, first, last)` and `(casc, eleaf)` -/

/-- For any nonempty multiset `M` of positive integers, `phiEquiv` maps `treeFirst` to
`wordFirst`. -/
theorem treeFirst_eq_wordFirst_phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    treeFirst T.1 = wordFirst (phiEquiv hpos T).1 := by
  rw [phiEquiv_apply_val]
  rcases hT_eq : T.1 with ⟨lbl, _ | ⟨⟨r, grandcs⟩, rest⟩⟩
  · have hT := T.2
    rw [hT_eq] at hT
    have hM0 : M = 0 := by simpa using hT.sum_children_labels.symm
    exact absurd hM0 hne
  · rw [treeFirst_node_cons, OrderedTree.label_node, treeToPerm_cons,
      wordFirst_assembleBlocks]

/-- For any nonempty multiset `M` of positive integers, `phiEquiv` maps `treeLast` to
`wordLast`. -/
theorem treeLast_eq_wordLast_phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    treeLast T.1 = wordLast (phiEquiv hpos T).1 := by
  rw [phiEquiv_apply_val]
  rcases hT_eq : T.1 with ⟨lbl, cs⟩
  rcases cs with _ | ⟨⟨r, grandcs⟩, rest⟩
  · have hT := T.2
    rw [hT_eq] at hT
    have hM0 : M = 0 := by simpa using hT.sum_children_labels.symm
    exact absurd hM0 hne
  · clear hne hT_eq
    induction rest generalizing r grandcs with
    | nil =>
      rw [treeLast_node_cons, List.getLast_singleton, OrderedTree.label_node,
        treeToPerm_cons, treeToPerm_node_nil, wordLast_assembleBlocks_nil]
    | cons d rest' ih =>
      rcases d with ⟨r₂, grandcs₂⟩
      have hperm_ne : treeToPerm (.node lbl (.node r₂ grandcs₂ :: rest')) ≠ [] := by
        simp [treeToPerm_cons]
      rw [treeLast_node_cons_cons, treeToPerm_cons, wordLast_assembleBlocks_of_ne_nil _ _ hperm_ne,
        ih r₂ grandcs₂]

private theorem grandcs_pos_and_blocks_pos {M : Multiset ℕ} {r : ℕ}
    {grandcs rest : List (OrderedTree ℕ)} (hpos : ∀ x ∈ M, 0 < x)
    (hT : IsYanZhuTree M (.node 0 (.node r grandcs :: rest))) :
    0 < r ∧ (∀ g ∈ grandcs, g.label = r) ∧
      (∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label) ∧
      (∀ c ∈ rest, 0 < c.label) ∧
      (∀ b ∈ grandcs.map (fun g ↦ treeToPerm (g.relabelRoot 0)), r ∉ b) ∧
      r ∉ treeToPerm (.node 0 rest) ∧
      (∀ b ∈ grandcs.map (fun g ↦ treeToPerm (g.relabelRoot 0)), ∀ x ∈ b, 0 < x) ∧
      (∀ x ∈ treeToPerm (.node 0 rest), 0 < x) := by
  rcases (isYanZhuTree_node_zero_cons_iff hpos).mp hT with
    ⟨hr_mem, _, hg_root, hM_eq, hr_Ms, hr_M₀, _, _, hTi, hT₀⟩
  let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
  let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
  have hM_eq' : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := hM_eq
  rcases pos_Ms_of_eq hpos hM_eq' with ⟨hpos_Ms, hpos_M₀⟩
  refine ⟨hpos r hr_mem, hg_root, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg h hh
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    exact (hTi i hi).child_rootLabel_pos
      (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi)))
      (OrderedTree.nil_mem_positions _) (by simpa using hh)
  · intro c hc
    exact hT.child_rootLabel_pos hpos (OrderedTree.nil_mem_positions _)
      (by simpa using List.mem_cons_of_mem _ hc)
  · intro b hb
    rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    have hmem_qs := treeToPerm_mem_quasiStirlingPerms
      (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))) (hTi i hi)
    rw [mem_of_mem_quasiStirlingPerms hmem_qs]
    exact hr_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))
  · have hmem_qs := treeToPerm_mem_quasiStirlingPerms hpos_M₀ hT₀
    rw [mem_of_mem_quasiStirlingPerms hmem_qs]
    exact hr_M₀
  · intro b hb x hxb
    rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    have hmem_qs := treeToPerm_mem_quasiStirlingPerms
      (hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))) (hTi i hi)
    exact hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi)) x
      ((mem_of_mem_quasiStirlingPerms hmem_qs).mp hxb)
  · intro x hx
    have hmem_qs := treeToPerm_mem_quasiStirlingPerms hpos_M₀ hT₀
    exact hpos_M₀ x ((mem_of_mem_quasiStirlingPerms hmem_qs).mp hx)

private theorem filter_ne_nil_map_treeToPerm (grandcs : List (OrderedTree ℕ)) :
    ((grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0)).filter (· ≠ [])) =
      (grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map
        fun g ↦ treeToPerm (g.relabelRoot 0) := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun g _ ↦ ?_
  simp only [Function.comp_apply, decide_eq_decide]
  exact treeToPerm_relabelRoot_ne_nil_iff 0 g

private theorem length_filter_eq_nil_map_treeToPerm (grandcs : List (OrderedTree ℕ)) :
    ((grandcs.map fun g ↦ treeToPerm (g.relabelRoot 0)).filter (· = [])).length =
      (grandcs.filter fun g ↦ decide (g.nodeCount = 1)).length := by
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun g _ ↦ ?_
  simp only [Function.comp_apply, decide_eq_decide]
  exact treeToPerm_relabelRoot_eq_nil_iff 0 g

private theorem erase_zero_ne_zero_of_one_lt_nodeCount {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) (hgt : 1 < T.nodeCount) : M ≠ 0 := by
  have hcard := hT.numVertices_eq
  exact Multiset.card_pos.mp (by omega)

private theorem yanZhuTree_nonempty_ind {P : OrderedTree ℕ → Prop}
    (hstep : ∀ {M : Multiset ℕ}, (∀ x ∈ M, 0 < x) → ∀ {r : ℕ}
      {grandcs rest : List (OrderedTree ℕ)},
      IsYanZhuTree M (.node 0 (.node r grandcs :: rest)) →
      (∀ g ∈ grandcs.filter (fun g ↦ decide (1 < g.nodeCount)),
        P (g.relabelRoot 0) ∧
          treeFirst (g.relabelRoot 0) = wordFirst (treeToPerm (g.relabelRoot 0)) ∧
          treeLast (g.relabelRoot 0) = wordLast (treeToPerm (g.relabelRoot 0))) →
      (rest ≠ [] →
        P (.node 0 rest) ∧
          treeFirst (.node 0 rest) = wordFirst (treeToPerm (.node 0 rest))) →
      P (.node 0 (.node r grandcs :: rest)))
    {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) (hne : M ≠ 0) {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) : P T := by
  suffices ∀ (n : ℕ) {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) (hne : M ≠ 0)
      {T : OrderedTree ℕ}, IsYanZhuTree M T → T.nodeCount ≤ n → P T from
    this T.nodeCount hpos hne hT le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ _ T _ hle
    exact absurd hle (by have := T.one_le_nodeCount; omega)
  | succ n ih =>
    intro M hpos hne T hT hle
    rcases T with ⟨lbl, cs⟩
    have hlbl : lbl = 0 := by simpa using hT.rootLabel_eq
    subst hlbl
    rcases cs with _ | ⟨⟨r, grandcs⟩, rest⟩
    · have hM0 : M = 0 := by simpa using hT.sum_children_labels.symm
      exact absurd hM0 hne
    · rcases (isYanZhuTree_node_zero_cons_iff hpos).mp hT with
        ⟨_, _, _, hM_eq, _, _, _, _, hTi, hT₀⟩
      let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
      let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
      have hM_eq' : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := hM_eq
      rcases pos_Ms_of_eq hpos hM_eq' with ⟨hpos_Ms, hpos_M₀⟩
      refine hstep hpos hT ?_ ?_
      · intro g hg
        rcases List.mem_filter.mp hg with ⟨hg_mem, hgt_b⟩
        have hgt : 1 < g.nodeCount := of_decide_eq_true hgt_b
        rcases List.mem_iff_getElem.mp hg_mem with ⟨i, hi, rfl⟩
        have hMsi_pos := hpos_Ms _ (List.mem_map_of_mem (List.getElem_mem hi))
        have hMsi_ne : (grandcs[i].relabelRoot 0).labels.erase 0 ≠ 0 :=
          erase_zero_ne_zero_of_one_lt_nodeCount (hTi i hi)
            (by rwa [OrderedTree.nodeCount_relabelRoot])
        let Ti : YanZhuTree ((grandcs[i].relabelRoot 0).labels.erase 0) :=
          ⟨grandcs[i].relabelRoot 0, hTi i hi⟩
        exact ⟨ih hMsi_pos hMsi_ne (hTi i hi) (nodeCount_grandchild_le hle hi),
          treeFirst_eq_wordFirst_phiEquiv hMsi_pos hMsi_ne Ti,
          treeLast_eq_wordLast_phiEquiv hMsi_pos hMsi_ne Ti⟩
      · intro hrest_ne
        have hM₀_ne : M₀ ≠ 0 := erase_zero_ne_zero_of_one_lt_nodeCount hT₀
          ((one_lt_nodeCount_iff _).mpr (by simpa using hrest_ne))
        exact ⟨ih hpos_M₀ hM₀_ne hT₀ (nodeCount_rest_le hle),
          treeFirst_eq_wordFirst_phiEquiv hpos_M₀ hM₀_ne ⟨.node 0 rest, hT₀⟩⟩

/-- For any nonempty multiset `M` of positive integers, `phiEquiv` maps cyclic descents `cdes`
to word descents `des`. -/
theorem cdes_eq_des_phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    cdes T.1 = des (phiEquiv hpos T).1 := by
  rw [phiEquiv_apply_val]
  refine yanZhuTree_nonempty_ind (P := fun t ↦ cdes t = des (treeToPerm t)) ?_ hpos hne T.2
  intro M hpos r grandcs rest hT ih_g ih_rest
  rcases grandcs_pos_and_blocks_pos hpos hT with
    ⟨hr_pos, hg_root, hg_pos, hrest_pos, _, _, hb_pos, hα_pos⟩
  rw [cdes_node_zero_cons hr_pos hg_root hg_pos hrest_pos, treeToPerm_cons,
    des_assembleBlocks hr_pos hb_pos hα_pos, filter_ne_nil_map_treeToPerm, List.map_map]
  have hhead : cdes (.node 0 rest) + (if treeFirst (.node 0 rest) < r then 1 else 0) =
      if treeToPerm (.node 0 rest) = [] then 1
      else des (treeToPerm (.node 0 rest)) +
        if wordFirst (treeToPerm (.node 0 rest)) < r then 1 else 0 := by
    rcases rest with _ | ⟨c, cs'⟩
    · simp [hr_pos]
    · have hne_rest : treeToPerm (.node 0 (c :: cs')) ≠ [] := by simp
      rcases ih_rest (List.cons_ne_nil c cs') with ⟨ih₀, hf₀⟩
      simp only [hne_rest, ↓reduceIte, ih₀, hf₀]
  have hsum : ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map fun g ↦
        cdes (g.relabelRoot 0) - 1 + (if treeFirst (g.relabelRoot 0) < r then 1 else 0) +
          (if r < treeLast (g.relabelRoot 0) then 1 else 0)) =
      ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map
        ((fun b ↦ des b - 1 + (if wordFirst b < r then 1 else 0) +
          (if r < wordLast b then 1 else 0)) ∘ fun g ↦ treeToPerm (g.relabelRoot 0))) :=
    List.map_congr_left fun g hg ↦ by
      rcases ih_g g hg with ⟨ih_i, hf_i, hl_i⟩
      simp only [Function.comp_apply, ih_i, hf_i, hl_i]
  rw [hhead, hsum]

/-- Yan-Zhu three-statistic preservation under $\phi$: for any nonempty multiset `M` of positive
integers, `phiEquiv` maps `(cdes, treeFirst, treeLast)` to `(des, wordFirst, wordLast)`. -/
theorem phiEquiv_cdes_first_last {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    (cdes T.1, treeFirst T.1, treeLast T.1) =
      (des (phiEquiv hpos T).1, wordFirst (phiEquiv hpos T).1, wordLast (phiEquiv hpos T).1) := by
  rw [cdes_eq_des_phiEquiv hpos hne T, treeFirst_eq_wordFirst_phiEquiv hpos hne T,
    treeLast_eq_wordLast_phiEquiv hpos hne T]

/-- For any nonempty multiset `M` of positive integers, `phiEquiv` maps cyclic ascents `casc`
to word ascents `asc`. -/
theorem casc_eq_asc_phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    casc T.1 = asc (phiEquiv hpos T).1 := by
  rw [phiEquiv_apply_val]
  refine yanZhuTree_nonempty_ind (P := fun t ↦ casc t = asc (treeToPerm t)) ?_ hpos hne T.2
  intro M hpos r grandcs rest hT ih_g ih_rest
  rcases grandcs_pos_and_blocks_pos hpos hT with
    ⟨hr_pos, hg_root, hg_pos, hrest_pos, _, _, hb_pos, hα_pos⟩
  have hsum : ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map fun g ↦
        casc (g.relabelRoot 0) - 1 + (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
          (if treeLast (g.relabelRoot 0) < r then 1 else 0)) =
      ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map
        ((fun b ↦ asc b - 1 + (if r < wordFirst b then 1 else 0) +
          (if wordLast b < r then 1 else 0)) ∘ fun g ↦ treeToPerm (g.relabelRoot 0))) :=
    List.map_congr_left fun g hg ↦ by
      rcases ih_g g hg with ⟨ih_i, hf_i, hl_i⟩
      simp only [Function.comp_apply, ih_i, hf_i, hl_i]
  rcases rest with _ | ⟨c, cs'⟩
  · rw [casc_node_zero_singleton hr_pos hg_root hg_pos, treeToPerm_cons,
      asc_assembleBlocks hr_pos hb_pos hα_pos, treeToPerm_node_nil,
      filter_ne_nil_map_treeToPerm, List.map_map, hsum]
    simp only [↓reduceIte]
  · have hrest_ne : c :: cs' ≠ [] := List.cons_ne_nil c cs'
    have hperm_ne : treeToPerm (.node 0 (c :: cs')) ≠ [] := by simp
    rcases ih_rest hrest_ne with ⟨ih₀, hf₀⟩
    rw [casc_node_zero_cons_of_ne_nil hr_pos hrest_ne hg_root hg_pos hrest_pos,
      treeToPerm_cons, asc_assembleBlocks hr_pos hb_pos hα_pos,
      filter_ne_nil_map_treeToPerm, List.map_map, ih₀, hf₀, hsum]
    simp only [hperm_ne, ↓reduceIte]

/-- For any nonempty multiset `M` of positive integers, `phiEquiv` maps even-level leaves `eleaf`
to word plateaux `plat`. -/
theorem eleaf_eq_plat_phiEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    eleaf T.1 = plat (phiEquiv hpos T).1 := by
  rw [phiEquiv_apply_val]
  refine yanZhuTree_nonempty_ind (P := fun t ↦ eleaf t = plat (treeToPerm t)) ?_ hpos hne T.2
  intro M hpos r grandcs rest hT ih_g ih_rest
  rcases grandcs_pos_and_blocks_pos hpos hT with
    ⟨hr_pos, _, _, _, hbs_not_r, hα₀_not_r, hb_pos, hα_pos⟩
  have hsum : ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map fun g ↦
        eleaf (g.relabelRoot 0)) =
      ((grandcs.filter fun g ↦ decide (1 < g.nodeCount)).map
        (plat ∘ fun g ↦ treeToPerm (g.relabelRoot 0))) :=
    List.map_congr_left fun g hg ↦ by
      rcases ih_g g hg with ⟨ih_i, _, _⟩
      simp only [Function.comp_apply, ih_i]
  rcases rest with _ | ⟨c, cs'⟩
  · rw [eleaf_node_zero_singleton, treeToPerm_cons,
      plat_assembleBlocks hr_pos hbs_not_r hb_pos hα₀_not_r hα_pos, treeToPerm_node_nil,
      length_filter_eq_nil_map_treeToPerm, filter_ne_nil_map_treeToPerm, List.map_map, hsum]
    simp only [↓reduceIte, Nat.zero_add]
  · have hrest_ne : c :: cs' ≠ [] := List.cons_ne_nil c cs'
    have hperm_ne : treeToPerm (.node 0 (c :: cs')) ≠ [] := by simp
    rcases ih_rest hrest_ne with ⟨ih₀, _⟩
    rw [eleaf_node_zero_cons_of_ne_nil r grandcs hrest_ne, treeToPerm_cons,
      plat_assembleBlocks hr_pos hbs_not_r hb_pos hα₀_not_r hα_pos,
      length_filter_eq_nil_map_treeToPerm, filter_ne_nil_map_treeToPerm, List.map_map,
      ih₀, hsum]
    simp only [hperm_ne, ↓reduceIte]

/-- Full five-statistic preservation under $\phi$: for any nonempty multiset `M` of positive
integers, `phiEquiv` maps `(cdes, casc, eleaf, treeFirst, treeLast)` to
`(des, asc, plat, wordFirst, wordLast)`. -/
theorem phiEquiv_stats {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x)
    (hne : M ≠ 0) (T : YanZhuTree M) :
    (cdes T.1, casc T.1, eleaf T.1, treeFirst T.1, treeLast T.1) =
      (des (phiEquiv hpos T).1, asc (phiEquiv hpos T).1, plat (phiEquiv hpos T).1,
        wordFirst (phiEquiv hpos T).1, wordLast (phiEquiv hpos T).1) := by
  rw [cdes_eq_des_phiEquiv hpos hne T, casc_eq_asc_phiEquiv hpos hne T,
    eleaf_eq_plat_phiEquiv hpos hne T, treeFirst_eq_wordFirst_phiEquiv hpos hne T,
    treeLast_eq_wordLast_phiEquiv hpos hne T]

/-! ### Benchmark Example on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$ -/

/-- The benchmark multiset $\mathcal{M} = \{1, 2, 3^2, 4, 5^3, 6, 7^2\}$. -/
def fig1Multiset : Multiset ℕ := {1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7}

/-- Definitional unfolding of `fig1Multiset`. -/
theorem fig1Multiset_def :
    fig1Multiset = ({1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7} : Multiset ℕ) := by rfl

/-- The Yan-Zhu ordered labeled tree on `fig1Multiset` whose image under $\phi$ is
`[2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5]`. -/
def fig1Tree : OrderedTree ℕ :=
  .node 0
    [ .node 2 []
    , .node 7 [.node 7 [.node 4 []]]
    , .node 5
        [ .node 5 [.node 6 [], .node 3 [.node 3 []]]
        , .node 5 [.node 1 []] ] ]

/-- Definitional unfolding of `fig1Tree`. -/
theorem fig1Tree_def :
    fig1Tree =
      .node 0
        [ .node 2 []
        , .node 7 [.node 7 [.node 4 []]]
        , .node 5
            [ .node 5 [.node 6 [], .node 3 [.node 3 []]]
            , .node 5 [.node 1 []] ] ] := by rfl

/-- Verification of the benchmark Yan-Zhu tree on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$, its image word
`[2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5]` under `treeToPerm`, and its statistics
`casc = 6`, `cdes = 5`, and `eleaf = 1`. -/
theorem fig1Tree_benchmark :
    IsYanZhuTree fig1Multiset fig1Tree ∧
      treeToPerm fig1Tree = [2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5] ∧
      casc fig1Tree = 6 ∧
      cdes fig1Tree = 5 ∧
      eleaf fig1Tree = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hqs : ([2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5] : List ℕ) ∈
        quasiStirlingPerms fig1Multiset := by
      rw [mem_quasiStirlingPerms_iff]
      refine ⟨?_, by decide⟩
      ext x
      rw [Multiset.coe_count, fig1Multiset_def]
      rcases Decidable.em (x ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ)) with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hnot1 : x ∉ ([2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5] : List ℕ) := by
          intro hm; apply hx; simp at hm ⊢; omega
        have hnot2 : x ∉ ({1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7} : Multiset ℕ) := by
          intro hm; apply hx; simp at hm ⊢; omega
        rw [List.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]
    have htree : permToTree [2, 7, 4, 7, 5, 6, 3, 3, 5, 1, 5] = fig1Tree := by
      have hdis : ∀ (r : ℕ) (bs : List (List ℕ)) (α l : List ℕ),
          (bs.flatMap fun b ↦ b ++ [r]) ++ α = l →
          (∀ b ∈ bs, r ∉ b) → r ∉ α → disassembleBlocks r l = (bs, α) := by
        rintro r bs α _ rfl hbs hα
        exact disassembleBlocks_flatMap_of_not_mem hbs hα
      have hp2 := hdis 2 [] [7, 4, 7, 5, 6, 3, 3, 5, 1, 5] [7, 4, 7, 5, 6, 3, 3, 5, 1, 5]
        (by decide) (by decide) (by decide)
      have hp7 := hdis 7 [[4]] [5, 6, 3, 3, 5, 1, 5] [4, 7, 5, 6, 3, 3, 5, 1, 5]
        (by decide) (by decide) (by decide)
      have hp4 := hdis 4 [] [] [] (by decide) (by decide) (by decide)
      have hp5 := hdis 5 [[6, 3, 3], [1]] [] [6, 3, 3, 5, 1, 5]
        (by decide) (by decide) (by decide)
      have hp6 := hdis 6 [] [3, 3] [3, 3] (by decide) (by decide) (by decide)
      have hp3 := hdis 3 [[]] [] [3] (by decide) (by decide) (by decide)
      have hp1 := hdis 1 [] [] [] (by decide) (by decide) (by decide)
      simp only [fig1Tree_def, permToTree_cons, hp2, hp7, hp4, hp5, hp6, hp3, hp1, permToTree_nil,
        List.map_nil, List.map_cons, OrderedTree.relabelRoot_node, OrderedTree.children_node]
    rw [← htree]
    exact isYanZhuTree_permToTree hqs
  · simp [fig1Tree_def, treeToPerm_cons]
  · simp only [fig1Tree_def, casc_node, vertexCasc_def, seqCasc_def,
      OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    decide
  · simp only [fig1Tree_def, cdes_node, vertexCdes_def, seqCdes_def,
      OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    decide
  · simp [fig1Tree_def]

end Papers.arxiv_2106_04348
