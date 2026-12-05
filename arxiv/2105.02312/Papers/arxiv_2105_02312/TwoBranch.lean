module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2105_02312.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Papers.arxiv_2105_02312.Endpaths
import Papers.arxiv_2105_02312.LowerBound
import Papers.arxiv_2105_02312.MainBounds
import Papers.arxiv_2105_02312.Maximality
import Papers.arxiv_2105_02312.TreeBroadcasts
import Papers.arxiv_2105_02312.TreeLemmas
import Papers.arxiv_2105_02312.TwoBranchStructure

/-!
# Exact Values for Trees with Exactly Two Branch Vertices

Exact formula for the boundary independence broadcast number `α_bn(T)` of every finite tree `T`
with branch set `{b₁, b₂}`, together with the strict-inequality family sitting strictly between
the lower and upper bounds and a concrete verification on the `14`-vertex tree witness.

## Main declarations

- `nat_add_one_div_two_eq_ceil_half`: `(n + 1) / 2 = Nat.ceil ((n : ℝ) / 2)`.
- `twoBranch_claim_one`: if an attached leaf `x ∈ L(b₁)` of a minimal `α_bn(T)`-broadcast
  overdominates `b₁`, then `B_f(x) = {b₂}` and `f x = dist_T(x, b₂)`.
- `twoBranch_claim_two`: under the hypotheses of Claim 1, `dist_T(x, b₁) = maxLeafVal T b₁`.
- `IsTree.bnIndepBroadcastNum_eq_of_branchVertexSet_eq_pair`:
  `α_bn(T) = n - 1 - min ((dist_T(b₁, b₂) + 1) / 2) (min (lossVal T b₁) (lossVal T b₂))`.
- `IsTree.strict_between_of_branchVertexSet_eq_pair`: strict separation
  `n - b(T) - |W_int(T)| + α(Int(T)) < α_bn(T) < n - b(T) - ρ(T)`.
- `figFourTree` and `exists_fig4_twoBranch_witness`: explicit `14`-vertex witness satisfying
  `10 < α_bn(T) = 11 < 12`.

## Source correspondence

Corresponds to `arXiv:2105.02312v1`, Section 2 (``) and Section 5
(``, ``, ``, ``, and ``).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Arithmetic and Local Broadcast Helpers -/

section LocalHelpers

variable {V : Type*}

/-- Natural-number ceiling-half formula: `(n + 1) / 2 = Nat.ceil ((n : ℝ) / 2)`. -/
theorem nat_add_one_div_two_eq_ceil_half (n : ℕ) : (n + 1) / 2 = Nat.ceil ((n : ℝ) / 2) := by
  refine eq_of_forall_ge_iff fun m ↦ ?_
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h1 : (n : ℝ) ≤ (m : ℝ) * 2 ↔ n ≤ m * 2 := by exact_mod_cast Iff.rfl
  rw [h1]
  omega

private lemma mem_fNeighborhood_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fNeighborhood G f v ↔ G.dist v u ≤ f v := by
  rw [mem_fNeighborhood_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_le]

private lemma mem_fBoundary_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} {v u : V} : u ∈ fBoundary G f v ↔ G.dist v u = f v := by
  rw [mem_fBoundary_iff, G.edist_comm, ← (hG v u).coe_dist_eq_edist, Nat.cast_inj]

private lemma dist_le_compEccent {G : SimpleGraph V} (hG : G.Connected) {u v : V} :
    (G.dist u v : ℕ∞) ≤ compEccent G u := by
  rw [(hG u v).coe_dist_eq_edist]
  exact edist_le_compEccent_of_reachable (hG u v)

private lemma notMem_leafSet_of_mem_branchVertexSet {T : SimpleGraph V} {w : V}
    (hw : w ∈ T.branchVertexSet) : w ∉ T.leafSet := fun hl ↦
  (T.mem_branchVertexSet_iff.mp hw).not_isLeaf (T.mem_leafSet_iff.mp hl)

end LocalHelpers

/-! ### 2. Case 1 and Branch-Overdomination Dichotomy -/

section UpperBoundHelpers

variable {V : Type*}

/-- If no vertex on the internal degree-`2` path hears any leaf under `f`, then
`bnIndepBroadcastNum T ≤ Fintype.card V - 1 - (T.dist b₁ b₂ + 1) / 2`. -/
private lemma twoBranch_case_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) (hk2 : 2 ≤ p.length) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f)
    (hgt : gtOneSet f ⊆ T.leafSet) (hfb1 : f b₁ = 0) (hfb2 : f b₂ = 0)
    (hno : ∀ u ∈ intDegTwoSet T, ∀ l ∈ T.leafSet, ¬ Hears T f u l) :
    bnIndepBroadcastNum T ≤ Fintype.card V - 1 - (T.dist b₁ b₂ + 1) / 2 := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have hint_eq := twoBranch_intDegTwoSet_eq hT hne hB hp
  let v₁ := p.getVert 1
  let v_k1 := p.getVert (p.length - 1)
  have hv1_int : v₁ ∈ intDegTwoSet T := by
    rw [hint_eq]; refine ⟨p.getVert_mem_support 1, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := (hp.getVert_eq_start_iff (by omega : 1 ≤ p.length)).mp h; omega
    · have := (hp.getVert_eq_end_iff (by omega : 1 ≤ p.length)).mp h; omega
  have hvk1_int : v_k1 ∈ intDegTwoSet T := by
    rw [hint_eq]; refine ⟨p.getVert_mem_support (p.length - 1), fun h ↦ ?_, fun h ↦ ?_⟩
    · have := (hp.getVert_eq_start_iff (by omega : p.length - 1 ≤ p.length)).mp h; omega
    · have := (hp.getVert_eq_end_iff (by omega : p.length - 1 ≤ p.length)).mp h; omega
  have hle1 : ∀ l ∈ branchLeaves T b₁, f l ≤ T.dist b₁ l := fun l hl ↦ by
    by_cases hfl0 : f l = 0
    · omega
    · have hnh := hno v₁ hv1_int l hl.1
      rw [hears_iff_dist_of_connected hT.connected] at hnh; push Not at hnh
      have hdv1 := hnh (Nat.pos_of_ne_zero hfl0)
      have hl_sub : l ∈ branchSubtreeVerts T b₁ := by
        obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ l
        exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hl, q, hq, q.end_mem_support⟩)
      have hd_eq := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hl_sub
        (p.getVert_mem_support 1)
      have hdbv1 : T.dist b₁ v₁ = 1 := IsTree.dist_getVert_of_isPath hT hp (by omega)
      rw [SimpleGraph.dist_comm (u := v₁) (v := l), hd_eq, hdbv1,
        SimpleGraph.dist_comm (u := l) (v := b₁)] at hdv1
      omega
  have hle2 : ∀ l ∈ branchLeaves T b₂, f l ≤ T.dist b₂ l := fun l hl ↦ by
    by_cases hfl0 : f l = 0
    · omega
    · have hnh := hno v_k1 hvk1_int l hl.1
      rw [hears_iff_dist_of_connected hT.connected] at hnh; push Not at hnh
      have hdv := hnh (Nat.pos_of_ne_zero hfl0)
      have hl_sub : l ∈ branchSubtreeVerts T b₂ := by
        obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₂ l
        exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hl, q, hq, q.end_mem_support⟩)
      have hd_eq := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
        (by rw [hB, Set.pair_comm]) hp.reverse hl_sub
        (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support (p.length - 1))
      have hdbv : T.dist b₂ v_k1 = 1 := by
        rw [SimpleGraph.dist_comm]
        have := IsTree.dist_getVert_end_of_isPath hT hp (p.length - 1)
        change T.dist v_k1 b₂ = _ at this; omega
      rw [SimpleGraph.dist_comm (u := v_k1) (v := l), hd_eq, hdbv,
        SimpleGraph.dist_comm (u := l) (v := b₂)] at hdv
      omega
  have hsum1 := twoBranch_sum_branchSubtree_le hT hb₁ hf.1 hfb1 hgt hle1
  have hsum2 := twoBranch_sum_branchSubtree_le hT hb₂ hf.1 hfb2 hgt hle2
  let D : Finset V := posFinset f ∩ intDegTwoFinset T
  have hsum_int : ∑ u ∈ intDegTwoFinset T, f u = D.card := by
    have hpt : ∀ u ∈ intDegTwoFinset T, f u = if u ∈ D then 1 else 0 := fun u hu ↦ by
      have hu_nl : u ∉ T.leafSet := Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
        (mem_intDegTwoFinset.mp hu).1
      have hle1_u : f u ≤ 1 := by
        by_contra hgt1
        exact hu_nl (hgt (mem_gtOneSet_iff.mpr (by omega)))
      split_ifs with huD
      · have := mem_posFinset.mp (Finset.mem_inter.mp huD).1; omega
      · have hnot : u ∉ posFinset f := fun hp' ↦ huD (Finset.mem_inter.mpr ⟨hp', hu⟩)
        rw [mem_posFinset] at hnot; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp only [Finset.mem_filter, D, Finset.mem_inter]; tauto
  have hD_ind : T.IsIndepSet (D : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨hu_pos, hu_int⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hu)
    obtain ⟨hv_pos, hv_int⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
    have hfu : f u = 1 := by
      have hu_nl : u ∉ T.leafSet := Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
        (mem_intDegTwoFinset.mp hu_int).1
      have : f u ≤ 1 := by by_contra hgt1; exact hu_nl (hgt (mem_gtOneSet_iff.mpr (by omega)))
      have : 0 < f u := mem_posFinset.mp hu_pos; omega
    have hbd := (hf.1.2 u (mem_posFinset.mp hu_pos) v (mem_posFinset.mp hv_pos) huv
      ⟨mem_fNeighborhood_self T f u,
       (mem_fNeighborhood_iff_dist hT.connected).mpr
         (by rw [SimpleGraph.dist_comm, T.dist_eq_one_iff_adj.mpr hadj]; exact
           by have : 0 < f v := mem_posFinset.mp hv_pos; omega)⟩).1
    rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd
    omega
  have hD_le : D.card ≤ T.dist b₁ b₂ / 2 := by
    let e := twoBranchIntDegTwoEquivPathGraph hT hne hB hp
    let D' : Finset (Fin (p.length - 1)) :=
      (D.attach.image fun u ↦ e ⟨u.1, mem_intDegTwoFinset.mp (Finset.mem_inter.mp u.2).2⟩)
    have hinj : Function.Injective (fun u : D ↦
        e ⟨u.1, mem_intDegTwoFinset.mp (Finset.mem_inter.mp u.2).2⟩) := fun u₁ u₂ h ↦ by
      have := e.injective h
      exact Subtype.ext (congrArg (fun x : ↥(intDegTwoSet T) ↦ x.1) this)
    have hcard_D' : D'.card = D.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hD'_ind : (pathGraph (p.length - 1)).IsIndepSet (D' : Set (Fin (p.length - 1))) := by
      intro a ha b hb hne_ab hadj
      rw [Finset.coe_image, Set.mem_image] at ha hb
      obtain ⟨u₁, _, rfl⟩ := ha
      obtain ⟨u₂, _, rfl⟩ := hb
      have hadj' : T.Adj u₁.1 u₂.1 := e.map_adj_iff.mp hadj
      exact hD_ind u₁.2 u₂.2 (fun h ↦ hne_ab (by congr 1; exact Subtype.ext h)) hadj'
    have hle := hD'_ind.card_le_indepNum
    rw [twoBranch_pathGraph_indepNum, hcard_D', show p.length - 1 + 1 = p.length by omega,
      ← hT.dist_eq_length_of_isPath hp] at hle
    exact hle
  have hwt := twoBranch_broadcastWeight_partition hT hne hB hp f
  have hcard := twoBranch_card_eq_sumLeafVal_add hT hne hB
  rw [← hf.2, hwt, hsum_int]
  omega

private lemma twoBranch_branch_overdom_dichotomy [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) {f : V → ℕ} (_hf : IsAlphaBnBroadcast T f)
    (hcases : ∀ l ∈ T.leafSet,
      let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
      X.Nonempty →
        (∀ v ∈ fBoundary T f l, v ∉ T.leafSet ∧ v ∉ extDegTwoSet T) ∧
        ((∃ w ∈ X, f l = T.dist l w + 1 ∧
            ((branchLeaves T w = {l} ∧ X = {w}) ∨
             (branchLeaves T w = ∅ ∧ ∀ w' ∈ X, w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
          ((∀ w ∈ X, T.dist l w + 3 ≤ f l) ∧ (fBoundary T f l).ncard = 1)))
    {x : V} (hx : x ∈ branchLeaves T b₁) (hov : T.dist x b₁ < f x) :
    ∃ (j : ℕ) (_hj3 : 3 ≤ j) (_hjk : j ≤ p.length),
      fBoundary T f x = {p.getVert j} ∧ f x = T.dist x b₁ + j ∧
      (∀ l ∈ branchLeaves T b₁, l ≠ x → T.dist b₁ l < j) ∧
      ∀ z ∈ branchSubtreeVerts T b₁, T.dist x z < f x := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₁_X : b₁ ∈ {w ∈ T.branchVertexSet | Overdominates T f x w} :=
    ⟨hb₁, (overdominates_iff_dist_of_connected hT.connected).mpr
      (by rw [SimpleGraph.dist_comm]; exact hov)⟩
  have hXne : {w ∈ T.branchVertexSet | Overdominates T f x w}.Nonempty := ⟨b₁, hb₁_X⟩
  obtain ⟨hno_bd, hdich⟩ := hcases x hx.1 hXne
  have hge3_nc : (∀ w ∈ {w ∈ T.branchVertexSet | Overdominates T f x w}, T.dist x w + 3 ≤ f x) ∧
      (fBoundary T f x).ncard = 1 := by
    rcases hdich with ⟨w, hwX, _, (⟨hlw, hXw⟩ | ⟨h0w, _⟩)⟩ | hgood
    · have hwb1 : b₁ = w := Set.mem_singleton_iff.mp (hXw ▸ hb₁_X)
      rw [← hwb1] at hlw
      have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne hB
      rw [card_branchLeavesFinset_eq_ncard, hlw, Set.ncard_singleton] at h2
      omega
    · have hw_br : w ∈ T.branchVertexSet := hwX.1
      rw [hB] at hw_br
      rcases hw_br with rfl | rfl
      · have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne hB
        rw [card_branchLeavesFinset_eq_ncard, h0w, Set.ncard_empty] at h2; omega
      · have h2 := twoBranch_two_le_card_branchLeavesFinset hT hne.symm (by rw [hB, Set.pair_comm])
        rw [card_branchLeavesFinset_eq_ncard, h0w, Set.ncard_empty] at h2; omega
    · exact hgood
  obtain ⟨v_bd, hv_bd_eq⟩ := Set.ncard_eq_one.mp hge3_nc.2
  have hv_bd_mem : v_bd ∈ fBoundary T f x := hv_bd_eq ▸ Set.mem_singleton v_bd
  have hv_no := hno_bd v_bd hv_bd_mem
  have hv_not : ∀ {b}, v_bd ∉ branchSubtreeVerts T b \ {b} :=
    fun {_} ↦ notMem_branchSubtreeVerts_sdiff_of_notMem_leaf_notMem_extDegTwo hT hv_no.1 hv_no.2
  have hv_p : v_bd ∈ p.support := by
    rcases twoBranch_vertex_partition hT hne hB hp v_bd with h1 | h2 | h3
    · exact False.elim (hv_not h1)
    · exact False.elim (hv_not h2)
    · exact h3
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_p
  have hx_sub : x ∈ branchSubtreeVerts T b₁ := by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ x
    exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x, hx, q, hq, q.end_mem_support⟩)
  have hdx_bd : T.dist x v_bd = T.dist x b₁ + j := by
    rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hv_p,
      ← hj_eq, IsTree.dist_getVert_of_isPath hT hp hj_le]
  have hfx_eq : f x = T.dist x b₁ + j :=
    (mem_fBoundary_iff_dist hT.connected).mp hv_bd_mem |>.symm.trans hdx_bd
  have hge3_b1 := hge3_nc.1 b₁ hb₁_X
  have hj3 : 3 ≤ j := by omega
  have hlt_j : ∀ l ∈ branchLeaves T b₁, l ≠ x → T.dist b₁ l < j := fun l hl hlx ↦ by
    by_contra hge_j; push Not at hge_j
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ l
    obtain ⟨px, hpx⟩ := hT.connected.exists_isPath b₁ x
    have hql : q.length = T.dist b₁ l := (hT.dist_eq_length_of_isPath hq).symm
    let y := q.getVert j
    have hy_dist : T.dist b₁ y = j := IsTree.dist_getVert_of_isPath hT hq (by omega)
    have hy_neb1 : y ≠ b₁ := fun h ↦ by
      have := (hq.getVert_eq_start_iff (by omega : j ≤ q.length)).mp h; omega
    have hy_sub : y ∈ branchSubtreeVerts T b₁ :=
      mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hl, q, hq, q.getVert_mem_support j⟩)
    have hxy_dist : T.dist x y = T.dist x b₁ + j := by
      have := twoBranch_dist_eq_add_of_branchLeaves_ne hT hx hl hlx.symm hpx hq
        (q.getVert_mem_support j)
      change T.dist x y = T.dist x b₁ + T.dist b₁ y at this
      rw [this, hy_dist]
    have hy_bd : y ∈ fBoundary T f x :=
      (mem_fBoundary_iff_dist hT.connected).mpr (by rw [hxy_dist, hfx_eq])
    rw [hv_bd_eq, Set.mem_singleton_iff, ← hj_eq] at hy_bd
    exact twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp
      (hy_bd ▸ p.getVert_mem_support j) (hy_bd ▸ hy_neb1) hy_sub
  have hov_sub : ∀ z ∈ branchSubtreeVerts T b₁, T.dist x z < f x := fun z hz ↦ by
    rcases mem_branchSubtreeVerts_iff.mp hz with rfl | ⟨l, hl, q, hq, hzq⟩
    · omega
    · by_cases hlx : l = x
      · subst hlx
        have hadd := IsTree.dist_add_dist_eq_of_mem_support hT hq hzq
        rw [SimpleGraph.dist_comm (u := z) (v := l),
          SimpleGraph.dist_comm (u := b₁) (v := l)] at hadd
        omega
      · obtain ⟨px, hpx⟩ := hT.connected.exists_isPath b₁ x
        have hadd_x := twoBranch_dist_eq_add_of_branchLeaves_ne hT hx hl (Ne.symm hlx) hpx hq hzq
        have hadd_l := IsTree.dist_add_dist_eq_of_mem_support hT hq hzq
        have hlt := hlt_j l hl hlx; omega
  exact ⟨j, hj3, hj_le, by rw [hv_bd_eq, hj_eq], hfx_eq, hlt_j, hov_sub⟩

end UpperBoundHelpers

/-! ### 3. Claims 1 & 2 and Cases 2–3 -/

section TwoBranchClaims

variable {V : Type*}

/-- In a minimal `α_bn(T)`-broadcast `f` whose values exceeding `1` are supported on leaves and
satisfying the branch-overdomination boundary dichotomy, if an attached leaf
`x ∈ branchLeaves T b₁` overdominates `b₁`, then `fBoundary T f x = {b₂}` and
`f x = T.dist x b₂`. -/
theorem twoBranch_claim_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet)
    (hcases : ∀ l ∈ T.leafSet,
      let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
      X.Nonempty →
        (∀ v ∈ fBoundary T f l, v ∉ T.leafSet ∧ v ∉ extDegTwoSet T) ∧
        ((∃ w ∈ X, f l = T.dist l w + 1 ∧
            ((branchLeaves T w = {l} ∧ X = {w}) ∨
             (branchLeaves T w = ∅ ∧ ∀ w' ∈ X, w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
          ((∀ w ∈ X, T.dist l w + 3 ≤ f l) ∧ (fBoundary T f l).ncard = 1)))
    {x : V} (hx : x ∈ branchLeaves T b₁) (hov : T.dist x b₁ < f x) :
    fBoundary T f x = {b₂} ∧ f x = T.dist x b₂ := by
  classical
  have : Nontrivial V := ⟨⟨b₁, b₂, hne⟩⟩
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have h2_1 : 2 ≤ (branchLeaves T b₁).ncard := by
    rw [← card_branchLeavesFinset_eq_ncard]
    exact twoBranch_two_le_card_branchLeavesFinset hT hne hB
  have h2_2 : 2 ≤ (branchLeaves T b₂).ncard := by
    rw [← card_branchLeavesFinset_eq_ncard]
    exact twoBranch_two_le_card_branchLeavesFinset hT hne.symm (by rw [hB, Set.pair_comm])
  have hfb1 : f b₁ = 0 := twoBranch_alpha_branchVertex_zero hT hb₁ h2_1 hf hgt
  have hfb2 : f b₂ = 0 := twoBranch_alpha_branchVertex_zero hT hb₂ h2_2 hf hgt
  have hdom : IsDominatingBroadcast T f :=
    ((isMaximalBnIndep_iff_isDominating_and hT.connected hf.1).mp hf.isMaximalBnIndep).1
  obtain ⟨j, hj3, hj_le, hbd_x, hfx_eq, _, hov_sub⟩ :=
    twoBranch_branch_overdom_dichotomy hT hne hB hp hf hcases hx hov
  have hx_sub : x ∈ branchSubtreeVerts T b₁ := by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ x
    exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x, hx, q, hq, q.end_mem_support⟩)
  have hx_pos : x ∈ posSet f := mem_posSet_iff.mpr (by omega)
  have hdx_b2 : T.dist x b₂ = T.dist x b₁ + p.length := by
    rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
      p.end_mem_support, hT.dist_eq_length_of_isPath hp]
  have hpos_loc : ∀ {u : V}, u ∈ posSet f → u ≠ x →
      (∃ i, j < i ∧ i < p.length ∧ u = p.getVert i) ∨
        u ∈ branchSubtreeVerts T b₂ \ {b₂} := fun {u} hu hux ↦ by
    rcases twoBranch_vertex_partition hT hne hB hp u with hu1 | hu2 | hup
    · exfalso
      have hdxu : T.dist x u < f x := hov_sub u hu1.1
      have hbd := (hf.1.2 x hx_pos u hu hux.symm
        ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hdxu.le,
         mem_fNeighborhood_self T f u⟩).1
      rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
    · exact Or.inr hu2
    · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hup
      have hdxu : T.dist x u = T.dist x b₁ + i := by
        rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hup,
          ← hi_eq, IsTree.dist_getVert_of_isPath hT hp hi_le]
      by_cases hij : i ≤ j
      · exfalso
        have hmem_x : u ∈ fNeighborhood T f x :=
          (mem_fNeighborhood_iff_dist hT.connected).mpr (by omega)
        have hbd := (hf.1.2 x hx_pos u hu hux.symm ⟨hmem_x, mem_fNeighborhood_self T f u⟩).2
        rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd
        rw [mem_posSet_iff] at hu; omega
      · by_cases hik : i = p.length
        · exfalso
          have hub2 : u = b₂ := by rw [← hi_eq, hik, Walk.getVert_length]
          rw [mem_posSet_iff, hub2, hfb2] at hu; omega
        · exact Or.inl ⟨i, by omega, by omega, hi_eq.symm⟩
  have hjk : j = p.length := by
    by_contra hj_ne
    have hj_lt : j < p.length := lt_of_le_of_ne hj_le hj_ne
    by_cases hjk1 : j + 1 = p.length
    · have hb2_not_nx : b₂ ∉ fNeighborhood T f x := by
        rw [mem_fNeighborhood_iff_dist hT.connected, hdx_b2]; omega
      obtain ⟨y₀, hy₀⟩ := hdom.hears b₂
      have hy₀_pos : y₀ ∈ posSet f := hy₀.1
      have hy₀_dist : T.dist b₂ y₀ ≤ f y₀ :=
        (hears_iff_dist_of_connected hT.connected).mp hy₀ |>.2
      have hy₀_nex : y₀ ≠ x := fun h ↦ hb2_not_nx
        ((mem_fNeighborhood_iff_dist hT.connected).mpr (by
          rw [SimpleGraph.dist_comm, ← h]; exact hy₀_dist))
      have hpriv : p.getVert j ∈ fPrivateBoundary T f x := by
        rw [mem_fPrivateBoundary_iff]
        refine ⟨fBoundary_subset_fNeighborhood T f x (by rw [hbd_x]; exact Set.mem_singleton _), ?_⟩
        rintro ⟨w, hw⟩
        have hwx : w ≠ x := by
          rintro rfl
          have hdw := (hears_iff_dist_of_connected hT.connected).mp hw |>.2
          rw [Function.update_self, SimpleGraph.dist_comm,
            twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
              (p.getVert_mem_support j),
            IsTree.dist_getVert_of_isPath hT hp hj_le] at hdw
          omega
        have hw_pos : w ∈ posSet f := by
          have := hw.1; rw [Function.update_of_ne hwx] at this; exact this
        have hdw_le : T.dist w (p.getVert j) ≤ f w := by
          have := (hears_iff_dist_of_connected hT.connected).mp hw |>.2
          rw [Function.update_of_ne hwx] at this
          rwa [SimpleGraph.dist_comm]
        rcases hpos_loc hw_pos hwx with ⟨i, _, _, _⟩ | hw2
        · omega
        · have hdw_eq : T.dist w (p.getVert j) = T.dist w b₂ + 1 := by
            have := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
              (by rw [hB, Set.pair_comm]) hp.reverse hw2.1
              (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support j)
            have hdb2j : T.dist b₂ (p.getVert j) = 1 := by
              rw [SimpleGraph.dist_comm]
              have := IsTree.dist_getVert_end_of_isPath hT hp j
              change T.dist (p.getVert j) b₂ = p.length - j at this; omega
            rw [this, hdb2j]
          by_cases hwl : w ∈ branchLeaves T b₂
          · by_cases hw_ov : T.dist w b₂ < f w
            · obtain ⟨j', hj3', hj'_le, _, hfw_eq, _, _⟩ :=
                twoBranch_branch_overdom_dichotomy hT hne.symm (by rw [hB, Set.pair_comm])
                  hp.reverse hf hcases hwl hw_ov
              rw [Walk.length_reverse] at hj'_le
              have hlt_fw : T.dist w (p.getVert j) < f w := by rw [hdw_eq, hfw_eq]; omega
              have hbd := (hf.1.2 x hx_pos w hw_pos hwx.symm
                ⟨fBoundary_subset_fNeighborhood T f x (by rw [hbd_x]; exact Set.mem_singleton _),
                 (mem_fNeighborhood_iff_dist hT.connected).mpr hlt_fw.le⟩).2
              rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
            · omega
          · obtain ⟨l, hl, q, hq, hwq⟩ := (mem_branchSubtreeVerts_iff.mp hw2.1).resolve_left hw2.2
            have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hq
            have hwnl : w ∉ T.leafSet := by
              by_cases hwl' : w = l
              · exact False.elim (hwl (hwl' ▸ hl))
              · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
                  ((isEndpath_iff.mp hend).2.2 w hwq hw2.2 hwl')
            have hw1 : f w ≤ 1 := by
              by_contra hgt1; exact hwnl (hgt (mem_gtOneSet_iff.mpr (by omega)))
            have hdw_pos : 1 ≤ T.dist w b₂ := hT.connected.pos_dist_of_ne hw2.2
            omega
      have hmax := ((isMaximalBnIndep_iff_isDominating_and hT.connected hf.1).mp
        hf.isMaximalBnIndep).2
      rcases hmax with ⟨v₀, hv₀⟩ | hall
      · have h1 : x = v₀ := Set.mem_singleton_iff.mp (hv₀ ▸ hx_pos)
        have h2 : y₀ = v₀ := Set.mem_singleton_iff.mp (hv₀ ▸ hy₀_pos)
        exact hy₀_nex (h2.trans h1.symm)
      · obtain ⟨u, hu_bd, hu_np⟩ := hall x hx_pos
        rw [hbd_x, Set.mem_singleton_iff] at hu_bd
        exact hu_np (hu_bd ▸ hpriv)
    · have hj_lt2 : j + 1 < p.length := by omega
      have hdom_next := hdom.hears (p.getVert (j + 1))
      have h_int_or_leaf :
          (∃ i, (i = j + 1 ∨ (i = j + 2 ∧ p.getVert (j + 1) ∉ posSet f)) ∧
            i < p.length ∧ p.getVert i ∈ posSet f) ∨
          ∃ l ∈ branchLeaves T b₂, Hears T f (p.getVert (j + 1)) l := by
        by_cases hj1_pos : p.getVert (j + 1) ∈ posSet f
        · exact Or.inl ⟨j + 1, Or.inl rfl, hj_lt2, hj1_pos⟩
        · obtain ⟨w, hw⟩ := hdom_next
          have hw_dist := (hears_iff_dist_of_connected hT.connected).mp hw |>.2
          have hwx : w ≠ x := fun h ↦ by
            have hd := hw_dist
            rw [h, SimpleGraph.dist_comm,
              twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
                (p.getVert_mem_support (j + 1)),
              IsTree.dist_getVert_of_isPath hT hp hj_lt2.le] at hd
            omega
          rcases hpos_loc hw.1 hwx with ⟨i, hij, hik, hwi⟩ | hw2
          · have hwi_nl : w ∉ T.leafSet := by
              have hw_int : w ∈ intDegTwoSet T := by
                rw [twoBranch_intDegTwoSet_eq hT hne hB hp, hwi]
                refine ⟨p.getVert_mem_support i, fun h ↦ ?_, fun h ↦ ?_⟩
                · have := (hp.getVert_eq_start_iff hik.le).mp h; omega
                · have := (hp.getVert_eq_end_iff hik.le).mp h; omega
              exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) hw_int.1
            have hfw1 : f w ≤ 1 := by
              by_contra hgt1; exact hwi_nl (hgt (mem_gtOneSet_iff.mpr (by omega)))
            have hdw : T.dist w (p.getVert (j + 1)) = Int.natAbs ((i : ℤ) - (j + 1)) := by
              rw [hwi]; exact twoBranch_dist_getVert_getVert_of_isPath hT hp hik.le hj_lt2.le
            have hdl := hw_dist
            rw [SimpleGraph.dist_comm, hdw] at hdl
            have hi2 : i = j + 2 := by
              have : i ≠ j + 1 := fun h ↦ hj1_pos (h ▸ hwi ▸ hw.1)
              omega
            exact Or.inl ⟨i, Or.inr ⟨hi2, hj1_pos⟩, hik, hwi ▸ hw.1⟩
          · by_cases hwl : w ∈ branchLeaves T b₂
            · exact Or.inr ⟨w, hwl, hw⟩
            · exfalso
              obtain ⟨l, hl, q, hq, hwq⟩ :=
                (mem_branchSubtreeVerts_iff.mp hw2.1).resolve_left hw2.2
              have hend := IsTree.isEndpath_of_mem_branchLeaves hT hl hq
              have hwnl : w ∉ T.leafSet := by
                by_cases hwl' : w = l
                · exact False.elim (hwl (hwl' ▸ hl))
                · exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
                    ((isEndpath_iff.mp hend).2.2 w hwq hw2.2 hwl')
              have hfw1 : f w ≤ 1 := by
                by_contra hgt1; exact hwnl (hgt (mem_gtOneSet_iff.mpr (by omega)))
              have hdw_eq := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
                (by rw [hB, Set.pair_comm]) hp.reverse hw2.1
                (by rw [Walk.support_reverse, List.mem_reverse]
                    exact p.getVert_mem_support (j + 1))
              have hdb2 : T.dist b₂ (p.getVert (j + 1)) = p.length - (j + 1) := by
                rw [SimpleGraph.dist_comm]
                exact IsTree.dist_getVert_end_of_isPath hT hp (j + 1)
              have hdw_pos : 1 ≤ T.dist w b₂ := hT.connected.pos_dist_of_ne hw2.2
              have hdl := hw_dist
              rw [SimpleGraph.dist_comm, hdw_eq, hdb2] at hdl; omega
      rcases h_int_or_leaf with ⟨i, hi_case, hik, hi_pos⟩ | ⟨l, hl2, hl_hears⟩
      · let t := p.getVert i
        have htx : t ≠ x := fun h ↦ by
          have ht_not : t ∉ branchSubtreeVerts T b₁ :=
            twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp
              (p.getVert_mem_support i) (fun h' ↦ by
                have := (hp.getVert_eq_start_iff hik.le).mp h'; omega)
          exact ht_not (h ▸ hx_sub)
        have hft1 : f t = 1 := by
          have ht_int : t ∈ intDegTwoSet T := by
            rw [twoBranch_intDegTwoSet_eq hT hne hB hp]
            refine ⟨p.getVert_mem_support i, fun h ↦ ?_, fun h ↦ ?_⟩
            · have := (hp.getVert_eq_start_iff hik.le).mp h; omega
            · have := (hp.getVert_eq_end_iff hik.le).mp h; omega
          have ht_nl := Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) ht_int.1
          have : f t ≤ 1 := by by_contra hgt1; exact ht_nl (hgt (mem_gtOneSet_iff.mpr (by omega)))
          have : 0 < f t := mem_posSet_iff.mp hi_pos; omega
        have hdxt : T.dist x t = T.dist x b₁ + i := by
          rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
            (p.getVert_mem_support i), IsTree.dist_getVert_of_isPath hT hp hik.le]
        let g₂ : V → ℕ := Function.update (Function.update f t 0) x (T.dist x t + 1)
        have hg2_x : g₂ x = T.dist x t + 1 := by simp [g₂]
        have hg2_t : g₂ t = 0 := by simp [g₂, htx]
        have hg2_other : ∀ {u : V}, u ≠ x → u ≠ t → g₂ u = f u := fun hux hut ↦ by
          simp [g₂, hux, hut]
        have hg2_bc : IsBroadcast T g₂ := fun u ↦ by
          by_cases hux : u = x
          · subst hux
            obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp
              (by rw [card_branchLeavesFinset_eq_ncard]; omega : 0 < (branchLeavesFinset T b₂).card)
            have hl2_bl : l₂ ∈ branchLeaves T b₂ := mem_branchLeavesFinset.mp hl₂
            have hl2_sub : l₂ ∈ branchSubtreeVerts T b₂ := by
              obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₂ l₂
              exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l₂, hl2_bl, q, hq, q.end_mem_support⟩)
            have hl2_neb2 : l₂ ≠ b₂ := fun h ↦
              notMem_leafSet_of_mem_branchVertexSet hb₂ (h ▸ hl2_bl.1)
            have hdl2_pos : 1 ≤ T.dist b₂ l₂ := hT.connected.pos_dist_of_ne hl2_neb2.symm
            have hdxl2 := twoBranch_dist_between_branchSubtrees hT hne hB hp hx_sub hl2_sub
            have hle_xl2 : T.dist u t + 1 ≤ T.dist u l₂ := by
              rw [hT.dist_eq_length_of_isPath hp] at hdxl2; omega
            rw [hg2_x]
            exact (Nat.cast_le.mpr hle_xl2).trans (dist_le_compEccent hT.connected)
          · by_cases hut : u = t
            · subst hut; rw [hg2_t]; exact bot_le
            · rw [hg2_other hux hut]; exact hf.1.1 u
        have hg2_bn : IsBnIndep T g₂ := by
          refine ⟨hg2_bc, fun u hu v hv huv z ⟨hzu, hzv⟩ ↦ ?_⟩
          have hu_f : u ∈ posSet f := by
            by_cases hux : u = x
            · exact hux ▸ hx_pos
            · have hut : u ≠ t := fun h ↦ by
                rw [mem_posSet_iff, h, hg2_t] at hu; omega
              rw [mem_posSet_iff, hg2_other hux hut] at hu; exact hu
          have hv_f : v ∈ posSet f := by
            by_cases hvx : v = x
            · exact hvx ▸ hx_pos
            · have hvt : v ≠ t := fun h ↦ by
                rw [mem_posSet_iff, h, hg2_t] at hv; omega
              rw [mem_posSet_iff, hg2_other hvx hvt] at hv; exact hv
          have hut_ne : u ≠ t := fun h ↦ by rw [mem_posSet_iff, h, hg2_t] at hu; omega
          have hvt_ne : v ≠ t := fun h ↦ by rw [mem_posSet_iff, h, hg2_t] at hv; omega
          have hx_step : ∀ {w : V}, w ∈ posSet f → w ≠ x → w ≠ t →
              z ∈ fNeighborhood T g₂ x → z ∈ fNeighborhood T f w →
              z ∈ fBoundary T g₂ x ∩ fBoundary T f w := by
            intro w hw hwx hwt hzx hzw
            have hw_gt : (∃ i', i < i' ∧ i' < p.length ∧ w = p.getVert i') ∨
                w ∈ branchSubtreeVerts T b₂ \ {b₂} := by
              rcases hpos_loc hw hwx with ⟨i', hi'j, hi'k, hwi'⟩ | hw2
              · have hi'_ne : i' ≠ i := fun h ↦ hwt (by rw [hwi', h])
                rcases hi_case with rfl | ⟨rfl, hj1_not⟩
                · exact Or.inl ⟨i', by omega, hi'k, hwi'⟩
                · have hi'_ne1 : i' ≠ j + 1 := fun h ↦ hj1_not (h ▸ hwi' ▸ hw)
                  exact Or.inl ⟨i', by omega, hi'k, hwi'⟩
              · exact Or.inr hw2
            have hdist_zx : T.dist x z ≤ T.dist x t + 1 := by
              have := (mem_fNeighborhood_iff_dist hT.connected).mp hzx; rwa [hg2_x] at this
            have hwt_lt : ∀ {m : ℕ}, m < i →
                T.dist w t < T.dist w (p.getVert m) := fun {m} hm ↦ by
              rcases hw_gt with ⟨i', hi', hi'k, hwi'⟩ | hw2
              · rw [hwi', twoBranch_dist_getVert_getVert_of_isPath hT hp hi'k.le hik.le,
                  twoBranch_dist_getVert_getVert_of_isPath hT hp hi'k.le (hm.le.trans hik.le)]
                omega
              · have hwt1 := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
                  (by rw [hB, Set.pair_comm]) hp.reverse hw2.1
                  (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support i)
                have hwt2 := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
                  (by rw [hB, Set.pair_comm]) hp.reverse hw2.1
                  (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support m)
                have hdb1 : T.dist b₂ t = p.length - i := by
                  rw [SimpleGraph.dist_comm]; exact IsTree.dist_getVert_end_of_isPath hT hp i
                have hdb2 : T.dist b₂ (p.getVert m) = p.length - m := by
                  rw [SimpleGraph.dist_comm]; exact IsTree.dist_getVert_end_of_isPath hT hp m
                rw [hwt1, hwt2, hdb1, hdb2]; omega
            rcases twoBranch_vertex_partition hT hne hB hp z with hz1 | hz2 | hzp
            · exfalso
              have hlt_wt : T.dist w t < T.dist w z := by
                rcases hw_gt with ⟨i', hi', hi'k, hwi'⟩ | hw2
                · have h1 := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hz1.1
                    (p.getVert_mem_support i')
                  have h2 : T.dist (p.getVert i') z = T.dist b₁ (p.getVert i') + T.dist b₁ z := by
                    rw [SimpleGraph.dist_comm (u := p.getVert i') (v := z), h1,
                      SimpleGraph.dist_comm (u := z) (v := b₁), add_comm]
                  rw [hwi', h2, IsTree.dist_getVert_of_isPath hT hp hi'k.le,
                    twoBranch_dist_getVert_getVert_of_isPath hT hp hi'k.le hik.le]
                  omega
                · have h1 := twoBranch_dist_between_branchSubtrees hT hne hB hp hz1.1 hw2.1
                  have h2 := twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
                    (by rw [hB, Set.pair_comm]) hp.reverse hw2.1
                    (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support i)
                  have hdb : T.dist b₂ t = p.length - i := by
                    rw [SimpleGraph.dist_comm]; exact IsTree.dist_getVert_end_of_isPath hT hp i
                  rw [SimpleGraph.dist_comm (u := z) (v := w), hT.dist_eq_length_of_isPath hp,
                    SimpleGraph.dist_comm (u := z) (v := b₁),
                    SimpleGraph.dist_comm (u := b₂) (v := w)] at h1
                  rw [h2, hdb]; omega
              have hdwz := (mem_fNeighborhood_iff_dist hT.connected).mp hzw
              have hbd := (hf.1.2 t hi_pos w hw hwt.symm ⟨mem_fNeighborhood_self T f t,
                (mem_fNeighborhood_iff_dist hT.connected).mpr (hlt_wt.trans_le hdwz).le⟩).1
              rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd; omega
            · exfalso
              have hdxz := twoBranch_dist_between_branchSubtrees hT hne hB hp hx_sub hz2.1
              have hz_neb2 : b₂ ≠ z := fun h ↦ hz2.2 h.symm
              have hdz_pos : 1 ≤ T.dist b₂ z := hT.connected.pos_dist_of_ne hz_neb2
              rw [hT.dist_eq_length_of_isPath hp] at hdxz
              omega
            · obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
              have hdxm : T.dist x z = T.dist x b₁ + m := by
                rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hzp,
                  ← hm_eq, IsTree.dist_getVert_of_isPath hT hp hm_le]
              have hm_le_i1 : m ≤ i + 1 := by omega
              rcases lt_or_eq_of_le hm_le_i1 with hm_le_i | rfl
              · exfalso
                by_cases hmi : m = i
                · have hzt : z = t := by rw [← hm_eq, hmi]
                  have hbd := (hf.1.2 t hi_pos w hw hwt.symm
                    ⟨mem_fNeighborhood_self T f t, hzt ▸ hzw⟩).1
                  rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd; omega
                · have hlt_wt := hwt_lt (by omega : m < i)
                  rw [hm_eq] at hlt_wt
                  have hdwz := (mem_fNeighborhood_iff_dist hT.connected).mp hzw
                  have hbd := (hf.1.2 t hi_pos w hw hwt.symm ⟨mem_fNeighborhood_self T f t,
                    (mem_fNeighborhood_iff_dist hT.connected).mpr (hlt_wt.trans_le hdwz).le⟩).1
                  rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd; omega
              · have htz1 : T.dist t z = 1 := by
                  rw [← hm_eq, twoBranch_dist_getVert_getVert_of_isPath hT hp hik.le hm_le]; omega
                have hbd := (hf.1.2 t hi_pos w hw hwt.symm
                  ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr (by rw [htz1, hft1]), hzw⟩).2
                exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr
                  (by rw [hg2_x, hdxm, hdxt, add_assoc]), hbd⟩
          by_cases hux : u = x
          · subst hux
            have hzv' : z ∈ fNeighborhood T f v := by
              rw [mem_fNeighborhood_iff_dist hT.connected, ← hg2_other huv.symm hvt_ne]
              exact (mem_fNeighborhood_iff_dist hT.connected).mp hzv
            have hres := hx_step hv_f huv.symm hvt_ne hzu hzv'
            exact ⟨hres.1, (mem_fBoundary_iff_dist hT.connected).mpr
              (by rw [hg2_other huv.symm hvt_ne]
                  exact (mem_fBoundary_iff_dist hT.connected).mp hres.2)⟩
          · by_cases hvx : v = x
            · subst hvx
              have hzu' : z ∈ fNeighborhood T f u := by
                rw [mem_fNeighborhood_iff_dist hT.connected, ← hg2_other hux hut_ne]
                exact (mem_fNeighborhood_iff_dist hT.connected).mp hzu
              have hres := hx_step hu_f hux hut_ne hzv hzu'
              exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr
                  (by rw [hg2_other hux hut_ne]
                      exact (mem_fBoundary_iff_dist hT.connected).mp hres.2),
                hres.1⟩
            · have hzu' : z ∈ fNeighborhood T f u := by
                rw [mem_fNeighborhood_iff_dist hT.connected, ← hg2_other hux hut_ne]
                exact (mem_fNeighborhood_iff_dist hT.connected).mp hzu
              have hzv' : z ∈ fNeighborhood T f v := by
                rw [mem_fNeighborhood_iff_dist hT.connected, ← hg2_other hvx hvt_ne]
                exact (mem_fNeighborhood_iff_dist hT.connected).mp hzv
              have hbd := hf.1.2 u hu_f v hv_f huv ⟨hzu', hzv'⟩
              exact ⟨(mem_fBoundary_iff_dist hT.connected).mpr
                  (by rw [hg2_other hux hut_ne]
                      exact (mem_fBoundary_iff_dist hT.connected).mp hbd.1),
                (mem_fBoundary_iff_dist hT.connected).mpr
                  (by rw [hg2_other hvx hvt_ne]
                      exact (mem_fBoundary_iff_dist hT.connected).mp hbd.2)⟩
        have hwt_lt : broadcastWeight f < broadcastWeight g₂ := by
          let S : Finset V := {x, t}
          rw [broadcastWeight_def, broadcastWeight_def, ← Finset.sum_sdiff (Finset.subset_univ S),
            ← Finset.sum_sdiff (Finset.subset_univ S)]
          have hrest : ∑ u ∈ Finset.univ \ S, g₂ u = ∑ u ∈ Finset.univ \ S, f u :=
            Finset.sum_congr rfl fun u hu ↦ by
              have hnot := (Finset.mem_sdiff.mp hu).2
              simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              exact hg2_other hnot.1 hnot.2
          have hS_f : ∑ u ∈ S, f u = f x + f t := Finset.sum_pair htx.symm
          have hS_g2 : ∑ u ∈ S, g₂ u = g₂ x + g₂ t := Finset.sum_pair htx.symm
          rw [hrest, hS_f, hS_g2, hg2_x, hg2_t]
          omega
        have hle := hg2_bn.broadcastWeight_le
        rw [hf.2] at hwt_lt; omega
      · have hl_sub2 : l ∈ branchSubtreeVerts T b₂ := by
          obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₂ l
          exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨l, hl2, q, hq, q.end_mem_support⟩)
        have hdl_j1 : T.dist l (p.getVert (j + 1)) = T.dist l b₂ + (p.length - (j + 1)) := by
          rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
            (by rw [hB, Set.pair_comm]) hp.reverse hl_sub2
            (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support (j + 1)),
            SimpleGraph.dist_comm (u := b₂), IsTree.dist_getVert_end_of_isPath hT hp (j + 1)]
        have hl_hears_dist : T.dist l (p.getVert (j + 1)) ≤ f l := by
          have := (hears_iff_dist_of_connected hT.connected).mp hl_hears |>.2
          rwa [SimpleGraph.dist_comm] at this
        have hl_ov : T.dist l b₂ < f l := by rw [hdl_j1] at hl_hears_dist; omega
        obtain ⟨j', hj3', hj'_le, hbd_l, hfl_eq, _, hov_sub2⟩ :=
          twoBranch_branch_overdom_dichotomy hT hne.symm (by rw [hB, Set.pair_comm])
            hp.reverse hf hcases hl2 hl_ov
        rw [Walk.length_reverse] at hj'_le
        have hj'_le_kj : j' ≤ p.length - j := by
          by_contra hgt_j
          have hlt_fl : T.dist l (p.getVert j) < f l := by
            rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
              (by rw [hB, Set.pair_comm]) hp.reverse hl_sub2
              (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support j),
              SimpleGraph.dist_comm (u := b₂), IsTree.dist_getVert_end_of_isPath hT hp j, hfl_eq]
            omega
          have hne_xl : x ≠ l := fun h ↦
            hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx (h ▸ hl2))
          have hbd := (hf.1.2 x hx_pos l hl_hears.1 hne_xl
            ⟨fBoundary_subset_fNeighborhood T f x (by rw [hbd_x]; exact Set.mem_singleton _),
             (mem_fNeighborhood_iff_dist hT.connected).mpr hlt_fl.le⟩).2
          rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
        have hl_not_gt : ∀ u ∈ posSet f, u = x ∨ u = l := fun u hu ↦ by
          by_contra hneither; push Not at hneither
          rcases hpos_loc hu hneither.1 with ⟨i, hij, hik, rfl⟩ | hu2
          · have hdist_lu : T.dist l (p.getVert i) = T.dist l b₂ + (p.length - i) := by
              rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne.symm
                (by rw [hB, Set.pair_comm]) hp.reverse hl_sub2
                (by rw [Walk.support_reverse, List.mem_reverse]; exact p.getVert_mem_support i),
                SimpleGraph.dist_comm (u := b₂), IsTree.dist_getVert_end_of_isPath hT hp i]
            have hle_j' : p.length - j - 1 ≤ j' := by rw [hdl_j1, hfl_eq] at hl_hears_dist; omega
            have hmem_l : p.getVert i ∈ fNeighborhood T f l :=
              (mem_fNeighborhood_iff_dist hT.connected).mpr (by rw [hdist_lu, hfl_eq]; omega)
            have hbd := (hf.1.2 l hl_hears.1 (p.getVert i) hu hneither.2.symm
              ⟨hmem_l, mem_fNeighborhood_self T f _⟩).2
            rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_self] at hbd
            rw [mem_posSet_iff] at hu; omega
          · have hlt_fu : T.dist l u < f l := hov_sub2 u hu2.1
            have hbd := (hf.1.2 l hl_hears.1 u hu hneither.2.symm
              ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hlt_fu.le,
               mem_fNeighborhood_self T f u⟩).1
            rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
        have hwt_f_le : broadcastWeight f ≤ T.dist x b₂ + T.dist b₂ l := by
          have hne_xl : x ≠ l := fun h ↦
            hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx (h ▸ hl2))
          rw [broadcastWeight_def, ← Finset.sum_sdiff (Finset.subset_univ ({x, l} : Finset V))]
          have hzero : ∑ u ∈ Finset.univ \ {x, l}, f u = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              have hnot := (Finset.mem_sdiff.mp hu).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              by_contra hpos
              exact (hl_not_gt u (mem_posSet_iff.mpr (Nat.pos_of_ne_zero hpos))).elim
                hnot.1 hnot.2
          rw [hzero, zero_add, Finset.sum_pair hne_xl, hfx_eq, hfl_eq, hdx_b2,
            SimpleGraph.dist_comm (u := b₂)]
          omega
        have hl2_card := twoBranch_two_le_card_branchLeavesFinset hT hne.symm
          (by rw [hB, Set.pair_comm])
        have hl_fin : l ∈ branchLeavesFinset T b₂ := mem_branchLeavesFinset.mpr hl2
        have her_pos : 0 < ((branchLeavesFinset T b₂).erase l).card := by
          have := Finset.card_erase_add_one hl_fin; omega
        obtain ⟨l', hl'⟩ := Finset.card_pos.mp her_pos
        obtain ⟨hl'_ne, hl'_mem⟩ := Finset.mem_erase.mp hl'
        have hl'_neb2 : l' ≠ b₂ := fun h ↦
          notMem_leafSet_of_mem_branchVertexSet hb₂ (h ▸ (mem_branchLeavesFinset.mp hl'_mem).1)
        have hdl'_pos : 1 ≤ T.dist b₂ l' := hT.connected.pos_dist_of_ne hl'_neb2.symm
        have hsum_ge : T.dist b₂ l + T.dist b₂ l' ≤ sumLeafVal T b₂ := by
          rw [sumLeafVal_def, ← Finset.sum_pair hl'_ne.symm]
          refine Finset.sum_le_sum_of_subset fun z hz ↦ ?_
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hl_fin
          · exact (Finset.mem_singleton.mp hz) ▸ hl'_mem
        have hg3_bn := isBnIndep_twoBranchGainBroadcast hT hne hB hx
        have hg3_wt := broadcastWeight_twoBranchGainBroadcast hne hB hx
        have hle := hg3_bn.broadcastWeight_le
        rw [hg3_wt, ← hf.2] at hle
        omega
  subst hjk
  rw [Walk.getVert_length] at hbd_x
  exact ⟨hbd_x, hfx_eq.trans hdx_b2.symm⟩

/-- In a minimal `α_bn(T)`-broadcast `f` satisfying the branch-overdomination boundary dichotomy
whose values exceeding `1` are supported on leaves, any overdominating leaf `x ∈ L(b₁)` realizes
the maximum leaf distance from `b₁`: `T.dist x b₁ = maxLeafVal T b₁`. -/
theorem twoBranch_claim_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet)
    (hcases : ∀ l ∈ T.leafSet,
      let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
      X.Nonempty →
        (∀ v ∈ fBoundary T f l, v ∉ T.leafSet ∧ v ∉ extDegTwoSet T) ∧
        ((∃ w ∈ X, f l = T.dist l w + 1 ∧
            ((branchLeaves T w = {l} ∧ X = {w}) ∨
             (branchLeaves T w = ∅ ∧ ∀ w' ∈ X, w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
          ((∀ w ∈ X, T.dist l w + 3 ≤ f l) ∧ (fBoundary T f l).ncard = 1)))
    {x : V} (hx : x ∈ branchLeaves T b₁) (hov : T.dist x b₁ < f x) :
    T.dist x b₁ = maxLeafVal T b₁ := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have h2_1 := twoBranch_two_le_card_branchLeavesFinset hT hne hB
  have h2_2 : 2 ≤ (branchLeaves T b₂).ncard := by
    rw [← card_branchLeavesFinset_eq_ncard]
    exact twoBranch_two_le_card_branchLeavesFinset hT hne.symm (by rw [hB, Set.pair_comm])
  have hfb2 : f b₂ = 0 := twoBranch_alpha_branchVertex_zero hT hb₂ h2_2 hf hgt
  obtain ⟨hbd_x, hfx_eq⟩ := twoBranch_claim_one hT hne hB hp hf hgt hcases hx hov
  obtain ⟨_, _, _, _, _, _, hov_sub⟩ :=
    twoBranch_branch_overdom_dichotomy hT hne hB hp hf hcases hx hov
  have hx_sub : x ∈ branchSubtreeVerts T b₁ := by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ x
    exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x, hx, q, hq, q.end_mem_support⟩)
  have hx_pos : x ∈ posSet f := mem_posSet_iff.mpr (by
    have := hT.connected.pos_dist_of_ne hne; rw [hfx_eq]; omega)
  have hsum1 : ∑ v ∈ branchSubtreeFinset T b₁, f v = f x := by
    have hx_mem : x ∈ branchSubtreeFinset T b₁ := mem_branchSubtreeFinset.mpr hx_sub
    rw [← Finset.add_sum_erase _ f hx_mem]
    have hrest : ∑ v ∈ (branchSubtreeFinset T b₁).erase x, f v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        obtain ⟨hvx, hv_sub⟩ := Finset.mem_erase.mp hv
        by_contra hpos
        have hlt := hov_sub v (mem_branchSubtreeFinset.mp hv_sub)
        have hbd := (hf.1.2 x hx_pos v (mem_posSet_iff.mpr (Nat.pos_of_ne_zero hpos)) hvx.symm
          ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hlt.le, mem_fNeighborhood_self T f v⟩).1
        rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
    rw [hrest, add_zero]
  have hsum_int : ∑ u ∈ intDegTwoFinset T, f u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have hu_int := mem_intDegTwoFinset.mp hu
      rw [twoBranch_intDegTwoSet_eq hT hne hB hp] at hu_int
      by_contra hpos
      have hu_pos : u ∈ posSet f := mem_posSet_iff.mpr (Nat.pos_of_ne_zero hpos)
      have hux : u ≠ x := fun h ↦ by
        have hle := twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp hu_int.1
          hu_int.2.1
        exact hle (h ▸ hx_sub)
      have hdxu : T.dist x u < f x := by
        obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_int.1
        have hm_lt : m < p.length := lt_of_le_of_ne hm_le fun h ↦ hu_int.2.2 (by
          rw [← hm_eq, h, Walk.getVert_length])
        rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hu_int.1,
          ← hm_eq, IsTree.dist_getVert_of_isPath hT hp hm_lt.le, hfx_eq,
          twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
            p.end_mem_support, hT.dist_eq_length_of_isPath hp]
        omega
      have hbd := (hf.1.2 x hx_pos u hu_pos hux.symm
        ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hdxu.le, mem_fNeighborhood_self T f u⟩).1
      rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
  have hle2 : ∀ l ∈ branchLeaves T b₂, f l ≤ T.dist b₂ l := fun l hl ↦ by
    by_contra hgt_l; push Not at hgt_l
    have hbd_b2 : b₂ ∈ fBoundary T f x := by rw [hbd_x]; exact Set.mem_singleton b₂
    have hl_pos : l ∈ posSet f := mem_posSet_iff.mpr (by omega)
    have hxl : x ≠ l := fun h ↦
      hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx (h ▸ hl))
    have hbd := (hf.1.2 x hx_pos l hl_pos hxl
      ⟨fBoundary_subset_fNeighborhood T f x hbd_b2,
       (mem_fNeighborhood_iff_dist hT.connected).mpr
         (by rw [SimpleGraph.dist_comm]; exact hgt_l.le)⟩).2
    rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_comm] at hbd; omega
  have hsum2 := twoBranch_sum_branchSubtree_le hT hb₂ hf.1 hfb2 hgt hle2
  have hwt := twoBranch_broadcastWeight_partition hT hne hB hp f
  rw [hsum1, hsum_int, add_zero, hfx_eq, hf.2] at hwt
  obtain ⟨x', hx', hxmax⟩ :=
    exists_mem_dist_eq_maxLeafVal (T := T) (b := b₁) (Finset.card_pos.mp (by omega))
  have hx'_bl : x' ∈ branchLeaves T b₁ := mem_branchLeavesFinset.mp hx'
  have hg4_bn := isBnIndep_twoBranchGainBroadcast hT hne hB hx'_bl
  have hg4_wt := broadcastWeight_twoBranchGainBroadcast hne hB hx'_bl
  have hx'_sub : x' ∈ branchSubtreeVerts T b₁ := by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ x'
    exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x', hx'_bl, q, hq, q.end_mem_support⟩)
  have hdx'b2 : T.dist x' b₂ = T.dist x' b₁ + T.dist b₁ b₂ :=
    twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx'_sub p.end_mem_support
  have hdxb2 : T.dist x b₂ = T.dist x b₁ + T.dist b₁ b₂ :=
    twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub p.end_mem_support
  have hle_wt := hg4_bn.broadcastWeight_le
  rw [hg4_wt, hdx'b2, SimpleGraph.dist_comm (u := x') (v := b₁), hxmax] at hle_wt
  have hle_max : T.dist x b₁ ≤ maxLeafVal T b₁ := by
    rw [SimpleGraph.dist_comm, maxLeafVal_def]
    exact Finset.le_sup (f := fun l ↦ T.dist b₁ l) (mem_branchLeavesFinset.mpr hx)
  omega

/-- If some vertex on the internal degree-`2` path hears a leaf `x ∈ L(b₁)` under a minimal
`α_bn(T)`-broadcast `f`, then `bnIndepBroadcastNum T ≤ Fintype.card V - 1 - lossVal T b₁`. -/
private lemma twoBranch_case_leaf_hears_int [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : V} (hne : b₁ ≠ b₂) (hB : T.branchVertexSet = {b₁, b₂}) {p : T.Walk b₁ b₂}
    (hp : p.IsPath) {f : V → ℕ} (hf : IsAlphaBnBroadcast T f) (hgt : gtOneSet f ⊆ T.leafSet)
    (hcases : ∀ l ∈ T.leafSet,
      let X := {w ∈ T.branchVertexSet | Overdominates T f l w}
      X.Nonempty →
        (∀ v ∈ fBoundary T f l, v ∉ T.leafSet ∧ v ∉ extDegTwoSet T) ∧
        ((∃ w ∈ X, f l = T.dist l w + 1 ∧
            ((branchLeaves T w = {l} ∧ X = {w}) ∨
             (branchLeaves T w = ∅ ∧ ∀ w' ∈ X, w' ≠ w → T.dist l w' + 3 ≤ f l))) ∨
          ((∀ w ∈ X, T.dist l w + 3 ≤ f l) ∧ (fBoundary T f l).ncard = 1)))
    {x u : V} (hx : x ∈ branchLeaves T b₁) (hu : u ∈ intDegTwoSet T) (hux : Hears T f u x) :
    bnIndepBroadcastNum T ≤ Fintype.card V - 1 - lossVal T b₁ := by
  classical
  have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
  have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
  have h2_2 : 2 ≤ (branchLeaves T b₂).ncard := by
    rw [← card_branchLeavesFinset_eq_ncard]
    exact twoBranch_two_le_card_branchLeavesFinset hT hne.symm (by rw [hB, Set.pair_comm])
  have hfb2 : f b₂ = 0 := twoBranch_alpha_branchVertex_zero hT hb₂ h2_2 hf hgt
  have hu_int := hu
  rw [twoBranch_intDegTwoSet_eq hT hne hB hp] at hu_int
  have hx_sub : x ∈ branchSubtreeVerts T b₁ := by
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath b₁ x
    exact mem_branchSubtreeVerts_iff.mpr (Or.inr ⟨x, hx, q, hq, q.end_mem_support⟩)
  have hdxu : T.dist x u = T.dist x b₁ + T.dist b₁ u :=
    twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hu_int.1
  have hdbu_pos : 1 ≤ T.dist b₁ u := hT.connected.pos_dist_of_ne hu_int.2.1.symm
  have hov : T.dist x b₁ < f x := by
    have := (hears_iff_dist_of_connected hT.connected).mp hux |>.2
    rw [SimpleGraph.dist_comm, hdxu] at this; omega
  obtain ⟨hbd_x, hfx_eq⟩ := twoBranch_claim_one hT hne hB hp hf hgt hcases hx hov
  have hmax_x := twoBranch_claim_two hT hne hB hp hf hgt hcases hx hov
  obtain ⟨_, _, _, _, _, _, hov_sub⟩ :=
    twoBranch_branch_overdom_dichotomy hT hne hB hp hf hcases hx hov
  have hx_pos : x ∈ posSet f := mem_posSet_iff.mpr (by omega)
  have hsum1 : ∑ v ∈ branchSubtreeFinset T b₁, f v = f x := by
    have hx_mem : x ∈ branchSubtreeFinset T b₁ := mem_branchSubtreeFinset.mpr hx_sub
    rw [← Finset.add_sum_erase _ f hx_mem]
    have hrest : ∑ v ∈ (branchSubtreeFinset T b₁).erase x, f v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        obtain ⟨hvx, hv_sub⟩ := Finset.mem_erase.mp hv
        by_contra hpos
        have hlt := hov_sub v (mem_branchSubtreeFinset.mp hv_sub)
        have hbd := (hf.1.2 x hx_pos v (mem_posSet_iff.mpr (Nat.pos_of_ne_zero hpos)) hvx.symm
          ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hlt.le, mem_fNeighborhood_self T f v⟩).1
        rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
    rw [hrest, add_zero]
  have hsum_int : ∑ v ∈ intDegTwoFinset T, f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      have hv_int := mem_intDegTwoFinset.mp hv
      rw [twoBranch_intDegTwoSet_eq hT hne hB hp] at hv_int
      by_contra hpos
      have hv_pos : v ∈ posSet f := mem_posSet_iff.mpr (Nat.pos_of_ne_zero hpos)
      have hvx : v ≠ x := fun h ↦
        twoBranch_notMem_branchSubtreeVerts_of_mem_support hT hne hB hp hv_int.1 hv_int.2.1
          (h ▸ hx_sub)
      have hdxv : T.dist x v < f x := by
        obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_int.1
        have hm_lt : m < p.length := lt_of_le_of_ne hm_le fun h ↦ hv_int.2.2 (by
          rw [← hm_eq, h, Walk.getVert_length])
        rw [twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub hv_int.1,
          ← hm_eq, IsTree.dist_getVert_of_isPath hT hp hm_lt.le, hfx_eq,
          twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub
            p.end_mem_support, hT.dist_eq_length_of_isPath hp]
        omega
      have hbd := (hf.1.2 x hx_pos v hv_pos hvx.symm
        ⟨(mem_fNeighborhood_iff_dist hT.connected).mpr hdxv.le, mem_fNeighborhood_self T f v⟩).1
      rw [mem_fBoundary_iff_dist hT.connected] at hbd; omega
  have hle2 : ∀ l ∈ branchLeaves T b₂, f l ≤ T.dist b₂ l := fun l hl ↦ by
    by_contra hgt_l; push Not at hgt_l
    have hbd_b2 : b₂ ∈ fBoundary T f x := by rw [hbd_x]; exact Set.mem_singleton b₂
    have hl_pos : l ∈ posSet f := mem_posSet_iff.mpr (by omega)
    have hxl : x ≠ l := fun h ↦
      hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hx (h ▸ hl))
    have hbd := (hf.1.2 x hx_pos l hl_pos hxl
      ⟨fBoundary_subset_fNeighborhood T f x hbd_b2,
       (mem_fNeighborhood_iff_dist hT.connected).mpr
         (by rw [SimpleGraph.dist_comm]; exact hgt_l.le)⟩).2
    rw [mem_fBoundary_iff_dist hT.connected, SimpleGraph.dist_comm] at hbd; omega
  have hsum2 := twoBranch_sum_branchSubtree_le hT hb₂ hf.1 hfb2 hgt hle2
  have hwt := twoBranch_broadcastWeight_partition hT hne hB hp f
  have hdx_b2 : T.dist x b₂ = T.dist x b₁ + T.dist b₁ b₂ :=
    twoBranch_dist_of_mem_branchSubtreeVerts_mem_support hT hne hB hp hx_sub p.end_mem_support
  have hcard := twoBranch_card_eq_sumLeafVal_add hT hne hB
  have hloss := maxLeafVal_add_lossVal_eq_sumLeafVal T b₁
  rw [hsum1, hsum_int, add_zero, hfx_eq, hdx_b2, hmax_x, hf.2] at hwt
  omega

end TwoBranchClaims

/-! ### 4. Main Theorems (Theorem 2.6 and Corollary 5.3) -/

section MainTwoBranch

variable {V : Type*}

/-- Exact boundary independence broadcast number formula for any finite tree `T` of order `n`
whose branch vertex set is a pair `{b₁, b₂}`:
`α_bn(T) = n - 1 - min ((dist_T(b₁, b₂) + 1) / 2) (min (lossVal T b₁) (lossVal T b₂))`. -/
theorem IsTree.bnIndepBroadcastNum_eq_of_branchVertexSet_eq_pair [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V} (hB : T.branchVertexSet = {b₁, b₂}) :
    bnIndepBroadcastNum T =
      Fintype.card V - 1 - min ((T.dist b₁ b₂ + 1) / 2) (min (lossVal T b₁) (lossVal T b₂)) := by
  classical
  by_cases heq : b₁ = b₂
  · subst heq
    have hstar : T.IsStarlike := ⟨hT, fun x hx y hy ↦ by
      rw [hB] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hx hy
      exact hx.trans hy.symm⟩
    rw [IsStarlike.bnIndepBroadcastNum_eq_card_sub_one hstar, SimpleGraph.dist_self]
    simp
  have hlb := twoBranch_lower_bound hT heq hB
  have hub : bnIndepBroadcastNum T ≤ Fintype.card V - 1 -
      min ((T.dist b₁ b₂ + 1) / 2) (min (lossVal T b₁) (lossVal T b₂)) := by
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath b₁ b₂
    have hplen : p.length = T.dist b₁ b₂ := (hT.dist_eq_length_of_isPath hp).symm
    have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne heq)
    by_cases hk1 : p.length = 1
    · have hint_empty : intDegTwoSet T = ∅ := by
        rw [twoBranch_intDegTwoSet_eq hT heq hB hp, Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxp, hx1, hx2⟩
        obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · exact hx1 (by rw [← hm_eq, Walk.getVert_zero])
        · exact hx2 (by rw [← hm_eq, ← hk1, Walk.getVert_length])
      have hb2 := twoBranch_branchNum_eq_two heq hB
      have hsm := IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2
      have hrho : rhoNum T = 0 := IsTree.rhoNum_eq_zero_of_branchNum_eq_two hT hb2
      have hbn := IsTree.bnIndepBroadcastNum_eq_of_intDegTwoSet_eq_empty hT
        (by omega : 1 ≤ branchNum T) hint_empty (Or.inl hsm)
      have hloss1 := twoBranch_one_le_lossVal hT heq hB
      have hloss2 := twoBranch_one_le_lossVal hT (Ne.symm heq) (by rw [hB, Set.pair_comm])
      rw [hbn, hb2, hrho, add_zero]
      have hdist1 : T.dist b₁ b₂ = 1 := by omega
      have hmin1 : min ((T.dist b₁ b₂ + 1) / 2) (min (lossVal T b₁) (lossVal T b₂)) = 1 := by
        rw [hdist1]; omega
      rw [hmin1]
      omega
    · have hk2 : 2 ≤ p.length := by omega
      have hb2 := twoBranch_branchNum_eq_two heq hB
      obtain ⟨f, hf, hgt, _, hcases⟩ := IsTree.exists_isAlphaBnBroadcast_branch_cases hT (by omega)
      have hb₁ : b₁ ∈ T.branchVertexSet := hB ▸ Set.mem_insert b₁ {b₂}
      have hb₂ : b₂ ∈ T.branchVertexSet := hB ▸ Set.mem_insert_of_mem b₁ (Set.mem_singleton b₂)
      have h2_1 : 2 ≤ (branchLeaves T b₁).ncard := by
        rw [← card_branchLeavesFinset_eq_ncard]
        exact twoBranch_two_le_card_branchLeavesFinset hT heq hB
      have h2_2 : 2 ≤ (branchLeaves T b₂).ncard := by
        rw [← card_branchLeavesFinset_eq_ncard]
        exact twoBranch_two_le_card_branchLeavesFinset hT (Ne.symm heq) (by rw [hB, Set.pair_comm])
      have hfb1 : f b₁ = 0 := twoBranch_alpha_branchVertex_zero hT hb₁ h2_1 hf hgt
      have hfb2 : f b₂ = 0 := twoBranch_alpha_branchVertex_zero hT hb₂ h2_2 hf hgt
      by_cases hhears : ∃ u ∈ intDegTwoSet T, ∃ l ∈ T.leafSet, Hears T f u l
      · obtain ⟨u, hu, l, hl, hul⟩ := hhears
        obtain ⟨b, hb, hbl⟩ := IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT ⟨b₁, hb₁⟩ hl
        rw [hB] at hb
        rcases hb with rfl | rfl
        · have hle := twoBranch_case_leaf_hears_int hT heq hB hp hf hgt hcases hbl hu hul
          omega
        · have hle := twoBranch_case_leaf_hears_int hT (Ne.symm heq)
            (by rw [hB, Set.pair_comm]) hp.reverse hf hgt hcases hbl hu hul
          omega
      · push Not at hhears
        have hle := twoBranch_case_one hT heq hB hp hk2 hf hgt hfb1 hfb2 hhears
        omega
  omega

/-- Strict separation between the general tree lower and upper bounds for finite two-branch trees
satisfying `2 ≤ lossVal T b₁ ≤ lossVal T b₂ < (T.dist b₁ b₂ + 1) / 2`:
`n - b(T) - |W_int(T)| + α(Int(T)) < α_bn(T) < n - b(T) - ρ(T)`. -/
theorem IsTree.strict_between_of_branchVertexSet_eq_pair [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V} (hB : T.branchVertexSet = {b₁, b₂})
    (h2 : 2 ≤ lossVal T b₁) (hle : lossVal T b₁ ≤ lossVal T b₂)
    (hlt : lossVal T b₂ < (T.dist b₁ b₂ + 1) / 2) :
    Fintype.card V - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum <
        bnIndepBroadcastNum T ∧
      bnIndepBroadcastNum T < Fintype.card V - branchNum T - rhoNum T := by
  have hne : b₁ ≠ b₂ := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hlt; omega
  have hb2 := twoBranch_branchNum_eq_two hne hB
  have hcard_int := twoBranch_card_intDegTwoFinset hT hne hB
  have hind := twoBranch_indepNum_interiorGraph hT hne hB
  have hrho : rhoNum T = 0 := IsTree.rhoNum_eq_zero_of_branchNum_eq_two hT hb2
  have hcard := twoBranch_card_eq_sumLeafVal_add hT hne hB
  have hbn := IsTree.bnIndepBroadcastNum_eq_of_branchVertexSet_eq_pair hT hB
  have hdist_pos : 1 ≤ T.dist b₁ b₂ := hT.connected.pos_dist_of_ne hne
  have hle_n := IsTree.branchNum_add_card_intDegTwoFinset_le_card hT (by omega : 1 ≤ branchNum T)
  rw [hb2, hcard_int] at hle_n
  omega

/-- Strict upper-bound companion for finite two-branch trees satisfying
`2 ≤ lossVal T b₁ ≤ lossVal T b₂ < (T.dist b₁ b₂ + 1) / 2`:
`α_bn(T) < n - b(T) + ρ(T)` and `α_bn(T) < n - b(T) + α(T[R(T)])`. -/
theorem IsTree.strict_between_question1_of_branchVertexSet_eq_pair [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V} (hB : T.branchVertexSet = {b₁, b₂})
    (h2 : 2 ≤ lossVal T b₁) (hle : lossVal T b₁ ≤ lossVal T b₂)
    (hlt : lossVal T b₂ < (T.dist b₁ b₂ + 1) / 2) :
    bnIndepBroadcastNum T < Fintype.card V - branchNum T + rhoNum T ∧
      bnIndepBroadcastNum T <
        Fintype.card V - branchNum T + (T.induce (smallLeafBranchSet T)).indepNum := by
  have hne : b₁ ≠ b₂ := by
    intro h; subst h; rw [SimpleGraph.dist_self] at hlt; omega
  have hb2 := twoBranch_branchNum_eq_two hne hB
  have hrho : rhoNum T = 0 := IsTree.rhoNum_eq_zero_of_branchNum_eq_two hT hb2
  have hsm := IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2
  have hind0 : (T.induce (smallLeafBranchSet T)).indepNum = 0 := by
    obtain ⟨s, hs⟩ := (T.induce (smallLeafBranchSet T)).exists_isNIndepSet_indepNum
    have hempty : IsEmpty ↥(smallLeafBranchSet T) :=
      ⟨fun ⟨_, hv⟩ ↦ by rw [hsm] at hv; exact hv⟩
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ hempty.false x
    simpa [hs0] using hs.card_eq.symm
  have hlt_sub := (IsTree.strict_between_of_branchVertexSet_eq_pair hT hB h2 hle hlt).2
  rw [hrho] at hlt_sub ⊢
  rw [hind0]
  exact ⟨hlt_sub, by simpa using hlt_sub⟩

end MainTwoBranch

/-! ### 5. Concrete 14-Vertex Witness (Figure 5) -/

section Witness

/-- Boolean adjacency predicate for the `14`-vertex two-branch witness `figFourTree`. -/
def figFourAdj (u v : Fin 14) : Bool :=
  (u == 0 && (v == 1 || v == 6 || v == 8)) || (v == 0 && (u == 1 || u == 6 || u == 8)) ||
  (u == 1 && v == 2) || (v == 1 && u == 2) || (u == 2 && v == 3) || (v == 2 && u == 3) ||
  (u == 3 && v == 4) || (v == 3 && u == 4) || (u == 4 && v == 5) || (v == 4 && u == 5) ||
  (u == 5 && (v == 10 || v == 12)) || (v == 5 && (u == 10 || u == 12)) ||
  (u == 6 && v == 7) || (v == 6 && u == 7) || (u == 8 && v == 9) || (v == 8 && u == 9) ||
  (u == 10 && v == 11) || (v == 10 && u == 11) || (u == 12 && v == 13) || (v == 12 && u == 13)

lemma figFourAdj_def (u v : Fin 14) : figFourAdj u v =
    ((u == 0 && (v == 1 || v == 6 || v == 8)) || (v == 0 && (u == 1 || u == 6 || u == 8)) ||
    (u == 1 && v == 2) || (v == 1 && u == 2) || (u == 2 && v == 3) || (v == 2 && u == 3) ||
    (u == 3 && v == 4) || (v == 3 && u == 4) || (u == 4 && v == 5) || (v == 4 && u == 5) ||
    (u == 5 && (v == 10 || v == 12)) || (v == 5 && (u == 10 || u == 12)) ||
    (u == 6 && v == 7) || (v == 6 && u == 7) || (u == 8 && v == 9) || (v == 8 && u == 9) ||
    (u == 10 && v == 11) || (v == 10 && u == 11) || (u == 12 && v == 13) ||
    (v == 12 && u == 13)) := rfl

/-- Explicit `14`-vertex two-branch tree with branch spine `0 - 1 - 2 - 3 - 4 - 5`,
two length-`2` endpaths `0 - 6 - 7` and `0 - 8 - 9` at `0`, and two length-`2` endpaths
`5 - 10 - 11` and `5 - 12 - 13` at `5`. -/
def figFourTree : SimpleGraph (Fin 14) where
  Adj u v := figFourAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp, grind =] lemma figFourTree_adj (u v : Fin 14) :
    figFourTree.Adj u v ↔ figFourAdj u v = true := Iff.rfl

/-- Adjacency in `figFourTree` is decidable. -/
instance instDecidableRelFigFourTreeAdj : DecidableRel figFourTree.Adj := fun u v ↦
  inferInstanceAs <| Decidable (figFourAdj u v = true)

private lemma isTree_figFourTree : figFourTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have adjR : ∀ a b : Fin 14, figFourTree.Adj a b → figFourTree.Reachable a b :=
      fun _ _ h ↦ Adj.reachable h
    have h01 := adjR 0 1 (by decide)
    have h02 := h01.trans (adjR 1 2 (by decide))
    have h03 := h02.trans (adjR 2 3 (by decide))
    have h04 := h03.trans (adjR 3 4 (by decide))
    have h05 := h04.trans (adjR 4 5 (by decide))
    have h0 : ∀ w : Fin 14, figFourTree.Reachable 0 w
      | 0 => .refl 0
      | 1 => h01
      | 2 => h02
      | 3 => h03
      | 4 => h04
      | 5 => h05
      | 6 => adjR 0 6 (by decide)
      | 7 => (adjR 0 6 (by decide)).trans (adjR 6 7 (by decide))
      | 8 => adjR 0 8 (by decide)
      | 9 => (adjR 0 8 (by decide)).trans (adjR 8 9 (by decide))
      | 10 => h05.trans (adjR 5 10 (by decide))
      | 11 => (h05.trans (adjR 5 10 (by decide))).trans (adjR 10 11 (by decide))
      | 12 => h05.trans (adjR 5 12 (by decide))
      | 13 => (h05.trans (adjR 5 12 (by decide))).trans (adjR 12 13 (by decide))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : figFourTree.edgeFinset.card = 13 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]
    rfl

/-- Concrete `14`-vertex two-branch witness verifying `b(T) = 2`, `R(T) = ∅`, `|W_int(T)| = 4`,
`α(Int(T)) = 2`, `lossVal T 0 = lossVal T 5 = 2`, `dist_T(0, 5) = 5`, and
`10 < α_bn(T) = 11 < 12`. -/
theorem exists_fig4_twoBranch_witness :
    let T := figFourTree
    T.IsTree ∧ T.branchVertexSet = {0, 5} ∧ branchNum T = 2 ∧ smallLeafBranchSet T = ∅ ∧
      rhoNum T = 0 ∧ (intDegTwoFinset T).card = 4 ∧ (interiorGraph T).indepNum = 2 ∧
      lossVal T 0 = 2 ∧ lossVal T 5 = 2 ∧ T.dist 0 5 = 5 ∧
      Fintype.card (Fin 14) - branchNum T - (intDegTwoFinset T).card + (interiorGraph T).indepNum =
        10 ∧
      bnIndepBroadcastNum T = 11 ∧ Fintype.card (Fin 14) - branchNum T - rhoNum T = 12 := by
  let T := figFourTree
  have hT : T.IsTree := isTree_figFourTree
  have hbr_iff : ∀ v : Fin 14, v ∈ T.branchVertexSet ↔ v = 0 ∨ v = 5 := fun v ↦ by
    rw [T.mem_branchVertexSet_iff, isBranchVertex_iff_three_le_degree]
    revert v; decide
  have hbr_set : T.branchVertexSet = {0, 5} := by ext v; simp [hbr_iff]
  have hne : (0 : Fin 14) ≠ 5 := by decide
  have hb2 : branchNum T = 2 := twoBranch_branchNum_eq_two hne hbr_set
  have hsm : smallLeafBranchSet T = ∅ :=
    IsTree.smallLeafBranchSet_eq_empty_of_branchNum_eq_two hT hb2
  have hrho : rhoNum T = 0 := IsTree.rhoNum_eq_zero_of_branchNum_eq_two hT hb2
  have hleaf_iff : ∀ v : Fin 14, T.IsLeaf v ↔ v = 7 ∨ v = 9 ∨ v = 11 ∨ v = 13 := fun v ↦ by
    rw [isLeaf_iff_degree_eq_one]; revert v; decide
  have hdeg2 : ∀ v : Fin 14, T.degree v = 2 ↔
      v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12 := fun v ↦ by
    revert v; decide
  have mk_len2 : ∀ {b m l : Fin 14}, T.Adj b m → T.Adj m l → b ≠ l → T.degree m = 2 →
      T.IsLeaf l → l ∈ branchLeaves T b ∧ T.dist b l = 2 := by
    intro b m l hbm hml hbl hdm hl
    let p : T.Walk b l := Walk.cons hbm (Walk.cons hml Walk.nil)
    have hp : p.IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hml])) ?_
      simp [T.ne_of_adj hbm, hbl]
    have hend : IsEndpath T p := by
      refine isEndpath_iff.mpr ⟨hp, hl, fun x hx hxb hxl ↦ ?_⟩
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hxb
      · exact (mem_degTwoSet_iff_degree_eq_two T x).mpr hdm
      · exact absurd rfl hxl
    refine ⟨mem_branchLeaves_iff.mpr ⟨T.mem_leafSet_iff.mpr hl, p, hend⟩, ?_⟩
    rw [hT.dist_eq_length_of_isPath hp]; rfl
  obtain ⟨hl7, hd7⟩ := mk_len2 (by decide : T.Adj 0 6) (by decide : T.Adj 6 7) (by decide)
    ((hdeg2 6).mpr (by decide)) ((hleaf_iff 7).mpr (by decide))
  obtain ⟨hl9, hd9⟩ := mk_len2 (by decide : T.Adj 0 8) (by decide : T.Adj 8 9) (by decide)
    ((hdeg2 8).mpr (by decide)) ((hleaf_iff 9).mpr (by decide))
  obtain ⟨hl11, hd11⟩ := mk_len2 (by decide : T.Adj 5 10) (by decide : T.Adj 10 11) (by decide)
    ((hdeg2 10).mpr (by decide)) ((hleaf_iff 11).mpr (by decide))
  obtain ⟨hl13, hd13⟩ := mk_len2 (by decide : T.Adj 5 12) (by decide : T.Adj 12 13) (by decide)
    ((hdeg2 12).mpr (by decide)) ((hleaf_iff 13).mpr (by decide))
  have hb0 : (0 : Fin 14) ∈ T.branchVertexSet := hbr_set ▸ Set.mem_insert 0 {5}
  have hb5 : (5 : Fin 14) ∈ T.branchVertexSet := hbr_set ▸ Set.mem_insert_of_mem 0 rfl
  have hbl0 : branchLeavesFinset T 0 = {7, 9} := by
    ext l; rw [mem_branchLeavesFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hl ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hl7) (fun h ↦ h ▸ hl9)⟩
    rcases (hleaf_iff l).mp (T.mem_leafSet_iff.mp hl.1) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hne (unique_branchVertex_of_mem_branchLeaves hb0 hb5 hl hl11))
    · exact False.elim (hne (unique_branchVertex_of_mem_branchLeaves hb0 hb5 hl hl13))
  have hbl5 : branchLeavesFinset T 5 = {11, 13} := by
    ext l; rw [mem_branchLeavesFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hl ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hl11) (fun h ↦ h ▸ hl13)⟩
    rcases (hleaf_iff l).mp (T.mem_leafSet_iff.mp hl.1) with rfl | rfl | rfl | rfl
    · exact False.elim (hne.symm (unique_branchVertex_of_mem_branchLeaves hb5 hb0 hl hl7))
    · exact False.elim (hne.symm (unique_branchVertex_of_mem_branchLeaves hb5 hb0 hl hl9))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hloss0 : lossVal T 0 = 2 := by
    have hsum : sumLeafVal T 0 = 4 := by
      rw [sumLeafVal_def, hbl0, Finset.sum_pair (by decide : (7 : Fin 14) ≠ 9), hd7, hd9]
    have hmax : maxLeafVal T 0 = 2 := by
      rw [maxLeafVal_def, hbl0]
      simp [Finset.sup_insert, Finset.sup_singleton, hd7, hd9]
    rw [lossVal_def, hsum, hmax]
  have hloss5 : lossVal T 5 = 2 := by
    have hsum : sumLeafVal T 5 = 4 := by
      rw [sumLeafVal_def, hbl5, Finset.sum_pair (by decide : (11 : Fin 14) ≠ 13), hd11, hd13]
    have hmax : maxLeafVal T 5 = 2 := by
      rw [maxLeafVal_def, hbl5]
      simp [Finset.sup_insert, Finset.sup_singleton, hd11, hd13]
    rw [lossVal_def, hsum, hmax]
  have hdist05 : T.dist 0 5 = 5 := by
    let p : T.Walk (0 : Fin 14) 5 :=
      Walk.cons (by decide : T.Adj 0 1) (Walk.cons (by decide : T.Adj 1 2)
        (Walk.cons (by decide : T.Adj 2 3) (Walk.cons (by decide : T.Adj 3 4)
          (Walk.cons (by decide : T.Adj 4 5) Walk.nil))))
    have hp : p.IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons
        (Walk.IsPath.cons Walk.IsPath.nil (by decide)) (by simp)) (by simp)) (by simp))
        (by simp)
    rw [hT.dist_eq_length_of_isPath hp]; rfl
  have hcard_int := twoBranch_card_intDegTwoFinset hT hne hbr_set
  have hind := twoBranch_indepNum_interiorGraph hT hne hbr_set
  have hbn := IsTree.bnIndepBroadcastNum_eq_of_branchVertexSet_eq_pair hT hbr_set
  rw [hdist05] at hcard_int hind hbn
  rw [hloss0, hloss5] at hbn
  exact ⟨hT, hbr_set, hb2, hsm, hrho, hcard_int, hind, hloss0, hloss5, hdist05,
    by rw [Fintype.card_fin, hb2, hcard_int, hind],
    by rw [Fintype.card_fin] at hbn; exact hbn,
    by rw [Fintype.card_fin, hb2, hrho]⟩

end Witness

end Papers.arxiv_2105_02312
