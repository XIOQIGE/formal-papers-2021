module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.DispensableSeq
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Lemma for Random Regular Graphs (Section 3.2)

Formalizes the predecessor-forest tree counting and main structural theorems of Section 3.2 and
Remark 1 of Mathieu and Zhou (`arXiv:2112.04549`):

* **Lemma 5 (`\label{lem:number-interesting}`, `main.tex:402-407, 552-627`)**: `predIter`,
  `predSubtree`, `card_interestingSet_union_of_clean`, `lemma_number_interesting_param`,
  `lemma_number_interesting`, and `lemma_number_interesting_remark`.
* **Structural Lemma (`\label{lem:Fvw}`, `main.tex:344-350, 630-639`)**: `structural_lemma_param`,
  `structural_lemma`, and `structural_lemma_remark`.
-/

public section

open Filter Finset
open scoped Topology Nat

namespace Papers.arxiv_2112_04549

/-! ### Predecessor-forest subtrees and Lemma 5 -/

section InterestingCount

/-- `d`-step predecessor iterator in the completed BFS forest from `{v, w}`. -/
noncomputable def predIter {n Δ : ℕ} (C : Config n Δ) (v w : Fin n) : ℕ → Fin n → Option (Fin n)
  | 0, x => some x
  | d + 1, x => (predIter C v w d x).bind (exploreFinal C v w).pred

/-- Predecessor-forest subtree rooted at `u` truncated at depth `L_hi`. -/
noncomputable def predSubtree {n Δ : ℕ} (C : Config n Δ) (v w u : Fin n) (L_hi : ℕ) :
    Finset (Fin n) := by
  classical
  exact (U_le C v w L_hi).filter fun x ↦ ∃ d : ℕ, predIter C v w d x = some u

private theorem adj_edist_le_one {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  have h1 := h.symm.edist_le_edist_add_one u
  rw [SimpleGraph.edist_comm, SimpleGraph.edist_self, zero_add] at h1
  exact h1

private theorem predIter_eq_some_props {n Δ : ℕ} {C : Config n Δ} {v w : Fin n} :
    ∀ {d : ℕ} {x u : Fin n}, x ∈ (exploreFinal C v w).seen →
      predIter C v w d x = some u →
      u ∈ (exploreFinal C v w).seen ∧
      (exploreFinal C v w).lvl x = (exploreFinal C v w).lvl u + d ∧
      C.toSimpleGraph.edist u x ≤ (d : ℕ∞) := by
  intro d
  induction d with
  | zero =>
    intro x u hx h
    have hEq : x = u := Option.some.inj h
    subst hEq
    exact ⟨hx, by simp, by simp⟩
  | succ d ih =>
    intro x u hx h
    dsimp only [predIter] at h
    rcases hmid : predIter C v w d x with _ | y
    · rw [hmid] at h; cases h
    · rw [hmid] at h
      obtain ⟨hy_s, hlv, hed⟩ := ih hx hmid
      obtain ⟨hu_s, _, hlv_y, hadj⟩ := exploreFinal_pred_some C v w h
      refine ⟨hu_s, by omega, ?_⟩
      calc C.toSimpleGraph.edist u x
          ≤ C.toSimpleGraph.edist u y + C.toSimpleGraph.edist y x := SimpleGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := add_le_add (adj_edist_le_one hadj) hed
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Predecessor-forest subtrees of distinct vertices at the same `\ell`-level are disjoint. -/
private theorem predSubtree_disjoint {n Δ : ℕ} {C : Config n Δ} {v w u₁ u₂ : Fin n}
    {L_lo L_hi : ℕ} (hu₁ : ell C v w u₁ = (L_lo : ℕ∞)) (hu₂ : ell C v w u₂ = (L_lo : ℕ∞))
    (hne : u₁ ≠ u₂) :
    Disjoint (predSubtree C v w u₁ L_hi) (predSubtree C v w u₂ L_hi) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hxU, d₁, hd₁⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨_, d₂, hd₂⟩ := Finset.mem_filter.mp hx₂
  have hx_seen : x ∈ (exploreFinal C v w).seen :=
    (exploreFinal_mem_seen_iff C v w x).mpr
      (ne_top_of_le_ne_top (ENat.natCast_ne_top L_hi) (mem_U_le.mp hxU))
  obtain ⟨hu₁_s, hlv₁, _⟩ := predIter_eq_some_props hx_seen hd₁
  obtain ⟨hu₂_s, hlv₂, _⟩ := predIter_eq_some_props hx_seen hd₂
  have hl1 : (exploreFinal C v w).lvl u₁ = L_lo := by
    have := exploreFinal_lvl_eq_ell C v w hu₁_s; rw [hu₁] at this; exact ENat.natCast_inj.mp this
  have hl2 : (exploreFinal C v w).lvl u₂ = L_lo := by
    have := exploreFinal_lvl_eq_ell C v w hu₂_s; rw [hu₂] at this; exact ENat.natCast_inj.mp this
  have hd_eq : d₁ = d₂ := by omega
  rw [hd_eq, hd₂] at hd₁
  exact hne (Option.some.inj hd₁.symm)

/-- Every `IsAllIndispensable` vertex `z` with a predecessor has exactly `Δ - 1` children in the
BFS predecessor forest. -/
private theorem card_children_eq_sub_one {n Δ : ℕ} {C : Config n Δ} {v w z p_z : Fin n}
    (hz : IsAllIndispensable C v w z) (hpred : (exploreFinal C v w).pred z = some p_z) :
    (Finset.univ.filter fun y : Fin n ↦ (exploreFinal C v w).pred y = some z).card = Δ - 1 := by
  classical
  obtain ⟨hz_seen, hz_nd⟩ := isAllIndispensable_iff.mp hz
  obtain ⟨_, _, _, hadj⟩ := exploreFinal_pred_some C v w hpred
  obtain ⟨_, i₀, hi₀⟩ := (Config.toSimpleGraph_adj_iff C).mp hadj.symm
  let f : Fin Δ → Fin n := fun i ↦ (C.val (z, i)).1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 := exploreFinal_indisp_inj C v w
      (exploreFinal_mem_used C v w hz_seen i₁) (exploreFinal_mem_used C v w hz_seen i₂)
      (hz_nd i₁) (hz_nd i₂) rfl heq
    exact (Prod.mk.inj h1).2
  have hEq : (Finset.univ.filter fun y : Fin n ↦ (exploreFinal C v w).pred y = some z) =
      ((Finset.univ : Finset (Fin Δ)).erase i₀).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
    constructor
    · intro hy
      obtain ⟨_, _, _, hadj_zy⟩ := exploreFinal_pred_some C v w hy
      obtain ⟨_, i, hi⟩ := (Config.toSimpleGraph_adj_iff C).mp hadj_zy
      refine ⟨i, ⟨?_, trivial⟩, hi⟩
      rintro rfl
      rw [hi₀] at hi
      have hlv_z := (exploreFinal_pred_some C v w hpred).2.2.1
      have hlv_y := (exploreFinal_pred_some C v w hy).2.2.1
      rw [← hi] at hlv_y
      omega
    · rintro ⟨i, ⟨hi_ne, _⟩, rfl⟩
      have h1 := exploreFinal_indisp_pred C v w (exploreFinal_mem_used C v w hz_seen i) (hz_nd i)
      rcases h1 with hchild | hpar
      · exact hchild
      · exfalso
        rw [hpred] at hpar
        have hEq_v : p_z = f i := Option.some.inj hpar
        exact hi_ne (hf_inj (hEq_v.symm.trans hi₀.symm))
  rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

/-- A clean predecessor-forest subtree rooted at `u` (`\ell(u) = L_lo ≥ 1`) has exact layer sizes
`(Δ - 1)^d` for `d ≤ L_hi - L_lo`, and every vertex in layer `d` lies in `I_{L_lo + d}(root)`
when `u` is `root`-interesting at distance `L_lo`. -/
private theorem clean_subtree_layer_card_and_subset {n Δ : ℕ} {C : Config n Δ}
    {v w root u : Fin n} (hroot : root = v ∨ root = w) {L_lo L_hi : ℕ}
    (hL_lo : 1 ≤ L_lo) (hL_le : L_lo ≤ L_hi)
    (hu_edist : C.toSimpleGraph.edist root u = (L_lo : ℕ∞))
    (hu_ell : ell C v w u = (L_lo : ℕ∞))
    (hu_int : IsInteresting C v w root u)
    (hclean : ∀ z ∈ predSubtree C v w u L_hi, IsAllIndispensable C v w z) :
    ∀ d ≤ L_hi - L_lo,
      let S := (predSubtree C v w u L_hi).filter fun y ↦ predIter C v w d y = some u
      S.card = (Δ - 1) ^ d ∧ S ⊆ interestingSet C v w root (L_lo + d) := by
  classical
  have hu_seen : u ∈ (exploreFinal C v w).seen :=
    (exploreFinal_mem_seen_iff C v w u).mpr (hu_ell ▸ ENat.natCast_ne_top L_lo)
  have hu_lvl : (exploreFinal C v w).lvl u = L_lo := by
    have := exploreFinal_lvl_eq_ell C v w hu_seen
    rw [hu_ell] at this
    exact ENat.natCast_inj.mp this
  have hu_mem : u ∈ predSubtree C v w u L_hi :=
    Finset.mem_filter.mpr ⟨mem_U_le.mpr (by rw [hu_ell]; exact_mod_cast hL_le), 0, rfl⟩
  have hu_has_pred : ∃ p_u : Fin n, (exploreFinal C v w).pred u = some p_u := by
    have hu_ell' : ell C v w u = (((L_lo - 1) + 1 : ℕ) : ℕ∞) := by
      rw [Nat.sub_add_cancel hL_lo]; exact hu_ell
    obtain ⟨p_u, hpu_adj, hpu_ell⟩ := exists_adj_ell_eq_of_ell_eq_add_one hu_ell'
    have hu_indisp := hclean u hu_mem
    rcases pred_or_pred_of_isAllIndispensable_adj hu_indisp hpu_adj.symm with h | h
    · exfalso
      have h1 := exploreFinal_ell_eq_add_one_of_pred C v w h
      rw [hpu_ell, hu_ell] at h1
      have : L_lo - 1 = L_lo + 1 := ENat.natCast_inj.mp (by simpa using h1)
      omega
    · exact ⟨p_u, h⟩
  have hcard : ∀ d ≤ L_hi - L_lo,
      ((predSubtree C v w u L_hi).filter fun y ↦ predIter C v w d y = some u).card =
        (Δ - 1) ^ d := by
    intro d
    induction d with
    | zero =>
      intro _
      have hEq : ((predSubtree C v w u L_hi).filter fun y ↦ predIter C v w 0 y = some u) = {u} := by
        ext y
        simp only [Finset.mem_filter, predIter, Option.some.injEq, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hu_mem, rfl⟩⟩
      rw [hEq, Finset.card_singleton, pow_zero]
    | succ d ih =>
      intro hd
      let prev := (predSubtree C v w u L_hi).filter fun z ↦ predIter C v w d z = some u
      have hiter_shift : ∀ r : ℕ, ∀ a b : Fin n,
          predIter C v w (r + 1) a = some b ↔
            ∃ c : Fin n, (exploreFinal C v w).pred a = some c ∧ predIter C v w r c = some b := by
        intro r
        induction r with
        | zero =>
          intro a b
          simp only [predIter, Option.bind_some, Option.some.injEq, exists_eq_right]
        | succ r ihr =>
          intro a b
          change (predIter C v w (r + 1) a).bind (exploreFinal C v w).pred = some b ↔ _
          constructor
          · intro h
            rcases hm : predIter C v w (r + 1) a with _ | z
            · rw [hm] at h; cases h
            · rw [hm] at h
              obtain ⟨c, hac, hcz⟩ := (ihr a z).mp hm
              refine ⟨c, hac, ?_⟩
              change (predIter C v w r c).bind (exploreFinal C v w).pred = some b
              rw [hcz]; exact h
          · rintro ⟨c, hac, hcb⟩
            change (predIter C v w r c).bind (exploreFinal C v w).pred = some b at hcb
            rcases hm : predIter C v w r c with _ | z
            · rw [hm] at hcb; cases hcb
            · rw [hm] at hcb
              have h1 : predIter C v w (r + 1) a = some z := (ihr a z).mpr ⟨c, hac, hm⟩
              rw [h1]; exact hcb
      have hEq : ((predSubtree C v w u L_hi).filter fun y ↦ predIter C v w (d + 1) y = some u) =
          prev.biUnion fun z ↦
            Finset.univ.filter fun y : Fin n ↦ (exploreFinal C v w).pred y = some z := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, prev]
        constructor
        · intro ⟨_, hyiter⟩
          obtain ⟨z, hyz, hzu⟩ := (hiter_shift d y u).mp hyiter
          have hz_seen : z ∈ (exploreFinal C v w).seen := (exploreFinal_pred_some C v w hyz).1
          have hz_lvl : (exploreFinal C v w).lvl z = L_lo + d := by
            have := (predIter_eq_some_props hz_seen hzu).2.1
            omega
          have hzU : z ∈ U_le C v w L_hi := by
            rw [mem_U_le, ← exploreFinal_lvl_eq_ell C v w hz_seen, hz_lvl]
            exact_mod_cast (by omega : L_lo + d ≤ L_hi)
          exact ⟨z, ⟨Finset.mem_filter.mpr ⟨hzU, d, hzu⟩, hzu⟩, hyz⟩
        · rintro ⟨z, ⟨_, hzu⟩, hyz⟩
          have hyiter : predIter C v w (d + 1) y = some u := (hiter_shift d y u).mpr ⟨z, hyz, hzu⟩
          have hy_seen : y ∈ (exploreFinal C v w).seen := (exploreFinal_pred_some C v w hyz).2.1
          have hy_lvl : (exploreFinal C v w).lvl y = L_lo + (d + 1) := by
            have := (predIter_eq_some_props hy_seen hyiter).2.1
            omega
          have hyU : y ∈ U_le C v w L_hi := by
            rw [mem_U_le, ← exploreFinal_lvl_eq_ell C v w hy_seen, hy_lvl]
            exact_mod_cast (by omega : L_lo + (d + 1) ≤ L_hi)
          exact ⟨Finset.mem_filter.mpr ⟨hyU, d + 1, hyiter⟩, hyiter⟩
      rw [hEq, Finset.card_biUnion]
      · have heach : ∀ z ∈ prev,
            (Finset.univ.filter fun y : Fin n ↦ (exploreFinal C v w).pred y = some z).card =
              Δ - 1 := by
          intro z hz
          obtain ⟨hzT, hzu⟩ := Finset.mem_filter.mp hz
          have hz_indisp := hclean z hzT
          have hz_seen := (isAllIndispensable_iff.mp hz_indisp).1
          have hz_pred : ∃ p_z : Fin n, (exploreFinal C v w).pred z = some p_z := by
            cases d with
            | zero =>
              have hEqz : z = u := Option.some.inj hzu
              subst hEqz; exact hu_has_pred
            | succ d' =>
              have h1 : (exploreFinal C v w).lvl z = L_lo + (d' + 1) := by
                have := (predIter_eq_some_props hz_seen hzu).2.1
                omega
              have hzell : ell C v w z = (((L_lo + d') + 1 : ℕ) : ℕ∞) := by
                rw [← exploreFinal_lvl_eq_ell C v w hz_seen, h1]; congr 1
              obtain ⟨p_z, hpz_adj, hpz_ell⟩ := exists_adj_ell_eq_of_ell_eq_add_one hzell
              rcases pred_or_pred_of_isAllIndispensable_adj hz_indisp hpz_adj.symm with h | h
              · exfalso
                have h2 := exploreFinal_ell_eq_add_one_of_pred C v w h
                rw [hpz_ell, hzell] at h2
                have : L_lo + d' = L_lo + d' + 1 + 1 := ENat.natCast_inj.mp (by simpa using h2)
                omega
              · exact ⟨p_z, h⟩
          obtain ⟨p_z, hpz⟩ := hz_pred
          exact card_children_eq_sub_one hz_indisp hpz
        rw [Finset.sum_const_nat heach, ih (by omega), pow_succ]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro y _ h1 h2
        exact hne (Option.some.inj (h1.symm.trans h2))
  intro d hd
  refine ⟨hcard d hd, ?_⟩
  intro y hy
  obtain ⟨hyT, hyiter⟩ := Finset.mem_filter.mp hy
  have hy_seen : y ∈ (exploreFinal C v w).seen := (isAllIndispensable_iff.mp (hclean y hyT)).1
  obtain ⟨_, hlv_y, hed_uy⟩ := predIter_eq_some_props hy_seen hyiter
  have hy_ell : ell C v w y = ((L_lo + d : ℕ) : ℕ∞) := by
    rw [← exploreFinal_lvl_eq_ell C v w hy_seen, hlv_y, hu_lvl]
  have hy_edist : C.toSimpleGraph.edist root y = ((L_lo + d : ℕ) : ℕ∞) := by
    have hle : C.toSimpleGraph.edist root y ≤ ((L_lo + d : ℕ) : ℕ∞) := by
      calc C.toSimpleGraph.edist root y
          ≤ C.toSimpleGraph.edist root u + C.toSimpleGraph.edist u y := SimpleGraph.edist_triangle
        _ ≤ (L_lo : ℕ∞) + (d : ℕ∞) := add_le_add hu_edist.le hed_uy
        _ = ((L_lo + d : ℕ) : ℕ∞) := by push_cast; rfl
    have hge : ((L_lo + d : ℕ) : ℕ∞) ≤ C.toSimpleGraph.edist root y := by
      rw [← hy_ell]
      rcases hroot with rfl | rfl
      · exact ell_le_edist_left C root w y
      · exact ell_le_edist_right C v root y
    exact le_antisymm hle hge
  refine mem_interestingSet.mpr ⟨hy_edist, isInteresting_iff.mpr ?_⟩
  have hrev : ∀ j : ℕ, j ≤ d → ∀ z : Fin n,
      C.toSimpleGraph.edist z y = (j : ℕ∞) →
      C.toSimpleGraph.edist root z + C.toSimpleGraph.edist z y = C.toSimpleGraph.edist root y →
      predIter C v w j y = some z ∧ z ∈ predSubtree C v w u L_hi := by
    intro j
    induction j with
    | zero =>
      intro _ z hzy _
      have hEq : z = y := SimpleGraph.edist_eq_zero_iff.mp hzy
      subst hEq
      exact ⟨rfl, hyT⟩
    | succ j ih =>
      intro hj z hzy hsum
      have hyz : C.toSimpleGraph.edist y z = ((j + 1 : ℕ) : ℕ∞) := by
        rwa [SimpleGraph.edist_comm]
      obtain ⟨z', hz'z, hyz'⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hyz
      have hz'y : C.toSimpleGraph.edist z' y = (j : ℕ∞) := by rwa [SimpleGraph.edist_comm]
      have hroot_z_le : C.toSimpleGraph.edist root z = ((L_lo + d - (j + 1) : ℕ) : ℕ∞) := by
        rw [hzy, hy_edist] at hsum
        have hne : C.toSimpleGraph.edist root z ≠ ⊤ := by
          intro htop; rw [htop, top_add] at hsum; exact ENat.natCast_ne_top _ hsum.symm
        rcases ENat.ne_top_iff_exists.mp hne with ⟨dz, hdz⟩
        rw [← hdz] at hsum ⊢
        have : dz + (j + 1) = L_lo + d := ENat.natCast_inj.mp (by simpa using hsum)
        exact_mod_cast (by omega : dz = L_lo + d - (j + 1))
      have hroot_z'_sum :
          C.toSimpleGraph.edist root z' + C.toSimpleGraph.edist z' y =
            C.toSimpleGraph.edist root y := by
        have hle : C.toSimpleGraph.edist root z' ≤ C.toSimpleGraph.edist root z + 1 := by
          rw [SimpleGraph.edist_comm (u := root), SimpleGraph.edist_comm (u := root) (v := z)]
          exact hz'z.edist_le_edist_add_one root
        have htri : C.toSimpleGraph.edist root y ≤
            C.toSimpleGraph.edist root z' + C.toSimpleGraph.edist z' y := SimpleGraph.edist_triangle
        refine le_antisymm ?_ htri
        calc C.toSimpleGraph.edist root z' + C.toSimpleGraph.edist z' y
            ≤ (C.toSimpleGraph.edist root z + 1) + (j : ℕ∞) := add_le_add hle hz'y.le
          _ = C.toSimpleGraph.edist root z + ((j + 1 : ℕ) : ℕ∞) := by push_cast; ring
          _ = C.toSimpleGraph.edist root y := by rw [← hzy, hsum]
      obtain ⟨hiter_z', hz'T⟩ := ih (by omega) z' hz'y hroot_z'_sum
      have hz'_indisp := hclean z' hz'T
      have hz'_seen := (isAllIndispensable_iff.mp hz'_indisp).1
      have hz'_ell : ell C v w z' = ((L_lo + d - j : ℕ) : ℕ∞) := by
        have hlv' := (predIter_eq_some_props hy_seen hiter_z').2.1
        rw [← exploreFinal_lvl_eq_ell C v w hz'_seen]
        congr 1; omega
      have hz_ell_le : ell C v w z ≤ ((L_lo + d - (j + 1) : ℕ) : ℕ∞) := by
        rw [← hroot_z_le]
        rcases hroot with rfl | rfl
        · exact ell_le_edist_left C root w z
        · exact ell_le_edist_right C v root z
      have hpred_z' : (exploreFinal C v w).pred z' = some z := by
        rcases pred_or_pred_of_isAllIndispensable_adj hz'_indisp hz'z with hbad | hgood
        · exfalso
          have h1 := exploreFinal_ell_eq_add_one_of_pred C v w hbad
          rw [hz'_ell] at h1
          rw [h1] at hz_ell_le
          have : L_lo + d - j + 1 ≤ L_lo + d - (j + 1) := by exact_mod_cast hz_ell_le
          omega
        · exact hgood
      have hiter_z : predIter C v w (j + 1) y = some z := by
        change (predIter C v w j y).bind (exploreFinal C v w).pred = some z
        rw [hiter_z']; exact hpred_z'
      have hiter_add : ∀ a b : ℕ, ∀ x : Fin n,
          predIter C v w (a + b) x = (predIter C v w a x).bind (predIter C v w b) := by
        intro a b
        induction b with
        | zero => intro x; simp [predIter]
        | succ b ihb =>
          intro x
          rw [← Nat.add_assoc]
          change (predIter C v w (a + b) x).bind (exploreFinal C v w).pred =
            (predIter C v w a x).bind (fun c ↦ (predIter C v w b c).bind (exploreFinal C v w).pred)
          rw [ihb x, Option.bind_assoc]
      have hz_to_u : predIter C v w (d - (j + 1)) z = some u := by
        have h1 := hiter_add (j + 1) (d - (j + 1)) y
        rw [Nat.add_sub_cancel' hj, hyiter, hiter_z] at h1
        simpa using h1.symm
      have hz_U : z ∈ U_le C v w L_hi := by
        rw [mem_U_le]
        exact hz_ell_le.trans (by exact_mod_cast (by omega : L_lo + d - (j + 1) ≤ L_hi))
      exact ⟨hiter_z, Finset.mem_filter.mpr ⟨hz_U, d - (j + 1), hz_to_u⟩⟩
  intro z hz_ne hsum
  have hne_zy : C.toSimpleGraph.edist z y ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hsum; exact ENat.natCast_ne_top _ (hy_edist ▸ hsum.symm)
  rcases ENat.ne_top_iff_exists.mp hne_zy with ⟨j, hj⟩
  by_cases hjd : j ≤ d
  · exact hclean z (hrev j hjd z hj.symm hsum).2
  · obtain ⟨p, hp0, hpj, hp_adj⟩ := exists_shortest_path_fn hj.symm
    let zd : Fin n := p ⟨j - d, by omega⟩
    have hzd_y_le : C.toSimpleGraph.edist zd y ≤ (d : ℕ∞) := by
      have hdesc : ∀ r : ℕ, (hr : r ≤ j) →
          C.toSimpleGraph.edist (p ⟨j - r, by omega⟩) y ≤ (r : ℕ∞) := by
        intro r
        induction r with
        | zero => intro _; simp [hpj]
        | succ r ihr =>
          intro hr
          have hstep := (hp_adj ⟨j - (r + 1), by omega⟩).edist_le_edist_add_one y
          have hsucc : (⟨j - (r + 1), by omega⟩ : Fin j).succ = ⟨j - r, by omega⟩ := by
            apply Fin.ext; dsimp only [Fin.succ]; omega
          rw [hsucc] at hstep
          calc _ ≤ C.toSimpleGraph.edist (p ⟨j - r, by omega⟩) y + 1 := hstep
            _ ≤ (r : ℕ∞) + 1 := add_le_add (ihr (by omega)) le_rfl
            _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      exact hdesc d (by omega)
    have hz_zd_le : C.toSimpleGraph.edist z zd ≤ ((j - d : ℕ) : ℕ∞) := by
      have hasc : ∀ r : ℕ, (hr : r ≤ j) →
          C.toSimpleGraph.edist z (p ⟨r, by omega⟩) ≤ (r : ℕ∞) := by
        intro r
        induction r with
        | zero =>
          intro _; have : (⟨0, by omega⟩ : Fin (j + 1)) = 0 := rfl; rw [this, hp0]; simp
        | succ r ihr =>
          intro hr
          have hstep : C.toSimpleGraph.edist z (p ⟨r + 1, by omega⟩) ≤
              C.toSimpleGraph.edist z (p ⟨r, by omega⟩) + 1 := by
            rw [SimpleGraph.edist_comm (u := z),
              SimpleGraph.edist_comm (u := z) (v := p ⟨r, by omega⟩)]
            exact (hp_adj ⟨r, by omega⟩).symm.edist_le_edist_add_one z
          calc C.toSimpleGraph.edist z (p ⟨r + 1, by omega⟩)
              ≤ C.toSimpleGraph.edist z (p ⟨r, by omega⟩) + 1 := hstep
            _ ≤ (r : ℕ∞) + 1 := add_le_add (ihr (by omega)) le_rfl
            _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      exact hasc (j - d) (by omega)
    have hzd_y_eq : C.toSimpleGraph.edist zd y = (d : ℕ∞) := by
      have htri : (j : ℕ∞) ≤ C.toSimpleGraph.edist z zd + C.toSimpleGraph.edist zd y :=
        hj ▸ SimpleGraph.edist_triangle
      have hne1 := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz_zd_le
      have hne2 := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hzd_y_le
      rcases ENat.ne_top_iff_exists.mp hne1 with ⟨a, ha⟩
      rcases ENat.ne_top_iff_exists.mp hne2 with ⟨b, hb⟩
      rw [← ha] at hz_zd_le htri; rw [← hb] at hzd_y_le htri ⊢
      have : a ≤ j - d := by exact_mod_cast hz_zd_le
      have : b ≤ d := by exact_mod_cast hzd_y_le
      have : j ≤ a + b := by exact_mod_cast htri
      exact_mod_cast (by omega : b = d)
    have hzd_sum : C.toSimpleGraph.edist root zd + C.toSimpleGraph.edist zd y =
        C.toSimpleGraph.edist root y := by
      refine le_antisymm ?_ SimpleGraph.edist_triangle
      calc C.toSimpleGraph.edist root zd + C.toSimpleGraph.edist zd y
          ≤ (C.toSimpleGraph.edist root z + C.toSimpleGraph.edist z zd) + (d : ℕ∞) :=
            add_le_add SimpleGraph.edist_triangle hzd_y_eq.le
        _ ≤ C.toSimpleGraph.edist root z + (((j - d : ℕ) : ℕ∞) + (d : ℕ∞)) := by
            rw [add_assoc]; exact add_le_add le_rfl (add_le_add hz_zd_le le_rfl)
        _ = C.toSimpleGraph.edist root z + (j : ℕ∞) := by congr 1; norm_cast; omega
        _ = C.toSimpleGraph.edist root y := by rw [hj, hsum]
    have hzd_eq_u : zd = u := by
      have h1 := (hrev d le_rfl zd hzd_y_eq hzd_sum).1
      rw [hyiter] at h1
      exact Option.some.inj h1.symm
    refine (isInteresting_iff.mp hu_int) z hz_ne ?_
    rw [← hzd_eq_u]
    refine le_antisymm ?_ SimpleGraph.edist_triangle
    have hne_rz : C.toSimpleGraph.edist root z ≠ ⊤ := by
      intro htop; rw [htop, top_add] at hsum; exact ENat.natCast_ne_top _ (hy_edist ▸ hsum.symm)
    rcases ENat.ne_top_iff_exists.mp hne_rz with ⟨dz, hdz⟩
    rw [← hdz] at hsum ⊢
    rw [← hj, hy_edist] at hsum
    have hdz_eq : dz + j = L_lo + d := ENat.natCast_inj.mp (by simpa using hsum)
    calc (dz : ℕ∞) + C.toSimpleGraph.edist z zd
        ≤ (dz : ℕ∞) + ((j - d : ℕ) : ℕ∞) := add_le_add le_rfl hz_zd_le
      _ = (L_lo : ℕ∞) := by norm_cast; omega
      _ = C.toSimpleGraph.edist root zd := by rw [hzd_eq_u, hu_edist]

/-- **Deterministic tree-counting engine (`main.tex:555-620`)**: whenever `δ(v, w) ≥ 2` and the
clean event `∀ i ∈ [1, M], dispEdgeCount C v w (L i) < g i` holds (with `g 1 = 3`, `1 ≤ L 1`,
`L` monotone), some `root ∈ {v, w}` satisfies the lower bound on `|I_k(root)|` for ALL
`1 ≤ k ≤ L M`. -/
theorem card_interestingSet_union_of_clean {n Δ : ℕ} (hΔ : 3 ≤ Δ) {C : Config n Δ}
    {v w : Fin n} (hvw : 2 ≤ C.toSimpleGraph.edist v w)
    {M : ℕ} (hM : 1 ≤ M) (g L : ℕ → ℕ)
    (hg1 : g 1 = 3) (hL1 : 1 ≤ L 1) (hLmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ M → L i ≤ L j)
    (hclean : ∀ i ∈ Finset.Icc 1 M, dispEdgeCount C v w (L i) < g i) :
    ∀ i ∈ Finset.Icc 1 M, ∀ k ∈ Finset.Icc 1 (L i),
      (((Δ - 2 : ℕ) : ℝ) -
        ∑ j ∈ Finset.Icc 2 i,
          (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1))) *
        (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) ≤
      ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) := by
  classical
  have hv_ne_w : v ≠ w := by
    rintro rfl; rw [SimpleGraph.edist_self] at hvw; exact absurd hvw (by norm_num)
  have hD1_le4 : (dispHalfSet C v w (L 1)).card ≤ 4 := by
    have h1 := hclean 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)
    rw [hg1] at h1
    have h2 := two_mul_dispEdgeCount C v w (L 1)
    omega
  let H_vw : Finset (Fin n × Fin Δ) := ({v, w} : Finset (Fin n)) ×ˢ Finset.univ
  have hH_vw_card : H_vw.card = 2 * Δ := by
    rw [Finset.card_product, Finset.card_pair hv_ne_w, Finset.card_univ, Fintype.card_fin]
  let H_triv : Finset (Fin n × Fin Δ) :=
    (exploreFinal C v w).dispEdges.filter fun p ↦
      p.1 ∈ ({v, w} : Finset (Fin n)) ∨ (C.val p).1 ∈ ({v, w} : Finset (Fin n))
  have hH_triv_sub : H_triv ⊆ dispHalfSet C v w (L 1) := by
    intro p hp
    obtain ⟨hpd, hor⟩ := Finset.mem_filter.mp hp
    refine mem_dispHalfSet.mpr ⟨hpd, ?_⟩
    have hvw_U : ∀ x ∈ ({v, w} : Finset (Fin n)), x ∈ U_le C v w (L 1) := by
      intro x hx
      rw [mem_U_le]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [ell_left]; exact bot_le
      · rw [ell_right]; exact bot_le
    exact hor.imp (hvw_U _) (hvw_U _)
  let H_good : Finset (Fin n × Fin Δ) :=
    H_vw.filter fun p ↦ p ∉ (exploreFinal C v w).dispEdges ∧
      ∀ i : Fin Δ, ((C.val p).1, i) ∉ H_triv
  have hgood_pred : ∀ p ∈ H_vw, p ∉ (exploreFinal C v w).dispEdges →
      (exploreFinal C v w).pred (C.val p).1 = some p.1 ∧
      ell C v w (C.val p).1 = 1 ∧ (C.val p).1 ∉ ({v, w} : Finset (Fin n)) := by
    intro p hp hnd
    have hp1 : p.1 ∈ ({v, w} : Finset (Fin n)) := (Finset.mem_product.mp hp).1
    have hp_seen : p.1 ∈ (exploreFinal C v w).seen := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      rcases hp1 with h | h
      · rw [h]; exact (exploreFinal_vw_seen C v w).1
      · rw [h]; exact (exploreFinal_vw_seen C v w).2
    have hp_used : p ∈ (exploreFinal C v w).used := exploreFinal_mem_used C v w hp_seen p.2
    have hpred_p : (exploreFinal C v w).pred p.1 = none := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      rcases hp1 with h | h
      · rw [h]; exact exploreFinal_pred_left C v w
      · rw [h]; exact exploreFinal_pred_right C v w
    have hpred_c : (exploreFinal C v w).pred (C.val p).1 = some p.1 := by
      rcases exploreFinal_indisp_pred C v w hp_used hnd with h | h
      · exact h
      · rw [hpred_p] at h; cases h
    have hp_ell : ell C v w p.1 = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      rcases hp1 with h | h
      · rw [h]; exact ell_left C v w
      · rw [h]; exact ell_right C v w
    have hc_ell : ell C v w (C.val p).1 = 1 := by
      rw [exploreFinal_ell_eq_add_one_of_pred C v w hpred_c, hp_ell, zero_add]
    have hc_nvw : (C.val p).1 ∉ ({v, w} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;> rw [h] at hc_ell
      · rw [ell_left] at hc_ell; exact zero_ne_one hc_ell
      · rw [ell_right] at hc_ell; exact zero_ne_one hc_ell
    exact ⟨hpred_c, hc_ell, hc_nvw⟩
  have hgood_inj : ∀ p₁ ∈ H_vw, ∀ p₂ ∈ H_vw,
      p₁ ∉ (exploreFinal C v w).dispEdges → p₂ ∉ (exploreFinal C v w).dispEdges →
      (C.val p₁).1 = (C.val p₂).1 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hnd₁ hnd₂ hEq
    have hpr₁ := (hgood_pred p₁ hp₁ hnd₁).1
    have hpr₂ := (hgood_pred p₂ hp₂ hnd₂).1
    rw [hEq, hpr₂] at hpr₁
    have hfst : p₁.1 = p₂.1 := Option.some.inj hpr₁.symm
    have hs₁ : p₁.1 ∈ (exploreFinal C v w).seen := by
      have h1 := (Finset.mem_product.mp hp₁).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · rw [h]; exact (exploreFinal_vw_seen C v w).1
      · rw [h]; exact (exploreFinal_vw_seen C v w).2
    have hs₂ : p₂.1 ∈ (exploreFinal C v w).seen := hfst ▸ hs₁
    exact exploreFinal_indisp_inj C v w
      (exploreFinal_mem_used C v w hs₁ p₁.2) (exploreFinal_mem_used C v w hs₂ p₂.2)
      hnd₁ hnd₂ hfst hEq
  have hH_good_card : 2 * Δ - H_triv.card ≤ H_good.card := by
    let Bad1 := H_vw.filter fun p ↦ p ∈ (exploreFinal C v w).dispEdges
    let Bad2 := H_vw.filter fun p ↦
      p ∉ (exploreFinal C v w).dispEdges ∧ ∃ i : Fin Δ, ((C.val p).1, i) ∈ H_triv
    have hBad1_sub : Bad1 ⊆ H_triv ∩ H_vw := by
      intro p hp
      obtain ⟨hpvw, hpd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpd, Or.inl (Finset.mem_product.mp hpvw).1⟩, hpvw⟩
    have hBad2_le : Bad2.card ≤ (H_triv \ H_vw).card := by
      let fBad : Fin n × Fin Δ → Fin n × Fin Δ := fun p ↦
        if h : ∃ i : Fin Δ, ((C.val p).1, i) ∈ H_triv then ((C.val p).1, Classical.choose h) else p
      have hfBad_maps : ∀ p ∈ Bad2, fBad p ∈ H_triv \ H_vw := by
        intro p hp
        obtain ⟨hpvw, hnd, hex⟩ := Finset.mem_filter.mp hp
        dsimp only [fBad]
        simp only [hex, ↓reduceDIte]
        refine Finset.mem_sdiff.mpr ⟨Classical.choose_spec hex, ?_⟩
        intro hmem
        exact (hgood_pred p hpvw hnd).2.2 (Finset.mem_product.mp hmem).1
      have hfBad_inj : Set.InjOn fBad (Bad2 : Set (Fin n × Fin Δ)) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hp₁vw, hnd₁, hex₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp₂vw, hnd₂, hex₂⟩ := Finset.mem_filter.mp hp₂
        dsimp only [fBad] at hEq
        simp only [hex₁, hex₂, ↓reduceDIte] at hEq
        exact hgood_inj p₁ hp₁vw p₂ hp₂vw hnd₁ hnd₂ (Prod.mk.inj hEq).1
      exact Finset.card_le_card_of_injOn fBad hfBad_maps hfBad_inj
    have hsdiff_sub : H_vw \ H_good ⊆ Bad1 ∪ Bad2 := by
      intro p hp
      obtain ⟨hpvw, hng⟩ := Finset.mem_sdiff.mp hp
      simp only [H_good, Finset.mem_filter, not_and, not_forall, Classical.not_not] at hng
      by_cases hpd : p ∈ (exploreFinal C v w).dispEdges
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpvw, hpd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpvw, hpd, hng hpvw hpd⟩)
    have hsdiff_le : (H_vw \ H_good).card ≤ H_triv.card := by
      calc (H_vw \ H_good).card
          ≤ (Bad1 ∪ Bad2).card := Finset.card_le_card hsdiff_sub
        _ ≤ Bad1.card + Bad2.card := Finset.card_union_le _ _
        _ ≤ (H_triv ∩ H_vw).card + (H_triv \ H_vw).card :=
            Nat.add_le_add (Finset.card_le_card hBad1_sub) hBad2_le
        _ = H_triv.card := Finset.card_inter_add_card_sdiff H_triv H_vw
    have hsub : H_good ⊆ H_vw := Finset.filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  let F₀ : Finset (Fin n) := H_good.image fun p ↦ (C.val p).1
  have hF₀_card : 2 * Δ - H_triv.card ≤ F₀.card := by
    have hinj : Set.InjOn (fun p : Fin n × Fin Δ ↦ (C.val p).1) (H_good : Set (Fin n × Fin Δ)) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨hp₁vw, hnd₁, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂vw, hnd₂, _⟩ := Finset.mem_filter.mp hp₂
      exact hgood_inj p₁ hp₁vw p₂ hp₂vw hnd₁ hnd₂ hEq
    rw [Finset.card_image_of_injOn hinj]
    exact hH_good_card
  have hF₀_props : ∀ u ∈ F₀,
      ((exploreFinal C v w).pred u = some v ∨ (exploreFinal C v w).pred u = some w) ∧
      ell C v w u = 1 ∧ (∀ i : Fin Δ, (u, i) ∉ H_triv) := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpvw, hnd, hntriv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hell, _⟩ := hgood_pred p hpvw hnd
    have hp1 := (Finset.mem_product.mp hpvw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    refine ⟨?_, hell, hntriv⟩
    rcases hp1 with h | h
    · left; rwa [h] at hpr
    · right; rwa [h] at hpr
  let F : Finset (Fin n) :=
    F₀.filter fun u ↦ ∀ z ∈ predSubtree C v w u (L 1), IsAllIndispensable C v w z
  have hF_card : 2 * (Δ - 2) ≤ F.card := by
    have hF_sdiff_le : (F₀ \ F).card ≤ (dispHalfSet C v w (L 1) \ H_triv).card := by
      have hex_bad : ∀ u ∈ F₀ \ F,
          ∃ q ∈ dispHalfSet C v w (L 1) \ H_triv, q.1 ∈ predSubtree C v w u (L 1) := by
        intro u hu
        obtain ⟨huF₀, huNF⟩ := Finset.mem_sdiff.mp hu
        simp only [F, Finset.mem_filter, not_and, not_forall] at huNF
        obtain ⟨z, hzT, hzNI⟩ := huNF huF₀
        obtain ⟨hzU, d, hd⟩ := Finset.mem_filter.mp hzT
        have hz_seen : z ∈ (exploreFinal C v w).seen :=
          (exploreFinal_mem_seen_iff C v w z).mpr
            (ne_top_of_le_ne_top (ENat.natCast_ne_top (L 1)) (mem_U_le.mp hzU))
        have hex_i : ∃ i : Fin Δ, (z, i) ∈ (exploreFinal C v w).dispEdges := by
          by_contra hall; push Not at hall
          exact hzNI (isAllIndispensable_iff.mpr ⟨hz_seen, hall⟩)
        obtain ⟨i, hi⟩ := hex_i
        refine ⟨(z, i), Finset.mem_sdiff.mpr ⟨mem_dispHalfSet.mpr ⟨hi, Or.inl hzU⟩, ?_⟩, hzT⟩
        by_cases hzu : z = u
        · subst hzu; exact (hF₀_props z huF₀).2.2 i
        · have hd_pos : 1 ≤ d := by
            rcases Nat.eq_zero_or_pos d with rfl | hpos
            · exact absurd (Option.some.inj hd) hzu
            · exact hpos
          have hu_ell := (hF₀_props u huF₀).2.1
          have hz_ell_ge2 : (2 : ℕ∞) ≤ ell C v w z := by
            obtain ⟨hu_s, hlv, _⟩ := predIter_eq_some_props hz_seen hd
            have hu_lv : (exploreFinal C v w).lvl u = 1 := by
              have := exploreFinal_lvl_eq_ell C v w hu_s
              rw [hu_ell] at this; exact ENat.natCast_inj.mp (by simpa using this)
            rw [← exploreFinal_lvl_eq_ell C v w hz_seen, hlv, hu_lv]
            exact_mod_cast (by omega : 2 ≤ 1 + d)
          intro htriv
          obtain ⟨_, hor⟩ := Finset.mem_filter.mp htriv
          rcases hor with hzvw | hczvw
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzvw
            rcases hzvw with rfl | rfl
            · rw [ell_left] at hz_ell_ge2; exact absurd hz_ell_ge2 (by norm_num)
            · rw [ell_right] at hz_ell_ge2; exact absurd hz_ell_ge2 (by norm_num)
          · have hcz_ell : ell C v w (C.val (z, i)).1 = 0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hczvw
              rcases hczvw with h | h
              · rw [h]; exact ell_left C v w
              · rw [h]; exact ell_right C v w
            have hne_zc : z ≠ (C.val (z, i)).1 := by
              intro hEq; rw [hEq, hcz_ell] at hz_ell_ge2; exact absurd hz_ell_ge2 (by norm_num)
            have hadj : C.toSimpleGraph.Adj (C.val (z, i)).1 z :=
              ((Config.toSimpleGraph_adj_iff C).mpr ⟨hne_zc, i, rfl⟩).symm
            have hle1 : ell C v w z ≤ 1 := by
              calc ell C v w z ≤ ell C v w (C.val (z, i)).1 + 1 := ell_adj_le_add_one hadj
                _ = 1 := by rw [hcz_ell, zero_add]
            have : (2 : ℕ∞) ≤ 1 := hz_ell_ge2.trans hle1
            exact absurd this (by norm_num)
      let fSub : Fin n → Fin n × Fin Δ := fun u ↦
        if h : u ∈ F₀ \ F then Classical.choose (hex_bad u h) else (v, ⟨0, by omega⟩)
      have hfSub_maps : ∀ u ∈ F₀ \ F, fSub u ∈ dispHalfSet C v w (L 1) \ H_triv := by
        intro u hu; dsimp only [fSub]; simp only [hu, ↓reduceDIte]
        exact (Classical.choose_spec (hex_bad u hu)).1
      have hfSub_inj : Set.InjOn fSub ((F₀ \ F : Finset (Fin n)) : Set (Fin n)) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hu₁' : u₁ ∈ F₀ \ F := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ F₀ \ F := Finset.mem_coe.mp hu₂
        dsimp only [fSub] at hEq
        simp only [hu₁', hu₂', ↓reduceDIte] at hEq
        have hm₁ := (Classical.choose_spec (hex_bad u₁ hu₁')).2
        have hm₂ := (Classical.choose_spec (hex_bad u₂ hu₂')).2
        rw [hEq] at hm₁
        by_contra hne
        have hdisj := predSubtree_disjoint (L_lo := 1) (L_hi := L 1)
          (hF₀_props u₁ (Finset.mem_sdiff.mp hu₁').1).2.1
          (hF₀_props u₂ (Finset.mem_sdiff.mp hu₂').1).2.1 hne
        exact Finset.disjoint_left.mp hdisj hm₁ hm₂
      exact Finset.card_le_card_of_injOn fSub hfSub_maps hfSub_inj
    have hF_sub : F ⊆ F₀ := Finset.filter_subset _ _
    have hadd1 := Finset.card_sdiff_add_card_eq_card hF_sub
    have hadd2 := Finset.card_sdiff_add_card_eq_card hH_triv_sub
    omega
  let F_v := F.filter fun u ↦ (exploreFinal C v w).pred u = some v
  let F_w := F.filter fun u ↦ (exploreFinal C v w).pred u = some w
  have hF_union : F ⊆ F_v ∪ F_w := by
    intro u hu
    rcases (hF₀_props u (Finset.filter_subset _ _ hu)).1 with hv' | hw'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hv'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hw'⟩)
  have hpig : Δ - 2 ≤ F_v.card ∨ Δ - 2 ≤ F_w.card := by
    have := (Finset.card_le_card hF_union).trans (Finset.card_union_le F_v F_w)
    omega
  suffices hwin : ∀ (root : Fin n), (root = v ∨ root = w) →
      Δ - 2 ≤ (F.filter fun u ↦ (exploreFinal C v w).pred u = some root).card →
      ∀ i ∈ Finset.Icc 1 M, ∀ k ∈ Finset.Icc 1 (L i),
        (((Δ - 2 : ℕ) : ℝ) -
          ∑ j ∈ Finset.Icc 2 i,
            (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1))) *
          (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) ≤
        ((interestingSet C v w root k).card : ℝ) by
    rcases hpig with hFv | hFw
    · intro i hi k hk
      refine (hwin v (Or.inl rfl) hFv i hi k hk).trans ?_
      exact_mod_cast Finset.card_le_card Finset.subset_union_left
    · intro i hi k hk
      refine (hwin w (Or.inr rfl) hFw i hi k hk).trans ?_
      exact_mod_cast Finset.card_le_card Finset.subset_union_right
  intro root hroot hFroot
  let F_r := F.filter fun u ↦ (exploreFinal C v w).pred u = some root
  have hstage1 : ∀ k ∈ Finset.Icc 1 (L 1),
      (Δ - 2) * (Δ - 1) ^ (k - 1) ≤ (interestingSet C v w root k).card := by
    intro k hk
    obtain ⟨hk1, hkL1⟩ := Finset.mem_Icc.mp hk
    let layerOf : Fin n → Finset (Fin n) := fun u ↦
      (predSubtree C v w u (L 1)).filter fun y ↦ predIter C v w (k - 1) y = some u
    have hlayer : ∀ u ∈ F_r,
        (layerOf u).card = (Δ - 1) ^ (k - 1) ∧ layerOf u ⊆ interestingSet C v w root k := by
      intro u hu
      obtain ⟨huF, hu_pred⟩ := Finset.mem_filter.mp hu
      obtain ⟨huF₀, hu_clean⟩ := Finset.mem_filter.mp huF
      have hu_ell : ell C v w u = (1 : ℕ∞) := (hF₀_props u huF₀).2.1
      have hu_edist : C.toSimpleGraph.edist root u = (1 : ℕ∞) := by
        have hle : C.toSimpleGraph.edist root u ≤ 1 :=
          adj_edist_le_one (exploreFinal_pred_some C v w hu_pred).2.2.2
        have hge : (1 : ℕ∞) ≤ C.toSimpleGraph.edist root u := by
          rw [← hu_ell]
          rcases hroot with rfl | rfl
          · exact ell_le_edist_left C root w u
          · exact ell_le_edist_right C v root u
        exact le_antisymm hle hge
      have hu_int : IsInteresting C v w root u := by
        rw [isInteresting_iff]
        intro z hzne hsum
        rw [hu_edist] at hsum
        have hne1 : C.toSimpleGraph.edist root z ≠ ⊤ := by
          intro htop; rw [htop, top_add] at hsum; exact ENat.one_ne_top hsum.symm
        have hne2 : C.toSimpleGraph.edist z u ≠ ⊤ := by
          intro htop; rw [htop, add_top] at hsum; exact ENat.one_ne_top hsum.symm
        rcases ENat.ne_top_iff_exists.mp hne1 with ⟨a, ha⟩
        rcases ENat.ne_top_iff_exists.mp hne2 with ⟨b, hb⟩
        rw [← ha, ← hb] at hsum
        have hab : a + b = 1 := ENat.natCast_inj.mp (by simpa using hsum)
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have : a = 0 := by omega
          subst this
          exact hzne (SimpleGraph.edist_eq_zero_iff.mp ha.symm).symm
        have hb0 : b = 0 := by omega
        subst hb0
        have hzu : z = u := SimpleGraph.edist_eq_zero_iff.mp hb.symm
        subst hzu
        exact hu_clean z (Finset.mem_filter.mpr
          ⟨mem_U_le.mpr (by rw [hu_ell]; exact_mod_cast hL1), 0, rfl⟩)
      have hres := clean_subtree_layer_card_and_subset hroot le_rfl hL1 hu_edist hu_ell hu_int
        hu_clean (k - 1) (by omega)
      have h1k : 1 + (k - 1) = k := by omega
      rw [h1k] at hres
      exact hres
    have hdisj : Set.PairwiseDisjoint (F_r : Set (Fin n)) layerOf := by
      intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      have h1 := (hF₀_props u₁ (Finset.filter_subset _ _ (Finset.mem_filter.mp hu₁).1)).2.1
      have h2 := (hF₀_props u₂ (Finset.filter_subset _ _ (Finset.mem_filter.mp hu₂).1)).2.1
      exact (predSubtree_disjoint (L_lo := 1) (L_hi := L 1) h1 h2 hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : F_r.biUnion layerOf ⊆ interestingSet C v w root k :=
      Finset.biUnion_subset.mpr fun u hu ↦ (hlayer u hu).2
    calc (Δ - 2) * (Δ - 1) ^ (k - 1)
        ≤ F_r.card * (Δ - 1) ^ (k - 1) := Nat.mul_le_mul_right _ hFroot
      _ = ∑ u ∈ F_r, (layerOf u).card := by
          rw [Finset.sum_const_nat fun u hu ↦ (hlayer u hu).1]
      _ = (F_r.biUnion layerOf).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (interestingSet C v w root k).card := Finset.card_le_card hsub
  have hstep : ∀ i ∈ Finset.Icc 2 M, ∀ k ∈ Finset.Icc (L (i - 1)) (L i),
      (((interestingSet C v w root (L (i - 1))).card : ℝ) - 2 * (g i : ℝ)) *
        (((Δ - 1 : ℕ) : ℝ) ^ (k - L (i - 1))) ≤
      ((interestingSet C v w root k).card : ℝ) := by
    intro i hi k hk
    obtain ⟨hi2, hiM⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hLprev_ge1 : 1 ≤ L (i - 1) := hL1.trans (hLmono 1 (i - 1) le_rfl (by omega) (by omega))
    have hLprev_le : L (i - 1) ≤ L i := hLmono (i - 1) i (by omega) (by omega) hiM
    let Iprev := interestingSet C v w root (L (i - 1))
    let F' := Iprev.filter fun x ↦ ∀ z ∈ predSubtree C v w x (L i), IsAllIndispensable C v w z
    have hF'_card : ((Iprev.card : ℝ) - 2 * (g i : ℝ)) ≤ (F'.card : ℝ) := by
      have hex_bad : ∀ x ∈ Iprev \ F',
          ∃ q ∈ dispHalfSet C v w (L i), q.1 ∈ predSubtree C v w x (L i) := by
        intro x hx
        obtain ⟨hxI, hxNF⟩ := Finset.mem_sdiff.mp hx
        simp only [F', Finset.mem_filter, not_and, not_forall] at hxNF
        obtain ⟨z, hzT, hzNI⟩ := hxNF hxI
        obtain ⟨hzU, _, _⟩ := Finset.mem_filter.mp hzT
        have hz_seen : z ∈ (exploreFinal C v w).seen :=
          (exploreFinal_mem_seen_iff C v w z).mpr
            (ne_top_of_le_ne_top (ENat.natCast_ne_top (L i)) (mem_U_le.mp hzU))
        have hex_j : ∃ j : Fin Δ, (z, j) ∈ (exploreFinal C v w).dispEdges := by
          by_contra hall; push Not at hall
          exact hzNI (isAllIndispensable_iff.mpr ⟨hz_seen, hall⟩)
        obtain ⟨j, hj⟩ := hex_j
        exact ⟨(z, j), mem_dispHalfSet.mpr ⟨hj, Or.inl hzU⟩, hzT⟩
      let fSub : Fin n → Fin n × Fin Δ := fun x ↦
        if h : x ∈ Iprev \ F' then Classical.choose (hex_bad x h) else (v, ⟨0, by omega⟩)
      have hfSub_maps : ∀ x ∈ Iprev \ F', fSub x ∈ dispHalfSet C v w (L i) := by
        intro x hx; dsimp only [fSub]; simp only [hx, ↓reduceDIte]
        exact (Classical.choose_spec (hex_bad x hx)).1
      have hfSub_inj : Set.InjOn fSub ((Iprev \ F' : Finset (Fin n)) : Set (Fin n)) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have hx₁' : x₁ ∈ Iprev \ F' := Finset.mem_coe.mp hx₁
        have hx₂' : x₂ ∈ Iprev \ F' := Finset.mem_coe.mp hx₂
        dsimp only [fSub] at hEq
        simp only [hx₁', hx₂', ↓reduceDIte] at hEq
        have hm₁ := (Classical.choose_spec (hex_bad x₁ hx₁')).2
        have hm₂ := (Classical.choose_spec (hex_bad x₂ hx₂')).2
        rw [hEq] at hm₁
        by_contra hne
        have h1 := (ell_eq_of_mem_interestingSet hroot hLprev_ge1 (Finset.mem_sdiff.mp hx₁').1).1
        have h2 := (ell_eq_of_mem_interestingSet hroot hLprev_ge1 (Finset.mem_sdiff.mp hx₂').1).1
        exact Finset.disjoint_left.mp
          (predSubtree_disjoint (L_lo := L (i - 1)) (L_hi := L i) h1 h2 hne) hm₁ hm₂
      have hsdiff_le : (Iprev \ F').card ≤ (dispHalfSet C v w (L i)).card :=
        Finset.card_le_card_of_injOn fSub hfSub_maps hfSub_inj
      have hD_lt : (dispHalfSet C v w (L i)).card < 2 * g i := by
        have h1 := hclean i (Finset.mem_Icc.mpr ⟨by omega, hiM⟩)
        have h2 := two_mul_dispEdgeCount C v w (L i)
        omega
      have hF'_sub : F' ⊆ Iprev := Finset.filter_subset _ Iprev
      have hadd := Finset.card_sdiff_add_card_eq_card hF'_sub
      have hnat : Iprev.card ≤ F'.card + 2 * g i := by omega
      have hreal : (Iprev.card : ℝ) ≤ (F'.card : ℝ) + 2 * (g i : ℝ) := by exact_mod_cast hnat
      linarith
    let layerOf : Fin n → Finset (Fin n) := fun x ↦
      (predSubtree C v w x (L i)).filter fun y ↦ predIter C v w (k - L (i - 1)) y = some x
    have hlayer : ∀ x ∈ F',
        (layerOf x).card = (Δ - 1) ^ (k - L (i - 1)) ∧ layerOf x ⊆ interestingSet C v w root k := by
      intro x hx
      obtain ⟨hxI, hx_clean⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_edist, hx_int⟩ := mem_interestingSet.mp hxI
      have hx_ell := (ell_eq_of_mem_interestingSet hroot hLprev_ge1 hxI).1
      have hres := clean_subtree_layer_card_and_subset hroot hLprev_ge1 hLprev_le hx_edist hx_ell
        hx_int hx_clean (k - L (i - 1)) (by omega)
      have hkeq : L (i - 1) + (k - L (i - 1)) = k := by omega
      rw [hkeq] at hres
      exact hres
    have hdisj : Set.PairwiseDisjoint (F' : Set (Fin n)) layerOf := by
      intro x₁ hx₁ x₂ hx₂ hne
      dsimp only [Function.onFun]
      have h1 := (ell_eq_of_mem_interestingSet hroot hLprev_ge1 (Finset.mem_filter.mp hx₁).1).1
      have h2 := (ell_eq_of_mem_interestingSet hroot hLprev_ge1 (Finset.mem_filter.mp hx₂).1).1
      exact (predSubtree_disjoint (L_lo := L (i - 1)) (L_hi := L i) h1 h2 hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : F'.biUnion layerOf ⊆ interestingSet C v w root k :=
      Finset.biUnion_subset.mpr fun x hx ↦ (hlayer x hx).2
    have hcard_nat : F'.card * (Δ - 1) ^ (k - L (i - 1)) ≤ (interestingSet C v w root k).card := by
      calc F'.card * (Δ - 1) ^ (k - L (i - 1))
          = ∑ x ∈ F', (layerOf x).card := by
            rw [Finset.sum_const_nat fun x hx ↦ (hlayer x hx).1]
        _ = (F'.biUnion layerOf).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (interestingSet C v w root k).card := Finset.card_le_card hsub
    calc (((Iprev.card : ℝ) - 2 * (g i : ℝ)) * (((Δ - 1 : ℕ) : ℝ) ^ (k - L (i - 1))))
        ≤ (F'.card : ℝ) * (((Δ - 1 : ℕ) : ℝ) ^ (k - L (i - 1))) := by gcongr
      _ ≤ ((interestingSet C v w root k).card : ℝ) := by exact_mod_cast hcard_nat
  intro i
  induction i with
  | zero => intro hi; exfalso; have := (Finset.mem_Icc.mp hi).1; omega
  | succ m ih =>
    intro hi
    obtain ⟨_, hiM⟩ := Finset.mem_Icc.mp hi
    by_cases hm0 : m = 0
    · subst hm0
      intro k hk
      have hIcc : Finset.Icc 2 1 = ∅ := by decide
      rw [hIcc, Finset.sum_empty, sub_zero]
      exact_mod_cast hstage1 k hk
    · intro k hk
      obtain ⟨hk1, hkLm⟩ := Finset.mem_Icc.mp hk
      have hIcc_split : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm1_nmem : m + 1 ∉ Finset.Icc 2 m := by simp
      have hsum_split :
          ∑ j ∈ Finset.Icc 2 (m + 1),
              (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1)) =
          (∑ j ∈ Finset.Icc 2 m,
              (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1))) +
            (2 * (g (m + 1) : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)) := by
        rw [hIcc_split, Finset.sum_insert hm1_nmem, add_comm]
        simp
      have hm_mem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      by_cases hkle : k ≤ L m
      · have hprev := ih hm_mem k (Finset.mem_Icc.mpr ⟨hk1, hkle⟩)
        refine le_trans ?_ hprev
        rw [hsum_split]
        have hnn : 0 ≤ (2 * (g (m + 1) : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)) := by positivity
        have hpow_nn : 0 ≤ (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by positivity
        nlinarith
      · have hLm_ge1 : 1 ≤ L m := hL1.trans (hLmono 1 m le_rfl (by omega) (by omega))
        have hprev := ih hm_mem (L m) (Finset.mem_Icc.mpr ⟨hLm_ge1, le_rfl⟩)
        have hst := hstep (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hiM⟩) k
          (Finset.mem_Icc.mpr ⟨by rw [Nat.add_sub_cancel]; omega, hkLm⟩)
        simp only [Nat.add_sub_cancel] at hst
        have hbase_pos : (0 : ℝ) < (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)) := by
          have : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
          positivity
        have hpow_mul : (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)) * (((Δ - 1 : ℕ) : ℝ) ^ (k - L m)) =
            (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
          rw [← pow_add]; congr 1; omega
        refine le_trans ?_ hst
        rw [hsum_split]
        have halg : ((((Δ - 2 : ℕ) : ℝ) -
              ((∑ j ∈ Finset.Icc 2 m,
                  (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1))) +
                (2 * (g (m + 1) : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)))) *
              (((Δ - 1 : ℕ) : ℝ) ^ (k - 1))) =
            ((((Δ - 2 : ℕ) : ℝ) -
              ∑ j ∈ Finset.Icc 2 m,
                (2 * (g j : ℝ)) / (((Δ - 1 : ℕ) : ℝ) ^ (L (j - 1) - 1))) *
              (((Δ - 1 : ℕ) : ℝ) ^ (L m - 1)) - 2 * (g (m + 1) : ℝ)) *
              (((Δ - 1 : ℕ) : ℝ) ^ (k - L m)) := by
          rw [← hpow_mul]
          field_simp [hbase_pos.ne']
          ring
        rw [halg]
        gcongr

/-- Unified parameterized Lemma 5 (`\label{lem:number-interesting}` + Remark 1). -/
theorem lemma_number_interesting_param {Δ : ℕ} (hΔ : 3 ≤ Δ) (S : DispParamSpec)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ∃ k ∈ Finset.Icc 1 (⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ + 2),
            ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) ≤
              (((Δ - 2 : ℕ) : ℝ) - η) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1))}).toReal ≤
        ε / (n : ℝ) ^ 2 := by
  obtain ⟨hmono, hg1, hp1, hp2, hp3⟩ := lemma_dispensable_param hΔ S
  let δ : ℝ := η / (4 * ((Δ - 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by
    have : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
    positivity
  filter_upwards [hmono, hp1 δ hδ, hp2, hp3 ε hε] with n hmn hp1n hp2n hp3n heven _ v w
  obtain ⟨hM2, hL1, hmon⟩ := hmn
  refine le_trans ?_ (hp3n heven v w)
  classical
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro C hC
  obtain ⟨hvw, k, hk, hle⟩ := (Finset.mem_filter.mp hC).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Set.mem_ofPred_eq]
  by_contra hclean
  push Not at hclean
  have hLmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ dispLevelsM n →
      dispSeqL Δ S.D_f n i ≤ dispSeqL Δ S.D_f n j :=
    fun i j hi hij hjM ↦ (hmon i j hi hij hjM).2.2
  have hbound := card_interestingSet_union_of_clean hΔ hvw (by omega : 1 ≤ dispLevelsM n)
    (dispSeqG S.D_g n) (dispSeqL Δ S.D_f n) (hg1 n) hL1 hLmono hclean
    (dispLevelsM n) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) k
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hp2n⟩)
  have hsum_le :
      ∑ j ∈ Finset.Icc 2 (dispLevelsM n),
        (2 * (dispSeqG S.D_g n j : ℝ)) /
          (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1)) ≤ η / 2 := by
    have hterm : ∀ j ∈ Finset.Icc 2 (dispLevelsM n),
        (2 * (dispSeqG S.D_g n j : ℝ)) /
          (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1)) ≤
        (η / 2) / (dispLevelsM n : ℝ) := by
      intro j hj
      have h1 := hp1n j hj
      have hLprev : 1 ≤ dispSeqL Δ S.D_f n (j - 1) :=
        hL1.trans (hLmono 1 (j - 1) le_rfl (by have := (Finset.mem_Icc.mp hj).1; omega)
          (by have := (Finset.mem_Icc.mp hj).2; omega))
      have hpow_eq : (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1))) =
          (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1)) * ((Δ - 1 : ℕ) : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hLprev]
      have hbase_pos : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
      have hpow_pos : (0 : ℝ) < (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1)) := by
        positivity
      calc (2 * (dispSeqG S.D_g n j : ℝ)) /
            (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1))
          ≤ (2 * (δ * (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1))) /
              (dispLevelsM n : ℝ))) /
            (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1)) := by gcongr
        _ = (η / 2) / (dispLevelsM n : ℝ) := by
            rw [hpow_eq]; dsimp only [δ]; field_simp [hbase_pos.ne', hpow_pos.ne']; ring
    calc ∑ j ∈ Finset.Icc 2 (dispLevelsM n),
            (2 * (dispSeqG S.D_g n j : ℝ)) /
              (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1))
        ≤ ∑ _j ∈ Finset.Icc 2 (dispLevelsM n), (η / 2) / (dispLevelsM n : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 (dispLevelsM n)).card : ℝ) * ((η / 2) / (dispLevelsM n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (dispLevelsM n : ℝ) * ((η / 2) / (dispLevelsM n : ℝ)) := by
          have hcard : (Finset.Icc 2 (dispLevelsM n)).card ≤ dispLevelsM n := by
            rw [Nat.card_Icc]; omega
          gcongr
      _ = η / 2 := mul_div_cancel₀ _ (by exact_mod_cast (by omega : dispLevelsM n ≠ 0))
  have hpow_pos : (0 : ℝ) < (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
    have : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
    positivity
  have hstrict : (((Δ - 2 : ℕ) : ℝ) - η) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) <
      (((Δ - 2 : ℕ) : ℝ) -
        ∑ j ∈ Finset.Icc 2 (dispLevelsM n),
          (2 * (dispSeqG S.D_g n j : ℝ)) /
            (((Δ - 1 : ℕ) : ℝ) ^ (dispSeqL Δ S.D_f n (j - 1) - 1))) *
        (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
    gcongr; linarith
  linarith

/-- **Lemma 5 (`\label{lem:number-interesting}`, `main.tex:402-407`)**: for every `Δ ≥ 3`,
`η > 0`, `ε > 0`, eventually for every `n` with `Even (Δ * n)` and every pair `{v, w}`,
the probability that `δ(v, w) ≥ 2` and some `k ∈ [1, ⌈log_{Δ-1}(3n / log2 n)⌉ + 2]` has
`|I_k(v) ∪ I_k(w)| ≤ (Δ - 2 - η)(Δ - 1)^(k - 1)` is at most `ε / n^2`. -/
theorem lemma_number_interesting {Δ : ℕ} (hΔ : 3 ≤ Δ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ∃ k ∈ Finset.Icc 1
              (⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / log2 (n : ℝ))⌉₊ + 2),
            ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) ≤
              (((Δ - 2 : ℕ) : ℝ) - η) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1))}).toReal ≤
        ε / (n : ℝ) ^ 2 := by
  simpa only [paperDispSpec_B] using lemma_number_interesting_param hΔ paperDispSpec hη hε

/-- **Remark 1 Lemma 5 (`\label{remark:extra-work}`, `main.tex:681-682`)**. -/
theorem lemma_number_interesting_remark {Δ : ℕ} (hΔ : 3 ≤ Δ) {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ∃ k ∈ Finset.Icc 1
              (⌈Real.logb ((Δ - 1 : ℕ) : ℝ)
                ((3 : ℝ) * (n : ℝ) / (log2 (log2 (n : ℝ))) ^ (2 + ε))⌉₊ + 2),
            ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) ≤
              (((Δ - 2 : ℕ) : ℝ) - η) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1))}).toReal ≤
        δ / (n : ℝ) ^ 2 := by
  simpa only [remarkDispSpec_B hε] using
    lemma_number_interesting_param hΔ (remarkDispSpec hε) hη hδ

end InterestingCount

/-! ### Structural Lemma (`\label{lem:Fvw}`, `main.tex:344-350, 630-639`) and Remark 1 -/

section StructuralLemmaMain

/-- Parameterized Structural Lemma: from `lemma_number_interesting_param` + Lemma 4. -/
theorem structural_lemma_param {Δ : ℕ} (hΔ : 3 ≤ Δ) (S : DispParamSpec) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ((distinguishers C.toSimpleGraph v w).card : ℝ) ≤
            (3 : ℝ) * (n : ℝ) / S.B n}).toReal ≤
        ε / (n : ℝ) ^ 2 := by
  have hbase_gt : (1 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < Δ - 1)
  have hbase_pos : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by linarith
  have hni := lemma_number_interesting_param hΔ S (η := 1 / 4) (by norm_num) hε
  filter_upwards [hni, S.hB_pos, eventually_ge_atTop (2 : ℕ)] with n hnin hBp hn2 heven _ v w
  refine le_trans ?_ (hnin heven v w)
  classical
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro C hC
  obtain ⟨hvw, hD_le⟩ := (Finset.mem_filter.mp hC).2
  let k : ℕ := ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ + 2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, k,
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
  have hsub : interestingSet C v w v k ∪ interestingSet C v w w k ⊆
      distinguishers C.toSimpleGraph v w :=
    interestingSet_union_subset_distinguishers hvw (by omega)
  have hcard_le : ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) ≤
      (3 : ℝ) * (n : ℝ) / S.B n :=
    (by exact_mod_cast Finset.card_le_card hsub :
      ((interestingSet C v w v k ∪ interestingSet C v w w k).card : ℝ) ≤
        ((distinguishers C.toSimpleGraph v w).card : ℝ)).trans hD_le
  have hpow_ge : ((Δ - 1 : ℕ) : ℝ) * ((3 : ℝ) * (n : ℝ) / S.B n) ≤
      (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
    have hk1 : k - 1 = ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ + 1 := by omega
    rw [hk1, pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hbase_pos.le
    have h3nB_pos : (0 : ℝ) < (3 : ℝ) * (n : ℝ) / S.B n := by positivity
    calc (3 : ℝ) * (n : ℝ) / S.B n
        = ((Δ - 1 : ℕ) : ℝ) ^ (Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)) :=
          (Real.rpow_logb hbase_pos hbase_gt.ne' h3nB_pos).symm
      _ ≤ ((Δ - 1 : ℕ) : ℝ) ^
            (⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_gt.le (Nat.le_ceil _)
      _ = (((Δ - 1 : ℕ) : ℝ) ^
            ⌈Real.logb ((Δ - 1 : ℕ) : ℝ) ((3 : ℝ) * (n : ℝ) / S.B n)⌉₊) :=
          Real.rpow_natCast _ _
  have hcoeff : (1 : ℝ) ≤ (((Δ - 2 : ℕ) : ℝ) - 1 / 4) * ((Δ - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ - 2)
    have h2 : (2 : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ Δ - 1)
    nlinarith
  have hge : (3 : ℝ) * (n : ℝ) / S.B n ≤
      (((Δ - 2 : ℕ) : ℝ) - 1 / 4) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
    have h3nB_nn : (0 : ℝ) ≤ (3 : ℝ) * (n : ℝ) / S.B n := by positivity
    calc (3 : ℝ) * (n : ℝ) / S.B n
        = 1 * ((3 : ℝ) * (n : ℝ) / S.B n) := (one_mul _).symm
      _ ≤ ((((Δ - 2 : ℕ) : ℝ) - 1 / 4) * ((Δ - 1 : ℕ) : ℝ)) *
            ((3 : ℝ) * (n : ℝ) / S.B n) := by gcongr
      _ = (((Δ - 2 : ℕ) : ℝ) - 1 / 4) *
            (((Δ - 1 : ℕ) : ℝ) * ((3 : ℝ) * (n : ℝ) / S.B n)) := by ring
      _ ≤ (((Δ - 2 : ℕ) : ℝ) - 1 / 4) * (((Δ - 1 : ℕ) : ℝ) ^ (k - 1)) := by
          have hnn : (0 : ℝ) ≤ ((Δ - 2 : ℕ) : ℝ) - 1 / 4 := by
            have : (1 : ℝ) ≤ ((Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ - 2)
            linarith
          exact mul_le_mul_of_nonneg_left hpow_ge hnn
  exact hcard_le.trans hge

/-- **Structural Lemma (`\label{lem:Fvw}`, `main.tex:344-350`)**: for `Δ ≥ 3`, any `ε > 0`,
and all sufficiently large `n` with `Even (Δ * n)`, for every vertex pair `{v, w}` in a uniformly
random configuration `C : Config n Δ`,
`P[δ(v, w) ≥ 2 ∧ |D(v, w)| ≤ 3 * n / log2 n] ≤ ε / n^2` (i.e. `o(n⁻²)`). -/
theorem structural_lemma {Δ : ℕ} (hΔ : 3 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ((distinguishers C.toSimpleGraph v w).card : ℝ) ≤
            (3 : ℝ) * (n : ℝ) / log2 (n : ℝ)}).toReal ≤
        ε / (n : ℝ) ^ 2 := by
  simpa only [paperDispSpec_B] using structural_lemma_param hΔ paperDispSpec hε

/-- **Remark 1 Structural Lemma (`\label{remark:extra-work}`, `main.tex:678-685`)**: for `Δ ≥ 3`,
any `ε > 0`, and any `δ > 0`, eventually
`P[δ(v, w) ≥ 2 ∧ |D(v, w)| ≤ 3 n / (log2 (log2 n))^(2 + ε)] ≤ δ / n^2`. -/
theorem structural_lemma_remark {Δ : ℕ} (hΔ : 3 ≤ Δ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (Config n Δ)] (v w : Fin n),
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | 2 ≤ C.toSimpleGraph.edist v w ∧
          ((distinguishers C.toSimpleGraph v w).card : ℝ) ≤
            (3 : ℝ) * (n : ℝ) / (log2 (log2 (n : ℝ))) ^ (2 + ε)}).toReal ≤
        δ / (n : ℝ) ^ 2 := by
  simpa only [remarkDispSpec_B hε] using structural_lemma_param hΔ (remarkDispSpec hε) hδ

end StructuralLemmaMain

end Papers.arxiv_2112_04549
