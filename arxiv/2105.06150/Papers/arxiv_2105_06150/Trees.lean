module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06150.PathsGrids
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Complete Binary Trees and 3-Branch Obstruction (Section 4.2)

This module formalizes the general 3-branch unclearability theorem and the complete binary tree
benchmark family of Section 4.2 (Table 3, `main.tex:979–1030`), proving exact clearing move counts
for `D ≤ L`, `(D, L) = (3, 2)`, `(D, L) = (3, 1)`, the unclearability (`∞`) of `(D, L) = (4, 1)`,
and the `2^16 = 65,536` invisible-component state blowup at the root of `(D, L) = (4, 3)`.

## Main definitions

- `Papers.arxiv_2105_06150.completeBinaryTree`: complete binary tree of depth `D` on
  `Fin (2 ^ (D + 1) - 1)` in 0-indexed heap order (`parent(v) = (v - 1) / 2`).
- `Papers.arxiv_2105_06150.cbtDist`: computable exact tree distance on `completeBinaryTree D`.

## Main results

- `Papers.arxiv_2105_06150.not_isClearable_of_three_branches`: general 3-branch cut-vertex
  obstruction preventing any single-searcher clearing schedule (`minClearingMoves = ⊤`).
- `Papers.arxiv_2105_06150.completeBinaryTree_edist`: exact distance formula
  `(completeBinaryTree D).edist u v = cbtDist u.val v.val`.
- `Papers.arxiv_2105_06150.completeBinaryTree_minClearingMoves_zero`: `0`-move clearing whenever
  `D ≤ L` under both sequential and concurrent dynamics (all `0` entries of Table 3).
- `Papers.arxiv_2105_06150.completeBinaryTree3_L2_minClearingMoves`: exact Table 3 value `2` for
  `D = 3, L = 2`.
- `Papers.arxiv_2105_06150.completeBinaryTree3_L1_minClearingMoves`: exact Table 3 value `8` for
  `D = 3, L = 1`.
- `Papers.arxiv_2105_06150.completeBinaryTree4_L1_not_clearable`: exact Table 3 value `∞`
  (`lvgsAlgorithm = none`) for `D = 4, L = 1`.
- `Papers.arxiv_2105_06150.completeBinaryTree4_L3_root_invisibleComp_card`: exact `16` invisible
  components and `2^16 = 65536` root states for `D = 4, L = 3` (`main.tex:994–997`).
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph

universe u

/-! ### General 3-Branch Obstruction Theorem -/

private theorem walk_hits_cut_of_separated {V : Type u} {G : SimpleGraph V} {S : Set V} {c : V}
    (hsep : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S ∨ v = c)
    {x y : V} (hx : x ∉ S) (hy : y ∈ S) (p : G.Walk x y) :
    ∃ p₁ : G.Walk x c, p₁.length ≤ p.length := by
  induction p with
  | nil => exact absurd hy hx
  | @cons a b d hadj q ih =>
    by_cases hb : b ∈ S
    · have hba : a ∈ S ∨ a = c := hsep b a hadj.symm hb
      rcases hba with ha | rfl
      · exact absurd ha hx
      · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p₁, hp₁⟩ := ih hb hy
      exact ⟨.cons hadj p₁, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private theorem edist_cut_le_of_separated {V : Type u} {G : SimpleGraph V} {S : Set V} {c : V}
    (hsep : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S ∨ v = c)
    {x y : V} (hx : x ∉ S) (hy : y ∈ S) :
    G.edist x c ≤ G.edist x y := by
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨p₁, hp₁⟩ := walk_hits_cut_of_separated hsep hx hy p
  exact (G.edist_le p₁).trans (Nat.cast_le.2 hp₁)

/-- **General 3-Branch Obstruction Theorem**:
If `c` is a cut vertex of `G` separating three pairwise disjoint branches `B 0, B 1, B 2`, each
connected to `c` inside `{c} ∪ B i` and each containing a deep vertex `ℓ i` at distance at least
`2 * L + 1` from `c`, then a single searcher with visibility range `L` cannot clear `G`
(`minClearingMoves = ⊤`). -/
theorem not_isClearable_of_three_branches {V : Type u} (G : SimpleGraph V) (L : ℕ)
    (c : V) (B : Fin 3 → Set V) (ℓ : Fin 3 → V)
    (hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j))
    (hsep : ∀ i : Fin 3, ∀ u v : V, G.Adj u v → u ∈ B i → v ∈ B i ∨ v = c)
    (hconn : ∀ i : Fin 3, ∀ w : V, (hw : w ∈ B i) →
      (G.induce (insert c (B i))).Reachable
        ⟨c, Set.mem_insert c (B i)⟩ ⟨w, Set.mem_insert_of_mem c hw⟩)
    (hℓ_mem : ∀ i : Fin 3, ℓ i ∈ B i)
    (hℓ_dist : ∀ i : Fin 3, ((2 * L + 1 : ℕ) : ℕ∞) ≤ G.edist c (ℓ i)) :
    ¬ IsClearable G (distanceVisibility G L) 1 ∧
      minClearingMoves G (distanceVisibility G L) 1 = ⊤ := by
  have hstep : ∀ (d : ContaminationVec V) (u : ControlVec V 1),
      (∃ i j : Fin 3, i ≠ j ∧ d (ℓ i) = true ∧ d (ℓ j) = true) →
      ∃ i j : Fin 3, i ≠ j ∧
        evolveDirtyInf G (distanceVisibility G L) d u (ℓ i) = true ∧
        evolveDirtyInf G (distanceVisibility G L) d u (ℓ j) = true := by
    intro d u ⟨i₀, j₀, hij₀, hdi₀, hdj₀⟩
    let x := u 0
    by_cases hcx : G.edist c x ≤ (L : ℕ∞)
    · have hnot_vis : ∀ i : Fin 3, ℓ i ∈ (visibleSet (distanceVisibility G L) u)ᶜ := by
        intro i
        rw [mem_compl_visibleSet_iff]
        intro k
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [distanceVisibility_apply_eq_false_iff]
        have htri : G.edist c (ℓ i) ≤ G.edist c x + G.edist x (ℓ i) := G.edist_triangle
        have hge := hℓ_dist i
        cases hed : G.edist x (ℓ i) with
        | top => exact ENat.natCast_lt_top L
        | coe m =>
          cases hcd : G.edist c x with
          | top => rw [hcd] at hcx; exact absurd hcx (by simp)
          | coe a =>
            rw [hed, hcd] at htri
            rw [hcd] at hcx
            have ha : a ≤ L := Nat.cast_le.1 hcx
            have hle : ((2 * L + 1 : ℕ) : ℕ∞) ≤ ((a + m : ℕ) : ℕ∞) := by
              simpa [Nat.cast_add] using hge.trans htri
            have hle' : 2 * L + 1 ≤ a + m := Nat.cast_le.1 hle
            exact Nat.cast_lt.2 (by omega)
      refine ⟨i₀, j₀, hij₀, ?_, ?_⟩
      · exact (evolveDirtyInf_eq_true_iff G _ d u (ℓ i₀)).2
          ⟨hnot_vis i₀, ℓ i₀, hnot_vis i₀, hdi₀, .refl _⟩
      · exact (evolveDirtyInf_eq_true_iff G _ d u (ℓ j₀)).2
          ⟨hnot_vis j₀, ℓ j₀, hnot_vis j₀, hdj₀, .refl _⟩
    · have hcx_gt : (L : ℕ∞) < G.edist x c := by
        rw [SimpleGraph.edist_comm]
        exact lt_of_not_ge hcx
      have hpair : ∃ a b : Fin 3, a ≠ b ∧ x ∉ B a ∧ x ∉ B b := by
        by_cases h0 : x ∈ B 0
        · refine ⟨1, 2, by decide, ?_, ?_⟩
          · exact Set.disjoint_left.1 (hdisj 0 1 (by decide)) h0
          · exact Set.disjoint_left.1 (hdisj 0 2 (by decide)) h0
        · by_cases h1 : x ∈ B 1
          · exact ⟨0, 2, by decide, h0, Set.disjoint_left.1 (hdisj 1 2 (by decide)) h1⟩
          · exact ⟨0, 1, by decide, h0, h1⟩
      obtain ⟨a, b, hab, hxa, hxb⟩ := hpair
      have hc_invis : c ∈ (visibleSet (distanceVisibility G L) u)ᶜ := by
        rw [mem_compl_visibleSet_iff]
        intro k
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [distanceVisibility_apply_eq_false_iff]
        exact hcx_gt
      have hsub_invis : ∀ i : Fin 3, x ∉ B i →
          insert c (B i) ⊆ (visibleSet (distanceVisibility G L) u)ᶜ := by
        intro i hxi w hw
        rcases Set.mem_insert_iff.1 hw with rfl | hwB
        · exact hc_invis
        · rw [mem_compl_visibleSet_iff]
          intro k
          have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          rw [distanceVisibility_apply_eq_false_iff]
          exact hcx_gt.trans_le (edist_cut_le_of_separated (hsep i) hxi hwB)
      have hreach_c : ∀ i : Fin 3, (hxi : x ∉ B i) →
          (G.induce (visibleSet (distanceVisibility G L) u)ᶜ).Reachable
            ⟨c, hc_invis⟩ ⟨ℓ i, hsub_invis i hxi (Set.mem_insert_of_mem c (hℓ_mem i))⟩ := by
        intro i hxi
        obtain ⟨p⟩ := hconn i (ℓ i) (hℓ_mem i)
        let f : G.induce (insert c (B i)) →g
            G.induce (visibleSet (distanceVisibility G L) u)ᶜ :=
          ⟨fun v ↦ ⟨v.1, hsub_invis i hxi v.2⟩, fun hadj ↦ hadj⟩
        exact ⟨p.map f⟩
      have hdirty_ab : d (ℓ a) = true ∨ d (ℓ b) = true := by
        by_cases ha : a = i₀
        · exact Or.inl (ha ▸ hdi₀)
        · by_cases ha' : a = j₀
          · exact Or.inl (ha' ▸ hdj₀)
          · by_cases hb : b = i₀
            · exact Or.inr (hb ▸ hdi₀)
            · have hb' : b = j₀ := by
                fin_cases a <;> fin_cases b <;> fin_cases i₀ <;> fin_cases j₀ <;> simp_all
              exact Or.inr (hb' ▸ hdj₀)
      have hra := hreach_c a hxa
      have hrb := hreach_c b hxb
      have hℓa_c := hsub_invis a hxa (Set.mem_insert_of_mem c (hℓ_mem a))
      have hℓb_c := hsub_invis b hxb (Set.mem_insert_of_mem c (hℓ_mem b))
      refine ⟨a, b, hab, ?_, ?_⟩
      · rcases hdirty_ab with hda | hdb
        · exact (evolveDirtyInf_eq_true_iff _ _ _ _ _).2 ⟨hℓa_c, ℓ a, hℓa_c, hda, .refl _⟩
        · exact (evolveDirtyInf_eq_true_iff _ _ _ _ _).2
            ⟨hℓa_c, ℓ b, hℓb_c, hdb, hrb.symm.trans hra⟩
      · rcases hdirty_ab with hda | hdb
        · exact (evolveDirtyInf_eq_true_iff _ _ _ _ _).2
            ⟨hℓb_c, ℓ a, hℓa_c, hda, hra.symm.trans hrb⟩
        · exact (evolveDirtyInf_eq_true_iff _ _ _ _ _).2 ⟨hℓb_c, ℓ b, hℓb_c, hdb, .refl _⟩
  have hrun_inv : ∀ (u : List (ControlVec V 1)) (z : SearchState V 1),
      (∃ i j : Fin 3, i ≠ j ∧ z.dirtyVec (ℓ i) = true ∧ z.dirtyVec (ℓ j) = true) →
      ∃ i j : Fin 3, i ≠ j ∧
        (runScheduleInf G (distanceVisibility G L) z u).dirtyVec (ℓ i) = true ∧
        (runScheduleInf G (distanceVisibility G L) z u).dirtyVec (ℓ j) = true := by
    intro u
    induction u with
    | nil => intro z hz; simpa using hz
    | cons a us ih =>
      intro z hz
      rw [runScheduleInf_cons]
      apply ih
      rw [evolveStateInf_eq, SearchState.dirtyVec_placed]
      exact hstep z.dirtyVec a hz
  have hnc : ¬ IsClearable G (distanceVisibility G L) 1 := by
    rw [isClearable_iff]
    rintro ⟨u, hu⟩
    rw [isClearingSchedule_iff] at hu
    have hinit0 : (SearchState.init : SearchState V 1).dirtyVec (ℓ 0) = true := by
      rw [SearchState.dirtyVec_init]; exact allDirty_apply _
    have hinit1 : (SearchState.init : SearchState V 1).dirtyVec (ℓ 1) = true := by
      rw [SearchState.dirtyVec_init]; exact allDirty_apply _
    obtain ⟨i, _, _, hdi, _⟩ := hrun_inv u .init ⟨0, 1, by decide, hinit0, hinit1⟩
    cases hz : runScheduleInf G (distanceVisibility G L) .init u with
    | init => exact SearchState.isClear_init (hz ▸ hu.2)
    | placed x d =>
      have hfalse := (SearchState.isClear_placed_iff x d).1 (hz ▸ hu.2) (ℓ i)
      rw [hz, SearchState.dirtyVec_placed] at hdi
      simp [hfalse] at hdi
  refine ⟨hnc, ?_⟩
  rw [eq_top_iff, le_minClearingMoves_iff]
  intro u hu
  exact absurd ((isClearable_iff _ _ _).2 ⟨u, hu⟩) hnc

/-! ### Section 4.2: Complete Binary Trees and Exact Tree Distance -/

/-- Complete binary tree of depth `D` on `2^(D + 1) - 1` vertices (0-indexed heap numbering:
parent of `v > 0` is `(v - 1) / 2`, so vertex `k` corresponds to 1-indexed vertex `k + 1` in
`main.tex`). -/
def completeBinaryTree (D : ℕ) : SimpleGraph (Fin (2 ^ (D + 1) - 1)) where
  Adj u v := (0 < v.val ∧ (v.val - 1) / 2 = u.val) ∨ (0 < u.val ∧ (u.val - 1) / 2 = v.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨hp, heq⟩ | ⟨hp, heq⟩ <;> omega⟩

/-- Adjacency characterization of `completeBinaryTree D`. -/
theorem completeBinaryTree_adj_iff (D : ℕ) (u v : Fin (2 ^ (D + 1) - 1)) :
    (completeBinaryTree D).Adj u v ↔
      (0 < v.val ∧ (v.val - 1) / 2 = u.val) ∨ (0 < u.val ∧ (u.val - 1) / 2 = v.val) := by
  rfl

instance instDecidableRelCompleteBinaryTree (D : ℕ) :
    DecidableRel (completeBinaryTree D).Adj := fun u v ↦
  decidable_of_iff _ (completeBinaryTree_adj_iff D u v).symm

/-- Fuel-bounded auxiliary recursion for computable tree distance on `completeBinaryTree`. -/
@[expose] def cbtDistAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, u, v =>
    if u = v then 0
    else if u < v then cbtDistAux n u ((v - 1) / 2) + 1
    else cbtDistAux n ((u - 1) / 2) v + 1

/-- Computable exact tree distance between heap-indexed nodes `u, v : ℕ` in a complete binary
tree. -/
@[expose] def cbtDist (u v : ℕ) : ℕ := cbtDistAux (u + v) u v

private theorem cbtDistAux_self (k u : ℕ) : cbtDistAux k u u = 0 := by
  cases k with
  | zero => rfl
  | succ n => simp [cbtDistAux]

private theorem cbtDistAux_eq_cbtDist : ∀ (k u v : ℕ), u + v ≤ k →
    cbtDistAux k u v = cbtDist u v := by
  intro k u v hk
  induction hn : u + v using Nat.strong_induction_on generalizing k u v with
  | ind s ih =>
    by_cases huv : u = v
    · subst huv
      rw [cbtDist, cbtDistAux_self, cbtDistAux_self]
    · have hs_pos : 0 < u + v := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u + v ≠ 0)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [cbtDist, hm, cbtDistAux, cbtDistAux]
      by_cases hlt : u < v
      · simp only [huv, hlt, ↓reduceIte]
        have hlt_s : u + (v - 1) / 2 < s := by omega
        rw [ih _ hlt_s n u ((v - 1) / 2) (by omega) rfl,
          ih _ hlt_s m u ((v - 1) / 2) (by omega) rfl]
      · simp only [huv, hlt, ↓reduceIte]
        have hlt_s : (u - 1) / 2 + v < s := by omega
        rw [ih _ hlt_s n ((u - 1) / 2) v (by omega) rfl,
          ih _ hlt_s m ((u - 1) / 2) v (by omega) rfl]

/-- Tree distance from a vertex to itself is `0`. -/
theorem cbtDist_self (u : ℕ) : cbtDist u u = 0 := cbtDistAux_self _ u

/-- Recurrence for `cbtDist` when `u < v`. -/
theorem cbtDist_of_lt {u v : ℕ} (h : u < v) :
    cbtDist u v = cbtDist u ((v - 1) / 2) + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u + v ≠ 0)
  rw [cbtDist, hm, cbtDistAux]
  have hne : u ≠ v := by omega
  simp only [hne, h, ↓reduceIte]
  rw [cbtDistAux_eq_cbtDist m u ((v - 1) / 2) (by omega)]

/-- Recurrence for `cbtDist` when `v < u`. -/
theorem cbtDist_of_gt {u v : ℕ} (h : v < u) :
    cbtDist u v = cbtDist ((u - 1) / 2) v + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u + v ≠ 0)
  rw [cbtDist, hm, cbtDistAux]
  have hne : u ≠ v := by omega
  have hnotlt : ¬ u < v := by omega
  simp only [hne, hnotlt, ↓reduceIte]
  rw [cbtDistAux_eq_cbtDist m ((u - 1) / 2) v (by omega)]

/-- Symmetry of `cbtDist`. -/
theorem cbtDist_comm (u v : ℕ) : cbtDist u v = cbtDist v u := by
  induction hn : u + v using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hlt : u < v
      · rw [cbtDist_of_lt hlt, cbtDist_of_gt hlt]
        have := ih (u + (v - 1) / 2) (by omega) u ((v - 1) / 2) rfl
        omega
      · have hgt : v < u := by omega
        rw [cbtDist_of_gt hgt, cbtDist_of_lt hgt]
        have := ih ((u - 1) / 2 + v) (by omega) ((u - 1) / 2) v rfl
        omega

/-- Moving to a parent changes `cbtDist` by at most `1`. -/
theorem cbtDist_parent_step (u v : ℕ) (hv : 0 < v) :
    cbtDist u v ≤ cbtDist u ((v - 1) / 2) + 1 ∧ cbtDist u ((v - 1) / 2) ≤ cbtDist u v + 1 := by
  induction hn : u + v using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases huv : u = v
    · subst huv
      have hp : (u - 1) / 2 < u := by omega
      have h1 : cbtDist u ((u - 1) / 2) = 1 := by
        rw [cbtDist_of_gt hp, cbtDist_self]
      rw [cbtDist_self, h1]
      omega
    · by_cases hlt : u < v
      · rw [cbtDist_of_lt hlt]
        omega
      · have hgt : v < u := by omega
        have hgt2 : (v - 1) / 2 < u := by omega
        rw [cbtDist_of_gt hgt, cbtDist_of_gt hgt2]
        have hih := ih ((u - 1) / 2 + v) (by omega) ((u - 1) / 2) v hv rfl
        omega

private theorem completeBinaryTree_walk_length_ge_cbtDist {D : ℕ}
    {u v : Fin (2 ^ (D + 1) - 1)} (p : (completeBinaryTree D).Walk u v) :
    cbtDist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp [cbtDist_self]
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rw [completeBinaryTree_adj_iff] at hadj
    have hstep : cbtDist a.val c.val ≤ cbtDist b.val c.val + 1 := by
      rcases hadj with ⟨hb, hba⟩ | ⟨ha, hab⟩
      · rw [cbtDist_comm a.val c.val, cbtDist_comm b.val c.val, ← hba]
        exact (cbtDist_parent_step c.val b.val hb).2
      · rw [cbtDist_comm a.val c.val, cbtDist_comm b.val c.val, ← hab]
        exact (cbtDist_parent_step c.val a.val ha).1
    omega

private theorem completeBinaryTree_exists_walk_cbtDist {D : ℕ}
    (u v : Fin (2 ^ (D + 1) - 1)) :
    ∃ p : (completeBinaryTree D).Walk u v, p.length = cbtDist u.val v.val := by
  induction hn : u.val + v.val using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases huv : u.val = v.val
    · have hfeq : u = v := Fin.ext huv
      subst hfeq
      exact ⟨.nil, (cbtDist_self u.val).symm⟩
    · by_cases hlt : u.val < v.val
      · let pv : Fin (2 ^ (D + 1) - 1) := ⟨(v.val - 1) / 2, by omega⟩
        obtain ⟨q, hq⟩ := ih (u.val + pv.val) (by dsimp [pv]; omega) u pv rfl
        have hadj : (completeBinaryTree D).Adj pv v :=
          (completeBinaryTree_adj_iff D pv v).2 (Or.inl ⟨by omega, rfl⟩)
        refine ⟨q.concat hadj, ?_⟩
        rw [SimpleGraph.Walk.length_concat, hq, cbtDist_of_lt hlt]
      · have hgt : v.val < u.val := by omega
        let pu : Fin (2 ^ (D + 1) - 1) := ⟨(u.val - 1) / 2, by omega⟩
        obtain ⟨q, hq⟩ := ih (pu.val + v.val) (by dsimp [pu]; omega) pu v rfl
        have hadj : (completeBinaryTree D).Adj u pu :=
          (completeBinaryTree_adj_iff D u pu).2 (Or.inr ⟨by omega, rfl⟩)
        refine ⟨.cons hadj q, ?_⟩
        rw [SimpleGraph.Walk.length_cons, hq, cbtDist_of_gt hgt]

/-- Exact graph distance on `completeBinaryTree D`: `edist u v = cbtDist u.val v.val`. -/
theorem completeBinaryTree_edist (D : ℕ) (u v : Fin (2 ^ (D + 1) - 1)) :
    (completeBinaryTree D).edist u v = (cbtDist u.val v.val : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := completeBinaryTree_exists_walk_cbtDist u v
    exact hp ▸ (completeBinaryTree D).edist_le p
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact Nat.cast_le.2 (completeBinaryTree_walk_length_ge_cbtDist p)

/-- Every vertex in `completeBinaryTree D` lies at tree distance at most `D` from the root `0`. -/
theorem cbtDist_zero_le : ∀ (D v : ℕ), v < 2 ^ (D + 1) - 1 → cbtDist 0 v ≤ D
  | 0, v, hv => by
    have hv0 : v = 0 := by omega
    subst hv0
    simp [cbtDist_self]
  | D + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp [cbtDist_self]
    · have hlt : (v - 1) / 2 < 2 ^ (D + 1) - 1 := by
        have hpow : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by rw [pow_succ, mul_comm]
        omega
      rw [cbtDist_of_lt (Nat.pos_of_ne_zero hv0)]
      have hih := cbtDist_zero_le D ((v - 1) / 2) hlt
      omega

/-- Any legal single-searcher schedule on `completeBinaryTree D` moves at speed at most `1` in
`cbtDist`. -/
theorem completeBinaryTree_legalSchedule_dist_le {D : ℕ}
    {u : List (ControlVec (Fin (2 ^ (D + 1) - 1)) 1)}
    (hleg : IsLegalSchedule (completeBinaryTree D) u) :
    ∀ {a b : ℕ} (ha : a < u.length) (hb : b < u.length),
      cbtDist (u[a] 0).val (u[b] 0).val ≤ Nat.dist a b := by
  have hle_ab : ∀ {a b : ℕ} (ha : a < u.length) (hb : b < u.length), a ≤ b →
      cbtDist (u[a] 0).val (u[b] 0).val ≤ b - a := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp [cbtDist_self]
    | succ d ih =>
      have hih := ih (by omega) (by omega)
      have hchain := (isLegalSchedule_iff (completeBinaryTree D) u).1 hleg
      have hrel := (List.isChain_iff_getElem.1 hchain (a + d) (by omega)) 0
      have hstep : cbtDist (u[a] 0).val (u[a + d + 1] 0).val ≤
          cbtDist (u[a] 0).val (u[a + d] 0).val + 1 := by
        rcases hrel with heq | hadj
        · rw [heq]; omega
        · rw [completeBinaryTree_adj_iff] at hadj
          rcases hadj with ⟨hpos, hpar⟩ | ⟨hpos, hpar⟩
          · rw [← hpar]; exact (cbtDist_parent_step _ _ hpos).1
          · rw [← hpar]; exact (cbtDist_parent_step _ _ hpos).2
      have hget : u[a + (d + 1)] = u[a + d + 1] := rfl
      rw [hget]
      omega
  intro a b ha hb
  by_cases hab : a ≤ b
  · have := hle_ab ha hb hab; simp only [Nat.dist]; omega
  · have := hle_ab hb ha (by omega); rw [cbtDist_comm]; simp only [Nat.dist]; omega

/-- **Table 3 Zero-Move Clearing Theorem (`main.tex:1010–1013`)**:
For every complete binary tree of depth `D` and visibility range `L ≥ D`, placing a single searcher
at the root `0` clears the entire tree in `0` moves (covering all `0` entries of Table 3). -/
theorem completeBinaryTree_minClearingMoves_zero {D L : ℕ} (hDL : D ≤ L) :
    minClearingMoves (completeBinaryTree D)
        (distanceVisibility (completeBinaryTree D) L) 1 = 0 ∧
      minConcurrentClearingMoves (completeBinaryTree D)
        (distanceVisibility (completeBinaryTree D) L) 1 = 0 := by
  have hpow : 0 < 2 ^ (D + 1) - 1 := by
    have : 2 ≤ 2 ^ (D + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let u₀ : ControlVec (Fin (2 ^ (D + 1) - 1)) 1 := fun _ ↦ ⟨0, hpow⟩
  have hvis_all : ∀ y : Fin (2 ^ (D + 1) - 1),
      y ∈ visibleSet (distanceVisibility (completeBinaryTree D) L) u₀ := by
    intro y
    rw [mem_visibleSet_iff]
    refine ⟨0, (distanceVisibility_apply_eq_true_iff _ _ _ _).2 ?_⟩
    rw [completeBinaryTree_edist]
    exact Nat.cast_le.2 ((cbtDist_zero_le D y.val y.isLt).trans hDL)
  have hclear_inf : (runScheduleInf (completeBinaryTree D)
      (distanceVisibility (completeBinaryTree D) L) .init [u₀]).IsClear := by
    rw [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq, SearchState.isClear_placed_iff]
    intro y
    exact evolveDirtyInf_eq_false_of_mem_visibleSet _ _ _ _ (hvis_all y)
  have hclear_conc : (runScheduleConcurrent (completeBinaryTree D)
      (distanceVisibility (completeBinaryTree D) L) .init [u₀]).IsClear := by
    rw [runScheduleConcurrent_cons, runScheduleConcurrent_nil, evolveStateConcurrent_eq,
      SearchState.extPos_init, evolveDirtyConcurrent_none, SearchState.isClear_placed_iff]
    intro y
    exact evolveDirtyInf_eq_false_of_mem_visibleSet _ _ _ _ (hvis_all y)
  constructor
  · change minClearingMoves (completeBinaryTree D)
      (distanceVisibility (completeBinaryTree D) L) 1 = ((0 : ℕ) : ℕ∞)
    rw [minClearingMoves_eq_coe_iff]
    exact ⟨⟨[u₀], (isClearingSchedule_iff _ _ _).2 ⟨isLegalSchedule_singleton _ u₀, hclear_inf⟩,
      rfl⟩, fun u hu ↦ length_pos_of_isClearingSchedule hu⟩
  · change minConcurrentClearingMoves (completeBinaryTree D)
      (distanceVisibility (completeBinaryTree D) L) 1 = ((0 : ℕ) : ℕ∞)
    rw [minConcurrentClearingMoves_eq_coe_iff]
    exact ⟨⟨[u₀], (isConcurrentClearingSchedule_iff _ _ _).2
      ⟨isLegalSchedule_singleton _ u₀, hclear_conc⟩, rfl⟩,
      fun u hu ↦ length_pos_of_isConcurrentClearingSchedule hu⟩

/-! ### Table 3 (`D = 3`, `D = 4`): Exact Values, `∞` Obstruction, and `2^16 = 65536` Blowup -/

/-- **Table 3 (`D = 3, L = 2`, `main.tex:1012`)**:
The depth-`3` complete binary tree with visibility range `L = 2` has exact minimum clearing move
count `2` (achieved by `[1, 0, 2]`). -/
theorem completeBinaryTree3_L2_minClearingMoves :
    minClearingMoves (completeBinaryTree 3)
      (distanceVisibility (completeBinaryTree 3) 2) 1 = 2 := by
  change minClearingMoves (completeBinaryTree 3)
    (distanceVisibility (completeBinaryTree 3) 2) 1 = ((2 : ℕ) : ℕ∞)
  rw [minClearingMoves_eq_coe_iff]
  let G : SimpleGraph (Fin 15) := completeBinaryTree 3
  let B := distanceVisibility G 2
  let u₁ : ControlVec (Fin 15) 1 := fun _ ↦ 1
  let u₀ : ControlVec (Fin 15) 1 := fun _ ↦ 0
  let u₂ : ControlVec (Fin 15) 1 := fun _ ↦ 2
  have hcompl_iff : ∀ (x z : Fin 15),
      z ∈ (visibleSet B (fun _ : Fin 1 ↦ x))ᶜ ↔ 2 < cbtDist x.val z.val := by
    intro x z
    rw [mem_compl_visibleSet_iff]
    constructor
    · intro h
      have h0 := h 0
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist] at h0
      exact Nat.cast_lt.1 h0
    · intro h k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist]
      exact Nat.cast_lt.2 h
  constructor
  · refine ⟨[u₁, u₀, u₂], ?_, rfl⟩
    rw [isClearingSchedule_iff]
    constructor
    · rw [isLegalSchedule_cons_cons_iff, isLegalSchedule_cons_cons_iff]
      refine ⟨fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 3 (1 : Fin 15) (0 : Fin 15)).2
          (Or.inr ⟨by decide, rfl⟩)),
        fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 3 (0 : Fin 15) (2 : Fin 15)).2
          (Or.inl ⟨by decide, rfl⟩)),
        isLegalSchedule_singleton _ _⟩
    · rw [runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_nil,
        evolveStateInf_eq, evolveStateInf_eq, evolveStateInf_eq, SearchState.dirtyVec_init,
        SearchState.dirtyVec_placed, SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
      intro y
      cases h : evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B
          (allDirty (Fin 15)) u₁) u₀) u₂ y with
      | false => rfl
      | true =>
        exfalso
        rw [evolveDirtyInf_eq_true_iff] at h
        obtain ⟨_, x₂, hx₂c, hdx₂, _⟩ := h
        rw [evolveDirtyInf_eq_true_iff] at hdx₂
        obtain ⟨hx₂0, x₁, hx₁0, hdx₁, hreach0⟩ := hdx₂
        have hnoedge0 : ∀ a b : ↥((visibleSet B u₀)ᶜ),
            ¬ (G.induce (visibleSet B u₀)ᶜ).Adj a b := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
          have ha' := (hcompl_iff 0 a).1 ha
          have hb' := (hcompl_iff 0 b).1 hb
          rw [SimpleGraph.induce_adj, completeBinaryTree_adj_iff] at hadj
          dsimp only at hadj
          exact (by decide : ∀ x y : Fin 15, 2 < cbtDist 0 x.val → 2 < cbtDist 0 y.val →
            ¬ ((0 < y.val ∧ (y.val - 1) / 2 = x.val) ∨ (0 < x.val ∧ (x.val - 1) / 2 = y.val)))
            a b ha' hb' hadj
        have heq : (⟨x₁, hx₁0⟩ : ↥((visibleSet B u₀)ᶜ)) = ⟨x₂, hx₂0⟩ := by
          obtain ⟨p⟩ := hreach0
          cases p with
          | nil => rfl
          | cons hadj _ => exact absurd hadj (hnoedge0 _ _)
        have hx12 : x₁ = x₂ := congrArg Subtype.val heq
        subst hx12
        rw [evolveDirtyInf_eq_true_iff] at hdx₁
        obtain ⟨hx₁1, _, _, _, _⟩ := hdx₁
        have hgt1 := (hcompl_iff 1 x₁).1 hx₁1
        have hgt0 := (hcompl_iff 0 x₁).1 hx₁0
        have hgt2 := (hcompl_iff 2 x₁).1 hx₂c
        exact (by decide : ∀ x : Fin 15, 2 < cbtDist 1 x.val → 2 < cbtDist 0 x.val →
          2 < cbtDist 2 x.val → False) x₁ hgt1 hgt0 hgt2
  · intro u hu
    obtain ⟨w₇, hw₇_mem, hw₇_vis⟩ := exists_visible_of_isClearingSchedule hu (7 : Fin 15)
    obtain ⟨w₁₄, hw₁₄_mem, hw₁₄_vis⟩ := exists_visible_of_isClearingSchedule hu (14 : Fin 15)
    rw [mem_visibleSet_iff] at hw₇_vis hw₁₄_vis
    obtain ⟨k₇, hw₇_vis⟩ := hw₇_vis
    obtain ⟨k₁₄, hw₁₄_vis⟩ := hw₁₄_vis
    have hk₇ : k₇ = 0 := Subsingleton.elim k₇ 0
    have hk₁₄ : k₁₄ = 0 := Subsingleton.elim k₁₄ 0
    subst hk₇; subst hk₁₄
    rw [distanceVisibility_apply_eq_true_iff, completeBinaryTree_edist] at hw₇_vis hw₁₄_vis
    have hle7 : cbtDist (w₇ 0).val 7 ≤ 2 := Nat.cast_le.1 hw₇_vis
    have hle14 : cbtDist (w₁₄ 0).val 14 ≤ 2 := Nat.cast_le.1 hw₁₄_vis
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw₇_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw₁₄_mem
    have hdist_ij :=
      completeBinaryTree_legalSchedule_dist_le ((isClearingSchedule_iff G B u).1 hu).1 hi hj
    have hge2 : 2 ≤ cbtDist (u[i] 0).val (u[j] 0).val := by
      have hcheck : ∀ vi vj : Fin 15, cbtDist vi.val 7 ≤ 2 → cbtDist vj.val 14 ≤ 2 →
          2 ≤ cbtDist vi.val vj.val := by decide
      exact hcheck (u[i] 0) (u[j] 0) hle7 hle14
    simp only [Nat.dist] at hdist_ij
    omega

private def cbt3S : Fin 10 → Fin 15 → Bool
  | 0, _ => true
  | 1, v => !(v.val ∈ [1, 3, 7, 8])
  | 2, v => !(v.val ∈ [0, 1, 3, 4, 7, 8])
  | 3, v => !(v.val ∈ [1, 3, 4, 7, 8, 9, 10])
  | 4, v => !(v.val ∈ [0, 1, 3, 4, 7, 8, 9, 10])
  | 5, v => !(v.val ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10])
  | 6, v => !(v.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
  | 7, v => !(v.val ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12])
  | 8, v => !(v.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
  | 9, _ => false

private theorem cbt3_L1_step_sub (S₁ S₂ : Fin 15 → Bool) (x : Fin 15)
    (hstep : ∀ y : Fin 15,
      1 < cbtDist x.val y.val → S₂ y = false →
        S₁ y = false ∧ ∀ z : Fin 15, 1 < cbtDist x.val z.val →
          ((0 < z.val ∧ (z.val - 1) / 2 = y.val) ∨ (0 < y.val ∧ (y.val - 1) / 2 = z.val)) →
          S₂ z = false)
    (d : ContaminationVec (Fin 15)) (hd : ∀ w : Fin 15, d w = true → S₁ w = true) :
    ∀ y : Fin 15,
      evolveDirtyInf (completeBinaryTree 3) (distanceVisibility (completeBinaryTree 3) 1)
        d (fun _ : Fin 1 ↦ x) y = true → S₂ y = true := by
  intro y hy
  by_contra hnot
  have hS2 : S₂ y = false := by cases h : S₂ y <;> simp_all
  rw [evolveDirtyInf_eq_true_iff] at hy
  obtain ⟨hyc, w, hwc, hdw, hreach⟩ := hy
  have hcompl : ∀ z : Fin 15,
      z ∈ (visibleSet (distanceVisibility (completeBinaryTree 3) 1) (fun _ : Fin 1 ↦ x))ᶜ ↔
        1 < cbtDist x.val z.val := by
    intro z
    rw [mem_compl_visibleSet_iff]
    constructor
    · intro h
      have h0 := h 0
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist] at h0
      exact Nat.cast_lt.1 h0
    · intro h k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist]
      exact Nat.cast_lt.2 h
  have hclosed : ∀ {a b : ↥((visibleSet (distanceVisibility (completeBinaryTree 3) 1)
      (fun _ : Fin 1 ↦ x))ᶜ)},
      ((completeBinaryTree 3).induce _).Walk a b → S₂ b.1 = false → S₂ a.1 = false := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v z hadj q ih =>
      intro hz
      have hv : S₂ v.1 = false := ih hz
      have hadj' := (completeBinaryTree_adj_iff 3 v.1 u.1).1 hadj.symm
      exact (hstep v.1 ((hcompl v.1).1 v.2) hv).2 u.1 ((hcompl u.1).1 u.2) hadj'
  obtain ⟨p⟩ := hreach
  have hwS2 : S₂ w = false := hclosed p hS2
  have hwS1 : S₁ w = false := (hstep w ((hcompl w).1 hwc) hwS2).1
  have hwT : S₁ w = true := hd w hdw
  simp [hwS1] at hwT

/-- **Table 3 (`D = 3, L = 1`, `main.tex:1012`)**:
The depth-`3` complete binary tree with visibility range `L = 1` has exact minimum clearing move
count `8` (achieved by `4 → 2 → 5 → 2 → 1 → 3 → 6 → 3 → 7`, 0-indexed `[3,1,4,1,0,2,5,2,6]`). -/
theorem completeBinaryTree3_L1_minClearingMoves :
    minClearingMoves (completeBinaryTree 3)
      (distanceVisibility (completeBinaryTree 3) 1) 1 = 8 := by
  change minClearingMoves (completeBinaryTree 3)
    (distanceVisibility (completeBinaryTree 3) 1) 1 = ((8 : ℕ) : ℕ∞)
  rw [minClearingMoves_eq_coe_iff]
  let G : SimpleGraph (Fin 15) := completeBinaryTree 3
  let B := distanceVisibility G 1
  let c : Fin 15 → ControlVec (Fin 15) 1 := fun v _ ↦ v
  constructor
  · refine ⟨[c 3, c 1, c 4, c 1, c 0, c 2, c 5, c 2, c 6], ?_, rfl⟩
    rw [isClearingSchedule_iff]
    constructor
    · simp only [isLegalSchedule_cons_cons_iff, isLegalSchedule_singleton, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro _; right; rw [completeBinaryTree_adj_iff]; decide)
    · have h1 : ∀ y, evolveDirtyInf G B (allDirty (Fin 15)) (c 3) y = true → cbt3S 1 y = true :=
        cbt3_L1_step_sub (cbt3S 0) (cbt3S 1) 3 (by decide) _ (fun _ _ ↦ rfl)
      have h2 := cbt3_L1_step_sub (cbt3S 1) (cbt3S 2) 1 (by decide) _ h1
      have h3 := cbt3_L1_step_sub (cbt3S 2) (cbt3S 3) 4 (by decide) _ h2
      have h4 := cbt3_L1_step_sub (cbt3S 3) (cbt3S 4) 1 (by decide) _ h3
      have h5 := cbt3_L1_step_sub (cbt3S 4) (cbt3S 5) 0 (by decide) _ h4
      have h6 := cbt3_L1_step_sub (cbt3S 5) (cbt3S 6) 2 (by decide) _ h5
      have h7 := cbt3_L1_step_sub (cbt3S 6) (cbt3S 7) 5 (by decide) _ h6
      have h8 := cbt3_L1_step_sub (cbt3S 7) (cbt3S 8) 2 (by decide) _ h7
      have h9 := cbt3_L1_step_sub (cbt3S 8) (cbt3S 9) 6 (by decide) _ h8
      simp only [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq,
        SearchState.dirtyVec_init, SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
      intro y
      cases hy : evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B
          (evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B
            (evolveDirtyInf G B (allDirty (Fin 15)) (c 3)) (c 1)) (c 4)) (c 1)) (c 0))
            (c 2)) (c 5)) (c 2)) (c 6) y with
      | false => rfl
      | true => exact absurd (h9 y hy) (by simp [cbt3S])
  · intro u hu
    have getTime : ∀ ℓ : Fin 15, ∃ t : ℕ, ∃ ht : t < u.length, cbtDist (u[t] 0).val ℓ.val ≤ 1 := by
      intro ℓ
      obtain ⟨w, hw_mem, hw_vis⟩ := exists_visible_of_isClearingSchedule hu ℓ
      rw [mem_visibleSet_iff] at hw_vis
      obtain ⟨k, hw_vis⟩ := hw_vis
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [distanceVisibility_apply_eq_true_iff, completeBinaryTree_edist] at hw_vis
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw_mem
      exact ⟨t, ht, Nat.cast_le.1 hw_vis⟩
    obtain ⟨t₀, ht₀, hv₀⟩ := getTime 7
    obtain ⟨t₁, ht₁, hv₁⟩ := getTime 9
    obtain ⟨t₂, ht₂, hv₂⟩ := getTime 11
    obtain ⟨t₃, ht₃, hv₃⟩ := getTime 13
    have hleg := ((isClearingSchedule_iff G B u).1 hu).1
    have hd01 := completeBinaryTree_legalSchedule_dist_le hleg ht₀ ht₁
    have hd02 := completeBinaryTree_legalSchedule_dist_le hleg ht₀ ht₂
    have hd03 := completeBinaryTree_legalSchedule_dist_le hleg ht₀ ht₃
    have hd12 := completeBinaryTree_legalSchedule_dist_le hleg ht₁ ht₂
    have hd13 := completeBinaryTree_legalSchedule_dist_le hleg ht₁ ht₃
    have hd23 := completeBinaryTree_legalSchedule_dist_le hleg ht₂ ht₃
    have hlb_pair : ∀ (v₀ v₁ v₂ v₃ : Fin 15),
        cbtDist v₀.val 7 ≤ 1 → cbtDist v₁.val 9 ≤ 1 →
        cbtDist v₂.val 11 ≤ 1 → cbtDist v₃.val 13 ≤ 1 →
        2 ≤ cbtDist v₀.val v₁.val ∧ 4 ≤ cbtDist v₀.val v₂.val ∧ 4 ≤ cbtDist v₀.val v₃.val ∧
        4 ≤ cbtDist v₁.val v₂.val ∧ 4 ≤ cbtDist v₁.val v₃.val ∧ 2 ≤ cbtDist v₂.val v₃.val := by
      intro v₀ v₁ v₂ v₃ h0 h1 h2 h3
      have hv0 : v₀ = 3 ∨ v₀ = 7 := by revert v₀ h0; decide
      have hv1 : v₁ = 4 ∨ v₁ = 9 := by revert v₁ h1; decide
      have hv2 : v₂ = 5 ∨ v₂ = 11 := by revert v₂ h2; decide
      have hv3 : v₃ = 6 ∨ v₃ = 13 := by revert v₃ h3; decide
      rcases hv0 with rfl | rfl <;> rcases hv1 with rfl | rfl <;>
        rcases hv2 with rfl | rfl <;> rcases hv3 with rfl | rfl <;> decide
    obtain ⟨p01, p02, p03, p12, p13, p23⟩ := hlb_pair _ _ _ _ hv₀ hv₁ hv₂ hv₃
    simp only [Nat.dist] at hd01 hd02 hd03 hd12 hd13 hd23
    omega

private def cbt4InB : Fin 3 → Fin 31 → Bool
  | 0, v => v.val ∈ [3, 7, 8, 15, 16, 17, 18]
  | 1, v => v.val ∈ [4, 9, 10, 19, 20, 21, 22]
  | 2, v => !(v.val ∈ [1, 3, 7, 8, 15, 16, 17, 18, 4, 9, 10, 19, 20, 21, 22])

private def cbt4Leaf : Fin 3 → Fin 31
  | 0 => 15
  | 1 => 19
  | 2 => 23

/-- **Table 3 (`D = 4, L = 1`, `main.tex:987–988, 1013`)**:
The depth-`4` complete binary tree (31 vertices) with visibility range `L = 1` is unclearable by a
single searcher (`∞`), proved by applying `not_isClearable_of_three_branches` at cut vertex `1`
(1-indexed vertex `2`). -/
theorem completeBinaryTree4_L1_not_clearable :
    ¬ IsClearable (completeBinaryTree 4) (distanceVisibility (completeBinaryTree 4) 1) 1 ∧
      minClearingMoves (completeBinaryTree 4) (distanceVisibility (completeBinaryTree 4) 1) 1 = ⊤ ∧
      lvgsAlgorithm (completeBinaryTree 4) (distanceVisibility (completeBinaryTree 4) 1) 1 =
        none := by
  let G : SimpleGraph (Fin 31) := completeBinaryTree 4
  let B : Fin 3 → Set (Fin 31) := fun i ↦ {v | cbt4InB i v = true}
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact absurd (And.intro hv1 hv2) (by revert i j v hij; decide)
  have hsep : ∀ i : Fin 3, ∀ u v : Fin 31, G.Adj u v → u ∈ B i → v ∈ B i ∨ v = 1 := by
    intro i u v hadj hu
    rw [completeBinaryTree_adj_iff] at hadj
    change cbt4InB i v = true ∨ v = 1
    change cbt4InB i u = true at hu
    revert i u v hadj hu
    decide
  have hup_mem : ∀ (i : Fin 3) (v : Fin 31), cbt4InB i v = true →
      let p : Fin 31 := if v.val = 0 then 1 else ⟨(v.val - 1) / 2, by omega⟩
      p = 1 ∨ cbt4InB i p = true := by
    decide
  have hconn : ∀ i : Fin 3, ∀ w : Fin 31, (hw : w ∈ B i) →
      (G.induce (insert (1 : Fin 31) (B i))).Reachable
        ⟨1, Set.mem_insert 1 (B i)⟩ ⟨w, Set.mem_insert_of_mem 1 hw⟩ := by
    intro i w hw
    have hreach : ∀ (v : Fin 31) (hv : v ∈ insert (1 : Fin 31) (B i)),
        (G.induce (insert (1 : Fin 31) (B i))).Reachable ⟨1, Set.mem_insert 1 (B i)⟩ ⟨v, hv⟩ := by
      intro v
      induction hval : v.val using Nat.strong_induction_on generalizing v with
      | ind k ih =>
        intro hv
        by_cases hv1 : v = 1
        · subst hv1; exact .refl _
        · by_cases hv0 : v = 0
          · subst hv0
            exact SimpleGraph.Adj.reachable
              ((completeBinaryTree_adj_iff 4 (1 : Fin 31) (0 : Fin 31)).2 (Or.inr ⟨by decide, rfl⟩))
          · have hvB : cbt4InB i v = true := by
              rcases Set.mem_insert_iff.1 hv with rfl | h
              · exact absurd rfl hv1
              · exact h
            have hpos : 0 < v.val := by
              cases hv_eq : v.val with
              | zero => exact absurd (Fin.ext hv_eq) hv0
              | succ _ => exact Nat.succ_pos _
            let p : Fin 31 := ⟨(v.val - 1) / 2, by omega⟩
            have hpS : p ∈ insert (1 : Fin 31) (B i) := by
              have hmem := hup_mem i v hvB
              have hv0' : v.val ≠ 0 := by omega
              simpa [hv0', p, Set.mem_insert_iff, B] using hmem
            have hp_reach := ih p.val (by dsimp [p]; omega) p rfl hpS
            have hadj : (G.induce (insert (1 : Fin 31) (B i))).Adj ⟨p, hpS⟩ ⟨v, hv⟩ :=
              (completeBinaryTree_adj_iff 4 p v).2 (Or.inl ⟨hpos, rfl⟩)
            exact hp_reach.trans hadj.reachable
    exact hreach w (Set.mem_insert_of_mem 1 hw)
  have hℓ_mem : ∀ i : Fin 3, cbt4Leaf i ∈ B i := by
    intro i
    change cbt4InB i (cbt4Leaf i) = true
    revert i; decide
  have hℓ_dist : ∀ i : Fin 3, ((2 * 1 + 1 : ℕ) : ℕ∞) ≤ G.edist 1 (cbt4Leaf i) := by
    intro i
    rw [completeBinaryTree_edist]
    exact Nat.cast_le.2 (by revert i; decide)
  obtain ⟨hnc, htop⟩ :=
    not_isClearable_of_three_branches G 1 1 B cbt4Leaf hdisj hsep hconn hℓ_mem hℓ_dist
  exact ⟨hnc, htop, (lvgsAlgorithm_eq_none_iff G (distanceVisibility G 1) 1).2 hnc⟩

/-- **Table 3 (`D = 4, L = 3`, `main.tex:994–997`)**:
In the depth-`4` complete binary tree with visibility range `L = 3`, from the root `0` (1-indexed
vertex `1`), all `15` non-leaf vertices are visible and the `16` leaves form `16` singleton
invisible components, contributing `2^16 = 65,536` vertices to `V_I`. -/
theorem completeBinaryTree4_L3_root_invisibleComp_card :
    let G : SimpleGraph (Fin 31) := completeBinaryTree 4
    let B := distanceVisibility G 3
    let u₀ : PositionVec (Fin 31) 1 := fun _ ↦ 0
    Nat.card (InvisibleComp G B u₀) = 16 ∧
      2 ^ Nat.card (InvisibleComp G B u₀) = 65536 := by
  dsimp only
  let G : SimpleGraph (Fin 31) := completeBinaryTree 4
  let B := distanceVisibility G 3
  let u₀ : PositionVec (Fin 31) 1 := fun _ ↦ 0
  have hcompl_iff : ∀ z : Fin 31, z ∈ (visibleSet B u₀)ᶜ ↔ 15 ≤ z.val := by
    intro z
    rw [mem_compl_visibleSet_iff]
    constructor
    · intro h
      have h0 := h 0
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist] at h0
      have hgt : 3 < cbtDist 0 z.val := Nat.cast_lt.1 h0
      by_contra hlt
      have hle : cbtDist 0 z.val ≤ 3 := cbtDist_zero_le 3 z.val (by omega)
      omega
    · intro hge k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist]
      refine Nat.cast_lt.2 ?_
      change 3 < cbtDist 0 z.val
      have h1 : 0 < z.val := by omega
      have h2 : 0 < (z.val - 1) / 2 := by omega
      have h3 : 0 < ((z.val - 1) / 2 - 1) / 2 := by omega
      have h4 : 0 < (((z.val - 1) / 2 - 1) / 2 - 1) / 2 := by omega
      rw [cbtDist_of_lt h1, cbtDist_of_lt h2, cbtDist_of_lt h3, cbtDist_of_lt h4]
      omega
  have hnoedge : ∀ a b : ↥((visibleSet B u₀)ᶜ), ¬ (G.induce (visibleSet B u₀)ᶜ).Adj a b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have ha' := (hcompl_iff a).1 ha
    have hb' := (hcompl_iff b).1 hb
    rw [SimpleGraph.induce_adj, completeBinaryTree_adj_iff] at hadj
    dsimp only at hadj
    rcases hadj with ⟨_, hpar⟩ | ⟨_, hpar⟩ <;> omega
  let f : InvisibleComp G B u₀ → Fin 16 :=
    fun C ↦ C.lift (fun v ↦ ⟨v.1.val - 15, by
        have hv := (hcompl_iff v.1).1 v.2
        omega⟩) (fun a b p _ ↦ by
          cases p with
          | nil => rfl
          | cons hadj _ => exact absurd hadj (hnoedge _ _))
  have hf_mk : ∀ v : ↥((visibleSet B u₀)ᶜ),
      (f ((G.induce (visibleSet B u₀)ᶜ).connectedComponentMk v)).val = v.1.val - 15 := by
    intro v
    rfl
  have he : InvisibleComp G B u₀ ≃ Fin 16 :=
    Equiv.ofBijective f
      ⟨fun C₁ C₂ ↦ C₁.ind fun a ↦ C₂.ind fun b heq' ↦ by
        have hval : a.1.val - 15 = b.1.val - 15 := by
          have := congrArg Fin.val heq'
          rwa [hf_mk, hf_mk] at this
        have ha := (hcompl_iff a.1).1 a.2
        have hb := (hcompl_iff b.1).1 b.2
        have hab : a = b := Subtype.ext (Fin.ext (by omega))
        subst hab; rfl,
      fun k ↦ by
        have hk : (⟨k.val + 15, by omega⟩ : Fin 31) ∈ (visibleSet B u₀)ᶜ :=
          (hcompl_iff _).2 (by dsimp; omega)
        refine ⟨(G.induce _).connectedComponentMk ⟨⟨k.val + 15, by omega⟩, hk⟩, ?_⟩
        apply Fin.ext
        rw [hf_mk]
        dsimp
        omega⟩
  have hcard : Nat.card (InvisibleComp G B u₀) = 16 := by
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hcard, by rw [hcard]; norm_num⟩

end Papers.arxiv_2105_06150
