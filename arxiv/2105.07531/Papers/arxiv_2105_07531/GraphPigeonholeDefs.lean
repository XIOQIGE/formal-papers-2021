module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.BijectivePigeonhole

/-!
# Bounded-Degree Graph Pigeonhole Definitions (§4.1 of `arXiv:2105.07531`)

This module defines bounded-degree bipartite graph families `BoundedBipartiteGraphFamily`, the
first-order graph pigeonhole formula `bPHPGraph`, the edge-masked oracle term `graphTheta`, and
list disjunction/conjunction combinators `disjList` and `conjList` from Section 4.1 of
`arXiv:2105.07531`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.BoundedBipartiteGraphFamily`: bounded-degree bipartite graph families.
* `Papers.arxiv_2105_07531.bPHPGraph`, `Papers.arxiv_2105_07531.graphTheta`: graph PHP encoding.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 3. Bounded-Degree Graph PHP $\mathrm{bPHP}_G(n)$ (`pro:graph_bPHP_TPCR` & Corollaries) -/

/-- Sequence of bipartite graphs $G_n$ (`n : ℕ`) between pigeons $[0, m(n))$ and holes $[0, n)$
with degree bounded by `d` (`BA-SoS-full-version.tex:1534-1563`). -/
@[ext]
structure BoundedBipartiteGraphFamily (d : ℕ) where
  /-- Number of pigeons $m(n)$ in $G_n$. -/
  numPigeons : ℕ → ℕ
  /-- Edge indicator of $G_n$ on $\mathbb{N} \times \mathbb{N}$. -/
  adj : ℕ → ℕ → ℕ → Bool
  /-- Neighbouring hole functions $h_1, \dots, h_d \in F_{\mathrm{ind}}$. -/
  holeNbr : Fin d → ℕ → ℕ → ℕ
  /-- Neighbouring pigeon functions $p_1, \dots, p_d \in F_{\mathrm{ind}}$. -/
  pigeonNbr : Fin d → ℕ → ℕ → ℕ
  /-- Every edge `(i, j)` of $G_n$ connects a pigeon `i < m(n)` to a hole `j < n`. -/
  adj_bounds : ∀ n i j, adj n i j = true → i < numPigeons n ∧ j < n
  /-- Every edge `(i, j)` of $G_n$ appears among pigeon `i`'s listed neighbours $h_k(n, i)$. -/
  mem_holeNbr_of_adj : ∀ n i j, adj n i j = true → ∃ k : Fin d, holeNbr k n i = j
  /-- Every edge `(i, j)` of $G_n$ appears among hole `j`'s listed neighbours $p_k(n, j)$. -/
  mem_pigeonNbr_of_adj : ∀ n i j, adj n i j = true → ∃ k : Fin d, pigeonNbr k n j = i

/-- Cantor-style pairing term in $F_{\mathrm{ind}}$ (`BA-SoS-full-version.tex:1566-1567`). -/
@[expose] def pairIndTerm (s_i s_j : IndTerm) : IndTerm :=
  IndTerm.binApp Nat.pair s_i s_j

/-- Pigeon-count function term $m(n) \in F_{\mathrm{ind}}$. -/
@[expose] def mIndTerm {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : IndTerm :=
  .app 1 (fun v ↦ G.numPigeons (v 0)) (fun _ ↦ s_n)

/-- Hole-neighbour term $h_k(n, i) \in F_{\mathrm{ind}}$. -/
@[expose] def holeNbrTerm {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    (s_n s_i : IndTerm) : IndTerm :=
  IndTerm.binApp (G.holeNbr k) s_n s_i

/-- Pigeon-neighbour term $p_k(n, j) \in F_{\mathrm{ind}}$. -/
@[expose] def pigeonNbrTerm {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    (s_n s_j : IndTerm) : IndTerm :=
  IndTerm.binApp (G.pigeonNbr k) s_n s_j

/-- Ring-valued edge indicator term $G(n, i, j) \in F_{\mathrm{ring}}$ (`1560-1562`). -/
@[expose] def graphEdgeTerm (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n s_i s_j : IndTerm) : RingTerm R :=
  .app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0)
    (fun r ↦ if r.val = 0 then s_n else if r.val = 1 then s_i else s_j)

theorem mIndTerm_isLCAt {d di : ℕ} (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm}
    (hn : s_n.IsLCAt di) : (mIndTerm G s_n).IsLCAt di :=
  show (IndTerm.app 1 (fun v ↦ G.numPigeons (v 0)) fun _ ↦ s_n).IsLCAt di from fun _ ↦ hn

theorem graphEdgeTerm_isLCAt {R : Type*} [Zero R] [One R] {d di : ℕ}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLCAt di) (hi : s_i.IsLCAt di) (hj : s_j.IsLCAt di) :
    (graphEdgeTerm R G s_n s_i s_j).IsLCAt di 0 := by
  change (RingTerm.app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0) _).IsLCAt
    di 0
  intro r
  by_cases h0 : r.val = 0
  · simp [h0, hn]
  · by_cases h1 : r.val = 1 <;> simp [h0, h1, hi, hj]

/-- Finite disjunction over a `List (Formula R)` (with `falsum R` as identity). -/
@[expose] def disjList (R : Type*) : List (Formula R) → Formula R
  | [] => .falsum R
  | φ :: fs => φ.or (disjList R fs)

/-- Finite conjunction over a `List (Formula R)` (with `verum R` as identity). -/
@[expose] def conjList (R : Type*) : List (Formula R) → Formula R
  | [] => .verum R
  | φ :: fs => φ.and (conjList R fs)

theorem disjList_isLCAt {R : Type*} {di dr : ℕ} {fs : List (Formula R)}
    (h : ∀ φ ∈ fs, φ.IsLCAt di dr) : (disjList R fs).IsLCAt di dr := by
  induction fs with
  | nil => exact ⟨IndTerm.const_isLCAt 0 di, IndTerm.const_isLCAt 0 di⟩
  | cons φ fs ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem conjList_isLCAt {R : Type*} {di dr : ℕ} {fs : List (Formula R)}
    (h : ∀ φ ∈ fs, φ.IsLCAt di dr) : (conjList R fs).IsLCAt di dr := by
  induction fs with
  | nil => exact ⟨IndTerm.const_isLCAt 0 di, IndTerm.const_isLCAt 0 di⟩
  | cons φ fs ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem disjList_isIndPC {R : Type*} {fs : List (Formula R)}
    (h : ∀ φ ∈ fs, φ.IsIndPC) : (disjList R fs).IsIndPC := by
  induction fs with
  | nil => exact .pure rfl
  | cons φ fs ih =>
    exact .or (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))

theorem conjList_isIndPC {R : Type*} {fs : List (Formula R)}
    (h : ∀ φ ∈ fs, φ.IsIndPC) : (conjList R fs).IsIndPC := by
  induction fs with
  | nil => exact .pure rfl
  | cons φ fs ih =>
    exact .and (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))

theorem CtxNoRingQ.disjList_elim {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {Γ : List (Formula R)} {fs : List (Formula R)} {χ : Formula R}
    (hχ : χ.IsLC) (hdisj : CtxNoRingQ Ax Γ (disjList R fs))
    (hcases : ∀ φ ∈ fs, CtxNoRingQ Ax (φ :: Γ) χ) : CtxNoRingQ Ax Γ χ := by
  induction fs generalizing Γ with
  | nil =>
    exact CtxNoRingQ.exfalso hAx
      (CtxNoRingQ.ofFOL hAx hdisj.1 (.eqInd_refl IndTerm.zero_isLC)) hdisj hχ
  | cons φ fs ih =>
    refine CtxNoRingQ.or_elim hAx hdisj (hcases φ List.mem_cons_self) ?_
    have hΓ' : ∀ ψ ∈ (disjList R fs) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨hdisj.2.1.2, hdisj.1⟩
    refine ih (CtxNoRingQ.hyp hΓ' List.mem_cons_self) fun ψ hψ ↦ ?_
    have h1 := hcases ψ (List.mem_cons_of_mem _ hψ)
    exact CtxNoRingQ.weaken hAx
      (fun ξ hξ ↦ by
        rcases List.mem_cons.mp hξ with rfl | hξ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hξ'))
      (List.forall_mem_cons.mpr ⟨h1.1 ψ List.mem_cons_self, hΓ'⟩) h1

theorem CtxNoRingQ.conjList_elim {R : Type*} {Ax : Formula R → Prop}
    (hAx : ∀ χ, Ax χ → χ.IsLC) {Γ : List (Formula R)} {fs : List (Formula R)} {φ : Formula R}
    (hmem : φ ∈ fs) (hconj : CtxNoRingQ Ax Γ (conjList R fs)) : CtxNoRingQ Ax Γ φ := by
  induction fs with
  | nil => simp at hmem
  | cons ψ fs ih =>
    rcases List.mem_cons.mp hmem with rfl | hm'
    · exact CtxNoRingQ.and_left hAx hconj
    · exact ih hm' (CtxNoRingQ.and_right hAx hconj)

/-- Item 1 of $\mathrm{bPHP}_G(n)$ (`BA-SoS-full-version.tex:1570-1571`). -/
@[expose] def bPHPGraphItem1 (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).imp
    (disjList R ((List.finRange d).map fun k ↦
      (Formula.eqRing (graphEdgeTerm R G s_n (.bvar 0) (holeNbrTerm G k s_n (.bvar 0)))
        (.one R)).and
      (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0)))) (.one R)))))

/-- Item 2 of $\mathrm{bPHP}_G(n)$ (`BA-SoS-full-version.tex:1572-1575`). -/
@[expose] def bPHPGraphItem2 (R : Type*) [Zero R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).imp
    (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
      ((Formula.eqInd (holeNbrTerm G k s_n (.bvar 0)) (holeNbrTerm G k' s_n (.bvar 0))).or
        (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0))))
          (.zero R))).or
        (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k' s_n (.bvar 0))))
          (.zero R)))))

/-- Item 3 of $\mathrm{bPHP}_G(n)$ (`BA-SoS-full-version.tex:1576-1577`). -/
@[expose] def bPHPGraphItem3 (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
    (disjList R ((List.finRange d).map fun k ↦
      (Formula.eqRing (graphEdgeTerm R G s_n (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0))
        (.one R)).and
      (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0))) (.one R)))))

/-- Item 4 of $\mathrm{bPHP}_G(n)$ (`BA-SoS-full-version.tex:1578-1581`). -/
@[expose] def bPHPGraphItem4 (R : Type*) [Zero R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula R :=
  .forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
    (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
      ((Formula.eqInd (pigeonNbrTerm G k s_n (.bvar 0)) (pigeonNbrTerm G k' s_n (.bvar 0))).or
        (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0)))
          (.zero R))).or
        (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k' s_n (.bvar 0)) (.bvar 0)))
          (.zero R)))))

/-- **Bijective Graph Pigeonhole Principle $\mathrm{bPHP}_G(n)$**
(`BA-SoS-full-version.tex:1564-1586`). -/
@[expose] def bPHPGraph (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : Formula R :=
  (((bPHPGraphItem1 R G s_n).and (bPHPGraphItem2 R G s_n)).and (bPHPGraphItem3 R G s_n)).and
    (bPHPGraphItem4 R G s_n)

theorem bPHPGraph_isLCAt {R : Type*} [Zero R] [One R] {d di : ℕ}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLCAt di) :
    (bPHPGraph R G s_n).IsLCAt di 0 := by
  have hn1 : s_n.IsLCAt (di + 1) := IndTerm.isLCAt_mono hn (Nat.le_succ di)
  have hb0 : (IndTerm.bvar 0).IsLCAt (di + 1) := Nat.zero_lt_succ di
  have hm1 : (mIndTerm G s_n).IsLCAt (di + 1) := mIndTerm_isLCAt G hn1
  have hh : ∀ k, (holeNbrTerm G k s_n (.bvar 0)).IsLCAt (di + 1) :=
    fun k ↦ IndTerm.binApp_isLCAt _ hn1 hb0
  have hp : ∀ k, (pigeonNbrTerm G k s_n (.bvar 0)).IsLCAt (di + 1) :=
    fun k ↦ IndTerm.binApp_isLCAt _ hn1 hb0
  have hi1 : (bPHPGraphItem1 R G s_n).IsLCAt di 0 := by
    refine ⟨⟨IndTerm.binApp_isLCAt _ hb0 hm1, IndTerm.const_isLCAt 1 _⟩, disjList_isLCAt ?_⟩
    intro φ hφ; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨⟨graphEdgeTerm_isLCAt G hn1 hb0 (hh k), RingTerm.const_isLCAt 1 _ _⟩,
      ⟨IndTerm.binApp_isLCAt _ hb0 (hh k), RingTerm.const_isLCAt 1 _ _⟩⟩
  have hi2 : (bPHPGraphItem2 R G s_n).IsLCAt di 0 := by
    refine ⟨⟨IndTerm.binApp_isLCAt _ hb0 hm1, IndTerm.const_isLCAt 1 _⟩, conjList_isLCAt ?_⟩
    intro φ hφ; obtain ⟨k, _, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ'
    exact ⟨⟨⟨hh k, hh k'⟩,
        ⟨IndTerm.binApp_isLCAt _ hb0 (hh k), RingTerm.const_isLCAt 0 _ _⟩⟩,
      ⟨IndTerm.binApp_isLCAt _ hb0 (hh k'), RingTerm.const_isLCAt 0 _ _⟩⟩
  have hi3 : (bPHPGraphItem3 R G s_n).IsLCAt di 0 := by
    refine ⟨⟨IndTerm.binApp_isLCAt _ hb0 hn1, IndTerm.const_isLCAt 1 _⟩, disjList_isLCAt ?_⟩
    intro φ hφ; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨⟨graphEdgeTerm_isLCAt G hn1 (hp k) hb0, RingTerm.const_isLCAt 1 _ _⟩,
      ⟨IndTerm.binApp_isLCAt _ (hp k) hb0, RingTerm.const_isLCAt 1 _ _⟩⟩
  have hi4 : (bPHPGraphItem4 R G s_n).IsLCAt di 0 := by
    refine ⟨⟨IndTerm.binApp_isLCAt _ hb0 hn1, IndTerm.const_isLCAt 1 _⟩, conjList_isLCAt ?_⟩
    intro φ hφ; obtain ⟨k, _, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ'
    exact ⟨⟨⟨hp k, hp k'⟩,
        ⟨IndTerm.binApp_isLCAt _ (hp k) hb0, RingTerm.const_isLCAt 0 _ _⟩⟩,
      ⟨IndTerm.binApp_isLCAt _ (hp k') hb0, RingTerm.const_isLCAt 0 _ _⟩⟩
  exact ⟨⟨⟨hi1, hi2⟩, hi3⟩, hi4⟩

theorem bPHPGraph_isLC {R : Type*} [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC) :
    (bPHPGraph R G s_n).IsLC :=
  bPHPGraph_isLCAt G hn

theorem bPHPGraph_isIndPC (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    (bPHPGraph R G s_n).IsIndPC := by
  have hi1 : (bPHPGraphItem1 R G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (disjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact .and (.eqRing _ _) (.eqRing _ _)
  have hi2 : (bPHPGraphItem2 R G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (conjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'
    exact .or (.or (.pure rfl) (.eqRing _ _)) (.eqRing _ _)
  have hi3 : (bPHPGraphItem3 R G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (disjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact .and (.eqRing _ _) (.eqRing _ _)
  have hi4 : (bPHPGraphItem4 R G s_n).IsIndPC := by
    refine .forallInd 0 (.or (.pure rfl) (conjList_isIndPC fun φ hφ ↦ ?_))
    obtain ⟨_, _, hφ'⟩ := List.mem_flatMap.mp hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ'
    exact .or (.or (.pure rfl) (.eqRing _ _)) (.eqRing _ _)
  exact .and (.and (.and hi1 hi2) hi3) hi4

/-- Edge-masked oracle term $\theta_G(i, j) := X(\mathrm{pair}(i, j)) \cdot G(n, i, j)$
(`BA-SoS-full-version.tex:1603`). -/
@[expose] def graphTheta (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) : RingTerm R :=
  .mul (.oracle (pairIndTerm (.bvar 1) (.bvar 0)))
    (graphEdgeTerm R G s_n (.bvar 1) (.bvar 0))

theorem graphTheta_isLCAt {R : Type*} [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC) :
    (graphTheta R G s_n).IsLCAt 2 0 :=
  ⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (bvar_isLCAt (by decide)),
    graphEdgeTerm_isLCAt G (IndTerm.isLCAt_of_isLC hn 2) (bvar_isLCAt (by decide))
      (bvar_isLCAt (by decide))⟩

theorem graphTheta_inst2 {R : Type*} [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLC) (hi : s_i.IsLC) :
    (graphTheta R G s_n).inst2 s_i s_j =
      .mul (.oracle (pairIndTerm s_i s_j)) (graphEdgeTerm R G s_n s_i s_j) := by
  change RingTerm.inst2 (.mul (.oracle (pairIndTerm (.bvar 1) (.bvar 0)))
    (.app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0) _)) s_i s_j = _
  dsimp only [graphTheta, RingTerm.inst2_eq_openInd, pairIndTerm, graphEdgeTerm,
    IndTerm.binApp_eq_app, RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
    RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
    RingTerm.openInd_bigSum, IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app]
  congr 1
  · congr 1; congr 1; funext r; by_cases hr0 : r.val = 0
    · simp [hr0, IndTerm.openInd_bvar, IndTerm.openInd_of_isLC hi 0 s_j]
    · simp [hr0, IndTerm.openInd_bvar]
  · congr 1; funext r
    by_cases hr0 : r.val = 0
    · simp [hr0, IndTerm.openInd_of_isLC hn 1 s_i, IndTerm.openInd_of_isLC hn 0 s_j]
    · by_cases hr1 : r.val = 1
      · simp [hr1, IndTerm.openInd_bvar, IndTerm.openInd_of_isLC hi 0 s_j]
      · simp [hr0, hr1, IndTerm.openInd_bvar]

theorem graphTheta_freeIndVars_subset {R : Type*} [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    (graphTheta R G s_n).freeIndVars ⊆ s_n.freeIndVars := by
  intro v hv
  simp only [graphTheta, pairIndTerm, graphEdgeTerm, IndTerm.binApp_eq_app,
    RingTerm.freeIndVars_oracle, RingTerm.freeIndVars_app, RingTerm.freeIndVars_mul,
    IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hv
  rcases hv with ⟨r, hr⟩ | ⟨r, hr⟩
  · by_cases hr0 : r.val =
    0 <;> simp [hr0, IndTerm.freeIndVars_bvar] at hr
  · by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte] at hr; exact hr
    · by_cases hr1 : r.val =
      1 <;> simp [hr0, hr1, IndTerm.freeIndVars_bvar] at hr

theorem openInd_disjList {R : Type*} {fs : List (Formula R)} (k : ℕ) (u : IndTerm) :
    (disjList R fs).openInd k u = disjList R (fs.map (Formula.openInd k u)) := by
  induction fs with
  | nil =>
    dsimp only [disjList, Formula.falsum_eq_not_verum, Formula.verum_eq_eqInd,
      IndTerm.zero_eq_const, IndTerm.const_eq_app, List.map_nil, Formula.openInd_eqInd,
      Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or, Formula.openInd_and,
      Formula.openInd_forallInd, Formula.openInd_existsInd, Formula.openInd_forallRing,
      Formula.openInd_existsRing, IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app]
    congr 2 <;> (congr 1; funext x; exact Fin.elim0 x)
  | cons φ fs ih => simp [disjList, Formula.openInd_or, ih]

theorem openInd_conjList {R : Type*} {fs : List (Formula R)} (k : ℕ) (u : IndTerm) :
    (conjList R fs).openInd k u = conjList R (fs.map (Formula.openInd k u)) := by
  induction fs with
  | nil =>
    dsimp only [conjList, Formula.verum_eq_eqInd, IndTerm.zero_eq_const, IndTerm.const_eq_app,
      List.map_nil, Formula.openInd_eqInd, Formula.openInd_eqRing, Formula.openInd_not,
      Formula.openInd_or, Formula.openInd_and, Formula.openInd_forallInd,
      Formula.openInd_existsInd, Formula.openInd_forallRing, Formula.openInd_existsRing,
      IndTerm.openInd_fvar, IndTerm.openInd_bvar, IndTerm.openInd_app]
    congr 1 <;> (congr 1; funext x; exact Fin.elim0 x)
  | cons φ fs ih => simp [conjList, Formula.openInd_and, ih]

theorem evalAlgRingAt_graphEdgeTerm {R : Type*} [CommRing R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (A : ℕ → R) (α : Assignment R)
    (s_n s_i s_j : IndTerm) :
    evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) =
      if G.adj (evalIndTermAt α.ind [] s_n) (evalIndTermAt α.ind [] s_i)
          (evalIndTermAt α.ind [] s_j) then (1 : R) else 0 := by
  have h0 : (if (0 : Fin 3).val = 0 then s_n else if (0 : Fin 3).val = 1 then s_i else s_j) =
      s_n := rfl
  have h1 : (if (1 : Fin 3).val = 0 then s_n else if (1 : Fin 3).val = 1 then s_i else s_j) =
      s_i := rfl
  have h2 : (if (2 : Fin 3).val = 0 then s_n else if (2 : Fin 3).val = 1 then s_i else s_j) =
      s_j := rfl
  have hadj_eq :
      G.adj (evalIndTermAt α.ind []
          (if (0 : Fin 3).val = 0 then s_n else if (0 : Fin 3).val = 1 then s_i else s_j))
        (evalIndTermAt α.ind []
          (if (1 : Fin 3).val = 0 then s_n else if (1 : Fin 3).val = 1 then s_i else s_j))
        (evalIndTermAt α.ind []
          (if (2 : Fin 3).val = 0 then s_n else if (2 : Fin 3).val = 1 then s_i else s_j)) =
      G.adj (evalIndTermAt α.ind [] s_n) (evalIndTermAt α.ind [] s_i)
        (evalIndTermAt α.ind [] s_j) := by
    rw [h0, h1, h2]
  dsimp only [graphEdgeTerm, evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle,
    evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul,
    evalAlgRingAt_bigSum]
  rw [hadj_eq]
  split_ifs <;> simp

section GraphReduction

variable {R : Type*} [CommRing R]

theorem openInd_holeNbrTerm {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    {s_n u : IndTerm} (hn : s_n.IsLC) :
    (holeNbrTerm G k s_n (.bvar 0)).openInd 0 u = holeNbrTerm G k s_n u := by
  dsimp only [holeNbrTerm, IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
    IndTerm.openInd_app]
  congr 1; funext r; by_cases hr0 : r.val = 0
  · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
  · simp [hr0, IndTerm.openInd_bvar]

theorem openInd_pigeonNbrTerm {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    {s_n u : IndTerm} (hn : s_n.IsLC) :
    (pigeonNbrTerm G k s_n (.bvar 0)).openInd 0 u = pigeonNbrTerm G k s_n u := by
  dsimp only [pigeonNbrTerm, IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
    IndTerm.openInd_app]
  congr 1; funext r; by_cases hr0 : r.val = 0
  · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
  · simp [hr0, IndTerm.openInd_bvar]

theorem openInd_pair_left {s₂ u : IndTerm} :
    (pairIndTerm (.bvar 0) s₂).openInd 0 u = pairIndTerm u (s₂.openInd 0 u) := by
  dsimp only [pairIndTerm, IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
    IndTerm.openInd_app]
  congr 1; funext r; by_cases hr0 : r.val =
    0 <;> simp [hr0, IndTerm.openInd_bvar]

theorem openInd_pair_right {s₁ u : IndTerm} :
    (pairIndTerm s₁ (.bvar 0)).openInd 0 u = pairIndTerm (s₁.openInd 0 u) u := by
  dsimp only [pairIndTerm, IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
    IndTerm.openInd_app]
  congr 1; funext r; by_cases hr0 : r.val =
    0 <;> simp [hr0, IndTerm.openInd_bvar]

theorem openInd_graphEdge_left {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    {s_n s_j u : IndTerm} (hn : s_n.IsLC) :
    (graphEdgeTerm R G s_n (.bvar 0) s_j).openInd 0 u =
      graphEdgeTerm R G s_n u (s_j.openInd 0 u) := by
  change (RingTerm.app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0)
    (fun r ↦ if r.val = 0 then s_n else if r.val = 1 then .bvar 0 else s_j)).openInd 0 u = _
  dsimp only [graphEdgeTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
    RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
    RingTerm.openInd_mul, RingTerm.openInd_bigSum]
  congr 1; funext r
  by_cases hr0 : r.val = 0
  · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
  · by_cases hr1 : r.val =
    1 <;> simp [hr0, hr1, IndTerm.openInd_bvar]

theorem openInd_graphEdge_right {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    {s_n s_i u : IndTerm} (hn : s_n.IsLC) :
    (graphEdgeTerm R G s_n s_i (.bvar 0)).openInd 0 u =
      graphEdgeTerm R G s_n (s_i.openInd 0 u) u := by
  change (RingTerm.app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0)
    (fun r ↦ if r.val = 0 then s_n else if r.val = 1 then s_i else .bvar 0)).openInd 0 u = _
  dsimp only [graphEdgeTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
    RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
    RingTerm.openInd_mul, RingTerm.openInd_bigSum]
  congr 1; funext r
  by_cases hr0 : r.val = 0
  · simp [hr0, IndTerm.openInd_of_isLC hn 0 u]
  · by_cases hr1 : r.val =
    1 <;> simp [hr0, hr1, IndTerm.openInd_bvar]

theorem graphEdge_zero_or_one {d : ℕ} {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLC) (hi : s_i.IsLC) (hj : s_j.IsLC) :
    TPCCtx R Γ ((Formula.eqRing (graphEdgeTerm R G s_n s_i s_j) (.zero R)).or
      (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R))) := by
  have hg := graphEdgeTerm_isLCAt (R := R) G hn hi hj
  refine tpcCtx_of_pureIndex_valid hΓ
    ⟨⟨hg, RingTerm.zero_isLC R⟩, ⟨hg, RingTerm.one_isLC R⟩⟩ rfl rfl fun A α ↦ ?_
  change evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) =
    evalAlgRingAt A α [] [] (.zero R) ∨
    evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) = evalAlgRingAt A α [] [] (.one R)
  rw [evalAlgRingAt_graphEdgeTerm]
  simp only [RingTerm.zero_eq_const, RingTerm.one_eq_const, RingTerm.const_eq_app,
    evalAlgRingAt_app, map_zero, map_one]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem graphEdge_holeNbr_disj {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLC) (hi : s_i.IsLC) (hj : s_j.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hedge : TPCCtx R Γ (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R))) :
    TPCCtx R Γ (disjList R ((List.finRange d).map fun k ↦
      .eqInd (holeNbrTerm G k s_n s_i) s_j)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hedge.1
  have hg := graphEdgeTerm_isLCAt (R := R) G hn hi hj
  have hdisj_lc : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (holeNbrTerm G k s_n s_i) s_j)).IsLC := by
    refine disjList_isLCAt fun φ hφ ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨IndTerm.binApp_isLCAt _ hn hi, hj⟩
  have hpure : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (holeNbrTerm G k s_n s_i) s_j)).isPureIndex = true := by
    have hgen : ∀ l : List (Fin d),
        (disjList R (l.map fun k ↦ Formula.eqInd (holeNbrTerm G k s_n s_i) s_j)).isPureIndex =
          true := fun l ↦ by induction l with
      | nil => rfl
      | cons _ l ihl => simp [disjList, Formula.isPureIndex_eqInd, Formula.isPureIndex_or, ihl]
    exact hgen (List.finRange d)
  have hfr : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (holeNbrTerm G k s_n s_i) s_j)).freeRingVars = ∅ := by
    have hgen : ∀ l : List (Fin d),
        (disjList R (l.map fun k ↦ Formula.eqInd (holeNbrTerm G k s_n s_i) s_j)).freeRingVars =
          ∅ := fun l ↦ by induction l with
      | nil => rfl
      | cons _ l ihl => simp [disjList, Formula.freeRingVars_eqInd, Formula.freeRingVars_or,
        ihl]
    exact hgen (List.finRange d)
  have himp : TPCCtx R Γ
      ((Formula.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)).imp
        ((Formula.eqRing (.one R) (.zero R)).or
          (disjList R ((List.finRange d).map fun k ↦ .eqInd (holeNbrTerm G k s_n s_i) s_j)))) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨⟨hg, RingTerm.one_isLC R⟩, ⟨⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩, hdisj_lc⟩⟩
      (by simp [Formula.imp_eq_not_or, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
        Formula.isPureIndex_or, graphEdgeTerm, RingTerm.one_eq_const, RingTerm.zero_eq_const,
        RingTerm.const_eq_app, RingTerm.isPureIndex_app, hpure])
      (by simp [Formula.imp_eq_not_or, Formula.freeRingVars_eqRing, Formula.freeRingVars_not,
        Formula.freeRingVars_or, graphEdgeTerm, RingTerm.one_eq_const, RingTerm.zero_eq_const,
        RingTerm.const_eq_app, RingTerm.freeRingVars_app, hfr])
      fun A α ↦ ?_
    change ¬ SatisfiesStd A α (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)) ∨
      (SatisfiesStd A α (.eqRing (.one R) (.zero R)) ∨
        SatisfiesStd A α (disjList R ((List.finRange d).map fun k ↦
          .eqInd (holeNbrTerm G k s_n s_i) s_j)))
    let vn := evalIndTermAt α.ind [] s_n
    let vi := evalIndTermAt α.ind [] s_i
    let vj := evalIndTermAt α.ind [] s_j
    by_cases hadj : G.adj vn vi vj = true
    · right; right
      obtain ⟨k₀, hk₀⟩ := G.mem_holeNbr_of_adj vn vi vj hadj
      have hsat : ∀ l : List (Fin d), k₀ ∈ l →
          SatisfiesStd A α (disjList R (l.map fun k ↦ .eqInd (holeNbrTerm G k s_n s_i) s_j)) := by
        intro l hl; induction l with
        | nil => simp at hl
        | cons k l ihl =>
          rcases List.mem_cons.mp hl with rfl | hl'
          · left
            change evalIndTermAt α.ind [] (holeNbrTerm G k₀ s_n s_i) = evalIndTermAt α.ind [] s_j
            simp [holeNbrTerm, IndTerm.binApp_eq_app, evalIndTermAt_app, one_ne_zero, vn, vi,
              vj, hk₀]
          · exact Or.inr (ihl hl')
      exact hsat (List.finRange d) (List.mem_finRange k₀)
    · by_cases h10 : (1 : R) = 0
      · right; left
        simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
          evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.one_eq_const, RingTerm.zero_eq_const,
          RingTerm.const_eq_app] using h10
      · left
        change evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) ≠
          evalAlgRingAt A α [] [] (.one R)
        rw [evalAlgRingAt_graphEdgeTerm, ite_eq_right hadj]
        simpa [RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum] using Ne.symm h10
  have hor := CtxNoRingQ.mp hAx himp hedge
  have h10_lc : (Formula.eqRing (.one R) (.zero R)).IsLC :=
    ⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩
  have hΓ1 := List.forall_mem_cons.mpr ⟨h10_lc, hΓ⟩
  exact CtxNoRingQ.or_elim hAx hor
    (CtxNoRingQ.exfalso hAx (CtxNoRingQ.hyp hΓ1 List.mem_cons_self)
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ1 hne10) hdisj_lc)
    (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨hdisj_lc, hΓ⟩) List.mem_cons_self)

end GraphReduction

/-! ### 4. Universal Closure Generalization Helpers (`mkForallInd`) -/

theorem FOLProvableNoRingQ.mkForallInd_intro {R : Type*} {Ax : Formula R → Prop} (i : ℕ)
    {φ : Formula R} (hφ : φ.IsLC) (h : FOLProvableNoRingQ Ax φ) :
    FOLProvableNoRingQ Ax (.mkForallInd i φ) := by
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hφ i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self,
      φ.psubst_id]
  have himp0 : FOLProvableNoRingQ Ax ((Formula.verum R).imp φ) :=
    FOLProvableNoRingQ.mp (FOLProvableNoRingQ.imp_k hφ (Formula.verum_isLC R)) h
  have himp :
      FOLProvableNoRingQ Ax ((Formula.verum R).imp ((φ.closeInd 0 i).openInd 0 (.fvar i))) := by
    rwa [hop]
  have hgen : FOLProvableNoRingQ Ax ((Formula.verum R).imp (.mkForallInd i φ)) :=
    .genInd i i (Formula.verum_isLC R) (hφ.closeInd_isLCAt i)
      (by simp [Formula.verum_eq_eqInd, Formula.freeIndVars_eqInd])
      (Formula.notMem_freeIndVars_closeInd_self φ 0 i) himp
  exact .mp hgen (.eqInd_refl IndTerm.zero_isLC)

theorem FOLProvable.mkForallInd_intro {R : Type*} {Ax : Formula R → Prop} (i : ℕ)
    {φ : Formula R} (hφ : φ.IsLC) (h : FOLProvable Ax φ) :
    FOLProvable Ax (.mkForallInd i φ) := by
  have hop : (φ.closeInd 0 i).openInd 0 (.fvar i) = φ := by
    rw [φ.openInd_closeInd hφ i (.fvar i), Formula.substInd_eq_psubst, Function.update_eq_self,
      φ.psubst_id]
  have himp0 : FOLProvable Ax ((Formula.verum R).imp φ) :=
    FOLProvable.mp (FOLProvable.imp_k hφ (Formula.verum_isLC R)) h
  have himp :
      FOLProvable Ax ((Formula.verum R).imp ((φ.closeInd 0 i).openInd 0 (.fvar i))) := by
    rwa [hop]
  have hgen : FOLProvable Ax ((Formula.verum R).imp (.mkForallInd i φ)) :=
    .genInd i i (Formula.verum_isLC R) (hφ.closeInd_isLCAt i)
      (by simp [Formula.verum_eq_eqInd, Formula.freeIndVars_eqInd])
      (Formula.notMem_freeIndVars_closeInd_self φ 0 i) himp
  exact .mp hgen (.eqInd_refl IndTerm.zero_isLC)

/-! ### Syntactic & Constructor Equations for Graph PHP Combinators -/

/-- Syntactic representation of `pairIndTerm` via `IndTerm.binApp`. -/
theorem pairIndTerm_eq_binApp (s_i s_j : IndTerm) :
    pairIndTerm s_i s_j = IndTerm.binApp Nat.pair s_i s_j := rfl

/-- Syntactic representation of `mIndTerm` as a `1`-ary `IndTerm.app`. -/
theorem mIndTerm_eq_app {d : ℕ} (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    mIndTerm G s_n = .app 1 (fun v ↦ G.numPigeons (v 0)) (fun _ ↦ s_n) := rfl

/-- Syntactic representation of `holeNbrTerm` via `IndTerm.binApp`. -/
theorem holeNbrTerm_eq_binApp {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    (s_n s_i : IndTerm) :
    holeNbrTerm G k s_n s_i = IndTerm.binApp (G.holeNbr k) s_n s_i := rfl

/-- Syntactic representation of `pigeonNbrTerm` via `IndTerm.binApp`. -/
theorem pigeonNbrTerm_eq_binApp {d : ℕ} (G : BoundedBipartiteGraphFamily d) (k : Fin d)
    (s_n s_j : IndTerm) :
    pigeonNbrTerm G k s_n s_j = IndTerm.binApp (G.pigeonNbr k) s_n s_j := rfl

/-- Syntactic representation of `graphEdgeTerm` as a `3`-ary `RingTerm.app`. -/
theorem graphEdgeTerm_eq_app (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n s_i s_j : IndTerm) :
    graphEdgeTerm R G s_n s_i s_j =
      .app 3 (fun v ↦ if G.adj (v 0) (v 1) (v 2) then (1 : R) else 0)
        (fun r ↦ if r.val = 0 then s_n else if r.val = 1 then s_i else s_j) := rfl

/-- Constructor equation for `disjList` on `[]`. -/
theorem disjList_nil (R : Type*) : disjList R [] = .falsum R := rfl

/-- Constructor equation for `disjList` on `φ :: fs`. -/
theorem disjList_cons (R : Type*) (φ : Formula R) (fs : List (Formula R)) :
    disjList R (φ :: fs) = φ.or (disjList R fs) := rfl

/-- Constructor equation for `conjList` on `[]`. -/
theorem conjList_nil (R : Type*) : conjList R [] = .verum R := rfl

/-- Constructor equation for `conjList` on `φ :: fs`. -/
theorem conjList_cons (R : Type*) (φ : Formula R) (fs : List (Formula R)) :
    conjList R (φ :: fs) = φ.and (conjList R fs) := rfl

/-- Syntactic representation of `graphTheta` as a product of oracle and edge terms. -/
theorem graphTheta_eq_mul (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    graphTheta R G s_n =
      .mul (.oracle (pairIndTerm (.bvar 1) (.bvar 0)))
        (graphEdgeTerm R G s_n (.bvar 1) (.bvar 0)) := rfl

/-- Syntactic characterization of `bPHPGraphItem1`. -/
theorem bPHPGraphItem1_eq_forallInd (R : Type*) [Zero R] [One R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    bPHPGraphItem1 R G s_n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G s_n (.bvar 0) (holeNbrTerm G k s_n (.bvar 0)))
            (.one R)).and
          (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0))))
            (.one R))))) := rfl

/-- Syntactic characterization of `bPHPGraphItem2`. -/
theorem bPHPGraphItem2_eq_forallInd (R : Type*) [Zero R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    bPHPGraphItem2 R G s_n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).imp
        (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (holeNbrTerm G k s_n (.bvar 0)) (holeNbrTerm G k' s_n (.bvar 0))).or
            (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k s_n (.bvar 0))))
              (.zero R))).or
            (.eqRing (.oracle (pairIndTerm (.bvar 0) (holeNbrTerm G k' s_n (.bvar 0))))
              (.zero R))))) := rfl

/-- Syntactic characterization of `bPHPGraphItem4`. -/
theorem bPHPGraphItem4_eq_forallInd (R : Type*) [Zero R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d) (s_n : IndTerm) :
    bPHPGraphItem4 R G s_n =
      .forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
        (conjList R ((List.finRange d).flatMap fun k ↦ (List.finRange d).map fun k' ↦
          ((Formula.eqInd (pigeonNbrTerm G k s_n (.bvar 0)) (pigeonNbrTerm G k' s_n (.bvar 0))).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0)))
              (.zero R))).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k' s_n (.bvar 0)) (.bvar 0)))
              (.zero R))))) := rfl

end Papers.arxiv_2105_07531
