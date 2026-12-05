module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Rabern and Landon Rabern,
   "Structural fixed-point theorems", arXiv:2104.04626 (v1),
   https://arxiv.org/abs/2104.04626. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04626.CantorMetric
public import Papers.arxiv_2104_04626.Dangerous

/-!
# Continuity of Respecting Maps and Locally Finite Dangerous Digraphs

This module formalizes Section 3 of Brian Rabern and Landon Rabern, *Structural fixed-point
theorems* (`arXiv:2104.04626v1`) under standard Lean axioms, completing the topological,
metric, and ultrafilter characterizations of dangerous out-locally finite directed graphs:

1. **Continuity characterization of out-local finiteness**:
   when `V → Fin 2` carries the product topology of discrete two-point spaces, every map
   `f : (V → Fin 2) → (V → Fin 2)` respecting an out-locally finite digraph `G` is continuous
   (`continuous_of_isOutLocallyFinite_of_respects`), and conversely continuity of all maps in
   `respectingSet G` forces `G` to be out-locally finite
   (`isOutLocallyFinite_of_forall_continuous_respectingSet`,
   `forall_continuous_respectingSet_iff_isOutLocallyFinite`, with specializations
   `forall_continuous_respectingSet_iff_isOutLocallyFinite_nat` and
   `forall_continuous_respectingSet_iff_isOutLocallyFinite_cantor`). The infinite inward star
   `inStarNatDigraph` on `ℕ` witnesses that this characterization depends strictly on out-local
   finiteness (`|N^+(v)| < ∞`) rather than two-sided local finiteness.
2. **Countable metric fixed-point proof on `Digraph ℕ`**:
   on an acyclic digraph `G : Digraph ℕ`, every map `f` respecting `G` admits partial fixed points
   matching any prescribed tail beyond `k` and having reciprocal first-difference displacement
   `PiNat.invFirstDiffDist (f x) x < 1 / (k + 1)` (and `< 1 / k` for `1 ≤ k`)
   (`exists_tail_eq_and_invFirstDiffDist_lt`, `exists_tail_eq_and_invFirstDiffDist_lt_one_div`).
   Combining continuity on out-locally finite digraphs with `PiNat.invFirstDiffMetricSpace`,
   Tychonoff compactness `compactSpace_nat_fin_two`, and
   `exists_fixedPt_of_forall_pos_exists_dist_lt` yields fixed points
   (`exists_fixedPt_nat_of_isOutLocallyFinite_of_isAcyclic`) and the directed-cycle
   characterization of dangerousness on `ℕ`
   (`isDangerous_iff_exists_isDirectedCycle_nat_of_isOutLocallyFinite`).
3. **General-`V` ultrafilter characterization**:
   on an arbitrary vertex type `V`, ultrafilter convergence on the compact product space
   `V → Fin 2` applied to finite-subset partial fixed points eliminates metric spaces and proves
   that every map respecting an out-locally finite acyclic digraph has a fixed point
   (`exists_fixedPt_of_isOutLocallyFinite_of_isAcyclic`), establishing that an out-locally finite
   digraph on any vertex type `V` is dangerous if and only if it contains a directed cycle
   (`isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite`,
   `isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite`,
   `isDangerous_iff_exists_isCycle_of_isOutLocallyFinite`,
   `not_isDangerous_iff_isAcyclic_of_isOutLocallyFinite`,
   `isDangerous_iff_exists_isDirectedCycle_cantor_of_isOutLocallyFinite`).
4. **Infinite separating witnesses**:
   the infinite directed ray `natRayDigraph` (nonempty, out-locally finite, acyclic,
   non-dangerous), the ray with a 2-cycle at `{0, 1}` `natCyclicRayDigraph` (nonempty,
   out-locally finite, cyclic, dangerous), and Yablo's digraph `yabloDigraph` (nonempty, acyclic,
   not out-locally finite, dangerous), bundled in `locallyFinite_dangerous_dichotomy_witnesses`.

## Main declarations

- `continuous_of_isOutLocallyFinite_of_respects`,
  `isOutLocallyFinite_of_forall_continuous_respectingSet`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite_nat`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite_cantor`
- `inStarNatDigraph`, `inStarNatDigraph_def`, `inStarNatDigraph_adj`, `inStarNatDigraph_ne_bot`,
  `isOutLocallyFinite_inStarNatDigraph`, `forall_continuous_respectingSet_inStarNatDigraph`,
  `not_isLocallyFinite_inStarNatDigraph`
- `exists_tail_eq_and_invFirstDiffDist_lt`, `exists_tail_eq_and_invFirstDiffDist_lt_one_div`,
  `exists_fixedPt_nat_of_isOutLocallyFinite_of_isAcyclic`,
  `not_isDangerous_nat_of_isOutLocallyFinite_of_isAcyclic`,
  `isDangerous_iff_not_isAcyclic_nat_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_nat_of_isOutLocallyFinite`
- `exists_fixedPt_of_isOutLocallyFinite_of_isAcyclic`,
  `not_isDangerous_of_isOutLocallyFinite_of_isAcyclic`,
  `isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isCycle_of_isOutLocallyFinite`,
  `not_isDangerous_iff_isAcyclic_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_cantor_of_isOutLocallyFinite`
- `natRayDigraph`, `natRayDigraph_def`, `natRayDigraph_adj`, `natRayDigraph_ne_bot`,
  `isOutLocallyFinite_natRayDigraph`, `isAcyclic_natRayDigraph`, `not_isDangerous_natRayDigraph`,
  `natCyclicRayDigraph`, `natCyclicRayDigraph_def`, `natCyclicRayDigraph_adj`,
  `natCyclicRayDigraph_ne_bot`, `isOutLocallyFinite_natCyclicRayDigraph`,
  `isDirectedCycle_natCyclicRayDigraph`, `isDangerous_natCyclicRayDigraph`,
  `locallyFinite_dangerous_dichotomy_witnesses`

## Source correspondence

- Section 3, local finiteness convention and ``
  (`FixedPoint.tex`, lines 102–106):
  `continuous_of_isOutLocallyFinite_of_respects`,
  `isOutLocallyFinite_of_forall_continuous_respectingSet`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite_nat`,
  `forall_continuous_respectingSet_iff_isOutLocallyFinite_cantor`,
  `inStarNatDigraph`, `inStarNatDigraph_ne_bot`, `isOutLocallyFinite_inStarNatDigraph`,
  `forall_continuous_respectingSet_inStarNatDigraph`, `not_isLocallyFinite_inStarNatDigraph`.
- Section 3, `` countable Cantor metric proof (`FixedPoint.tex`,
  lines 119–124):
  `exists_tail_eq_and_invFirstDiffDist_lt`, `exists_tail_eq_and_invFirstDiffDist_lt_one_div`,
  `exists_fixedPt_nat_of_isOutLocallyFinite_of_isAcyclic`,
  `not_isDangerous_nat_of_isOutLocallyFinite_of_isAcyclic`,
  `isDangerous_iff_not_isAcyclic_nat_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_nat_of_isOutLocallyFinite`.
- Section 3, `` and general-`V` ultrafilter remark (`FixedPoint.tex`,
  lines 119–121, 126):
  `exists_fixedPt_of_isOutLocallyFinite_of_isAcyclic`,
  `not_isDangerous_of_isOutLocallyFinite_of_isAcyclic`,
  `isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isCycle_of_isOutLocallyFinite`,
  `not_isDangerous_iff_isAcyclic_of_isOutLocallyFinite`,
  `isDangerous_iff_exists_isDirectedCycle_cantor_of_isOutLocallyFinite`,
  `locallyFinite_dangerous_dichotomy_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04626

open Filter Function Relation Set Topology Digraph PiNat

/-! ### Section 1: Continuity of Respecting Functions and Out-Local Finiteness -/

/-- Every map `f : (V → Fin 2) → (V → Fin 2)` respecting an out-locally finite digraph `G` is
continuous for the product topology on `V → Fin 2`. -/
theorem continuous_of_isOutLocallyFinite_of_respects {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) {f : (V → Fin 2) → (V → Fin 2)} (hf : Respects G f) :
    Continuous f := by
  classical
  rw [continuous_pi_iff]
  intro v
  let S : Set V := G.outNeighborSet v
  have : Finite S := (hG.outNeighborSet_finite v).to_subtype
  let res : (V → Fin 2) → (S → Fin 2) := fun x u ↦ x u.1
  let extS : (S → Fin 2) → (V → Fin 2) := fun y w ↦ if hw : w ∈ S then y ⟨w, hw⟩ else 0
  let g : (S → Fin 2) → Fin 2 := fun y ↦ f (extS y) v
  have hres : Continuous res := continuous_pi fun u ↦ continuous_apply u.1
  have hg : Continuous g := continuous_of_discreteTopology
  have heq : (fun x : V → Fin 2 ↦ f x v) = g ∘ res := by
    funext x
    refine respects_eq_of_eq_on_outNeighborSet hf fun w hw ↦ ?_
    change w ∈ S at hw
    simp only [extS, res, hw, ↓reduceDIte]
  rw [heq]
  exact hg.comp hres

/-- If every map in `respectingSet G` is continuous for the product topology on `V → Fin 2`, then
`G` is out-locally finite. -/
theorem isOutLocallyFinite_of_forall_continuous_respectingSet {V : Type*} {G : Digraph V}
    (h : ∀ f ∈ respectingSet G, Continuous f) : G.IsOutLocallyFinite := by
  classical
  rw [isOutLocallyFinite_iff]
  intro v₀
  by_contra hv₀
  have hinf : (G.outNeighborSet v₀).Infinite := hv₀
  let g : (V → Fin 2) → Fin 2 := fun x ↦
    if ∀ w ∈ G.outNeighborSet v₀, x w = 1 then 1 else 0
  let f : (V → Fin 2) → (V → Fin 2) := fun x v ↦ if v = v₀ then g x else 0
  have hf_mem : f ∈ respectingSet G := by
    rw [mem_respectingSet_iff, respects_iff_eq_of_eq_on_outNeighborSet]
    intro v x y hxy
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      have hall : (∀ w ∈ G.outNeighborSet v, y w = 1) ↔
          (∀ w ∈ G.outNeighborSet v, x w = 1) :=
        forall₂_congr fun w hw ↦ by rw [hxy w hw]
      simp only [f, ↓reduceIte, g, hall]
    · simp only [f, hvv₀, ↓reduceIte]
  have hg_cont : Continuous g := by
    have hfv₀ : Continuous (fun x : V → Fin 2 ↦ f x v₀) :=
      (continuous_apply v₀).comp (h f hf_mem)
    simpa only [f, ↓reduceIte] using hfv₀
  have hopen : IsOpen (g ⁻¹' ({1} : Set (Fin 2))) :=
    (isOpen_discrete ({1} : Set (Fin 2))).preimage hg_cont
  let one : V → Fin 2 := fun _ ↦ 1
  have hone : one ∈ g ⁻¹' ({1} : Set (Fin 2)) := by
    simp only [mem_preimage, mem_singleton_iff, g, one, implies_true, ↓reduceIte]
  obtain ⟨I, u, hIu_open, hIu⟩ := isOpen_pi_iff.mp hopen one hone
  obtain ⟨w₀, hw₀_out, hw₀_notI⟩ := (hinf.sdiff I.finite_toSet).nonempty
  let y : V → Fin 2 := Function.update one w₀ 0
  have hy_mem : y ∈ (I : Set V).pi u := by
    intro v hv
    have hvw₀ : v ≠ w₀ := fun heq ↦ hw₀_notI (heq ▸ hv)
    dsimp only [y]
    rw [Function.update_of_ne hvw₀]
    exact (hIu_open v (Finset.mem_coe.mp hv)).2
  have hgy1 : g y = 1 := mem_singleton_iff.mp (hIu hy_mem)
  have hnot_all : ¬ ∀ w ∈ G.outNeighborSet v₀, y w = 1 := by
    intro hall
    have hyw₀ : y w₀ = 1 := hall w₀ hw₀_out
    dsimp only [y] at hyw₀
    rw [Function.update_self] at hyw₀
    exact Fin.zero_ne_one hyw₀
  have hgy0 : g y = 0 := by simp only [g, hnot_all, ↓reduceIte]
  exact Fin.zero_ne_one (hgy0.symm.trans hgy1)

/-- All functions respecting a digraph `G` are continuous on `V → Fin 2` if and only if `G` is
out-locally finite. -/
theorem forall_continuous_respectingSet_iff_isOutLocallyFinite {V : Type*} {G : Digraph V} :
    (∀ f ∈ respectingSet G, Continuous f) ↔ G.IsOutLocallyFinite :=
  ⟨isOutLocallyFinite_of_forall_continuous_respectingSet,
    fun hG _ hf ↦ continuous_of_isOutLocallyFinite_of_respects hG (mem_respectingSet_iff.mp hf)⟩

/-- All functions respecting a digraph `G : Digraph ℕ` are continuous on `ℕ → Fin 2` if and only
if `G` is out-locally finite. -/
theorem forall_continuous_respectingSet_iff_isOutLocallyFinite_nat {G : Digraph ℕ} :
    (∀ f ∈ respectingSet G, Continuous f) ↔ G.IsOutLocallyFinite :=
  forall_continuous_respectingSet_iff_isOutLocallyFinite

/-- All functions respecting a digraph `G : Digraph (ℕ → Fin 2)` are continuous on
`(ℕ → Fin 2) → Fin 2` if and only if `G` is out-locally finite. -/
theorem forall_continuous_respectingSet_iff_isOutLocallyFinite_cantor
    {G : Digraph (ℕ → Fin 2)} :
    (∀ f ∈ respectingSet G, Continuous f) ↔ G.IsOutLocallyFinite :=
  forall_continuous_respectingSet_iff_isOutLocallyFinite

/-- The infinite inward star digraph on `ℕ`, with directed arcs `n → 0` for all `0 < n`. Every
vertex has at most one out-neighbor, whereas vertex `0` has infinitely many in-neighbors. -/
@[expose] def inStarNatDigraph : Digraph ℕ where
  Adj n m := 0 < n ∧ m = 0

/-- Definitional unfolding of `inStarNatDigraph`. -/
theorem inStarNatDigraph_def : inStarNatDigraph = ⟨fun n m ↦ 0 < n ∧ m = 0⟩ := rfl

/-- Adjacency characterization for `inStarNatDigraph`. -/
@[simp, grind =]
theorem inStarNatDigraph_adj {n m : ℕ} : inStarNatDigraph.Adj n m ↔ 0 < n ∧ m = 0 := .rfl

/-- The inward star `inStarNatDigraph` is nonempty (`inStarNatDigraph ≠ ⊥`). -/
theorem inStarNatDigraph_ne_bot : inStarNatDigraph ≠ ⊥ := by
  intro h
  have hadj : (⊥ : Digraph ℕ).Adj 1 0 := h ▸ inStarNatDigraph_adj.mpr ⟨Nat.zero_lt_one, rfl⟩
  exact hadj

/-- The inward star `inStarNatDigraph` is out-locally finite. -/
theorem isOutLocallyFinite_inStarNatDigraph : inStarNatDigraph.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]
  intro n
  refine (finite_singleton 0).subset fun m hm ↦ ?_
  exact mem_singleton_iff.mpr (inStarNatDigraph_adj.mp (mem_outNeighborSet_iff.mp hm)).2

/-- Every function respecting `inStarNatDigraph` is continuous on `ℕ → Fin 2`. -/
theorem forall_continuous_respectingSet_inStarNatDigraph :
    ∀ f ∈ respectingSet inStarNatDigraph, Continuous f :=
  forall_continuous_respectingSet_iff_isOutLocallyFinite.mpr isOutLocallyFinite_inStarNatDigraph

/-- The inward star `inStarNatDigraph` is not two-sided locally finite, showing that continuity of
`respectingSet G` characterizes `IsOutLocallyFinite` rather than `IsLocallyFinite`. -/
theorem not_isLocallyFinite_inStarNatDigraph : ¬ inStarNatDigraph.IsLocallyFinite := by
  intro h
  have hfin : (inStarNatDigraph.inNeighborSet 0).Finite := h.inNeighborSet_finite 0
  have hinf : (range Nat.succ).Infinite := infinite_range_of_injective Nat.succ_injective
  refine hinf (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_inNeighborSet_iff.mpr (inStarNatDigraph_adj.mpr ⟨Nat.succ_pos k, rfl⟩)

/-! ### Section 2: Countable Metric Proof on `Digraph ℕ` -/

/-- On an acyclic digraph `G : Digraph ℕ`, for every map `f` respecting `G`, every cutoff `k : ℕ`,
and every prescribed tail `c : ℕ → Fin 2`, there exists `x : ℕ → Fin 2` agreeing with `c` on all
`j > k`, fixed by `f` on `0, …, k`, and satisfying
`PiNat.invFirstDiffDist (f x) x < 1 / (k + 1)`. -/
theorem exists_tail_eq_and_invFirstDiffDist_lt {G : Digraph ℕ} (hacyc : G.IsAcyclic)
    {f : (ℕ → Fin 2) → (ℕ → Fin 2)} (hf : Respects G f) (k : ℕ) (c : ℕ → Fin 2) :
    ∃ x : ℕ → Fin 2, (∀ j, k < j → x j = c j) ∧ (∀ i ≤ k, f x i = x i) ∧
      invFirstDiffDist (f x) x < 1 / ((k : ℝ) + 1) := by
  obtain ⟨x, hx_out, hx_in⟩ :=
    exists_eq_on_finset_of_isAcyclic_of_respects hacyc (Finset.Iic k) c hf
  have htail : ∀ j, k < j → x j = c j := fun j hj ↦
    hx_out j (by simp only [Finset.mem_Iic, not_le]; exact hj)
  have hpref : ∀ i ≤ k, f x i = x i := fun i hi ↦
    hx_in i (Finset.mem_Iic.mpr hi)
  exact ⟨x, htail, hpref, invFirstDiffDist_lt_one_div_add_one_of_forall_le k hpref⟩

/-- For `1 ≤ k`, the tail-prescribed partial fixed point on an acyclic digraph `G : Digraph ℕ`
satisfies `PiNat.invFirstDiffDist (f x) x < 1 / k`. -/
theorem exists_tail_eq_and_invFirstDiffDist_lt_one_div {G : Digraph ℕ} (hacyc : G.IsAcyclic)
    {f : (ℕ → Fin 2) → (ℕ → Fin 2)} (hf : Respects G f) {k : ℕ} (hk : 1 ≤ k)
    (c : ℕ → Fin 2) :
    ∃ x : ℕ → Fin 2, (∀ j, k < j → x j = c j) ∧ (∀ i ≤ k, f x i = x i) ∧
      invFirstDiffDist (f x) x < 1 / (k : ℝ) := by
  obtain ⟨x, htail, hpref, -⟩ := exists_tail_eq_and_invFirstDiffDist_lt hacyc hf k c
  exact ⟨x, htail, hpref, invFirstDiffDist_lt_one_div_of_forall_le hk hpref⟩

/-- Every map respecting an out-locally finite acyclic digraph on `ℕ` has a fixed point, proved via
continuity on `ℕ → Fin 2`, compactness under `PiNat.invFirstDiffMetricSpace (Fin 2)`,
tail-prescribed metric approximations, and `exists_fixedPt_of_forall_pos_exists_dist_lt`. -/
theorem exists_fixedPt_nat_of_isOutLocallyFinite_of_isAcyclic {G : Digraph ℕ}
    (hG : G.IsOutLocallyFinite) (hacyc : G.IsAcyclic) {f : (ℕ → Fin 2) → (ℕ → Fin 2)}
    (hf : Respects G f) : ∃ x : ℕ → Fin 2, f x = x := by
  let ms : MetricSpace (ℕ → Fin 2) := PiNat.invFirstDiffMetricSpace (Fin 2)
  have htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Fin 2)) :=
    PiNat.topologicalSpace_invFirstDiffMetricSpace_eq (Fin 2)
  have hcont : @Continuous (ℕ → Fin 2) (ℕ → Fin 2) ms.toUniformSpace.toTopologicalSpace
      ms.toUniformSpace.toTopologicalSpace f := by
    rw [htop]
    exact continuous_of_isOutLocallyFinite_of_respects hG hf
  have hcomp : @CompactSpace (ℕ → Fin 2) ms.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    exact compactSpace_nat_fin_two
  refine @exists_fixedPt_of_forall_pos_exists_dist_lt (ℕ → Fin 2) ms hcomp f hcont ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, -, -, hdist⟩ := exists_tail_eq_and_invFirstDiffDist_lt hacyc hf k 0
  refine ⟨x, ?_⟩
  have hdeq : @dist (ℕ → Fin 2) ms.toDist (f x) x = invFirstDiffDist (f x) x :=
    PiNat.invFirstDiffMetricSpace_dist_eq (A := Fin 2) (f x) x
  rw [hdeq]
  exact hdist.trans hk

/-- No out-locally finite acyclic digraph on `ℕ` is dangerous. -/
theorem not_isDangerous_nat_of_isOutLocallyFinite_of_isAcyclic {G : Digraph ℕ}
    (hG : G.IsOutLocallyFinite) (hacyc : G.IsAcyclic) : ¬ IsDangerous G := by
  rw [isDangerous_iff]
  rintro ⟨f, hf, hfp⟩
  obtain ⟨x, hx⟩ :=
    exists_fixedPt_nat_of_isOutLocallyFinite_of_isAcyclic hG hacyc (mem_respectingSet_iff.mp hf)
  exact hfp x hx

/-- An out-locally finite digraph on `ℕ` is dangerous if and only if it is not acyclic. -/
theorem isDangerous_iff_not_isAcyclic_nat_of_isOutLocallyFinite {G : Digraph ℕ}
    (hG : G.IsOutLocallyFinite) : IsDangerous G ↔ ¬ G.IsAcyclic :=
  ⟨fun hd hacyc ↦ not_isDangerous_nat_of_isOutLocallyFinite_of_isAcyclic hG hacyc hd,
    isDangerous_of_not_isAcyclic⟩

/-- An out-locally finite digraph on `ℕ` is dangerous if and only if it contains a directed cycle.
-/
theorem isDangerous_iff_exists_isDirectedCycle_nat_of_isOutLocallyFinite {G : Digraph ℕ}
    (hG : G.IsOutLocallyFinite) : IsDangerous G ↔ ∃ C : List ℕ, G.IsDirectedCycle C := by
  rw [isDangerous_iff_not_isAcyclic_nat_of_isOutLocallyFinite hG,
    not_isAcyclic_iff_exists_isDirectedCycle]

/-! ### Section 3: General-`V` Ultrafilter Characterization -/

/-- Every map respecting an out-locally finite acyclic digraph `G` on an arbitrary vertex type `V`
has a fixed point, proved via ultrafilter convergence on the compact product space `V → Fin 2`. -/
theorem exists_fixedPt_of_isOutLocallyFinite_of_isAcyclic {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) (hacyc : G.IsAcyclic) {f : (V → Fin 2) → (V → Fin 2)}
    (hf : Respects G f) : ∃ x : V → Fin 2, f x = x := by
  classical
  let xF : Finset V → (V → Fin 2) := fun F ↦
    (exists_eq_on_finset_of_isAcyclic_of_respects hacyc F 0 hf).choose
  have hxF : ∀ F : Finset V, ∀ v ∈ F, f (xF F) v = xF F v := fun F ↦
    (exists_eq_on_finset_of_isAcyclic_of_respects hacyc F 0 hf).choose_spec.2
  let φ : Filter (V → Fin 2) := Filter.map xF Filter.atTop
  have hφ_neBot : φ.NeBot := Filter.map_neBot
  let 𝒰 : Ultrafilter (V → Fin 2) := Ultrafilter.of φ
  have h𝒰_le_φ : (𝒰 : Filter (V → Fin 2)) ≤ φ := Ultrafilter.of_le φ
  obtain ⟨x, -, hx_nhds⟩ := isCompact_univ.ultrafilter_le_nhds' 𝒰 univ_mem
  have hf_cont : Continuous f := continuous_of_isOutLocallyFinite_of_respects hG hf
  refine ⟨x, funext fun v ↦ ?_⟩
  let E : Set (V → Fin 2) := {z : V → Fin 2 | f z v = z v}
  have hE_closed : IsClosed E :=
    isClosed_eq ((continuous_apply v).comp hf_cont) (continuous_apply v)
  have hE_φ : E ∈ φ := Filter.mem_map.mpr <|
    Filter.eventually_atTop.mpr ⟨{v}, fun F hF ↦ hxF F v (hF (Finset.mem_singleton_self v))⟩
  have hE_𝒰 : E ∈ (𝒰 : Filter (V → Fin 2)) := h𝒰_le_φ hE_φ
  exact hE_closed.mem_of_tendsto hx_nhds hE_𝒰

/-- No out-locally finite acyclic digraph on any vertex type `V` is dangerous. -/
theorem not_isDangerous_of_isOutLocallyFinite_of_isAcyclic {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) (hacyc : G.IsAcyclic) : ¬ IsDangerous G := by
  rw [isDangerous_iff]
  rintro ⟨f, hf, hfp⟩
  obtain ⟨x, hx⟩ :=
    exists_fixedPt_of_isOutLocallyFinite_of_isAcyclic hG hacyc (mem_respectingSet_iff.mp hf)
  exact hfp x hx

/-- An out-locally finite digraph on an arbitrary vertex type `V` is dangerous if and only if it is
not acyclic. -/
theorem isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) : IsDangerous G ↔ ¬ G.IsAcyclic :=
  ⟨fun hd hacyc ↦ not_isDangerous_of_isOutLocallyFinite_of_isAcyclic hG hacyc hd,
    isDangerous_of_not_isAcyclic⟩

/-- An out-locally finite digraph on an arbitrary vertex type `V` is dangerous if and only if it
contains a directed cycle (`IsDirectedCycle`). -/
theorem isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) : IsDangerous G ↔ ∃ C : List V, G.IsDirectedCycle C := by
  rw [isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite hG,
    not_isAcyclic_iff_exists_isDirectedCycle]

/-- An out-locally finite digraph on an arbitrary vertex type `V` is dangerous if and only if it
contains a directed arrow-walk cycle (`TauCeti.ArrowWalk.IsCycle`). -/
theorem isDangerous_iff_exists_isCycle_of_isOutLocallyFinite {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) :
    IsDangerous G ↔ ∃ (v : V) (c : TauCeti.ArrowWalk G.AdjHom v v), c.IsCycle := by
  rw [isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite hG,
    isAcyclic_iff_not_exists_isCycle, Classical.not_not]

/-- An out-locally finite digraph on an arbitrary vertex type `V` is non-dangerous if and only if
it is acyclic. -/
theorem not_isDangerous_iff_isAcyclic_of_isOutLocallyFinite {V : Type*} {G : Digraph V}
    (hG : G.IsOutLocallyFinite) : ¬ IsDangerous G ↔ G.IsAcyclic := by
  rw [isDangerous_iff_not_isAcyclic_of_isOutLocallyFinite hG, Classical.not_not]

/-- An out-locally finite digraph on Cantor space `ℕ → Fin 2` is dangerous if and only if it
contains a directed cycle. -/
theorem isDangerous_iff_exists_isDirectedCycle_cantor_of_isOutLocallyFinite
    {G : Digraph (ℕ → Fin 2)} (hG : G.IsOutLocallyFinite) :
    IsDangerous G ↔ ∃ C : List (ℕ → Fin 2), G.IsDirectedCycle C :=
  isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite hG

/-! ### Section 4: Infinite Intended-Domain Witnesses and Yablo Sharpness -/

/-- The infinite one-way ray digraph on `ℕ`, with directed arcs `i → i + 1`. -/
@[expose] def natRayDigraph : Digraph ℕ where
  Adj i j := j = i + 1

/-- Definitional unfolding of `natRayDigraph`. -/
theorem natRayDigraph_def : natRayDigraph = ⟨fun i j ↦ j = i + 1⟩ := rfl

/-- Adjacency characterization for `natRayDigraph`. -/
@[simp, grind =]
theorem natRayDigraph_adj {i j : ℕ} : natRayDigraph.Adj i j ↔ j = i + 1 := .rfl

/-- The infinite ray `natRayDigraph` is nonempty (`natRayDigraph ≠ ⊥`). -/
theorem natRayDigraph_ne_bot : natRayDigraph ≠ ⊥ := by
  intro h
  have hadj : (⊥ : Digraph ℕ).Adj 0 1 := h ▸ natRayDigraph_adj.mpr rfl
  exact hadj

/-- The infinite ray `natRayDigraph` is out-locally finite. -/
theorem isOutLocallyFinite_natRayDigraph : natRayDigraph.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]
  intro i
  refine (finite_singleton (i + 1)).subset fun j hj ↦ ?_
  exact mem_singleton_iff.mpr (natRayDigraph_adj.mp (mem_outNeighborSet_iff.mp hj))

private lemma lt_of_transGen_natRayDigraph {i j : ℕ} (h : TransGen natRayDigraph.Adj i j) :
    i < j := by
  induction h with
  | single hadj =>
    have heq := natRayDigraph_adj.mp hadj
    omega
  | tail _ hadj ih =>
    have heq := natRayDigraph_adj.mp hadj
    omega

/-- The infinite ray `natRayDigraph` is acyclic. -/
theorem isAcyclic_natRayDigraph : natRayDigraph.IsAcyclic :=
  isAcyclic_iff.mpr fun i hi ↦ Nat.lt_irrefl i (lt_of_transGen_natRayDigraph hi)

/-- The infinite ray `natRayDigraph` is not dangerous. -/
theorem not_isDangerous_natRayDigraph : ¬ IsDangerous natRayDigraph :=
  not_isDangerous_of_isOutLocallyFinite_of_isAcyclic isOutLocallyFinite_natRayDigraph
    isAcyclic_natRayDigraph

/-- The infinite ray digraph on `ℕ` augmented with the return arc `1 → 0`, creating the directed
2-cycle `0 → 1 → 0` while remaining out-locally finite. -/
@[expose] def natCyclicRayDigraph : Digraph ℕ where
  Adj i j := j = i + 1 ∨ (i = 1 ∧ j = 0)

/-- Definitional unfolding of `natCyclicRayDigraph`. -/
theorem natCyclicRayDigraph_def :
    natCyclicRayDigraph = ⟨fun i j ↦ j = i + 1 ∨ (i = 1 ∧ j = 0)⟩ := rfl

/-- Adjacency characterization for `natCyclicRayDigraph`. -/
@[simp, grind =]
theorem natCyclicRayDigraph_adj {i j : ℕ} :
    natCyclicRayDigraph.Adj i j ↔ j = i + 1 ∨ (i = 1 ∧ j = 0) := .rfl

/-- The cyclic ray `natCyclicRayDigraph` is nonempty (`natCyclicRayDigraph ≠ ⊥`). -/
theorem natCyclicRayDigraph_ne_bot : natCyclicRayDigraph ≠ ⊥ := by
  intro h
  have hadj : (⊥ : Digraph ℕ).Adj 0 1 := h ▸ natCyclicRayDigraph_adj.mpr (Or.inl rfl)
  exact hadj

/-- `natCyclicRayDigraph` is out-locally finite, as every vertex `i` has out-neighbors contained in
`{i + 1, 0}`. -/
theorem isOutLocallyFinite_natCyclicRayDigraph : natCyclicRayDigraph.IsOutLocallyFinite := by
  rw [isOutLocallyFinite_iff]
  intro i
  refine ((finite_singleton 0).insert (i + 1)).subset fun j hj ↦ ?_
  rcases natCyclicRayDigraph_adj.mp (mem_outNeighborSet_iff.mp hj) with rfl | ⟨-, rfl⟩
  · exact mem_insert (i + 1) {0}
  · exact mem_insert_of_mem (i + 1) (mem_singleton 0)

/-- `[0, 1]` forms a directed 2-cycle in `natCyclicRayDigraph`. -/
theorem isDirectedCycle_natCyclicRayDigraph : natCyclicRayDigraph.IsDirectedCycle [0, 1] := by
  rw [isDirectedCycle_iff]
  refine ⟨List.cons_ne_nil 0 [1], by decide, ?_, ?_⟩
  · rw [List.isChain_cons_cons]
    exact ⟨natCyclicRayDigraph_adj.mpr (Or.inl rfl), List.isChain_singleton _⟩
  · exact natCyclicRayDigraph_adj.mpr (Or.inr ⟨rfl, rfl⟩)

/-- `natCyclicRayDigraph` is dangerous. -/
theorem isDangerous_natCyclicRayDigraph : IsDangerous natCyclicRayDigraph :=
  (isDangerous_iff_exists_isDirectedCycle_of_isOutLocallyFinite
    isOutLocallyFinite_natCyclicRayDigraph).mpr ⟨[0, 1], isDirectedCycle_natCyclicRayDigraph⟩

/-- Joint separating witnesses on the infinite vertex type `ℕ`:
1. `natRayDigraph` is nonempty, out-locally finite, acyclic, and non-dangerous;
2. `natCyclicRayDigraph` is nonempty, out-locally finite, contains a directed cycle, and is
   dangerous;
3. `yabloDigraph` is nonempty, acyclic, not out-locally finite, and dangerous, witnessing that
   out-local finiteness cannot be omitted from the acyclic non-dangerousness theorem. -/
theorem locallyFinite_dangerous_dichotomy_witnesses :
    (natRayDigraph ≠ ⊥ ∧ natRayDigraph.IsOutLocallyFinite ∧
      natRayDigraph.IsAcyclic ∧ ¬ IsDangerous natRayDigraph) ∧
    (natCyclicRayDigraph ≠ ⊥ ∧ natCyclicRayDigraph.IsOutLocallyFinite ∧
      (∃ C : List ℕ, natCyclicRayDigraph.IsDirectedCycle C) ∧
      IsDangerous natCyclicRayDigraph) ∧
    (yabloDigraph ≠ ⊥ ∧ yabloDigraph.IsAcyclic ∧ ¬ yabloDigraph.IsOutLocallyFinite ∧
      IsDangerous yabloDigraph) :=
  ⟨⟨natRayDigraph_ne_bot, isOutLocallyFinite_natRayDigraph,
      isAcyclic_natRayDigraph, not_isDangerous_natRayDigraph⟩,
    ⟨natCyclicRayDigraph_ne_bot, isOutLocallyFinite_natCyclicRayDigraph,
      ⟨[0, 1], isDirectedCycle_natCyclicRayDigraph⟩,
      isDangerous_natCyclicRayDigraph⟩,
    ⟨yabloDigraph_ne_bot, isAcyclic_yabloDigraph, not_isOutLocallyFinite_yabloDigraph,
      isDangerous_yabloDigraph⟩⟩

end Papers.arxiv_2104_04626
