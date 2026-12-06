module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.MixedGraphs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Sizes of Switching Equivalence Classes: Cut-Edges and Mixed Cycles

This module formalizes the cut-edge bound and mixed-cycle equivalence-class cardinality formulas
from Section 4 (`main.tex:455-523`) of Monu Kadyan and Bikash Bhattacharjya, *Switching
equivalence
of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`), under standard Lean
axioms:

- **Theorem 4.1** (`main.tex:459-464`): every switching equivalence class of a mixed graph on `G`
  has cardinality at least `3 ^ |S|`, where `S` is the set of cut-edges (bridges) of `G`, with
  equality when `G` is a forest (`G.IsAcyclic`).
- **Mixed cycle class sizes** (`main.tex:503-523`): exact closed-form cardinality `|[C_n^φ]|` for
  every mixed cycle `M : MixedGraph (cycleGraph n)` of order `n ≥ 3` in terms of `n`'s parity and
  the cycle gain `ζ_{C_n^φ}(C_n) ∈ {1, -1, i, -i}`.

## Main declarations

- `Papers.arxiv_2103_13632.bridgeFinset`,
  `Papers.arxiv_2103_13632.MixedGraph.three_pow_card_bridges_le_card_switchingClass`,
  `Papers.arxiv_2103_13632.MixedGraph.card_switchingClass_eq_three_pow_of_isAcyclic`:
  cut-edge lower bound and forest equality for `|[G^φ]|`.
- `Papers.arxiv_2103_13632.cycleGraphWalk`,
  `Papers.arxiv_2103_13632.MixedGraph.card_switchingClass_cycleGraph_eq_alphaCount`,
  `Papers.arxiv_2103_13632.MixedGraph.card_switchingClass_cycleGraph`: canonical cycle walk of
  `cycleGraph n` (`n ≥ 3`) and exact closed-form switching class sizes of mixed cycles.

## Source correspondence

- Theorem 4.1 (`main.tex:459-464`):
  `MixedGraph.three_pow_card_bridges_le_card_switchingClass`,
  `MixedGraph.card_switchingClass_eq_three_pow_of_isAcyclic`.
- Mixed cycle theorem (`main.tex:503-523`):
  `MixedGraph.card_switchingClass_cycleGraph_eq_alphaCount`,
  `MixedGraph.card_switchingClass_cycleGraph`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix
open scoped Finset

section CutEdgeBound

variable {V : Type*}

/-- The finite set of all cut-edges (bridges) of a simple graph `G` with finite edge set. -/
@[expose] noncomputable def bridgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    Finset (Sym2 V) :=
  @Finset.filter _ G.IsBridge (Classical.decPred _) G.edgeFinset

theorem bridgeFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    bridgeFinset G = @Finset.filter _ G.IsBridge (Classical.decPred _) G.edgeFinset := rfl

@[simp, grind =]
theorem mem_bridgeFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet] {e : Sym2 V} :
    e ∈ bridgeFinset G ↔ e ∈ G.edgeSet ∧ G.IsBridge e := by
  classical
  simp [bridgeFinset_def]

namespace MixedGraph

/-- **Cut-edge lower bound on switching class size**: if `S = bridgeFinset G` is the set of all
cut-edges of `G`, then every mixed graph `M : MixedGraph G` has switching equivalence class of
size at least `3 ^ #S`. -/
theorem three_pow_card_bridges_le_card_switchingClass [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (M : MixedGraph G) :
    3 ^ #(bridgeFinset G) ≤ Nat.card M.switchingClass := by
  classical
  have hrep_ex : ∀ b : bridgeFinset G, ∃ p : V × V, s(p.1, p.2) = b.1 ∧ G.Adj p.1 p.2 := by
    rintro ⟨e, he⟩
    have heG : e ∈ G.edgeSet := (mem_bridgeFinset_iff.mp he).1
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl, G.mem_edgeSet.mp heG⟩
  let rep : bridgeFinset G → V × V := fun b ↦ (hrep_ex b).choose
  have hrep_eq : ∀ b : bridgeFinset G, s((rep b).1, (rep b).2) = b.1 :=
    fun b ↦ (hrep_ex b).choose_spec.1
  have hrep_adj : ∀ b : bridgeFinset G, G.Adj (rep b).1 (rep b).2 :=
    fun b ↦ (hrep_ex b).choose_spec.2
  have hrep_ne : ∀ b : bridgeFinset G, (rep b).1 ≠ (rep b).2 := fun b ↦ (hrep_adj b).ne
  let modify : (bridgeFinset G → mixedGainFinset) → M.switchingClass := fun g ↦
    let A : Matrix V V ℂ := Matrix.of fun u v ↦
      if h : G.Adj u v then
        if hb : s(u, v) ∈ bridgeFinset G then
          let b : bridgeFinset G := ⟨s(u, v), hb⟩
          if u = (rep b).1 then (g b : ℂ) else star (g b : ℂ)
        else M.hermitianMatrix u v
      else 0
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h : G.Adj u v
      · have hs : G.Adj v u := h.symm
        by_cases hb : s(u, v) ∈ bridgeFinset G
        · have hbs : s(v, u) ∈ bridgeFinset G := Sym2.eq_swap ▸ hb
          let b : bridgeFinset G := ⟨s(u, v), hb⟩
          have hb_swap : (⟨s(v, u), hbs⟩ : bridgeFinset G) = b := Subtype.ext Sym2.eq_swap
          simp only [A, Matrix.of_apply, h, hs, hb, hbs, ↓reduceDIte, hb_swap]
          rcases Sym2.eq_iff.mp (hrep_eq b).symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hvn : v ≠ (rep b).1 := hv ▸ (hrep_ne b).symm
            rw [ite_eq_right hvn, ite_eq_left hu, star_star]
          · have hun : u ≠ (rep b).1 := hu ▸ (hrep_ne b).symm
            rw [ite_eq_left hv, ite_eq_right hun]
        · have hbs : s(v, u) ∉ bridgeFinset G := fun h' ↦ hb (Sym2.eq_swap ▸ h')
          simp only [A, Matrix.of_apply, h, hs, hb, hbs, ↓reduceDIte]
          exact M.hermitianMatrix_isHermitian.apply u v
      · have hs : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [A, h, hs]
    have hA_0 : ∀ u v, ¬ G.Adj u v → A u v = 0 := fun u v h ↦ by simp [A, h]
    have hA_mix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset := fun u v h ↦ by
      simp only [A, Matrix.of_apply, h, ↓reduceDIte]
      split_ifs
      · exact (g _).2
      · exact star_mem_mixedGainFinset_iff.mpr (g _).2
      · exact M.hermitianMatrix_apply_mem_mixedGainFinset h
    have hA_in := inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := matrixGraph_of_mixed hA_in hA_0 hA_mix
    let N := ofHermitianMatrix hA_in hA_graph hA_mix
    have hsw : M.IsSwitchingEquiv N := by
      rw [MixedGraph.isSwitchingEquiv_iff]
      refine isSwitchingEquiv_of_eq_on_non_bridges M.hermitianMatrix_inHermitianGainSet
        N.hermitianMatrix_inHermitianGainSet M.matrixGraph_hermitianMatrix
        N.matrixGraph_hermitianMatrix fun u v huv hnotbr ↦ ?_
      have hnb : s(u, v) ∉ bridgeFinset G := fun hm ↦ hnotbr (mem_bridgeFinset_iff.mp hm).2
      simp only [N, hermitianMatrix_ofHermitianMatrix, A, Matrix.of_apply, huv, hnb, ↓reduceDIte]
    ⟨N, hsw⟩
  have hmod_inj : Function.Injective modify := by
    intro g₁ g₂ hEq
    have hmat : (modify g₁).1.hermitianMatrix = (modify g₂).1.hermitianMatrix :=
      congrArg (fun x : M.switchingClass ↦ x.1.hermitianMatrix) hEq
    funext b
    have hadjb := hrep_adj b
    have hmem : s((rep b).1, (rep b).2) ∈ bridgeFinset G := by rw [hrep_eq b]; exact b.2
    have hbeq : (⟨s((rep b).1, (rep b).2), hmem⟩ : bridgeFinset G) = b := Subtype.ext (hrep_eq b)
    have heval := congrFun (congrFun hmat (rep b).1) (rep b).2
    simp only [modify, hermitianMatrix_ofHermitianMatrix, Matrix.of_apply, hadjb, hmem,
      ↓reduceDIte, hbeq, ↓reduceIte] at heval
    exact Subtype.ext heval
  have hcard : Nat.card (bridgeFinset G → mixedGainFinset) = 3 ^ #(bridgeFinset G) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      card_mixedGainFinset]
  rw [← hcard]
  exact Nat.card_le_card_of_injective modify hmod_inj

/-- **Forest switching class size equality**: if `G` is acyclic (a forest), then every mixed graph
`M : MixedGraph G` has switching equivalence class of size `3 ^ #(bridgeFinset G)`
(which equals `3 ^ G.edgeFinset.card`). -/
theorem card_switchingClass_eq_three_pow_of_isAcyclic [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsAcyclic) (M : MixedGraph G) :
    Nat.card M.switchingClass = 3 ^ #(bridgeFinset G) := by
  have hall : M.switchingClass = Set.univ := Set.eq_univ_iff_forall.mpr fun N ↦
    isSwitchingEquiv_of_isAcyclic M.hermitianMatrix_inHermitianGainSet
      N.hermitianMatrix_inHermitianGainSet M.matrixGraph_hermitianMatrix
      N.matrixGraph_hermitianMatrix hG
  have hbr : bridgeFinset G = G.edgeFinset := by
    ext e
    rw [mem_bridgeFinset_iff, mem_edgeFinset]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    induction e using Sym2.ind with
    | _ u v => exact isAcyclic_iff_forall_adj_isBridge.mp hG (G.mem_edgeSet.mp he)
  rw [hall, Nat.card_univ, card_eq_three_pow, hbr]

end MixedGraph

end CutEdgeBound

section MixedCycleClassSizes

open scoped Fin.CommRing

/-- Iterated `+ 1` on `Fin n`, avoiding dependent casts in `cycleStepWalk` endpoints. -/
def finIterAdd {n : ℕ} [NeZero n] : ℕ → Fin n → Fin n
  | 0, x => x
  | m + 1, x => finIterAdd m (x + 1)

private lemma finIterAdd_eq {n : ℕ} [NeZero n] :
    ∀ (m : ℕ) (x : Fin n), finIterAdd m x = x + (m : Fin n)
  | 0, x => by simp [finIterAdd]
  | m + 1, x => by
    rw [finIterAdd, finIterAdd_eq m (x + 1)]
    push_cast
    ring

/-- Walk of `m` forward steps `x → x + 1 → ⋯ → x + m` in `cycleGraph n`. -/
def cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (x : Fin n), (cycleGraph n).Walk x (finIterAdd m x)
  | 0, _ => Walk.nil
  | m + 1, x =>
    Walk.cons (TauCeti.cycleGraph_adj_add_one hn x) (cycleStepWalk hn m (x + 1))

private lemma length_cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (m : ℕ) (x : Fin n) :
    (cycleStepWalk hn m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change (Walk.cons (TauCeti.cycleGraph_adj_add_one hn x) (cycleStepWalk hn m (x + 1))).length =
      m + 1
    rw [Walk.length_cons, ih]

private lemma walkGain_cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (m : ℕ) (x : Fin n),
      walkGain A (cycleStepWalk hn m x) =
        ∏ j ∈ Finset.range m, A (x + (j : Fin n)) (x + (j : Fin n) + 1)
  | 0, _ => rfl
  | m + 1, x => by
    change walkGain A
      (Walk.cons (TauCeti.cycleGraph_adj_add_one hn x) (cycleStepWalk hn m (x + 1))) = _
    rw [walkGain_cons, walkGain_cycleStepWalk hn A m (x + 1),
      Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm (A x (x + 1))]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : x + 1 + (j : Fin n) = x + ((j + 1 : ℕ) : Fin n) := by push_cast; ring
    rw [hj]

private lemma support_tail_cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (x : Fin n),
      (cycleStepWalk hn m x).support.tail =
        (List.range m).map (fun j : ℕ ↦ x + (j : Fin n) + 1)
  | 0, _ => rfl
  | m + 1, x => by
    change (Walk.cons (TauCeti.cycleGraph_adj_add_one hn x)
      (cycleStepWalk hn m (x + 1))).support.tail = _
    rw [Walk.support_cons, List.tail_cons]
    have hcons : ∀ {u v : Fin n} (w : (cycleGraph n).Walk u v), w.support = u :: w.support.tail :=
      fun w ↦ by cases w <;> rfl
    rw [hcons, support_tail_cycleStepWalk hn m (x + 1), List.range_succ_eq_map, List.map_cons,
      List.map_map, Nat.cast_zero, add_zero]
    refine congrArg ((x + 1) :: ·) (List.map_congr_left fun j _ ↦ ?_)
    dsimp only [Function.comp_def]
    push_cast; ring

private lemma edges_cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (x : Fin n),
      (cycleStepWalk hn m x).edges =
        (List.range m).map (fun j : ℕ ↦ s(x + (j : Fin n), x + (j : Fin n) + 1))
  | 0, _ => rfl
  | m + 1, x => by
    change (Walk.cons (TauCeti.cycleGraph_adj_add_one hn x) (cycleStepWalk hn m (x + 1))).edges = _
    rw [Walk.edges_cons, edges_cycleStepWalk hn m (x + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.cast_zero, add_zero]
    refine congrArg (s(x, x + 1) :: ·) (List.map_congr_left fun j _ ↦ ?_)
    dsimp only [Function.comp_def]
    have hj : x + 1 + (j : Fin n) = x + ((j + 1 : ℕ) : Fin n) := by push_cast; ring
    rw [hj]

/-- The canonical cycle walk `0 → 1 → ⋯ → (n - 1) → 0` of length `n` in `cycleGraph n` (`n ≥ 3`). -/
def cycleGraphWalk {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  let _ : NeZero n := ⟨by omega⟩
  (cycleStepWalk hn n 0).copy (Fin.ext (Nat.zero_mod n))
    (by
      rw [finIterAdd_eq]
      ext
      simp)

/-- `cycleGraphWalk hn` has length `n`. -/
@[simp]
theorem length_cycleGraphWalk {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraphWalk hn).length = n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [cycleGraphWalk, Walk.length_copy, length_cycleStepWalk]

/-- Walk gain of `cycleGraphWalk hn` equals `∏ i : Fin n, A i (i + 1)`. -/
theorem walkGain_cycleGraphWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    walkGain A (cycleGraphWalk hn) = ∏ i : Fin n, A i (i + 1) := by
  rw [cycleGraphWalk, walkGain_copy, walkGain_cycleStepWalk]
  refine Finset.prod_nbij (fun j ↦ (j : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i hi j hj hEq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hv := congrArg Fin.val hEq
      simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv)
    (fun k _ ↦ ⟨k.1, Finset.mem_coe.mpr (Finset.mem_range.mpr k.2), by simp⟩)
    (fun j _ ↦ by simp)

/-- `cycleGraphWalk hn` is a simple cycle in `cycleGraph n`. -/
theorem isCycle_cycleGraphWalk {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraphWalk hn).IsCycle := by
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hcast_inj : ∀ i < n, ∀ j < n, ((i : Fin n) = (j : Fin n)) → i = j := fun i hi j hj h ↦ by
    have hv := congrArg Fin.val h
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, fun hnil ↦ by
    have hl := congrArg Walk.length hnil
    rw [length_cycleGraphWalk, Walk.length_nil] at hl; omega, ?_⟩
  · rw [cycleGraphWalk, Walk.edges_copy, edges_cycleStepWalk,
      List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    simp only [zero_add] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hcast_inj i hi j hj h1
    · exfalso
      have h2' : (i : Fin n) + 1 + 1 = (i : Fin n) := by rw [h2, ← h1]
      have h11 : ((1 : Fin n) + 1).1 = 2 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hzero : (1 : Fin n) + 1 = 0 :=
        add_left_cancel (a := (i : Fin n)) (by rw [add_zero, ← add_assoc, h2'])
      have hv := congrArg Fin.val hzero
      rw [h11, Fin.val_zero] at hv
      omega
  · rw [cycleGraphWalk, Walk.support_copy, support_tail_cycleStepWalk,
      List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    simp only [zero_add] at heq
    exact hcast_inj i hi j hj (add_right_cancel heq)

private lemma isSwitchingEquiv_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n)
    (M N : MixedGraph (cycleGraph n)) :
    M.IsSwitchingEquiv N ↔
      walkGain M.hermitianMatrix (cycleGraphWalk hn) =
        walkGain N.hermitianMatrix (cycleGraphWalk hn) := by
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun h ↦ h.walkGain_eq_of_closed (cycleGraphWalk hn), fun hprod ↦ ?_⟩
  rw [walkGain_cycleGraphWalk, walkGain_cycleGraphWalk] at hprod
  rw [MixedGraph.isSwitchingEquiv_iff, isSwitchingEquiv_iff_entrywise]
  have hunit : ∀ (K : MixedGraph (cycleGraph n)) (i : Fin n),
      ∃ g : fourthRootsSubgroup, (g : ℂ) = K.hermitianMatrix i (i + 1) := fun K i ↦
    mixedGainFinset_subset_fourthRootsSubgroup
      (K.hermitianMatrix_apply_mem_mixedGainFinset (TauCeti.cycleGraph_adj_add_one hn i))
  let mG : Fin n → fourthRootsSubgroup := fun i ↦ (hunit M i).choose
  let nG : Fin n → fourthRootsSubgroup := fun i ↦ (hunit N i).choose
  have hmG : ∀ i : Fin n, ((mG i : Circle) : ℂ) = M.hermitianMatrix i (i + 1) :=
    fun i ↦ (hunit M i).choose_spec
  have hnG : ∀ i : Fin n, ((nG i : Circle) : ℂ) = N.hermitianMatrix i (i + 1) :=
    fun i ↦ (hunit N i).choose_spec
  have hprod_grp : ∏ i : Fin n, mG i = ∏ i : Fin n, nG i := by
    apply Subtype.ext; apply Circle.coe_injective
    have hcoe : ∀ (s : Finset (Fin n)) (f : Fin n → fourthRootsSubgroup),
        (((∏ i ∈ s, f i : fourthRootsSubgroup) : Circle) : ℂ) =
          ∏ i ∈ s, ((f i : Circle) : ℂ) := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Subgroup.coe_mul, Circle.coe_mul, ih]
    rw [hcoe Finset.univ mG, hcoe Finset.univ nG]
    simpa [hmG, hnG] using hprod
  let r : ℕ → fourthRootsSubgroup := fun j ↦
    if hj : j < n then (mG ⟨j, hj⟩)⁻¹ * nG ⟨j, hj⟩ else 1
  let θ' : Fin n → fourthRootsSubgroup := fun k ↦ ∏ j ∈ Finset.range k.1, r j
  have hstep : ∀ i : Fin n, (θ' i)⁻¹ * mG i * θ' (i + 1) = nG i := by
    intro i
    by_cases hlt : i.1 + 1 < n
    · have hi1 : (i + 1 : Fin n).1 = i.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      have hθ1 : θ' (i + 1) = θ' i * ((mG i)⁻¹ * nG i) := by
        simp only [θ', hi1, Finset.prod_range_succ, r, i.2, ↓reduceDIte, Fin.eta]
      rw [hθ1, mul_comm (θ' i)⁻¹ (mG i), mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    · have hilast : i.1 + 1 = n := by omega
      have hi1 : (i + 1 : Fin n) = 0 := by
        apply Fin.ext
        rw [Fin.val_add, h1val, hilast, Nat.mod_self, Fin.val_zero]
      have hθ0 : θ' (i + 1) = 1 := by simp [θ', hi1]
      rw [hθ0, mul_one]
      have hr_prod : ∏ j ∈ Finset.range n, r j = 1 := by
        have hbij : ∏ j ∈ Finset.range n, r j = ∏ k : Fin n, ((mG k)⁻¹ * nG k) := by
          refine Finset.prod_nbij (fun j ↦ ⟨j % n, Nat.mod_lt _ (by omega)⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb hEq ↦ by
              rw [Finset.mem_coe, Finset.mem_range] at ha hb
              have hv := congrArg Fin.val hEq
              simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv)
            (fun k _ ↦ ⟨k.1, Finset.mem_coe.mpr (Finset.mem_range.mpr k.2), by
              ext; exact Nat.mod_eq_of_lt k.2⟩)
            (fun j hj ↦ by
              have hj' := Finset.mem_range.mp hj
              simp [r, hj', Nat.mod_eq_of_lt hj'])
        rw [hbij, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hprod_grp, inv_mul_cancel]
      have hr_split : ∏ j ∈ Finset.range n, r j = θ' i * ((mG i)⁻¹ * nG i) := by
        rw [← hilast, Finset.prod_range_succ]
        simp [θ', r, i.2]
      rw [hr_prod] at hr_split
      have hinv : (θ' i)⁻¹ = (mG i)⁻¹ * nG i :=
        inv_eq_of_mul_eq_one_right hr_split.symm
      rw [hinv, mul_comm ((mG i)⁻¹) (nG i), mul_assoc, inv_mul_cancel, mul_one]
  have hcoe_step : ∀ i : Fin n,
      star ((θ' i : Circle) : ℂ) * M.hermitianMatrix i (i + 1) * ((θ' (i + 1) : Circle) : ℂ) =
        N.hermitianMatrix i (i + 1) := fun i ↦ by
    have hs : ((((θ' i)⁻¹ * mG i * θ' (i + 1) : fourthRootsSubgroup) : Circle) : ℂ) =
        (((nG i : fourthRootsSubgroup) : Circle) : ℂ) :=
      congrArg (fun g : fourthRootsSubgroup ↦ ((g : Circle) : ℂ)) (hstep i)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Circle.coe_mul, Circle.coe_mul,
      Circle.coe_inv_eq_conj, hmG, hnG] at hs
    exact hs
  refine ⟨θ', fun u v ↦ ?_⟩
  by_cases hadj : (cycleGraph n).Adj u v
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact hcoe_step u
    · have hs := congrArg star (hcoe_step v)
      rw [star_mul, star_mul, star_star, M.hermitianMatrix_isHermitian.apply (v + 1) v,
        N.hermitianMatrix_isHermitian.apply (v + 1) v, ← mul_assoc] at hs
      exact hs
  · rw [MixedGraph.hermitianMatrix_apply_of_not_adj hadj,
      MixedGraph.hermitianMatrix_apply_of_not_adj hadj]
    ring

namespace MixedGraph

/-- For any `n ≥ 3` and mixed cycle `M : MixedGraph (cycleGraph n)`, the size of its switching
equivalence class equals `alphaCount n (walkGain M.hermitianMatrix (cycleGraphWalk hn))`. -/
theorem card_switchingClass_cycleGraph_eq_alphaCount {n : ℕ} (hn : 3 ≤ n)
    (M : MixedGraph (cycleGraph n)) :
    Nat.card M.switchingClass =
      alphaCount n (walkGain M.hermitianMatrix (cycleGraphWalk hn)) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let x := walkGain M.hermitianMatrix (cycleGraphWalk hn)
  let S := (mixedGainTuples n).filter (fun z ↦ tupleGain z = x)
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h2ne : (1 : Fin n) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    omega
  let toTuple : MixedGraph (cycleGraph n) → (Fin n → ℂ) :=
    fun N i ↦ N.hermitianMatrix i (i + 1)
  have hto_mem : ∀ N : MixedGraph (cycleGraph n), toTuple N ∈ mixedGainTuples n := fun N ↦
    mem_mixedGainTuples.mpr fun i ↦
      N.hermitianMatrix_apply_mem_mixedGainFinset (TauCeti.cycleGraph_adj_add_one hn i)
  have hto_gain : ∀ N : MixedGraph (cycleGraph n),
      tupleGain (toTuple N) = walkGain N.hermitianMatrix (cycleGraphWalk hn) := fun N ↦
    (walkGain_cycleGraphWalk hn N.hermitianMatrix).symm
  let fromTuple : S → MixedGraph (cycleGraph n) := fun z ↦
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u v ↦
      if v = u + 1 then z.1 u
      else if u = v + 1 then star (z.1 v)
      else 0
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h1 : v = u + 1
      · have h2 : u ≠ v + 1 := fun h2' ↦
          h2ne (add_left_cancel (a := u) (by rw [add_zero, ← add_assoc, ← h1, ← h2']))
        have hnot : ¬ (u = u + 1 + 1) := fun h' ↦ h2 (by rw [h1]; exact h')
        simp [A, h1, hnot]
      · by_cases h2 : u = v + 1
        · have hnot : ¬ (v = v + 1 + 1) := fun h' ↦
            h2ne (add_left_cancel (a := v) (by rw [add_zero, ← add_assoc, ← h']))
          simp [A, h2, hnot]
        · simp [A, h1, h2]
    have hA_0 : ∀ u v, ¬ (cycleGraph n).Adj u v → A u v = 0 := fun u v hnadj ↦ by
      have h1 : v ≠ u + 1 := fun h ↦ hnadj (h ▸ TauCeti.cycleGraph_adj_add_one hn u)
      have h2 : u ≠ v + 1 := fun h ↦ hnadj (h ▸ (TauCeti.cycleGraph_adj_add_one hn v).symm)
      simp [A, h1, h2]
    have hA_mix : ∀ u v, (cycleGraph n).Adj u v → A u v ∈ mixedGainFinset := fun u v hadj ↦ by
      have hz := mem_mixedGainTuples.mp (Finset.mem_filter.mp z.2).1
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · simp [A, hz u]
      · have hnot : v ≠ v + 1 + 1 := fun h' ↦
          h2ne (add_left_cancel (a := v) (by rw [add_zero, ← add_assoc, ← h']))
        simp only [A, Matrix.of_apply, hnot, ↓reduceIte]
        exact star_mem_mixedGainFinset_iff.mpr (hz v)
    have hA_in := inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := matrixGraph_of_mixed hA_in hA_0 hA_mix
    ofHermitianMatrix hA_in hA_graph hA_mix
  have hfrom_to : ∀ z : S, toTuple (fromTuple z) = z.1 := fun z ↦ by
    funext i
    simp [toTuple, fromTuple, hermitianMatrix_ofHermitianMatrix]
  let e : M.switchingClass ≃ S :=
    { toFun := fun N ↦ ⟨toTuple N.1, Finset.mem_filter.mpr ⟨hto_mem N.1, by
        rw [hto_gain N.1]
        exact ((isSwitchingEquiv_cycleGraph_iff hn M N.1).mp N.2).symm⟩⟩
      invFun := fun z ↦ ⟨fromTuple z, (isSwitchingEquiv_cycleGraph_iff hn M (fromTuple z)).mpr <| by
        rw [← hto_gain (fromTuple z), hfrom_to z]
        exact (Finset.mem_filter.mp z.2).2.symm⟩
      left_inv := fun N ↦ Subtype.ext <| hermitianMatrix_injective <| by
        ext u v
        by_cases hadj : (cycleGraph n).Adj u v
        · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact congrFun (hfrom_to _) u
          · let z : S := ⟨toTuple N.1, Finset.mem_filter.mpr ⟨hto_mem N.1, by
              rw [hto_gain N.1]; exact ((isSwitchingEquiv_cycleGraph_iff hn M N.1).mp N.2).symm⟩⟩
            have h1 := (fromTuple z).hermitianMatrix_isHermitian.apply v (v + 1)
            have h2 := N.1.hermitianMatrix_isHermitian.apply v (v + 1)
            have h3 : (fromTuple z).hermitianMatrix v (v + 1) = N.1.hermitianMatrix v (v + 1) :=
              congrFun (hfrom_to z) v
            change (fromTuple z).hermitianMatrix (v + 1) v = N.1.hermitianMatrix (v + 1) v
            calc (fromTuple z).hermitianMatrix (v + 1) v
                = star ((fromTuple z).hermitianMatrix v (v + 1)) := by
                  simpa using congrArg star h1
              _ = star (N.1.hermitianMatrix v (v + 1)) := congrArg star h3
              _ = N.1.hermitianMatrix (v + 1) v := by
                  simpa using (congrArg star h2).symm
        · rw [hermitianMatrix_apply_of_not_adj hadj, hermitianMatrix_apply_of_not_adj hadj]
      right_inv := fun z ↦ Subtype.ext (hfrom_to z) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, alphaCount_def]

/-- **Closed-form size of switching equivalence classes of mixed cycles**: for `n ≥ 3` and a mixed
cycle `M : MixedGraph (cycleGraph n)` with cycle gain
`g = walkGain M.hermitianMatrix (cycleGraphWalk hn)`:
- `(3^n + 1) / 4` when `Odd n` and `g ∈ {1, i, -i}`,
- `(3^n - 3) / 4` when `Odd n` and `g = -1`,
- `(3^n + 3) / 4` when `Even n` and `g = 1`,
- `(3^n - 1) / 4` when `Even n` and `g ∈ {-1, i, -i}`. -/
theorem card_switchingClass_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (M : MixedGraph (cycleGraph n)) :
    let g := walkGain M.hermitianMatrix (cycleGraphWalk hn)
    (Odd n → (g = 1 ∨ g = Complex.I ∨ g = -Complex.I) →
      Nat.card M.switchingClass = (3 ^ n + 1) / 4) ∧
    (Odd n → g = -1 → Nat.card M.switchingClass = (3 ^ n - 3) / 4) ∧
    (Even n → g = 1 → Nat.card M.switchingClass = (3 ^ n + 3) / 4) ∧
    (Even n → (g = -1 ∨ g = Complex.I ∨ g = -Complex.I) →
      Nat.card M.switchingClass = (3 ^ n - 1) / 4) := by
  intro g
  rw [card_switchingClass_cycleGraph_eq_alphaCount hn M]
  change (Odd n → (g = 1 ∨ g = Complex.I ∨ g = -Complex.I) → alphaCount n g = (3 ^ n + 1) / 4) ∧
    (Odd n → g = -1 → alphaCount n g = (3 ^ n - 3) / 4) ∧
    (Even n → g = 1 → alphaCount n g = (3 ^ n + 3) / 4) ∧
    (Even n → (g = -1 ∨ g = Complex.I ∨ g = -Complex.I) → alphaCount n g = (3 ^ n - 1) / 4)
  refine ⟨fun ho hg ↦ ?_, fun ho hg ↦ ?_, fun he hg ↦ ?_, fun he hg ↦ ?_⟩
  · rcases hg with hg | hg | hg <;> rw [hg]
    · exact alphaCount_eq_of_odd_one ho
    · exact alphaCount_eq_of_odd_I ho
    · exact alphaCount_eq_of_odd_neg_I ho
  · rw [hg]; exact alphaCount_eq_of_odd_neg_one ho
  · rw [hg]; exact alphaCount_eq_of_even_one he
  · rcases hg with hg | hg | hg <;> rw [hg]
    · exact alphaCount_eq_of_even_neg_one he
    · exact alphaCount_eq_of_even_I he
    · exact alphaCount_eq_of_even_neg_I he

end MixedGraph

end MixedCycleClassSizes

attribute [nolint defsWithUnderscore] bridgeFinset cycleGraphWalk cycleStepWalk finIterAdd

end Papers.arxiv_2103_13632
