module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.Discretization
public import Papers.arxiv_2112_05641.CycleStitching
public import Papers.arxiv_2112_05641.SurroundingBounds

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Backbone Crossing Events, Measurability, Cycle Bridge, and Lemma 3 (`fn_lem`)

This module defines the stochastic events `fnEvent` ($F_n$), `inEvent` ($I_n$), `jnEvent` ($J_n$),
and `hnEvent` ($H_n$) from Sections 3–4 of Ganesan (`arXiv:2112.05641`), proves their
measurability, bridges `hnEvent` into `CycleStitching.exists_bridgedHamiltonianCycle_of_backbone`,
establishes a sharp uniform sparse-cell bound using `< L ↔ ≤ L - 1`, and proves Lemma 3
(`fn_lem`, `(3.7)`) together with `(4.1)` (`fn_fin_est`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval ProbabilityTheory

section EventsAndBridge

/-- Predicate characterizing the unique `8`-connected dense component `B` containing all horizontal
and vertical strip crossings of `dense`. -/
def IsBackboneComp (N M K : ℕ) (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (B : Set (Fin N × Fin N)) : Prop :=
  (∃ A₀ : Fin N × Fin N, dense A₀ = true ∧ B = denseComp N dense A₀) ∧
  (∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
    (fun w ↦ horizStripDense hN dense r w = true) p ∧
    ∀ w ∈ p, ∃ ij ∈ B, gridCoord N ij = w + ![0, ((r.1 * M : ℕ) : ℤ)]) ∧
  (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
    (fun w ↦ vertStripDense hN dense c w = true) q ∧
    ∀ w ∈ q, ∃ ij ∈ B, gridCoord N ij = w + ![((c.1 * M : ℕ) : ℤ), 0])

theorem isBackboneComp_def (N M K : ℕ) (hN : N = K * M) (dense : Fin N × Fin N → Bool)
    (B : Set (Fin N × Fin N)) :
    IsBackboneComp N M K hN dense B =
      ((∃ A₀ : Fin N × Fin N, dense A₀ = true ∧ B = denseComp N dense A₀) ∧
      (∀ r : Fin K, ∃ p, IsBoxMooreLRCrossing N M
        (fun w ↦ horizStripDense hN dense r w = true) p ∧
        ∀ w ∈ p, ∃ ij ∈ B, gridCoord N ij = w + ![0, ((r.1 * M : ℕ) : ℤ)]) ∧
      (∀ c : Fin K, ∃ q, IsBoxMooreTBCrossing M N
        (fun w ↦ vertStripDense hN dense c w = true) q ∧
        ∀ w ∈ q, ∃ ij ∈ B, gridCoord N ij = w + ![((c.1 * M : ℕ) : ℤ), 0])) := by rfl

private lemma shift_horiz_mem_inBox {N M K : ℕ} (hN : N = K * M) (r : Fin K)
    {w : Fin 2 → ℤ} (hw : w ∈ inBox N M) :
    w + ![0, ((r.1 * M : ℕ) : ℤ)] ∈ inBox N N := by
  rw [mem_inBox_iff] at hw ⊢
  have hm : r.1 * M + M ≤ K * M := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right M r.isLt
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma shift_vert_mem_inBox {N M K : ℕ} (hN : N = K * M) (c : Fin K)
    {w : Fin 2 → ℤ} (hw : w ∈ inBox M N) :
    w + ![((c.1 * M : ℕ) : ℤ), 0] ∈ inBox N N := by
  rw [mem_inBox_iff] at hw ⊢
  have hm : c.1 * M + M ≤ K * M := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right M c.isLt
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem IsBackboneComp.unique {N M K : ℕ} (hK : 0 < K) (hN : N = K * M)
    {dense : Fin N × Fin N → Bool} {B₁ B₂ : Set (Fin N × Fin N)}
    (hB₁ : IsBackboneComp N M K hN dense B₁) (hB₂ : IsBackboneComp N M K hN dense B₂) :
    B₁ = B₂ := by
  let r₀ : Fin K := ⟨0, hK⟩
  obtain ⟨p, hp_cr, hp_B₁⟩ := hB₁.2.1 r₀
  obtain ⟨q, hq_cr, hq_B₂⟩ := hB₂.2.2 r₀
  let shH : Fin 2 → ℤ := ![0, ((r₀.1 * M : ℕ) : ℤ)]
  let shV : Fin 2 → ℤ := ![((r₀.1 * M : ℕ) : ℤ), 0]
  have hp_box : IsBoxMooreLRCrossing N N (denseAt N dense) (p.map (· + shH)) := by
    rw [isBoxMooreLRCrossing_iff] at hp_cr ⊢
    obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := hp_cr
    refine ⟨by simp [hne], hnd.map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
    · intro v hv; rw [List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨shift_horiz_mem_inBox hN r₀ (hmem w hw).1,
        (horizStripDense_eq_true_iff hN dense r₀ (hmem w hw).1).mp (hmem w hw).2⟩
    · rw [List.isChain_map]; refine hc.imp fun a b hab ↦ ?_
      rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
      exact mooreLatticeGraph_adj.mp hab
    · rw [List.head_map]; simpa [shH] using hh
    · rw [List.getLast_map]; simpa [shH] using hl
  have hq_box : IsBoxMooreTBCrossing N N (denseAt N dense) (q.map (· + shV)) := by
    rw [isBoxMooreTBCrossing_iff] at hq_cr ⊢
    obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := hq_cr
    refine ⟨by simp [hne], hnd.map (fun _ _ h ↦ add_right_cancel h), ?_, ?_, ?_, ?_⟩
    · intro v hv; rw [List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨shift_vert_mem_inBox hN r₀ (hmem w hw).1,
        (vertStripDense_eq_true_iff hN dense r₀ (hmem w hw).1).mp (hmem w hw).2⟩
    · rw [List.isChain_map]; refine hc.imp fun a b hab ↦ ?_
      rw [mooreLatticeGraph_adj, intLInfDist_def, add_sub_add_right_eq_sub]
      exact mooreLatticeGraph_adj.mp hab
    · rw [List.head_map]; simpa [shV] using hh
    · rw [List.getLast_map]; simpa [shV] using hl
  obtain ⟨u, hu_p, v, hv_q, huv⟩ := mooreLR_touches_mooreTB hp_box hq_box
  rw [List.mem_map] at hu_p hv_q
  obtain ⟨w₁, hw₁, rfl⟩ := hu_p
  obtain ⟨w₂, hw₂, rfl⟩ := hv_q
  obtain ⟨ij₁, hij₁_B, hij₁_eq⟩ := hp_B₁ w₁ hw₁
  obtain ⟨ij₂, hij₂_B, hij₂_eq⟩ := hq_B₂ w₂ hw₂
  obtain ⟨A₁, hA₁_d, hB₁_eq⟩ := hB₁.1
  obtain ⟨A₂, hA₂_d, hB₂_eq⟩ := hB₂.1
  have hij₁_d : dense ij₁ = true := dense_of_mem_denseComp (hB₁_eq ▸ hij₁_B)
  have hij₂_d : dense ij₂ = true := dense_of_mem_denseComp (hB₂_eq ▸ hij₂_B)
  have hcomp_eq : denseComp N dense ij₁ = denseComp N dense ij₂ :=
    denseComp_eq_of_adj hij₁_d hij₂_d (hij₁_eq.symm ▸ hij₂_eq.symm ▸ huv)
  rw [hB₁_eq, ← denseComp_eq_of_mem (hB₁_eq ▸ hij₁_B), hcomp_eq,
    denseComp_eq_of_mem (hB₂_eq ▸ hij₂_B), ← hB₂_eq]

/-- Backbone crossing event `F_n` from `(3.6)` (`q_n_def`). -/
def fnEvent (n N M K L : ℕ) (hN : N = K * M) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | HasBackboneCrossings N M K hN (isDenseCell L ω)}

theorem fnEvent_def (n N M K L : ℕ) (hN : N = K * M) :
    fnEvent n N M K L hN = {ω | HasBackboneCrossings N M K hN (isDenseCell L ω)} := by rfl

@[simp]
theorem mem_fnEvent {n N M K L : ℕ} {hN : N = K * M}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ fnEvent n N M K L hN ↔ HasBackboneCrossings N M K hN (isDenseCell L ω) := by rfl

/-- Cell-wise isolated dense component event `I(A)` from `(4.2)` (`za_def`). -/
def inCellEvent (n N M K L : ℕ) (hN : N = K * M) (A : Fin N × Fin N) :
    Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | HasBackboneCrossings N M K hN (isDenseCell L ω) ∧ isDenseCell L ω A = true ∧
    ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧ denseComp N (isDenseCell L ω) A ≠ B}

theorem inCellEvent_def (n N M K L : ℕ) (hN : N = K * M) (A : Fin N × Fin N) :
    inCellEvent n N M K L hN A =
      {ω | HasBackboneCrossings N M K hN (isDenseCell L ω) ∧ isDenseCell L ω A = true ∧
        ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧
          denseComp N (isDenseCell L ω) A ≠ B} := by rfl

@[simp]
theorem mem_inCellEvent {n N M K L : ℕ} {hN : N = K * M} {A : Fin N × Fin N}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ inCellEvent n N M K L hN A ↔
      HasBackboneCrossings N M K hN (isDenseCell L ω) ∧ isDenseCell L ω A = true ∧
        ∃ B, IsBackboneComp N M K hN (isDenseCell L ω) B ∧
          denseComp N (isDenseCell L ω) A ≠ B := by rfl

/-- Global isolated dense component event `I_n` from `(4.3)` (`ei_def`). -/
def inEvent (n N M K L : ℕ) (hN : N = K * M) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  ⋃ A : Fin N × Fin N, inCellEvent n N M K L hN A

theorem inEvent_def (n N M K L : ℕ) (hN : N = K * M) :
    inEvent n N M K L hN = ⋃ A : Fin N × Fin N, inCellEvent n N M K L hN A := by rfl

@[simp]
theorem mem_inEvent {n N M K L : ℕ} {hN : N = K * M}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ inEvent n N M K L hN ↔ ∃ A : Fin N × Fin N, ω ∈ inCellEvent n N M K L hN A :=
  Set.mem_iUnion

/-- Cell-wise isolated sparse square event `J(A)` (`rgg_ham_bridge.tex:476`). -/
def jnCellEvent (n N L : ℕ) (A : Fin N × Fin N) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | ∀ Z : Fin N × Fin N, (cellMooreGraph N).Adj A Z → isDenseCell L ω Z = false}

theorem jnCellEvent_def (n N L : ℕ) (A : Fin N × Fin N) :
    jnCellEvent n N L A =
      {ω | ∀ Z : Fin N × Fin N, (cellMooreGraph N).Adj A Z → isDenseCell L ω Z = false} := by
  rfl

@[simp]
theorem mem_jnCellEvent {n N L : ℕ} {A : Fin N × Fin N}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ jnCellEvent n N L A ↔
      ∀ Z : Fin N × Fin N, (cellMooreGraph N).Adj A Z → isDenseCell L ω Z = false := by rfl

/-- Global isolated sparse square event `J_n` from `(4.10)` (`fi_def`). -/
def jnEvent (n N L : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  ⋃ A : Fin N × Fin N, jnCellEvent n N L A

theorem jnEvent_def (n N L : ℕ) :
    jnEvent n N L = ⋃ A : Fin N × Fin N, jnCellEvent n N L A := by rfl

@[simp]
theorem mem_jnEvent {n N L : ℕ} {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ jnEvent n N L ↔ ∃ A : Fin N × Fin N, ω ∈ jnCellEvent n N L A :=
  Set.mem_iUnion

/-- Combined good event `H_n = F_n ∩ (I_n ∪ J_n)ᶜ` from `(4.12)` (`qn_def`). -/
def hnEvent (n N M K L : ℕ) (hN : N = K * M) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  fnEvent n N M K L hN ∩ (inEvent n N M K L hN ∪ jnEvent n N L)ᶜ

theorem hnEvent_def (n N M K L : ℕ) (hN : N = K * M) :
    hnEvent n N M K L hN = fnEvent n N M K L hN ∩ (inEvent n N M K L hN ∪ jnEvent n N L)ᶜ := by
  rfl

@[simp]
theorem mem_hnEvent {n N M K L : ℕ} {hN : N = K * M}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ hnEvent n N M K L hN ↔
      ω ∈ fnEvent n N M K L hN ∧ ω ∉ inEvent n N M K L hN ∧ ω ∉ jnEvent n N L := by
  simp [hnEvent_def]

theorem measurableSet_of_isDenseCell (n N L : ℕ) (P : (Fin N × Fin N → Bool) → Prop) :
    MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin 2) | P (isDenseCell L ω)} := by
  have hEq : {ω : Fin n → EuclideanSpace ℝ (Fin 2) | P (isDenseCell L ω)} =
      ⋃ d ∈ {d : Fin N × Fin N → Bool | P d},
        ⋂ ij : Fin N × Fin N,
          if d ij = true then (sparseCellEvent n N L ij)ᶜ else sparseCellEvent n N L ij := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · intro hP
      refine ⟨isDenseCell L ω, hP, fun ij ↦ ?_⟩
      cases hbij : isDenseCell L ω ij
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (isDenseCell_eq_false_iff ω ij).mp hbij
      · simp only [↓reduceIte, Set.mem_compl_iff, mem_sparseCellEvent, not_lt]
        exact (isDenseCell_eq_true_iff ω ij).mp hbij
    · rintro ⟨d, hd, hω⟩
      have heq : isDenseCell L ω = d := by
        ext ij
        have hij := hω ij
        cases hbd : d ij <;> simp only [hbd, Bool.false_eq_true, ↓reduceIte,
          Set.mem_compl_iff] at hij
        · exact (isDenseCell_eq_false_iff ω ij).mpr hij
        · by_contra hne
          exact hij ((isDenseCell_eq_false_iff ω ij).mp (Bool.eq_false_iff.mpr hne))
      exact heq ▸ hd
  rw [hEq]
  refine MeasurableSet.biUnion (Set.to_countable _) fun d _ ↦ MeasurableSet.iInter fun ij ↦ ?_
  split_ifs
  · exact (measurableSet_sparseCellEvent n N L ij).compl
  · exact measurableSet_sparseCellEvent n N L ij

theorem measurableSet_fnEvent (n N M K L : ℕ) (hN : N = K * M) :
    MeasurableSet (fnEvent n N M K L hN) :=
  measurableSet_of_isDenseCell n N L _

theorem measurableSet_inCellEvent (n N M K L : ℕ) (hN : N = K * M) (A : Fin N × Fin N) :
    MeasurableSet (inCellEvent n N M K L hN A) :=
  measurableSet_of_isDenseCell n N L fun d ↦
    HasBackboneCrossings N M K hN d ∧ d A = true ∧
      ∃ B, IsBackboneComp N M K hN d B ∧ denseComp N d A ≠ B

theorem measurableSet_inEvent (n N M K L : ℕ) (hN : N = K * M) :
    MeasurableSet (inEvent n N M K L hN) :=
  MeasurableSet.iUnion fun A ↦ measurableSet_inCellEvent n N M K L hN A

theorem measurableSet_jnCellEvent (n N L : ℕ) (A : Fin N × Fin N) :
    MeasurableSet (jnCellEvent n N L A) :=
  measurableSet_of_isDenseCell n N L fun d ↦
    ∀ Z : Fin N × Fin N, (cellMooreGraph N).Adj A Z → d Z = false

theorem measurableSet_jnEvent (n N L : ℕ) : MeasurableSet (jnEvent n N L) :=
  MeasurableSet.iUnion fun A ↦ measurableSet_jnCellEvent n N L A

theorem measurableSet_hnEvent (n N M K L : ℕ) (hN : N = K * M) :
    MeasurableSet (hnEvent n N M K L hN) :=
  (measurableSet_fnEvent n N M K L hN).inter
    ((measurableSet_inEvent n N M K L hN).union (measurableSet_jnEvent n N L)).compl

theorem bridgedHCEvent_of_hnEvent {n N M K L : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hN : N = K * M) (hL : 9 ≤ L) {r : ℝ} (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (hH : ω ∈ hnEvent n N M K L hN) :
    ω ∈ bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8)) := by
  classical
  rw [mem_hnEvent] at hH
  obtain ⟨hF, hnI, hnJ⟩ := hH
  rw [mem_fnEvent] at hF
  obtain ⟨B, ⟨A₀, hA₀_d, hB_eq⟩, hp_cr, hq_cr, _⟩ :=
    backbone_component_unique_and_isolated hM hK hN hF
  have hB_is : IsBackboneComp N M K hN (isDenseCell L ω) B := ⟨⟨A₀, hA₀_d, hB_eq⟩, hp_cr, hq_cr⟩
  have hdense_in_B : ∀ Z : Fin N × Fin N, isDenseCell L ω Z = true → Z ∈ B := by
    intro Z hZ
    have hcomp_eq : denseComp N (isDenseCell L ω) Z = B := by
      by_contra hne
      exact hnI (mem_inEvent.mpr ⟨Z, hF, hZ, B, hB_is, hne⟩)
    exact hcomp_eq ▸ self_mem_denseComp hZ
  let backbone : Finset (Fin N × Fin N) := Finset.univ.filter fun Z ↦ Z ∈ B
  have hback_mem : ∀ Z, Z ∈ backbone ↔ Z ∈ B := fun Z ↦ by simp [backbone]
  have hback_ne : backbone.Nonempty := ⟨A₀, (hback_mem A₀).mpr (hB_eq ▸ self_mem_denseComp hA₀_d)⟩
  have hback_conn : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have huB : u ∈ B := (hback_mem u).mp (Finset.mem_coe.mp hu)
    have hvB : v ∈ B := (hback_mem v).mp (Finset.mem_coe.mp hv)
    rw [hB_eq, mem_denseComp_iff] at huB hvB
    obtain ⟨_, hu_d, hru⟩ := huB
    obtain ⟨_, hv_d, hrv⟩ := hvB
    obtain ⟨w⟩ := hru.symm.trans hrv
    have hw_sub : ∀ x ∈ (w.map (Embedding.induce _).toHom).support,
        x ∈ (backbone : Set (Fin N × Fin N)) := by
      intro x hx
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := hx
      exact Finset.mem_coe.mpr ((hback_mem z).mpr (hdense_in_B z hz))
    exact ⟨(w.map (Embedding.induce _).toHom).induce (backbone : Set (Fin N × Fin N)) hw_sub⟩
  have hback_dense : ∀ W ∈ backbone, L ≤ cellNodeCount ω W := fun W hW ↦
    (isDenseCell_eq_true_iff ω W).mp
      (dense_of_mem_denseComp (hB_eq ▸ (hback_mem W).mp hW))
  have hsparse_adj : ∀ Z : Fin N × Fin N, Z ∉ backbone → 0 < cellNodeCount ω Z →
      ∃ W ∈ backbone, (cellMooreGraph N).Adj W Z := by
    intro Z hZ _
    have hnot_d : isDenseCell L ω Z = false := by
      by_contra hne
      exact hZ ((hback_mem Z).mpr (hdense_in_B Z (Bool.eq_true_of_not_eq_false hne)))
    have hnot_j : ω ∉ jnCellEvent n N L Z := fun hj ↦ hnJ (mem_jnEvent.mpr ⟨Z, hj⟩)
    rw [mem_jnCellEvent] at hnot_j
    push Not at hnot_j
    obtain ⟨W, hZW, hW_ne⟩ := hnot_j
    have hW_d : isDenseCell L ω W = true := Bool.eq_true_of_not_eq_false hW_ne
    exact ⟨W, (hback_mem W).mpr (hdense_in_B W hW_d), hZW.symm⟩
  have hN_pos : 0 < N := by rw [hN]; exact Nat.mul_pos hK hM
  exact exists_bridgedHamiltonianCycle_of_backbone hN_pos hL hr_grid hmem backbone hback_ne
    hback_conn hback_dense hsparse_adj

theorem measureReal_hnEvent_le_bridgedHCEvent {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ : ℝ} (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    {n N M K L : ℕ} (hM : 0 < M) (hK : 0 < K) (hN : N = K * M) (hL : 9 ≤ L)
    {r : ℝ} (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r) :
    (sampleMeasure n f).real (hnEvent n N M K L hN) ≤
      (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8))) := by
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  let G : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := {ω | ∀ i : Fin n, ω i ∈ centeredUnitSquare}
  have hGc_zero : sampleMeasure n f Gᶜ = 0 :=
    ae_iff.mp (ae_mem_centeredUnitSquare_sampleMeasure n hf_meas hε₁ hf_bounds hf_int)
  have hGc_real : (sampleMeasure n f).real Gᶜ = 0 := by
    rw [measureReal_def, hGc_zero, ENNReal.toReal_zero]
  have hsub : hnEvent n N M K L hN ⊆
      bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8)) ∪ Gᶜ := by
    intro ω hω
    by_cases hG : ω ∈ G
    · exact Or.inl (bridgedHCEvent_of_hnEvent hM hK hN hL hr_grid hG hω)
    · exact Or.inr hG
  calc (sampleMeasure n f).real (hnEvent n N M K L hN)
      ≤ (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8)) ∪ Gᶜ) :=
        measureReal_mono hsub
    _ ≤ (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8))) +
          (sampleMeasure n f).real Gᶜ :=
        measureReal_union_le _ _
    _ = (sampleMeasure n f).real (bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8))) := by
        rw [hGc_real, add_zero]

end EventsAndBridge

section SharpChernoffAndAsymptotics

/-- Sharp uniform-in-`q` Chernoff bound for sparse cells using `< L ↔ ≤ L - 1`. -/
theorem measureReal_iInter_sparseCellEvent_le_sharp
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ D₂ α γ : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    {n N L : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L)
    (S : Finset (Fin N × Fin N)) (hS : 1 ≤ S.card)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ)
    (hD₂ : (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ))
    (hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) :
    (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij) ≤
      ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) *
        Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
        Real.exp (-(ω n / 8))) ^ S.card := by
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    have hcard0 : S.card = 0 := by rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty S
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL1 : 1 ≤ L - 1 := by omega
  have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hL1
  have hq_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hε₁_le_ε₂ : ε₁ ≤ ε₂ := le_trans hε₁_le1 h1_leε₂
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hD₂_pos : 0 < D₂ := by
    have hdiv_pos : 0 < (n : ℝ) / (N : ℝ) ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_right hlog_pos).mp (lt_of_lt_of_le hdiv_pos hD₂)
  have hsub : (⋂ ij ∈ S, sparseCellEvent n N L ij) ⊆
      {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) |
        ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ (L - 1) * S.card} := by
    intro ω₀ hω₀
    simp only [Set.mem_iInter, mem_sparseCellEvent] at hω₀
    calc ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ ∑ _ij ∈ S, (L - 1) :=
          Finset.sum_le_sum fun ij hij ↦ Nat.le_pred_of_lt (hω₀ ij hij)
      _ = (L - 1) * S.card := by simp [mul_comm]
  have hmono := measureReal_mono (μ := sampleMeasure n f) hsub
  let p : unitInterval :=
    ⟨(nodeMeasure f).real (⋃ ij ∈ S, squareCell N ij),
      measureReal_nonneg, nodeMeasure_real_le_one hf_meas hε₁ hf_bounds hf_int _⟩
  have hlaw := hasLaw_sum_cellNodeCount hf_meas hε₁ hf_bounds hf_int n N S
  have hlaw_eq :
      (sampleMeasure n f).real
          {ω₀ : Fin n → EuclideanSpace ℝ (Fin 2) |
            ∑ ij ∈ S, cellNodeCount ω₀ ij ≤ (L - 1) * S.card} =
        Bin(n, p).real (Set.Iic ((L - 1) * S.card)) := by
    rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k ≤ (L - 1) * S.card) measurableSet_Iic]
    rfl
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hle : S.card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ S
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
    exact_mod_cast hle
  let p_lo_val : ℝ := ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2
  have hp_lo_pos : 0 < p_lo_val := by dsimp only [p_lo_val]; positivity
  have hp_lo_le1 : p_lo_val ≤ 1 := by
    dsimp only [p_lo_val]
    rw [div_le_one (sq_pos_of_pos hN_rpos)]
    calc ε₁ * (S.card : ℝ) ≤ 1 * (N : ℝ) ^ 2 :=
          mul_le_mul hε₁_le1 hScard_le (Nat.cast_nonneg _) zero_le_one
      _ = (N : ℝ) ^ 2 := one_mul _
  let p_lo : unitInterval := ⟨p_lo_val, hp_lo_pos.le, hp_lo_le1⟩
  have hp_lo_le_p : p_lo ≤ p :=
    (nodeMeasure_real_biUnion_squareCell_bounds hf_meas hε₁ hf_bounds hf_int N S).1
  have hanti := binomial_real_Iic_anti_prob n hp_lo_le_p ((L - 1) * S.card)
  have hLq_pos : 1 ≤ (L - 1) * S.card := Nat.mul_pos hL1 hS
  have hmean1 : ((L - 1 : ℕ) : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) :=
    le_trans (by exact_mod_cast Nat.sub_le L 1) hmean
  have hmean_prod : (((L - 1) * S.card : ℕ) : ℝ) ≤ (p_lo : ℝ) * (n : ℝ) := by
    have hmul : ((L - 1 : ℕ) : ℝ) * (S.card : ℝ) ≤
        (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hmean1 (Nat.cast_nonneg _)
    have heq : (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) = (p_lo : ℝ) * (n : ℝ) := by
      change (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) * (S.card : ℝ) =
        (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)
      ring
    simpa [Nat.cast_mul, heq] using hmul
  have hchern := binomial_real_Iic_le_exp_mul n ((L - 1) * S.card) p_lo hLq_pos hmean_prod
  have hgrid_div : (n : ℝ) / (N : ℝ) ^ 2 = (thetaSeq ε₁ α ω n - γ) / 8 := by
    have heq : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by rw [← hgrid]; ring
    linarith
  have hp_lo_mul : (p_lo : ℝ) * (n : ℝ) =
      (S.card : ℝ) / 8 * (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ) := by
    change (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ) = _
    have hmul : ε₁ * ((Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) / ε₁ - γ) =
        Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ := by
      field_simp [hε₁.ne']
    calc (ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)
        = (S.card : ℝ) * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) := by ring
      _ = (S.card : ℝ) * (ε₁ * ((thetaSeq ε₁ α ω n - γ) / 8)) := by rw [hgrid_div]
      _ = (S.card : ℝ) / 8 *
            (ε₁ * ((Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n) / ε₁ - γ)) := by
          rw [thetaSeq_def]; ring
      _ = (S.card : ℝ) / 8 *
            (Real.log (n : ℝ) + α * Real.log (Real.log (n : ℝ)) + ω n - ε₁ * γ) := by
          rw [hmul]
  have hbase_le :
      Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / (((L - 1) * S.card : ℕ) : ℝ) ≤
        Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ) := by
    have hbase_eq :
        Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / (((L - 1) * S.card : ℕ) : ℝ) =
          Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) / ((L - 1 : ℕ) : ℝ) := by
      change Real.exp 1 * ((ε₁ * (S.card : ℝ) / (N : ℝ) ^ 2) * (n : ℝ)) /
        (((L - 1) * S.card : ℕ) : ℝ) = _
      rw [Nat.cast_mul]
      field_simp [hq_pos.ne', hL1_pos.ne', (sq_pos_of_pos hN_rpos).ne']
    rw [hbase_eq]
    have hnum_le : Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) ≤
        Real.exp 1 * ε₂ * (D₂ * Real.log (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hε₁_le_ε₂ (Real.exp_pos 1).le)
        hD₂ (by positivity) (by positivity)
    calc Real.exp 1 * ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) / ((L - 1 : ℕ) : ℝ)
        ≤ Real.exp 1 * ε₂ * (D₂ * Real.log (n : ℝ)) / ((L - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hL1_pos.le
      _ = Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ) := by ring
  have hpow_le :
      (Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / (((L - 1) * S.card : ℕ) : ℝ)) ^
          ((L - 1) * S.card) ≤
        ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1)) ^ S.card := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase_le ((L - 1) * S.card)
  have hε₁γ_le1 : ε₁ * γ ≤ 1 := by
    calc ε₁ * γ ≤ 1 * 1 := mul_le_mul hε₁_le1 hγ.2.le hγ.1.le zero_le_one
      _ = 1 := one_mul 1
  have hexp_le :
      Real.exp (-((p_lo : ℝ) * (n : ℝ))) ≤
        (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8))) ^ S.card := by
    have hineq : -((p_lo : ℝ) * (n : ℝ)) ≤
        (S.card : ℝ) *
          (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8) := by
      rw [hp_lo_mul]
      have hmul := mul_le_mul_of_nonneg_left hε₁γ_le1 (by positivity : 0 ≤ (S.card : ℝ) / 8)
      linarith
    have hrpow_n : ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ = Real.exp (-(Real.log (n : ℝ) / 8)) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring
    have hrpow_log : ((Real.log (n : ℝ)) ^ (α / 8))⁻¹ =
        Real.exp (-(α * Real.log (Real.log (n : ℝ)) / 8)) := by
      rw [Real.rpow_def_of_pos hlog_pos, ← Real.exp_neg]; congr 1; ring
    have hinside :
        Real.exp (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8) =
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8)) := by
      rw [show (1 / 8 : ℝ) - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 -
          ω n / 8 = 1 / 8 + (-(Real.log (n : ℝ) / 8)) +
          (-(α * Real.log (Real.log (n : ℝ)) / 8)) + (-(ω n / 8)) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, ← hrpow_n, ← hrpow_log]
      ring
    calc Real.exp (-((p_lo : ℝ) * (n : ℝ)))
        ≤ Real.exp ((S.card : ℝ) *
            (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 - ω n / 8)) :=
          Real.exp_le_exp.mpr hineq
      _ = (Real.exp (1 / 8 - Real.log (n : ℝ) / 8 - α * Real.log (Real.log (n : ℝ)) / 8 -
            ω n / 8)) ^ S.card := Real.exp_nat_mul _ _
      _ = (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8))) ^ S.card := by rw [hinside]
  calc (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij)
      ≤ Bin(n, p_lo).real (Set.Iic ((L - 1) * S.card)) := hmono.trans (hlaw_eq ▸ hanti)
    _ ≤ (Real.exp 1 * ((p_lo : ℝ) * (n : ℝ)) / (((L - 1) * S.card : ℕ) : ℝ)) ^
            ((L - 1) * S.card) * Real.exp (-((p_lo : ℝ) * (n : ℝ))) := hchern
    _ ≤ ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1)) ^ S.card *
          (Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
            Real.exp (-(ω n / 8))) ^ S.card :=
        mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = ((Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) *
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8))) ^ S.card := by
        rw [← mul_pow]; congr 1; ring

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' zero_le_one le_rfl (by decide : 0 < 2)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Simplified sharp bound when `3 ≤ n`, `2 ≤ L`, `8 * L - 1 ≤ α`, and `0 ≤ ω n`. -/
theorem measureReal_iInter_sparseCellEvent_le_rpow_eighth
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ D₂ α γ : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    {n N L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (S : Finset (Fin N × Fin N)) (hS : 1 ≤ S.card)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hgrid : 8 * (n : ℝ) * (1 / (N : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ)
    (hD₂ : (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ))
    (hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) (hω_nn : 0 ≤ ω n) :
    (sampleMeasure n f).real (⋂ ij ∈ S, sparseCellEvent n N L ij) ≤
      (((Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)) /
        (n : ℝ) ^ (1 / 8 : ℝ)) ^ S.card := by
  have hn2 : 2 ≤ n := by omega
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    have hcard0 : S.card = 0 := by rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty S
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := le_trans exp_one_le_three (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hD₂_pos : 0 < D₂ := by
    have hdiv_pos : 0 < (n : ℝ) / (N : ℝ) ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_right hlog_pos).mp (lt_of_lt_of_le hdiv_pos hD₂)
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  have hbase_sharp := measureReal_iInter_sparseCellEvent_le_sharp hf_meas hε₁ hf_bounds hf_int
    hn2 hL S hS hγ hgrid hD₂ hmean
  refine hbase_sharp.trans (pow_le_pow_left₀ (by positivity) ?_ S.card)
  have hlog_le : (Real.log (n : ℝ)) ^ (L - 1) / (Real.log (n : ℝ)) ^ (α / 8) ≤ 1 := by
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) (L - 1),
      div_le_one (Real.rpow_pos_of_pos hlog_pos _)]
    refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ L)
    linarith
  have hexp_le1 : Real.exp (-(ω n / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
  have hnum_eq :
      (Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) *
          Real.exp (1 / 8) / (n : ℝ) ^ (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ (α / 8) *
          Real.exp (-(ω n / 8)) =
        (((Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)) /
          (n : ℝ) ^ (1 / 8 : ℝ)) *
        ((Real.log (n : ℝ)) ^ (L - 1) / (Real.log (n : ℝ)) ^ (α / 8)) *
        Real.exp (-(ω n / 8)) := by
    rw [show Real.exp 1 * ε₂ * D₂ * Real.log (n : ℝ) / ((L - 1 : ℕ) : ℝ) =
      (Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) * Real.log (n : ℝ) by ring, mul_pow]
    ring
  rw [hnum_eq]
  calc (((Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)) /
          (n : ℝ) ^ (1 / 8 : ℝ)) *
        ((Real.log (n : ℝ)) ^ (L - 1) / (Real.log (n : ℝ)) ^ (α / 8)) *
        Real.exp (-(ω n / 8))
      ≤ (((Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)) /
          (n : ℝ) ^ (1 / 8 : ℝ)) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          hexp_le1 (Real.exp_pos _).le (by positivity)
    _ = ((Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)) /
          (n : ℝ) ^ (1 / 8 : ℝ) := by ring

/-- For any `C ≥ 0`, exponent `k : ℕ`, and `δ > 0`, eventually `C * (Real.log n)^k ≤ n^δ`. -/
theorem mul_log_pow_le_rpow_eventually {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ δ := by
  by_cases hk0 : k = 0
  · subst hk0
    let M : ℝ := max 1 C
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max 2 (Nat.ceil (Real.exp (Real.log M / δ)) + 1), fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge : Real.log M / δ ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (Real.log M / δ) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil (Real.exp (Real.log M / δ)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn)
        exact le_trans (Nat.le_ceil _) hceil
      calc Real.log M / δ = Real.log (Real.exp (Real.log M / δ)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hmul_ge : Real.log M ≤ Real.log (n : ℝ) * δ := (div_le_iff₀ hδ).mp hlog_ge
    have hpow_ge : M ≤ (n : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hM_pos]
      exact Real.exp_le_exp.mpr hmul_ge
    simpa using le_trans (le_max_right 1 C) hpow_ge
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    let p : ℝ := δ / (2 * (k : ℝ))
    have hp_pos : 0 < p := by positivity
    let B : ℝ := max 1 (C * (1 / p) ^ k)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max 2 (Nat.ceil (Real.exp (2 * Real.log B / δ)) + 1), fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_bd : Real.log (n : ℝ) ≤ (1 / p) * (n : ℝ) ^ p := by
      have h := Real.log_le_rpow_div hn_pos.le hp_pos
      simpa [div_eq_mul_inv, mul_comm] using h
    have hpow_k : (Real.log (n : ℝ)) ^ k ≤ (1 / p) ^ k * (n : ℝ) ^ (δ / 2) := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_bd k
      have h2 : ((n : ℝ) ^ p) ^ k = (n : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ p) k, ← Real.rpow_mul hn_pos.le]
        congr 1; dsimp only [p]; field_simp [hk_pos.ne']
      rw [mul_pow, h2] at h1
      exact h1
    have hlog_ge : 2 * Real.log B / δ ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (2 * Real.log B / δ) ≤ (n : ℝ) := by
        have hceil : (Nat.ceil (Real.exp (2 * Real.log B / δ)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn)
        exact le_trans (Nat.le_ceil _) hceil
      calc 2 * Real.log B / δ = Real.log (Real.exp (2 * Real.log B / δ)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    have hmul_ge : Real.log B ≤ Real.log (n : ℝ) * (δ / 2) := by
      have := (div_le_iff₀ hδ).mp hlog_ge
      linarith
    have hB_le : B ≤ (n : ℝ) ^ (δ / 2) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hB_pos]
      exact Real.exp_le_exp.mpr hmul_ge
    have hCB_le : C * (1 / p) ^ k ≤ (n : ℝ) ^ (δ / 2) := le_trans (le_max_right _ _) hB_le
    calc C * (Real.log (n : ℝ)) ^ k
        ≤ C * ((1 / p) ^ k * (n : ℝ) ^ (δ / 2)) := mul_le_mul_of_nonneg_left hpow_k hC
      _ = (C * (1 / p) ^ k) * (n : ℝ) ^ (δ / 2) := by ring
      _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right hCB_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Real-exponent variant of `mul_log_pow_le_rpow_eventually` for `3 ≤ n` and any real `a`. -/
theorem mul_log_rpow_le_rpow_eventually {C a δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, C * (Real.log (n : ℝ)) ^ a ≤ (n : ℝ) ^ δ := by
  obtain ⟨n₁, hn₁⟩ := mul_log_pow_le_rpow_eventually hC hδ (Nat.ceil a)
  refine ⟨max 3 n₁, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := le_trans exp_one_le_three (by exact_mod_cast hn3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hrpow_le : (Real.log (n : ℝ)) ^ a ≤ (Real.log (n : ℝ)) ^ (Nat.ceil a) := by
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) (Nat.ceil a)]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (Nat.le_ceil a)
  exact (mul_le_mul_of_nonneg_left hrpow_le hC).trans (hn₁ n (le_trans (le_max_right _ _) hn))

end SharpChernoffAndAsymptotics

section FnLemProof

private lemma natAbs_sub_coord_le_length_sub_one :
    ∀ (l : List (Fin 2 → ℤ)) (hl : l ≠ []), l.IsChain (intLatticeGraph 2).Adj →
      ((l.head hl) 1 - (l.getLast hl) 1).natAbs ≤ l.length - 1
  | [_], _, _ => by simp
  | a :: b :: t, _, hc => by
    have hne : b :: t ≠ [] := List.cons_ne_nil b t
    have hadj : (intLatticeGraph 2).Adj a b := (List.isChain_cons_cons.mp hc).1
    have ih := natAbs_sub_coord_le_length_sub_one (b :: t) hne (List.isChain_cons_cons.mp hc).2
    rw [List.head_cons] at ih
    have h1 : (a 1 - b 1).natAbs ≤ 1 := by
      have hl1 : intL1Dist a b = 1 := (intLatticeGraph_adj_iff_intL1Dist_eq_one (d := 2)).mp hadj
      have hle : intLInfDist a b ≤ 1 := (intLInfDist_le_intL1Dist a b).trans_eq hl1
      exact (intLInfDist_le_iff.mp hle) 1
    rw [List.head_cons, List.getLast_cons hne]
    simp only [List.length_cons] at ih ⊢
    omega

private def walkOfIsChain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []), l.IsChain G.Adj →
      {w : G.Walk (l.head hl) (l.getLast hl) // w.support = l}
  | [a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: t, _, hc =>
    let h1 : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    let ⟨w, hw⟩ := walkOfIsChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hc).2
    ⟨(Walk.cons h1 (w.copy List.head_cons rfl)).copy List.head_cons.symm
      (List.getLast_cons (List.cons_ne_nil b t)).symm, by
      rw [Walk.support_copy, Walk.support_cons, Walk.support_copy, hw]⟩

private def boxToCell {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (dir : Bool) (s : Fin K)
    (w : Fin 2 → ℤ) : Fin N × Fin N :=
  if hw : 0 ≤ w 0 ∧ w 0 < (N : ℤ) ∧ 0 ≤ w 1 ∧ w 1 < (M : ℤ) then
    if dir then
      (⟨(w 1 + ((s.1 * M : ℕ) : ℤ)).toNat, by
          have hm : s.1 * M + M ≤ K * M := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right M s.isLt
          omega⟩,
        ⟨w 0 |>.toNat, by omega⟩)
    else
      (⟨w 0 |>.toNat, by omega⟩,
        ⟨(w 1 + ((s.1 * M : ℕ) : ℤ)).toNat, by
          have hm : s.1 * M + M ≤ K * M := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right M s.isLt
          omega⟩)
  else (⟨0, hN_pos⟩, ⟨0, hN_pos⟩)

private lemma boxToCell_of_mem {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (dir : Bool)
    (s : Fin K) {w : Fin 2 → ℤ} (hw : w ∈ inBox N M) :
    ((boxToCell hN_pos hN dir s w).1.1 : ℤ) =
      (if dir then w 1 + ((s.1 * M : ℕ) : ℤ) else w 0) ∧
    ((boxToCell hN_pos hN dir s w).2.1 : ℤ) =
      (if dir then w 0 else w 1 + ((s.1 * M : ℕ) : ℤ)) := by
  rw [mem_inBox_iff] at hw
  have hs0 : (0 : ℤ) ≤ ((s.1 * M : ℕ) : ℤ) := Int.natCast_nonneg _
  have hw1 : 0 ≤ w 1 + ((s.1 * M : ℕ) : ℤ) := by omega
  dsimp only [boxToCell]
  rw [dite_eq_left_of_eq_true (eq_true hw)]
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Int.toNat_of_nonneg hw.1, Int.toNat_of_nonneg hw1⟩
  · simp only [↓reduceIte]
    exact ⟨Int.toNat_of_nonneg hw1, Int.toNat_of_nonneg hw.1⟩

private lemma boxToCell_injOn {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (dir : Bool)
    (s : Fin K) :
    Set.InjOn (boxToCell hN_pos hN dir s) (inBox N M) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have h1 := boxToCell_of_mem hN_pos hN dir s hw₁
  have h2 := boxToCell_of_mem hN_pos hN dir s hw₂
  have hfst : ((boxToCell hN_pos hN dir s w₁).1.1 : ℤ) =
      ((boxToCell hN_pos hN dir s w₂).1.1 : ℤ) := by rw [hEq]
  have hsnd : ((boxToCell hN_pos hN dir s w₁).2.1 : ℤ) =
      ((boxToCell hN_pos hN dir s w₂).2.1 : ℤ) := by rw [hEq]
  rw [h1.1, h2.1] at hfst
  rw [h1.2, h2.2] at hsnd
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfst hsnd
  · ext i; fin_cases i <;> [exact hfst; exact add_right_cancel hsnd]
  · ext i; fin_cases i <;> [exact hsnd; exact add_right_cancel hfst]

private noncomputable def walkCells {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (dir : Bool)
    (s : Fin K) {v₀ : Fin 2 → ℤ}
    (p : Σ v : Fin 2 → ℤ, (intLatticeGraph 2).Walk v₀ v) : Finset (Fin N × Fin N) :=
  p.2.support.toFinset.image (boxToCell hN_pos hN dir s)

private def swapVec : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private lemma swapVec_inBox {W H : ℕ} {v : Fin 2 → ℤ} :
    swapVec v ∈ inBox W H ↔ v ∈ inBox H W := by
  simp only [mem_inBox_iff, swapVec, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

private lemma swapVec_moore_adj {u v : Fin 2 → ℤ} :
    (mooreLatticeGraph 2).Adj (swapVec u) (swapVec v) ↔ (mooreLatticeGraph 2).Adj u v := by
  simp only [mooreLatticeGraph_adj, intLInfDist_def, intLInfNorm_def]
  have hsup : ∀ a b : Fin 2 → ℤ,
      (Finset.univ.sup fun i : Fin 2 ↦ ((a - b) i).natAbs) =
        max (a 0 - b 0).natAbs (a 1 - b 1).natAbs := fun a b ↦ by
    rw [Fin.univ_succ, Finset.sup_cons, Finset.univ_unique, Finset.map_singleton,
      Finset.sup_singleton]
    rfl
  rw [hsup, hsup]
  simp only [swapVec, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, max_comm]

private lemma gridCoord_boxToCell_false {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (r : Fin K)
    {w : Fin 2 → ℤ} (hw : w ∈ inBox N M) :
    gridCoord N (boxToCell hN_pos hN false r w) = w + ![0, ((r.1 * M : ℕ) : ℤ)] := by
  have h := boxToCell_of_mem hN_pos hN false r hw
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  ext i; fin_cases i
  · simp [gridCoord_apply_zero, h.1]
  · simp [gridCoord_apply_one, h.2]

private lemma gridCoord_boxToCell_true {N M K : ℕ} (hN_pos : 0 < N) (hN : N = K * M) (c : Fin K)
    {w : Fin 2 → ℤ} (hw : w ∈ inBox N M) :
    gridCoord N (boxToCell hN_pos hN true c w) = swapVec w + ![((c.1 * M : ℕ) : ℤ), 0] := by
  have h := boxToCell_of_mem hN_pos hN true c hw
  simp only [↓reduceIte] at h
  ext i; fin_cases i
  · simp [gridCoord_apply_zero, h.1, swapVec]
  · simp [gridCoord_apply_one, h.2, swapVec]

private lemma exists_rootedWalk_sparse_of_not_hasBackboneCrossings {N M K : ℕ} (hM : 1 ≤ M)
    (hK : 1 ≤ K) (hN : N = K * M) {dense : Fin N × Fin N → Bool}
    (hnot : ¬ HasBackboneCrossings N M K hN dense) :
    let hN_pos : 0 < N := by rw [hN]; exact Nat.mul_pos hK hM
    ∃ (dir : Bool) (s : Fin K) (x : Fin N) (k : ℕ),
      k ∈ Finset.Icc (M - 1) (N * M - 1) ∧
      ∃ p ∈ ((intLatticeGraph 2).finsetRootedWalkLength k ![(x.1 : ℤ), (M : ℤ) - 1]),
        p.2.support.Nodup ∧ (∀ w ∈ p.2.support, w ∈ inBox N M) ∧
        (walkCells hN_pos hN dir s p).card = k + 1 ∧
        ∀ ij ∈ walkCells hN_pos hN dir s p, dense ij = false := by
  classical
  have hN_pos : 0 < N := by rw [hN]; exact Nat.mul_pos hK hM
  have hextract : ∀ (dir : Bool) (s : Fin K) (P : (Fin 2 → ℤ) → Bool)
      (q : List (Fin 2 → ℤ))
      (hq : IsBoxLatticeTBCrossing N M (fun w ↦ P w = false) q)
      (hsparse : ∀ w ∈ q, dense (boxToCell hN_pos hN dir s w) = false),
      ∃ (x : Fin N) (k : ℕ), k ∈ Finset.Icc (M - 1) (N * M - 1) ∧
        ∃ p ∈ ((intLatticeGraph 2).finsetRootedWalkLength k ![(x.1 : ℤ), (M : ℤ) - 1]),
          p.2.support.Nodup ∧ (∀ w ∈ p.2.support, w ∈ inBox N M) ∧
          (walkCells hN_pos hN dir s p).card = k + 1 ∧
          ∀ ij ∈ walkCells hN_pos hN dir s p, dense ij = false := by
    intro dir s P q hq hsparse
    rw [isBoxLatticeTBCrossing_iff] at hq
    obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := hq
    have hhead_box := (hmem _ (List.head_mem hne)).1
    rw [mem_inBox_iff] at hhead_box
    let x : Fin N := ⟨(q.head hne 0).toNat, by omega⟩
    have hhead_eq : q.head hne = ![(x.1 : ℤ), (M : ℤ) - 1] := by
      ext i; fin_cases i
      · simp only [x]
        exact (Int.toNat_of_nonneg hhead_box.1).symm
      · simp [hh]
    have hlen_lo : M ≤ q.length := by
      have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hne
      have h1 := natAbs_sub_coord_le_length_sub_one q hne hc
      rw [hh, hl, sub_zero] at h1
      omega
    have hlen_hi : q.length ≤ N * M := by
      have hsub : q.toFinset ⊆ (finite_inBox N M).toFinset := fun w hw ↦
        (Set.Finite.mem_toFinset _).mpr (hmem w (List.mem_toFinset.mp hw)).1
      have hcard_box : (finite_inBox N M).toFinset.card ≤ N * M := by
        let B := (Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) M).image fun a ↦ ![a.1, a.2]
        have hsubB : (finite_inBox N M).toFinset ⊆ B := fun w hw ↦ by
          rw [Set.Finite.mem_toFinset, mem_inBox_iff] at hw
          refine Finset.mem_image.mpr ⟨(w 0, w 1), Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨hw.1, hw.2.1⟩, Finset.mem_Ico.mpr ⟨hw.2.2.1, hw.2.2.2⟩⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        calc (finite_inBox N M).toFinset.card ≤ B.card := Finset.card_le_card hsubB
          _ ≤ (Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) M).card := Finset.card_image_le
          _ = N * M := by simp [Finset.card_product]
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans hcard_box
    obtain ⟨wk, hwk_supp⟩ := walkOfIsChain q hne hc
    let wk' : (intLatticeGraph 2).Walk ![(x.1 : ℤ), (M : ℤ) - 1] (q.getLast hne) :=
      wk.copy hhead_eq rfl
    have hwk'_supp : wk'.support = q := by rw [Walk.support_copy, hwk_supp]
    have hwk'_len : wk'.length = q.length - 1 := by
      have h := Walk.length_support wk'
      rw [hwk'_supp] at h
      omega
    let p : Σ v : Fin 2 → ℤ, (intLatticeGraph 2).Walk ![(x.1 : ℤ), (M : ℤ) - 1] v :=
      ⟨q.getLast hne, wk'⟩
    have hp_mem : p ∈ (intLatticeGraph 2).finsetRootedWalkLength (q.length - 1)
        ![(x.1 : ℤ), (M : ℤ) - 1] :=
      mem_finsetRootedWalkLength.mpr hwk'_len
    have hp_nd : p.2.support.Nodup := by simpa [p, hwk'_supp] using hnd
    have hp_box : ∀ w ∈ p.2.support, w ∈ inBox N M := fun w hw ↦
      (hmem w (hwk'_supp ▸ hw)).1
    have hp_card : (walkCells hN_pos hN dir s p).card = (q.length - 1) + 1 := by
      dsimp only [walkCells]
      rw [Finset.card_image_of_injOn ((boxToCell_injOn hN_pos hN dir s).mono
        (fun w hw ↦ hp_box w (List.mem_toFinset.mp hw))), List.toFinset_card_of_nodup hp_nd,
        hwk'_supp]
      omega
    have hp_sparse : ∀ ij ∈ walkCells hN_pos hN dir s p, dense ij = false := by
      intro ij hij
      rw [walkCells, Finset.mem_image] at hij
      obtain ⟨w, hw, rfl⟩ := hij
      exact hsparse w (hwk'_supp ▸ List.mem_toFinset.mp hw)
    exact ⟨x, q.length - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p, hp_mem, hp_nd, hp_box,
      hp_card, hp_sparse⟩
  rw [hasBackboneCrossings_iff, not_and_or] at hnot
  push Not at hnot
  rcases hnot with ⟨r, hr⟩ | ⟨c, hc⟩
  · have hdu := exists_mooreLR_or_latticeTB hN_pos hM (horizStripDense hN dense r)
    rcases hdu with hLR | ⟨q, hq⟩
    · obtain ⟨p, hp⟩ := hLR
      exact absurd hp (hr p)
    · obtain ⟨_, _, hmem_q, _, _, _⟩ := (isBoxLatticeTBCrossing_iff _ _ _ _).mp hq
      obtain ⟨x, k, hk, p, hp_mem, hp_nd, hp_box, hp_card, hp_sp⟩ :=
        hextract false r (horizStripDense hN dense r) q hq fun w hw ↦ by
          have hw_mem := hmem_q w hw
          have htrue : horizStripDense hN dense r w = true ↔
              dense (boxToCell hN_pos hN false r w) = true := by
            rw [horizStripDense_eq_true_iff hN dense r hw_mem.1,
              ← gridCoord_boxToCell_false hN_pos hN r hw_mem.1, denseAt_gridCoord_iff]
          by_contra hne
          have h1 : horizStripDense hN dense r w = true :=
            htrue.mpr (Bool.eq_true_of_not_eq_false hne)
          have h2 : horizStripDense hN dense r w = false := hw_mem.2
          simp [h1] at h2
      exact ⟨false, r, x, k, hk, p, hp_mem, hp_nd, hp_box, hp_card, hp_sp⟩
  · let P : (Fin 2 → ℤ) → Bool := fun w ↦ vertStripDense hN dense c (swapVec w)
    have hnoLR : ¬ ∃ p, IsBoxMooreLRCrossing N M (fun w ↦ P w = true) p := by
      rintro ⟨p, hp⟩
      rw [isBoxMooreLRCrossing_iff] at hp
      obtain ⟨hne, hnd, hmem, hchain, hh, hl⟩ := hp
      apply hc (p.reverse.map swapVec)
      rw [isBoxMooreTBCrossing_iff]
      refine ⟨by simp [hne], (List.nodup_reverse.mpr hnd).map swapVec.injective, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [List.mem_map] at hu
        obtain ⟨w, hw, rfl⟩ := hu
        rw [List.mem_reverse] at hw
        exact ⟨swapVec_inBox.mpr (hmem w hw).1,
          by simpa [P, swapVec.apply_symm_apply] using (hmem w hw).2⟩
      · rw [List.isChain_map, List.isChain_reverse]
        exact hchain.imp fun a b hab ↦ swapVec_moore_adj.mpr hab.symm
      · rw [List.head_map, List.head_reverse]
        simpa [swapVec] using hl
      · rw [List.getLast_map, List.getLast_reverse]
        simpa [swapVec] using hh
    have hdu := exists_mooreLR_or_latticeTB hN_pos hM P
    rcases hdu with hLR | ⟨q, hq⟩
    · obtain ⟨p, hp⟩ := hLR
      exact absurd ⟨p, hp⟩ hnoLR
    · obtain ⟨_, _, hmem_q, _, _, _⟩ := (isBoxLatticeTBCrossing_iff _ _ _ _).mp hq
      obtain ⟨x, k, hk, p, hp_mem, hp_nd, hp_box, hp_card, hp_sp⟩ :=
        hextract true c P q hq fun w hw ↦ by
          have hw_mem := hmem_q w hw
          have hsw : swapVec w ∈ inBox M N := swapVec_inBox.mpr hw_mem.1
          have htrue : P w = true ↔ dense (boxToCell hN_pos hN true c w) = true := by
            dsimp only [P]
            rw [vertStripDense_eq_true_iff hN dense c hsw,
              ← gridCoord_boxToCell_true hN_pos hN c hw_mem.1, denseAt_gridCoord_iff]
          by_contra hne
          have h1 : P w = true := htrue.mpr (Bool.eq_true_of_not_eq_false hne)
          have h2 : P w = false := hw_mem.2
          simp [h1] at h2
      exact ⟨true, c, x, k, hk, p, hp_mem, hp_nd, hp_box, hp_card, hp_sp⟩

private lemma geom_two_inv_sum_le (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ m * 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ m * 2 := by positivity
  linarith

/-- **Lemma 3 (`fn_lem`, `(3.7)`)**: under `θ_n ≤ D₂ log n`, `L ≥ 9`, `α ≥ 8L - 1`, and `M ≥ 1`,
`ℙ(F_n) ≥ 1 - D * n / n ^ (M / 8)` for all sufficiently large `n`. -/
theorem measureReal_fnEvent_ge {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L M : ℕ} (hL : 2 ≤ L) (hM : 1 ≤ M) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * M : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      1 - D * (n : ℝ) / (n : ℝ) ^ ((M : ℝ) / 8) ≤
        (sampleMeasure n f).real (fnEvent n (K * M) M K L rfl) := by
  classical
  have hε₁_le1 : ε₁ ≤ 1 := density_lower_le_one hf_meas hε₁ hf_bounds hf_int
  have h1_leε₂ : 1 ≤ ε₂ := one_le_density_upper hf_meas hε₁ hf_bounds hf_int
  let c₀ : ℝ := (Real.exp 1 * ε₂ * D₂ / ((L - 1 : ℕ) : ℝ)) ^ (L - 1) * Real.exp (1 / 8)
  have hc₀_pos : 0 < c₀ := by
    have : 1 ≤ L - 1 := by omega
    dsimp only [c₀]; positivity
  let D : ℝ := 64 * (4 * c₀) ^ M
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let n_base : ℕ :=
    max 3 (max (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) + 1) (Nat.ceil ((8 * c₀) ^ 8) + 1))
  have hω_ev : ∃ n₁ : ℕ, ∀ n ≥ n₁, 0 ≤ ω n := Filter.eventually_atTop.mp (hω.eventually_ge_atTop 0)
  obtain ⟨n₁, hn₁⟩ := hω_ev
  refine ⟨D, hD_pos, max n₁ n_base, fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  have hωn_nn : 0 ≤ ω n := hn₁ n (le_trans (le_max_left _ _) hn)
  have hn_base : n_base ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_base
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let N := K * M
  have hN_pos : 0 < N := Nat.mul_pos hK hM
  have hmean : (L : ℝ) ≤ ε₁ * ((n : ℝ) / (N : ℝ) ^ 2) := by
    have hexp_ge : Real.exp (8 * (L : ℝ) + 1) ≤ (n : ℝ) := by
      have hceil : (Nat.ceil (Real.exp (8 * (L : ℝ) + 1)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_base))
      exact le_trans (Nat.le_ceil _) hceil
    have hlog_ge : 8 * (L : ℝ) + 1 ≤ Real.log (n : ℝ) := by
      calc 8 * (L : ℝ) + 1 = Real.log (Real.exp (8 * (L : ℝ) + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_ge
    have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by rw [← hgrid]; ring
    have hε₁θ : Real.log (n : ℝ) ≤ ε₁ * thetaSeq ε₁ α ω n := by
      have := mul_le_mul_of_nonneg_left hθ_lo hε₁.le
      rwa [mul_div_cancel₀ _ hε₁.ne'] at this
    have hε₁γ : ε₁ * γ ≤ 1 := by
      calc ε₁ * γ ≤ 1 * 1 := mul_le_mul hε₁_le1 hγ.2.le hγ.1.le zero_le_one
        _ = 1 := one_mul 1
    have h8_lo : 8 * (L : ℝ) ≤ ε₁ * (thetaSeq ε₁ α ω n - γ) := by
      linarith [show ε₁ * (thetaSeq ε₁ α ω n - γ) = ε₁ * thetaSeq ε₁ α ω n - ε₁ * γ by ring]
    have h8_rhs : ε₁ * (thetaSeq ε₁ α ω n - γ) = 8 * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) := by
      rw [← h8]; ring
    linarith
  have hn_div_D₂ : (n : ℝ) / (N : ℝ) ^ 2 ≤ D₂ * Real.log (n : ℝ) := by
    have h8 : 8 * ((n : ℝ) / (N : ℝ) ^ 2) = thetaSeq ε₁ α ω n - γ := by rw [← hgrid]; ring
    linarith [hγ.1, mul_nonneg hD₂.le hlog_pos.le]
  have hθ_ge2 : 2 ≤ thetaSeq ε₁ α ω n := by
    have := mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 8)
    have h8 : 8 * (ε₁ * ((n : ℝ) / (N : ℝ) ^ 2)) = ε₁ * (thetaSeq ε₁ α ω n - γ) := by
      rw [← hgrid]; ring
    have h16 : (16 : ℝ) ≤ ε₁ * (thetaSeq ε₁ α ω n - γ) := by
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hε₁_ge : ε₁ * (thetaSeq ε₁ α ω n - γ) ≤ 1 * (thetaSeq ε₁ α ω n - γ) := by
      refine mul_le_mul_of_nonneg_right hε₁_le1 ?_
      rw [← hgrid]; positivity
    linarith [hγ.1]
  have hN_sqrt : (N : ℝ) ≤ 4 * Real.sqrt (n : ℝ) :=
    grid_div_le_mul_sqrt (by omega : 0 < n) hN_pos hθ_ge2 hγ.2.le hgrid
  let goodWalks := fun (x : Fin N) (k : ℕ) ↦
    ((intLatticeGraph 2).finsetRootedWalkLength k ![(x.1 : ℤ), (M : ℤ) - 1]).filter
      fun p ↦ p.2.support.Nodup ∧ ∀ w ∈ p.2.support, w ∈ inBox N M
  have hcompl_sub : (fnEvent n N M K L rfl)ᶜ ⊆
      ⋃ dir : Bool, ⋃ s : Fin K, ⋃ x : Fin N, ⋃ k ∈ Finset.Icc (M - 1) (N * M - 1),
        ⋃ p ∈ goodWalks x k, ⋂ ij ∈ walkCells hN_pos rfl dir s p, sparseCellEvent n N L ij := by
    intro ω₀ hω₀
    simp only [Set.mem_compl_iff, mem_fnEvent] at hω₀
    obtain ⟨dir, s, x, k, hk, p, hp_mem, hp_nd, hp_box, _, hp_sp⟩ :=
      exists_rootedWalk_sparse_of_not_hasBackboneCrossings hM hK rfl hω₀
    refine Set.mem_iUnion.mpr ⟨dir, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨x, Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion₂.mpr ⟨p,
        Finset.mem_filter.mpr ⟨hp_mem, hp_nd, hp_box⟩, Set.mem_iInter₂.mpr fun ij hij ↦ ?_⟩⟩⟩⟩⟩
    exact (isDenseCell_eq_false_iff ω₀ ij).mp (hp_sp ij hij)
  let _ : IsProbabilityMeasure (sampleMeasure n f) :=
    isProbabilityMeasure_sampleMeasure n hf_meas hε₁ hf_bounds hf_int
  have hmono_c := measureReal_mono (μ := sampleMeasure n f) hcompl_sub
  let base : ℝ := c₀ / (n : ℝ) ^ (1 / 8 : ℝ)
  have hbase_nn : 0 ≤ base := by dsimp only [base]; positivity
  have hr_le_half : 4 * base ≤ 1 / 2 := by
    have hpow8 : (8 * c₀) ^ 8 ≤ (n : ℝ) := by
      have hceil : (Nat.ceil ((8 * c₀) ^ 8) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_base))
      exact le_trans (Nat.le_ceil _) hceil
    have h8c_le : 8 * c₀ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast (8 * c₀) 8, ← Real.rpow_mul (by positivity),
        show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    dsimp only [base]
    rw [show 4 * (c₀ / (n : ℝ) ^ (1 / 8 : ℝ)) = (8 * c₀) / (2 * (n : ℝ) ^ (1 / 8 : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hwalk_bound : ∀ dir s x k, k ∈ Finset.Icc (M - 1) (N * M - 1) →
      ∀ p ∈ goodWalks x k,
        (sampleMeasure n f).real (⋂ ij ∈ walkCells hN_pos rfl dir s p, sparseCellEvent n N L ij) ≤
          base ^ (k + 1) := by
    intro dir s x k _ p hp
    rw [Finset.mem_filter] at hp
    have hlen_p : p.2.length = k := mem_finsetRootedWalkLength.mp hp.1
    have hcard_p : (walkCells hN_pos rfl dir s p).card = k + 1 := by
      dsimp only [walkCells]
      rw [Finset.card_image_of_injOn ((boxToCell_injOn hN_pos rfl dir s).mono
        (fun w hw ↦ hp.2.2 w (List.mem_toFinset.mp hw))), List.toFinset_card_of_nodup hp.2.1,
        Walk.length_support, hlen_p]
    have hS : 1 ≤ (walkCells hN_pos rfl dir s p).card := by rw [hcard_p]; omega
    have hb := measureReal_iInter_sparseCellEvent_le_rpow_eighth hf_meas hε₁ hf_bounds hf_int
      hn3 hL hα (walkCells hN_pos rfl dir s p) hS hγ hgrid hn_div_D₂ hmean hωn_nn
    simpa [base, c₀, hcard_p] using hb
  have hcard_walk : ∀ x k, (goodWalks x k).card ≤ 4 ^ k := fun x k ↦
    (Finset.card_filter_le _ _).trans
      (by simpa using card_finsetRootedWalkLength_intLatticeGraph_le 2 k ![(x.1 : ℤ), (M : ℤ) - 1])
  have hsum_k : ∑ k ∈ Finset.Icc (M - 1) (N * M - 1), (4 * base) ^ (k + 1) ≤
      2 * (4 * base) ^ M := by
    have hNM_pos : 1 ≤ N * M := Nat.mul_pos hN_pos hM
    have hsub_le : ∑ k ∈ Finset.Icc (M - 1) (N * M - 1), (4 * base) ^ (k + 1) ≤
        ∑ i ∈ Finset.range (N * M), (4 * base) ^ M * (4 * base) ^ i := by
      have himg : Finset.Icc (M - 1) (N * M - 1) ⊆
          (Finset.range (N * M)).image (fun i ↦ i + (M - 1)) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_image.mpr ⟨k - (M - 1), Finset.mem_range.mpr (by omega), by omega⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
      rw [← pow_add]; congr 1; omega
    refine hsub_le.trans ?_
    rw [← Finset.mul_sum, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) hr_le_half i).trans
      (geom_two_inv_sum_le (N * M))
  have hcompl_le : (sampleMeasure n f).real (fnEvent n N M K L rfl)ᶜ ≤
      D * (n : ℝ) / (n : ℝ) ^ ((M : ℝ) / 8) := by
    refine hmono_c.trans ?_
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ dir : Bool, (sampleMeasure n f).real
          (⋃ s : Fin K, ⋃ x : Fin N, ⋃ k ∈ Finset.Icc (M - 1) (N * M - 1),
            ⋃ p ∈ goodWalks x k, ⋂ ij ∈ walkCells hN_pos rfl dir s p, sparseCellEvent n N L ij)
        ≤ ∑ dir : Bool, ∑ s : Fin K, ∑ x : Fin N, ∑ k ∈ Finset.Icc (M - 1) (N * M - 1),
            ∑ p ∈ goodWalks x k,
              (sampleMeasure n f).real
                (⋂ ij ∈ walkCells hN_pos rfl dir s p, sparseCellEvent n N L ij) := by
          refine Finset.sum_le_sum fun dir _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
          refine Finset.sum_le_sum fun s _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
          refine Finset.sum_le_sum fun x _ ↦ (measureReal_biUnion_finset_le _ _).trans ?_
          exact Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _dir : Bool, ∑ _s : Fin K, ∑ _x : Fin N, ∑ k ∈ Finset.Icc (M - 1) (N * M - 1),
            ∑ _p ∈ goodWalks _x k, base ^ (k + 1) := by
          refine Finset.sum_le_sum fun dir _ ↦ Finset.sum_le_sum fun s _ ↦
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun k hk ↦
            Finset.sum_le_sum fun p hp ↦ hwalk_bound dir s x k hk p hp
      _ ≤ ∑ _dir : Bool, ∑ _s : Fin K, ∑ _x : Fin N, ∑ k ∈ Finset.Icc (M - 1) (N * M - 1),
            (4 * base) ^ (k + 1) := by
          refine Finset.sum_le_sum fun dir _ ↦ Finset.sum_le_sum fun s _ ↦
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          calc ((goodWalks x k).card : ℝ) * base ^ (k + 1)
              ≤ (4 : ℝ) ^ k * base ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_walk x k) (by positivity)
            _ ≤ (4 : ℝ) ^ (k + 1) * base ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
                  (by positivity)
            _ = (4 * base) ^ (k + 1) := (mul_pow 4 base (k + 1)).symm
      _ ≤ ∑ _dir : Bool, ∑ _s : Fin K, ∑ _x : Fin N, (2 * (4 * base) ^ M) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ hsum_k
      _ = 2 * ((K : ℝ) * (N : ℝ)) * (2 * (4 * base) ^ M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat]
          ring
      _ ≤ 2 * ((N : ℝ) * (N : ℝ)) * (2 * (4 * base) ^ M) := by
          have hKN : (K : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (show K ≤ K * M from Nat.le_mul_of_pos_right K hM)
          gcongr
      _ ≤ 2 * (16 * (n : ℝ)) * (2 * (4 * base) ^ M) := by
          have hsq : (N : ℝ) * (N : ℝ) ≤ 16 * (n : ℝ) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_sqrt 2
            rw [mul_pow, Real.sq_sqrt hn_pos.le, sq] at this
            norm_num at this ⊢
            exact this
          gcongr
      _ = D * (n : ℝ) / (n : ℝ) ^ ((M : ℝ) / 8) := by
          have hpowM : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ M = (n : ℝ) ^ ((M : ℝ) / 8) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) M, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
          dsimp only [base, D]
          rw [show 4 * (c₀ / (n : ℝ) ^ (1 / 8 : ℝ)) = (4 * c₀) / (n : ℝ) ^ (1 / 8 : ℝ) by ring,
            div_pow, hpowM]
          ring
  have hcompl := measureReal_compl (μ := sampleMeasure n f) (measurableSet_fnEvent n N M K L rfl)
  rw [probReal_univ] at hcompl
  linarith

/-- Equation `(4.1)` (`fn_fin_est`): choosing `M = 96` yields `ℙ(F_n) ≥ 1 - 1 / n ^ 10` for all
sufficiently large `n`. -/
theorem measureReal_fnEvent_ge_one_sub_pow_ten {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ D₂ α : ℝ} {ω : ℕ → ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1)
    (hD₂ : 0 < D₂) {L : ℕ} (hL : 2 ≤ L) (hα : 8 * (L : ℝ) - 1 ≤ α)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ K : ℕ, 1 ≤ K →
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      8 * (n : ℝ) * (1 / ((K * 96 : ℕ) : ℝ)) ^ 2 = thetaSeq ε₁ α ω n - γ →
      Real.log (n : ℝ) / ε₁ ≤ thetaSeq ε₁ α ω n →
      thetaSeq ε₁ α ω n ≤ D₂ * Real.log (n : ℝ) →
      1 - 1 / (n : ℝ) ^ 10 ≤
        (sampleMeasure n f).real (fnEvent n (K * 96) 96 K L rfl) := by
  obtain ⟨D, hD, n₁, hn₁⟩ := measureReal_fnEvent_ge hf_meas hε₁ hf_bounds hf_int hD₂
    hL (M := 96) (by decide) hα hω
  refine ⟨max 3 (max n₁ (Nat.ceil D + 1)), le_max_left _ _,
    fun n hn K hK γ hγ hgrid hθ_lo hθ_hi ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hD_le : D ≤ (n : ℝ) := by
    have hceil : (Nat.ceil D : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    exact le_trans (Nat.le_ceil D) hceil
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h96 : (n : ℝ) ^ ((96 : ℝ) / 8) = (n : ℝ) ^ 12 := by
    rw [show (96 : ℝ) / 8 = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbound : D * (n : ℝ) / (n : ℝ) ^ ((96 : ℝ) / 8) ≤ 1 / (n : ℝ) ^ 10 := by
    rw [h96]
    have h1 : D * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hD_le hn_pos.le
    have h2 : D * (n : ℝ) / (n : ℝ) ^ 12 ≤ (n : ℝ) * (n : ℝ) / (n : ℝ) ^ 12 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (n : ℝ) * (n : ℝ) / (n : ℝ) ^ 12 = 1 / (n : ℝ) ^ 10 := by
      field_simp [hn_pos.ne']
    linarith
  have hfn := hn₁ n hn_n1 K hK γ hγ hgrid hθ_lo hθ_hi
  linarith

end FnLemProof

end Papers.arxiv_2112_05641
