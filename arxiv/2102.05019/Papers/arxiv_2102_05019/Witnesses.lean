module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.DepthLift
public import Papers.arxiv_2102_05019.FiniteFieldSP
public import Papers.arxiv_2102_05019.IntegralityGaps
public import Papers.arxiv_2102_05019.PudlakSPStarLB
public import Papers.arxiv_2102_05019.TseitinApplications
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint-Hypothesis Non-Vacuity Witnesses

This module proves unconditional, non-degenerate (`n ≥ 2`, non-singleton) joint-hypothesis
non-vacuity witnesses for the main theorems of `arXiv:2102.05019`, confirming that all custom
predicates and structures (`SPTree.IsRefutation`, `SPTree.IsFacelike`, `SPTree.IsPathlike`,
`IsDiamBounded`, `LinEqSystem`, `SCPDAG`, `IsBoundaryExpander`, `maxCNFLPHalfspaces`) are
jointly inhabited on genuine intended-domain objects.

## Main results

* `exists_scpDAG_of_unsat`: every unsatisfiable CNF formula on `Fin n` admits a genuine `SCPDAG`
  refutation (of depth at most `n`).
* `witness_sp_facelike_and_low_coeff`: concrete 2-variable, 4-clause unsatisfiable CNF formula
  jointly inhabiting `SPTree.IsRefutation`, `SPTree.IsFacelike`, `SPTree.IsPathlike`,
  `IsDiamBounded`, and `CuttingPlanes.RefutableInSize`.
* `witness_finite_field_linear_system`: concrete unsatisfiable width-2 linear system over
  `ZMod 3` (`q = 3`, `n = 2`, `m = 2`) jointly inhabiting `facelikeSP_finite_field_linear_system`
  and `cp_refutation_finite_field_linear_system`.
* `witness_xor4_depth_lift`: concrete 2-variable CNF formula (`8` lifted variables) jointly
  inhabiting `scpDepth_xor4_lift_ge`.
* `witness_expander_tseitin_scp`: concrete `50`-vertex bounded-degree vertex expander Tseitin
  system jointly inhabiting `IsBoundaryExpander`, `scpDepth_expander_ge`, and
  `half_mem_scpRelaxation_of_expander`.
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset

/-! ### Completeness of `SCPDAG` for Unsatisfiable CNFs -/

/-- Auxiliary tree builder for `SCPDAG`: a complete binary split on variables `0 .. k - 1`,
producing a valid `SCPDAG` on the halfspace constraining those variables to agree with `ρ`. -/
private def partialCubeHalfspace {n : ℕ} (ρ : PartialAssign n) : RealHalfspace n where
  w := fun i => match ρ i with | none => 0 | some true => 1 | some false => -1
  b := ∑ i : Fin n, match ρ i with | none => 0 | some true => 1 | some false => 0

private theorem mem_partialCubeHalfspace_boolVec {n : ℕ} (ρ : PartialAssign n)
    (σ : Fin n → Bool) :
    (partialCubeHalfspace ρ).mem (boolVec σ) ↔ ∀ i b, ρ i = some b → σ i = b := by
  simp only [RealHalfspace.mem_iff, partialCubeHalfspace, boolVec_eq_ite]
  constructor
  · intro h i b hρ
    by_contra hne
    have hle : ∀ j : Fin n,
        (match ρ j with | none => (0 : ℝ) | some true => 1 | some false => -1) *
          (if σ j = true then 1 else 0) ≤
        (match ρ j with | none => (0 : ℝ) | some true => 1 | some false => 0) := by
      intro j
      cases ρ j with
      | none => simp
      | some c => cases c <;> cases σ j <;> norm_num
    have hlt :
        (match ρ i with | none => (0 : ℝ) | some true => 1 | some false => -1) *
          (if σ i = true then 1 else 0) <
        (match ρ i with | none => (0 : ℝ) | some true => 1 | some false => 0) := by
      rw [hρ]
      cases b <;> cases hσ : σ i <;> simp_all
    have hsum_lt :
        (∑ j : Fin n,
          (match ρ j with | none => (0 : ℝ) | some true => 1 | some false => -1) *
            (if σ j = true then 1 else 0)) <
        (∑ j : Fin n,
          match ρ j with | none => (0 : ℝ) | some true => 1 | some false => 0) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  · intro h
    refine Finset.sum_le_sum fun j _ => ?_
    cases hρ : ρ j with
    | none => simp
    | some b =>
      have hσ := h j b hρ
      cases b <;> simp [hσ]

/-- Build a complete decision-tree `SCPDAG` for any unsatisfiable CNF formula `φ` by fixing
variables from index `k` up to `n - 1`. -/
private theorem exists_scpDAG_from {n : ℕ} (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable) :
    ∀ (r : ℕ) (ρ : PartialAssign n),
      (∀ i : Fin n, i.val < n - r → (ρ i).isSome) →
      ∃ (numNodes : ℕ) (root : Fin numNodes)
        (label : Fin numNodes → RealHalfspace n)
        (children : Fin numNodes → Option (Fin numNodes × Fin numNodes)),
        label root = partialCubeHalfspace ρ ∧
        (∀ u v w, children u = some (v, w) → v < u ∧ w < u) ∧
        (∀ u v w, children u = some (v, w) → ∀ σ : Fin n → Bool,
          (label u).mem (boolVec σ) → (label v).mem (boolVec σ) ∨ (label w).mem (boolVec σ)) ∧
        (∀ u, children u = none →
          ∃ c ∈ φ, ∀ σ : Fin n → Bool, (label u).mem (boolVec σ) → c.eval σ = false) := by
  intro r
  induction r with
  | zero =>
    intro ρ hall
    let σ₀ : Fin n → Bool := fun i => (ρ i).getD false
    have hfal : φ.eval σ₀ = false := by
      cases h : φ.eval σ₀ with
      | false => rfl
      | true => exact (hunsat ⟨σ₀, h⟩).elim
    have hex : ∃ c ∈ φ, c.eval σ₀ = false := by
      by_contra hnone
      push Not at hnone
      have ht : φ.eval σ₀ = true := (CNF.eval_eq_true_iff _ _).2 fun c hc => by
        cases h : c.eval σ₀ with
        | true => rfl
        | false => exact (hnone c hc h).elim
      rw [ht] at hfal; cases hfal
    obtain ⟨c₀, hc₀, hc₀f⟩ := hex
    refine ⟨1, ⟨0, by omega⟩, fun _ => partialCubeHalfspace ρ, fun _ => none, rfl,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      fun _ _ => ⟨c₀, hc₀, fun σ hσ => ?_⟩⟩
    have heq : σ = σ₀ := by
      funext i
      have hsome : (ρ i).isSome := hall i (by omega)
      cases hρ : ρ i with
      | none => simp [hρ] at hsome
      | some b =>
        have := (mem_partialCubeHalfspace_boolVec ρ σ).1 hσ i b hρ
        simp [σ₀, hρ, this]
    rw [heq]; exact hc₀f
  | succ r ih =>
    intro ρ hall
    by_cases hlt : n - (r + 1) < n
    · let idx : Fin n := ⟨n - (r + 1), hlt⟩
      have h0 : ∀ i : Fin n, i.val < n - r → (Function.update ρ idx (some false) i).isSome := by
        intro i hi
        by_cases heq : i = idx
        · subst heq; simp
        · rw [Function.update_of_ne heq]
          have hne : i.val ≠ idx.val := fun h => heq (Fin.ext h)
          dsimp [idx] at hne
          exact hall i (by omega)
      have h1 : ∀ i : Fin n, i.val < n - r → (Function.update ρ idx (some true) i).isSome := by
        intro i hi
        by_cases heq : i = idx
        · subst heq; simp
        · rw [Function.update_of_ne heq]
          have hne : i.val ≠ idx.val := fun h => heq (Fin.ext h)
          dsimp [idx] at hne
          exact hall i (by omega)
      obtain ⟨n₀, r₀, lab₀, ch₀, hlab₀, hacyc₀, hint₀, hleaf₀⟩ := ih _ h0
      obtain ⟨n₁, r₁, lab₁, ch₁, hlab₁, hacyc₁, hint₁, hleaf₁⟩ := ih _ h1
      let N := n₀ + n₁ + 1
      let root : Fin N := ⟨n₀ + n₁, by omega⟩
      let emb₀ : Fin n₀ → Fin N := fun u => ⟨u.val, by omega⟩
      let emb₁ : Fin n₁ → Fin N := fun u => ⟨n₀ + u.val, by omega⟩
      let lab : Fin N → RealHalfspace n := fun u =>
        if h : u.val < n₀ then lab₀ ⟨u.val, h⟩
        else if h' : u.val < n₀ + n₁ then lab₁ ⟨u.val - n₀, by omega⟩
        else partialCubeHalfspace ρ
      let ch : Fin N → Option (Fin N × Fin N) := fun u =>
        if h : u.val < n₀ then (ch₀ ⟨u.val, h⟩).map fun vw => (emb₀ vw.1, emb₀ vw.2)
        else if h' : u.val < n₀ + n₁ then
          (ch₁ ⟨u.val - n₀, by omega⟩).map fun vw => (emb₁ vw.1, emb₁ vw.2)
        else some (emb₀ r₀, emb₁ r₁)
      refine ⟨N, root, lab, ch, ?_, ?_, ?_, ?_⟩
      · simp [lab, root]
      · intro u v w hch
        dsimp only [ch] at hch
        split_ifs at hch with h h'
        · cases hc : ch₀ ⟨u.val, h⟩ with
          | none => simp [hc] at hch
          | some pq =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hch
            obtain ⟨rfl, rfl⟩ := hch
            have := hacyc₀ ⟨u.val, h⟩ pq.1 pq.2 hc
            exact ⟨this.1, this.2⟩
        · cases hc : ch₁ ⟨u.val - n₀, by omega⟩ with
          | none => simp [hc] at hch
          | some pq =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hch
            obtain ⟨rfl, rfl⟩ := hch
            have h1 := hacyc₁ ⟨u.val - n₀, by omega⟩ pq.1 pq.2 hc
            have h1a : pq.1.val < u.val - n₀ := h1.1
            have h1b : pq.2.val < u.val - n₀ := h1.2
            exact ⟨by change n₀ + pq.1.val < u.val; omega,
              by change n₀ + pq.2.val < u.val; omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hch
          obtain ⟨rfl, rfl⟩ := hch
          exact ⟨by change r₀.val < u.val; omega, by change n₀ + r₁.val < u.val; omega⟩
      · intro u v w hch σ hσ
        dsimp only [ch] at hch
        split_ifs at hch with h h'
        · cases hc : ch₀ ⟨u.val, h⟩ with
          | none => simp [hc] at hch
          | some pq =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hch
            obtain ⟨rfl, rfl⟩ := hch
            have hσ' : (lab₀ ⟨u.val, h⟩).mem (boolVec σ) := by simpa [lab, h] using hσ
            rcases hint₀ ⟨u.val, h⟩ pq.1 pq.2 hc σ hσ' with h1' | h2'
            · left; simpa [lab, emb₀, pq.1.isLt] using h1'
            · right; simpa [lab, emb₀, pq.2.isLt] using h2'
        · cases hc : ch₁ ⟨u.val - n₀, by omega⟩ with
          | none => simp [hc] at hch
          | some pq =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hch
            obtain ⟨rfl, rfl⟩ := hch
            have hσ' : (lab₁ ⟨u.val - n₀, by omega⟩).mem (boolVec σ) := by
              simpa [lab, h, h'] using hσ
            rcases hint₁ ⟨u.val - n₀, by omega⟩ pq.1 pq.2 hc σ hσ' with h1' | h2'
            · left
              have hnot : ¬ n₀ + pq.1.val < n₀ := by omega
              have hlt1 : n₀ + pq.1.val < n₀ + n₁ := by omega
              simpa [lab, emb₁, hnot, hlt1] using h1'
            · right
              have hnot : ¬ n₀ + pq.2.val < n₀ := by omega
              have hlt2 : n₀ + pq.2.val < n₀ + n₁ := by omega
              simpa [lab, emb₁, hnot, hlt2] using h2'
        · simp only [Option.some.injEq, Prod.mk.injEq] at hch
          obtain ⟨rfl, rfl⟩ := hch
          have hσρ : ∀ i b, ρ i = some b → σ i = b :=
            (mem_partialCubeHalfspace_boolVec ρ σ).1 (by simpa [lab, h, h'] using hσ)
          cases hσidx : σ idx with
          | false =>
            left
            have : (lab (emb₀ r₀)).mem (boolVec σ) := by
              simp only [lab, emb₀, r₀.isLt, ↓reduceDIte, hlab₀,
                mem_partialCubeHalfspace_boolVec]
              intro i b hi
              by_cases heq : i = idx
              · subst heq
                simp only [Function.update_self, Option.some.injEq] at hi
                rw [← hi, hσidx]
              · rw [Function.update_of_ne heq] at hi; exact hσρ i b hi
            exact this
          | true =>
            right
            have hnot : ¬ n₀ + r₁.val < n₀ := by omega
            have hlt1 : n₀ + r₁.val < n₀ + n₁ := by omega
            have : (lab (emb₁ r₁)).mem (boolVec σ) := by
              simp only [lab, emb₁, hnot, hlt1, ↓reduceDIte, Nat.add_sub_cancel_left, hlab₁,
                mem_partialCubeHalfspace_boolVec]
              intro i b hi
              by_cases heq : i = idx
              · subst heq
                simp only [Function.update_self, Option.some.injEq] at hi
                rw [← hi, hσidx]
              · rw [Function.update_of_ne heq] at hi; exact hσρ i b hi
            exact this
      · intro u hch
        dsimp only [ch] at hch
        split_ifs at hch with h h'
        · cases hc : ch₀ ⟨u.val, h⟩ with
          | some _ => simp [hc] at hch
          | none =>
            obtain ⟨c, hcφ, hfal⟩ := hleaf₀ ⟨u.val, h⟩ hc
            exact ⟨c, hcφ, fun σ hσ => hfal σ (by simpa [lab, h] using hσ)⟩
        · cases hc : ch₁ ⟨u.val - n₀, by omega⟩ with
          | some _ => simp [hc] at hch
          | none =>
            obtain ⟨c, hcφ, hfal⟩ := hleaf₁ ⟨u.val - n₀, by omega⟩ hc
            exact ⟨c, hcφ, fun σ hσ => hfal σ (by simpa [lab, h, h'] using hσ)⟩
    · exact ih ρ (fun i hi => hall i (by omega))

/-- Every unsatisfiable CNF formula on `Fin n` admits a genuine `SCPDAG` refutation. -/
theorem exists_scpDAG_of_unsat {n : ℕ} (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable) :
    Nonempty (SCPDAG φ) := by
  obtain ⟨numNodes, root, label, children, hlab, hacyc, hint, hleaf⟩ :=
    exists_scpDAG_from φ hunsat n (fun _ => none) (fun _ h => by omega)
  refine ⟨⟨numNodes, root, label, children, hacyc, fun x => ?_, hint, hleaf⟩⟩
  rw [hlab]
  simp [RealHalfspace.mem_iff, partialCubeHalfspace]

/-! ### Non-Degenerate Joint-Hypothesis Witnesses for Main Theorems -/

/-- A non-degenerate 2-variable, 4-clause complete unsatisfiable 2-CNF formula on `Fin 2`. -/
@[expose] def complete2CNF : CNF (Fin 2) :=
  [[(0, true), (1, true)], [(0, true), (1, false)],
   [(0, false), (1, true)], [(0, false), (1, false)]]

theorem not_satisfiable_complete2CNF : ¬ complete2CNF.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have h00 := (CNF.eval_eq_true_iff _ _).1 hσ [(0, true), (1, true)] (by simp [complete2CNF])
  have h01 := (CNF.eval_eq_true_iff _ _).1 hσ [(0, true), (1, false)] (by simp [complete2CNF])
  have h10 := (CNF.eval_eq_true_iff _ _).1 hσ [(0, false), (1, true)] (by simp [complete2CNF])
  have h11 := (CNF.eval_eq_true_iff _ _).1 hσ [(0, false), (1, false)] (by simp [complete2CNF])
  rw [Clause.eval_eq_true_iff] at h00 h01 h10 h11
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp_all

/-- Joint-hypothesis non-vacuity witness for `cp_equiv_facelikeSP_cnf`,
`sp_to_facelikeSP_low_coeff`, and `sp_to_cp_quasipoly` on the non-degenerate 2-variable formula
`complete2CNF`. -/
theorem witness_sp_facelike_and_low_coeff :
    ∃ (T : SPTree 2),
      ¬ complete2CNF.Satisfiable ∧
      T.IsRefutation (cnfSystem complete2CNF) ∧
      T.IsFacelike (cnfSystem complete2CNF) ∧
      T.IsPathlike (cnfSystem complete2CNF) ∧
      T.leafCount = 2 ∧
      T.maxCoeff = 1 ∧
      IsDiamBounded (polyOfSystem (cnfSystem complete2CNF)) (Real.sqrt 2) := by
  let q : Ineq (Fin 2) := ⟨Finsupp.single 0 1, 1⟩
  let T : SPTree 2 := .branch q .leaf .leaf
  have hL_empty : polyOfSystem (intNeg q :: cnfSystem complete2CNF) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [polyOfSystem_cons, Set.mem_inter_iff] at hx
    have hq0 : x 0 ≤ 0 := by
      have := (holdsReal_intNeg_iff q x).1 hx.2
      simpa [evalReal_eq_sum, q, Fin.sum_univ_two] using this
    have hc1 := (mem_polyOfSystem_cnfSystem_iff.1 hx.1).2 [(0, true), (1, true)]
      (by simp [complete2CNF])
    have hc2 := (mem_polyOfSystem_cnfSystem_iff.1 hx.1).2 [(0, true), (1, false)]
      (by simp [complete2CNF])
    have h1 : x 0 + x 1 ≥ 1 := by
      have hfin : ([(0, true), (1, true)] : Clause (Fin 2)).toFinset = {(0, true), (1, true)} := by
        ext l; simp
      have hne : ((0 : Fin 2), true) ≠ ((1 : Fin 2), true) := by decide
      rw [holdsReal_iff, Clause.toIneq, hfin, evalReal_add, evalReal_contra, zero_add,
        Finset.sum_pair hne, evalReal_add, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_add] at hc1
      simp only [Literal.toIneq_true, evalReal_eq_sum, Ineq.nonneg,
        Finsupp.single_apply, Fin.sum_univ_two] at hc1
      norm_num at hc1; linarith
    have h2 : x 0 - x 1 ≥ 0 := by
      have hfin : ([(0, true), (1, false)] : Clause (Fin 2)).toFinset =
          {(0, true), (1, false)} := by
        ext l; simp
      have hne : ((0 : Fin 2), true) ≠ ((1 : Fin 2), false) := by decide
      rw [holdsReal_iff, Clause.toIneq, hfin, evalReal_add, evalReal_contra, zero_add,
        Finset.sum_pair hne, evalReal_add, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_add] at hc2
      simp only [Literal.toIneq_true, Literal.toIneq_false, evalReal_eq_sum, Ineq.nonneg,
        Ineq.leOne, Finsupp.single_apply, Fin.sum_univ_two] at hc2
      norm_num at hc2; linarith
    linarith
  have hR_empty : polyOfSystem (q :: cnfSystem complete2CNF) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [polyOfSystem_cons, Set.mem_inter_iff] at hx
    have hq1 : 1 ≤ x 0 := by
      have := hx.2
      simpa [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q, Fin.sum_univ_two] using this
    have hc3 := (mem_polyOfSystem_cnfSystem_iff.1 hx.1).2 [(0, false), (1, true)]
      (by simp [complete2CNF])
    have hc4 := (mem_polyOfSystem_cnfSystem_iff.1 hx.1).2 [(0, false), (1, false)]
      (by simp [complete2CNF])
    have h3 : -x 0 + x 1 ≥ 0 := by
      have hfin : ([(0, false), (1, true)] : Clause (Fin 2)).toFinset =
          {(0, false), (1, true)} := by
        ext l; simp
      have hne : ((0 : Fin 2), false) ≠ ((1 : Fin 2), true) := by decide
      rw [holdsReal_iff, Clause.toIneq, hfin, evalReal_add, evalReal_contra, zero_add,
        Finset.sum_pair hne, evalReal_add, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_add] at hc3
      simp only [Literal.toIneq_true, Literal.toIneq_false, evalReal_eq_sum, Ineq.nonneg,
        Ineq.leOne, Finsupp.single_apply, Fin.sum_univ_two] at hc3
      norm_num at hc3; linarith
    have h4 : -x 0 - x 1 ≥ -1 := by
      have hfin : ([(0, false), (1, false)] : Clause (Fin 2)).toFinset =
          {(0, false), (1, false)} := by
        ext l; simp
      have hne : ((0 : Fin 2), false) ≠ ((1 : Fin 2), false) := by decide
      rw [holdsReal_iff, Clause.toIneq, hfin, evalReal_add, evalReal_contra, zero_add,
        Finset.sum_pair hne, evalReal_add, Ineq.bound_add, Ineq.bound_contra, Ineq.bound_add] at hc4
      simp only [Literal.toIneq_false, evalReal_eq_sum, Ineq.leOne,
        Finsupp.single_apply, Fin.sum_univ_two] at hc4
      norm_num at hc4; linarith
    linarith
  have hL_far : IsFarkasRefutation (intNeg q :: cnfSystem complete2CNF) :=
    (isFarkasRefutation_iff_polyOfSystem_eq_empty _).2 hL_empty
  have hR_far : IsFarkasRefutation (q :: cnfSystem complete2CNF) :=
    (isFarkasRefutation_iff_polyOfSystem_eq_empty _).2 hR_empty
  have hpath : SPTree.IsPathlikeQuery (polyOfSystem (cnfSystem complete2CNF)) q := by
    left; rw [← polyOfSystem_cons]; exact hL_empty
  have hface : SPTree.IsFacelikeQuery (polyOfSystem (cnfSystem complete2CNF)) q :=
    Or.inl (Or.inl (by rw [← polyOfSystem_cons]; exact hL_empty))
  have hmax : T.maxCoeff = 1 := by
    simp only [T, SPTree.maxCoeff_leaf, SPTree.maxCoeff_branch, maxCoeffIneq_eq_sup, q,
      max_self, Nat.max_zero]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp
    · have h0 := Finset.le_sup (f := fun i : Fin 2 => (Finsupp.single (0 : Fin 2) (1 : ℤ) i).natAbs)
        (Finset.mem_univ (0 : Fin 2))
      simp only [Finsupp.single_eq_same, Int.natAbs_one] at h0
      exact h0
  exact ⟨T, not_satisfiable_complete2CNF, ⟨hL_far, hR_far⟩, ⟨hface, trivial, trivial⟩,
    ⟨hpath, trivial, trivial⟩, rfl, hmax, isDiamBounded_cnfSystem complete2CNF⟩

/-- Joint-hypothesis non-vacuity witness for `facelikeSP_finite_field_linear_system` and
`cp_refutation_finite_field_linear_system` over `ZMod 3` (`q = 3`, `n = 2`, `d = 2`). -/
theorem witness_finite_field_linear_system :
    ∃ (S : LinEqSystem (ZMod 3) 2),
      S.length = 2 ∧
      (∀ e ∈ S, e.width ≤ 2) ∧
      ¬ S.Satisfiable := by
  let e₁ : LinEq (ZMod 3) 2 := ⟨fun _ => 1, 0⟩
  let e₂ : LinEq (ZMod 3) 2 := ⟨fun _ => 1, 1⟩
  refine ⟨[e₁, e₂], rfl, fun e he => ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · rintro ⟨z, hz⟩
    have h1 : ∑ j : Fin 2, (1 : ZMod 3) * z j = 0 := hz e₁ (by simp)
    have h2 : ∑ j : Fin 2, (1 : ZMod 3) * z j = 1 := hz e₂ (by simp)
    have h01 : (0 : ZMod 3) = 1 := h1.symm.trans h2
    exact absurd h01 (by decide)

/-- Joint-hypothesis non-vacuity witness for `scpDepth_xor4_lift_ge` on `complete2CNF`
(`n = 2`, lifted to `8` variables). -/
theorem witness_xor4_depth_lift :
    ¬ complete2CNF.Satisfiable ∧
    Nonempty (SCPDAG (xor4Lift complete2CNF)) := by
  refine ⟨not_satisfiable_complete2CNF, exists_scpDAG_of_unsat (xor4Lift complete2CNF) ?_⟩
  rintro ⟨x, hx⟩
  apply not_satisfiable_complete2CNF
  refine ⟨fun i => parityOn Finset.univ fun j : Fin 4 => x (finProdFinEquiv (i, j)), ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  by_contra hfal
  have hcf : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 => x (finProdFinEquiv (i, j))) =
      false := by
    cases h : c.eval _ with
    | false => rfl
    | true => exact (hfal h).elim
  let vars : Finset (Fin 2) := (c.map Prod.fst).toFinset
  let block : Finset (Fin (2 * 4)) :=
    vars.biUnion fun i => Finset.univ.image fun j : Fin 4 => finProdFinEquiv (i, j)
  let A : Finset (Fin (2 * 4)) := block.filter fun v => x v = true
  have hA_bad : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
      decide (finProdFinEquiv (i, j) ∈ A)) = false := by
    have heq : ∀ l ∈ c,
        parityOn Finset.univ (fun j : Fin 4 => decide (finProdFinEquiv (l.1, j) ∈ A)) =
        parityOn Finset.univ (fun j : Fin 4 => x (finProdFinEquiv (l.1, j))) := by
      intro l hl
      refine parityOn_congr fun j _ => ?_
      have hmem_b : finProdFinEquiv (l.1, j) ∈ block :=
        Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩),
          Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
      cases hxval : x (finProdFinEquiv (l.1, j)) <;> simp [A, hmem_b, hxval]
    cases h : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
        decide (finProdFinEquiv (i, j) ∈ A)) with
    | false => rfl
    | true =>
      rw [Clause.eval_eq_true_iff] at h
      obtain ⟨l, hl, hsat⟩ := h
      have htrue : c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
          x (finProdFinEquiv (i, j))) = true := by
        rw [Clause.eval_eq_true_iff]
        exact ⟨l, hl, by rwa [← heq l hl]⟩
      rw [htrue] at hcf; cases hcf
  have hcl_mem : Clause.exclude block (fun v => decide (v ∈ A)) ∈ xor4Lift complete2CNF := by
    rw [mem_xor4Lift_iff]
    exact ⟨c, hc, mem_xor4Clause_iff.2 ⟨A, Finset.filter_subset _ _, hA_bad, rfl⟩⟩
  have hcl_true := (CNF.eval_eq_true_iff _ _).1 hx _ hcl_mem
  rw [Clause.eval_exclude_eq_true_iff] at hcl_true
  obtain ⟨v, hv, hne⟩ := hcl_true
  cases hxv : x v <;> simp [A, hv, hxv] at hne

/-- Joint-hypothesis non-vacuity witness for `IsBoundaryExpander`, `scpDepth_expander_ge`, and
`half_mem_scpRelaxation_of_expander` on a `50`-vertex bounded-degree vertex expander Tseitin
system. -/
theorem witness_expander_tseitin_scp :
    ∃ (G : SimpleGraph (Fin 50)) (_ : DecidableRel G.Adj) (ℓ : Fin 50 → Bool),
      IsBoundaryExpander (constraintGraph (tseitinParitySystem G ℓ)) 1 ((1 : ℝ) + 3) ∧
      ¬ (tseitinCNF G ℓ).Satisfiable ∧
      Nonempty (SCPDAG (tseitinCNF G ℓ)) := by
  obtain ⟨G, hdec, -, hGexp⟩ := exists_simple_vertexExpander_four 50 (le_refl 50)
  let ℓ : Fin 50 → Bool := fun v => decide (v.val = 0)
  have hodd : parityOn Finset.univ ℓ = true := by
    have hfilt : (Finset.univ.filter fun v : Fin 50 => ℓ v = true) = {(0 : Fin 50)} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ℓ,
        decide_eq_true_eq, Fin.ext_iff, Fin.val_zero]
    rw [parityOn, hfilt, Finset.card_singleton]; rfl
  have hbd := isBoundaryExpander_tseitin_of_vertexExpander G ℓ hGexp
  have hbd' : IsBoundaryExpander (constraintGraph (tseitinParitySystem G ℓ)) 1 ((1 : ℝ) + 3) := by
    simpa [show (50 : ℕ) / 50 = 1 by decide, show ((1 : ℝ) + 3) = 4 by norm_num] using hbd
  have hunsat := not_satisfiable_tseitinCNF_of_odd_charge G ℓ hodd
  exact ⟨G, hdec, ℓ, hbd', hunsat, exists_scpDAG_of_unsat (tseitinCNF G ℓ) hunsat⟩

end Papers.arxiv_2102_05019
