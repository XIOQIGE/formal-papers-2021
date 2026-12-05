module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.GenOrd
public import Papers.arxiv_2109_03235.Hydra2

import Mathlib.Tactic.FinCases

/-!
# E-Cyclist Validation of the Figure 1 2-Hydra Cyclic Pre-Proof

This module formalizes the 17-node Berardi–Tatsuta 2-Hydra cyclic pre-proof from Figure 1 of
Stratulat, *E-Cyclist: Implementation of an Efficient Validation of FOL_ID Cyclic Induction
Reasoning* (`arXiv:2109.03235`, `main.tex:276-317`, `main.tex:421-534`) and validates it
end-to-end via E-Cyclist:

1. The exact 17-node pre-proof `hydraPreProof` (`main.tex:276-317`), proven normalized and locally
   sound in every `HydraLang`-structure via the syntactic $\mathrm{FOL}_{\mathrm{ID}}$ sequent
   calculus rules (`N L.Unf`, `p R.Unf`, `Weaken`, `Subst`, `Backl`).
2. Complete classification of its 3 `rb`-paths (`main.tex:447-448`) and verification of all 6
   progressing traces (`main.tex:518-528`).
3. Computation of the root measure `{N₁(x), N₂(y)}` by Algorithm 1 (`GenOrd`, `main.tex:501-503`),
   trace-based multiset validation of all 3 `rb`-paths (`main.tex:530-533`), proof of the global
   trace condition, and the resulting semantic proof that Hercules always wins the 2-Hydra battle
   (`∀ x y : ℕ, Hydra2 x y`).

## Main definitions

* `Papers.arxiv_2109_03235.HydraNode`, `Papers.arxiv_2109_03235.hydraPreProof`: the 17-node
  Berardi–Tatsuta cyclic pre-proof from Figure 1 (`main.tex:276-317`).
* `Papers.arxiv_2109_03235.hydraRB1`, `Papers.arxiv_2109_03235.hydraRB2`,
  `Papers.arxiv_2109_03235.hydraRB3`: the three `rb`-paths of Figure 1 (`main.tex:448`).

## Main results

* `Papers.arxiv_2109_03235.hydraPreProof_isNormalized` and
  `Papers.arxiv_2109_03235.hydraPreProof_locallySound`: normalization and local soundness of
  Figure 1 in every `HydraLang`-structure.
* `Papers.arxiv_2109_03235.hydraPreProof_rbPaths_classification` and
  `Papers.arxiv_2109_03235.hydraPreProof_all_six_traces_prog`: complete classification of the
  3 `rb`-paths and verification of all 6 progressing traces (`main.tex:518-528`).
* `Papers.arxiv_2109_03235.hydraPreProof_genOrd_root`: Algorithm 1 (`GenOrd`) yields the root
  measure `{N₁(x), N₂(y)}` (`main.tex:501-503`).
* `Papers.arxiv_2109_03235.hydraPreProof_valid_genOrd`: all 3 `rb`-paths pass trace-based
  multiset validation under `GenOrd` (`main.tex:530-533`).
* `Papers.arxiv_2109_03235.hydraPreProof_globalTraceCondition`: Figure 1 is a valid cyclic
  proof (`main.tex:531-533`).
* `Papers.arxiv_2109_03235.hydra2_always_wins` and
  `Papers.arxiv_2109_03235.hercules_always_wins_2hydra`: semantic consequence that Hercules
  always wins the 2-Hydra battle for all initial neck lengths `(x, y)`.
-/

public section

namespace Papers.arxiv_2109_03235

open FirstOrder Cslib.Algorithms.Lean.DFS

/-! ### Private Term Substitution and Realization Helpers -/

private def mZero (M : Type*) [HydraLang.Structure M] : M :=
  @Language.Structure.funMap HydraLang M _ 0 () Fin.elim0

private def mSucc (M : Type*) [HydraLang.Structure M] (m : M) : M :=
  @Language.Structure.funMap HydraLang M _ 1 () ![m]

private theorem realize_hZero {M : Type*} [HydraLang.Structure M] (ρ : HydraVar → M) :
    hZero.realize ρ = mZero M := by
  change @Language.Structure.funMap HydraLang M _ 0 ()
      (fun i ↦ (Fin.elim0 i : HydraLang.Term HydraVar).realize ρ) =
    mZero M
  unfold mZero
  congr 1
  funext i
  exact Fin.elim0 i

private theorem realize_hSucc {M : Type*} [HydraLang.Structure M] (ρ : HydraVar → M)
    (t : HydraLang.Term HydraVar) :
    (hSucc t).realize ρ = mSucc M (t.realize ρ) := by
  change @Language.Structure.funMap HydraLang M _ 1 () (fun i ↦ (![t] i).realize ρ) =
    mSucc M (t.realize ρ)
  unfold mSucc
  congr 1
  funext i
  fin_cases i
  rfl

private theorem realize_subst_update_hZero {M : Type*} [HydraLang.Structure M]
    (ρ : HydraVar → M) (xVar : HydraVar) (t : HydraLang.Term HydraVar) :
    (t.subst (Function.update hVar xVar hZero)).realize ρ =
      t.realize (Function.update ρ xVar (mZero M)) := by
  rw [Language.Term.realize_subst]
  congr 1
  funext v
  by_cases hv : v = xVar
  · subst hv
    simp [Function.update_self, realize_hZero]
  · simp [Function.update_of_ne hv, hVar_realize]

private def termAvoids (w : HydraVar) : HydraLang.Term HydraVar → Prop
  | .var v => v ≠ w
  | .func _ ts => ∀ i, termAvoids w (ts i)

private theorem termAvoids_hVar (w v : HydraVar) (h : v ≠ w) : termAvoids w (hVar v) :=
  h

private theorem termAvoids_hZero (w : HydraVar) : termAvoids w hZero :=
  fun i ↦ Fin.elim0 i

private theorem termAvoids_hSucc (w : HydraVar) (t : HydraLang.Term HydraVar)
    (h : termAvoids w t) : termAvoids w (hSucc t) := by
  intro i
  fin_cases i
  exact h

private theorem realize_subst_update_hSucc {M : Type*} [HydraLang.Structure M]
    (ρ : HydraVar → M) (m : M) (xVar freshVar : HydraVar) (t : HydraLang.Term HydraVar)
    (hav : termAvoids freshVar t) :
    (t.subst (Function.update hVar xVar (hSucc (hVar freshVar)))).realize
        (Function.update ρ freshVar m) =
      t.realize (Function.update ρ xVar (mSucc M m)) := by
  induction t with
  | var v =>
    change v ≠ freshVar at hav
    by_cases hv : v = xVar
    · subst hv
      simp [Function.update_self, realize_hSucc, hVar_realize]
    · simp [Function.update_of_ne hv, Function.update_of_ne hav, hVar_realize]
  | func f ts ih =>
    change Language.Structure.funMap f _ = Language.Structure.funMap f _
    congr 1
    funext i
    exact ih i (hav i)

/-! ### The 17-Node Berardi–Tatsuta 2-Hydra Cyclic Pre-Proof (Figure 1, `main.tex:276-317`) -/

/-- Vertices of the 2-Hydra cyclic pre-proof from Figure 1 (`main.tex:276-317`):
1 root (`vRoot`), 3 closed axiom leaves (`vAx00`, `vAx10`, `vAxX1`), 10 internal derivation nodes,
and 3 buds (`vBud1`, `vBud2`, `vBud3`) linked back to `vRoot`. -/
inductive HydraNode : Type
  | vRoot
  | vLeft1 | vAx00 | vLeft2 | vAx10 | vLeft3 | vLeft4 | vBud1
  | vRight1 | vAxX1 | vRight2 | vMid1 | vMid2 | vBud2 | vFar1 | vFar2 | vBud3
  deriving DecidableEq

/-- The list of all 17 nodes of `HydraNode`. -/
def hydraNodeList : List HydraNode :=
  [.vRoot, .vLeft1, .vAx00, .vLeft2, .vAx10, .vLeft3, .vLeft4, .vBud1,
   .vRight1, .vAxX1, .vRight2, .vMid1, .vMid2, .vBud2, .vFar1, .vFar2, .vBud3]

instance instFintypeHydraNode : Fintype HydraNode where
  elems := hydraNodeList.toFinset
  complete := fun v ↦ by cases v <;> simp [hydraNodeList]

/-- Every node belongs to `hydraNodeList`. -/
theorem mem_hydraNodeList (v : HydraNode) : v ∈ hydraNodeList := by
  cases v <;> simp [hydraNodeList]

/-- Root IAA `N_1(x)`. -/
@[expose]
def iaaN1x : HydraIAA := iaaN 1 (hVar .x)

/-- Root IAA `N_2(y)`. -/
@[expose]
def iaaN2y : HydraIAA := iaaN 2 (hVar .y)

/-- Sequent labelling each node of Figure 1 (`main.tex:280-312`). -/
def hydraSequent : HydraNode → FOLIDSequent HydraLang HydraPred hydraArity HydraVar
  | .vRoot => ⟨[iaaN1x, iaaN2y], [atomP (hVar .x) (hVar .y)]⟩
  | .vLeft1 => ⟨[iaaN1x], [atomP (hVar .x) hZero]⟩
  | .vAx00 => ⟨[], [atomP hZero hZero]⟩
  | .vLeft2 => ⟨[iaaN 1 (hVar .x')], [atomP (hSucc (hVar .x')) hZero]⟩
  | .vAx10 => ⟨[iaaN 1 hZero], [atomP (hSucc hZero) hZero]⟩
  | .vLeft3 => ⟨[iaaN 1 (hSucc (hVar .z)), iaaN 4 (hVar .z)],
      [atomP (hSucc (hSucc (hVar .z))) hZero]⟩
  | .vLeft4 => ⟨[iaaN 1 (hSucc (hVar .z)), iaaN 4 (hVar .z)],
      [atomP (hSucc (hVar .z)) (hVar .z)]⟩
  | .vBud1 => ⟨[iaaN1x, iaaN2y], [atomP (hVar .x) (hVar .y)]⟩
  | .vRight1 => ⟨[iaaN1x, iaaN 2 (hVar .y')], [atomP (hVar .x) (hSucc (hVar .y'))]⟩
  | .vAxX1 => ⟨[iaaN1x, iaaN 2 hZero], [atomP (hVar .x) (hSucc hZero)]⟩
  | .vRight2 => ⟨[iaaN 5 (hSucc (hVar .u)), iaaN1x, iaaN 2 (hVar .u)],
      [atomP (hVar .x) (hSucc (hSucc (hVar .u)))]⟩
  | .vMid1 => ⟨[iaaN 5 (hSucc (hVar .u)), iaaN 2 (hVar .u)],
      [atomP hZero (hSucc (hSucc (hVar .u)))]⟩
  | .vMid2 => ⟨[iaaN 5 (hSucc (hVar .u)), iaaN 2 (hVar .u)],
      [atomP (hSucc (hVar .u)) (hVar .u)]⟩
  | .vBud2 => ⟨[iaaN1x, iaaN2y], [atomP (hVar .x) (hVar .y)]⟩
  | .vFar1 => ⟨[iaaN 5 (hSucc (hVar .u)), iaaN 1 (hVar .x'), iaaN 2 (hVar .u)],
      [atomP (hSucc (hVar .x')) (hSucc (hSucc (hVar .u)))]⟩
  | .vFar2 => ⟨[iaaN 1 (hVar .x'), iaaN 2 (hVar .u)], [atomP (hVar .x') (hVar .u)]⟩
  | .vBud3 => ⟨[iaaN1x, iaaN2y], [atomP (hVar .x) (hVar .y)]⟩

/-- Derivation children in Figure 1 (`main.tex:280-312`). -/
def hydraChildren : HydraNode → List HydraNode
  | .vRoot => [.vLeft1, .vRight1]
  | .vLeft1 => [.vAx00, .vLeft2]
  | .vAx00 => []
  | .vLeft2 => [.vAx10, .vLeft3]
  | .vAx10 => []
  | .vLeft3 => [.vLeft4]
  | .vLeft4 => [.vBud1]
  | .vBud1 => []
  | .vRight1 => [.vAxX1, .vRight2]
  | .vAxX1 => []
  | .vRight2 => [.vMid1, .vFar1]
  | .vMid1 => [.vMid2]
  | .vMid2 => [.vBud2]
  | .vBud2 => []
  | .vFar1 => [.vFar2]
  | .vFar2 => [.vBud3]
  | .vBud3 => []

/-- Induction function mapping the 3 buds back to the unique companion `vRoot`. -/
def hydraCompanion : HydraNode → Option HydraNode
  | .vBud1 => some .vRoot
  | .vBud2 => some .vRoot
  | .vBud3 => some .vRoot
  | _ => none

private def hydraNodeRank : HydraNode → ℕ
  | .vRoot => 5
  | .vLeft1 => 4
  | .vAx00 => 0
  | .vLeft2 => 3
  | .vAx10 => 0
  | .vLeft3 => 2
  | .vLeft4 => 1
  | .vBud1 => 0
  | .vRight1 => 4
  | .vAxX1 => 0
  | .vRight2 => 3
  | .vMid1 => 2
  | .vMid2 => 1
  | .vBud2 => 0
  | .vFar1 => 2
  | .vFar2 => 1
  | .vBud3 => 0

/-- Trace steps along each derivation edge of Figure 1, matching the 6 traces in
`main.tex:518-528`. -/
def hydraStepTrace (u v : HydraNode) (a b : HydraIAA) : Prop :=
  match u, v with
  | .vRoot, .vLeft1 => a = iaaN1x ∧ b = iaaN1x
  | .vRoot, .vRight1 =>
      (a = iaaN1x ∧ b = iaaN1x) ∨ (a = iaaN2y ∧ b = iaaN 2 (hVar .y'))
  | .vLeft1, .vLeft2 => a = iaaN1x ∧ b = iaaN 1 (hVar .x')
  | .vLeft2, .vAx10 => a = iaaN 1 (hVar .x') ∧ b = iaaN 1 hZero
  | .vLeft2, .vLeft3 =>
      (a = iaaN 1 (hVar .x') ∧ b = iaaN 1 (hSucc (hVar .z))) ∨
      (a = iaaN 1 (hVar .x') ∧ b = iaaN 4 (hVar .z))
  | .vLeft3, .vLeft4 =>
      (a = iaaN 1 (hSucc (hVar .z)) ∧ b = iaaN 1 (hSucc (hVar .z))) ∨
      (a = iaaN 4 (hVar .z) ∧ b = iaaN 4 (hVar .z))
  | .vLeft4, .vBud1 =>
      (a = iaaN 1 (hSucc (hVar .z)) ∧ b = iaaN1x) ∨
      (a = iaaN 4 (hVar .z) ∧ b = iaaN2y)
  | .vRight1, .vAxX1 =>
      (a = iaaN1x ∧ b = iaaN1x) ∨ (a = iaaN 2 (hVar .y') ∧ b = iaaN 2 hZero)
  | .vRight1, .vRight2 =>
      (a = iaaN1x ∧ b = iaaN1x) ∨
      (a = iaaN 2 (hVar .y') ∧ b = iaaN 5 (hSucc (hVar .u))) ∨
      (a = iaaN 2 (hVar .y') ∧ b = iaaN 2 (hVar .u))
  | .vRight2, .vMid1 =>
      (a = iaaN 5 (hSucc (hVar .u)) ∧ b = iaaN 5 (hSucc (hVar .u))) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN 2 (hVar .u))
  | .vMid1, .vMid2 =>
      (a = iaaN 5 (hSucc (hVar .u)) ∧ b = iaaN 5 (hSucc (hVar .u))) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN 2 (hVar .u))
  | .vMid2, .vBud2 =>
      (a = iaaN 5 (hSucc (hVar .u)) ∧ b = iaaN1x) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN2y)
  | .vRight2, .vFar1 =>
      (a = iaaN 5 (hSucc (hVar .u)) ∧ b = iaaN 5 (hSucc (hVar .u))) ∨
      (a = iaaN1x ∧ b = iaaN 1 (hVar .x')) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN 2 (hVar .u))
  | .vFar1, .vFar2 =>
      (a = iaaN 1 (hVar .x') ∧ b = iaaN 1 (hVar .x')) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN 2 (hVar .u))
  | .vFar2, .vBud3 =>
      (a = iaaN 1 (hVar .x') ∧ b = iaaN1x) ∨
      (a = iaaN 2 (hVar .u) ∧ b = iaaN2y)
  | _, _ => False

/-- Progress points along Figure 1 (`N L.Unf` successor steps, matching the underlined IAAs in
`main.tex:518-531`). -/
def hydraStepProg (u v : HydraNode) (a b : HydraIAA) : Prop :=
  match u, v with
  | .vRoot, .vRight1 => a = iaaN2y ∧ b = iaaN 2 (hVar .y')
  | .vLeft1, .vLeft2 => a = iaaN1x ∧ b = iaaN 1 (hVar .x')
  | .vLeft2, .vLeft3 => a = iaaN 1 (hVar .x') ∧ b = iaaN 4 (hVar .z)
  | .vRight1, .vRight2 => a = iaaN 2 (hVar .y') ∧ b = iaaN 2 (hVar .u)
  | .vRight2, .vFar1 => a = iaaN1x ∧ b = iaaN 1 (hVar .x')
  | _, _ => False

/-- Explicit list of `(a, b)` trace pairs per derivation edge of Figure 1, used to decide
`hydraStepTrace` without exposing internal proof definitions. -/
def hydraStepTracePairs (u v : HydraNode) : List (HydraIAA × HydraIAA) :=
  match u, v with
  | .vRoot, .vLeft1 => [(iaaN1x, iaaN1x)]
  | .vRoot, .vRight1 => [(iaaN1x, iaaN1x), (iaaN2y, iaaN 2 (hVar .y'))]
  | .vLeft1, .vLeft2 => [(iaaN1x, iaaN 1 (hVar .x'))]
  | .vLeft2, .vAx10 => [(iaaN 1 (hVar .x'), iaaN 1 hZero)]
  | .vLeft2, .vLeft3 =>
      [(iaaN 1 (hVar .x'), iaaN 1 (hSucc (hVar .z))),
       (iaaN 1 (hVar .x'), iaaN 4 (hVar .z))]
  | .vLeft3, .vLeft4 =>
      [(iaaN 1 (hSucc (hVar .z)), iaaN 1 (hSucc (hVar .z))),
       (iaaN 4 (hVar .z), iaaN 4 (hVar .z))]
  | .vLeft4, .vBud1 =>
      [(iaaN 1 (hSucc (hVar .z)), iaaN1x),
       (iaaN 4 (hVar .z), iaaN2y)]
  | .vRight1, .vAxX1 =>
      [(iaaN1x, iaaN1x), (iaaN 2 (hVar .y'), iaaN 2 hZero)]
  | .vRight1, .vRight2 =>
      [(iaaN1x, iaaN1x),
       (iaaN 2 (hVar .y'), iaaN 5 (hSucc (hVar .u))),
       (iaaN 2 (hVar .y'), iaaN 2 (hVar .u))]
  | .vRight2, .vMid1 =>
      [(iaaN 5 (hSucc (hVar .u)), iaaN 5 (hSucc (hVar .u))),
       (iaaN 2 (hVar .u), iaaN 2 (hVar .u))]
  | .vMid1, .vMid2 =>
      [(iaaN 5 (hSucc (hVar .u)), iaaN 5 (hSucc (hVar .u))),
       (iaaN 2 (hVar .u), iaaN 2 (hVar .u))]
  | .vMid2, .vBud2 =>
      [(iaaN 5 (hSucc (hVar .u)), iaaN1x),
       (iaaN 2 (hVar .u), iaaN2y)]
  | .vRight2, .vFar1 =>
      [(iaaN 5 (hSucc (hVar .u)), iaaN 5 (hSucc (hVar .u))),
       (iaaN1x, iaaN 1 (hVar .x')),
       (iaaN 2 (hVar .u), iaaN 2 (hVar .u))]
  | .vFar1, .vFar2 =>
      [(iaaN 1 (hVar .x'), iaaN 1 (hVar .x')),
       (iaaN 2 (hVar .u), iaaN 2 (hVar .u))]
  | .vFar2, .vBud3 =>
      [(iaaN 1 (hVar .x'), iaaN1x),
       (iaaN 2 (hVar .u), iaaN2y)]
  | _, _ => []

/-- Characterization of `hydraStepTrace` via the explicit pair list `hydraStepTracePairs`. -/
theorem mem_hydraStepTracePairs_iff (u v : HydraNode) (a b : HydraIAA) :
    (a, b) ∈ hydraStepTracePairs u v ↔ hydraStepTrace u v a b := by
  cases u <;> cases v <;> simp [hydraStepTracePairs, hydraStepTrace, Prod.mk.injEq]

instance instDecidableHydraStepTrace (u v : HydraNode) (a b : HydraIAA) :
    Decidable (hydraStepTrace u v a b) :=
  decidable_of_iff ((a, b) ∈ hydraStepTracePairs u v) (mem_hydraStepTracePairs_iff u v a b)

/-- Underlying `CyclicPreProof` of Figure 1 (`main.tex:276-317`). -/
def hydraCyclicPreProof : CyclicPreProof HydraNode HydraIAA where
  root := .vRoot
  children := hydraChildren
  companion := hydraCompanion
  root_not_bud := rfl
  bud_terminal := by
    intro b c h
    cases b <;> simp only [hydraCompanion, reduceCtorEq, Option.some.injEq] at h <;> rfl
  companion_not_bud := by
    intro b c h
    cases b <;> simp only [hydraCompanion, reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> rfl
  derivation_wf := by
    have hsub : Subrelation (fun v u : HydraNode ↦ v ∈ hydraChildren u)
        (InvImage (· < ·) hydraNodeRank) := by
      intro v u h
      cases u <;>
        simp only [hydraChildren, List.mem_cons, List.not_mem_nil, or_false] at h
      all_goals
        rcases h with rfl | rfl <;> change hydraNodeRank _ < hydraNodeRank _ <;> decide
    exact hsub.wf (InvImage.wf hydraNodeRank Nat.lt_wfRel.wf)
  iaas := fun v ↦ (hydraSequent v).lhs
  companion_iaas := by
    intro b c h
    cases b <;> simp only [hydraCompanion, reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> rfl
  stepTrace := hydraStepTrace
  stepProg := hydraStepProg
  stepProg_imp_stepTrace := by
    intro u v a b h
    cases u <;> cases v <;> simp only [hydraStepProg, hydraStepTrace] at h ⊢
    all_goals first | exact h | exact Or.inr h | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h)
  stepTrace_mem := by
    intro u v
    cases u <;> cases v <;>
      simp [hydraStepTrace, hydraSequent, or_imp, and_imp, forall_and]

/-- Characterization of `hydraCyclicPreProof.stepTrace` via `hydraStepTracePairs`. -/
theorem mem_hydraStepTracePairs_cyclic_iff (u v : HydraNode) (a b : HydraIAA) :
    (a, b) ∈ hydraStepTracePairs u v ↔ hydraCyclicPreProof.stepTrace u v a b :=
  mem_hydraStepTracePairs_iff u v a b

instance instDecidableHydraCyclicStepTrace (u v : HydraNode) (a b : HydraIAA) :
    Decidable (hydraCyclicPreProof.stepTrace u v a b) :=
  decidable_of_iff ((a, b) ∈ hydraStepTracePairs u v) (mem_hydraStepTracePairs_cyclic_iff u v a b)

/-- The complete $\mathrm{FOL}_{\mathrm{ID}}$ 2-Hydra cyclic pre-proof from Figure 1
(`main.tex:276-317`). -/
def hydraPreProof : FOLIDPreProof hydraSystem HydraNode where
  preProof := hydraCyclicPreProof
  sequent := hydraSequent
  iaas_eq := fun _ ↦ rfl
  companion_sequent := by
    intro b c h
    cases b <;> simp only [hydraCyclicPreProof, hydraCompanion, reduceCtorEq,
      Option.some.injEq] at h <;> subst h <;> rfl

/-- Characterization of `hydraPreProof.preProof.stepTrace` via `hydraStepTracePairs`. -/
theorem mem_hydraStepTracePairs_preProof_iff (u v : HydraNode) (a b : HydraIAA) :
    (a, b) ∈ hydraStepTracePairs u v ↔ hydraPreProof.preProof.stepTrace u v a b :=
  mem_hydraStepTracePairs_iff u v a b

instance instDecidableHydraPreProofStepTrace (u v : HydraNode) (a b : HydraIAA) :
    Decidable (hydraPreProof.preProof.stepTrace u v a b) :=
  decidable_of_iff ((a, b) ∈ hydraStepTracePairs u v) (mem_hydraStepTracePairs_preProof_iff u v a b)

/-- The 2-Hydra pre-proof is already normalized (`main.tex:447`). -/
theorem hydraPreProof_isNormalized : hydraPreProof.preProof.IsNormalized := by
  rw [hydraPreProof.preProof.isNormalized_iff]
  intro u v hv hr
  rw [hydraPreProof.preProof.isRoot_iff] at hr
  have hvRoot : v = .vRoot := by
    rcases hr with rfl | ⟨b, hb⟩
    · rfl
    · cases b <;>
        simp only [hydraPreProof, hydraCyclicPreProof, hydraCompanion, reduceCtorEq,
          Option.some.injEq] at hb <;> exact hb.symm
  subst hvRoot
  cases u <;> simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at hv

/-! ### Local Soundness of Every Inference Rule in Figure 1 -/

private theorem hydra_lUnf_helper {M : Type*} [HydraLang.Structure M]
    (u v0 v1 : HydraNode) (hv0 : v0 ∈ hydraPreProof.preProof.children u)
    (hv1 : v1 ∈ hydraPreProof.preProof.children u)
    (a₀ : HydraIAA) (ha₀ : a₀ ∈ (hydraSequent u).lhs)
    (xVar freshVar : HydraVar) (ha₀_eq : a₀.atom = atomN (hVar xVar))
    (hav_lhs : ∀ a ∈ (hydraSequent u).lhs, ∀ i, termAvoids freshVar (a.atom.args i))
    (hav_rhs : ∀ d ∈ (hydraSequent u).rhs, ∀ i, termAvoids freshVar (d.args i))
    (hv0_lhs : ∀ a ∈ (hydraSequent v0).lhs,
      ∃ a' ∈ (hydraSequent u).lhs, a.atom = a'.atom.subst (Function.update hVar xVar hZero))
    (hv0_rhs : ∀ d ∈ (hydraSequent v0).rhs,
      ∃ d' ∈ (hydraSequent u).rhs, d = d'.subst (Function.update hVar xVar hZero))
    (hv0_tr : ∀ a b, hydraStepTrace u v0 a b →
      b.atom = a.atom.subst (Function.update hVar xVar hZero))
    (hv0_pr : ∀ a b, ¬ hydraStepProg u v0 a b)
    (hv1_lhs : ∀ a ∈ (hydraSequent v1).lhs,
      (∃ a' ∈ (hydraSequent u).lhs,
        a.atom = a'.atom.subst (Function.update hVar xVar (hSucc (hVar freshVar)))) ∨
      a.atom = atomN (hVar freshVar))
    (hv1_rhs : ∀ d ∈ (hydraSequent v1).rhs,
      ∃ d' ∈ (hydraSequent u).rhs,
        d = d'.subst (Function.update hVar xVar (hSucc (hVar freshVar))))
    (hv1_tr : ∀ a b, hydraStepTrace u v1 a b →
      b.atom = a.atom.subst (Function.update hVar xVar (hSucc (hVar freshVar))) ∨
      (a = a₀ ∧ b.atom = atomN (hVar freshVar)))
    (hv1_pr : ∀ a b, hydraStepProg u v1 a b → a = a₀ ∧ b.atom = atomN (hVar freshVar)) :
    NodeLocallySound hydraSystem M hydraPreProof u := by
  refine nodeLocallySound_of_lUnf hydraPreProof u a₀ ha₀ ?_
  intro c hc ρ η _ hpred hmatch
  simp only [hydraSystem_clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Clause `n0`: `[] ⇒ N(0)`.
    have hρx : ρ xVar = mZero M := by
      have h0 := hmatch ⟨0, by rw [clauseN0_head, atomN_pred]; decide⟩
      rw [clauseN0_head_realize, realize_hZero] at h0
      generalize hAt : a₀.atom = at0 at ha₀_eq hpred h0
      subst ha₀_eq
      rw [atomN_args_zero, hVar_realize] at h0
      exact h0.symm
    have hupd : Function.update ρ xVar (mZero M) = ρ := by
      rw [← hρx, Function.update_eq_self]
    refine ⟨v0, hv0, Function.update hVar xVar hZero, hVar, ρ,
      fun a ha i ↦ by
        change ((a.atom.args i).subst (Function.update hVar xVar hZero)).realize ρ = _
        rw [realize_subst_update_hZero, hupd],
      fun d hd i ↦ by
        change ((d.args i).subst (Function.update hVar xVar hZero)).realize ρ = _
        rw [realize_subst_update_hZero, hupd],
      by simp [clauseN0_body],
      fun a ha ↦ Or.inl (hv0_lhs a ha), hv0_rhs,
      fun a b hab ↦ Or.inl (hv0_tr a b hab),
      fun a b hab ↦ False.elim (hv0_pr a b hab)⟩
  · -- Clause `n1`: `[N(x)] ⇒ N(s(x))`.
    have hρx : ρ xVar = mSucc M (η .x) := by
      have h0 := hmatch ⟨0, by rw [clauseN1_head, atomN_pred]; decide⟩
      rw [clauseN1_head_realize, realize_hSucc, hVar_realize] at h0
      generalize hAt : a₀.atom = at0 at ha₀_eq hpred h0
      subst ha₀_eq
      rw [atomN_args_zero, hVar_realize] at h0
      exact h0.symm
    have hupd : Function.update ρ xVar (mSucc M (η .x)) = ρ := by
      rw [← hρx, Function.update_eq_self]
    let σSeq := Function.update hVar xVar (hSucc (hVar freshVar))
    let σCls := Function.update hVar .x (hVar freshVar)
    let ρ' := Function.update ρ freshVar (η .x)
    refine ⟨v1, hv1, σSeq, σCls, ρ',
      fun a ha i ↦ by
        change ((a.atom.args i).subst σSeq).realize ρ' = _
        rw [realize_subst_update_hSucc _ _ _ _ _ (hav_lhs a ha i), hupd],
      fun d hd i ↦ by
        change ((d.args i).subst σSeq).realize ρ' = _
        rw [realize_subst_update_hSucc _ _ _ _ _ (hav_rhs d hd i), hupd],
      fun b hb i ↦ by
        simp only [clauseN1_body, List.mem_singleton] at hb
        subst hb
        let j : Fin (hydraArity (atomN (hVar .x)).pred) := i
        change (((atomN (hVar .x)).args j).subst σCls).realize ρ' =
          ((atomN (hVar .x)).args j).realize η
        rw [atomN_args_zero, hVar_subst, hVar_realize]
        simp [σCls, ρ', hVar_realize],
      fun a ha ↦ by
        rcases hv1_lhs a ha with h1 | h2
        · exact Or.inl h1
        · refine Or.inr ⟨atomN (hVar .x), by simp [clauseN1_body], ?_⟩
          rw [h2, atomN_subst]; simp [σCls, hVar_subst],
      hv1_rhs,
      fun a b hab ↦ by
        rcases hv1_tr a b hab with h1 | ⟨h2, h3⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h2, atomN (hVar .x), by simp [clauseN1_body], ?_⟩
          rw [h3, atomN_subst]; simp [σCls, hVar_subst],
      fun a b hab ↦ by
        obtain ⟨h1, h2⟩ := hv1_pr a b hab
        refine ⟨h1, atomN (hVar .x), by simp [clauseN1_body], ?_⟩
        rw [h2, atomN_subst]; simp [σCls, hVar_subst]⟩
  all_goals
    rw [ha₀_eq] at hpred
    cases hpred

/-- Local soundness of every non-bud node of Figure 1 in **every** `HydraLang`-structure `M`
(`main.tex:276-317`, `main.tex:421-438`). -/
theorem hydraPreProof_locallySound (M : Type*) [HydraLang.Structure M] :
    hydraPreProof.IsLocallySound M := by
  rw [FOLIDPreProof.isLocallySound_iff]
  intro u hnb
  cases u with
  | vBud1 => cases hnb
  | vBud2 => cases hnb
  | vBud3 => cases hnb
  | vRoot =>
    refine hydra_lUnf_helper .vRoot .vLeft1 .vRight1
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) iaaN2y
      (by simp [hydraSequent]) .y .y' rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha i
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> fin_cases i <;>
        exact termAvoids_hVar _ _ (by decide)
    · intro d hd i
      simp only [hydraSequent, List.mem_singleton] at hd
      subst hd; fin_cases i <;> exact termAvoids_hVar _ _ (by decide)
    · intro a ha
      simp only [hydraSequent, List.mem_singleton] at ha; subst ha
      exact ⟨iaaN1x, by simp [hydraSequent], by
        simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]⟩
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hVar .y), by simp [hydraSequent], by
        simp [atomP_subst, hVar_subst]⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩
      simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]
    · intro _ _ h; exact h
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨iaaN1x, by simp [hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]⟩
      · exact Or.inr rfl
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hVar .y), by simp [hydraSequent], by
        simp [atomP_subst, hVar_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst])
      · exact Or.inr ⟨rfl, rfl⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vLeft1 =>
    refine hydra_lUnf_helper .vLeft1 .vAx00 .vLeft2
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) iaaN1x
      (by simp [hydraSequent]) .x .x' rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha i
      simp only [hydraSequent, List.mem_singleton] at ha; subst ha; fin_cases i
      exact termAvoids_hVar _ _ (by decide)
    · intro d hd i
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd; fin_cases i
      · exact termAvoids_hVar _ _ (by decide)
      · exact termAvoids_hZero .x'
    · intro a ha; simp [hydraSequent] at ha
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) hZero, by simp [hydraSequent], by
        simp [atomP_subst, hVar_subst, hZero_subst]⟩
    · intro _ _ h; exact False.elim h
    · intro _ _ h; exact h
    · intro a ha
      simp only [hydraSequent, List.mem_singleton] at ha; subst ha; exact Or.inr rfl
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) hZero, by simp [hydraSequent], by
        simp [atomP_subst, hVar_subst, hZero_subst]⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vAx00 =>
    refine nodeLocallySound_of_rUnf_axiom hydraPreProof .vAx00 clauseP0
      (by simp [hydraSystem_clauses]) rfl hVar ?_
    simp [hydraPreProof, hydraSequent, clauseP0_head, atomP_subst, hZero_subst]
  | vLeft2 =>
    refine hydra_lUnf_helper .vLeft2 .vAx10 .vLeft3
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) (iaaN 1 (hVar .x'))
      (by simp [hydraSequent]) .x' .z rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha i
      simp only [hydraSequent, List.mem_singleton] at ha; subst ha; fin_cases i
      exact termAvoids_hVar _ _ (by decide)
    · intro d hd i
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd; fin_cases i
      · exact termAvoids_hSucc .z (hVar .x') (termAvoids_hVar _ _ (by decide))
      · exact termAvoids_hZero .z
    · intro a ha
      simp only [hydraSequent, List.mem_singleton] at ha; subst ha
      exact ⟨iaaN 1 (hVar .x'), by simp [hydraSequent], by
        simp [iaaN_atom, atomN_subst, hVar_subst]⟩
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hSucc (hVar .x')) hZero, by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst, hZero_subst]⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩
      simp [iaaN_atom, atomN_subst, hVar_subst]
    · intro _ _ h; exact h
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨iaaN 1 (hVar .x'), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hVar_subst]⟩
      · exact Or.inr rfl
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hSucc (hVar .x')) hZero, by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst, hZero_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [iaaN_atom, atomN_subst, hVar_subst])
      · exact Or.inr ⟨rfl, rfl⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vAx10 =>
    refine nodeLocallySound_of_rUnf_axiom hydraPreProof .vAx10 clauseP1
      (by simp [hydraSystem_clauses]) rfl hVar ?_
    simp [hydraPreProof, hydraSequent, clauseP1_head, atomP_subst, hSucc_subst, hZero_subst]
  | vLeft3 =>
    let θ : HydraVar → HydraLang.Term HydraVar := Function.update hVar .x (hVar .z)
    refine nodeLocallySound_of_rUnf_unary hydraPreProof .vLeft3 .vLeft4
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      clauseP5 (by simp [hydraSystem_clauses]) (atomP (hSucc (hVar .x)) (hVar .x))
      rfl θ ?_ ?_ ?_ ?_ ?_
    · simp [hydraPreProof, hydraSequent, clauseP5_head, atomP_subst, hSucc_subst, hZero_subst,
        hVar_subst, θ]
    · intro a ha; exact ⟨a, ha, rfl⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd; subst hd
      exact Or.inl (by simp [atomP_subst, hSucc_subst, hVar_subst, θ])
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro _ _ h; exact h
  | vLeft4 =>
    let θ : HydraVar → HydraLang.Term HydraVar :=
      Function.update (Function.update hVar .x (hSucc (hVar .z))) .y (hVar .z)
    refine nodeLocallySound_of_subst hydraPreProof .vLeft4 .vBud1
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) θ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [hydraPreProof, hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN 1 (hSucc (hVar .z)), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
      · exact ⟨iaaN 4 (hVar .z), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd ⊢; subst hd
      simp [atomP_subst, hVar_subst, θ]
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [iaaN1x, iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]
    · intro _ _ h; exact h
  | vRight1 =>
    refine hydra_lUnf_helper .vRight1 .vAxX1 .vRight2
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) (iaaN 2 (hVar .y'))
      (by simp [hydraSequent]) .y' .u rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha i
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> fin_cases i <;>
        exact termAvoids_hVar _ _ (by decide)
    · intro d hd i
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd; fin_cases i
      · exact termAvoids_hVar _ _ (by decide)
      · exact termAvoids_hSucc .u (hVar .y') (termAvoids_hVar _ _ (by decide))
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN1x, by simp [hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]⟩
      · exact ⟨iaaN 2 (hVar .y'), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hVar_subst]⟩
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hSucc (hVar .y')), by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]
    · intro _ _ h; exact h
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl ⟨iaaN 2 (hVar .y'), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hVar_subst]⟩
      · exact Or.inl ⟨iaaN1x, by simp [hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst]⟩
      · exact Or.inr rfl
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hSucc (hVar .y')), by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst])
      · exact Or.inl (by simp [iaaN_atom, atomN_subst, hVar_subst])
      · exact Or.inr ⟨rfl, rfl⟩
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vAxX1 =>
    refine nodeLocallySound_of_rUnf_axiom hydraPreProof .vAxX1 clauseP2
      (by simp [hydraSystem_clauses]) rfl hVar ?_
    simp [hydraPreProof, hydraSequent, clauseP2_head, atomP_subst, hSucc_subst, hZero_subst,
      hVar_subst]
  | vRight2 =>
    refine hydra_lUnf_helper .vRight2 .vMid1 .vFar1
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) iaaN1x
      (by simp [hydraSequent]) .x .x' rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha i
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> fin_cases i
      · exact termAvoids_hSucc .x' (hVar .u) (termAvoids_hVar _ _ (by decide))
      · exact termAvoids_hVar _ _ (by decide)
      · exact termAvoids_hVar _ _ (by decide)
    · intro d hd i
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd; fin_cases i
      · exact termAvoids_hVar _ _ (by decide)
      · exact termAvoids_hSucc .x' _
          (termAvoids_hSucc .x' (hVar .u) (termAvoids_hVar _ _ (by decide)))
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN 5 (hSucc (hVar .u)), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hSucc_subst, hVar_subst]⟩
      · exact ⟨iaaN 2 (hVar .u), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hVar_subst]⟩
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hSucc (hSucc (hVar .u))), by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [iaaN_atom, atomN_subst, hSucc_subst, hVar_subst]
    · intro _ _ h; exact h
    · intro a ha
      simp only [hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl ⟨iaaN 5 (hSucc (hVar .u)), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hSucc_subst, hVar_subst]⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨iaaN 2 (hVar .u), by simp [hydraSequent], by
          simp [iaaN_atom, atomN_subst, hVar_subst]⟩
    · intro d hd
      simp only [hydraSequent, List.mem_singleton] at hd; subst hd
      exact ⟨atomP (hVar .x) (hSucc (hSucc (hVar .u))), by simp [hydraSequent], by
        simp [atomP_subst, hSucc_subst, hVar_subst]⟩
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [iaaN_atom, atomN_subst, hSucc_subst, hVar_subst])
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by simp [iaaN_atom, atomN_subst, hVar_subst])
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | vMid1 =>
    let θ : HydraVar → HydraLang.Term HydraVar := Function.update hVar .y (hVar .u)
    refine nodeLocallySound_of_rUnf_unary hydraPreProof .vMid1 .vMid2
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      clauseP4 (by simp [hydraSystem_clauses]) (atomP (hSucc (hVar .y)) (hVar .y))
      rfl θ ?_ ?_ ?_ ?_ ?_
    · simp [hydraPreProof, hydraSequent, clauseP4_head, atomP_subst, hSucc_subst, hZero_subst,
        hVar_subst, θ]
    · intro a ha; exact ⟨a, ha, rfl⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd; subst hd
      exact Or.inl (by simp [atomP_subst, hSucc_subst, hVar_subst, θ])
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro _ _ h; exact h
  | vMid2 =>
    let θ : HydraVar → HydraLang.Term HydraVar :=
      Function.update (Function.update hVar .x (hSucc (hVar .u))) .y (hVar .u)
    refine nodeLocallySound_of_subst hydraPreProof .vMid2 .vBud2
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) θ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [hydraPreProof, hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN 5 (hSucc (hVar .u)), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
      · exact ⟨iaaN 2 (hVar .u), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd ⊢; subst hd
      simp [atomP_subst, hVar_subst, θ]
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [iaaN1x, iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]
    · intro _ _ h; exact h
  | vFar1 =>
    let θ : HydraVar → HydraLang.Term HydraVar :=
      Function.update (Function.update hVar .x (hVar .x')) .y (hVar .u)
    refine nodeLocallySound_of_rUnf_unary hydraPreProof .vFar1 .vFar2
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren])
      clauseP3 (by simp [hydraSystem_clauses]) (atomP (hVar .x) (hVar .y))
      rfl θ ?_ ?_ ?_ ?_ ?_
    · simp [hydraPreProof, hydraSequent, clauseP3_head, atomP_subst, hSucc_subst, hVar_subst, θ]
    · intro a ha
      simp only [hydraPreProof, hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN 1 (hVar .x'), by simp [hydraPreProof, hydraSequent], rfl⟩
      · exact ⟨iaaN 2 (hVar .u), by simp [hydraPreProof, hydraSequent], rfl⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd; subst hd
      exact Or.inl (by simp [atomP_subst, hVar_subst, θ])
    · intro a b hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro _ _ h; exact h
  | vFar2 =>
    let θ : HydraVar → HydraLang.Term HydraVar :=
      Function.update (Function.update hVar .x (hVar .x')) .y (hVar .u)
    refine nodeLocallySound_of_subst hydraPreProof .vFar2 .vBud3
      (by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren]) θ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [hydraPreProof, hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨iaaN 1 (hVar .x'), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN1x, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
      · exact ⟨iaaN 2 (hVar .u), by simp [hydraPreProof, hydraSequent], by
          simp [iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]⟩
    · intro d hd
      simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hd ⊢; subst hd
      simp [atomP_subst, hVar_subst, θ]
    · intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [iaaN1x, iaaN2y, iaaN_atom, atomN_subst, hVar_subst, θ]
    · intro _ _ h; exact h

/-! ### The 3 `rb`-Paths, 6 Progressing Traces, `GenOrd`, and E-Cyclist Validation -/

/-- `rb`-path 1 (`0` to `13` in `main.tex:526-527`):
`vRoot → vLeft1 → vLeft2 → vLeft3 → vLeft4 → vBud1`. -/
def hydraRB1 : RBPath hydraPreProof.preProof where
  start := .vRoot
  start_root := (hydraPreProof.preProof.isRoot_iff .vRoot).mpr (Or.inl rfl)
  tail := [.vLeft1, .vLeft2, .vLeft3, .vLeft4, .vBud1]
  tail_ne_nil := List.cons_ne_nil _ _
  isChain := by
    repeat
      rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff]
      refine ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren], ?_⟩
    exact hydraPreProof.preProof.isDerivChain_singleton _
  target := .vRoot
  bud_comp := rfl

/-- `rb`-path 2 (`0` to `21` in `main.tex:522-524`):
`vRoot → vRight1 → vRight2 → vMid1 → vMid2 → vBud2`. -/
def hydraRB2 : RBPath hydraPreProof.preProof where
  start := .vRoot
  start_root := (hydraPreProof.preProof.isRoot_iff .vRoot).mpr (Or.inl rfl)
  tail := [.vRight1, .vRight2, .vMid1, .vMid2, .vBud2]
  tail_ne_nil := List.cons_ne_nil _ _
  isChain := by
    repeat
      rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff]
      refine ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren], ?_⟩
    exact hydraPreProof.preProof.isDerivChain_singleton _
  target := .vRoot
  bud_comp := rfl

/-- `rb`-path 3 (`0` to `28`/`27` in `main.tex:519-521`):
`vRoot → vRight1 → vRight2 → vFar1 → vFar2 → vBud3`. -/
def hydraRB3 : RBPath hydraPreProof.preProof where
  start := .vRoot
  start_root := (hydraPreProof.preProof.isRoot_iff .vRoot).mpr (Or.inl rfl)
  tail := [.vRight1, .vRight2, .vFar1, .vFar2, .vBud3]
  tail_ne_nil := List.cons_ne_nil _ _
  isChain := by
    repeat
      rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff]
      refine ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraChildren], ?_⟩
    exact hydraPreProof.preProof.isDerivChain_singleton _
  target := .vRoot
  bud_comp := rfl

/-- Figure 1 has **exactly 3 `rb`-paths** (`main.tex:448`). -/
theorem hydraPreProof_rbPaths_classification (p : RBPath hydraPreProof.preProof) :
    p = hydraRB1 ∨ p = hydraRB2 ∨ p = hydraRB3 := by
  have hs : p.start = .vRoot := by
    rcases (hydraPreProof.preProof.isRoot_iff p.start).mp p.start_root with h | ⟨b, hb⟩
    · exact h
    · cases b <;>
        simp only [hydraPreProof, hydraCyclicPreProof, hydraCompanion, reduceCtorEq,
          Option.some.injEq] at hb <;> exact hb.symm
  have haux : ∀ (t : List HydraNode) (htn : t ≠ []),
      hydraPreProof.preProof.IsDerivChain (.vRoot :: t) →
      (∃ c, hydraPreProof.preProof.companion (t.getLast htn) = some c) →
      t = [.vLeft1, .vLeft2, .vLeft3, .vLeft4, .vBud1] ∨
      t = [.vRight1, .vRight2, .vMid1, .vMid2, .vBud2] ∨
      t = [.vRight1, .vRight2, .vFar1, .vFar2, .vBud3] := by
    intro t htn hch hbud
    rcases t with _ | ⟨v1, t1⟩
    · exact False.elim (htn rfl)
    rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch
    have hv1 : v1 = .vLeft1 ∨ v1 = .vRight1 := by
      simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch.1
    rcases hv1 with rfl | rfl
    · -- `vLeft1` branch
      rcases t1 with _ | ⟨v2, t2⟩
      · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
      have hch2 := hch.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch2
      have hv2 : v2 = .vAx00 ∨ v2 = .vLeft2 := by
        simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch2.1
      rcases hv2 with rfl | rfl
      · rcases t2 with _ | ⟨v3, _⟩
        · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
        · have h3 := hch2.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h3
          simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h3
      · rcases t2 with _ | ⟨v3, t3⟩
        · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
        have hch3 := hch2.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch3
        have hv3 : v3 = .vAx10 ∨ v3 = .vLeft3 := by
          simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch3.1
        rcases hv3 with rfl | rfl
        · rcases t3 with _ | ⟨v4, _⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          · have h4 := hch3.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h4
            simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h4
        · rcases t3 with _ | ⟨v4, t4⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch4 := hch3.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch4
          have hv4 : v4 = .vLeft4 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch4.1
          subst hv4
          rcases t4 with _ | ⟨v5, t5⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch5 := hch4.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch5
          have hv5 : v5 = .vBud1 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch5.1
          subst hv5
          rcases t5 with _ | ⟨v6, _⟩
          · exact Or.inl rfl
          · have h6 := hch5.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h6
            simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h6
    · -- `vRight1` branch
      rcases t1 with _ | ⟨v2, t2⟩
      · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
      have hch2 := hch.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch2
      have hv2 : v2 = .vAxX1 ∨ v2 = .vRight2 := by
        simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch2.1
      rcases hv2 with rfl | rfl
      · rcases t2 with _ | ⟨v3, _⟩
        · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
        · have h3 := hch2.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h3
          simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h3
      · rcases t2 with _ | ⟨v3, t3⟩
        · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
        have hch3 := hch2.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch3
        have hv3 : v3 = .vMid1 ∨ v3 = .vFar1 := by
          simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch3.1
        rcases hv3 with rfl | rfl
        · rcases t3 with _ | ⟨v4, t4⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch4 := hch3.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch4
          have hv4 : v4 = .vMid2 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch4.1
          subst hv4
          rcases t4 with _ | ⟨v5, t5⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch5 := hch4.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch5
          have hv5 : v5 = .vBud2 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch5.1
          subst hv5
          rcases t5 with _ | ⟨v6, _⟩
          · exact Or.inr (Or.inl rfl)
          · have h6 := hch5.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h6
            simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h6
        · rcases t3 with _ | ⟨v4, t4⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch4 := hch3.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch4
          have hv4 : v4 = .vFar2 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch4.1
          subst hv4
          rcases t4 with _ | ⟨v5, t5⟩
          · simp [hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbud
          have hch5 := hch4.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at hch5
          have hv5 : v5 = .vBud3 := by
            simpa [hydraPreProof, hydraCyclicPreProof, hydraChildren] using hch5.1
          subst hv5
          rcases t5 with _ | ⟨v6, _⟩
          · exact Or.inr (Or.inr rfl)
          · have h6 := hch5.2; rw [hydraPreProof.preProof.isDerivChain_cons_cons_iff] at h6
            simp [hydraPreProof, hydraCyclicPreProof, hydraChildren] at h6
  have ht := haux p.tail p.tail_ne_nil (hs ▸ p.isChain) ⟨p.target, p.bud_comp⟩
  have htgt : p.target = .vRoot := by
    have hbc := p.bud_comp
    rcases ht with h1 | h2 | h3
    · simp [h1, hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbc; exact hbc.symm
    · simp [h2, hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbc; exact hbc.symm
    · simp [h3, hydraPreProof, hydraCyclicPreProof, hydraCompanion] at hbc; exact hbc.symm
  rcases ht with h1 | h2 | h3
  · left; ext <;> simp [hs, h1, htgt, hydraRB1]
  · right; left; ext <;> simp [hs, h2, htgt, hydraRB2]
  · right; right; ext <;> simp [hs, h3, htgt, hydraRB3]

/-- All 3 `rb`-paths belong to the single non-singleton SCC of Figure 1 (`main.tex:448`). -/
theorem hydraRB_inNonSingletonSCC :
    hydraRB1.InNonSingletonSCC ∧ hydraRB2.InNonSingletonSCC ∧ hydraRB3.InNonSingletonSCC := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hydraRB1.inNonSingletonSCC_iff_sc_target]; exact StronglyConnected.refl _
  · rw [hydraRB2.inNonSingletonSCC_iff_sc_target]; exact StronglyConnected.refl _
  · rw [hydraRB3.inNonSingletonSCC_iff_sc_target]; exact StronglyConnected.refl _

/-- Verification of all **6 progressing traces** across the 3 `rb`-paths (`main.tex:518-531`):
* `hydraRB1`: `N_1(x) ⇝ N_1(x)` and `N_1(x) ⇝ N_2(y)` (`main.tex:526-527`),
* `hydraRB2`: `N_2(y) ⇝ N_1(x)` and `N_2(y) ⇝ N_2(y)` (`main.tex:522-524`),
* `hydraRB3`: `N_1(x) ⇝ N_1(x)` and `N_2(y) ⇝ N_2(y)` (`main.tex:519-521`). -/
theorem hydraPreProof_all_six_traces_prog :
    hydraRB1.HasProgTrace iaaN1x iaaN1x ∧
    hydraRB1.HasProgTrace iaaN1x iaaN2y ∧
    hydraRB2.HasProgTrace iaaN2y iaaN1x ∧
    hydraRB2.HasProgTrace iaaN2y iaaN2y ∧
    hydraRB3.HasProgTrace iaaN1x iaaN1x ∧
    hydraRB3.HasProgTrace iaaN2y iaaN2y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Path 1, trace 1: `N_1(x) → N_1(x) →_p N_1(x') → N_1(s z) → N_1(s z) → N_1(x)`.
    rw [hydraRB1.hasProgTrace_iff]
    dsimp only [hydraRB1]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inr ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hVar .x'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hSucc (hVar .z)), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hSucc (hVar .z)), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inl ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩
  · -- Path 1, trace 2: `N_1(x) → N_1(x) →_p N_1(x') →_p N_4(z) → N_4(z) → N_2(y)`.
    rw [hydraRB1.hasProgTrace_iff]
    dsimp only [hydraRB1]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inr ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hVar .x'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 4 (hVar .z), Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 4 (hVar .z), Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN2y, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩
  · -- Path 2, trace 1: `N_2(y) →_p N_2(y') → N_5(s u) → N_5(s u) → N_5(s u) → N_1(x)`.
    rw [hydraRB2.hasProgTrace_iff]
    dsimp only [hydraRB2]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .y'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 5 (hSucc (hVar .u)), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 5 (hSucc (hVar .u)), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 5 (hSucc (hVar .u)), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inl ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩
  · -- Path 2, trace 2: `N_2(y) →_p N_2(y') →_p N_2(u) → N_2(u) → N_2(u) → N_2(y)`.
    rw [hydraRB2.hasProgTrace_iff]
    dsimp only [hydraRB2]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .y'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN2y, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩
  · -- Path 3, trace 1: `N_1(x) → N_1(x) → N_1(x) →_p N_1(x') → N_1(x') → N_1(x)`.
    rw [hydraRB3.hasProgTrace_iff]
    dsimp only [hydraRB3]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hVar .x'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 1 (hVar .x'), Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN1x, Or.inl ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩
  · -- Path 3, trace 2: `N_2(y) →_p N_2(y') →_p N_2(u) → N_2(u) → N_2(u) → N_2(y)`.
    rw [hydraRB3.hasProgTrace_iff]
    dsimp only [hydraRB3]
    rw [hydraPreProof.preProof.hasChainProgTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .y'), Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN 2 (hVar .u), Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hydraPreProof.preProof.hasChainTrace_cons_cons_iff]
    refine ⟨iaaN2y, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact (hydraPreProof.preProof.hasChainTrace_singleton_iff ..).mpr
      ⟨by simp [hydraPreProof, hydraCyclicPreProof, hydraSequent], rfl⟩

/-- **Algorithm 1 (`GenOrd`) on 2-Hydra** (`main.tex:501-503`):
`genOrd` attaches to the root `vRoot` the exact multiset `{N_1(x), N_2(y)}`. -/
theorem hydraPreProof_genOrd_root :
    hydraPreProof.preProof.genOrd hydraNodeList .vRoot = {iaaN1x, iaaN2y} := by
  have hnd := hydraPreProof.preProof.genOrd_nodup hydraNodeList .vRoot
  have hne : iaaN1x ≠ iaaN2y := by
    intro h
    have := congrArg IndexedAtom.idx h
    simp [iaaN1x, iaaN2y, iaaN_idx] at this
  have hnd2 : ({iaaN1x, iaaN2y} : Multiset HydraIAA).Nodup := by
    simpa [Multiset.nodup_cons] using hne
  apply (Multiset.Nodup.ext hnd hnd2).mpr
  intro a
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  constructor
  · intro ha
    have hia := hydraPreProof.preProof.genOrd_subset_iaas mem_hydraNodeList .vRoot a ha
    simpa [hydraPreProof, hydraCyclicPreProof, hydraSequent] using hia
  · intro ha
    rw [hydraPreProof.preProof.mem_genOrd_iff mem_hydraNodeList .vRoot a]
    obtain ⟨h11, _, h21, _, _, _⟩ := hydraPreProof_all_six_traces_prog
    obtain ⟨hscc1, hscc2, _⟩ := hydraRB_inNonSingletonSCC
    rcases ha with rfl | rfl
    · exact ⟨hydraRB1, hscc1, Or.inl ⟨rfl, iaaN1x, h11.to_hasTrace⟩⟩
    · exact ⟨hydraRB2, hscc2, Or.inl ⟨rfl, iaaN1x, h21.to_hasTrace⟩⟩

/-- **E-Cyclist Validation of All 3 `rb`-Paths of 2-Hydra** (`main.tex:530-533`):
Every `rb`-path of Figure 1 is strictly valid (`RBPath.IsValidStrict`) under the root measure
produced by Algorithm 1 (`GenOrd`). -/
theorem hydraPreProof_valid_genOrd (p : RBPath hydraPreProof.preProof) :
    p.IsValidStrict (hydraPreProof.preProof.genOrd hydraNodeList) := by
  obtain ⟨h11, h12, h21, h22, h31, h32⟩ := hydraPreProof_all_six_traces_prog
  rcases hydraPreProof_rbPaths_classification p with rfl | rfl | rfl
  · rw [hydraRB1.isValidStrict_iff]
    change TraceMultisetLT hydraRB1.HasNonProgTrace hydraRB1.HasProgTrace
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
    rw [hydraPreProof_genOrd_root]
    refine TraceMultisetLT.of_all_prog (by simp) fun y hy ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨iaaN1x, by simp, h11⟩
    · exact ⟨iaaN1x, by simp, h12⟩
  · rw [hydraRB2.isValidStrict_iff]
    change TraceMultisetLT hydraRB2.HasNonProgTrace hydraRB2.HasProgTrace
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
    rw [hydraPreProof_genOrd_root]
    refine TraceMultisetLT.of_all_prog (by simp) fun y hy ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨iaaN2y, by simp, h21⟩
    · exact ⟨iaaN2y, by simp, h22⟩
  · rw [hydraRB3.isValidStrict_iff]
    change TraceMultisetLT hydraRB3.HasNonProgTrace hydraRB3.HasProgTrace
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
      (hydraPreProof.preProof.genOrd hydraNodeList .vRoot)
    rw [hydraPreProof_genOrd_root]
    refine TraceMultisetLT.of_all_prog (by simp) fun y hy ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨iaaN1x, by simp, h31⟩
    · exact ⟨iaaN2y, by simp, h32⟩

/-- **2-Hydra Global Trace Condition** (`main.tex:531-533`):
Figure 1 satisfies the Brotherston–Simpson global trace condition (is a cyclic proof), proved
via E-Cyclist's `genOrd_sound`. -/
theorem hydraPreProof_globalTraceCondition :
    hydraPreProof.preProof.SatisfiesGlobalTraceCondition :=
  hydraPreProof.preProof.genOrd_sound hydraNodeList
    (fun p _ ↦ (hydraPreProof_valid_genOrd p).to_isValid)

/-- **Semantic Validity of 2-Hydra in Every First-Order Structure** (`main.tex:531-533`):
In every `HydraLang`-structure `M`, the root sequent `N(x), N(y) ⊢ p(x, y)` of Figure 1 is
valid, proved end-to-end via `folid_ecyclist_sound`. -/
theorem hydraPreProof_sequentValid (M : Type*) [HydraLang.Structure M] :
    SequentValid hydraSystem M (hydraPreProof.sequent .vRoot) :=
  (folid_ecyclist_sound hydraPreProof (hydraPreProof_locallySound M)
    (hydraPreProof.preProof.genOrd hydraNodeList)
    (fun p _ ↦ (hydraPreProof_valid_genOrd p).to_isValid)).2

private theorem holds_cast {q : HydraPred} {args₁ args₂ : Fin (hydraArity q) → ℕ}
    (hh : Holds hydraSystem ℕ q args₁) (heq : ∀ i, args₁ i = args₂ i) :
    Holds hydraSystem ℕ q args₂ := by
  rwa [show args₁ = args₂ from funext heq] at hh

/-- **Termination of the 2-Hydra Battle (`N(x), N(y) ⊢ p(x, y)` in `ℕ`)**
(`main.tex:255`, `main.tex:342-368`, `main.tex:531-533`):
For all initial neck lengths `x y : ℕ`, `Hydra2 x y` holds, deduced directly from the E-Cyclist
validation of Figure 1. -/
theorem hydra2_always_wins (x y : ℕ) : Hydra2 x y := by
  have hval := (sequentValid_iff ..).mp (hydraPreProof_sequentValid ℕ)
  let ρ : HydraVar → ℕ := fun v ↦ match v with | .x => x | .y => y | _ => 0
  have hlhs : ∀ a ∈ (hydraPreProof.sequent .vRoot).lhs, HoldsAtom hydraSystem ℕ ρ a.atom := by
    intro a ha
    simp only [hydraPreProof, hydraSequent, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [holdsAtom_iff]
      exact holds_cast (holds_N_nat x) (fun i ↦ by fin_cases i; rfl)
    · rw [holdsAtom_iff]
      exact holds_cast (holds_N_nat y) (fun i ↦ by fin_cases i; rfl)
  obtain ⟨c, hc, hchold⟩ := hval ρ hlhs
  simp only [hydraPreProof, hydraSequent, List.mem_singleton] at hc
  subst hc
  rw [holdsAtom_iff] at hchold
  exact (holds_p_iff_hydra2 x y).mp (holds_cast hchold (fun i ↦ by fin_cases i <;> rfl))

/-- **Hercules Always Wins the 2-Hydra Battle** (`main.tex:342-368`):
From any initial neck lengths `(x, y)`, Hercules reaches a winning position in finitely many
cuts. -/
theorem hercules_always_wins_2hydra (x y : ℕ) :
    ∃ s', Relation.ReflTransGen HydraCutStep (x, y) s' ∧ HydraWinPos s' :=
  (hydra2_iff_hercules_wins x y).mp (hydra2_always_wins x y)

/-- Unconditional joint non-vacuity witness for the end-to-end E-Cyclist
$\mathrm{FOL}_{\mathrm{ID}}$ soundness theorems (`folid_ecyclist_sound`,
`globalTraceCondition_of_valid_scc_rbPaths`, and `genOrd_sound`) instantiated on the 17-node
2-Hydra cyclic pre-proof over `ℕ`. -/
theorem ecyclist_soundness_nonvacuity :
    hydraPreProof.preProof.IsNormalized ∧
    hydraPreProof.IsLocallySound ℕ ∧
    (∀ p : RBPath hydraPreProof.preProof,
      p.InNonSingletonSCC → p.IsValidStrict (hydraPreProof.preProof.genOrd hydraNodeList)) ∧
    hydraPreProof.preProof.SatisfiesGlobalTraceCondition ∧
    SequentValid hydraSystem ℕ (hydraPreProof.sequent .vRoot) :=
  ⟨hydraPreProof_isNormalized, hydraPreProof_locallySound ℕ,
    fun p _ ↦ hydraPreProof_valid_genOrd p,
    hydraPreProof_globalTraceCondition, hydraPreProof_sequentValid ℕ⟩

end Papers.arxiv_2109_03235
