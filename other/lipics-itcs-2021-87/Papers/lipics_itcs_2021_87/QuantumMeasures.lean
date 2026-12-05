module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_87.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Quantum Query Complexity on `S_n`

This file proves the polynomial method lower bounds and deterministic decision tree simulation
upper bounds for quantum query algorithms on `S_n = Equiv.Perm (Fin n)`:

* `acceptProb_mem_permLowDegree`: the acceptance probability of a `T`-query quantum algorithm
  lies in `permLowDegree ℝ n (2 * T)`;
* `permApproxDegree_le_two_mul_permQuantumQueryComplexity`: `adeg_ε(f) ≤ 2 Q_ε(f)`;
* `permDegree_le_two_mul_permQuantumQueryComplexity_zero`: `deg(f) ≤ 2 Q_0(f)`;
* `exists_quantumAlgorithm_of_permDecisionTree`: every depth-`T` `PermDecisionTree` is
  simulated exactly by a `T`-query quantum algorithm;
* `permQuantumQueryComplexity_zero_le_decisionTree` and
  `permQuantumQueryComplexity_le_decisionTree`: `Q_ε(f) ≤ Q_0(f) ≤ D(f)`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-- Applying a fixed linear map preserves coordinatewise membership in `permLowDegree ℂ n d`. -/
private theorem linearMap_comp_mem_permLowDegree {n w d : ℕ}
    (L : PermQuantumState n w →ₗ[ℂ] PermQuantumState n w)
    (ψ : Equiv.Perm (Fin n) → PermQuantumState n w)
    (hψ : ∀ x, (fun π ↦ ψ π x) ∈ permLowDegree ℂ n d) (y : PermQuantumBasis n w) :
    (fun π ↦ L (ψ π) y) ∈ permLowDegree ℂ n d := by
  let e : PermQuantumBasis n w → PermQuantumState n w :=
    fun x ↦ EuclideanSpace.single x (1 : ℂ)
  have hexpand : ∀ v : PermQuantumState n w, v = ∑ x : PermQuantumBasis n w, v x • e x := by
    intro v
    ext z
    simp [e, PiLp.ofLp_single, Pi.single_apply]
  have heq : (fun π ↦ L (ψ π) y) =
      ∑ x : PermQuantumBasis n w, (L (e x) y) • (fun π ↦ ψ π x) := by
    funext π
    conv_lhs => rw [hexpand (ψ π), map_sum]
    simp [Finset.sum_apply, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (hψ x)

/-- Applying `permOracle π` raises coordinatewise polynomial degree by at most `1`. -/
private theorem permOracle_mem_permLowDegree {n w d : ℕ}
    (ψ : Equiv.Perm (Fin n) → PermQuantumState n w)
    (hψ : ∀ x, (fun π ↦ ψ π x) ∈ permLowDegree ℂ n d) (y : PermQuantumBasis n w) :
    (fun π ↦ permOracle π (ψ π) y) ∈ permLowDegree ℂ n (d + 1) := by
  rcases y with ⟨_ | ⟨_ | _, idx, b⟩, z⟩
  · have heq : (fun π ↦ permOracle π (ψ π) (none, z)) = fun π ↦ ψ π (none, z) := by
      funext π
      simp [permOracle_apply]
    rw [heq]
    exact permLowDegree_mono (Nat.le_succ d) (hψ (none, z))
  · have heq : (fun π ↦ permOracle π (ψ π) (some (false, idx, b), z)) =
        ∑ v : Fin n, (fun π ↦ ψ π (some (false, idx, finModSub b v), z)) *
          (fun π ↦ permMatrix ℂ π (idx, v)) := by
      funext π
      rw [Finset.sum_apply, Finset.sum_eq_single (π idx)]
      · simp [permOracle_apply, permMatrix_apply]
      · intro v _ hv
        simp [permMatrix_apply, Ne.symm hv]
      · intro h; exact absurd (mem_univ _) h
    rw [heq]
    exact Submodule.sum_mem _ fun v _ ↦
      mul_mem_permLowDegree (hψ _) (permMatrix_mem_permLowDegree (idx, v))
  · have heq : (fun π ↦ permOracle π (ψ π) (some (true, idx, b), z)) =
        ∑ u : Fin n, (fun π ↦ ψ π (some (true, idx, finModSub b u), z)) *
          (fun π ↦ permMatrix ℂ π (u, idx)) := by
      funext π
      rw [Finset.sum_apply, Finset.sum_eq_single (π.symm idx)]
      · simp [permOracle_apply, permMatrix_apply]
      · intro u _ hu
        have hne : π u ≠ idx := fun h ↦ hu (by rw [← h, Equiv.symm_apply_apply])
        simp [permMatrix_apply, hne]
      · intro h; exact absurd (mem_univ _) h
    rw [heq]
    exact Submodule.sum_mem _ fun u _ ↦
      mul_mem_permLowDegree (hψ _) (permMatrix_mem_permLowDegree (u, idx))

/-- After `t` oracle queries, every amplitude of `A.runPrefix π t ht` lies in
`permLowDegree ℂ n t`. -/
theorem runPrefix_amplitude_mem_permLowDegree {n T : ℕ} (A : PermQuantumAlgorithm n T)
    (t : ℕ) (ht : t ≤ T) (x : PermQuantumBasis n A.workspace) :
    (fun π ↦ A.runPrefix π t ht x) ∈ permLowDegree ℂ n t := by
  induction t generalizing x with
  | zero =>
    exact const_mem_permLowDegree 0 (A.unitaries 0 A.init x)
  | succ t ih =>
    simp only [PermQuantumAlgorithm.runPrefix_succ]
    exact linearMap_comp_mem_permLowDegree (A.unitaries ⟨t + 1, Nat.lt_succ_of_le ht⟩).toLinearMap
      (fun π ↦ permOracle π (A.runPrefix π t (Nat.le_of_succ_le ht)))
      (fun y ↦ permOracle_mem_permLowDegree _ (fun z ↦ ih (Nat.le_of_succ_le ht) z) y) x

/-- **Quantum polynomial method on `S_n`**: the acceptance probability of any `T`-query
quantum algorithm on `S_n` lies in `permLowDegree ℝ n (2 * T)`. -/
theorem acceptProb_mem_permLowDegree {n T : ℕ} (A : PermQuantumAlgorithm n T) :
    A.acceptProb ∈ permLowDegree ℝ n (2 * T) := by
  have hamp : ∀ x, (fun π ↦ A.finalState π x) ∈ permLowDegree ℂ n T :=
    fun x ↦ runPrefix_amplitude_mem_permLowDegree A T le_rfl x
  have heq : A.acceptProb = ∑ x ∈ A.accept,
      ((fun π ↦ (A.finalState π x).re) * (fun π ↦ (A.finalState π x).re) +
       (fun π ↦ (A.finalState π x).im) * (fun π ↦ (A.finalState π x).im)) := by
    funext π
    simp only [PermQuantumAlgorithm.acceptProb_eq, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq, two_mul]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hreim := re_im_mem_permLowDegree (hamp x)
  exact Submodule.add_mem _ (mul_mem_permLowDegree hreim.1 hreim.1)
    (mul_mem_permLowDegree hreim.2 hreim.2)

/-- **Approximate degree lower bound for quantum query complexity on `S_n`**:
`adeg_ε(f) ≤ 2 T` for any `T`-query `ε`-error quantum algorithm. -/
theorem permApproxDegree_le_two_mul_of_quantum {n T : ℕ} {ε : ℝ}
    {f : Equiv.Perm (Fin n) → Bool} (A : PermQuantumAlgorithm n T)
    (hA : ∀ π, |A.acceptProb π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε) :
    permApproxDegree ε f ≤ 2 * T :=
  permApproxDegree_le_of_exists (acceptProb_mem_permLowDegree A) hA

/-- Walk a `PermDecisionTree` for `k` steps following a history `h : Fin T → Fin n`. -/
private def walkTree {n T : ℕ} (t : PermDecisionTree n Bool) (h : Fin T → Fin n) :
    (k : ℕ) → k ≤ T → PermDecisionTree n Bool
  | 0, _ => t
  | k + 1, hk =>
    match walkTree t h k (Nat.le_of_succ_le hk) with
    | .leaf b => .leaf b
    | .queryRow _ c => c (h ⟨k, hk⟩)
    | .queryCol _ c => c (h ⟨k, hk⟩)

private theorem walkTree_congr {n T : ℕ} (t : PermDecisionTree n Bool)
    {h₁ h₂ : Fin T → Fin n} (k : ℕ) (hk : k ≤ T)
    (heq : ∀ j : Fin T, j.val < k → h₁ j = h₂ j) :
    walkTree t h₁ k hk = walkTree t h₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkTree]
    rw [ih (Nat.le_of_succ_le hk) (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)),
      heq ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem walkTree_depth_le {n T : ℕ} (t : PermDecisionTree n Bool)
    (h : Fin T → Fin n) (k : ℕ) (hk : k ≤ T) :
    (walkTree t h k hk).depth ≤ t.depth - k := by
  induction k with
  | zero => simp [walkTree]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    simp only [walkTree]
    cases hnode : walkTree t h k (Nat.le_of_succ_le hk) with
    | leaf b => simp
    | queryRow i c =>
      simp only [hnode, PermDecisionTree.depth_queryRow] at hprev
      have hsup := Finset.le_sup (f := fun v ↦ (c v).depth) (mem_univ (h ⟨k, hk⟩))
      dsimp only
      omega
    | queryCol j c =>
      simp only [hnode, PermDecisionTree.depth_queryCol] at hprev
      have hsup := Finset.le_sup (f := fun v ↦ (c v).depth) (mem_univ (h ⟨k, hk⟩))
      dsimp only
      omega

/-- History of query answers produced while walking `t` on input `π` for `k ≤ T` steps,
padded with `z0` for indices `≥ k`. -/
private def histStep {n T : ℕ} (t : PermDecisionTree n Bool) (z0 : Fin n)
    (π : Equiv.Perm (Fin n)) : (k : ℕ) → k ≤ T → (Fin T → Fin n)
  | 0, _ => fun _ ↦ z0
  | k + 1, hk =>
    let hprev := histStep t z0 π k (Nat.le_of_succ_le hk)
    match walkTree t hprev k (Nat.le_of_succ_le hk) with
    | .leaf _ => hprev
    | .queryRow i _ => Function.update hprev ⟨k, hk⟩ (π i)
    | .queryCol j _ => Function.update hprev ⟨k, hk⟩ (π.symm j)

private theorem histStep_tail {n T : ℕ} (t : PermDecisionTree n Bool) (z0 : Fin n)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ T) (j : Fin T) (hj : k ≤ j.val) :
    histStep t z0 π k hk j = z0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [histStep]
    have hprev := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hj)
    have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp at this
      omega
    cases walkTree t (histStep t z0 π k (Nat.le_of_succ_le hk)) k (Nat.le_of_succ_le hk) with
    | leaf _ => exact hprev
    | queryRow i _ => dsimp only; rw [Function.update_of_ne hne]; exact hprev
    | queryCol j' _ => dsimp only; rw [Function.update_of_ne hne]; exact hprev

private theorem histStep_eval {n T : ℕ} (t : PermDecisionTree n Bool) (z0 : Fin n)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ T) :
    (walkTree t (histStep t z0 π k hk) k hk).eval π = t.eval π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hupd (a : Fin n) :
        walkTree t (Function.update (histStep t z0 π k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ a)
          k (Nat.le_of_succ_le hk) =
        walkTree t (histStep t z0 π k (Nat.le_of_succ_le hk)) k (Nat.le_of_succ_le hk) :=
      walkTree_congr t k (Nat.le_of_succ_le hk) fun j hj ↦
        Function.update_of_ne (fun hjk ↦ Nat.ne_of_lt hj (congrArg Fin.val hjk)) _ _
    simp only [walkTree, histStep]
    cases hnode : walkTree t (histStep t z0 π k (Nat.le_of_succ_le hk)) k
        (Nat.le_of_succ_le hk) with
    | leaf b =>
      dsimp only
      rw [hnode]
      simpa [hnode] using ih (Nat.le_of_succ_le hk)
    | queryRow i c =>
      dsimp only
      rw [hupd (π i), hnode, Function.update_self]
      simpa [hnode] using ih (Nat.le_of_succ_le hk)
    | queryCol j c =>
      dsimp only
      rw [hupd (π.symm j), hnode, Function.update_self]
      simpa [hnode] using ih (Nat.le_of_succ_le hk)

/-- Every `PermDecisionTree n Bool` of depth `T` is simulated exactly by a `T`-query
quantum algorithm on `S_n`. -/
theorem exists_quantumAlgorithm_of_permDecisionTree {n : ℕ} (t : PermDecisionTree n Bool) :
    ∃ A : PermQuantumAlgorithm n t.depth,
      ∀ π, A.acceptProb π = Cslib.BitString.bitVal ℝ (t.eval π) := by
  classical
  cases hT : t.depth with
  | zero =>
    cases t with
    | leaf b =>
      refine ⟨{
        workspace := 1
        init := EuclideanSpace.single (none, (0 : Fin 1)) (1 : ℂ)
        norm_init := by simp
        unitaries := fun _ ↦ LinearIsometry.id
        accept := if b then {(none, (0 : Fin 1))} else ∅
      }, fun π ↦ ?_⟩
      simp only [PermQuantumAlgorithm.acceptProb_eq, PermQuantumAlgorithm.finalState_eq,
        PermQuantumAlgorithm.runPrefix_zero, PermDecisionTree.eval_leaf, LinearIsometry.id_apply]
      cases b <;> simp
    | queryRow i c => simp at hT
    | queryCol j c => simp at hT
  | succ T' =>
    have hn : 0 < n := by
      cases t with
      | leaf _ => simp at hT
      | queryRow i _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      | queryCol j _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    let z0 : Fin n := ⟨0, hn⟩
    set T := T' + 1
    let Hist := Fin T → Fin n
    let eH : Hist ≃ Fin (Fintype.card Hist) := Fintype.equivFin Hist
    let eB : PermQuantumBasis n (Fintype.card Hist) ≃
        Option (Bool × Fin n × Fin n) × Hist :=
      Equiv.prodCongr (Equiv.refl _) eH.symm
    let prepFun (k : Fin T) :
        Option (Bool × Fin n × Fin n) × Hist → Option (Bool × Fin n × Fin n) × Hist :=
      fun ⟨q, h⟩ ↦
        match walkTree t h k.val (Nat.le_of_lt k.isLt) with
        | .leaf _ => (q, h)
        | .queryRow i _ => (Equiv.swap none (some (false, i, z0)) q, h)
        | .queryCol j _ => (Equiv.swap none (some (true, j, z0)) q, h)
    have prepInv (k : Fin T) : Function.Involutive (prepFun k) := by
      intro ⟨q, h⟩
      simp only [prepFun]
      cases hnode : walkTree t h k.val (Nat.le_of_lt k.isLt) <;> simp [hnode]
    let prepEquiv (k : Fin T) : Equiv.Perm (Option (Bool × Fin n × Fin n) × Hist) :=
      (prepInv k).toPerm
    let storeFun (k : Fin T) :
        Option (Bool × Fin n × Fin n) × Hist → Option (Bool × Fin n × Fin n) × Hist :=
      fun ⟨q, h⟩ ↦
        match walkTree t h k.val (Nat.le_of_lt k.isLt) with
        | .leaf _ => (q, h)
        | .queryRow i _ =>
          match q with
          | none => (some (false, i, h k), Function.update h k z0)
          | some (false, i', a) =>
            if i' = i ∧ h k = z0 then (none, Function.update h k a) else (q, h)
          | some (true, _, _) => (q, h)
        | .queryCol j _ =>
          match q with
          | none => (some (true, j, h k), Function.update h k z0)
          | some (true, j', a) =>
            if j' = j ∧ h k = z0 then (none, Function.update h k a) else (q, h)
          | some (false, _, _) => (q, h)
    have storeInv (k : Fin T) : Function.Involutive (storeFun k) := by
      intro ⟨q, h⟩
      have hupd (a : Fin n) :
          walkTree t (Function.update h k a) k.val (Nat.le_of_lt k.isLt) =
            walkTree t h k.val (Nat.le_of_lt k.isLt) :=
        walkTree_congr t k.val (Nat.le_of_lt k.isLt) fun j hj ↦
          Function.update_of_ne (fun hjk ↦ Nat.ne_of_lt hj (congrArg Fin.val hjk)) _ _
      simp only [storeFun]
      cases hnode : walkTree t h k.val (Nat.le_of_lt k.isLt) with
      | leaf _ => simp [hnode]
      | queryRow i c =>
        cases q with
        | none =>
          simp only [hupd z0, hnode, Function.update_self, and_self, ↓reduceIte,
            Function.update_idem, Function.update_eq_self]
        | some p =>
          rcases p with ⟨_ | _, i', a⟩
          · by_cases hcond : i' = i ∧ h k = z0
            · simp only [eq_true hcond, ↓reduceIte, hupd a, hnode, Function.update_self,
                Function.update_idem]
              rw [hcond.1, ← hcond.2, Function.update_eq_self]
            · simp only [eq_false hcond, ↓reduceIte, hnode]
          · simp only [hnode]
      | queryCol j c =>
        cases q with
        | none =>
          simp only [hupd z0, hnode, Function.update_self, and_self, ↓reduceIte,
            Function.update_idem, Function.update_eq_self]
        | some p =>
          rcases p with ⟨_ | _, j', a⟩
          · simp only [hnode]
          · by_cases hcond : j' = j ∧ h k = z0
            · simp only [eq_true hcond, ↓reduceIte, hupd a, hnode, Function.update_self,
                Function.update_idem]
              rw [hcond.1, ← hcond.2, Function.update_eq_self]
            · simp only [eq_false hcond, ↓reduceIte, hnode]
    let storeEquiv (k : Fin T) : Equiv.Perm (Option (Bool × Fin n × Fin n) × Hist) :=
      (storeInv k).toPerm
    let mkIso (p : Equiv.Perm (Option (Bool × Fin n × Fin n) × Hist)) :
        PermQuantumState n (Fintype.card Hist) →ₗᵢ[ℂ]
          PermQuantumState n (Fintype.card Hist) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eB.trans (p.trans eB.symm))).toLinearIsometry
    have mkIso_single (p : Equiv.Perm (Option (Bool × Fin n × Fin n) × Hist))
        (x : Option (Bool × Fin n × Fin n) × Hist) :
        mkIso p (EuclideanSpace.single (eB.symm x) (1 : ℂ)) =
          EuclideanSpace.single (eB.symm (p x)) (1 : ℂ) := by
      ext y
      simp only [mkIso, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        PiLp.ofLp_single, Pi.single_apply, Equiv.symm_apply_eq, Equiv.trans_apply,
        Equiv.apply_symm_apply]
    have oracle_single (π : Equiv.Perm (Fin n))
        (x : Option (Bool × Fin n × Fin n) × Hist) :
        permOracle π (EuclideanSpace.single (eB.symm x) (1 : ℂ)) =
          EuclideanSpace.single (eB.symm (match x with
            | (none, h) => (none, h)
            | (some (false, i, b), h) => (some (false, i, finModAdd b (π i)), h)
            | (some (true, j, b), h) => (some (true, j, finModAdd b (π.symm j)), h)))
            (1 : ℂ) := by
      ext y
      rw [permOracle_apply]
      simp only [PiLp.ofLp_single, Pi.single_apply, Equiv.symm_apply_eq]
      rcases x with ⟨_ | ⟨_ | _, idx, b⟩, h⟩ <;> rfl
    let U : Fin (T + 1) →
        (PermQuantumState n (Fintype.card Hist) →ₗᵢ[ℂ]
          PermQuantumState n (Fintype.card Hist)) := fun s ↦
      if hs0 : s.val = 0 then
        mkIso (prepEquiv ⟨0, Nat.succ_pos T'⟩)
      else if hsT : s.val < T then
        mkIso ((storeEquiv ⟨s.val - 1, by omega⟩).trans (prepEquiv ⟨s.val, hsT⟩))
      else
        mkIso (storeEquiv ⟨T', Nat.lt_succ_self T'⟩)
    let initHist : Hist := fun _ ↦ z0
    let acc : Finset (PermQuantumBasis n (Fintype.card Hist)) :=
      Finset.univ.filter fun x ↦
        (eB x).1 = none ∧ walkTree t (eB x).2 T le_rfl = .leaf true
    let A : PermQuantumAlgorithm n T := {
      workspace := Fintype.card Hist
      init := EuclideanSpace.single (eB.symm (none, initHist)) (1 : ℂ)
      norm_init := by simp
      unitaries := U
      accept := acc
    }
    have hstate (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ T) :
        A.runPrefix π k hk =
          if hkT : k < T then
            EuclideanSpace.single
              (eB.symm (prepEquiv ⟨k, hkT⟩ (none, histStep t z0 π k hk))) (1 : ℂ)
          else
            EuclideanSpace.single (eB.symm (none, histStep t z0 π k hk)) (1 : ℂ) := by
      induction k with
      | zero =>
        have h0T : 0 < T := Nat.succ_pos T'
        simp only [PermQuantumAlgorithm.runPrefix_zero, A, U, Fin.val_zero, ↓reduceDIte, h0T,
          histStep, initHist]
        exact mkIso_single _ _
      | succ k ih =>
        have hklt : k < T := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_succ_le hk)
        simp only [hklt, ↓reduceDIte] at hprev
        simp only [PermQuantumAlgorithm.runPrefix_succ, hprev]
        have hzero : ∀ b : Fin n, finModAdd z0 b = b := fun b ↦ by
          ext; simp [finModAdd_val, z0, Nat.mod_eq_of_lt b.isLt]
        have htail : histStep t z0 π k (Nat.le_of_succ_le hk) ⟨k, hklt⟩ = z0 :=
          histStep_tail t z0 π k (Nat.le_of_succ_le hk) ⟨k, hklt⟩ le_rfl
        have horacle_store :
            storeEquiv ⟨k, hklt⟩
              (match prepEquiv ⟨k, hklt⟩ (none, histStep t z0 π k (Nat.le_of_succ_le hk)) with
              | (none, h) => (none, h)
              | (some (false, i, b), h) => (some (false, i, finModAdd b (π i)), h)
              | (some (true, j, b), h) => (some (true, j, finModAdd b (π.symm j)), h)) =
            (none, histStep t z0 π (k + 1) hk) := by
          change storeFun ⟨k, hklt⟩ _ = _
          simp only [prepEquiv, Function.Involutive.coe_toPerm, prepFun, histStep]
          cases hnode : walkTree t (histStep t z0 π k (Nat.le_of_succ_le hk)) k
              (Nat.le_of_succ_le hk) with
          | leaf b => simp [storeFun, hnode]
          | queryRow i c =>
            simp only [Equiv.swap_apply_left, hzero, storeFun, hnode, htail, and_self, ↓reduceIte]
          | queryCol j c =>
            simp only [Equiv.swap_apply_left, hzero, storeFun, hnode, htail, and_self, ↓reduceIte]
        rw [oracle_single]
        by_cases hsucc : k + 1 < T
        · have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          simp only [A, U, hne0, hsucc, ↓reduceDIte]
          rw [mkIso_single]
          congr 2
          simp only [Equiv.trans_apply]
          have hfin : (⟨k + 1 - 1, by omega⟩ : Fin T) = ⟨k, hklt⟩ := Fin.ext hsub
          rw [hfin, horacle_store]
        · have hkT : k = T' := by omega
          have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [A, U, hne0, hsucc, ↓reduceDIte]
          rw [mkIso_single]
          congr 2
          have hfin : (⟨T', Nat.lt_succ_self T'⟩ : Fin T) = ⟨k, hklt⟩ := Fin.ext hkT.symm
          rw [hfin, horacle_store]
    refine ⟨A, fun π ↦ ?_⟩
    have hfinal : A.finalState π =
        EuclideanSpace.single (eB.symm (none, histStep t z0 π T le_rfl)) (1 : ℂ) := by
      have := hstate π T le_rfl
      simpa [PermQuantumAlgorithm.finalState_eq] using this
    have hleaf : walkTree t (histStep t z0 π T le_rfl) T le_rfl = .leaf (t.eval π) := by
      have hdep := walkTree_depth_le t (histStep t z0 π T le_rfl) T le_rfl
      rw [hT, Nat.sub_self] at hdep
      have hev := histStep_eval t z0 π T le_rfl
      cases hnode : walkTree t (histStep t z0 π T le_rfl) T le_rfl with
      | leaf b =>
        simp only [hnode, PermDecisionTree.eval_leaf] at hev
        rw [hev]
      | queryRow i c =>
        simp only [hnode, PermDecisionTree.depth_queryRow] at hdep
        omega
      | queryCol j c =>
        simp only [hnode, PermDecisionTree.depth_queryCol] at hdep
        omega
    have hmem : eB.symm (none, histStep t z0 π T le_rfl) ∈ A.accept ↔ t.eval π = true := by
      simp [A, acc, hleaf]
    simp only [PermQuantumAlgorithm.acceptProb_eq, hfinal]
    by_cases hval : t.eval π = true
    · rw [hval, Cslib.BitString.bitVal_true]
      rw [Finset.sum_eq_single (eB.symm (none, histStep t z0 π T le_rfl))]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hnot
        exact absurd (hmem.mpr hval) hnot
    · have hf : t.eval π = false := Bool.eq_false_iff.mpr hval
      rw [hf, Cslib.BitString.bitVal_false]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x ≠ eB.symm (none, histStep t z0 π T le_rfl) := fun h ↦
        hval (hmem.mp (h ▸ hx))
      simp [hne]

/-- Exact quantum query complexity is at most decision tree complexity: `Q_0(f) ≤ D(f)`. -/
theorem permQuantumQueryComplexity_zero_le_decisionTree {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permQuantumQueryComplexity 0 f ≤ permDecisionTreeComplexity f := by
  obtain ⟨t, ht, hdepth⟩ := exists_permDecisionTree_optimal f
  obtain ⟨A, hA⟩ := exists_quantumAlgorithm_of_permDecisionTree t
  have hle : permQuantumQueryComplexity 0 f ≤ t.depth :=
    Nat.sInf_le ⟨A, fun π ↦ by simp [hA π, ht π]⟩
  exact hle.trans hdepth

/-- `ε`-error quantum query complexity is at most `D(f)` for every `ε ≥ 0`. -/
theorem permQuantumQueryComplexity_le_decisionTree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    permQuantumQueryComplexity ε f ≤ permDecisionTreeComplexity f := by
  obtain ⟨t, ht, hdepth⟩ := exists_permDecisionTree_optimal f
  obtain ⟨A, hA⟩ := exists_quantumAlgorithm_of_permDecisionTree t
  have hle : permQuantumQueryComplexity ε f ≤ t.depth :=
    Nat.sInf_le ⟨A, fun π ↦ by simpa [hA π, ht π] using hε⟩
  exact hle.trans hdepth

/-- **Quantum polynomial method bound**: `adeg_ε(f) ≤ 2 Q_ε(f)` for every `ε ≥ 0`. -/
theorem permApproxDegree_le_two_mul_permQuantumQueryComplexity {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    permApproxDegree ε f ≤ 2 * permQuantumQueryComplexity ε f := by
  obtain ⟨t, ht, _⟩ := exists_permDecisionTree f
  obtain ⟨A₀, hA₀⟩ := exists_quantumAlgorithm_of_permDecisionTree t
  have hnonempty : {T | ∃ A : PermQuantumAlgorithm n T,
      ∀ π, |A.acceptProb π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε}.Nonempty :=
    ⟨t.depth, A₀, fun π ↦ by simpa [hA₀ π, ht π] using hε⟩
  obtain ⟨A, hA⟩ := Nat.sInf_mem hnonempty
  exact permApproxDegree_le_two_mul_of_quantum A hA

/-- **Exact quantum polynomial method bound**: `deg(f) ≤ 2 Q_0(f)`. -/
theorem permDegree_le_two_mul_permQuantumQueryComplexity_zero {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ 2 * permQuantumQueryComplexity 0 f := by
  have h := permApproxDegree_le_two_mul_permQuantumQueryComplexity (ε := 0) le_rfl f
  have hdeg : permDegree f ≤ permApproxDegree 0 f := by
    obtain ⟨p, hp, hpf⟩ := exists_mem_permLowDegree_permApproxDegree (ε := 0) le_rfl f
    rw [permDegree_le_iff]
    have heq : (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) = p := by
      funext π
      have h0 : |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ 0 := hpf π
      have h1 : p π - Cslib.BitString.bitVal ℝ (f π) = 0 := abs_nonpos_iff.mp h0
      linarith
    rw [heq]
    exact hp
  exact hdeg.trans h

end Papers.lipics_itcs_2021_87
