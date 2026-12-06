module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.OracleSeparationPerm
public import Papers.lipics_itcs_2021_29.OracleSeparationInvBound

import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 12: Oracle Separation Between AIOWFs and i.o.-OWFs

Constructs a diagonalized oracle `O = oracleOf F_final` combining `TQBF` on `false`-prefixed
words with an inductively chosen sequence of secret random permutations `stageSlice m_r z_r π_r`
on `true`-prefixed words, and proves:

* Half 1 (`relAIOWF_isRelAIOWF`): `relAIOWF F_final` is a `(1 - 1/4)`-AIOWF relative to `O`.
* Half 2 (`not_exists_isRelIOOneWayFunction`): no i.o.-OWF exists relative to `O`.
* `theorem_12`: joint statement of Theorem 12.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Countability and enumerations of candidate machines -/

private theorem countable_advCandidate : Countable AdvCandidate := by
  classical
  have hact : ∀ k m : ℕ, Finite (_root_.Turing.Action k Bool (Fin m)) := by
    intro k m
    refine Finite.of_injective
      (fun a : _root_.Turing.Action k Bool (Fin m) =>
        (a.inputTape, a.workTapes, a.output, a.state)) ?_
    rintro ⟨i₁, w₁, o₁, s₁⟩ ⟨i₂, w₂, o₂, s₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have hmact : ∀ k m : ℕ, Finite (MultiTapeMachine.Action k Bool (Fin m) Unit) := by
    intro k m
    have : Finite (_root_.Turing.Action k Bool (Fin m)) := hact k m
    refine Finite.of_injective (fun a : MultiTapeMachine.Action k Bool (Fin m) Unit =>
      match a with
      | .step act sym mv => Sum.inl (act, sym, mv)
      | .query op next => Sum.inr (op, next)) ?_
    intro a b h
    cases a <;> cases b
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; rfl
  have hptm : ∀ k m : ℕ, Finite (MultiTapePTM k Bool (Fin m) Unit) := by
    intro k m
    have hact_m : Finite (MultiTapeMachine.Action k Bool (Fin m) Unit) := hmact k m
    have htr_fin :
        Finite (Fin m → Option Bool → (Fin k → Option Bool) →
          (Unit → Option Bool) → Bool → MultiTapeMachine.Action k Bool (Fin m) Unit) :=
      @Pi.finite _ _ _ fun _ => @Pi.finite _ _ _ fun _ => @Pi.finite _ _ _ fun _ =>
        @Pi.finite _ _ _ fun _ => @Pi.finite _ _ _ fun _ => hact_m
    refine Finite.of_injective (α := MultiTapePTM k Bool (Fin m) Unit)
      (β := Fin m × (Fin m → Option Bool → (Fin k → Option Bool) →
        (Unit → Option Bool) → Bool → MultiTapeMachine.Action k Bool (Fin m) Unit))
      (fun M => (M.initial, fun st inp ws ans b => M.tr st inp ws ans b)) ?_
    rintro ⟨i₁, tr₁⟩ ⟨i₂, tr₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, htr⟩
    have htr' : tr₁ = tr₂ := htr
    subst htr'
    rfl
  have hfiber : ∀ k m : ℕ, Countable (MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ) := by
    intro k m
    have : Finite (MultiTapePTM k Bool (Fin m) Unit) := hptm k m
    infer_instance
  infer_instance

private theorem nonempty_advCandidate : Nonempty AdvCandidate :=
  ⟨⟨0, 1, ⟨0, fun _ _ _ _ _ => .query () 0⟩, 0, 0⟩⟩

private theorem countable_owfCandidate : Countable OWFCandidate := by
  let _ := countable_advCandidate
  have hpoly : Countable (Polynomial ℕ) := by
    refine Function.Injective.countable
      (f := fun p : Polynomial ℕ => List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i) ?_
    intro p q h
    have hlen : p.natDegree = q.natDegree := by
      have hl := congrArg List.length h
      simp only [List.length_ofFn] at hl
      omega
    ext k
    by_cases hk : k ≤ p.natDegree
    · have hg := congrArg (fun l : List ℕ => l[k]?) h
      have hk1 : k < p.natDegree + 1 := by omega
      have hk2 : k < q.natDegree + 1 := by omega
      rw [List.getElem?_ofFn, List.getElem?_ofFn] at hg
      simp only [hk1, hk2, ↓reduceDIte, Option.some.injEq] at hg
      exact hg
    · have hk1 : p.natDegree < k := by omega
      have hk2 : q.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hk2]
  infer_instance

private theorem nonempty_owfCandidate : Nonempty OWFCandidate :=
  ⟨(Classical.choice nonempty_advCandidate, 0, 0)⟩

private noncomputable def advEnum : ℕ → AdvCandidate :=
  let _ := countable_advCandidate
  let _ := nonempty_advCandidate
  (exists_surjective_nat AdvCandidate).choose

private theorem advEnum_surjective : Function.Surjective advEnum :=
  let _ := countable_advCandidate
  let _ := nonempty_advCandidate
  (exists_surjective_nat AdvCandidate).choose_spec

private noncomputable def owfEnum : ℕ → OWFCandidate :=
  let _ := countable_owfCandidate
  let _ := nonempty_owfCandidate
  (exists_surjective_nat OWFCandidate).choose

private theorem owfEnum_surjective : Function.Surjective owfEnum :=
  let _ := countable_owfCandidate
  let _ := nonempty_owfCandidate
  (exists_surjective_nat OWFCandidate).choose_spec

/-! ### Diagonalized oracle sequence construction -/

private structure Stage where
  m : ℕ
  z : BitString m
  π : Equiv.Perm (BitString m)

private noncomputable def F_ofPrefix {r : ℕ} (prev : Fin r → Stage) : Set (List Bool) :=
  ⋃ i : Fin r, stageSlice (prev i).m (prev i).z (prev i).π

private theorem advClock_eventually_lt (cand : AdvCandidate) :
    ∃ M : ℕ, ∀ m ≥ M, 4 * (cand.clock (3 * m + 1) + 1) ≤ 2 ^ m := by
  let c := cand.2.2.2.1
  let d := cand.2.2.2.2
  have hpb : PolynomiallyBounded (fun m => 4 * (cand.clock (3 * m + 1) + 1)) := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨4 * (c * 3 ^ d + 1), d, fun m => ?_⟩
    have hbase : 3 * m + 1 + 1 ≤ 3 * (m + 1) := by omega
    have hpow : (3 * m + 1 + 1) ^ d ≤ 3 ^ d * (m + 1) ^ d := by
      calc (3 * m + 1 + 1) ^ d ≤ (3 * (m + 1)) ^ d := Nat.pow_le_pow_left hbase d
        _ = 3 ^ d * (m + 1) ^ d := Nat.mul_pow 3 (m + 1) d
    have h1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos m)
    calc 4 * (cand.clock (3 * m + 1) + 1)
        = 4 * (c * (3 * m + 1 + 1) ^ d + 1) := rfl
      _ ≤ 4 * (c * (3 ^ d * (m + 1) ^ d) + (m + 1) ^ d) := by
          gcongr
      _ = 4 * (c * 3 ^ d + 1) * (m + 1) ^ d := by ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow hpb)
  exact ⟨M, fun m hm => (hM m hm).le⟩

private theorem exists_nextStage (r : ℕ) (prev : Fin r → Stage) :
    ∃ st : Stage,
      1 ≤ st.m ∧
      (∀ j : Fin r, (prev j).m < st.m) ∧
      (∀ j : Fin r,
        max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1)) < 3 * st.m) ∧
      4 * ((advEnum r).clock (3 * st.m + 1) + 1) ≤ 2 ^ st.m ∧
      (∀ (j : Fin (r + 1)) (n : ℕ), (owfEnum j.val).cut n < st.m →
        ((Finset.univ.filter fun x : BitString ((owfEnum j.val).2.1.eval n) =>
          queriesHitZ st.m st.z
            (OracleComp.queriesWith (languageOracle (oracleOf (F_ofPrefix prev)))
              ((owfEnum j.val).1.detRunFalse ((owfEnum j.val).clockAt n)
                (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
          (2 ^ ((owfEnum j.val).2.1.eval n) : ℝ) <
        1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ (owfEnum j.val).2.2 : ℝ))) ∧
      (∀ F' : Set (List Bool),
        (∀ w : List Bool, w.length ≤ max (3 * st.m) ((advEnum r).clock (3 * st.m + 1)) →
          (w ∈ F' ↔ w ∈ F_ofPrefix prev ∪ stageSlice st.m st.z st.π)) →
        invertSuccessProb ((relAIOWF F').eval (List.ofFn st.z)) st.m
          (fun y => (BitString.uniformList ((advEnum r).clock (encPair encBits encBits
            (List.ofFn st.z, y)).length)).map fun coins =>
              OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
                ((advEnum r).detRunCoins coins
                  (encPair encBits encBits (List.ofFn st.z, y)))) < 1 / 2) := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_z_avoid_owfs r (fun j : Fin (r + 1) => owfEnum j.val)
    (F_ofPrefix prev)
  obtain ⟨M_adv, hM_adv⟩ := advClock_eventually_lt (advEnum r)
  let M_prev : ℕ := (Finset.univ : Finset (Fin r)).sup fun j =>
    max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1))
  let m : ℕ := max (max 1 M₀) (max M_adv (M_prev + 1))
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmM₀ : M₀ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmMadv : M_adv ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmPrev : M_prev + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hprevM : ∀ j : Fin r, (prev j).m < m := by
    intro j
    have hj : 3 * (prev j).m ≤ M_prev :=
      (le_max_left _ _).trans
        (Finset.le_sup (f := fun j : Fin r =>
          max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1))) (Finset.mem_univ j))
    omega
  have hprevMax : ∀ j : Fin r,
      max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1)) < 3 * m := by
    intro j
    have hj : max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1)) ≤ M_prev :=
      Finset.le_sup (f := fun j : Fin r =>
        max (3 * (prev j).m) ((advEnum j.val).clock (3 * (prev j).m + 1))) (Finset.mem_univ j)
    omega
  have hFbase : ∀ w ∈ F_ofPrefix prev, w.length ≠ 3 * m := by
    intro w hw
    simp only [F_ofPrefix, Set.mem_iUnion] at hw
    rcases hw with ⟨j, hj⟩
    rw [length_of_mem_stageSlice hj]
    have hlt := hprevM j
    omega
  have hQle : 4 * ((advEnum r).clock (3 * m + 1) + 1) ≤ 2 ^ m := hM_adv m hmMadv
  obtain ⟨z, hz⟩ := hM₀ m hmM₀
  obtain ⟨π, hπ⟩ := exists_perm_hard_for_adv (F_ofPrefix prev) hFbase z (advEnum r) hQle
  exact ⟨⟨m, z, π⟩, hm1, hprevM, hprevMax, hQle, hz, hπ⟩

private noncomputable def nextStage (r : ℕ) (prev : Fin r → Stage) : Stage :=
  (exists_nextStage r prev).choose

private noncomputable def prefixRec : (r : ℕ) → Fin r → Stage
  | 0 => Fin.elim0
  | r + 1 => fun j => if h : j.val < r then prefixRec r ⟨j.val, h⟩ else nextStage r (prefixRec r)

private theorem prefixRec_congr :
    ∀ {r s i : ℕ} (hir : i < r) (his : i < s),
      prefixRec r ⟨i, hir⟩ = prefixRec s ⟨i, his⟩ := by
  have hmono : ∀ (r k i : ℕ) (hir : i < r) (hik : i < r + k),
      prefixRec (r + k) ⟨i, hik⟩ = prefixRec r ⟨i, hir⟩ := by
    intro r k
    induction k with
    | zero => intro i hir hik; rfl
    | succ k ih =>
      intro i hir hik
      have hilt : i < r + k := by omega
      change prefixRec ((r + k) + 1) ⟨i, _⟩ = _
      dsimp only [prefixRec]
      rw [dite_eq_left_of_eq_true (eq_true hilt)]
      exact ih i hir hilt
  intro r s i hir his
  rcases le_total r s with hrs | hsr
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
    exact (hmono r k i hir his).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hsr
    exact hmono s k i his hir

private noncomputable def stageSeq (r : ℕ) : Stage :=
  prefixRec (r + 1) ⟨r, Nat.lt_succ_self r⟩

private theorem stageSeq_eq_nextStage (r : ℕ) :
    stageSeq r = nextStage r (fun j : Fin r => stageSeq j.val) := by
  conv_lhs =>
    dsimp only [stageSeq, prefixRec]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl r))]
  congr 1
  funext j
  exact prefixRec_congr j.isLt (Nat.lt_succ_self j.val)

private noncomputable def F_before (r : ℕ) : Set (List Bool) :=
  ⋃ i : Fin r, stageSlice (stageSeq i.val).m (stageSeq i.val).z (stageSeq i.val).π

private theorem stageSeq_spec (r : ℕ) :
    1 ≤ (stageSeq r).m ∧
    (∀ j : Fin r, (stageSeq j.val).m < (stageSeq r).m) ∧
    (∀ j : Fin r,
      max (3 * (stageSeq j.val).m) ((advEnum j.val).clock (3 * (stageSeq j.val).m + 1)) <
        3 * (stageSeq r).m) ∧
    4 * ((advEnum r).clock (3 * (stageSeq r).m + 1) + 1) ≤ 2 ^ (stageSeq r).m ∧
    (∀ (j : Fin (r + 1)) (n : ℕ), (owfEnum j.val).cut n < (stageSeq r).m →
      ((Finset.univ.filter fun x : BitString ((owfEnum j.val).2.1.eval n) =>
        queriesHitZ (stageSeq r).m (stageSeq r).z
          (OracleComp.queriesWith (languageOracle (oracleOf (F_before r)))
            ((owfEnum j.val).1.detRunFalse ((owfEnum j.val).clockAt n)
              (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
        (2 ^ ((owfEnum j.val).2.1.eval n) : ℝ) <
      1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ (owfEnum j.val).2.2 : ℝ))) ∧
    (∀ F' : Set (List Bool),
      (∀ w : List Bool, w.length ≤ max (3 * (stageSeq r).m)
          ((advEnum r).clock (3 * (stageSeq r).m + 1)) →
        (w ∈ F' ↔ w ∈ F_before r ∪ stageSlice (stageSeq r).m (stageSeq r).z (stageSeq r).π)) →
      invertSuccessProb ((relAIOWF F').eval (List.ofFn (stageSeq r).z)) (stageSeq r).m
        (fun y => (BitString.uniformList ((advEnum r).clock (encPair encBits encBits
          (List.ofFn (stageSeq r).z, y)).length)).map fun coins =>
            OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
              ((advEnum r).detRunCoins coins
                (encPair encBits encBits (List.ofFn (stageSeq r).z, y)))) < 1 / 2) := by
  have hspec := (exists_nextStage r (fun i : Fin r => stageSeq i.val)).choose_spec
  change
    (fun st : Stage =>
      1 ≤ st.m ∧
      (∀ j : Fin r, (stageSeq j.val).m < st.m) ∧
      (∀ j : Fin r,
        max (3 * (stageSeq j.val).m) ((advEnum j.val).clock (3 * (stageSeq j.val).m + 1)) <
          3 * st.m) ∧
      4 * ((advEnum r).clock (3 * st.m + 1) + 1) ≤ 2 ^ st.m ∧
      (∀ (j : Fin (r + 1)) (n : ℕ), (owfEnum j.val).cut n < st.m →
        ((Finset.univ.filter fun x : BitString ((owfEnum j.val).2.1.eval n) =>
          queriesHitZ st.m st.z
            (OracleComp.queriesWith (languageOracle (oracleOf (F_before r)))
              ((owfEnum j.val).1.detRunFalse ((owfEnum j.val).clockAt n)
                (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
          (2 ^ ((owfEnum j.val).2.1.eval n) : ℝ) <
        1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ (owfEnum j.val).2.2 : ℝ))) ∧
      (∀ F' : Set (List Bool),
        (∀ w : List Bool, w.length ≤ max (3 * st.m) ((advEnum r).clock (3 * st.m + 1)) →
          (w ∈ F' ↔ w ∈ F_before r ∪ stageSlice st.m st.z st.π)) →
        invertSuccessProb ((relAIOWF F').eval (List.ofFn st.z)) st.m
          (fun y => (BitString.uniformList ((advEnum r).clock (encPair encBits encBits
            (List.ofFn st.z, y)).length)).map fun coins =>
              OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
                ((advEnum r).detRunCoins coins
                  (encPair encBits encBits (List.ofFn st.z, y)))) < 1 / 2))
      (nextStage r (fun i : Fin r => stageSeq i.val)) at hspec
  rwa [← stageSeq_eq_nextStage r] at hspec

private theorem stageSeq_m_pos (r : ℕ) : 1 ≤ (stageSeq r).m :=
  (stageSeq_spec r).1

private theorem stageSeq_m_lt {i r : ℕ} (hir : i < r) :
    (stageSeq i).m < (stageSeq r).m :=
  (stageSeq_spec r).2.1 ⟨i, hir⟩

private theorem stageSeq_m_strictMono : StrictMono (fun r => (stageSeq r).m) :=
  fun _ _ hir => stageSeq_m_lt hir

private theorem stageSeq_m_ge_succ (r : ℕ) : r + 1 ≤ (stageSeq r).m := by
  induction r with
  | zero => exact stageSeq_m_pos 0
  | succ r ih =>
    have hlt := stageSeq_m_lt (Nat.lt_succ_self r)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

private theorem stageSeq_freeze_lt {i r : ℕ} (hir : i < r) :
    max (3 * (stageSeq i).m) ((advEnum i).clock (3 * (stageSeq i).m + 1)) <
      3 * (stageSeq r).m :=
  (stageSeq_spec r).2.2.1 ⟨i, hir⟩

private theorem stageSeq_avoid {r : ℕ} (j : Fin (r + 1)) (n : ℕ)
    (hcut : (owfEnum j.val).cut n < (stageSeq r).m) :
    ((Finset.univ.filter fun x : BitString ((owfEnum j.val).2.1.eval n) =>
      queriesHitZ (stageSeq r).m (stageSeq r).z
        (OracleComp.queriesWith (languageOracle (oracleOf (F_before r)))
          ((owfEnum j.val).1.detRunFalse ((owfEnum j.val).clockAt n)
            (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
      (2 ^ ((owfEnum j.val).2.1.eval n) : ℝ) <
    1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ (owfEnum j.val).2.2 : ℝ)) :=
  (stageSeq_spec r).2.2.2.2.1 j n hcut

private theorem stageSeq_hard (r : ℕ) (F' : Set (List Bool))
    (hF' : ∀ w : List Bool,
      w.length ≤ max (3 * (stageSeq r).m) ((advEnum r).clock (3 * (stageSeq r).m + 1)) →
      (w ∈ F' ↔ w ∈ F_before r ∪ stageSlice (stageSeq r).m (stageSeq r).z (stageSeq r).π)) :
    invertSuccessProb ((relAIOWF F').eval (List.ofFn (stageSeq r).z)) (stageSeq r).m
      (fun y => (BitString.uniformList ((advEnum r).clock (encPair encBits encBits
        (List.ofFn (stageSeq r).z, y)).length)).map fun coins =>
          OracleComp.interpret (m := Id) (languageOracle (oracleOf F'))
            ((advEnum r).detRunCoins coins
              (encPair encBits encBits (List.ofFn (stageSeq r).z, y)))) < 1 / 2 :=
  (stageSeq_spec r).2.2.2.2.2 F' hF'

private noncomputable def F_final : Set (List Bool) :=
  ⋃ r : ℕ, stageSlice (stageSeq r).m (stageSeq r).z (stageSeq r).π

/-! ### Half 1: `relAIOWF F_final` is an AIOWF relative to `oracleOf F_final` -/

private theorem F_final_agree_at_stage (r : ℕ) (w : List Bool)
    (hw : w.length ≤ max (3 * (stageSeq r).m) ((advEnum r).clock (3 * (stageSeq r).m + 1))) :
    w ∈ F_final ↔ w ∈ F_before r ∪ stageSlice (stageSeq r).m (stageSeq r).z (stageSeq r).π := by
  constructor
  · intro hmem
    simp only [F_final, Set.mem_iUnion] at hmem
    rcases hmem with ⟨s, hs⟩
    rcases lt_trichotomy s r with hlt | rfl | hgt
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨s, hlt⟩, hs⟩)
    · exact Or.inr hs
    · have hlen := length_of_mem_stageSlice hs
      have hfreeze := stageSeq_freeze_lt hgt
      omega
  · rintro (hmem | hmem)
    · simp only [F_before, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i.val, hi⟩
    · exact Set.mem_iUnion.mpr ⟨r, hmem⟩

private theorem relAIOWF_isRelAIOWF :
    IsRelAIOWF (oracleOf F_final) (relAIOWF F_final) := by
  refine ⟨Polynomial.C 4, fun n => by simp, fun A hA hinv => ?_⟩
  obtain ⟨cand, hcand⟩ := exists_advCandidate_of_isOraclePPTOn hA
  obtain ⟨r, rfl⟩ := advEnum_surjective cand
  have hlt := stageSeq_hard r F_final (F_final_agree_at_stage r)
  have hge := hinv (List.ofFn (stageSeq r).z)
  simp only [relAIOWF_inputLen, List.length_ofFn, Polynomial.eval_C, Nat.cast_ofNat] at hge
  have hfun :
      (fun y => runWithLanguageOracle (oracleOf F_final) (A (List.ofFn (stageSeq r).z, y))) =
      (fun y => (BitString.uniformList ((advEnum r).clock (encPair encBits encBits
        (List.ofFn (stageSeq r).z, y)).length)).map fun coins =>
          OracleComp.interpret (m := Id) (languageOracle (oracleOf F_final))
            ((advEnum r).detRunCoins coins
              (encPair encBits encBits (List.ofFn (stageSeq r).z, y)))) := by
    funext y
    exact hcand (oracleOf F_final) (List.ofFn (stageSeq r).z, y)
  rw [hfun] at hge
  linarith

/-! ### Half 2: No i.o.-OWF exists relative to `oracleOf F_final` -/

private theorem poly_le_add_two_pow (p : Polynomial ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, p.eval n ≤ (n + 2) ^ e := by
  have hpoly : ∃ c d : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ d := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨cp, dp, hp⟩ := ihp
      obtain ⟨cq, dq, hq⟩ := ihq
      refine ⟨cp + cq, max dp dq, fun n => ?_⟩
      rw [Polynomial.eval_add]
      have h1 : (n + 1) ^ dp ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have h2 : (n + 1) ^ dq ≤ (n + 1) ^ max dp dq :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      calc p.eval n + q.eval n
          ≤ cp * (n + 1) ^ dp + cq * (n + 1) ^ dq := Nat.add_le_add (hp n) (hq n)
        _ ≤ cp * (n + 1) ^ max dp dq + cq * (n + 1) ^ max dp dq :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = (cp + cq) * (n + 1) ^ max dp dq := (Nat.add_mul _ _ _).symm
    | monomial k a =>
      exact ⟨a, k, fun n => by
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) k)⟩
  obtain ⟨c, d, hcd⟩ := hpoly
  refine ⟨c + d, fun n => ?_⟩
  have hc : c ≤ (n + 2) ^ c :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  have hd : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  calc p.eval n ≤ c * (n + 1) ^ d := hcd n
    _ ≤ (n + 2) ^ c * (n + 2) ^ d := Nat.mul_le_mul hc hd
    _ = (n + 2) ^ (c + d) := (pow_add _ _ _).symm

private theorem sum_half_pow_le_one (K : ℕ) :
    ∑ r ∈ Finset.range K, (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := by
  have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ (r + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      ring
  rw [hgeom K]
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

private theorem stageSeq_avoid_of_eq {r r₀ : ℕ} (hr₀r : r₀ ≤ r) {owf : OWFCandidate}
    (heq : owfEnum r₀ = owf) (n : ℕ) (hcut : owf.cut n < (stageSeq r).m) :
    ((Finset.univ.filter fun x : BitString (owf.2.1.eval n) =>
      queriesHitZ (stageSeq r).m (stageSeq r).z
        (OracleComp.queriesWith (languageOracle (oracleOf (F_before r)))
          (owf.1.detRunFalse (owf.clockAt n)
            (encPair encUnary encBits (n, List.ofFn x)))) = true).card : ℝ) /
      (2 ^ (owf.2.1.eval n) : ℝ) <
    1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ owf.2.2 : ℝ)) := by
  subst heq
  exact stageSeq_avoid (r := r) ⟨r₀, Nat.lt_succ_of_le hr₀r⟩ n hcut

private theorem exists_cut_ge_bound (owf : OWFCandidate) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, B ≤ owf.cut n := by
  refine ⟨2 ^ B, fun n hn => ?_⟩
  have hpow : 2 ^ B ≤ n + 2 := le_trans hn (Nat.le_add_right _ _)
  have hlog : B ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow
  have h1 : B ≤ Nat.log 2 (n + 2) + 1 := hlog.trans (Nat.le_succ _)
  rw [OWFCandidate.cut_eq]
  exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem eventually_tail_small (s p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 4 * s.eval n * p.eval n ≤ 2 ^ (n + 5) := by
  obtain ⟨ds, hcs⟩ := poly_le_add_two_pow s
  obtain ⟨dp, hcp⟩ := poly_le_add_two_pow p
  have hpb : PolynomiallyBounded (fun n => 4 * s.eval n * p.eval n) := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨4 * 2 ^ (ds + dp), ds + dp, fun n => ?_⟩
    have hs : s.eval n ≤ 2 ^ ds * (n + 1) ^ ds := by
      have h1 := hcs n
      have h2 : n + 2 ≤ 2 * (n + 1) := by omega
      calc s.eval n ≤ (n + 2) ^ ds := h1
        _ ≤ (2 * (n + 1)) ^ ds := Nat.pow_le_pow_left h2 ds
        _ = 2 ^ ds * (n + 1) ^ ds := Nat.mul_pow 2 (n + 1) ds
    have hp : p.eval n ≤ 2 ^ dp * (n + 1) ^ dp := by
      have h1 := hcp n
      have h2 : n + 2 ≤ 2 * (n + 1) := by omega
      calc p.eval n ≤ (n + 2) ^ dp := h1
        _ ≤ (2 * (n + 1)) ^ dp := Nat.pow_le_pow_left h2 dp
        _ = 2 ^ dp * (n + 1) ^ dp := Nat.mul_pow 2 (n + 1) dp
    calc 4 * s.eval n * p.eval n
        ≤ 4 * (2 ^ ds * (n + 1) ^ ds) * (2 ^ dp * (n + 1) ^ dp) := by gcongr
      _ = 4 * (2 ^ ds * 2 ^ dp) * ((n + 1) ^ ds * (n + 1) ^ dp) := by ring
      _ = 4 * 2 ^ (ds + dp) * (n + 1) ^ (ds + dp) := by rw [← pow_add, ← pow_add]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow hpb)
  exact ⟨N, fun n hn => (hN n hn).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem F_final_mem_unique_stage {w : List Bool} (hw : w ∈ F_final) :
    ∃ r : ℕ, w ∈ stageSlice (stageSeq r).m (stageSeq r).z (stageSeq r).π :=
  Set.mem_iUnion.mp hw

private theorem not_exists_isRelIOOneWayFunction :
    ¬ ∃ s l g, IsRelIOOneWayFunction (oracleOf F_final) s l g := by
  classical
  rintro ⟨s, l, g, hg⟩
  obtain ⟨prog, hprog, hprog_eval⟩ := hg.polyTime
  obtain ⟨k_m, m_m, machine, c_m, d_m, hrun⟩ :=
    IsOraclePPTOn.exists_fin_run_pure_false hprog
  let candM : AdvCandidate := ⟨k_m, m_m, machine, c_m, d_m⟩
  have hcandM_eval : ∀ (n : ℕ) (x : List Bool),
      OracleComp.interpret (m := Id) (languageOracle (oracleOf F_final))
        (candM.detRunFalse (candM.clock (encPair encUnary encBits (n, x)).length)
          (encPair encUnary encBits (n, x))) = g n x := by
    intro n x
    have h := hrun (n, x) (languageOracle (oracleOf F_final))
    simpa only [candM, AdvCandidate.detRunFalse_eq, AdvCandidate.clock_eq, encBits_apply,
      hprog_eval (n, x)] using h
  obtain ⟨p, hp_pos, hp_hard⟩ := hg.hard
  obtain ⟨e, he⟩ := poly_le_add_two_pow p
  let owf₀ : OWFCandidate := (candM, s, e)
  obtain ⟨r₀, hr₀⟩ := owfEnum_surjective owf₀
  let D : ℕ := owf₀.boundE + e + 4
  obtain ⟨A, hA_ppt, decTQBF, hTQBF, hA_inv⟩ := exists_relInverter D candM s
  have hcut_eq : ∀ n : ℕ, D * Nat.size (n + 2) = owf₀.cut n := by
    intro n
    rw [nat_size_add_two_eq_log n]
    rfl
  let B_prev : ℕ := ((Finset.range r₀).sup fun k => (stageSeq k).m)
  obtain ⟨N_prev, hN_prev⟩ := exists_cut_ge_bound owf₀ B_prev
  obtain ⟨N_tail, hN_tail⟩ := eventually_tail_small s p
  obtain ⟨n, hn_ge, hn_hard⟩ := hp_hard A hA_ppt (max N_prev N_tail)
  have hn_prev : N_prev ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_tail : N_tail ≤ n := le_trans (le_max_right _ _) hn_ge
  have hsmall_stages : ∀ k < r₀, (stageSeq k).m ≤ owf₀.cut n := by
    intro k hk
    have h1 : (stageSeq k).m ≤ B_prev :=
      Finset.le_sup (f := fun k => (stageSeq k).m) (Finset.mem_range.mpr hk)
    exact h1.trans (hN_prev n hn_prev)
  let BadAt (r : ℕ) : Finset (BitString (s.eval n)) :=
    Finset.univ.filter fun x : BitString (s.eval n) =>
      queriesHitZ (stageSeq r).m (stageSeq r).z
        (OracleComp.queriesWith (languageOracle (oracleOf (F_before r)))
          (candM.detRunFalse (owf₀.clockAt n)
            (encPair encUnary encBits (n, List.ofFn x)))) = true
  let active : Finset ℕ :=
    (Finset.range (owf₀.clockAt n + 1)).filter fun r => r₀ ≤ r ∧ owf₀.cut n < (stageSeq r).m
  let Bad : Finset (BitString (s.eval n)) := active.biUnion BadAt
  let Good : Finset (BitString (s.eval n)) := Finset.univ \ Bad
  have hlenPair : ∀ x : BitString (s.eval n),
      (encPair encUnary encBits (n, List.ofFn x)).length = 2 * n + 1 + s.eval n := by
    intro x
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      List.length_ofFn]
  have hGood_match : ∀ x ∈ Good,
      tableSimFn decTQBF candM ((n, List.ofFn x), tableOfSet F_final D n) = g n (List.ofFn x) := by
    intro x hx
    have hx_notBad : x ∉ Bad := (Finset.mem_sdiff.mp hx).2
    rw [tableSimFn_eq decTQBF hTQBF candM n (List.ofFn x) (tableOfSet F_final D n),
      hlenPair x, ← hcandM_eval n (List.ofFn x), hlenPair x]
    change OracleComp.interpret (m := Id)
        (languageOracle (oracleOf {w | w ∈ tableOfSet F_final D n}))
        (candM.detRunFalse (owf₀.clockAt n) (encPair encUnary encBits (n, List.ofFn x))) =
      OracleComp.interpret (m := Id) (languageOracle (oracleOf F_final))
        (candM.detRunFalse (owf₀.clockAt n) (encPair encUnary encBits (n, List.ofFn x)))
    let comp := candM.detRunFalse (owf₀.clockAt n) (encPair encUnary encBits (n, List.ofFn x))
    let qs := OracleComp.queriesWith (languageOracle (oracleOf F_final)) comp
    by_contra hneq
    have hex_diff : ∃ q ∈ qs,
        languageOracle (oracleOf {w | w ∈ tableOfSet F_final D n}) q ≠
          languageOracle (oracleOf F_final) q := by
      by_contra hall
      push Not at hall
      exact hneq (OracleComp.interpret_id_congr _ _ comp hall).1
    have hex_idx : ∃ i, ∃ hi : i < qs.length,
        languageOracle (oracleOf {w | w ∈ tableOfSet F_final D n}) (qs[i]'hi) ≠
          languageOracle (oracleOf F_final) (qs[i]'hi) := by
      rcases hex_diff with ⟨q, hq, hqd⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      exact ⟨i, hi, hqd⟩
    let t := Nat.find hex_idx
    have ht_spec : ∃ ht : t < qs.length,
        languageOracle (oracleOf {w | w ∈ tableOfSet F_final D n}) (qs[t]'ht) ≠
          languageOracle (oracleOf F_final) (qs[t]'ht) := Nat.find_spec hex_idx
    rcases ht_spec with ⟨ht, htdiff⟩
    have ht_min : ∀ i (hi : i < t),
        languageOracle (oracleOf {w | w ∈ tableOfSet F_final D n}) (qs[i]'(hi.trans ht)) =
          languageOracle (oracleOf F_final) (qs[i]'(hi.trans ht)) := by
      intro i hi
      by_contra hbad
      have : i < t := hi
      exact (Nat.find_min hex_idx hi) ⟨hi.trans ht, hbad⟩
    have hqt_true : ∃ w, qs[t]'ht = ((), true :: w) ∧
        w ∈ F_final ∧ w ∉ tableOfSet F_final D n := by
      rcases hqeq : qs[t]'ht with ⟨⟨⟩, v⟩
      cases v with
      | nil =>
        simp [hqeq, languageOracle, oracleOf_eq] at htdiff
      | cons b w =>
        cases b
        · simp [hqeq, languageOracle, oracleOf_eq] at htdiff
        · refine ⟨w, rfl, ?_⟩
          by_cases hwF : w ∈ F_final
          · refine ⟨hwF, ?_⟩
            intro hwT
            simp only [hqeq, languageOracle, true_cons_mem_oracleOf, Set.mem_ofPred_eq,
              hwF, hwT, decide_true] at htdiff
            exact htdiff rfl
          · exfalso
            have hwT : w ∉ tableOfSet F_final D n := fun hmem => hwF (mem_tableOfSet_imp hmem).1
            simp only [hqeq, languageOracle, true_cons_mem_oracleOf, Set.mem_ofPred_eq,
              hwF, hwT, decide_false] at htdiff
            exact htdiff rfl
    rcases hqt_true with ⟨w, hqt_eq, hwF, hwnotT⟩
    obtain ⟨r, hwr⟩ := F_final_mem_unique_stage hwF
    have hw_len : w.length = 3 * (stageSeq r).m := length_of_mem_stageSlice hwr
    have hw_take : w.take (stageSeq r).m = List.ofFn (stageSeq r).z := take_of_mem_stageSlice hwr
    have hcut_lt : owf₀.cut n < (stageSeq r).m := by
      by_contra hle
      have hlen_le : w.length ≤ 3 * D * Nat.size (n + 2) := by
        rw [hw_len, mul_assoc, hcut_eq n]
        exact Nat.mul_le_mul_left 3 (by omega)
      exact hwnotT ((mem_tableOfSet_iff hlen_le).mpr hwF)
    have hr₀_le : r₀ ≤ r := by
      by_contra hlt
      exact absurd (hsmall_stages r (by omega)) (by omega)
    have hr_bound : r < owf₀.clockAt n + 1 := by
      have hqmem : ((), true :: w) ∈ qs := by
        rw [← hqt_eq]
        exact List.getElem_mem ht
      have hqlen := (candM.queries_bound_detRunFalse (languageOracle (oracleOf F_final))
        (owf₀.clockAt n) (encPair encUnary encBits (n, List.ofFn x))).2 ((), true :: w) hqmem
      simp only [List.length_cons, hw_len] at hqlen
      have hrm := stageSeq_m_ge_succ r
      omega
    have hagree_before : ∀ i (hi : i < min t qs.length),
        languageOracle (oracleOf (F_before r)) (qs[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _))) =
          languageOracle (oracleOf F_final) (qs[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _))) := by
      intro i hi
      have hit : i < t := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi_qs : i < qs.length := hit.trans ht
      have heqT := ht_min i hit
      rcases hqi : qs[i]'hi_qs with ⟨⟨⟩, v⟩
      cases v with
      | nil => simp [languageOracle, oracleOf_eq]
      | cons b u =>
        cases b
        · simp [languageOracle, oracleOf_eq]
        · by_cases huF : u ∈ F_final
          · have huT : u ∈ tableOfSet F_final D n := by
              by_contra hunot
              simp only [hqi, languageOracle, true_cons_mem_oracleOf, Set.mem_ofPred_eq,
                huF, hunot, decide_false, decide_true] at heqT
              cases heqT
            have hu_len : u.length ≤ 3 * D * Nat.size (n + 2) := (mem_tableOfSet_imp huT).2
            obtain ⟨r', hur'⟩ := F_final_mem_unique_stage huF
            have hur'_len : u.length = 3 * (stageSeq r').m := length_of_mem_stageSlice hur'
            have hlt_m : (stageSeq r').m < (stageSeq r).m := by
              rw [mul_assoc, hcut_eq n] at hu_len
              omega
            have hlt_idx : r' < r := by
              by_contra hle
              exact absurd (stageSeq_m_strictMono.monotone (by omega : r ≤ r')) (by omega)
            have hu_bef : u ∈ F_before r := Set.mem_iUnion.mpr ⟨⟨r', hlt_idx⟩, hur'⟩
            simp [languageOracle, true_cons_mem_oracleOf, huF, hu_bef]
          · have hu_nbef : u ∉ F_before r := by
              intro hmem
              rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
              exact huF (Set.mem_iUnion.mpr ⟨k.val, hk⟩)
            simp [languageOracle, true_cons_mem_oracleOf, huF, hu_nbef]
    have htake_eq := queriesWith_take_succ_congr
      (languageOracle (oracleOf F_final)) (languageOracle (oracleOf (F_before r)))
      comp t hagree_before
    have hmem_take : ((), true :: w) ∈ qs.take (t + 1) := by
      refine List.mem_iff_getElem.mpr ⟨t, by simp only [List.length_take]; omega, ?_⟩
      simp only [List.getElem_take]
      exact hqt_eq
    rw [← htake_eq] at hmem_take
    have hmem_bef : ((), true :: w) ∈
        OracleComp.queriesWith (languageOracle (oracleOf (F_before r))) comp :=
      List.mem_of_mem_take hmem_take
    have hhit : queriesHitZ (stageSeq r).m (stageSeq r).z
        (OracleComp.queriesWith (languageOracle (oracleOf (F_before r))) comp) = true :=
      queriesHitZ_of_mem hmem_bef hw_len hw_take
    have hx_in_Bad : x ∈ Bad := Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_bound, hr₀_le, hcut_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩⟩
    exact hx_notBad hx_in_Bad
  have hbad_bound :
      ((Finset.univ \ Good).card : ℝ) / (2 ^ (s.eval n) : ℝ) ≤ 1 / (8 * ((n + 2) ^ e : ℝ)) := by
    have hdiff_eq : Finset.univ \ Good = Bad := by
      ext x
      simp only [Good, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rw [hdiff_eq]
    have hcard_le : (Bad.card : ℝ) ≤ ∑ r ∈ active, ((BadAt r).card : ℝ) := by
      have hnat : Bad.card ≤ ∑ r ∈ active, (BadAt r).card := Finset.card_biUnion_le
      calc (Bad.card : ℝ) ≤ ((∑ r ∈ active, (BadAt r).card : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = ∑ r ∈ active, ((BadAt r).card : ℝ) := by push_cast; rfl
    have h2sPos : (0 : ℝ) < (2 ^ (s.eval n) : ℝ) := by positivity
    calc (Bad.card : ℝ) / (2 ^ (s.eval n) : ℝ)
        ≤ (∑ r ∈ active, ((BadAt r).card : ℝ)) / (2 ^ (s.eval n) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le h2sPos.le
      _ = ∑ r ∈ active, (((BadAt r).card : ℝ) / (2 ^ (s.eval n) : ℝ)) := Finset.sum_div _ _ _
      _ ≤ ∑ r ∈ active, (1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ e : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hmem := Finset.mem_filter.mp hr
          exact (stageSeq_avoid_of_eq hmem.2.1 hr₀ n hmem.2.2).le
      _ ≤ ∑ r ∈ Finset.range (owf₀.clockAt n + 1),
            (1 / (8 * (2 ^ (r + 1) : ℝ) * ((n + 2) ^ e : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ = (1 / (8 * ((n + 2) ^ e : ℝ))) *
            ∑ r ∈ Finset.range (owf₀.clockAt n + 1), (1 / 2 : ℝ) ^ (r + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [one_div_pow]
          ring
      _ ≤ (1 / (8 * ((n + 2) ^ e : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_one _) (by positivity)
      _ = 1 / (8 * ((n + 2) ^ e : ℝ)) := mul_one _
  have hinv_ge := (hA_inv F_final g n Good hGood_match)
  let pR : ℝ := (p.eval n : ℕ)
  have hpPosR : (0 : ℝ) < pR := Nat.cast_pos.mpr (hp_pos n)
  have hpeR : pR ≤ ((n + 2) ^ e : ℝ) := by
    have hnat : ((p.eval n : ℕ) : ℝ) ≤ (((n + 2) ^ e : ℕ) : ℝ) := Nat.cast_le.mpr (he n)
    push_cast at hnat
    exact hnat
  have hnePos : (0 : ℝ) < ((n + 2) ^ e : ℝ) := by positivity
  have hpart1 : 2 * (((Finset.univ \ Good).card : ℝ) / (2 ^ (s.eval n) : ℝ)) ≤
      1 / (4 * pR) := by
    calc 2 * (((Finset.univ \ Good).card : ℝ) / (2 ^ (s.eval n) : ℝ))
        ≤ 2 * (1 / (8 * ((n + 2) ^ e : ℝ))) := by linarith [hbad_bound]
      _ = 1 / (4 * ((n + 2) ^ e : ℝ)) := by ring
      _ ≤ 1 / (4 * pR) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [hpeR]
  have hpart2 : ((s.eval n : ℕ) : ℝ) / (2 ^ (n + 5) : ℝ) ≤ 1 / (4 * pR) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 4 * s.eval n * p.eval n ≤ 2 ^ (n + 5) := hN_tail n hn_tail
    have hr : ((4 * s.eval n * p.eval n : ℕ) : ℝ) ≤ ((2 ^ (n + 5) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hr
    change 4 * ((s.eval n : ℕ) : ℝ) * pR ≤ (2 ^ (n + 5) : ℝ) at hr
    linarith
  have h1 : 1 - 1 / (2 * pR) ≤
      invertSuccessProb (g n) (s.eval n)
        (fun y => runWithLanguageOracle (oracleOf F_final) (A (n, y))) := by
    have hsum12 : 1 / (4 * pR) + 1 / (4 * pR) = 1 / (2 * pR) := by field_simp; ring
    linarith [hinv_ge, hpart1, hpart2, hsum12]
  have h2 : 1 / pR ≤ 1 / (2 * pR) := by
    change 1 / ((p.eval n : ℕ) : ℝ) ≤ _ at hn_hard
    linarith [hn_hard, h1]
  rw [div_le_div_iff₀ hpPosR (by positivity)] at h2
  linarith

/-- **Theorem 12**: There exists an oracle `O` relative to which an auxiliary-input one-way
function exists (`IsRelAIOWF O f`), whereas no infinitely-often one-way function exists
(`¬ ∃ s l g, IsRelIOOneWayFunction O s l g`). -/
theorem theorem_12 :
    ∃ O : Set (List Bool),
      (∃ f : RelAuxInputFunction O, IsRelAIOWF O f) ∧
      ¬ ∃ s l g, IsRelIOOneWayFunction O s l g :=
  ⟨oracleOf F_final, ⟨relAIOWF F_final, relAIOWF_isRelAIOWF⟩, not_exists_isRelIOOneWayFunction⟩

end Papers.lipics_itcs_2021_29
