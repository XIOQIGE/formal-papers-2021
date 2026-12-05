module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.RE
public import Papers.arxiv_2111_15420.BlockAutomaton
public import Papers.arxiv_2111_15420.BlockAutomatonPCP
public import Papers.arxiv_2111_15420.RationalRelationUndecidable
public import Papers.arxiv_2111_15420.ZTransducer
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Reduce

/-!
# Undecidability of inclusion for `Z`-transducers

This module formalizes Corollary 2.3 (`\label{lemma:1}`, `main.tex:459-496`) of Vesa Halava,
*Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`):

- Deterministic `Z`-transducer `detZOfPCP` recognizing `χ(L₀)` (`main.tex:486-491`).
- Complete nondeterministic `Z`-transducer `nondetZOfPCP` recognizing `χ(L_u ∪ L_v)` via
  `BlockAutomaton.compile` and `ZTransducer.complete` (`main.tex:479-486`).
- Undecidability of `O(C) ⊆ O(D)` for deterministic `C` and nondeterministic complete `D`
  (`not_computablePred_zTransducer_subset`).

## Main definitions

- `Papers.arxiv_2111_15420.detZRaw`, `Papers.arxiv_2111_15420.detZOfPCP`: deterministic
  `Z`-transducer recognizing `χ(L₀)`.
- `Papers.arxiv_2111_15420.nondetZRaw`, `Papers.arxiv_2111_15420.nondetZOfPCP`: complete
  nondeterministic `Z`-transducer recognizing `χ(L_u ∪ L_v)`.

## Main results

- `Papers.arxiv_2111_15420.pcpToZTransducers_init_ne_final`: `C.init ≠ C.final` and
  `D.init ≠ D.final` for every PCP instance (used in Section 3).
- `Papers.arxiv_2111_15420.pcpToZTransducers_subset_iff`: `O(C) ⊆ O(D) ↔ ¬ Solvable P`.
- `Papers.arxiv_2111_15420.not_computablePred_zTransducer_subset`: Corollary 2.3.
-/

public section

namespace Papers.arxiv_2111_15420

open Cslib.PostCorrespondence

/-! ### Deterministic `Z`-transducer for `χ(L₀)` (`main.tex:486-491`) -/

/-- State stride per phase in the deterministic `Z`-transducer for `χ(L₀)`. -/
def detStride (k n : ℕ) : ℕ :=
  k + n + 4

/-- Final state index of `detZRaw k n`. -/
def detFinal (k n : ℕ) : ℕ :=
  3 * detStride k n

/-- Garbage state index of `detZRaw k n`. -/
def detGarbage (k n : ℕ) : ℕ :=
  3 * detStride k n + 1

/-- Output and next state when closing a codeword `1 0^j 1` in phase `p ∈ {0, 1, 2}` of
`detZRaw k n`. -/
def detCloseStep (k n p j : ℕ) : ZOutput × ℕ :=
  if p ≤ 1 ∧ k + 2 ≤ j ∧ j < k + 2 + n then
    (ZOutput.one, detStride k n)
  else if 1 ≤ p ∧ (j = k ∨ j = k + 1) then
    (ZOutput.two, 2 * detStride k n)
  else
    (ZOutput.one, detGarbage k n)

/-- Step function for the deterministic `Z`-transducer recognizing `χ(L₀)`. -/
def detStep (k n q : ℕ) (a : Bool) : ZOutput × ℕ :=
  let s := detStride k n
  let M := k + n + 2
  if q < 3 * s then
    let p := q / s
    let r := q % s
    if r = 0 then
      if a then (ZOutput.two, p * s + 1)
      else if p = 2 then (ZOutput.one, detFinal k n)
      else (ZOutput.one, detGarbage k n)
    else
      let j := r - 1
      if a then detCloseStep k n p j
      else if j < M then (ZOutput.one, p * s + 1 + (j + 1))
      else (ZOutput.one, detGarbage k n)
  else
    (ZOutput.one, detGarbage k n)

/-- Raw deterministic `Z`-transducer recognizing `χ(L₀(n))` with coding parameter `k`. -/
def detZRaw (k n : ℕ) : ZTransducer :=
  ZTransducer.ofStepFun (3 * detStride k n + 2) 0 (detFinal k n) (detStep k n)

/-- `detZRaw k n` is deterministic. -/
theorem detZRaw_isDeterministic (k n : ℕ) : (detZRaw k n).IsDeterministic := by
  apply ZTransducer.ofStepFun_isDeterministic
  · simp [detStride]
  · simp [detFinal]
  · intro q hq _ a
    dsimp only [detStep]
    split_ifs with h1 h2 h3 h4
    · have hp : q / detStride k n < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hmul : q / detStride k n * detStride k n ≤ 2 * detStride k n :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [detStride] at *; omega
    · simp only [detFinal]; omega
    · simp only [detGarbage]; omega
    · dsimp only [detCloseStep]
      split_ifs <;> simp only [detGarbage, detStride] <;> omega
    · have hp : q / detStride k n < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hmul : q / detStride k n * detStride k n ≤ 2 * detStride k n :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [detStride] at *; omega
    · simp only [detGarbage]; omega
    · simp only [detGarbage]; omega

private theorem detZRaw_run_from_garbage {k n q₁ q₂ m : ℕ} {w : List Bool}
    (h : (detZRaw k n).Run q₁ w m q₂) (hq : q₁ = detGarbage k n) :
    q₂ = detGarbage k n := by
  induction h with
  | nil _ => exact hq
  | @cons _ _ _ a _ _ _ htr _ ih =>
    subst hq
    rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff] at htr
    have hstep : detStep k n (detGarbage k n) a = (ZOutput.one, detGarbage k n) := by
      simp [detStep, detGarbage]
    have hbp := htr.2.2
    rw [hstep, Prod.mk.injEq] at hbp
    exact ih hbp.2

private theorem detZRaw_run_zeros {k n p : ℕ} (hp : p < 3) :
    ∀ (j m₀ : ℕ), j + m₀ ≤ k + n + 2 →
      (detZRaw k n).Run (p * detStride k n + 1 + j) (List.replicate m₀ false) m₀
        (p * detStride k n + 1 + (j + m₀)) := by
  intro j m₀
  induction m₀ generalizing j with
  | zero =>
    intro _; simpa using ZTransducer.Run.nil (T := detZRaw k n) _
  | succ m₀ ih =>
    intro hle
    have hs : detStride k n = k + n + 4 := rfl
    have hq : p * detStride k n + 1 + j < 3 * detStride k n := by
      have hp2 : p ≤ 2 := by omega
      have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
      omega
    have hdiv : (p * detStride k n + 1 + j) / detStride k n = p := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (p * detStride k n + 1 + j) % detStride k n = 1 + j := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have htr : (p * detStride k n + 1 + j, false, ZOutput.one,
        p * detStride k n + 1 + (j + 1)) ∈ (detZRaw k n).transitions := by
      rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff]
      refine ⟨by omega, by simp [detFinal]; omega, ?_⟩
      simp only [detStep, hq, ↓reduceIte, hdiv, hmod, show (1 + j ≠ 0) by omega,
        Bool.false_eq_true, Nat.add_sub_cancel_left, show j < k + n + 2 by omega]
    have hrest := ih (j + 1) (by omega)
    have hstep := ZTransducer.Run.cons htr hrest
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 m₀] using hstep

private theorem detZRaw_run_deltaCode {k n p σ : ℕ} (hp : p < 3)
    (hσ : σ < n + 2) :
    let res := detCloseStep k n p (k + σ)
    (detZRaw k n).Run (p * detStride k n) (deltaCode k σ)
      (k + σ + 2 + res.1.len) res.2 := by
  intro res
  have hs : detStride k n = k + n + 4 := rfl
  have hq0 : p * detStride k n < 3 * detStride k n := by
    have hp2 : p ≤ 2 := by omega
    have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
    omega
  have hdiv0 : (p * detStride k n) / detStride k n = p :=
    Nat.mul_div_cancel p (by omega)
  have hmod0 : (p * detStride k n) % detStride k n = 0 :=
    Nat.mul_mod_left p (detStride k n)
  have hopen : (p * detStride k n, true, ZOutput.two, p * detStride k n + 1) ∈
      (detZRaw k n).transitions := by
    rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff]
    refine ⟨by omega, by simp [detFinal]; omega, ?_⟩
    simp [detStep, hq0, hdiv0, hmod0]
  have hzeros := detZRaw_run_zeros (k := k) (n := n) hp 0 (k + σ) (by omega)
  have hqend : p * detStride k n + 1 + (k + σ) < 3 * detStride k n := by
    have hp2 : p ≤ 2 := by omega
    have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
    omega
  have hdivend : (p * detStride k n + 1 + (k + σ)) / detStride k n = p := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmodend : (p * detStride k n + 1 + (k + σ)) % detStride k n = 1 + (k + σ) := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hclose : (p * detStride k n + 1 + (k + σ), true, res.1, res.2) ∈
      (detZRaw k n).transitions := by
    rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff]
    refine ⟨by omega, by simp [detFinal]; omega, ?_⟩
    simp only [detStep, hqend, ↓reduceIte, hdivend, hmodend, show 1 + (k + σ) ≠ 0 by omega,
      Nat.add_sub_cancel_left]
    rfl
  have htail : (detZRaw k n).Run (p * detStride k n + 1 + (k + σ)) [true] res.1.len res.2 := by
    simpa using ZTransducer.Run.cons hclose (ZTransducer.Run.nil res.2)
  have hmid := (by simpa using hzeros :
    (detZRaw k n).Run (p * detStride k n + 1) (List.replicate (k + σ) false) (k + σ)
      (p * detStride k n + 1 + (k + σ))).append htail
  have hfull := ZTransducer.Run.cons hopen hmid
  have hlen : ZOutput.two.len + (k + σ + res.1.len) = k + σ + 2 + res.1.len := by
    simp only [ZOutput.len_two]; omega
  rw [hlen] at hfull
  simpa only [deltaCode_eq, List.cons_append] using hfull

private theorem detZRaw_accept_from_zero {k n p j m : ℕ} {w : List Bool}
    (hp : p < 3) (hj : j ≤ k + n + 2)
    (h : (detZRaw k n).Run (p * detStride k n + 1 + j) w m (detFinal k n)) :
    ∃ (d : ℕ) (w' : List Bool) (m' : ℕ),
      j + d ≤ k + n + 2 ∧
      w = List.replicate d false ++ true :: w' ∧
      let res := detCloseStep k n p (j + d)
      m = d + res.1.len + m' ∧
      (detZRaw k n).Run res.2 w' m' (detFinal k n) := by
  induction w generalizing j m with
  | nil =>
    generalize hq : p * detStride k n + 1 + j = q at h
    cases h with
    | nil =>
      have : p * detStride k n + 1 + j < detFinal k n := by
        have hp2 : p ≤ 2 := by omega
        have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
        simp only [detFinal, detStride] at *; omega
      omega
  | cons a w ih =>
    generalize hq : p * detStride k n + 1 + j = q at h
    cases h with
    | cons htr hrest =>
      rename_i q₁ b m₁
      subst hq
      have hs : detStride k n = k + n + 4 := rfl
      have hq : p * detStride k n + 1 + j < 3 * detStride k n := by
        have hp2 : p ≤ 2 := by omega
        have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
        omega
      have hdiv : (p * detStride k n + 1 + j) / detStride k n = p := by
        rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (p * detStride k n + 1 + j) % detStride k n = 1 + j := by
        rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff] at htr
      have hbp := htr.2.2
      simp only [detStep, hq, ↓reduceIte, hdiv, hmod, show 1 + j ≠ 0 by omega,
        Nat.add_sub_cancel_left] at hbp
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbp
        by_cases hjlt : j < k + n + 2
        · simp only [hjlt, ↓reduceIte, Prod.mk.injEq] at hbp
          rcases hbp with ⟨rfl, rfl⟩
          rcases ih (by omega) hrest with ⟨d, w', m', hd, rfl, hm, hr⟩
          refine ⟨d + 1, w', m', by omega, by simp [List.replicate_succ], ?_, ?_⟩
          · have hadd : j + (d + 1) = j + 1 + d := by omega
            simp only [hadd, ZOutput.len_one] at hm ⊢; omega
          · have hadd : j + (d + 1) = j + 1 + d := by omega
            simpa only [hadd] using hr
        · simp only [hjlt, ↓reduceIte, Prod.mk.injEq] at hbp
          rcases hbp with ⟨-, rfl⟩
          have hgarb := detZRaw_run_from_garbage hrest rfl
          simp only [detFinal, detGarbage] at hgarb; omega
      · simp only [↓reduceIte] at hbp
        have hb : b = (detCloseStep k n p j).1 := congrArg Prod.fst hbp
        have hq₁ : q₁ = (detCloseStep k n p j).2 := congrArg Prod.snd hbp
        subst hb; subst hq₁
        exact ⟨0, w, m₁, by omega, rfl, by simp, hrest⟩

private theorem detZRaw_accept_from_phase {k n : ℕ} :
    ∀ (w : List Bool) (p m : ℕ), p < 3 →
      (detZRaw k n).Run (p * detStride k n) w m (detFinal k n) →
      (p = 0 → (w, cPow m) ∈ chiPair k '' langL0 n) ∧
      (p = 1 → ∃ (idxs : List ℕ) (v : List Bool), (∀ α ∈ idxs, α < n) ∧ v ≠ [] ∧
        w = (idxs.map idxSym ++ encodeWord v).flatMap (deltaCode k) ++ [false] ∧
        m = (idxs.length + 2 * v.length) + w.length) ∧
      (p = 2 → ∃ v : List Bool,
        w = (encodeWord v).flatMap (deltaCode k) ++ [false] ∧
        m = (2 * v.length) + w.length) := by
  suffices h : ∀ (nlen : ℕ) (w : List Bool), w.length = nlen → ∀ (p m : ℕ), p < 3 →
      (detZRaw k n).Run (p * detStride k n) w m (detFinal k n) →
      (p = 0 → (w, cPow m) ∈ chiPair k '' langL0 n) ∧
      (p = 1 → ∃ (idxs : List ℕ) (v : List Bool), (∀ α ∈ idxs, α < n) ∧ v ≠ [] ∧
        w = (idxs.map idxSym ++ encodeWord v).flatMap (deltaCode k) ++ [false] ∧
        m = (idxs.length + 2 * v.length) + w.length) ∧
      (p = 2 → ∃ v : List Bool,
        w = (encodeWord v).flatMap (deltaCode k) ++ [false] ∧
        m = (2 * v.length) + w.length) from fun w => h w.length w rfl
  intro nlen
  induction nlen using Nat.strongRecOn with
  | ind nlen ih =>
    intro w hnlen p m hp hrun
    have hstep : ∀ q, q = p * detStride k n → (detZRaw k n).Run q w m (detFinal k n) →
        (p = 2 ∧ w = [false] ∧ m = 1) ∨
        (∃ (σ : ℕ) (w' : List Bool) (m' : ℕ),
          w = deltaCode k σ ++ w' ∧
          ((p ≤ 1 ∧ 2 ≤ σ ∧ σ < n + 2 ∧ m = (deltaCode k σ).length + 1 + m' ∧
            (detZRaw k n).Run (1 * detStride k n) w' m' (detFinal k n)) ∨
           (1 ≤ p ∧ σ < 2 ∧ m = (deltaCode k σ).length + 2 + m' ∧
            (detZRaw k n).Run (2 * detStride k n) w' m' (detFinal k n)))) := by
      intro q hq hrun'
      cases hrun' with
      | nil =>
        have : p * detStride k n < detFinal k n := by
          have hp2 : p ≤ 2 := by omega
          have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
          simp only [detFinal, detStride] at *; omega
        omega
      | cons htr hrest =>
        rename_i q₁ a b w₁ m₁
        subst hq
        have hs : detStride k n = k + n + 4 := rfl
        have hq0 : p * detStride k n < 3 * detStride k n := by
          have hp2 : p ≤ 2 := by omega
          have hmul : p * detStride k n ≤ 2 * detStride k n := Nat.mul_le_mul_right _ hp2
          omega
        have hdiv0 : (p * detStride k n) / detStride k n = p := Nat.mul_div_cancel p (by omega)
        have hmod0 : (p * detStride k n) % detStride k n = 0 := Nat.mul_mod_left p _
        rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff] at htr
        have hbp := htr.2.2
        simp only [detStep, hq0, ↓reduceIte, hdiv0, hmod0] at hbp
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbp
          by_cases hp2 : p = 2
          · simp only [hp2, ↓reduceIte, Prod.mk.injEq] at hbp
            rcases hbp with ⟨rfl, rfl⟩
            have hfin := (by simpa [detZRaw] using hrest :
              (detZRaw k n).Run (detZRaw k n).final w₁ m₁ (detFinal k n)).of_final
              ((ZTransducer.isDeterministic_iff _).mp (detZRaw_isDeterministic k n)).1
            exact Or.inl ⟨hp2, by simp [hfin.1], by simp [hfin.2.1]⟩
          · simp only [hp2, ↓reduceIte, Prod.mk.injEq] at hbp
            rcases hbp with ⟨-, rfl⟩
            have hgarb := detZRaw_run_from_garbage hrest rfl
            simp only [detFinal, detGarbage] at hgarb; omega
        · simp only [↓reduceIte, Prod.mk.injEq] at hbp
          rcases hbp with ⟨rfl, rfl⟩
          rcases detZRaw_accept_from_zero hp (by omega)
              (by simpa using hrest :
                (detZRaw k n).Run (p * detStride k n + 1 + 0) w₁ m₁ (detFinal k n)) with
            ⟨d, w', m', hd, rfl, hm₁, hr⟩
          simp only [Nat.zero_add] at hd hm₁ hr
          dsimp only [detCloseStep] at hm₁ hr
          split_ifs at hm₁ hr with hc1 hc2
          · refine Or.inr ⟨d - k, w', m', ?_, Or.inl ⟨hc1.1, by omega, by omega, ?_, ?_⟩⟩
            · simp [deltaCode_eq, show k + (d - k) = d by omega]
            · simp only [length_deltaCode, ZOutput.len_one, ZOutput.len_two] at hm₁ ⊢; omega
            · simpa using hr
          · refine Or.inr ⟨d - k, w', m', ?_, Or.inr ⟨hc2.1, by omega, ?_, hr⟩⟩
            · simp [deltaCode_eq, show k + (d - k) = d by omega]
            · simp only [length_deltaCode, ZOutput.len_two] at hm₁ ⊢; omega
          · have hgarb := detZRaw_run_from_garbage hr rfl
            simp only [detFinal, detGarbage] at hgarb; omega
    have hdecomp := hstep (p * detStride k n) rfl hrun
    refine ⟨?_, ?_, ?_⟩
    · intro hp0; subst hp0
      rcases hdecomp with ⟨h02, -, -⟩ | ⟨σ, w', m', rfl, hbr⟩
      · omega
      · rcases hbr with ⟨-, hσ2, hσlt, hm, hr1⟩ | ⟨h10, -⟩
        · have hw'lt : w'.length < nlen := by
            subst hnlen; simp [length_deltaCode]
          rcases (ih w'.length hw'lt w' rfl 1 m' (by omega) hr1).2.1 rfl with
            ⟨idxs, v, hlt, hv, rfl, hm'⟩
          refine ⟨(((σ - 2) :: idxs).map idxSym ++ encodeWord v,
            cPow (((σ - 2) :: idxs).length + 2 * v.length)),
            (mem_langL0_iff n _ _).mpr ⟨(σ - 2) :: idxs, v, List.cons_ne_nil _ _, ?_, hv, rfl, rfl⟩,
            ?_⟩
          · intro α hα
            rcases List.mem_cons.mp hα with rfl | hα'
            · omega
            · exact hlt α hα'
          · rw [chiPair_eq]
            simp only [Prod.mk.injEq, List.map_cons, List.cons_append, List.flatMap_cons,
              List.append_assoc, show idxSym (σ - 2) = σ by rw [idxSym_eq]; omega, true_and,
              length_cPow, List.length_cons, List.length_append, List.length_nil, length_deltaCode]
            simp only [length_deltaCode, List.length_append, List.length_singleton] at hm hm'
            congr 1; omega
        · omega
    · intro hp1; subst hp1
      rcases hdecomp with ⟨h12, -, -⟩ | ⟨σ, w', m', rfl, hbr⟩
      · omega
      · rcases hbr with ⟨-, hσ2, hσlt, hm, hr1⟩ | ⟨-, hσlt, hm, hr2⟩
        · have hw'lt : w'.length < nlen := by
            subst hnlen; simp [length_deltaCode]
          rcases (ih w'.length hw'lt w' rfl 1 m' (by omega) hr1).2.1 rfl with
            ⟨idxs, v, hlt, hv, rfl, hm'⟩
          refine ⟨(σ - 2) :: idxs, v, ?_, hv, ?_, ?_⟩
          · intro α hα
            rcases List.mem_cons.mp hα with rfl | hα'
            · omega
            · exact hlt α hα'
          · simp [show idxSym (σ - 2) = σ by rw [idxSym_eq]; omega, List.append_assoc]
          · simp only [List.length_cons, List.length_append, length_deltaCode] at hm hm' ⊢; omega
        · have hw'lt : w'.length < nlen := by
            subst hnlen; simp [length_deltaCode]
          rcases (ih w'.length hw'lt w' rfl 2 m' (by omega) hr2).2.2 rfl with ⟨v, rfl, hm'⟩
          let b : Bool := decide (σ = 1)
          have hb : encodeBit b = σ := by
            have : σ = 0 ∨ σ = 1 := by omega
            rcases this with rfl | rfl <;> simp [b]
          refine ⟨[], b :: v, by simp, List.cons_ne_nil _ _, ?_, ?_⟩
          · simp [hb, List.append_assoc]
          · simp only [List.length_nil, List.length_cons, List.length_append,
              length_deltaCode] at hm hm' ⊢; omega
    · intro hp2; subst hp2
      rcases hdecomp with ⟨-, rfl, rfl⟩ | ⟨σ, w', m', rfl, hbr⟩
      · exact ⟨[], by simp, by simp⟩
      · rcases hbr with ⟨h21, -⟩ | ⟨-, hσlt, hm, hr2⟩
        · omega
        · have hw'lt : w'.length < nlen := by
            subst hnlen; simp [length_deltaCode]
          rcases (ih w'.length hw'lt w' rfl 2 m' (by omega) hr2).2.2 rfl with ⟨v, rfl, hm'⟩
          let b : Bool := decide (σ = 1)
          have hb : encodeBit b = σ := by
            have : σ = 0 ∨ σ = 1 := by omega
            rcases this with rfl | rfl <;> simp [b]
          refine ⟨b :: v, ?_, ?_⟩
          · simp [hb, List.append_assoc]
          · simp only [List.length_cons, List.length_append, length_deltaCode] at hm hm' ⊢; omega

/-- `detZRaw k n` recognizes exactly `χ(L₀(n))` (`main.tex:486-491`). -/
theorem relation_detZRaw (k n : ℕ) :
    (detZRaw k n).relation = chiPair k '' langL0 n := by
  ext ⟨w, y⟩
  rw [ZTransducer.mem_relation_iff]
  constructor
  · intro hrun
    rw [eq_cPow_length_public y]
    exact (detZRaw_accept_from_phase w 0 y.length (by omega)
      (by simpa [detZRaw] using hrun)).1 rfl
  · rintro ⟨⟨v₀, y₀⟩, hv₀, heq⟩
    rw [chiPair_eq] at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [length_cPow]
    rcases (mem_langL0_iff n v₀ y₀).mp hv₀ with ⟨idxs, v, hne, hlt, hv, rfl, rfl⟩
    simp only [length_cPow]
    have hrunIdx : ∀ (l : List ℕ) (p : ℕ), p ≤ 1 → l ≠ [] → (∀ α ∈ l, α < n) →
        (detZRaw k n).Run (p * detStride k n) (l.map idxSym |>.flatMap (deltaCode k))
          (l.length + (l.map idxSym |>.flatMap (deltaCode k)).length) (1 * detStride k n) := by
      intro l
      induction l with
      | nil => intro _ _ hne; exact absurd rfl hne
      | cons α l ih =>
        intro p hp _ hltl
        have hα : α < n := hltl α List.mem_cons_self
        have hstep := detZRaw_run_deltaCode (k := k) (n := n) (p := p) (σ := idxSym α)
          (by omega) (by rw [idxSym_eq]; omega)
        have hres : detCloseStep k n p (k + idxSym α) = (ZOutput.one, 1 * detStride k n) := by
          have hc : p ≤ 1 ∧ k + 2 ≤ k + (2 + α) ∧ k + (2 + α) < k + 2 + n :=
            ⟨hp, by omega, by omega⟩
          dsimp only [detCloseStep]
          rw [idxSym_eq]
          simp [hc]
        rw [hres] at hstep
        cases l with
        | nil =>
          simpa [Nat.add_comm] using hstep
        | cons β l' =>
          have hrest := ih 1 (by omega) (List.cons_ne_nil _ _)
            (fun γ hγ => hltl γ (List.mem_cons_of_mem _ hγ))
          have hcomb := hstep.append hrest
          have hlen : k + idxSym α + 2 + ZOutput.one.len +
              ((β :: l').length + ((β :: l').map idxSym |>.flatMap (deltaCode k)).length) =
              (α :: β :: l').length +
                ((α :: β :: l').map idxSym |>.flatMap (deltaCode k)).length := by
            simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.length_append,
              length_deltaCode, ZOutput.len_one]
            omega
          rw [hlen] at hcomb
          simpa using hcomb
    have hrunBits : ∀ (l : List Bool) (p : ℕ), 1 ≤ p → p ≤ 2 → l ≠ [] →
        (detZRaw k n).Run (p * detStride k n) ((encodeWord l).flatMap (deltaCode k))
          (2 * l.length + ((encodeWord l).flatMap (deltaCode k)).length) (2 * detStride k n) := by
      intro l
      induction l with
      | nil => intro _ _ _ hne; exact absurd rfl hne
      | cons b l ih =>
        intro p hp1 hp2 _
        have hb : encodeBit b < 2 := by cases b <;> simp
        have hstep := detZRaw_run_deltaCode (k := k) (n := n) (p := p) (σ := encodeBit b)
          (by omega) (by omega)
        have hres : detCloseStep k n p (k + encodeBit b) = (ZOutput.two, 2 * detStride k n) := by
          cases b <;> simp [detCloseStep, hp1]
        rw [hres] at hstep
        cases l with
        | nil =>
          simpa [Nat.add_comm] using hstep
        | cons b' l' =>
          have hrest := ih 2 (by omega) (by omega) (List.cons_ne_nil _ _)
          have hcomb := hstep.append hrest
          have hlen : k + encodeBit b + 2 + ZOutput.two.len +
              (2 * (b' :: l').length + ((encodeWord (b' :: l')).flatMap (deltaCode k)).length) =
              2 * (b :: b' :: l').length +
                ((encodeWord (b :: b' :: l')).flatMap (deltaCode k)).length := by
            simp only [encodeWord_cons, List.flatMap_cons, List.length_cons,
              List.length_append, length_deltaCode, ZOutput.len_two]
            omega
          rw [hlen] at hcomb
          simpa using hcomb
    have hclose0 : (2 * detStride k n, false, ZOutput.one, detFinal k n) ∈
        (detZRaw k n).transitions := by
      have hs : detStride k n = k + n + 4 := rfl
      have hq : 2 * detStride k n < 3 * detStride k n := by omega
      have hdiv : (2 * detStride k n) / detStride k n = 2 := Nat.mul_div_cancel 2 (by omega)
      have hmod : (2 * detStride k n) % detStride k n = 0 := Nat.mul_mod_left 2 _
      rw [detZRaw, ZTransducer.mem_transitions_ofStepFun_iff]
      refine ⟨by omega, by simp [detFinal]; omega, ?_⟩
      simp [detStep, hq, hdiv, hmod]
    have h1 := hrunIdx idxs 0 (by omega) hne hlt
    have h2 := hrunBits v 1 (by omega) (by omega) hv
    have h3 : (detZRaw k n).Run (2 * detStride k n) [false] 1 (detFinal k n) := by
      simpa using ZTransducer.Run.cons hclose0 (ZTransducer.Run.nil (detFinal k n))
    have hfull := (h1.append h2).append h3
    have hlen : idxs.length + (List.map idxSym idxs |>.flatMap (deltaCode k)).length +
        (2 * v.length + ((encodeWord v).flatMap (deltaCode k)).length) + 1 =
        idxs.length + 2 * v.length +
          ((List.map idxSym idxs ++ encodeWord v).flatMap (deltaCode k) ++ [false]).length := by
      simp only [List.flatMap_append, List.length_append, List.length_singleton]
      omega
    rw [hlen] at hfull
    simpa [detZRaw, List.flatMap_append, List.append_assoc] using hfull

/-! ### Full PCP → `Z`-transducer reduction and Corollary 2.3 -/

/-- The raw complete nondeterministic `Z`-transducer for `χ(L_u ∪ L_v)` from a PCP instance. -/
def nondetZRaw (P : List (Domino Bool)) : ZTransducer :=
  let P' := sanitizePCP P
  let k := codingParam P'
  let stride := k + P'.length + 3
  let A := (baOfWords (P'.map Domino.top)).union (baOfWords (P'.map Domino.bottom))
  (A.compile k stride).complete

private theorem baPCP_isValid (P : List (Domino Bool)) :
    let P' := sanitizePCP P
    let k := codingParam P'
    let stride := k + P'.length + 3
    ((baOfWords (P'.map Domino.top)).union (baOfWords (P'.map Domino.bottom))).IsValid
      k stride := by
  intro P' k stride
  have hk : 1 ≤ k := one_le_codingParam P'
  have htop : ∀ u ∈ P'.map Domino.top, u.length < k := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, hd, rfl⟩
    exact (length_lt_codingParam hd).1
  have hbot : ∀ u ∈ P'.map Domino.bottom, u.length < k := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, hd, rfl⟩
    exact (length_lt_codingParam hd).2
  exact BlockAutomaton.isValid_union
    (isValid_baOfWords hk htop (by simp [stride]))
    (isValid_baOfWords hk hbot (by simp [stride]))

/-- `nondetZRaw P` is complete. -/
theorem nondetZRaw_isComplete (P : List (Domino Bool)) : (nondetZRaw P).IsComplete :=
  ZTransducer.complete_isComplete (BlockAutomaton.compile_isWellFormed (baPCP_isValid P))

/-- Deterministic `Z`-transducer `C` recognizing `χ(L₀)` for a PCP instance `P`. -/
def detZOfPCP (P : List (Domino Bool)) : DetZTransducer :=
  let P' := sanitizePCP P
  ⟨detZRaw (codingParam P') P'.length, detZRaw_isDeterministic _ _⟩

/-- Complete nondeterministic `Z`-transducer `D` recognizing `χ(L_u ∪ L_v)` for `P`. -/
def nondetZOfPCP (P : List (Domino Bool)) : CompleteZTransducer :=
  ⟨nondetZRaw P, nondetZRaw_isComplete P⟩

/-- Both `detZOfPCP P` and `nondetZOfPCP P` have distinct initial and final states. -/
theorem pcpToZTransducers_init_ne_final (P : List (Domino Bool)) :
    (detZOfPCP P).toZTransducer.init ≠ (detZOfPCP P).toZTransducer.final ∧
    (nondetZOfPCP P).toZTransducer.init ≠ (nondetZOfPCP P).toZTransducer.final := by
  constructor
  · simp [detZOfPCP, detZRaw, detFinal, detStride]
  · simp only [nondetZOfPCP, nondetZRaw, ZTransducer.complete_init, ZTransducer.complete_final,
      BlockAutomaton.compile_init, BlockAutomaton.compile_final]
    exact ne_of_lt ((BlockAutomaton.isValid_iff _ _ _).mp (baPCP_isValid P)).1

/-- Correctness of the `Z`-transducer reduction (`main.tex:493-495`):
`O(detZOfPCP P) ⊆ O(nondetZOfPCP P) ↔ ¬ Solvable P`. -/
theorem pcpToZTransducers_subset_iff (P : List (Domino Bool)) :
    (detZOfPCP P).toZTransducer.relation ⊆ (nondetZOfPCP P).toZTransducer.relation ↔
      ¬ Solvable P := by
  set P' := sanitizePCP P
  set k := codingParam P'
  set stride := k + P'.length + 3
  have hk : 1 ≤ k := one_le_codingParam P'
  have htop : ∀ u ∈ P'.map Domino.top, u.length < k := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, hd, rfl⟩
    exact (length_lt_codingParam hd).1
  have hbot : ∀ u ∈ P'.map Domino.bottom, u.length < k := by
    intro u hu; rcases List.mem_map.mp hu with ⟨d, hd, rfl⟩
    exact (length_lt_codingParam hd).2
  have hstTop : k + (P'.map Domino.top).length + 3 ≤ stride := by
    simp only [stride, List.length_map, le_rfl]
  have hstBot : k + (P'.map Domino.bottom).length + 3 ≤ stride := by
    simp only [stride, List.length_map, le_rfl]
  have htopV := isValid_baOfWords (k := k) (stride := stride) hk htop hstTop
  have hbotV := isValid_baOfWords (k := k) (stride := stride) hk hbot hstBot
  have hrelC : (detZOfPCP P).toZTransducer.relation = chiPair k '' langL0 P'.length :=
    relation_detZRaw k P'.length
  have hrelD : (nondetZOfPCP P).toZTransducer.relation =
      chiPair k '' (langOfWords (P'.map Domino.top) ∪ langOfWords (P'.map Domino.bottom)) := by
    dsimp only [nondetZOfPCP, nondetZRaw]
    rw [ZTransducer.complete_relation (BlockAutomaton.compile_isWellFormed (baPCP_isValid P)),
      BlockAutomaton.relation_compile (baPCP_isValid P),
      BlockAutomaton.relation_union htopV hbotV,
      relation_baOfWords hk htop hstTop,
      relation_baOfWords hk hbot hstBot]
  rw [hrelC, hrelD, image_chiPair_subset_iff,
    langL0_subset_union_iff_not_solvable (sanitizePCP_nonBothEmpty P),
    solvable_sanitizePCP_iff]

/-! ### Primitive recursiveness of `detZOfPCP` and `nondetZOfPCP` -/

private theorem primrec_detZRaw : Primrec fun p : ℕ × ℕ => detZRaw p.1 p.2 := by
  have hstride : Primrec fun p : ℕ × ℕ => detStride p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 4)
  have hfin : Primrec fun p : ℕ × ℕ => detFinal p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.const 3) hstride
  have hgarb : Primrec fun p : ℕ × ℕ => detGarbage p.1 p.2 :=
    Primrec.nat_add.comp hfin (Primrec.const 1)
  have hnum : Primrec fun p : ℕ × ℕ => 3 * detStride p.1 p.2 + 2 :=
    Primrec.nat_add.comp hfin (Primrec.const 2)
  have hdiv : Primrec₂ ((· / ·) : ℕ → ℕ → ℕ) := Primrec.nat_div
  have hmod : Primrec₂ ((· % ·) : ℕ → ℕ → ℕ) := Primrec.nat_mod
  have hclose : Primrec fun x : ((ℕ × ℕ) × ℕ × ℕ) =>
      detCloseStep x.1.1 x.1.2 x.2.1 x.2.2 := by
    have c1 : PrimrecPred fun x : ((ℕ × ℕ) × ℕ × ℕ) =>
        x.2.1 ≤ 1 ∧ x.1.1 + 2 ≤ x.2.2 ∧ x.2.2 < x.1.1 + 2 + x.1.2 :=
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).and
        ((Primrec.nat_le.comp
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
            (Primrec.snd.comp Primrec.snd)).and
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
              (Primrec.snd.comp Primrec.fst))))
    have c2 : PrimrecPred fun x : ((ℕ × ℕ) × ℕ × ℕ) =>
        1 ≤ x.2.1 ∧ (x.2.2 = x.1.1 ∨ x.2.2 = x.1.1 + 1) :=
      (Primrec.nat_le.comp (Primrec.const 1) (Primrec.fst.comp Primrec.snd)).and
        ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).or
          (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
    exact Primrec.ite c1
      ((Primrec.const ZOutput.one).pair (hstride.comp Primrec.fst))
      (Primrec.ite c2
        ((Primrec.const ZOutput.two).pair
          (Primrec.nat_mul.comp (Primrec.const 2) (hstride.comp Primrec.fst)))
        ((Primrec.const ZOutput.one).pair (hgarb.comp Primrec.fst)))
  have hstep : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => detStep x.1.1.1 x.1.1.2 x.1.2 x.2 := by
    have hs : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => detStride x.1.1.1 x.1.1.2 :=
      hstride.comp (Primrec.fst.comp Primrec.fst)
    have hq : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hp : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => x.1.2 / detStride x.1.1.1 x.1.1.2 :=
      hdiv.comp hq hs
    have hr : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => x.1.2 % detStride x.1.1.1 x.1.1.2 :=
      hmod.comp hq hs
    have hj : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => x.1.2 % detStride x.1.1.1 x.1.1.2 - 1 :=
      Primrec.nat_sub.comp hr (Primrec.const 1)
    have hM : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => x.1.1.1 + x.1.1.2 + 2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const 2)
    have hlt3s : PrimrecPred fun x : ((ℕ × ℕ) × ℕ) × Bool =>
        x.1.2 < 3 * detStride x.1.1.1 x.1.1.2 :=
      Primrec.nat_lt.comp hq (Primrec.nat_mul.comp (Primrec.const 3) hs)
    have hr0 : PrimrecPred fun x : ((ℕ × ℕ) × ℕ) × Bool =>
        x.1.2 % detStride x.1.1.1 x.1.1.2 = 0 :=
      Primrec.eq.comp hr (Primrec.const 0)
    have ha : PrimrecPred fun x : ((ℕ × ℕ) × ℕ) × Bool => x.2 = true :=
      Primrec.eq.comp Primrec.snd (Primrec.const true)
    have hp2 : PrimrecPred fun x : ((ℕ × ℕ) × ℕ) × Bool =>
        x.1.2 / detStride x.1.1.1 x.1.1.2 = 2 :=
      Primrec.eq.comp hp (Primrec.const 2)
    have hgarbx : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => detGarbage x.1.1.1 x.1.1.2 :=
      hgarb.comp (Primrec.fst.comp Primrec.fst)
    have hfinx : Primrec fun x : ((ℕ × ℕ) × ℕ) × Bool => detFinal x.1.1.1 x.1.1.2 :=
      hfin.comp (Primrec.fst.comp Primrec.fst)
    have hbranchR0 := Primrec.ite ha
      ((Primrec.const ZOutput.two).pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hs) (Primrec.const 1)))
      (Primrec.ite hp2
        ((Primrec.const ZOutput.one).pair hfinx)
        ((Primrec.const ZOutput.one).pair hgarbx))
    have hbranchRpos := Primrec.ite ha
      (hclose.comp ((Primrec.fst.comp Primrec.fst).pair (hp.pair hj)))
      (Primrec.ite (Primrec.nat_lt.comp hj hM)
        ((Primrec.const ZOutput.one).pair
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hs) (Primrec.const 1))
            (Primrec.nat_add.comp hj (Primrec.const 1))))
        ((Primrec.const ZOutput.one).pair hgarbx))
    exact (Primrec.ite hlt3s (Primrec.ite hr0 hbranchR0 hbranchRpos)
      ((Primrec.const ZOutput.one).pair hgarbx)).of_eq fun x => by
      rcases x with ⟨⟨⟨k, n⟩, q⟩, a⟩
      cases a <;> simp [detStep]
  have hnonfin : Primrec fun p : ℕ × ℕ =>
      (List.range (3 * detStride p.1 p.2 + 2)).filter (· != detFinal p.1 p.2) := by
    have hf := (PrimrecRel.listFilter (R := fun (q : ℕ) (p : ℕ × ℕ) => q ≠ detFinal p.1 p.2)
      (PrimrecRel.not (Primrec.eq.comp Primrec.fst (hfin.comp Primrec.snd)))).comp
      (Primrec.list_range.comp hnum) Primrec.id
    exact hf.of_eq fun p => by
      apply List.filter_congr; intro q _; cases h : (q == detFinal p.1 p.2) <;> simp_all [bne]
  have htrs : Primrec fun p : ℕ × ℕ =>
      ((List.range (3 * detStride p.1 p.2 + 2)).filter (· != detFinal p.1 p.2)).flatMap fun q =>
        let r0 := detStep p.1 p.2 q false
        let r1 := detStep p.1 p.2 q true
        [(q, false, r0.1, r0.2), (q, true, r1.1, r1.2)] := by
    refine Primrec.list_flatMap hnonfin ?_
    have hs0 : Primrec fun x : (ℕ × ℕ) × ℕ => detStep x.1.1 x.1.2 x.2 false :=
      hstep.comp (Primrec.id.pair (Primrec.const false))
    have hs1 : Primrec fun x : (ℕ × ℕ) × ℕ => detStep x.1.1 x.1.2 x.2 true :=
      hstep.comp (Primrec.id.pair (Primrec.const true))
    have e0 := Primrec.snd.pair ((Primrec.const false).pair
      ((Primrec.fst.comp hs0).pair (Primrec.snd.comp hs0)))
    have e1 := Primrec.snd.pair ((Primrec.const true).pair
      ((Primrec.fst.comp hs1).pair (Primrec.snd.comp hs1)))
    exact (Primrec.list_cons.comp e0 (Primrec.list_cons.comp e1 (Primrec.const []))).to₂
  exact (ZTransducer.primrec_mk hnum (Primrec.const 0) hfin htrs).of_eq fun p => by
    apply ZTransducer.ext
    · exact (ZTransducer.ofStepFun_numStates _ _ _ _).symm
    · exact (ZTransducer.ofStepFun_init _ _ _ _).symm
    · exact (ZTransducer.ofStepFun_final _ _ _ _).symm
    · exact (ZTransducer.ofStepFun_transitions_eq _ _ _ _).symm

/-- `detZOfPCP` is primitive recursive. -/
theorem primrec_detZOfPCP : Primrec detZOfPCP :=
  DetZTransducer.primrec_mk
    (primrec_detZRaw.comp
      ((primrec_codingParam.comp primrec_sanitizePCP).pair
        (Primrec.list_length.comp primrec_sanitizePCP)))
    (fun _ => detZRaw_isDeterministic _ _)

/-- `nondetZOfPCP` is primitive recursive. -/
theorem primrec_nondetZOfPCP : Primrec nondetZOfPCP := by
  have hP' := primrec_sanitizePCP
  have hk := primrec_codingParam.comp hP'
  have hst : Primrec fun P : List (Domino Bool) =>
      codingParam (sanitizePCP P) + (sanitizePCP P).length + 3 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hk (Primrec.list_length.comp hP')) (Primrec.const 3)
  have htop : Primrec fun P : List (Domino Bool) => (sanitizePCP P).map Domino.top :=
    Primrec.list_map hP' (Domino.primrec_top.comp Primrec.snd).to₂
  have hbot : Primrec fun P : List (Domino Bool) => (sanitizePCP P).map Domino.bottom :=
    Primrec.list_map hP' (Domino.primrec_bottom.comp Primrec.snd).to₂
  have hA : Primrec fun P : List (Domino Bool) =>
      (baOfWords ((sanitizePCP P).map Domino.top)).union
        (baOfWords ((sanitizePCP P).map Domino.bottom)) :=
    BlockAutomaton.primrec₂_union.comp (primrec_baOfWords.comp htop) (primrec_baOfWords.comp hbot)
  have hraw : Primrec nondetZRaw :=
    ZTransducer.primrec_complete.comp (BlockAutomaton.primrec_compile.comp (hk.pair (hst.pair hA)))
  exact CompleteZTransducer.primrec_mk hraw nondetZRaw_isComplete

/-- **Corollary 2.3** (`main.tex:459-463`): it is undecidable, given a
deterministic `Z`-transducer `C` and a nondeterministic complete `Z`-transducer `D`, whether
`O(C) ⊆ O(D)`. -/
theorem not_computablePred_zTransducer_subset :
    ¬ ComputablePred (fun p : DetZTransducer × CompleteZTransducer =>
      p.1.toZTransducer.relation ⊆ p.2.toZTransducer.relation) := by
  intro h
  have hnot : ComputablePred (fun P : List (Domino Bool) => ¬ Solvable P) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun P => (detZOfPCP P, nondetZOfPCP P),
        (primrec_detZOfPCP.pair primrec_nondetZOfPCP).to_comp,
        fun P => (pcpToZTransducers_subset_iff P).symm⟩ h
  exact not_computablePred_solvable_bool (hnot.not.of_eq fun P => not_not)

/-! ### Non-vacuity witness for `Z`-transducers -/

/-- Non-degenerate witness: a deterministic `Z`-transducer `C` and a complete nondeterministic
`Z`-transducer `D` with `C.init ≠ C.final`, `D.init ≠ D.final`, and `O(C) ⊊ O(D)`. -/
theorem exists_zTransducer_strict_subset_witness :
    ∃ (C : DetZTransducer) (D : CompleteZTransducer),
      C.toZTransducer.init ≠ C.toZTransducer.final ∧
      D.toZTransducer.init ≠ D.toZTransducer.final ∧
      C.toZTransducer.relation ⊆ D.toZTransducer.relation ∧
      C.toZTransducer.relation ≠ D.toZTransducer.relation := by
  let T_C : ZTransducer := ZTransducer.ofStepFun 3 0 1 fun q a =>
    if q = 0 ∧ a = false then (ZOutput.one, 1) else (ZOutput.one, 2)
  have hC : T_C.IsDeterministic :=
    ZTransducer.ofStepFun_isDeterministic (by decide) (by decide) fun q _ _ a => by
      split_ifs <;> decide
  let T_D : ZTransducer :=
    ⟨2, 0, 1, [(0, false, ZOutput.one, 1), (0, true, ZOutput.one, 1)]⟩
  have hD : T_D.IsComplete := by
    rw [ZTransducer.isComplete_iff, ZTransducer.isWellFormed_iff]
    refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
    · intro t ht
      simp only [T_D, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · intro q hq hne a
      dsimp only [T_D] at hq hne
      have hq0 : q = 0 := by omega
      subst hq0
      cases a
      · exact ⟨(0, false, ZOutput.one, 1), by simp [T_D], rfl, rfl⟩
      · exact ⟨(0, true, ZOutput.one, 1), by simp [T_D], rfl, rfl⟩
  have hCinit : T_C.init = 0 := ZTransducer.ofStepFun_init 3 0 1 _
  have hCfin : T_C.final = 1 := ZTransducer.ofStepFun_final 3 0 1 _
  refine ⟨⟨T_C, hC⟩, ⟨T_D, hD⟩, by rw [hCinit, hCfin]; decide, by dsimp only [T_D]; decide, ?_, ?_⟩
  · rintro ⟨w, y⟩ hmem
    rw [ZTransducer.mem_relation_iff] at hmem ⊢
    rw [hCinit, hCfin] at hmem
    generalize hq0 : (0 : ℕ) = q0 at hmem
    generalize hm0 : y.length = m0 at hmem
    cases hmem with
    | nil => omega
    | cons htr hrest =>
      rename_i q₁ a b w₁ m₁
      subst hq0
      rw [ZTransducer.mem_transitions_ofStepFun_iff] at htr
      have hbp := htr.2.2
      cases a
      · simp only [true_and, ↓reduceIte, Prod.mk.injEq] at hbp
        rcases hbp with ⟨rfl, rfl⟩
        have hfin := (by rw [← hCfin] at hrest; exact hrest :
          T_C.Run T_C.final w₁ m₁ T_C.final).of_final ((ZTransducer.isDeterministic_iff _).mp hC).1
        rw [hfin.1, hfin.2.1]
        simpa [T_D, ← hm0] using ZTransducer.Run.cons
          (show (0, false, ZOutput.one, 1) ∈ T_D.transitions by simp [T_D])
          (ZTransducer.Run.nil 1)
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte, Prod.mk.injEq] at hbp
        rcases hbp with ⟨-, rfl⟩
        exfalso
        have h2 : ∀ {q₁ q₂ w m}, T_C.Run q₁ w m q₂ → q₁ = 2 → q₂ = 2 := by
          intro q₁ q₂ w m hr
          induction hr with
          | nil _ => exact id
          | cons ht _ ih =>
            intro hq; subst hq
            rw [ZTransducer.mem_transitions_ofStepFun_iff] at ht
            have := ht.2.2
            simp only [OfNat.ofNat_ne_zero, false_and, ↓reduceIte, Prod.mk.injEq] at this
            exact ih this.2
        exact absurd (h2 hrest rfl) (by decide)
  · intro heq
    have hmemD : ([true], [()]) ∈ T_D.relation := by
      rw [ZTransducer.mem_relation_iff]
      simpa [T_D] using ZTransducer.Run.cons
        (show (0, true, ZOutput.one, 1) ∈ T_D.transitions by simp [T_D])
        (ZTransducer.Run.nil 1)
    rw [← heq, ZTransducer.mem_relation_iff, hCinit, hCfin] at hmemD
    generalize hq0 : (0 : ℕ) = q0 at hmemD
    generalize hm0 : ([()] : List Unit).length = m0 at hmemD
    cases hmemD with
    | cons htr hrest =>
      subst hq0
      rw [ZTransducer.mem_transitions_ofStepFun_iff] at htr
      have hbp := htr.2.2
      simp only [Bool.true_eq_false, and_false, ↓reduceIte, Prod.mk.injEq] at hbp
      rcases hbp with ⟨-, rfl⟩
      cases hrest

end Papers.arxiv_2111_15420
