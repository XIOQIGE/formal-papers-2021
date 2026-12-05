module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_35.Defs
public import Papers.lipics_mfcs_2021_35.STPCombinators
public import Papers.lipics_mfcs_2021_35.STPSoundness
public import Papers.lipics_mfcs_2021_35.BellantoniCook
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Lower Bound: `PP ⊆ ℬ(ST_PP)` (Section 4.1)

This module formalizes Section 4.1 of Dal Lago, Kahle, and Oitavem (MFCS 2021), showing that
every polynomially clocked probabilistic Turing machine can be simulated in `ST_PP` using a
single application of `TR[⊞]`.

## Main results

* `lemma7`: **Lemma 7** — every polynomially clocked fair-coin `MultiTapePTM` deciding a language
  `A` by strict majority is simulated by a boolean-valued function in `ST_PP(m; 0)` obtained from
  one application of `TR[⊞]` and `SC_P`.
* `proposition8`: **Proposition 8** — `PP ⊆ ℬ(ST_PP)` for every normal arity `m`.
* `proposition8_unary`: unary specialization `PP encBits ⊆ ℬ_1(ST_PP)`.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private theorem length_frame_eq (w : Word) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [frame]; omega

private theorem length_encPi_word {m : ℕ} (x : Fin m → Word) :
    (encPi encBits x).length = 2 * (∑ i : Fin m, (x i).length) + m := by
  rw [encPi_apply]
  have hlist : ∀ l : List Word,
      (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons a as ih =>
      simp only [encList_cons, encBits_apply, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons, ih, length_frame_eq]
      omega
  rw [hlist, List.map_ofFn, List.length_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m)).symm (fun i : Fin m => (x i).length),
    Fintype.card_fin]

/-- **Lemma 7**: every polynomially clocked fair-coin probabilistic Turing machine deciding
`A : Set (Fin m → Word)` by strict majority can be simulated by a boolean-valued function in
`ST_PP(m; 0)`, using a single application of `TR[⊞]` together with `ST_P` clock and replay terms
(Section 4.1). -/
theorem lemma7 {m k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State) {A : Set (Fin m → Word)} {t : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t)
    (hdec : machine.DecidesByMajorityInTime (encPi encBits) A
      (fun x => t (encPi encBits x).length)) :
    ∃ f ∈ STPP m 0, IsBooleanValued f ∧ ∀ x : Fin m → Word, x ∈ A ↔ f x ![] = [true] := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  -- Bump the polynomial clock by `+ 1` so `t(x̄; ) ≠ ε` on all inputs (halted runs ignore extra
  -- coins by `DecidesByMajorityInTime.mono`).
  let qPoly : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1)) ^ d + 1
  have hqEval : ∀ x : Fin m → Word,
      qPoly.eval (∑ i : Fin m, (x i).length) = c * ((encPi encBits x).length + 1) ^ d + 1 := by
    intro x
    simp only [qPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, length_encPi_word]
    have hadd : 2 * (∑ i : Fin m, (x i).length) + (m + 1) =
        2 * (∑ i : Fin m, (x i).length) + m + 1 := by omega
    rw [hadd]
  have hdec' : machine.DecidesByMajorityInTime (encPi encBits) A
      (fun x => qPoly.eval (∑ i : Fin m, (x i).length)) :=
    hdec.mono fun x => by
      rw [hqEval x]
      exact (hcd (encPi encBits x).length).trans (Nat.le_succ _)
  -- Define `RUN(p, z, x̄; ) ∈ ST_P(m + 2; 0)` simulating `machine` along coin path `p` on `x̄`.
  let runWord : (Fin (m + 2) → Word) → Word := fun u =>
    if machine.runClosedCoins (u 0) (encPi encBits (fun i : Fin m => u i.succ.succ)) = [true]
    then [true] else [false]
  have hRunPT : ComputableInPolyTime runWord (encPi encBits) encBits := by
    have hPair : ComputableInPolyTime
        (fun u : Fin (m + 2) → Word => ((fun i : Fin m => u i.succ.succ), u 0))
        (encPi encBits) (encPair (encPi encBits) encBits) := by
      refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.pi_apply encBits 0)
      exact ComputableInPolyTime.pi_apply encBits i.succ.succ
    have hVer := (MultiTapePTM.computableInPolyTime_decide_runClosedCoins (enc := encPi encBits)
      machine).comp hPair
    have hIte : ComputableInPolyTime
        (fun u : Fin (m + 2) → Word =>
          if decide (machine.runClosedCoins (u 0)
            (encPi encBits (fun i : Fin m => u i.succ.succ)) = [true]) = true
          then ([true] : Word) else [false])
        (encPi encBits) encBits :=
      ComputableInPolyTime.ite hVer (.const [true]) (.const [false])
    have heq :
        (fun u : Fin (m + 2) → Word =>
          if decide (machine.runClosedCoins (u 0)
            (encPi encBits (fun i : Fin m => u i.succ.succ)) = [true]) = true
          then ([true] : Word) else [false]) = runWord := by
      funext u; simp [runWord]
    exact heq ▸ hIte
  let runFun : SortedFun (m + 2) 0 := fun u _ => runWord u
  have hRunSTP : MemSTP runFun := remark4_1 hRunPT
  -- Apply `TR[⊞]` once to `runFun`.
  have hTR : MemSTPP (treeRecBoxplus runFun) := .trBoxplus hRunSTP
  -- Build clock term `clk ∈ ST_P(m; 0)` of length `qPoly(∑ |x_i|) ≥ 1` via Remark 4(2).
  obtain ⟨clk, hclk, hclkLen⟩ := remark4_2_poly (m := m) qPoly
  let rSub : Fin (m + 2) → SortedFun m 0 :=
    Fin.cons (fun _ _ => eps) (Fin.cons clk (fun i x _ => x i))
  have hrSub : ∀ i, MemSTP (rSub i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [rSub]; rw [Fin.cons_zero]; exact MemSTP.const_eps
    · refine Fin.cases ?_ (fun r => ?_) j
      · dsimp only [rSub]; rw [Fin.cons_succ, Fin.cons_zero]; exact hclk
      · dsimp only [rSub]; rw [Fin.cons_succ, Fin.cons_succ]; exact MemSTP.projN r
  let sim : SortedFun m 0 := sortedComp (n := 0) (treeRecBoxplus runFun) rSub Fin.elim0
  have hSimSTPP : sim ∈ STPP m 0 := .compP hTR hrSub (fun j => j.elim0)
  -- Evaluate `sim x ![]` using `treeRecBoxplus_nil_eq` and `decidesByMajorityInTime_iff`.
  have hSimEval : ∀ x : Fin m → Word,
      sim x ![] =
        if 2 ^ qPoly.eval (∑ i : Fin m, (x i).length) <
          2 * acceptCount
            (fun p : List Bool × List Bool => decide (machine.runClosedCoins p.2 p.1 = [true]))
            (encPi encBits x) (qPoly.eval (∑ i : Fin m, (x i).length))
        then [true] else [false] := by
    intro x
    have hSubEq : (fun i : Fin (m + 2) => rSub i x ![]) = Fin.cons [] (Fin.cons (clk x ![]) x) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun _ => rfl) j
    have hClkNe : clk x ![] ≠ [] := by
      intro h0
      have hlen := hclkLen x
      rw [h0, List.length_nil, hqEval x] at hlen
      omega
    change treeRecBoxplus runFun (fun i => rSub i x ![]) ![] = _
    rw [hSubEq, treeRecBoxplus_nil_eq runFun x hClkNe, hclkLen x]
    have hCntEq :
        acceptCount
          (fun w : (Fin m → Word) × Word =>
            lastBit (runFun (Fin.cons w.2 (Fin.cons [] w.1)) ![]))
          x (qPoly.eval (∑ i : Fin m, (x i).length)) =
        acceptCount
          (fun p : List Bool × List Bool => decide (machine.runClosedCoins p.2 p.1 = [true]))
          (encPi encBits x) (qPoly.eval (∑ i : Fin m, (x i).length)) := by
      unfold acceptCount
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, runFun, runWord,
        Fin.cons_zero, Fin.cons_succ]
      by_cases h : machine.runClosedCoins (List.ofFn w) (encPi encBits x) = [true]
      · simp only [h, ↓reduceIte, decide_true, lastBit_singleton]
      · simp only [h, ↓reduceIte, decide_false, lastBit_singleton]
    rw [hCntEq]
  refine ⟨sim, hSimSTPP, fun x y => ?_, fun x => ?_⟩
  · have hy : y = ![] := funext fun j => j.elim0
    subst hy
    rw [hSimEval x]
    split_ifs <;> simp
  · rw [hSimEval x]
    have hMaj := (MultiTapePTM.decidesByMajorityInTime_iff.mp hdec' x).2
    rw [hMaj]
    split_ifs with hlt
    · exact ⟨fun _ => rfl, fun _ => hlt⟩
    · exact ⟨fun h => absurd h hlt, fun h => by cases h⟩

/-- **Proposition 8**: `PP ⊆ ℬ(ST_PP)` for every normal arity `m`. -/
theorem proposition8 (m : ℕ) :
    Cslib.Complexity.PP (encPi (Index := Fin m) encBits) ⊆ booleanPartNormal (STPP m 0) := by
  intro A hA
  obtain ⟨k, c₁, c₂, tapes, State, hfin, machine, hdec⟩ :=
    Cslib.Complexity.mem_PP_iff_exists_mem_PPTIME.mp hA
  have hpoly : Cslib.PolynomiallyBounded (fun n => c₁ * n ^ k + c₂) :=
    ((Cslib.PolynomiallyBounded.const c₁).mul (Cslib.PolynomiallyBounded.id.pow k)).add (.const c₂)
  exact lemma7 machine hpoly hdec

/-- Unary specialization of **Proposition 8**: `PP encBits ⊆ ℬ_1(ST_PP)`. -/
theorem proposition8_unary : Cslib.Complexity.PP encBits ⊆ booleanPartUnary := by
  intro A hA
  let A1 : Set (Fin 1 → Word) := {x | x 0 ∈ A}
  have hRed : PolyTimeReducible (encPi (Index := Fin 1) encBits) encBits A1 A :=
    ⟨fun x => x 0, ComputableInPolyTime.pi_apply encBits 0, fun _ => Iff.rfl⟩
  have hA1 : A1 ∈ Cslib.Complexity.PP (encPi (Index := Fin 1) encBits) := hRed.mem_PP hA
  obtain ⟨f, hfSTPP, hfBool, hfSpec⟩ := proposition8 1 hA1
  exact ⟨f, hfSTPP, hfBool, fun w => hfSpec (fun _ => w)⟩

end Papers.lipics_mfcs_2021_35
