module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10292.Complexity.Reachability
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP and P Membership Results for Tail Minimization and Tail Synthesis

This module proves the polynomial-time verification and decision algorithms of
arXiv:2105.10292 under fixed finite alphabets `Fin kX`, `Fin kY`, `Fin kZ`:

* **Observation 1** (`main.tex`, `obs:npmin`): deciding whether the tail `T` in a cascade
  composition `T ∘ H` is `n`-replaceable belongs to `NP` (`tailNReplaceable_mem_NP`).
* **IS Mealy machine `n`-implementability** (`main.tex`, Section 2): deciding whether an IS
  Mealy machine `N` is `n`-implementable belongs to `NP` (`isMealyNImplementable_mem_NP`).
* **Tail Synthesis feasibility** (`main.tex`, Section 5.1): deciding whether there exists
  a tail `T` with `T ∘ H ≡ M` belongs to `P` (`tailSynthesisFeasible_mem_P`), via fixed-point
  reachability on the synchronous product of `H` and `M`.

## Main definitions

* `Papers.arxiv_2105_10292.tailReplaceCheck`: polynomial-time verifier for `TailNReplaceable`.
* `Papers.arxiv_2105_10292.isMealyCheck`: polynomial-time verifier for `ISMealyNImplementable`.
* `Papers.arxiv_2105_10292.feasibleCheck`: polynomial-time decider for `TailSynthesisFeasible`.

## Main results

* `Papers.arxiv_2105_10292.tailNReplaceable_mem_NP` (Observation 1, `obs:npmin`).
* `Papers.arxiv_2105_10292.isMealyNImplementable_mem_NP`.
* `Papers.arxiv_2105_10292.tailSynthesisFeasible_mem_P` (Section 5.1).
-/

public section

namespace Papers.arxiv_2105_10292

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Observation 1 (`obs:npmin`): `TailNReplaceable` is in `NP` -/

/-- Polynomial-time verifier checking whether `T'` is a valid `bound`-state replacement
for `inst.tail` in `inst.tail ∘ inst.head`. -/
def tailReplaceCheck (kX kY kZ : ℕ) (p : TailReplaceInstance × FinMealy) : Bool :=
  let inst := p.1
  let T' := p.2
  inst.head.wellFormedBool kX kY &&
    inst.tail.wellFormedBool kY kZ &&
    T'.wellFormedBool kY kZ &&
    decide (T'.rows.length ≤ inst.bound) &&
    mealyEquivCheck kX (finCascade kX T' inst.head) (finCascade kX inst.tail inst.head)

/-- `tailReplaceCheck` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tailReplaceCheck (kX kY kZ : ℕ) :
    ComputableInPolyTime (tailReplaceCheck kX kY kZ)
      (encPair encTailReplaceInstance encFinMealy) encBool := by
  unfold tailReplaceCheck
  let encP := encPair encTailReplaceInstance encFinMealy
  have hInst : ComputableInPolyTime (fun p : TailReplaceInstance × FinMealy => p.1)
      encP encTailReplaceInstance := fst _ _
  have hT' : ComputableInPolyTime (fun p : TailReplaceInstance × FinMealy => p.2)
      encP encFinMealy := snd _ _
  have hH := encTailReplaceInstance_head_polyTime hInst
  have hT := encTailReplaceInstance_tail_polyTime hInst
  have hB := encTailReplaceInstance_bound_polyTime hInst
  have h1 := (FinMealy.computableInPolyTime_wellFormedBool kX kY).comp hH
  have h2 := (FinMealy.computableInPolyTime_wellFormedBool kY kZ).comp hT
  have h3 := (FinMealy.computableInPolyTime_wellFormedBool kY kZ).comp hT'
  have h4 : ComputableInPolyTime
      (fun p : TailReplaceInstance × FinMealy => decide (p.2.rows.length ≤ p.1.bound))
      encP encBool :=
    binary_le' (unary_to_binary.comp ((length_list _).comp (encFinMealy_rows_polyTime hT'))) hB
  have hc1 := (computableInPolyTime_finCascade kX).comp (hT'.prod hH)
  have hc2 := (computableInPolyTime_finCascade kX).comp (hT.prod hH)
  have h5 := (computableInPolyTime_mealyEquivCheck kX).comp (hc1.prod hc2)
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

private theorem finMealy_poly_bound (kY kZ L : ℕ) (W : FinMealy) (hW : W.WellFormed kY kZ)
    (hWL : W.rows.length ≤ L) :
    (encFinMealy W).length ≤
      (Polynomial.C (8 * kY) * Polynomial.X ^ 2 +
        Polynomial.C (4 * kY * kZ + 6 * kY + 3) * Polynomial.X + Polynomial.C 1).eval L := by
  have hlen := FinMealy.length_encFinMealy_le hW
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hstep : 2 * W.rows.length + 1 +
      W.rows.length * (2 * (kY * (4 * W.rows.length + 2 * kZ + 3)) + 1) =
      8 * kY * W.rows.length ^ 2 + (4 * kY * kZ + 6 * kY + 3) * W.rows.length + 1 := by
    ring
  have hsq : W.rows.length ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hWL 2
  have h1 : 8 * kY * W.rows.length ^ 2 ≤ 8 * kY * L ^ 2 := Nat.mul_le_mul_left _ hsq
  have h2 : (4 * kY * kZ + 6 * kY + 3) * W.rows.length ≤
      (4 * kY * kZ + 6 * kY + 3) * L := Nat.mul_le_mul_left _ hWL
  omega

/-- **Observation 1 (`main.tex`, `obs:npmin`)**: for every fixed triple of finite alphabets
`Fin kX`, `Fin kY`, `Fin kZ`, the $n$-replaceability decision problem `TailNReplaceable`
belongs to `NP`. -/
theorem tailNReplaceable_mem_NP (kX kY kZ : ℕ) :
    TailNReplaceable kX kY kZ ∈ NP encTailReplaceInstance := by
  let poly : Polynomial ℕ :=
    Polynomial.C (8 * kY) * Polynomial.X ^ 2 +
      Polynomial.C (4 * kY * kZ + 6 * kY + 3) * Polynomial.X + Polynomial.C 1
  refine mem_NP_of_check decoderFinMealy (p := poly)
    (computableInPolyTime_tailReplaceCheck kX kY kZ) ?_ ?_
  · intro inst T' hchk
    simp only [tailReplaceCheck, Bool.and_eq_true, decide_eq_true_eq,
      FinMealy.wellFormedBool_eq_true_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨hH, hT⟩, hT'⟩, hle⟩, heq⟩
    refine ⟨hH, hT, T'.rows.length, T'.toMealyMachine kY kZ hT', hle, ?_⟩
    have h1 := finCascade_equiv_cascade hH hT'
    have h2 := (mealyEquivCheck_eq_true_iff (finCascade_wellFormed hH hT')
      (finCascade_wellFormed hH hT)).mp heq
    have h3 := finCascade_equiv_cascade hH hT
    exact (h1.symm.trans h2).trans h3
  · rintro inst ⟨hH, hT, m, T_fin, hm_le, hrepl⟩
    let L := (encTailReplaceInstance inst).length
    have hTlen : inst.tail.rows.length ≤ L := by
      have h1 := FinMealy.length_rows_le_encFinMealy inst.tail
      have h2 := encTailReplaceInstance_tail_length_le inst
      omega
    by_cases htriv : inst.tail.rows.length ≤ inst.bound
    · refine ⟨inst.tail, ?_, finMealy_poly_bound kY kZ L inst.tail hT hTlen⟩
      simp only [tailReplaceCheck, Bool.and_eq_true, decide_eq_true_eq,
        FinMealy.wellFormedBool_eq_true_iff]
      refine ⟨⟨⟨⟨hH, hT⟩, hT⟩, htriv⟩, ?_⟩
      exact (mealyEquivCheck_eq_true_iff (finCascade_wellFormed hH hT)
        (finCascade_wellFormed hH hT)).mpr (MealyMachine.Equiv.refl _)
    · have hm_pos : 0 < m := T_fin.init.pos
      let T' : FinMealy := FinMealy.ofMealyMachine T_fin
      have hT'_wf : T'.WellFormed kY kZ := FinMealy.ofMealyMachine_wellFormed hm_pos T_fin
      have hT'_len : T'.rows.length = m := FinMealy.ofMealyMachine_rows_length T_fin
      have hT'_equiv : (T'.toMealyMachine kY kZ hT'_wf).Equiv T_fin :=
        FinMealy.toMealyMachine_ofMealyMachine_equiv hm_pos T_fin
      have hT'_repl : (T'.toMealyMachine kY kZ hT'_wf).IsReplacement
          (inst.tail.toMealyMachine kY kZ hT) (inst.head.toMealyMachine kX kY hH) := by
        intro w
        rw [MealyMachine.cascade_evalLambda, hT'_equiv, ← MealyMachine.cascade_evalLambda]
        exact hrepl w
      refine ⟨T', ?_, finMealy_poly_bound kY kZ L T' hT'_wf (by omega)⟩
      simp only [tailReplaceCheck, Bool.and_eq_true, decide_eq_true_eq,
        FinMealy.wellFormedBool_eq_true_iff]
      refine ⟨⟨⟨⟨hH, hT⟩, hT'_wf⟩, by omega⟩, ?_⟩
      exact (mealyEquivCheck_eq_true_iff (finCascade_wellFormed hH hT'_wf)
        (finCascade_wellFormed hH hT)).mpr
        (((finCascade_equiv_cascade hH hT'_wf).trans hT'_repl).trans
          (finCascade_equiv_cascade hH hT).symm)

/-! ### `ISMealyNImplementable` is in `NP` -/

/-- Polynomial-time verifier for `ISMealyNImplementable`. -/
def isMealyCheck (kY kZ : ℕ) (p : ISMealyInstance × FinMealy) : Bool :=
  let inst := p.1
  let M := p.2
  inst.machine.wellFormedBool kY kZ &&
    M.wellFormedBool kY kZ &&
    decide (M.rows.length ≤ inst.bound) &&
    isImplCheck kY M inst.machine

/-- `isMealyCheck` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isMealyCheck (kY kZ : ℕ) :
    ComputableInPolyTime (isMealyCheck kY kZ)
      (encPair encISMealyInstance encFinMealy) encBool := by
  unfold isMealyCheck
  let encP := encPair encISMealyInstance encFinMealy
  have hInst : ComputableInPolyTime (fun p : ISMealyInstance × FinMealy => p.1)
      encP encISMealyInstance := fst _ _
  have hM : ComputableInPolyTime (fun p : ISMealyInstance × FinMealy => p.2)
      encP encFinMealy := snd _ _
  have hN := encISMealyInstance_machine_polyTime hInst
  have hB := encISMealyInstance_bound_polyTime hInst
  have h1 := (FinISMealy.computableInPolyTime_wellFormedBool kY kZ).comp hN
  have h2 := (FinMealy.computableInPolyTime_wellFormedBool kY kZ).comp hM
  have h3 : ComputableInPolyTime
      (fun p : ISMealyInstance × FinMealy => decide (p.2.rows.length ≤ p.1.bound))
      encP encBool :=
    binary_le' (unary_to_binary.comp ((length_list _).comp (encFinMealy_rows_polyTime hM))) hB
  have h4 := (computableInPolyTime_isImplCheck kY).comp (hM.prod hN)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-- Deciding whether an IS Mealy machine is `n`-implementable belongs to `NP` for every fixed
pair of finite alphabets `Fin kY`, `Fin kZ`. -/
theorem isMealyNImplementable_mem_NP (kY kZ : ℕ) :
    ISMealyNImplementable kY kZ ∈ NP encISMealyInstance := by
  let poly : Polynomial ℕ :=
    Polynomial.C (8 * kY) * Polynomial.X ^ 2 +
      Polynomial.C (4 * kY * kZ + 6 * kY + 3) * Polynomial.X + Polynomial.C 1
  refine mem_NP_of_check decoderFinMealy (p := poly)
    (computableInPolyTime_isMealyCheck kY kZ) ?_ ?_
  · intro inst M hchk
    simp only [isMealyCheck, Bool.and_eq_true, decide_eq_true_eq,
      FinISMealy.wellFormedBool_eq_true_iff, FinMealy.wellFormedBool_eq_true_iff] at hchk
    rcases hchk with ⟨⟨⟨hN, hM⟩, hle⟩, himpl⟩
    refine ⟨hN, M.rows.length, M.toMealyMachine kY kZ hM, hle,
      (isImplCheck_eq_true_iff hM hN).mp himpl⟩
  · rintro inst ⟨hN, m, M_fin, hm_le, himpl⟩
    let L := (encISMealyInstance inst).length
    have hNlen : inst.machine.rows.length ≤ L := by
      have h1 := FinISMealy.length_rows_le_encFinISMealy inst.machine
      have h2 := encISMealyInstance_machine_length_le inst
      omega
    by_cases htriv : inst.machine.rows.length ≤ inst.bound
    · have hcomp_exists : ∃ M_comp : MealyMachine (Fin kY) (Fin kZ) (Fin inst.machine.rows.length),
          (inst.machine.toISMealyMachine kY kZ hN).Implements M_comp := by
        by_cases hkY : kY = 0
        · subst hkY
          let M0 : MealyMachine (Fin 0) (Fin kZ) (Fin inst.machine.rows.length) :=
            { delta := fun _ y => Fin.elim0 y
              lambda := fun _ y => Fin.elim0 y
              init := ⟨inst.machine.init, hN.2.1⟩ }
          refine ⟨M0, fun w t zs hev => ?_⟩
          cases w with
          | nil =>
            simp only [ISMealyMachine.eval_eq_evalFrom, ISMealyMachine.evalFrom_nil,
              Option.some.injEq, Prod.mk.injEq] at hev
            rw [← hev.2]; rfl
          | cons y _ => exact Fin.elim0 y
        · have hkZ : 0 < kZ := (M_fin.lambda M_fin.init ⟨0, Nat.pos_of_ne_zero hkY⟩).pos
          exact ⟨(inst.machine.toISMealyMachine kY kZ hN).complete ⟨0, hkZ⟩,
            (inst.machine.toISMealyMachine kY kZ hN).complete_implements ⟨0, hkZ⟩⟩
      rcases hcomp_exists with ⟨M_comp, hcomp_impl⟩
      let M' := FinMealy.ofMealyMachine M_comp
      have hM'_wf : M'.WellFormed kY kZ := FinMealy.ofMealyMachine_wellFormed hN.1 M_comp
      have hM'_len : M'.rows.length = inst.machine.rows.length :=
        FinMealy.ofMealyMachine_rows_length M_comp
      have hM'_equiv : (M'.toMealyMachine kY kZ hM'_wf).Equiv M_comp :=
        FinMealy.toMealyMachine_ofMealyMachine_equiv hN.1 M_comp
      have hM'_impl : (inst.machine.toISMealyMachine kY kZ hN).Implements
          (M'.toMealyMachine kY kZ hM'_wf) := fun w t zs hev =>
        (hM'_equiv w).trans (hcomp_impl w t zs hev)
      refine ⟨M', ?_, finMealy_poly_bound kY kZ L M' hM'_wf (by omega)⟩
      simp only [isMealyCheck, Bool.and_eq_true, decide_eq_true_eq,
        FinISMealy.wellFormedBool_eq_true_iff, FinMealy.wellFormedBool_eq_true_iff]
      exact ⟨⟨⟨hN, hM'_wf⟩, by omega⟩, (isImplCheck_eq_true_iff hM'_wf hN).mpr hM'_impl⟩
    · have hm_pos : 0 < m := M_fin.init.pos
      let M' := FinMealy.ofMealyMachine M_fin
      have hM'_wf : M'.WellFormed kY kZ := FinMealy.ofMealyMachine_wellFormed hm_pos M_fin
      have hM'_len : M'.rows.length = m := FinMealy.ofMealyMachine_rows_length M_fin
      have hM'_equiv : (M'.toMealyMachine kY kZ hM'_wf).Equiv M_fin :=
        FinMealy.toMealyMachine_ofMealyMachine_equiv hm_pos M_fin
      have hM'_impl : (inst.machine.toISMealyMachine kY kZ hN).Implements
          (M'.toMealyMachine kY kZ hM'_wf) := fun w t zs hev =>
        (hM'_equiv w).trans (himpl w t zs hev)
      refine ⟨M', ?_, finMealy_poly_bound kY kZ L M' hM'_wf (by omega)⟩
      simp only [isMealyCheck, Bool.and_eq_true, decide_eq_true_eq,
        FinISMealy.wellFormedBool_eq_true_iff, FinMealy.wellFormedBool_eq_true_iff]
      exact ⟨⟨⟨hN, hM'_wf⟩, by omega⟩, (isImplCheck_eq_true_iff hM'_wf hN).mpr hM'_impl⟩

/-! ### Section 5.1: Polynomial-time feasibility of Tail Synthesis (`TailSynthesisFeasible ∈ P`) -/

/-- Incoming-edge predicate for synchronous product reachability of pairs of `(H, M)` states
sharing identical `H`-outputs (`main.tex`, Section 5.1). -/
private def syncInEdge (kX : ℕ) (H M : FinMealy) (v : ℕ) (mask : List Bool) : Bool :=
  let nH := H.rows.length
  let nM := M.rows.length
  let P := nH * nM
  let p₁ := v / P
  let p₂ := v % P
  let tH₁ := p₁ / nM
  let tM₁ := p₁ % nM
  let tH₂ := p₂ / nM
  let tM₂ := p₂ % nM
  (List.range nH).any fun sH₁ =>
    (List.range nM).any fun sM₁ =>
      (List.range nH).any fun sH₂ =>
        (List.range nM).any fun sM₂ =>
          mask.getD ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false &&
            (List.range kX).any fun x₁ =>
              (List.range kX).any fun x₂ =>
                let eH₁ := H.stepAt sH₁ x₁
                let eH₂ := H.stepAt sH₂ x₂
                let eM₁ := M.stepAt sM₁ x₁
                let eM₂ := M.stepAt sM₂ x₂
                (eH₁.2 == eH₂.2) && (eH₁.1 == tH₁) && (eM₁.1 == tM₁) &&
                  (eH₂.1 == tH₂) && (eM₂.1 == tM₂)

/-- Polynomial-time decider for Tail Synthesis feasibility (`main.tex`, Section 5.1). -/
def feasibleCheck (kX kY kZ : ℕ) (inst : TailSynthesisInstance) : Bool :=
  let H := inst.head
  let M := inst.target
  let nH := H.rows.length
  let nM := M.rows.length
  let P := nH * nM
  let initP := H.init * nM + M.init
  let mask := reachMask (P * P) (initP * P + initP) (syncInEdge kX H M)
  H.wellFormedBool kX kY &&
    M.wellFormedBool kX kZ &&
    decide (kY = 0 ∨ 0 < kZ) &&
    (List.range nH).all fun sH₁ =>
      (List.range nM).all fun sM₁ =>
        (List.range nH).all fun sH₂ =>
          (List.range nM).all fun sM₂ =>
            !(mask.getD ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false) ||
              (List.range kX).all fun x₁ =>
                (List.range kX).all fun x₂ =>
                  !((H.stepAt sH₁ x₁).2 == (H.stepAt sH₂ x₂).2) ||
                    ((M.stepAt sM₁ x₁).2 == (M.stepAt sM₂ x₂).2)

/-- `feasibleCheck` decides `TailSynthesisFeasible kX kY kZ`. -/
theorem feasibleCheck_eq_true_iff (kX kY kZ : ℕ) (inst : TailSynthesisInstance) :
    inst ∈ TailSynthesisFeasible kX kY kZ ↔ feasibleCheck kX kY kZ inst = true := by
  let H := inst.head
  let M := inst.target
  by_cases hH : H.WellFormed kX kY
  swap
  · constructor
    · rintro ⟨hH', _⟩; exact absurd hH' hH
    · intro hc
      unfold feasibleCheck at hc
      simp only [Bool.and_eq_true, FinMealy.wellFormedBool_eq_true_iff] at hc
      exact absurd hc.1.1.1 hH
  by_cases hM : M.WellFormed kX kZ
  swap
  · constructor
    · rintro ⟨_, hM', _⟩; exact absurd hM' hM
    · intro hc
      unfold feasibleCheck at hc
      simp only [Bool.and_eq_true, FinMealy.wellFormedBool_eq_true_iff] at hc
      exact absurd hc.1.1.2 hM
  let nH := H.rows.length
  let nM := M.rows.length
  let P := nH * nM
  let N := P * P
  have hnM : 0 < nM := hM.1
  have hP : 0 < P := Nat.mul_pos hH.1 hM.1
  let AH := H.toMealyMachine kX kY hH
  let AM := M.toMealyMachine kX kZ hM
  let enc2 : Fin nH → Fin nM → ℕ := fun sH sM => sH.1 * nM + sM.1
  let enc4 : Fin nH → Fin nM → Fin nH → Fin nM → ℕ :=
    fun sH₁ sM₁ sH₂ sM₂ => enc2 sH₁ sM₁ * P + enc2 sH₂ sM₂
  have henc2_lt : ∀ sH sM, enc2 sH sM < P := fun sH sM => rowMajor_lt sH.2 sM.2
  have henc4_lt : ∀ sH₁ sM₁ sH₂ sM₂, enc4 sH₁ sM₁ sH₂ sM₂ < N := fun sH₁ sM₁ sH₂ sM₂ =>
    rowMajor_lt (henc2_lt sH₁ sM₁) (henc2_lt sH₂ sM₂)
  have henc4_inj : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      enc4 a₁ b₁ c₁ d₁ = enc4 a₂ b₂ c₂ d₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h
    obtain ⟨hp1, hp2⟩ := rowMajor_inj (henc2_lt c₁ d₁) (henc2_lt c₂ d₂) h
    obtain ⟨ha, hb⟩ := rowMajor_inj b₁.2 b₂.2 hp1
    obtain ⟨hc, hd⟩ := rowMajor_inj d₁.2 d₂.2 hp2
    exact ⟨Fin.ext ha, Fin.ext hb, Fin.ext hc, Fin.ext hd⟩
  let initIdx := enc4 AH.init AM.init AH.init AM.init
  have hinit : initIdx < N := henc4_lt _ _ _ _
  let R : ℕ → ℕ → Prop := fun u v =>
    ∃ (sH₁ : Fin nH) (sM₁ : Fin nM) (sH₂ : Fin nH) (sM₂ : Fin nM) (x₁ x₂ : Fin kX),
      AH.lambda sH₁ x₁ = AH.lambda sH₂ x₂ ∧
        u = enc4 sH₁ sM₁ sH₂ sM₂ ∧
        v = enc4 (AH.delta sH₁ x₁) (AM.delta sM₁ x₁) (AH.delta sH₂ x₂) (AM.delta sM₂ x₂)
  have hR : ∀ u v, R u v → u < N ∧ v < N := by
    rintro u v ⟨sH₁, sM₁, sH₂, sM₂, x₁, x₂, _, rfl, rfl⟩
    exact ⟨henc4_lt _ _ _ _, henc4_lt _ _ _ _⟩
  have hedge : ∀ v < N, ∀ mask, mask.length = N →
      (syncInEdge kX H M v mask = true ↔ ∃ u < N, mask.getD u false = true ∧ R u v) := by
    intro v hv mask _
    have hv_eq : ((v / P) / nM * nM + (v / P) % nM) * P +
        ((v % P) / nM * nM + (v % P) % nM) = v := by
      have h1 : (v / P) / nM * nM + (v / P) % nM = v / P := by
        linarith [Nat.div_add_mod (v / P) nM, Nat.mul_comm nM ((v / P) / nM)]
      have h2 : (v % P) / nM * nM + (v % P) % nM = v % P := by
        linarith [Nat.div_add_mod (v % P) nM, Nat.mul_comm nM ((v % P) / nM)]
      have h3 : (v / P) * P + v % P = v := by
        linarith [Nat.div_add_mod v P, Nat.mul_comm P (v / P)]
      rw [h1, h2, h3]
    simp only [syncInEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨sH₁, hsH₁, sM₁, hsM₁, sH₂, hsH₂, sM₂, hsM₂, hm, x₁, hx₁, x₂, hx₂,
        ⟨⟨⟨⟨hlam, hdH₁⟩, hdM₁⟩, hdH₂⟩, hdM₂⟩⟩
      refine ⟨enc4 ⟨sH₁, hsH₁⟩ ⟨sM₁, hsM₁⟩ ⟨sH₂, hsH₂⟩ ⟨sM₂, hsM₂⟩, henc4_lt _ _ _ _, hm,
        ⟨sH₁, hsH₁⟩, ⟨sM₁, hsM₁⟩, ⟨sH₂, hsH₂⟩, ⟨sM₂, hsM₂⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ?_, rfl, ?_⟩
      · ext
        dsimp only [AH]
        rw [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda]
        exact hlam
      · dsimp only [enc4, enc2]
        rw [FinMealy.toMealyMachine_delta, FinMealy.toMealyMachine_delta,
          FinMealy.toMealyMachine_delta, FinMealy.toMealyMachine_delta,
          hdH₁, hdM₁, hdH₂, hdM₂, hv_eq]
    · rintro ⟨u, _, hm, sH₁, sM₁, sH₂, sM₂, x₁, x₂, hlam, rfl, rfl⟩
      refine ⟨sH₁.1, sH₁.2, sM₁.1, sM₁.2, sH₂.1, sH₂.2, sM₂.1, sM₂.2, hm, x₁.1, x₁.2, x₂.1, x₂.2,
        ?_⟩
      set tH₁ := AH.delta sH₁ x₁
      set tM₁ := AM.delta sM₁ x₁
      set tH₂ := AH.delta sH₂ x₂
      set tM₂ := AM.delta sM₂ x₂
      have hdivP : enc4 tH₁ tM₁ tH₂ tM₂ / P = enc2 tH₁ tM₁ := rowMajor_div (henc2_lt tH₂ tM₂)
      have hmodP : enc4 tH₁ tM₁ tH₂ tM₂ % P = enc2 tH₂ tM₂ := rowMajor_mod (henc2_lt tH₂ tM₂)
      have hq1 : enc2 tH₁ tM₁ / nM = tH₁.1 := rowMajor_div tM₁.2
      have hr1 : enc2 tH₁ tM₁ % nM = tM₁.1 := rowMajor_mod tM₁.2
      have hq2 : enc2 tH₂ tM₂ / nM = tH₂.1 := rowMajor_div tM₂.2
      have hr2 : enc2 tH₂ tM₂ % nM = tM₂.1 := rowMajor_mod tM₂.2
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · have hval := congrArg Fin.val hlam
        rwa [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda] at hval
      · rw [hdivP, hq1]; exact (FinMealy.toMealyMachine_delta kX kY H hH sH₁ x₁).symm
      · rw [hdivP, hr1]; exact (FinMealy.toMealyMachine_delta kX kZ M hM sM₁ x₁).symm
      · rw [hmodP, hq2]; exact (FinMealy.toMealyMachine_delta kX kY H hH sH₂ x₂).symm
      · rw [hmodP, hr2]; exact (FinMealy.toMealyMachine_delta kX kZ M hM sM₂ x₂).symm
  have hwalk_iff : ∀ sH₁ sM₁ sH₂ sM₂,
      (∃ k, HasWalk R k initIdx (enc4 sH₁ sM₁ sH₂ sM₂)) ↔
        ∃ w₁ w₂ : List (Fin kX), AH.evalLambda w₁ = AH.evalLambda w₂ ∧
          AH.evalDelta w₁ = sH₁ ∧ AM.evalDelta w₁ = sM₁ ∧
          AH.evalDelta w₂ = sH₂ ∧ AM.evalDelta w₂ = sM₂ := by
    have hlen_walk : ∀ (k : ℕ) sH₁ sM₁ sH₂ sM₂,
        HasWalk R k initIdx (enc4 sH₁ sM₁ sH₂ sM₂) ↔
          ∃ w₁ w₂ : List (Fin kX), w₁.length = k ∧ w₂.length = k ∧
            AH.evalLambda w₁ = AH.evalLambda w₂ ∧
            AH.evalDelta w₁ = sH₁ ∧ AM.evalDelta w₁ = sM₁ ∧
            AH.evalDelta w₂ = sH₂ ∧ AM.evalDelta w₂ = sM₂ := by
      intro k
      induction k with
      | zero =>
        intro sH₁ sM₁ sH₂ sM₂
        constructor
        · intro hw
          generalize hu0 : initIdx = u0 at hw
          generalize hv0 : enc4 sH₁ sM₁ sH₂ sM₂ = v0 at hw
          cases hw
          obtain ⟨h1, h2, h3, h4⟩ := henc4_inj _ _ _ _ _ _ _ _ (hu0.trans hv0.symm)
          exact ⟨[], [], rfl, rfl, rfl, h1, h2, h3, h4⟩
        · rintro ⟨w₁, w₂, hl1, hl2, _, h1, h2, h3, h4⟩
          cases w₁ with
          | cons _ _ => simp at hl1
          | nil =>
            cases w₂ with
            | cons _ _ => simp at hl2
            | nil =>
              have e1 : AH.init = sH₁ := h1
              have e2 : AM.init = sM₁ := h2
              have e3 : AH.init = sH₂ := h3
              have e4 : AM.init = sM₂ := h4
              rw [← e1, ← e2, ← e3, ← e4]
              exact .zero _
      | succ k ih =>
        intro sH₁ sM₁ sH₂ sM₂
        constructor
        · intro hw
          generalize hv0 : enc4 sH₁ sM₁ sH₂ sM₂ = v0 at hw
          cases hw with
          | @step _ _ u _ hw' hruv =>
            rcases hruv with ⟨pH₁, pM₁, pH₂, pM₂, x₁, x₂, hlam, rfl, hv⟩
            rcases (ih pH₁ pM₁ pH₂ pM₂).mp hw' with ⟨w₁, w₂, hl1, hl2, hlw, e1, e2, e3, e4⟩
            obtain ⟨d1, d2, d3, d4⟩ := henc4_inj _ _ _ _ _ _ _ _ (hv.symm.trans hv0.symm)
            refine ⟨w₁ ++ [x₁], w₂ ++ [x₂], by simp [hl1], by simp [hl2], ?_, ?_, ?_, ?_, ?_⟩
            · rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append]
              change AH.evalLambda w₁ ++ [AH.lambda (AH.evalDelta w₁) x₁] =
                AH.evalLambda w₂ ++ [AH.lambda (AH.evalDelta w₂) x₂]
              rw [hlw, e1, e3, hlam]
            · rw [MealyMachine.evalDelta_append]
              change AH.delta (AH.evalDelta w₁) x₁ = sH₁; rw [e1, d1]
            · rw [MealyMachine.evalDelta_append]
              change AM.delta (AM.evalDelta w₁) x₁ = sM₁; rw [e2, d2]
            · rw [MealyMachine.evalDelta_append]
              change AH.delta (AH.evalDelta w₂) x₂ = sH₂; rw [e3, d3]
            · rw [MealyMachine.evalDelta_append]
              change AM.delta (AM.evalDelta w₂) x₂ = sM₂; rw [e4, d4]
        · rintro ⟨w₁, w₂, hl1, hl2, hlw, e1, e2, e3, e4⟩
          rcases List.eq_nil_or_concat w₁ with rfl | ⟨w₁', x₁, rfl⟩
          · simp at hl1
          · rcases List.eq_nil_or_concat w₂ with rfl | ⟨w₂', x₂, rfl⟩
            · simp at hl2
            · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
                Nat.add_right_cancel_iff] at hl1 hl2
              simp only [List.concat_eq_append] at hlw e1 e2 e3 e4
              rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append] at hlw
              change AH.evalLambda w₁' ++ [AH.lambda (AH.evalDelta w₁') x₁] =
                AH.evalLambda w₂' ++ [AH.lambda (AH.evalDelta w₂') x₂] at hlw
              have hlen_eq : (AH.evalLambda w₁').length = (AH.evalLambda w₂').length := by
                simp [hl1, hl2]
              have hsplit := List.append_inj hlw hlen_eq
              have hlam : AH.lambda (AH.evalDelta w₁') x₁ = AH.lambda (AH.evalDelta w₂') x₂ :=
                (List.cons.inj hsplit.2).1
              rw [MealyMachine.evalDelta_append] at e1 e2 e3 e4
              change AH.delta (AH.evalDelta w₁') x₁ = sH₁ at e1
              change AM.delta (AM.evalDelta w₁') x₁ = sM₁ at e2
              change AH.delta (AH.evalDelta w₂') x₂ = sH₂ at e3
              change AM.delta (AM.evalDelta w₂') x₂ = sM₂ at e4
              have hw' := (ih (AH.evalDelta w₁') (AM.evalDelta w₁')
                (AH.evalDelta w₂') (AM.evalDelta w₂')).mpr
                ⟨w₁', w₂', hl1, hl2, hsplit.1, rfl, rfl, rfl, rfl⟩
              exact .step hw' ⟨AH.evalDelta w₁', AM.evalDelta w₁', AH.evalDelta w₂',
                AM.evalDelta w₂', x₁, x₂, hlam, rfl, by rw [e1, e2, e3, e4]⟩
    intro sH₁ sM₁ sH₂ sM₂
    constructor
    · rintro ⟨k, hw⟩
      rcases (hlen_walk k sH₁ sM₁ sH₂ sM₂).mp hw with ⟨w₁, w₂, _, _, hlw, e1, e2, e3, e4⟩
      exact ⟨w₁, w₂, hlw, e1, e2, e3, e4⟩
    · rintro ⟨w₁, w₂, hlw, e1, e2, e3, e4⟩
      have hlen : w₁.length = w₂.length := by
        have := congrArg List.length hlw
        simpa using this
      exact ⟨w₁.length, (hlen_walk w₁.length sH₁ sM₁ sH₂ sM₂).mpr
        ⟨w₁, w₂, rfl, hlen.symm, hlw, e1, e2, e3, e4⟩⟩
  have hcheck_iff :
      ((List.range nH).all fun sH₁ =>
        (List.range nM).all fun sM₁ =>
          (List.range nH).all fun sH₂ =>
            (List.range nM).all fun sM₂ =>
              !((reachMask N initIdx (syncInEdge kX H M)).getD
                  ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false) ||
                (List.range kX).all fun x₁ =>
                  (List.range kX).all fun x₂ =>
                    !((H.stepAt sH₁ x₁).2 == (H.stepAt sH₂ x₂).2) ||
                      ((M.stepAt sM₁ x₁).2 == (M.stepAt sM₂ x₂).2)) = true ↔
        ∀ w₁ w₂ : List (Fin kX), AH.evalLambda w₁ = AH.evalLambda w₂ →
          AM.evalLambda w₁ = AM.evalLambda w₂ := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne]
    constructor
    · intro hall w₁ w₂ hlw
      have hlen : w₁.length = w₂.length := by
        have := congrArg List.length hlw
        simpa using this
      induction w₁ using List.reverseRecOn generalizing w₂ with
      | nil =>
        cases w₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
      | append_singleton w₁ x₁ ih =>
        rcases List.eq_nil_or_concat w₂ with rfl | ⟨w₂', x₂, rfl⟩
        · simp at hlen
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
            Nat.add_right_cancel_iff] at hlen
          rw [List.concat_eq_append] at hlw ⊢
          rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append] at hlw
          change AH.evalLambda w₁ ++ [AH.lambda (AH.evalDelta w₁) x₁] =
            AH.evalLambda w₂' ++ [AH.lambda (AH.evalDelta w₂') x₂] at hlw
          have hlen_l : (AH.evalLambda w₁).length = (AH.evalLambda w₂').length := by
            simp [hlen]
          have hsplit := List.append_inj hlw hlen_l
          have hlamH : AH.lambda (AH.evalDelta w₁) x₁ = AH.lambda (AH.evalDelta w₂') x₂ :=
            (List.cons.inj hsplit.2).1
          rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append]
          change AM.evalLambda w₁ ++ [AM.lambda (AM.evalDelta w₁) x₁] =
            AM.evalLambda w₂' ++ [AM.lambda (AM.evalDelta w₂') x₂]
          rw [ih w₂' hsplit.1 hlen]
          congr 1; congr 1
          let sH₁ := AH.evalDelta w₁
          let sM₁ := AM.evalDelta w₁
          let sH₂ := AH.evalDelta w₂'
          let sM₂ := AM.evalDelta w₂'
          have hm : (reachMask N initIdx (syncInEdge kX H M)).getD
              (enc4 sH₁ sM₁ sH₂ sM₂) false = true :=
            (reachMask_getD_iff hinit hR hedge (henc4_lt sH₁ sM₁ sH₂ sM₂)).mpr
              ((hwalk_iff sH₁ sM₁ sH₂ sM₂).mpr ⟨w₁, w₂', hsplit.1, rfl, rfl, rfl, rfl⟩)
          rcases hall sH₁.1 sH₁.2 sM₁.1 sM₁.2 sH₂.1 sH₂.2 sM₂.1 sM₂.2 with hfalse | hstep
          · rw [hm] at hfalse; cases hfalse
          · rcases hstep x₁.1 x₁.2 x₂.1 x₂.2 with hne | heq
            · have hval := congrArg Fin.val hlamH
              rw [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda] at hval
              exact absurd hval hne
            · ext
              rw [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda]
              exact heq
    · intro hdet sH₁ hsH₁ sM₁ hsM₁ sH₂ hsH₂ sM₂ hsM₂
      by_cases hm : (reachMask N initIdx (syncInEdge kX H M)).getD
          ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false = true
      · right
        intro x₁ hx₁ x₂ hx₂
        by_cases hH_eq : (H.stepAt sH₁ x₁).2 = (H.stepAt sH₂ x₂).2
        · right
          rcases (hwalk_iff ⟨sH₁, hsH₁⟩ ⟨sM₁, hsM₁⟩ ⟨sH₂, hsH₂⟩ ⟨sM₂, hsM₂⟩).mp
              ((reachMask_getD_iff hinit hR hedge
                (henc4_lt ⟨sH₁, hsH₁⟩ ⟨sM₁, hsM₁⟩ ⟨sH₂, hsH₂⟩ ⟨sM₂, hsM₂⟩)).mp hm) with
            ⟨w₁, w₂, hlw, e1, e2, e3, e4⟩
          have hlw' : AH.evalLambda (w₁ ++ [⟨x₁, hx₁⟩]) = AH.evalLambda (w₂ ++ [⟨x₂, hx₂⟩]) := by
            rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append]
            change AH.evalLambda w₁ ++ [AH.lambda (AH.evalDelta w₁) ⟨x₁, hx₁⟩] =
              AH.evalLambda w₂ ++ [AH.lambda (AH.evalDelta w₂) ⟨x₂, hx₂⟩]
            rw [hlw, e1, e3]
            congr 1; congr 1; ext
            rw [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda]
            exact hH_eq
          have hM' := hdet _ _ hlw'
          have hM0 := hdet _ _ hlw
          rw [MealyMachine.evalLambda_append, MealyMachine.evalLambda_append] at hM'
          change AM.evalLambda w₁ ++ [AM.lambda (AM.evalDelta w₁) ⟨x₁, hx₁⟩] =
            AM.evalLambda w₂ ++ [AM.lambda (AM.evalDelta w₂) ⟨x₂, hx₂⟩] at hM'
          rw [hM0] at hM'
          have hlamM : AM.lambda ⟨sM₁, hsM₁⟩ ⟨x₁, hx₁⟩ = AM.lambda ⟨sM₂, hsM₂⟩ ⟨x₂, hx₂⟩ := by
            rw [← e2, ← e4]
            exact (List.cons.inj (List.append_cancel_left hM')).1
          have hval := congrArg Fin.val hlamM
          rwa [FinMealy.toMealyMachine_lambda, FinMealy.toMealyMachine_lambda] at hval
        · left; exact hH_eq
      · left; exact Bool.eq_false_iff.mpr hm
  unfold feasibleCheck
  have hinit_eq : (H.init * nM + M.init) * P + (H.init * nM + M.init) = initIdx := by
    dsimp only [initIdx, enc4, enc2, AH, AM]
    rw [FinMealy.toMealyMachine_init, FinMealy.toMealyMachine_init]
  change inst ∈ TailSynthesisFeasible kX kY kZ ↔
    (H.wellFormedBool kX kY && M.wellFormedBool kX kZ && decide (kY = 0 ∨ 0 < kZ) &&
      (List.range nH).all fun sH₁ =>
        (List.range nM).all fun sM₁ =>
          (List.range nH).all fun sH₂ =>
            (List.range nM).all fun sM₂ =>
              !((reachMask N ((H.init * nM + M.init) * P + (H.init * nM + M.init))
                  (syncInEdge kX H M)).getD ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false) ||
                (List.range kX).all fun x₁ =>
                  (List.range kX).all fun x₂ =>
                    !((H.stepAt sH₁ x₁).2 == (H.stepAt sH₂ x₂).2) ||
                      ((M.stepAt sM₁ x₁).2 == (M.stepAt sM₂ x₂).2)) = true
  rw [hinit_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, FinMealy.wellFormedBool_eq_true_iff, hH, hM,
    true_and]
  rw [hcheck_iff]
  constructor
  · rintro ⟨_, _, S, hfin, T, hequiv⟩
    by_cases hkZ : 0 < kZ
    · have : Nonempty (Fin kZ) := ⟨⟨0, hkZ⟩⟩
      exact ⟨Or.inr hkZ,
        (exists_tail_iff_output_determined AH AM).mp ⟨S, Fintype.ofFinite S, T, hequiv⟩⟩
    · have hkZ0 : kZ = 0 := by omega
      subst hkZ0
      by_cases hkY : kY = 0
      · refine ⟨Or.inl hkY, fun w₁ w₂ hlw => ?_⟩
        rw [← hequiv w₁, ← hequiv w₂, MealyMachine.cascade_evalLambda,
          MealyMachine.cascade_evalLambda, hlw]
      · exact Fin.elim0 (T.lambda T.init ⟨0, Nat.pos_of_ne_zero hkY⟩)
  · rintro ⟨hYZ, hdet⟩
    refine ⟨hH, hM, ?_⟩
    rcases hYZ with hkY0 | hkZ
    · subst hkY0
      by_cases hkX : kX = 0
      · subst hkX
        refine ⟨Unit, inferInstance,
          { delta := fun _ y => Fin.elim0 y
            lambda := fun _ y => Fin.elim0 y
            init := () }, fun w => ?_⟩
        cases w with
        | nil => rfl
        | cons x _ => exact Fin.elim0 x
      · have hlt := FinMealy.stepAt_lt hH hH.1 (Nat.pos_of_ne_zero hkX)
        omega
    · have : Nonempty (Fin kZ) := ⟨⟨0, hkZ⟩⟩
      rcases (exists_tail_iff_output_determined AH AM).mpr hdet with ⟨S_T, hft, T, hequiv⟩
      exact ⟨S_T, inferInstance, T, hequiv⟩

/-- `feasibleCheck` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_feasibleCheck (kX kY kZ : ℕ) :
    ComputableInPolyTime (feasibleCheck kX kY kZ) encTailSynthesisInstance encBool := by
  let encI := encTailSynthesisInstance
  have hH : ComputableInPolyTime (fun i : TailSynthesisInstance => i.head) encI encFinMealy :=
    encTailSynthesisInstance_head_polyTime id'
  have hM : ComputableInPolyTime (fun i : TailSynthesisInstance => i.target) encI encFinMealy :=
    encTailSynthesisInstance_target_polyTime id'
  have hnH := (length_list _).comp (encFinMealy_rows_polyTime hH)
  have hnM := (length_list _).comp (encFinMealy_rows_polyTime hM)
  have hP := unary_mul' hnH hnM
  have hinitP := unary_add' (unary_mul' (encFinMealy_init_polyTime hH) hnM)
    (encFinMealy_init_polyTime hM)
  have hedge : ComputableInPolyTime
      (fun q : (TailSynthesisInstance × List Bool) × ℕ =>
        syncInEdge kX q.1.1.head q.1.1.target q.2 q.1.2)
      (encPair (encPair encI (encList encBool)) encUnary) encBool := by
    unfold syncInEdge
    let enc0 := encPair (encPair encI (encList encBool)) encUnary
    have hi0 : ComputableInPolyTime
        (fun q : (TailSynthesisInstance × List Bool) × ℕ => q.1.1) enc0 encI :=
      (fst encI (encList encBool)).comp (fst _ _)
    refine anyWithInput (range.comp (hnH.comp hi0)) ?_
    let enc1 := encPair enc0 encUnary
    refine anyWithInput (range.comp (hnM.comp (hi0.comp (fst enc0 encUnary)))) ?_
    let enc2 := encPair enc1 encUnary
    refine anyWithInput
      (range.comp (hnH.comp (hi0.comp ((fst enc0 encUnary).comp (fst enc1 encUnary))))) ?_
    let enc3 := encPair enc2 encUnary
    have hq3 : ComputableInPolyTime
        (fun r : ((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1) enc3 enc0 :=
      (fst enc0 encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    refine anyWithInput (range.comp (hnM.comp (hi0.comp hq3))) ?_
    let enc4 := encPair enc3 encUnary
    have hq4 := hq3.comp (fst enc3 encUnary)
    have hi4 := hi0.comp hq4
    have hmask4 : ComputableInPolyTime
        (fun r : (((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.1.2)
        enc4 (encList encBool) := (snd encI (encList encBool)).comp ((fst _ _).comp hq4)
    have hsH1_4 : ComputableInPolyTime
        (fun r : (((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
        enc4 encUnary :=
      (snd enc0 encUnary).comp
        ((fst enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary)))
    have hsM1_4 : ComputableInPolyTime
        (fun r : (((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2)
        enc4 encUnary := (snd enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hsH2_4 : ComputableInPolyTime
        (fun r : (((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
        enc4 encUnary := (snd enc2 encUnary).comp (fst enc3 encUnary)
    have hsM2_4 : ComputableInPolyTime
        (fun r : (((((TailSynthesisInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.2)
        enc4 encUnary := snd enc3 encUnary
    have hidx4 := unary_add'
      (unary_mul' (unary_add' (unary_mul' hsH1_4 (hnM.comp hi4)) hsM1_4) (hP.comp hi4))
      (unary_add' (unary_mul' hsH2_4 (hnM.comp hi4)) hsM2_4)
    refine bool_and' (listGetDWithInput hmask4 hidx4 false) ?_
    refine anyWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc5 := encPair enc4 encUnary
    refine anyWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc6 := encPair enc5 encUnary
    have h46 : ComputableInPolyTime
        (fun r => r.1.1) enc6 enc4 := (fst enc4 encUnary).comp (fst enc5 encUnary)
    have hq6 := hq4.comp h46
    have hi6 := hi0.comp hq6
    have hv6 : ComputableInPolyTime (fun r => r.1.1.1.1.1.1.2) enc6 encUnary :=
      (snd _ _).comp hq6
    have hx1_6 : ComputableInPolyTime (fun r => r.1.2) enc6 encUnary :=
      (snd enc4 encUnary).comp (fst enc5 encUnary)
    have hx2_6 : ComputableInPolyTime (fun r => r.2) enc6 encUnary := snd enc5 encUnary
    have heH1 := FinMealy.computableInPolyTime_stepAt (hH.comp hi6) (hsH1_4.comp h46) hx1_6
    have heH2 := FinMealy.computableInPolyTime_stepAt (hH.comp hi6) (hsH2_4.comp h46) hx2_6
    have heM1 := FinMealy.computableInPolyTime_stepAt (hM.comp hi6) (hsM1_4.comp h46) hx1_6
    have heM2 := FinMealy.computableInPolyTime_stepAt (hM.comp hi6) (hsM2_4.comp h46) hx2_6
    have hp1 := unary_div' hv6 (hP.comp hi6)
    have hp2 := unary_mod' hv6 (hP.comp hi6)
    have htH1 := unary_div' hp1 (hnM.comp hi6)
    have htM1 := unary_mod' hp1 (hnM.comp hi6)
    have htH2 := unary_div' hp2 (hnM.comp hi6)
    have htM2 := unary_mod' hp2 (hnM.comp hi6)
    exact bool_and' (bool_and' (bool_and' (bool_and'
      (unary_beq heH1.snd' heH2.snd') (unary_beq heH1.fst' htH1))
      (unary_beq heM1.fst' htM1)) (unary_beq heH2.fst' htH2)) (unary_beq heM2.fst' htM2)
  have hmask : ComputableInPolyTime
      (fun inst : TailSynthesisInstance =>
        let P := inst.head.rows.length * inst.target.rows.length
        let initP := inst.head.init * inst.target.rows.length + inst.target.init
        reachMask (P * P) (initP * P + initP) (syncInEdge kX inst.head inst.target))
      encI (encList encBool) :=
    computableInPolyTime_reachMask (unary_mul' hP hP) (unary_add' (unary_mul' hinitP hP) hinitP)
      hedge
  unfold feasibleCheck
  have h1 := (FinMealy.computableInPolyTime_wellFormedBool kX kY).comp hH
  have h2 := (FinMealy.computableInPolyTime_wellFormedBool kX kZ).comp hM
  have h3 : ComputableInPolyTime (fun _ : TailSynthesisInstance => decide (kY = 0 ∨ 0 < kZ))
      encI encBool := const _
  have h4 : ComputableInPolyTime
      (fun inst : TailSynthesisInstance =>
        let H := inst.head
        let M := inst.target
        let nH := H.rows.length
        let nM := M.rows.length
        let P := nH * nM
        let initP := H.init * nM + M.init
        let mask := reachMask (P * P) (initP * P + initP) (syncInEdge kX H M)
        (List.range nH).all fun sH₁ =>
          (List.range nM).all fun sM₁ =>
            (List.range nH).all fun sH₂ =>
              (List.range nM).all fun sM₂ =>
                !(mask.getD ((sH₁ * nM + sM₁) * P + (sH₂ * nM + sM₂)) false) ||
                  (List.range kX).all fun x₁ =>
                    (List.range kX).all fun x₂ =>
                      !((H.stepAt sH₁ x₁).2 == (H.stepAt sH₂ x₂).2) ||
                        ((M.stepAt sM₁ x₁).2 == (M.stepAt sM₂ x₂).2))
      encI encBool := by
    refine allWithInput (range.comp hnH) ?_
    let enc1 := encPair encI encUnary
    refine allWithInput (range.comp (hnM.comp (fst encI encUnary))) ?_
    let enc2 := encPair enc1 encUnary
    refine allWithInput (range.comp (hnH.comp ((fst encI encUnary).comp (fst enc1 encUnary)))) ?_
    let enc3 := encPair enc2 encUnary
    have hi3 : ComputableInPolyTime
        (fun r : ((TailSynthesisInstance × ℕ) × ℕ) × ℕ => r.1.1.1) enc3 encI :=
      (fst encI encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    refine allWithInput (range.comp (hnM.comp hi3)) ?_
    let enc4 := encPair enc3 encUnary
    have hi4 := hi3.comp (fst enc3 encUnary)
    have hsH1_4 : ComputableInPolyTime
        (fun r : (((TailSynthesisInstance × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2) enc4 encUnary :=
      (snd encI encUnary).comp
        ((fst enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary)))
    have hsM1_4 : ComputableInPolyTime
        (fun r : (((TailSynthesisInstance × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2) enc4 encUnary :=
      (snd enc1 encUnary).comp ((fst enc2 encUnary).comp (fst enc3 encUnary))
    have hsH2_4 : ComputableInPolyTime
        (fun r : (((TailSynthesisInstance × ℕ) × ℕ) × ℕ) × ℕ => r.1.2) enc4 encUnary :=
      (snd enc2 encUnary).comp (fst enc3 encUnary)
    have hsM2_4 : ComputableInPolyTime
        (fun r : (((TailSynthesisInstance × ℕ) × ℕ) × ℕ) × ℕ => r.2) enc4 encUnary :=
      snd enc3 encUnary
    have hidx4 := unary_add'
      (unary_mul' (unary_add' (unary_mul' hsH1_4 (hnM.comp hi4)) hsM1_4) (hP.comp hi4))
      (unary_add' (unary_mul' hsH2_4 (hnM.comp hi4)) hsM2_4)
    refine bool_or' (bool_not.comp (listGetDWithInput (hmask.comp hi4) hidx4 false)) ?_
    refine allWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc5 := encPair enc4 encUnary
    refine allWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc6 := encPair enc5 encUnary
    have h46 : ComputableInPolyTime (fun r => r.1.1) enc6 enc4 :=
      (fst enc4 encUnary).comp (fst enc5 encUnary)
    have hi6 := hi4.comp h46
    have hx1_6 : ComputableInPolyTime (fun r => r.1.2) enc6 encUnary :=
      (snd enc4 encUnary).comp (fst enc5 encUnary)
    have hx2_6 : ComputableInPolyTime (fun r => r.2) enc6 encUnary := snd enc5 encUnary
    have heH1 := FinMealy.computableInPolyTime_stepAt (hH.comp hi6) (hsH1_4.comp h46) hx1_6
    have heH2 := FinMealy.computableInPolyTime_stepAt (hH.comp hi6) (hsH2_4.comp h46) hx2_6
    have heM1 := FinMealy.computableInPolyTime_stepAt (hM.comp hi6) (hsM1_4.comp h46) hx1_6
    have heM2 := FinMealy.computableInPolyTime_stepAt (hM.comp hi6) (hsM2_4.comp h46) hx2_6
    exact bool_or' (bool_not.comp (unary_beq heH1.snd' heH2.snd'))
      (unary_beq heM1.snd' heM2.snd')
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-- **Tail Synthesis Feasibility is in `P` (`main.tex`, Section 5.1)**: for every fixed
triple of finite alphabets `Fin kX`, `Fin kY`, `Fin kZ`, deciding whether there exists a
finite tail Mealy machine `T` with `T ∘ H ≡ M` belongs to `P`. -/
theorem tailSynthesisFeasible_mem_P (kX kY kZ : ℕ) :
    TailSynthesisFeasible kX kY kZ ∈ P encTailSynthesisInstance :=
  mem_P.mpr ⟨feasibleCheck kX kY kZ, computableInPolyTime_feasibleCheck kX kY kZ,
    feasibleCheck_eq_true_iff kX kY kZ⟩

end Papers.arxiv_2105_10292
