module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.FullFQMDistBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full FQM Hybrid `h2 → h3_full` (Counterfeiting, `main.tex:647-656`)

Proves the per-banknote distinguishing-game step bound `fullH2StepCounterfeitWin_step_diff_le`
and telescoping bound `fullFQM_h2_h3full_counterfeit` between hybrid `h2` and hybrid `h3_full`
for Full FQM counterfeiting adversaries.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-- Single-banknote step bound `|h2Step(step) - h2Step(step + 1)|` for counterfeiting. -/
theorem fullH2StepCounterfeitWin_step_diff_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam step : ℕ) (hstep : step < A.m_notes lam) :
    |fullH2StepCounterfeitWin A lam step - fullH2StepCounterfeitWin A lam (step + 1)| ≤
      2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
        ((125 / 144 : ℝ) ^ (P.t lam / 4) +
          (((P.t lam + 3) / 4 : ℕ) : ℝ) *
            (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
      64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
      2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))) := by
  set r₀ : Fin (A.m_notes lam) := ⟨step, hstep⟩
  set N := P.N lam
  set C := P.C lam
  set m := P.m lam
  set t := P.t lam
  set T_tot : ℕ := A.T lam + 2 * A.u lam
  have hNC : 0 < N - C := by have := P.C_lt_N lam; omega
  set q₀ : DistQuery N C (2 * m) := (⟨0, hNC⟩, false, 0)
  have : Finite (SimpleMSK N (2 * m) t) := finite_simpleMSK N (2 * m) t
  let : Fintype (SimpleMSK N (2 * m) t) := Fintype.ofFinite _
  let : Fintype (FullDistAux P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set p := simpleSetupPMF N (2 * m) t (by have := P.m_pos lam; omega)
  let Wsim := FullMultiSimW P Enc Sig (A.u lam) lam (A.W₀ lam)
  let viewOf : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      FullAdvView P Enc Sig A.m_notes lam := fun msk aux =>
    (mkCorruptedSVKs aux.pk aux.sk aux.encKeys msk.toIAll msk.toJAll, fun r => (aux.c r, aux.σ r))
  let vpOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool := fun aux c' σ' =>
    Sig.verify lam aux.pk c' σ' && (findNoteIdx aux.c c').isSome
  let useOOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Bool := fun aux c' =>
    decide (findNoteIdx aux.c c' = some r₀)
  let routeOf : FullDistAux P Enc Sig A.m_notes lam →
      (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool := fun aux c' σ' =>
    vpOf aux c' σ' && useOOf aux c'
  let Vother : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      Fin (N - C) → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun msk aux id c' =>
    match findNoteIdx aux.c c' with
    | some r =>
      if r = r₀ then ⊥
      else if r.1 < step then (aux.bvOther r).A
      else userSubspaceV ((aux.bvOther r).toSimpleMSK msk.toIAll msk.toJAll) ⟨id.1, by omega⟩
    | none => ⊥
  let Wother : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      Fin (N - C) → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun msk aux id c' =>
    match findNoteIdx aux.c c' with
    | some r =>
      if r = r₀ then ⊥
      else if r.1 < step then orthComplement (aux.bvOther r).A
      else userSubspaceW ((aux.bvOther r).toSimpleMSK msk.toIAll msk.toJAll) ⟨id.1, by omega⟩
    | none => ⊥
  let Ofixed : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      FullVerQuery P Enc Sig lam → Bool := fun msk aux =>
    genFullVerOracle (vpOf aux) (Vother msk aux) (Wother msk aux)
  let circ : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      (DistQuery N C (2 * m) → Bool) →
      ValueState (DistQuery N C (2 * m)) Bool Wsim ≃ₗᵢ[ℂ]
        ValueState (DistQuery N C (2 * m)) Bool Wsim := fun msk aux O =>
    (simFullRun (Aux := Fin (A.u lam) → Bool × Bool × Bool)
      (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam) O).trans
      (verFullMultiCircuit q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
        (Vother msk aux) (Wother msk aux) (A.u lam) le_rfl O)
  have hcirc : ∀ msk aux, ∃ U : ℕ →
      ValueState (DistQuery N C (2 * m)) Bool Wsim →ₗᵢ[ℂ]
        ValueState (DistQuery N C (2 * m)) Bool Wsim,
      ∀ O ψ, circ msk aux O ψ = runValue phaseStep U ψ O T_tot := fun msk aux =>
    isPhaseCircuit_exists_runValue (isPhaseCircuit_trans
      (isPhaseCircuit_simFullRun (Aux := Fin (A.u lam) → Bool × Bool × Bool)
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam))
      (isPhaseCircuit_verFullMultiCircuit q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
        (Vother msk aux) (Wother msk aux) (A.u lam) le_rfl))
  let Usim := fun msk aux => (hcirc msk aux).choose
  let hUsim := fun msk aux => (hcirc msk aux).choose_spec
  let ψsim : SimpleMSK N (2 * m) t → FullDistAux P Enc Sig A.m_notes lam →
      ValueState (DistQuery N C (2 * m)) Bool Wsim := fun msk aux =>
    let A_fn : Fin (A.m_notes lam) → SubspaceZ2 (2 * m) := fun r =>
      (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A
    let ψ₀ := A.E lam (viewOf msk aux) (multiSubspaceState A_fn)
    WithLp.toLp 2 fun p =>
      if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = (fun _ => (false, false, false)) then
        ψ₀.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      else 0
  let outSim : DistQuery N C (2 * m) × Bool × Wsim → Bool := fun p =>
    decide (A.m_notes lam + 1 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) =>
      ((p.2.2.2.2.2 k).1 && (p.2.2.2.2.2 k).2.1 && (p.2.2.2.2.2 k).2.2) = true))
  have hψ_norm : ∀ msk aux, ‖ψsim msk aux‖ = 1 := by
    intro msk aux
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    let eP : (DistQuery N C (2 * m) × Bool × Wsim) ≃
        ((FullVerQuery P Enc Sig lam × Bool ×
          ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam)) ×
          (DistQuery N C (2 * m) × Bool × (Fin (A.u lam) → Bool × Bool × Bool))) :=
      { toFun := fun p => ((p.2.2.1, p.2.2.2.1, p.2.2.2.2.1), (p.1, p.2.1, p.2.2.2.2.2))
        invFun := fun q => (q.2.1, q.2.2.1, q.1.1, q.1.2.1, q.1.2.2, q.2.2.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hsum : ∑ p₁, ∑ a, ‖(ψsim msk aux).ofLp (eP.symm (p₁, a))‖ ^ 2 =
        ‖A.E lam (viewOf msk aux) (multiSubspaceState (fun r =>
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [sum_eq_single (q₀, false, fun _ => (false, false, false))
        (fun a _ hne => by
          have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = fun _ => (false, false, false)) := by
            rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
          change ‖if a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = fun _ => (false, false, false) then _
            else 0‖ ^ 2 = 0
          simp [hnot])
        (fun h => absurd (mem_univ _) h)]
      change ‖if q₀ = q₀ ∧ false = false ∧
          (fun _ : Fin (A.u lam) => (false, false, false)) = fun _ => (false, false, false) then
            (A.E lam (viewOf msk aux) _).ofLp p₁ else 0‖ ^ 2 = _
      simp
    rw [hsum, (A.E lam _).norm_map, norm_multiSubspaceState, one_pow]
  have hprob_eq : ∀ msk aux (O : DistQuery N C (2 * m) → Bool)
      (V_O W_O : Fin (N - C) → SubspaceZ2 (2 * m)),
      (∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W_O id)) →
      (∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V_O id)) →
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim O T_tot =
        fullCounterfeitInstWin A lam (viewOf msk aux)
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
          (fun id c' => if useOOf aux c' = true then V_O id else Vother msk aux id c')
          (fun id c' => if useOOf aux c' = true then W_O id else Wother msk aux id c') := by
    intro msk aux O V_O W_O hO0 hO1
    set Vc : Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) :=
      fun id c' => if useOOf aux c' = true then V_O id else Vother msk aux id c'
    set Wc : Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) :=
      fun id c' => if useOOf aux c' = true then W_O id else Wother msk aux id c'
    set O_comb : FullVerQuery P Enc Sig lam → Bool := fun q_f =>
      if routeOf aux q_f.2.2.2.1 q_f.2.2.2.2 = true then O (q_f.1, q_f.2.1, q_f.2.2.1)
      else Ofixed msk aux q_f
    have hO_eq : O_comb = genFullVerOracle (vpOf aux) Vc Wc := by
      funext ⟨id, isV, x, c', σ'⟩
      dsimp only [O_comb, Ofixed, routeOf, Vc, Wc]
      rw [genFullVerOracle_apply, genFullVerOracle_apply]
      by_cases hvp : vpOf aux c' σ' = true
      · simp only [hvp, Bool.true_and, ↓reduceIte]
        by_cases hu : useOOf aux c' = true
        · simp only [hu, ↓reduceIte]
          cases isV
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Bool.eq_iff_iff.mpr (by rw [hO0, subspaceOracle_eq_true])
          · simp only [↓reduceIte]
            exact Bool.eq_iff_iff.mpr (by rw [hO1, subspaceOracle_eq_true])
        · simp [hu]
      · simp [hvp]
    set ψ₀ := A.E lam (viewOf msk aux) (multiSubspaceState (fun r =>
      (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A))
    set Φ := runValue phaseStep (A.U lam (viewOf msk aux)) ψ₀ O_comb (A.T lam)
    have hsim : simFullRun (Aux := Fin (A.u lam) → Bool × Bool × Bool)
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) (A.T lam) O (ψsim msk aux) =
        WithLp.toLp 2 fun p =>
          if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = (fun _ => (false, false, false)) then
            Φ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
          else 0 := by
      ext ⟨q_d, v_d, q_f, v_f, w, ω⟩
      exact simFullRun_apply (Aux := Fin (A.u lam) → Bool × Bool × Bool)
        (routeOf aux) (Ofixed msk aux) (A.U lam (viewOf msk aux)) O ψ₀ q₀
        (fun _ => (false, false, false)) (A.T lam) q_d v_d q_f v_f w ω
    rw [algAcceptProb_eq, ← hUsim msk aux O (ψsim msk aux), fullCounterfeitInstWin_eq,
      genFullCounterfeitProb_eq, ← hO_eq]
    dsimp only [circ]
    rw [LinearIsometryEquiv.trans_apply, hsim]
    let eOut : (DistQuery N C (2 * m) × Bool × Wsim) ≃
        ((Fin (A.u lam) → Bool × Bool × Bool) ×
          ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) ×
            (FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)) ×
          (DistQuery N C (2 * m) × Bool)) :=
      { toFun := fun p =>
          (p.2.2.2.2.2, ((p.2.2.2.2.1.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1.2), (p.1, p.2.1)))
        invFun := fun q =>
          (q.2.2.1, q.2.2.2, q.2.1.2.1, q.2.1.2.2.1, (q.2.1.1, q.2.1.2.2.2), q.1)
        left_inv := fun ⟨_, _, _, _, ⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [sum_filter, ← Fintype.sum_equiv eOut.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hwin : A.m_notes lam + 1 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) =>
        ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)
    · simp only [hwin, ↓reduceIte]
      rw [Fintype.sum_prod_type, genFullVerMultiOp_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun ⟨f, q_f, v_f, w⟩ _ => ?_
      rw [sum_eq_single (q₀, false)
        (fun a _ hne => by
          have hout : outSim (eOut.symm (ω, (f, q_f, v_f, w), a)) = true := by
            dsimp only [outSim, eOut]; exact decide_eq_true hwin
          simp only [hout, ↓reduceIte]
          change ‖(verFullMultiCircuit q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
            (Vother msk aux) (Wother msk aux) (A.u lam) le_rfl O _).ofLp
            (a.1, a.2, q_f, v_f, (f, w), ω)‖ ^ 2 = 0
          rw [verFullMultiCircuit_apply q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
            (Vother msk aux) (Wother msk aux) O V_O W_O hO0 hO1 Φ (A.u lam) le_rfl]
          split_ifs with hc
          · exact absurd (Prod.ext hc.1 hc.2.1) hne
          · simp)
        (fun h => absurd (mem_univ _) h)]
      have hout : outSim (eOut.symm (ω, (f, q_f, v_f, w), q₀, false)) = true := by
        dsimp only [outSim, eOut]; exact decide_eq_true hwin
      simp only [hout, ↓reduceIte]
      change ‖(verFullMultiCircuit q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
        (Vother msk aux) (Wother msk aux) (A.u lam) le_rfl O _).ofLp
        (q₀, false, q_f, v_f, (f, w), ω)‖ ^ 2 = _
      rw [verFullMultiCircuit_apply q₀ (A.ids lam (viewOf msk aux)) (vpOf aux) (useOOf aux)
        (Vother msk aux) (Wother msk aux) O V_O W_O hO0 hO1 Φ (A.u lam) le_rfl]
      split_ifs with hc
      · rfl
      · exact absurd ⟨rfl, rfl, fun j hj => absurd hj (not_le_of_gt j.isLt)⟩ hc
    · simp only [hwin, ↓reduceIte]
      refine sum_eq_zero fun x _ => ?_
      have hout : outSim (eOut.symm (ω, x)) ≠ true := by
        dsimp only [outSim, eOut]
        intro hd; exact hwin (of_decide_eq_true hd)
      split_ifs with ho
      · exact absurd ho hout
      · rfl
  have hfull_eq : ∀ msk aux,
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim (oFull msk.A) T_tot =
        fullCounterfeitInstWin A lam (viewOf msk aux)
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
          (stepSubspaceV (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
          (stepSubspaceW (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c) := by
    intro msk aux
    rw [hprob_eq msk aux (oFull msk.A) (fun _ => msk.A) (fun _ => orthComplement msk.A)
      (fun id x => by rw [oFull_false_eq_true_iff, orthComplement_orthComplement])
      (fun id x => oFull_true_eq_true_iff msk.A id x)]
    have hV : (fun id c' => if useOOf aux c' = true then msk.A else Vother msk aux id c') =
        stepSubspaceV (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c := by
      funext id c'
      rw [stepSubspaceV_eq]
      dsimp only [useOOf, Vother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          have hlt : r₀.1 < step + 1 := Nat.lt_succ_self step
          simp [hlt, SimpleMSK.toBanknoteVectors_A]
        · have hne : r.1 ≠ step := fun h => hr (Fin.ext h)
          have hiff : r.1 < step + 1 ↔ r.1 < step := by omega
          simp [hr, hiff]
    have hW : (fun id c' => if useOOf aux c' = true then orthComplement msk.A
          else Wother msk aux id c') =
        stepSubspaceW (P := P) (Enc := Enc) (step + 1) msk.toIAll msk.toJAll
          (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c := by
      funext id c'
      rw [stepSubspaceW_eq]
      dsimp only [useOOf, Wother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          have hlt : r₀.1 < step + 1 := Nat.lt_succ_self step
          simp [hlt, SimpleMSK.toBanknoteVectors_A]
        · have hne : r.1 ≠ step := fun h => hr (Fin.ext h)
          have hiff : r.1 < step + 1 ↔ r.1 < step := by omega
          simp [hr, hiff]
    rw [hV, hW]
  have hfran_eq : ∀ msk aux (M : stabilizerGroup msk.A),
      algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
        (oFran C (applyMatrix C msk M)) T_tot =
        fullCounterfeitInstWin A lam (viewOf (applyMatrix C msk M) aux)
          (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) (vpOf aux)
          (stepSubspaceV (P := P) (Enc := Enc) step
            (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll
            (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c)
          (stepSubspaceW (P := P) (Enc := Enc) step
            (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll
            (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c) := by
    intro msk aux M
    set msk' := applyMatrix C msk M
    have hview : viewOf msk' aux = viewOf msk aux := by
      dsimp only [viewOf]; congr 1
      exact mkCorruptedSVKs_applyMatrix aux.pk aux.sk aux.encKeys msk M
    have hVoth : Vother msk' aux = Vother msk aux := by
      funext id c'; dsimp only [Vother]
      cases findNoteIdx aux.c c' with
      | none => rfl
      | some r =>
        by_cases hr : r = r₀
        · simp [hr]
        · by_cases hlt : r.1 < step
          · simp [hr, hlt]
          · simp only [hr, hlt, ↓reduceIte]
            exact userSubspaceV_toSimpleMSK_applyMatrix (aux.bvOther r) msk M _
    have hWoth : Wother msk' aux = Wother msk aux := by
      funext id c'; dsimp only [Wother]
      cases findNoteIdx aux.c c' with
      | none => rfl
      | some r =>
        by_cases hr : r = r₀
        · simp [hr]
        · by_cases hlt : r.1 < step
          · simp [hr, hlt]
          · simp only [hr, hlt, ↓reduceIte]
            exact userSubspaceW_toSimpleMSK_applyMatrix (aux.bvOther r) msk M _
    have hAfn : (fun r => (Function.update aux.bvOther r₀ msk'.toBanknoteVectors r).A) =
        (fun r => (Function.update aux.bvOther r₀ msk.toBanknoteVectors r).A) := by
      funext r; by_cases hr : r = r₀
      · subst hr; simp [SimpleMSK.toBanknoteVectors_A, msk', applyMatrix_A]
      · simp [hr]
    rw [hprob_eq msk aux (oFran C msk')
      (fun id => userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id => userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩)
      (fun id x => oFran_false_eq_true_iff (C := C) msk' id x)
      (fun id x => oFran_true_eq_true_iff (C := C) msk' id x)]
    have hV : (fun id c' => if useOOf aux c' = true then
          userSubspaceV msk' ⟨id.1, by have := id.isLt; omega⟩ else Vother msk aux id c') =
        stepSubspaceV (P := P) (Enc := Enc) step msk'.toIAll msk'.toJAll
          (Function.update aux.bvOther r₀ msk'.toBanknoteVectors) aux.c := by
      funext id c'
      rw [← hVoth, stepSubspaceV_eq]
      dsimp only [useOOf, Vother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          simp [r₀, SimpleMSK.toBanknoteVectors_toSimpleMSK]
        · simp [hr]
    have hW : (fun id c' => if useOOf aux c' = true then
          userSubspaceW msk' ⟨id.1, by have := id.isLt; omega⟩ else Wother msk aux id c') =
        stepSubspaceW (P := P) (Enc := Enc) step msk'.toIAll msk'.toJAll
          (Function.update aux.bvOther r₀ msk'.toBanknoteVectors) aux.c := by
      funext id c'
      rw [← hWoth, stepSubspaceW_eq]
      dsimp only [useOOf, Wother]
      let inst₀ : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam) := inferInstance
      have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = none ∨
          ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' = some r := by
        cases @findNoteIdx (A.m_notes lam) _ inst₀ aux.c c' <;> simp
      have hfind : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst₀ aux.c c' := fun d =>
        congrArg (fun inst =>
          @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) inst aux.c c')
          (Subsingleton.elim d inst₀)
      rcases hcases with h | ⟨r, h⟩
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = none :=
          fun d => (hfind d).trans h
        simp [h']
      · have h' : ∀ d : DecidableEq (Fin (2 * P.m lam) → Enc.CT lam),
            @findNoteIdx (A.m_notes lam) (Fin (2 * P.m lam) → Enc.CT lam) d aux.c c' = some r :=
          fun d => (hfind d).trans h
        simp only [h']
        by_cases hr : r = r₀
        · subst hr
          simp [r₀, SimpleMSK.toBanknoteVectors_toSimpleMSK]
        · simp [hr]
    rw [hV, hW, fullCounterfeitInstWin_eq, fullCounterfeitInstWin_eq, hview, hAfn]
  have hexpand : ∀ k : ℕ, fullH2StepCounterfeitWin A lam k =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            fullCounterfeitInstWin A lam (viewOf msk aux)
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c) := by
    intro k
    rw [fullH2StepCounterfeitWin_eq, fullExpGame_eq_bind_sample,
      fullExpSamplePMF_eq_bind_msk_aux P Enc Sig A.m_notes lam r₀, PMF.bind_bind]
    have hbind : ((p.bind fun msk =>
        (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).bind fun aux =>
          bernoulliOfReal
            (fullCounterfeitInstWin A lam (viewOf msk aux)
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) k msk.toIAll msk.toJAll
                (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c))
            (fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
            (fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : Game) =
        p.bind fun msk =>
          ((fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).map
            (FullDistAux.toSample r₀ msk)).bind fun x =>
            bernoulliOfReal
              (fullCounterfeitInstWin A lam
                (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
                x.bv (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
                (stepSubspaceV (P := P) (Enc := Enc) k x.I_all x.J_all x.bv x.c)
                (stepSubspaceW (P := P) (Enc := Enc) k x.I_all x.J_all x.bv x.c))
              (fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
              (fullCounterfeitInstWin_le_one A lam _ _ _ _ _) := by
      congr 1; funext msk; rw [PMF.bind_map]
      congr 1; funext aux
      simp only [Function.comp_def, FullDistAux.toSample_pk, FullDistAux.toSample_sk,
        FullDistAux.toSample_encKeys, FullDistAux.toSample_I_all, FullDistAux.toSample_J_all,
        FullDistAux.toSample_bv, FullDistAux.toSample_c, FullDistAux.toSample_σ]
      rfl
    rw [← hbind, succProb_bind_game]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    exact succProb_bind_bernoulli _ _ _ _
  have hstep_eq : fullH2StepCounterfeitWin A lam step =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot := by
    let gStep : SimpleMSK N (2 * m) t → ℝ := fun msk =>
      ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
          fullCounterfeitInstWin A lam (viewOf msk aux)
            (Function.update aux.bvOther r₀ msk.toBanknoteVectors) (vpOf aux)
            (stepSubspaceV (P := P) (Enc := Enc) step msk.toIAll msk.toJAll
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
            (stepSubspaceW (P := P) (Enc := Enc) step msk.toIAll msk.toJAll
              (Function.update aux.bvOther r₀ msk.toBanknoteVectors) aux.c)
    have hts : fullH2StepCounterfeitWin A lam step =
        ∑' msk : SimpleMSK N (2 * m) t, (p msk).toReal * gStep msk := by
      rw [tsum_fintype]; exact hexpand step
    rw [hts, expected_simpleSetupPMF_eq_avg_applyMatrix (C := C) _ gStep, tsum_fintype]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    have hswap : (∑ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal * gStep (applyMatrix C msk M)) =
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            ∑ M : stabilizerGroup msk.A,
              (uniformStabilizerPMF msk.A M).toReal *
                algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
                  (oFran C (applyMatrix C msk M)) T_tot := by
      dsimp only [gStep]
      have hrew : ∀ (M : stabilizerGroup msk.A) (aux : FullDistAux P Enc Sig A.m_notes lam),
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ (applyMatrix C msk M) aux).toReal *
            fullCounterfeitInstWin A lam (viewOf (applyMatrix C msk M) aux)
              (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) (vpOf aux)
              (stepSubspaceV (P := P) (Enc := Enc) step (applyMatrix C msk M).toIAll
                (applyMatrix C msk M).toJAll
                (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c)
              (stepSubspaceW (P := P) (Enc := Enc) step (applyMatrix C msk M).toIAll
                (applyMatrix C msk M).toJAll
                (Function.update aux.bvOther r₀ (applyMatrix C msk M).toBanknoteVectors) aux.c) =
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
              (oFran C (applyMatrix C msk M)) T_tot := fun M aux => by
        rw [fullDistAuxPMF_applyMatrix, ← hfran_eq msk aux M]
      simp_rw [hrew, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun aux _ => ?_
      refine sum_congr rfl fun M _ => by ring
    rw [hswap]
    refine sum_congr rfl fun aux _ => ?_
    rw [distProbFran_eq]
  have hsucc_eq : fullH2StepCounterfeitWin A lam (step + 1) =
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot := by
    rw [hexpand (step + 1)]
    refine sum_congr rfl fun msk _ => ?_
    congr 1
    refine sum_congr rfl fun aux _ => ?_
    rw [distProbFull_eq, hfull_eq msk aux]
  set B : ℝ := 2 * √((T_tot : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (t / 8)))
  have hB : 0 ≤ B := by positivity
  have hadv_le_one : ∀ msk aux,
      distAdv C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot ≤ 1 := by
    intro msk aux
    let : Fintype (stabilizerGroup msk.A) := Fintype.ofFinite _
    have h0 : 0 ≤ distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot := by
      rw [distProbFull_eq]; exact algAcceptProb_nonneg _ _ _ _ _ _
    have h1 : distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot ≤ 1 := by
      rw [distProbFull_eq]; exact algAcceptProb_le_one _ _ (hψ_norm msk aux) _ _ _
    have hcard_pos : (0 : ℝ) < (Fintype.card (stabilizerGroup msk.A) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hw_sum : ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal = 1 := by
      have hpt : ∀ M : stabilizerGroup msk.A,
          (uniformStabilizerPMF msk.A M).toReal =
            (Fintype.card (stabilizerGroup msk.A) : ℝ)⁻¹ := fun M => by
        rw [uniformStabilizerPMF_apply_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hpt]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hf0 : 0 ≤ distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot := by
      rw [distProbFran_eq]
      exact sum_nonneg fun M _ =>
        mul_nonneg ENNReal.toReal_nonneg (algAcceptProb_nonneg _ _ _ _ _ _)
    have hf1 : distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot ≤ 1 := by
      rw [distProbFran_eq]
      calc ∑ M : stabilizerGroup msk.A,
            (uniformStabilizerPMF msk.A M).toReal *
              algAcceptProb phaseStep (Usim msk aux) (ψsim msk aux) outSim
                (oFran C (applyMatrix C msk M)) T_tot
          ≤ ∑ M : stabilizerGroup msk.A, (uniformStabilizerPMF msk.A M).toReal * 1 :=
            sum_le_sum fun M _ => mul_le_mul_of_nonneg_left
              (algAcceptProb_le_one _ _ (hψ_norm msk aux) _ _ _) ENNReal.toReal_nonneg
        _ = 1 := by simp [hw_sum]
    rw [distAdv_eq, abs_le]
    constructor <;> linarith
  have hq_sum : ∀ msk, ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
      (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal = 1 := by
    intro msk
    have h1 : ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk)
    rw [← ENNReal.toReal_sum (fun aux _ => PMF.apply_ne_top _ aux), h1, ENNReal.toReal_one]
  have hp_sum : ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal = 1 := by
    have h1 : ∑ msk : SimpleMSK N (2 * m) t, p msk = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe p
    rw [← ENNReal.toReal_sum (fun msk _ => PMF.apply_ne_top p msk), h1, ENNReal.toReal_one]
  classical
  have hbad_eq : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * (if IsGood C msk then (0 : ℝ) else 1) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine sum_congr rfl fun msk _ => ?_
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg]
    · intro msk _
      by_cases hg : IsGood C msk <;> simp [Set.indicator, hg, PMF.apply_ne_top]
  rw [hstep_eq, hsucc_eq, ← sum_sub_distrib]
  have htri : |∑ msk : SimpleMSK N (2 * m) t,
        ((p msk).toReal * ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
            (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
              distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot -
         (p msk).toReal * ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
            (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
              distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot)| ≤
      ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
        ((if IsGood C msk then (0 : ℝ) else 1) + B) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun msk _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
        |(fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFran C phaseStep (Usim msk aux) (ψsim msk aux) outSim msk T_tot -
         (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            distProbFull phaseStep (Usim msk aux) (ψsim msk aux) outSim msk.A T_tot| ≤
        ∑ aux : FullDistAux P Enc Sig A.m_notes lam,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk aux).toReal *
            ((if IsGood C msk then (0 : ℝ) else 1) + B) := by
      refine sum_le_sum fun aux _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm, ← distAdv_eq]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hg : IsGood C msk
      · simp only [hg, ↓reduceIte, zero_add]
        exact lemma_avg_case_adv hg phaseStep (Usim msk aux) (hψ_norm msk aux) outSim T_tot
      · simp only [hg, ↓reduceIte]
        linarith [hadv_le_one msk aux]
    exact hinner.trans (by rw [← sum_mul, hq_sum msk, one_mul])
  refine htri.trans ?_
  have hexp : ∑ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal * ((if IsGood C msk then (0 : ℝ) else 1) + B) =
      (p.toOuterMeasure {msk | ¬ IsGood C msk}).toReal + B := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hp_sum, one_mul, hbad_eq]
  rw [hexp]
  have hgood := lemma_good_prob_bound (N := N) (m := m) (t := t) (C := C)
    (P.m_pos lam) (P.hCt lam) (P.ht lam)
  linarith

/-- **Full FQM Hybrid `h2 → h3_full` (counterfeiting, `main.tex:647-656`)**: telescoping across
all `m_notes(λ)` banknotes gives `|h2 - h3_full| ≤ m_notes(λ) * (goodBadBound + distAdvBound)`. -/
theorem fullFQM_h2_h3full_counterfeit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    |fullH2CounterfeitWin A lam - fullH3FullCounterfeitWin A lam| ≤
      (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) := by
  set D : ℝ :=
    2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
      ((125 / 144 : ℝ) ^ (P.t lam / 4) +
        (((P.t lam + 3) / 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
    64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
    2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))
  rw [← fullH2StepCounterfeitWin_zero A lam, fullH3FullCounterfeitWin_eq]
  have htele : ∀ k : ℕ, k ≤ A.m_notes lam →
      |fullH2StepCounterfeitWin A lam 0 - fullH2StepCounterfeitWin A lam k| ≤ (k : ℝ) * D := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 : |fullH2StepCounterfeitWin A lam k - fullH2StepCounterfeitWin A lam (k + 1)| ≤ D :=
        fullH2StepCounterfeitWin_step_diff_le A lam k hk
      have htri : |fullH2StepCounterfeitWin A lam 0 - fullH2StepCounterfeitWin A lam (k + 1)| ≤
          |fullH2StepCounterfeitWin A lam 0 - fullH2StepCounterfeitWin A lam k| +
          |fullH2StepCounterfeitWin A lam k - fullH2StepCounterfeitWin A lam (k + 1)| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (fullH2StepCounterfeitWin A lam 0 - fullH2StepCounterfeitWin A lam k)
            (fullH2StepCounterfeitWin A lam k - fullH2StepCounterfeitWin A lam (k + 1))
      push_cast
      linarith
  exact htele (A.m_notes lam) le_rfl

end Papers.arxiv_2110_09733
