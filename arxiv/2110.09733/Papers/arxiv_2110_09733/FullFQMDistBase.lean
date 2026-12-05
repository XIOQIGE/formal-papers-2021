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

public import Papers.arxiv_2110_09733.FullFQMCircuit
public import Papers.arxiv_2110_09733.FullFQMCPA
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Full FQM Hybrid `h2 → h3_full` Shared Decomposition and Zero Sabotage (`main.tex:647-656`)

This module defines the step-indexed hybrid subspaces `stepSubspaceV/W` interpolating banknote by
banknote from `h2` to `h3_full`, proves zero sabotage in `h3_full` (`fullH3FullSabWin_eq_zero`),
and establishes the exact `simpleSetupPMF` / `FullDistAux` factorization
(`fullExpSamplePMF_eq_bind_msk_aux`) together with stabilizer-action invariance
(`fullDistAuxPMF_applyMatrix`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Step-indexed hybrid subspaces `h2 → h3_full` and zero sabotage in `h3_full` -/

/-- Step-indexed verifier `V`-subspace: banknotes `r < step` use full subspace `A_r`, while
banknotes `r ≥ step` use the honest user's franchised subspace `V_id` (`main.tex:647-656`). -/
def stepSubspaceV {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ} (step : ℕ)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  match findNoteIdx validCs c with
  | some r =>
    if r.1 < step then (bv r).A
    else userSubspaceV ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
  | none => ⊥

theorem stepSubspaceV_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ} (step : ℕ)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceV (P := P) (Enc := Enc) step I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r =>
        if r.1 < step then (bv r).A
        else userSubspaceV ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
      | none => ⊥ := by rfl

/-- Step-indexed verifier `W`-subspace: banknotes `r < step` use `A_r⊥`, while banknotes
`r ≥ step` use the honest user's franchised subspace `W_id` (`main.tex:647-656`). -/
def stepSubspaceW {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ} (step : ℕ)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  match findNoteIdx validCs c with
  | some r =>
    if r.1 < step then orthComplement (bv r).A
    else userSubspaceW ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
  | none => ⊥

theorem stepSubspaceW_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ} (step : ℕ)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceW (P := P) (Enc := Enc) step I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r =>
        if r.1 < step then orthComplement (bv r).A
        else userSubspaceW ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
      | none => ⊥ := by rfl

theorem stepSubspaceV_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceV (P := P) (Enc := Enc) 0 I_all J_all bv validCs =
      recSubspaceV (P := P) (Enc := Enc) I_all J_all bv validCs := by
  funext id c
  rw [stepSubspaceV_eq, recSubspaceV_eq]
  cases findNoteIdx validCs c <;> simp

theorem stepSubspaceW_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceW (P := P) (Enc := Enc) 0 I_all J_all bv validCs =
      recSubspaceW (P := P) (Enc := Enc) I_all J_all bv validCs := by
  funext id c
  rw [stepSubspaceW_eq, recSubspaceW_eq]
  cases findNoteIdx validCs c <;> simp

theorem stepSubspaceV_full {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceV (P := P) (Enc := Enc) m_notes I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r => (bv r).A
      | none => ⊥ := by
  rw [stepSubspaceV_eq]
  cases findNoteIdx validCs c with
  | none => rfl
  | some r => simp [r.isLt]

theorem stepSubspaceW_full {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    stepSubspaceW (P := P) (Enc := Enc) m_notes I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r => orthComplement (bv r).A
      | none => ⊥ := by
  rw [stepSubspaceW_eq]
  cases findNoteIdx validCs c with
  | none => rfl
  | some r => simp [r.isLt]

/-- Hybrid `h2`→`h3_full` step `step` expected counterfeiting win probability. -/
noncomputable def fullH2StepCounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam step : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam (2 * P.m lam * A.m_notes lam)
    (fun pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (stepSubspaceV (P := P) (Enc := Enc) step I J bv c)
        (stepSubspaceW (P := P) (Enc := Enc) step I J bv c))
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH2StepCounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam step : ℕ) :
    fullH2StepCounterfeitWin A lam step =
      (succProbability (fullExpGame A.m_notes lam (2 * P.m lam * A.m_notes lam)
        (fun pk sk ek I J bv c σ =>
          fullCounterfeitInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (stepSubspaceV (P := P) (Enc := Enc) step I J bv c)
            (stepSubspaceW (P := P) (Enc := Enc) step I J bv c))
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

theorem fullH2StepCounterfeitWin_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    fullH2StepCounterfeitWin A lam 0 = fullH2CounterfeitWin A lam := by
  rw [fullH2StepCounterfeitWin_eq, fullH2CounterfeitWin_eq, fullH1'StepCounterfeitWin_eq]
  simp only [stepSubspaceV_zero, stepSubspaceW_zero]

/-- Hybrid `h3_full` expected counterfeiting win probability: all `m_notes` banknotes use full
subspace verification `(A_r, A_r⊥)` (`main.tex:656`). -/
noncomputable def fullH3FullCounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) : ℝ :=
  fullH2StepCounterfeitWin A lam (A.m_notes lam)

theorem fullH3FullCounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    fullH3FullCounterfeitWin A lam = fullH2StepCounterfeitWin A lam (A.m_notes lam) := by rfl

/-- Hybrid `h2`→`h3_full` step `step` expected sabotage win probability. -/
noncomputable def fullH2StepSabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam step : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam (2 * P.m lam * A.m_notes lam)
    (fun pk sk ek I J bv c σ =>
      fullSabInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (stepSubspaceV (P := P) (Enc := Enc) step I J bv c)
        (stepSubspaceW (P := P) (Enc := Enc) step I J bv c))
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH2StepSabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam step : ℕ) :
    fullH2StepSabWin A lam step =
      (succProbability (fullExpGame A.m_notes lam (2 * P.m lam * A.m_notes lam)
        (fun pk sk ek I J bv c σ =>
          fullSabInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (stepSubspaceV (P := P) (Enc := Enc) step I J bv c)
            (stepSubspaceW (P := P) (Enc := Enc) step I J bv c))
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

theorem fullH2StepSabWin_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH2StepSabWin A lam 0 = fullH2SabWin A lam := by
  rw [fullH2StepSabWin_eq, fullH2SabWin_eq, fullH1'StepSabWin_eq]
  simp only [stepSubspaceV_zero, stepSubspaceW_zero]

/-- Hybrid `h3_full` expected sabotage win probability. -/
noncomputable def fullH3FullSabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) : ℝ :=
  fullH2StepSabWin A lam (A.m_notes lam)

theorem fullH3FullSabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH3FullSabWin A lam = fullH2StepSabWin A lam (A.m_notes lam) := by rfl

/-- Zero sabotage in `h3_full`: when all minted banknotes are verified using full `(A_r, A_r⊥)`
verification independent of verifier identity `id`, the second verifier never rejects after the
first accepts (`ac12_lemma21_no_sabotage`). -/
theorem fullH3FullSabWin_eq_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH3FullSabWin A lam = 0 := by
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  rw [fullH3FullSabWin_eq, fullH2StepSabWin_eq, fullExpGame_eq_bind_sample,
    succProb_bind_bernoulli]
  refine sum_eq_zero fun x _ => ?_
  suffices hzero :
      fullSabInstWin A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (stepSubspaceV (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c)
        (stepSubspaceW (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c) = 0 by
    rw [hzero, mul_zero]
  rw [fullSabInstWin_eq, genFullSabProb_eq]
  refine sum_eq_zero fun ω₁ hω₁ => sum_eq_zero fun ω₂ hω₂ => ?_
  rw [norm_sq_eq_sum_singleNoteSlice]
  refine sum_eq_zero fun cs _ => sum_eq_zero fun w _ => ?_
  rw [genFullSabOp_slice, genFullSabOp_slice]
  have h1 : ω₁ = (true, true, true) := by
    rcases ω₁ with ⟨a, b, c⟩
    have hm := (mem_filter.mp hω₁).2
    cases a <;> cases b <;> cases c <;> simp at hm ⊢
  have h2 : ω₂ ≠ (true, true, true) := by
    intro heq
    have hm := (mem_filter.mp hω₂).2
    simp [heq] at hm
  subst h1
  set view : FullAdvView P Enc Sig A.m_notes lam :=
    (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
  set vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool :=
    fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome
  by_cases hvp : vp cs.1 cs.2 = true
  · have hsome : (findNoteIdx x.c cs.1).isSome = true := by
      dsimp only [vp] at hvp; exact (Bool.and_eq_true _ _ |>.mp hvp).2
    rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
    have hV1 : stepSubspaceV (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c
        (A.id₁ lam view) cs.1 = (x.bv r).A := by
      rw [stepSubspaceV_full, hr]
    have hW1 : stepSubspaceW (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c
        (A.id₁ lam view) cs.1 = orthComplement (x.bv r).A := by
      rw [stepSubspaceW_full, hr]
    have hV2 : stepSubspaceV (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c
        (A.id₂ lam view) cs.1 = (x.bv r).A := by
      rw [stepSubspaceV_full, hr]
    have hW2 : stepSubspaceW (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c
        (A.id₂ lam view) cs.1 = orthComplement (x.bv r).A := by
      rw [stepSubspaceW_full, hr]
    rw [blockVerOp_eq, blockVerOp_eq]
    simp only [hvp, ↓reduceIte, hV1, hW1, hV2, hW2]
    rcases ω₂ with ⟨b₀, b₁, b₂⟩
    cases b₀
    · simp
    · simp only [↓reduceIte]
      have hne : (b₁, b₂) ≠ (true, true) := fun h => by
        apply h2; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      rw [← verAcceptOp_eq_verBranch, ac12_lemma21_no_sabotage (x.bv r).A _ hne]
      simp
  · rw [blockVerOp_eq, blockVerOp_eq]
    simp [hvp]

/-! ### `SimpleMSK` ↔ `BanknoteVectors` conversion and `FullDistAux` factorization -/

/-- Extract `BanknoteVectors m` from a `SimpleMSK N (2 * m) t`. -/
def SimpleMSK.toBanknoteVectors {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) :
    BanknoteVectors m where
  A := msk.A
  hA := by have := msk.hA; omega
  v i := msk.v ⟨i.1, by omega⟩
  hv i := msk.hv ⟨i.1, by omega⟩
  w j := msk.w ⟨j.1, by omega⟩
  hw j := msk.hw ⟨j.1, by omega⟩

theorem SimpleMSK.toBanknoteVectors_A {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) :
    msk.toBanknoteVectors.A = msk.A := by rfl

theorem SimpleMSK.toBanknoteVectors_v {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (i : Fin m) :
    msk.toBanknoteVectors.v i = msk.v ⟨i.1, by omega⟩ := by rfl

theorem SimpleMSK.toBanknoteVectors_w {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (j : Fin m) :
    msk.toBanknoteVectors.w j = msk.w ⟨j.1, by omega⟩ := by rfl

/-- Extract `I_all : Fin N → Fin t → Fin m` from `msk : SimpleMSK N (2 * m) t`. -/
def SimpleMSK.toIAll {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) : Fin N → Fin t → Fin m :=
  fun id l => ⟨(msk.I id l).1, by have := (msk.I id l).isLt; omega⟩

/-- Extract `J_all : Fin N → Fin t → Fin m` from `msk : SimpleMSK N (2 * m) t`. -/
def SimpleMSK.toJAll {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) : Fin N → Fin t → Fin m :=
  fun id l => ⟨(msk.J id l).1, by have := (msk.J id l).isLt; omega⟩

theorem SimpleMSK.toIAll_val {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (id : Fin N) (l : Fin t) :
    (msk.toIAll id l).1 = (msk.I id l).1 := by rfl

theorem SimpleMSK.toJAll_val {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (id : Fin N) (l : Fin t) :
    (msk.toJAll id l).1 = (msk.J id l).1 := by rfl

theorem SimpleMSK.toBanknoteVectors_toSimpleMSK {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) :
    msk.toBanknoteVectors.toSimpleMSK msk.toIAll msk.toJAll = msk := by
  refine SimpleMSK.ext (by rw [BanknoteVectors.toSimpleMSK_A, SimpleMSK.toBanknoteVectors_A])
    (funext fun i => ?_) (funext fun j => ?_)
    (funext fun id => funext fun l => ?_) (funext fun id => funext fun l => ?_)
  · rw [BanknoteVectors.toSimpleMSK_v, SimpleMSK.toBanknoteVectors_v]
  · rw [BanknoteVectors.toSimpleMSK_w, SimpleMSK.toBanknoteVectors_w]
  · exact Fin.ext (BanknoteVectors.toSimpleMSK_I _ _ _ id l)
  · exact Fin.ext (BanknoteVectors.toSimpleMSK_J _ _ _ id l)

theorem userIdxI_image_toIAll {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (id : Fin N)
    (i : Fin m) :
    i ∈ Finset.univ.image (msk.toIAll id) ↔ ⟨i.1, by omega⟩ ∈ userIdxI msk id := by
  simp only [userIdxI_eq, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, Fin.ext (by simpa [SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, Fin.ext (by simpa [SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩

theorem userIdxJ_image_toJAll {N m t : ℕ} (msk : SimpleMSK N (2 * m) t) (id : Fin N)
    (j : Fin m) :
    j ∈ Finset.univ.image (msk.toJAll id) ↔ ⟨j.1, by omega⟩ ∈ userIdxJ msk id := by
  simp only [userIdxJ_eq, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, Fin.ext (by simpa [SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, Fin.ext (by simpa [SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩

theorem isAdvEncIdx_toIAll_toJAll_lt {N C m t : ℕ} (hCN : C ≤ N)
    (msk : SimpleMSK N (2 * m) t) (idx : Fin (2 * m)) (h : idx.1 < m) :
    isAdvEncIdx hCN msk.toIAll msk.toJAll idx = true ↔
      (⟨idx.1, by omega⟩ : Fin ((2 * m) / 2)) ∈ advIdxI C msk := by
  rw [isAdvEncIdx_eq]
  simp only [h, ↓reduceDIte, decide_eq_true_eq, mem_advIdxI_iff, userIdxI_eq,
    mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, l, hkl⟩
    refine ⟨⟨N - C + k.1, by omega⟩, by dsimp; omega, l,
      Fin.ext (by simpa [SimpleMSK.toIAll_val] using congrArg Fin.val hkl)⟩
  · rintro ⟨id, hid, l, hl⟩
    refine ⟨⟨id.1 - (N - C), by omega⟩, l, Fin.ext ?_⟩
    have hid_eq : (⟨N - C + (id.1 - (N - C)), by omega⟩ : Fin N) = id := Fin.ext (by dsimp; omega)
    rw [hid_eq]
    simpa [SimpleMSK.toIAll_val] using congrArg Fin.val hl

theorem isAdvEncIdx_toIAll_toJAll_ge {N C m t : ℕ} (hCN : C ≤ N)
    (msk : SimpleMSK N (2 * m) t) (idx : Fin (2 * m)) (h : ¬ idx.1 < m) :
    isAdvEncIdx hCN msk.toIAll msk.toJAll idx = true ↔
      (⟨idx.1 - m, by omega⟩ : Fin ((2 * m) / 2)) ∈ advIdxJ C msk := by
  rw [isAdvEncIdx_eq]
  simp only [h, ↓reduceDIte, decide_eq_true_eq, mem_advIdxJ_iff, userIdxJ_eq,
    mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, l, hkl⟩
    refine ⟨⟨N - C + k.1, by omega⟩, by dsimp; omega, l,
      Fin.ext (by simpa [SimpleMSK.toJAll_val] using congrArg Fin.val hkl)⟩
  · rintro ⟨id, hid, l, hl⟩
    refine ⟨⟨id.1 - (N - C), by omega⟩, l, Fin.ext ?_⟩
    have hid_eq : (⟨N - C + (id.1 - (N - C)), by omega⟩ : Fin N) = id := Fin.ext (by dsimp; omega)
    rw [hid_eq]
    simpa [SimpleMSK.toJAll_val] using congrArg Fin.val hl

theorem isAdvEncIdx_applyMatrix {N C m t : ℕ} (hCN : C ≤ N)
    (msk : SimpleMSK N (2 * m) t) (M : stabilizerGroup msk.A) (idx : Fin (2 * m)) :
    isAdvEncIdx hCN (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll idx =
      isAdvEncIdx hCN msk.toIAll msk.toJAll idx := by
  by_cases h : idx.1 < m
  · apply Bool.eq_iff_iff.mpr
    rw [isAdvEncIdx_toIAll_toJAll_lt hCN _ idx h, isAdvEncIdx_toIAll_toJAll_lt hCN _ idx h,
      advIdxI_applyMatrix]
  · apply Bool.eq_iff_iff.mpr
    rw [isAdvEncIdx_toIAll_toJAll_ge hCN _ idx h, isAdvEncIdx_toIAll_toJAll_ge hCN _ idx h,
      advIdxJ_applyMatrix]

theorem mkCorruptedSVKs_applyMatrix {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) (M : stabilizerGroup msk.A) :
    mkCorruptedSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk encKeys
        (applyMatrix (P.C lam) msk M).toIAll (applyMatrix (P.C lam) msk M).toJAll =
      mkCorruptedSVKs (P := P) (Enc := Enc) (Sig := Sig) pk sk encKeys
        msk.toIAll msk.toJAll := by
  funext k
  set idx : Fin (P.N lam) := ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩
  have hI : Finset.univ.image ((applyMatrix (P.C lam) msk M).toIAll idx) =
      Finset.univ.image (msk.toIAll idx) := by
    ext i
    rw [userIdxI_image_toIAll, userIdxI_image_toIAll, userIdxI_applyMatrix]
  have hJ : Finset.univ.image ((applyMatrix (P.C lam) msk M).toJAll idx) =
      Finset.univ.image (msk.toJAll idx) := by
    ext j
    rw [userIdxJ_image_toJAll, userIdxJ_image_toJAll, userIdxJ_applyMatrix]
  rw [mkCorruptedSVKs_apply, mkCorruptedSVKs_apply]
  refine FullSVK.ext ?_ ?_ ?_ (funext fun i => ?_) (funext fun j => ?_)
  · simp only [mkFullSVK_pk]
  · simp only [mkFullSVK_I]; exact hI
  · simp only [mkFullSVK_J]; exact hJ
  · simp only [mkFullSVK_vKeys]; rw [hI]
  · simp only [mkFullSVK_wKeys]; rw [hJ]

theorem userSubspaceV_toSimpleMSK_applyMatrix {N C m t : ℕ}
    (bv : BanknoteVectors m) (msk : SimpleMSK N (2 * m) t) (M : stabilizerGroup msk.A)
    (id : Fin N) :
    userSubspaceV (bv.toSimpleMSK (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll) id =
      userSubspaceV (bv.toSimpleMSK msk.toIAll msk.toJAll) id := by
  rw [userSubspaceV_eq, userSubspaceV_eq]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and,
    BanknoteVectors.toSimpleMSK_v]
  have hI : ∀ i : Fin ((2 * m) / 2),
      (∃ l, (bv.toSimpleMSK (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll).I id l = i) ↔
      (∃ l, (bv.toSimpleMSK msk.toIAll msk.toJAll).I id l = i) := fun i => by
    have h1 : (∃ l, (bv.toSimpleMSK (applyMatrix C msk M).toIAll
        (applyMatrix C msk M).toJAll).I id l = i) ↔ i ∈ userIdxI (applyMatrix C msk M) id := by
      simp only [userIdxI_eq, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_I,
          SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_I,
          SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩
    have h2 : (∃ l, (bv.toSimpleMSK msk.toIAll msk.toJAll).I id l = i) ↔ i ∈ userIdxI msk id := by
      simp only [userIdxI_eq, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_I,
          SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_I,
          SimpleMSK.toIAll_val] using congrArg Fin.val hl)⟩
    rw [h1, h2, userIdxI_applyMatrix]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hI i).mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hI i).mpr hi, rfl⟩

theorem userSubspaceW_toSimpleMSK_applyMatrix {N C m t : ℕ}
    (bv : BanknoteVectors m) (msk : SimpleMSK N (2 * m) t) (M : stabilizerGroup msk.A)
    (id : Fin N) :
    userSubspaceW (bv.toSimpleMSK (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll) id =
      userSubspaceW (bv.toSimpleMSK msk.toIAll msk.toJAll) id := by
  rw [userSubspaceW_eq, userSubspaceW_eq]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and,
    BanknoteVectors.toSimpleMSK_w]
  have hJ : ∀ j : Fin ((2 * m) / 2),
      (∃ l, (bv.toSimpleMSK (applyMatrix C msk M).toIAll (applyMatrix C msk M).toJAll).J id l = j) ↔
      (∃ l, (bv.toSimpleMSK msk.toIAll msk.toJAll).J id l = j) := fun j => by
    have h1 : (∃ l, (bv.toSimpleMSK (applyMatrix C msk M).toIAll
        (applyMatrix C msk M).toJAll).J id l = j) ↔ j ∈ userIdxJ (applyMatrix C msk M) id := by
      simp only [userIdxJ_eq, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_J,
          SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_J,
          SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩
    have h2 : (∃ l, (bv.toSimpleMSK msk.toIAll msk.toJAll).J id l = j) ↔ j ∈ userIdxJ msk id := by
      simp only [userIdxJ_eq, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_J,
          SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩
      · rintro ⟨l, hl⟩; exact ⟨l, Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_J,
          SimpleMSK.toJAll_val] using congrArg Fin.val hl)⟩
    rw [h1, h2, userIdxJ_applyMatrix]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (hJ j).mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (hJ j).mpr hj, rfl⟩

/-- `simpleSetupPMF N (2 * m) t` equals sampling `(I_all, J_all, bv₀)` independently and mapping
by `BanknoteVectors.toSimpleMSK`. -/
theorem simpleSetupPMF_eq_map_banknoteVectors (N m t : ℕ) (hm : 0 < m) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    ((uniformOfFintype (Fin N → Fin t → Fin m)).bind fun I_all =>
      (uniformOfFintype (Fin N → Fin t → Fin m)).bind fun J_all =>
        (banknoteVectorsPMF m).map fun bv0 => bv0.toSimpleMSK I_all J_all) =
      simpleSetupPMF N (2 * m) t (by omega) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin ((2 * m) / 2)) := ⟨⟨0, by omega⟩⟩
  have hdiv : (2 * m) / 2 = m := by omega
  ext msk
  have hR_val : simpleSetupPMF N (2 * m) t (by omega) msk =
      (uniformSubspacePMF (2 * m) m (by omega) msk.A) *
        (uniformOfFintype (Fin N → Fin t → Fin m) msk.toIAll) *
        (uniformOfFintype (Fin N → Fin t → Fin m) msk.toJAll) *
        (uniformVecTupleInSubspacePMF msk.A m msk.toBanknoteVectors.v) *
        (uniformVecTupleInSubspacePMF (orthComplement msk.A) m msk.toBanknoteVectors.w) := by
    have houter := simpleSetupPMF_toOuterMeasure N (2 * m) t (by omega) {msk}
    rw [PMF.toOuterMeasure_apply_singleton] at houter
    rw [houter, tsum_eq_single msk.A]
    · have hAd : Module.finrank (ZMod 2) msk.A = (2 * m) / 2 := msk.hA
      have hA_eq : uniformSubspacePMF (2 * m) ((2 * m) / 2) (Nat.div_le_self (2 * m) 2) msk.A =
          uniformSubspacePMF (2 * m) m (by omega) msk.A := by
        rw [uniformSubspacePMF_apply, uniformSubspacePMF_apply]
        have h2 : msk.A ∈ subspacesOfDim (2 * m) m := mem_subspacesOfDim.mpr (by omega)
        simp only [h2, ↓reduceIte, hdiv]
      rw [hA_eq]; simp only [hAd, ↓reduceDIte]
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.I]
      · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.J]
        · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.v]
          · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.w]
            · rw [PMF.toOuterMeasure_apply_singleton]
              split_ifs with hv1 hw1
              · rw [PMF.pure_apply_self, mul_one]
                have hI : uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2)) msk.I =
                    uniformOfFintype (Fin N → Fin t → Fin m) msk.toIAll := by
                  rw [uniformOfFintype_apply, uniformOfFintype_apply]; simp [hdiv]
                have hJ : uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2)) msk.J =
                    uniformOfFintype (Fin N → Fin t → Fin m) msk.toJAll := by
                  rw [uniformOfFintype_apply, uniformOfFintype_apply]; simp [hdiv]
                have hv : uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2) msk.v =
                    uniformVecTupleInSubspacePMF msk.A m msk.toBanknoteVectors.v := by
                  rw [uniformVecTupleInSubspacePMF_apply, uniformVecTupleInSubspacePMF_apply]
                  refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => mem_univ _)
                    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun b _ => ⟨⟨b.1, by omega⟩, mem_univ _, Fin.ext rfl⟩)
                    (fun i _ => by rw [SimpleMSK.toBanknoteVectors_v])
                have hw : uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2) msk.w =
                    uniformVecTupleInSubspacePMF (orthComplement msk.A) m
                      msk.toBanknoteVectors.w := by
                  rw [uniformVecTupleInSubspacePMF_apply, uniformVecTupleInSubspacePMF_apply]
                  refine Finset.prod_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => mem_univ _)
                    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun b _ => ⟨⟨b.1, by omega⟩, mem_univ _, Fin.ext rfl⟩)
                    (fun j _ => by rw [SimpleMSK.toBanknoteVectors_w])
                rw [hI, hJ, hv, hw]; ring
              · exact absurd msk.hw hw1
              · exact absurd msk.hv hv1
            · intro w hw_ne
              by_cases hwin : ∀ j, w j ∈ orthComplement msk.A
              · rw [PMF.toOuterMeasure_apply_singleton]
                split_ifs with hv1
                · rw [PMF.pure_apply]
                  split_ifs with h
                  · exact absurd (congrArg SimpleMSK.w h).symm hw_ne
                  · rw [mul_zero]
                · exact absurd msk.hv hv1
              · push Not at hwin; rcases hwin with ⟨j, hj⟩
                have hz : uniformVecTupleInSubspacePMF (orthComplement msk.A)
                    ((2 * m) / 2) w = 0 := by
                  rw [uniformVecTupleInSubspacePMF_apply]
                  exact Finset.prod_eq_zero (mem_univ j)
                    (by rw [uniformInSubspacePMF_apply]; simp [hj])
                rw [hz, zero_mul]
          · intro v hv_ne
            by_cases hvin : ∀ i, v i ∈ msk.A
            · rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
              rw [tsum_eq_zero_iff]; intro w
              by_cases hwin : ∀ j, w j ∈ orthComplement msk.A
              · rw [PMF.toOuterMeasure_apply_singleton]
                split_ifs
                · rw [PMF.pure_apply]
                  split_ifs with h
                  · exact absurd (congrArg SimpleMSK.v h).symm hv_ne
                  · rw [mul_zero]
              · push Not at hwin; rcases hwin with ⟨j, hj⟩
                have hz : uniformVecTupleInSubspacePMF (orthComplement msk.A)
                    ((2 * m) / 2) w = 0 := by
                  rw [uniformVecTupleInSubspacePMF_apply]
                  exact Finset.prod_eq_zero (mem_univ j)
                    (by rw [uniformInSubspacePMF_apply]; simp [hj])
                rw [hz, zero_mul]
            · push Not at hvin; rcases hvin with ⟨i, hi⟩
              have hz : uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2) v = 0 := by
                rw [uniformVecTupleInSubspacePMF_apply]
                exact Finset.prod_eq_zero (mem_univ i)
                  (by rw [uniformInSubspacePMF_apply]; simp [hi])
              rw [hz, zero_mul]
        · intro J hJ_ne
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro v
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro w
          rw [PMF.toOuterMeasure_apply_singleton]
          split_ifs <;>
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg SimpleMSK.J h).symm hJ_ne
            · rw [mul_zero]
      · intro I hI_ne
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro J
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro v
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro w
        rw [PMF.toOuterMeasure_apply_singleton]
        split_ifs <;>
        · rw [PMF.pure_apply]
          split_ifs with h
          · exact absurd (congrArg SimpleMSK.I h).symm hI_ne
          · rw [mul_zero]
    · intro A hA_ne
      split_ifs with hAd
      · rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro I
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro J
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro v
        rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
        rw [tsum_eq_zero_iff]; intro w
        rw [PMF.toOuterMeasure_apply_singleton]
        split_ifs <;>
        · rw [PMF.pure_apply]
          split_ifs with h
          · exact absurd (congrArg SimpleMSK.A h).symm hA_ne
          · rw [mul_zero]
      · rw [mul_zero]
  rw [hR_val, PMF.bind_apply, tsum_eq_single msk.toIAll]
  · rw [PMF.bind_apply, tsum_eq_single msk.toJAll]
    · rw [PMF.map_apply, tsum_eq_single msk.toBanknoteVectors]
      · simp only [SimpleMSK.toBanknoteVectors_toSimpleMSK, ↓reduceIte, banknoteVectorsPMF_apply,
          SimpleMSK.toBanknoteVectors_A]
        ring
      · intro bv hbv
        have hne : ¬ (msk = bv.toSimpleMSK msk.toIAll msk.toJAll) := fun h => by
          apply hbv
          refine BanknoteVectors.ext ?_ (funext fun i => ?_) (funext fun j => ?_)
          · rw [SimpleMSK.toBanknoteVectors_A, ← BanknoteVectors.toSimpleMSK_A bv msk.toIAll
              msk.toJAll]
            exact (congrArg SimpleMSK.A h).symm
          · have hv := congrFun (congrArg SimpleMSK.v h) ⟨i.1, by omega⟩
            simpa [BanknoteVectors.toSimpleMSK_v, SimpleMSK.toBanknoteVectors_v] using hv.symm
          · have hw := congrFun (congrArg SimpleMSK.w h) ⟨j.1, by omega⟩
            simpa [BanknoteVectors.toSimpleMSK_w, SimpleMSK.toBanknoteVectors_w] using hw.symm
        simp [hne]
    · intro J hJ_ne
      rw [PMF.map_apply, mul_eq_zero]; right
      rw [tsum_eq_zero_iff]; intro bv
      have hne : ¬ (msk = bv.toSimpleMSK msk.toIAll J) := fun h => by
        apply hJ_ne; funext id l
        have := congrArg Fin.val (congrFun (congrFun (congrArg SimpleMSK.J h) id) l)
        exact Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_J, SimpleMSK.toJAll_val] using
          this.symm)
      simp [hne]
  · intro I hI_ne
    rw [PMF.bind_apply, mul_eq_zero]; right
    rw [tsum_eq_zero_iff]; intro J
    rw [PMF.map_apply, mul_eq_zero]; right
    rw [tsum_eq_zero_iff]; intro bv
    have hne : ¬ (msk = bv.toSimpleMSK I J) := fun h => by
      apply hI_ne; funext id l
      have := congrArg Fin.val (congrFun (congrFun (congrArg SimpleMSK.I h) id) l)
      exact Fin.ext (by simpa [BanknoteVectors.toSimpleMSK_I, SimpleMSK.toIAll_val] using
        this.symm)
    simp [hne]

/-- Auxiliary classical sample complementing the `r₀`-th banknote `SimpleMSK` at CPA step
`s = 2 * m * m_notes`. -/
@[ext]
structure FullDistAux (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) where
  /-- Signature public key. -/
  pk : Sig.PK lam
  /-- Signature secret key. -/
  sk : Sig.SK lam
  /-- Symmetric encryption keys. -/
  encKeys : Fin (2 * P.m lam) → Enc.Key lam
  /-- Banknote vectors for all other banknotes (`r ≠ r₀`; slot `r₀` is overwritten). -/
  bvOther : Fin (m_notes lam) → BanknoteVectors (P.m lam)
  /-- Encrypted ciphertext tuples for all `m_notes` banknotes. -/
  c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam
  /-- Signatures on all `m_notes` ciphertext tuples. -/
  σ : Fin (m_notes lam) → Sig.Sig lam

instance instFiniteFullDistAux (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) : Finite (FullDistAux P Enc Sig m_notes lam) := by
  let f : FullDistAux P Enc Sig m_notes lam →
      Sig.PK lam × Sig.SK lam × (Fin (2 * P.m lam) → Enc.Key lam) ×
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) ×
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) ×
      (Fin (m_notes lam) → Sig.Sig lam) :=
    fun a => (a.pk, a.sk, a.encKeys, a.bvOther, a.c, a.σ)
  refine Finite.of_injective f fun x y h =>
    FullDistAux.ext (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
      (congrArg (fun p => p.2.2.1) h) (congrArg (fun p => p.2.2.2.1) h)
      (congrArg (fun p => p.2.2.2.2.1) h) (congrArg (fun p => p.2.2.2.2.2) h)

/-- Combine `(msk, aux)` at banknote slot `r₀` into a `FullExpSample`. -/
def FullDistAux.toSample {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) : FullExpSample P Enc Sig m_notes lam where
  pk := aux.pk
  sk := aux.sk
  encKeys := aux.encKeys
  I_all := msk.toIAll
  J_all := msk.toJAll
  bv := Function.update aux.bvOther r₀ msk.toBanknoteVectors
  c := aux.c
  σ := aux.σ

theorem FullDistAux.toSample_pk {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) : (aux.toSample r₀ msk).pk = aux.pk := by rfl

theorem FullDistAux.toSample_sk {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) : (aux.toSample r₀ msk).sk = aux.sk := by rfl

theorem FullDistAux.toSample_encKeys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) :
    (aux.toSample r₀ msk).encKeys = aux.encKeys := by rfl

theorem FullDistAux.toSample_I_all {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) :
    (aux.toSample r₀ msk).I_all = msk.toIAll := by rfl

theorem FullDistAux.toSample_J_all {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) :
    (aux.toSample r₀ msk).J_all = msk.toJAll := by rfl

theorem FullDistAux.toSample_bv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) :
    (aux.toSample r₀ msk).bv = Function.update aux.bvOther r₀ msk.toBanknoteVectors := by rfl

theorem FullDistAux.toSample_c {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) : (aux.toSample r₀ msk).c = aux.c := by rfl

theorem FullDistAux.toSample_σ {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam))
    (aux : FullDistAux P Enc Sig m_notes lam) : (aux.toSample r₀ msk).σ = aux.σ := by rfl

/-- Conditional PMF over `FullDistAux` given `msk` for banknote slot `r₀` at
`s = 2 * m * m_notes`. -/
noncomputable def fullDistAuxPMF (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    PMF (FullDistAux P Enc Sig m_notes lam) :=
  (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
      (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
        banknoteVectorsPMF (P.m lam)).bind fun bvOther =>
          (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
            fun junk =>
              let bv := Function.update bvOther r₀ msk.toBanknoteVectors
              (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (encKeys idx)
                    (hybridPlaintext (2 * P.m lam * m_notes lam)
                      (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll)
                      (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Sig.sign lam sk (c r)).map fun σ =>
                    ⟨pk, sk, encKeys, bvOther, c, σ⟩

theorem fullDistAuxPMF_eq (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    fullDistAuxPMF P Enc Sig m_notes lam r₀ msk =
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
          (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bvOther =>
              (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                fun junk =>
                  let bv := Function.update bvOther r₀ msk.toBanknoteVectors
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                      Enc.enc lam (encKeys idx)
                        (hybridPlaintext (2 * P.m lam * m_notes lam)
                          (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll)
                          (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Sig.sign lam sk (c r)).map fun σ =>
                        ⟨pk, sk, encKeys, bvOther, c, σ⟩ := by rfl

/-- Key stabilizer invariance: `fullDistAuxPMF` at `s = 2 * m * m_notes` is invariant under
`msk ↦ applyMatrix (P.C lam) msk M` because only adversary-revealed indices encrypt real vectors
of banknote `r₀`, and `applyMatrix` fixes all adversary vectors. -/
theorem fullDistAuxPMF_applyMatrix (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) (r₀ : Fin (m_notes lam))
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) (M : stabilizerGroup msk.A) :
    fullDistAuxPMF P Enc Sig m_notes lam r₀ (applyMatrix (P.C lam) msk M) =
      fullDistAuxPMF P Enc Sig m_notes lam r₀ msk := by
  unfold fullDistAuxPMF
  congr 1; funext pks; rcases pks with ⟨pk, sk⟩; dsimp only
  congr 1; funext encKeys
  congr 1; funext bvOther
  congr 1; funext junk
  have hpt : ∀ (r : Fin (m_notes lam)) (idx : Fin (2 * P.m lam)),
      hybridPlaintext (2 * P.m lam * m_notes lam)
        (isAdvEncIdx (le_of_lt (P.C_lt_N lam))
          (applyMatrix (P.C lam) msk M).toIAll (applyMatrix (P.C lam) msk M).toJAll)
        (fun r' => (Function.update bvOther r₀
          (applyMatrix (P.C lam) msk M).toBanknoteVectors r').realVec) junk r idx =
      hybridPlaintext (2 * P.m lam * m_notes lam)
        (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll)
        (fun r' => (Function.update bvOther r₀ msk.toBanknoteVectors r').realVec) junk r idx := by
    intro r idx
    rw [hybridPlaintext_eq, hybridPlaintext_eq, isAdvEncIdx_applyMatrix]
    have hlt : idx.1 * m_notes lam + r.1 < 2 * P.m lam * m_notes lam := by
      have h1 : idx.1 + 1 ≤ 2 * P.m lam := idx.isLt
      have h2 : idx.1 * m_notes lam + m_notes lam = (idx.1 + 1) * m_notes lam := by ring
      have h3 : (idx.1 + 1) * m_notes lam ≤ 2 * P.m lam * m_notes lam :=
        Nat.mul_le_mul_right _ h1
      have h4 := r.isLt
      omega
    by_cases hadv : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll idx = true
    · simp only [hadv, ↓reduceIte]
      by_cases hr : r = r₀
      · subst hr
        simp only [Function.update_self]
        by_cases hidx : idx.1 < P.m lam
        · rw [BanknoteVectors.realVec_lt _ _ hidx, BanknoteVectors.realVec_lt _ _ hidx,
            SimpleMSK.toBanknoteVectors_v, SimpleMSK.toBanknoteVectors_v, applyMatrix_v]
          have hmem : (⟨idx.1, by omega⟩ : Fin ((2 * P.m lam) / 2)) ∈ advIdxI (P.C lam) msk :=
            (isAdvEncIdx_toIAll_toJAll_lt (le_of_lt (P.C_lt_N lam)) msk idx hidx).mp hadv
          simp [hmem]
        · rw [BanknoteVectors.realVec_ge _ _ hidx, BanknoteVectors.realVec_ge _ _ hidx,
            SimpleMSK.toBanknoteVectors_w, SimpleMSK.toBanknoteVectors_w, applyMatrix_w]
          have hmem : (⟨idx.1 - P.m lam, by omega⟩ : Fin ((2 * P.m lam) / 2)) ∈
              advIdxJ (P.C lam) msk :=
            (isAdvEncIdx_toIAll_toJAll_ge (le_of_lt (P.C_lt_N lam)) msk idx hidx).mp hadv
          simp [hmem]
      · simp [Function.update_of_ne hr]
    · simp [hadv, hlt]
  simp_rw [hpt]

/-- Exact factorization of `fullExpSamplePMF` at `s = 2 * m * m_notes` as sampling `msk` for slot
`r₀` from `simpleSetupPMF` followed by `aux ← fullDistAuxPMF r₀ msk`. -/
theorem fullExpSamplePMF_eq_bind_msk_aux (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (m_notes : ℕ → ℕ) (lam : ℕ) (r₀ : Fin (m_notes lam)) :
    fullExpSamplePMF P Enc Sig m_notes lam (2 * P.m lam * m_notes lam) =
      (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
        (by have := P.m_pos lam; omega)).bind fun msk =>
          (fullDistAuxPMF P Enc Sig m_notes lam r₀ msk).map (FullDistAux.toSample r₀ msk) := by
  have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
  have hpi : (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) => banknoteVectorsPMF (P.m lam)) =
      (banknoteVectorsPMF (P.m lam)).bind fun bv0 =>
        (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) => banknoteVectorsPMF (P.m lam)).map
          fun bvOther => Function.update bvOther r₀ bv0 := by
    have hupd := pmf_pi_update (fun _ : Fin (m_notes lam) => banknoteVectorsPMF (P.m lam)) r₀
      (banknoteVectorsPMF (P.m lam))
    have hfun : Function.update (fun _ : Fin (m_notes lam) => banknoteVectorsPMF (P.m lam)) r₀
        (banknoteVectorsPMF (P.m lam)) = fun _ => banknoteVectorsPMF (P.m lam) := by
      funext r; by_cases h : r = r₀ <;> simp [h]
    rw [hfun] at hupd
    exact hupd.symm
  rw [← simpleSetupPMF_eq_map_banknoteVectors (P.N lam) (P.m lam) (P.t lam) (P.m_pos lam),
    fullExpSamplePMF_eq]
  unfold fullDistAuxPMF
  simp only [PMF.bind_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  have hcomm1 : ∀ {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → PMF γ),
      (p.bind fun a => q.bind fun b => f a b) = (q.bind fun b => p.bind fun a => f a b) :=
    fun p q f => PMF.bind_comm p q f
  conv_rhs =>
    arg 2; ext I_all
    arg 2; ext J_all
    rw [hcomm1]
  conv_rhs =>
    arg 2; ext I_all
    rw [hcomm1]
  conv_rhs =>
    rw [hcomm1]
  conv_rhs =>
    arg 2; ext pks
    arg 2; ext I_all
    arg 2; ext J_all
    rw [hcomm1]
  conv_rhs =>
    arg 2; ext pks
    arg 2; ext I_all
    rw [hcomm1]
  conv_rhs =>
    arg 2; ext pks
    rw [hcomm1]
  conv_lhs =>
    arg 2; ext pks
    arg 2; ext encKeys
    arg 2; ext I_all
    arg 2; ext J_all
    rw [hpi, PMF.bind_bind]
    arg 2; ext bv0
    rw [PMF.bind_map]
  congr 1; funext pks; rcases pks with ⟨pk, sk⟩; dsimp only
  congr 1; funext encKeys
  congr 1; funext I_all
  congr 1; funext J_all
  congr 1; funext bv0
  congr 1; funext bvOther
  have htoBV : (bv0.toSimpleMSK I_all J_all).toBanknoteVectors = bv0 := by
    refine BanknoteVectors.ext
      (by rw [SimpleMSK.toBanknoteVectors_A, BanknoteVectors.toSimpleMSK_A])
      (funext fun i => ?_) (funext fun j => ?_)
    · rw [SimpleMSK.toBanknoteVectors_v, BanknoteVectors.toSimpleMSK_v]
    · rw [SimpleMSK.toBanknoteVectors_w, BanknoteVectors.toSimpleMSK_w]
  have htoI : (bv0.toSimpleMSK I_all J_all).toIAll = I_all := by
    funext id l; exact Fin.ext (BanknoteVectors.toSimpleMSK_I bv0 I_all J_all id l)
  have htoJ : (bv0.toSimpleMSK I_all J_all).toJAll = J_all := by
    funext id l; exact Fin.ext (BanknoteVectors.toSimpleMSK_J bv0 I_all J_all id l)
  simp only [htoBV, htoI, htoJ, Function.comp_def, FullDistAux.toSample]

end Papers.arxiv_2110_09733
