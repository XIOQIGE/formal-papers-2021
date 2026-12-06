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

public import Papers.lipics_itcs_2021_29.AuxInputPRGDef
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.GeneratorPadding
import CslibFrontier.Crypto.Computational.GeneratorXor
import CslibFrontier.Crypto.Computational.Pseudoentropy.MaskedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordSeedExtraction
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Auxiliary-Input Holenstein PRG Security Reduction

This module proves `aiPRG_distinguisher_to_inverter`: if a uniform PPT distinguisher `D` achieves
non-negligible (`≥ 1 / qD(|z|)`) advantage against `aiPRG f p` on all sufficiently long auxiliary
inputs `z`, then there exists a uniform PPT inverter `A` satisfying
`InvertsAIF f (fun n => 1 - 1 / p.eval n) A`.

Every step of the Holenstein entropy-grid reduction (XOR peeling, PRG stretch hybrid, padding,
statistical remaining-seed and observation extraction, boosting sequence learner, and
Goldreich–Levin hashed-parity inversion) is executed pointwise at a fixed auxiliary input `z`,
with all asymptotic thresholds depending solely on `k = z.length`. Random grid-index sampling
together with a fair-coin fallback for the high-entropy branch `H_lbl + gap > 1` eliminates
non-uniform advice completely.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Crypto.GoldreichLevin
open Cslib.Probability Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Part 1: Auxiliary schedule quantities and distinguisher peeling -/

/-- Inverse slack parameter for the entropy grid at auxiliary-input length `k`. -/
@[expose] def aiInvSlack (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  dyadicSize (hashPairDensBound f p k) - 1

/-- Sample repetition count for the entropy grid at auxiliary-input length `k`. -/
@[expose] def aiCount (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  ExtractionSchedule.count k (hashPairSrcBits f p k) (aiInvSlack f p k)

/-- Extraction slack at auxiliary-input length `k`. -/
@[expose] def aiSlack (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  ExtractionSchedule.slack k (hashPairSrcBits f p k) (aiInvSlack f p k)

/-- Stretch iteration count for each padded grid candidate at length `k`. -/
noncomputable def aiStretchCount (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  aiPRGInLen f p k + 1 - aiPRGCommon f p k

/-- Dyadic hybrid-loss factor of the stretch reduction at length `k`. -/
noncomputable def aiStretchFactor (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (aiStretchCount f p k) + 1)

private theorem isPolyTime_bitsLen'' :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.encoding_length encBits

private theorem isPolyTime_aiInvSlack (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiInvSlack f p) encUnary encUnary :=
  (ComputableInPolyTime.unary_dyadicSize.comp (isPolyTime_hashPairDensBound f p)).unary_sub'
    (.const 1)

theorem isPolyTime_aiCount (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiCount f p) encUnary encUnary :=
  ExtractionSchedule.isPolyTime_count ComputableInPolyTime.id'
    (isPolyTime_hashPairSrcBits f p) (isPolyTime_aiInvSlack f p)

private theorem isPolyTime_aiStretchCount (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiStretchCount f p) encUnary encUnary :=
  ((isPolyTime_aiPRGInLen f p).unary_add' (.const 1)).unary_sub' (aiPRGCommon_spec f p).1

theorem isPolyTime_aiStretchFactor (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiStretchFactor f p) encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun k => Nat.log 2 (aiStretchCount f p k) + 1)
      encUnary encUnary :=
    ((ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary).comp
      (isPolyTime_aiStretchCount f p)).unary_add' (.const 1)
  have hdy : ComputableInPolyTime (fun k => dyadicSize (aiStretchCount f p k))
      encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp (isPolyTime_aiStretchCount f p)
  exact hdy

theorem aiStretchFactor_pos (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) :
    0 < aiStretchFactor f p k := by
  unfold aiStretchFactor; positivity

/-- Distinguisher peeled through `GeneratorXor` at `(z, idx)`. -/
noncomputable def aiTestXor (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (w : List Bool) : ProbComp Bool :=
  let k := z.length
  GeneratorXor.test (aiPRGGridSize f p k) (aiPRGCommon f p k) (aiPRGInLen f p k + 1)
    (fun j s => EntropyGrid.amplifiedGenerate k (hashPairSrcBits f p k)
      (hashPairObsBound f p k) (hashPairDensBound f p k) (aiPRGCommon f p k) j
      (hashPairEval f p z) s)
    idx (D z) w

/-- Distinguisher peeled through `PRGStretch` at `(z, idx)`. -/
noncomputable def aiTestStretch (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (w : List Bool) : ProbComp Bool :=
  let k := z.length
  PRGStretch.test
    (EntropyGrid.paddedGenerate k (hashPairSrcBits f p k) (hashPairObsBound f p k)
      (hashPairDensBound f p k) (aiPRGCommon f p k) idx (hashPairEval f p z))
    (aiPRGCommon f p k) (aiStretchCount f p k) (aiTestXor f p D z idx) w

/-- Distinguisher peeled through `GeneratorPadding` at `(z, idx)`. -/
noncomputable def aiTestRaw (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (w : List Bool) : ProbComp Bool :=
  let k := z.length
  GeneratorPadding.test
    (EntropyGrid.seedLength k (hashPairSrcBits f p k) (hashPairObsBound f p k)
      (hashPairDensBound f p k) idx)
    (aiPRGCommon f p k) (aiTestStretch f p D z idx) w

/-- Distinguisher on the middle label-extraction output `(obsList, seed, digest)`. -/
noncomputable def aiTestLbl (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (middle : List (List Bool) × List Bool × List Bool) : ProbComp Bool := do
  let k := z.length
  let front ← ThreeSource.finish (hashPairObsBound f p k)
    (EntropyGrid.observationBits k (hashPairSrcBits f p k) (hashPairDensBound f p k) idx) middle
  let rem := EntropyGrid.remainingBits k (hashPairSrcBits f p k) (hashPairDensBound f p k) idx
  let suffix ← BitString.sampleList (rem * (aiCount f p k * hashPairSrcBits f p k) + rem)
  aiTestRaw f p D z idx (front ++ suffix)

/-- Sequence distinguisher on `aiCount f p |z|` labeled samples. -/
noncomputable def aiTestSeq (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (samples : List (List Bool × Bool)) : ProbComp Bool := do
  let k := z.length
  let mid ← extractWordLabels (aiCount f p k)
    (EntropyGrid.labelBits k (hashPairSrcBits f p k) (hashPairDensBound f p k) idx) samples
  aiTestLbl f p D z idx mid

theorem aiTestSeq_eq (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (samples : List (List Bool × Bool)) :
    aiTestSeq f p D z idx samples =
      (extractWordLabels (aiCount f p z.length)
        (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx) samples >>= aiTestLbl f p D z idx) := by rfl

private theorem isPPTOn_aiTestXor (f : AuxInputFunction) (p : Polynomial ℕ)
    {D : List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2)) :
    IsPPTOn (encPair (encPair encBits encUnary) encBits) encBool
      (fun q => aiTestXor f p D q.1.1 q.1.2 q.2) := by
  let encIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hz := hp1.fst'
  have hidx := hp1.snd'
  have hk := isPolyTime_bitsLen''.comp hz
  let e1 := encPair encIn encUnary
  have hf1 := ComputableInPolyTime.fst e1 encBits
  have hgen : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool =>
        EntropyGrid.amplifiedGenerate q.1.1.1.1.length (hashPairSrcBits f p q.1.1.1.1.length)
          (hashPairObsBound f p q.1.1.1.1.length) (hashPairDensBound f p q.1.1.1.1.length)
          (aiPRGCommon f p q.1.1.1.1.length) q.1.2 (hashPairEval f p q.1.1.1.1) q.2)
      (encPair e1 encBits) encBits :=
    (((hf1.fst'.trans hz).prod hf1.snd').prod (ComputableInPolyTime.snd e1 encBits)).trans
      (isPolyTime_aiPRGAmplified f p)
  have hD' : IsPPTOn (encPair encIn encBits) encBool (fun q => D q.1.1.1 q.2) :=
    hD.preprocess (((ComputableInPolyTime.fst encIn encBits).trans hz).prod
      (ComputableInPolyTime.snd encIn encBits))
  exact GeneratorXor.isPPTOn_test ((isPolyTime_aiPRGGridSize f p).comp hk)
    ((aiPRGCommon_spec f p).1.comp hk)
    (((isPolyTime_aiPRGInLen f p).unary_add' (.const 1)).comp hk)
    hidx hgen hD' (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)

private theorem polyTime_congr {α β : Type} {e1 : α ↪ List Bool} {e2 : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e1 e2) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g e1 e2 := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem isPPTOn_aiTestStretch (f : AuxInputFunction) (p : Polynomial ℕ)
    {D : List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2)) :
    IsPPTOn (encPair (encPair encBits encUnary) encBits) encBool
      (fun q => aiTestStretch f p D q.1.1 q.1.2 q.2) := by
  let encIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hk := isPolyTime_bitsLen''.comp hp1.fst'
  have hprep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool => (q.1.1, q.2))
      (encPair encIn encBits) encIn :=
    ((ComputableInPolyTime.fst encIn encBits).fst').prod (ComputableInPolyTime.snd encIn encBits)
  have hgen : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool =>
        EntropyGrid.paddedGenerate q.1.1.1.length (hashPairSrcBits f p q.1.1.1.length)
          (hashPairObsBound f p q.1.1.1.length) (hashPairDensBound f p q.1.1.1.length)
          (aiPRGCommon f p q.1.1.1.length) q.1.1.2 (hashPairEval f p q.1.1.1) q.2)
      (encPair encIn encBits) encBits :=
    polyTime_congr ((isPolyTime_aiPRGPadded f p).comp hprep) fun _ => by
      simp only [Function.comp_apply]
  have hadv : IsPPTOn (encPair encIn encBits) encBool
      (fun q => aiTestXor f p D q.1.1.1 q.1.1.2 q.2) :=
    ((isPPTOn_aiTestXor f p hD).preprocess hprep).congr fun _ => rfl
  exact (PRGStretch.isPPT_test
    (generator := fun q : (List Bool × ℕ) × List Bool =>
      EntropyGrid.paddedGenerate q.1.1.length (hashPairSrcBits f p q.1.1.length)
        (hashPairObsBound f p q.1.1.length) (hashPairDensBound f p q.1.1.length)
        (aiPRGCommon f p q.1.1.length) q.1.2 (hashPairEval f p q.1.1))
    (seedBits := fun q => aiPRGCommon f p q.1.1.length)
    (count := fun q => aiStretchCount f p q.1.1.length)
    (adversary := fun q => aiTestXor f p D q.1.1 q.1.2)
    (challenge := fun q => q.2)
    hgen (polyTime_congr ((aiPRGCommon_spec f p).1.comp hk) fun _ => by
      simp only [Function.comp_apply])
    (polyTime_congr ((isPolyTime_aiStretchCount f p).comp hk) fun _ => by
      simp only [Function.comp_apply])
    hadv (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)).congr fun _ => by
      simp only [aiTestStretch]

private theorem isPPTOn_aiTestRaw (f : AuxInputFunction) (p : Polynomial ℕ)
    {D : List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2)) :
    IsPPTOn (encPair (encPair encBits encUnary) encBits) encBool
      (fun q => aiTestRaw f p D q.1.1 q.1.2 q.2) := by
  let encIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hk := isPolyTime_bitsLen''.comp hp1.fst'
  have hprep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) × List Bool => (q.1.1, q.2))
      (encPair encIn encBits) encIn :=
    ((ComputableInPolyTime.fst encIn encBits).fst').prod (ComputableInPolyTime.snd encIn encBits)
  have hadv : IsPPTOn (encPair encIn encBits) encBool
      (fun q => aiTestStretch f p D q.1.1.1 q.1.1.2 q.2) :=
    ((isPPTOn_aiTestStretch f p hD).preprocess hprep).congr fun _ => rfl
  exact (GeneratorPadding.isPPTOn_test
    (seedBits := fun q : (List Bool × ℕ) × List Bool =>
      EntropyGrid.seedLength q.1.1.length (hashPairSrcBits f p q.1.1.length)
        (hashPairObsBound f p q.1.1.length) (hashPairDensBound f p q.1.1.length) q.1.2)
    (commonBits := fun q => aiPRGCommon f p q.1.1.length)
    (adversary := fun q => aiTestStretch f p D q.1.1 q.1.2)
    (word := fun q => q.2)
    (polyTime_congr (EntropyGrid.isPolyTime_seedLength hk
      ((isPolyTime_hashPairSrcBits f p).comp hk)
      ((isPolyTime_hashPairObsBound f p).comp hk)
      ((isPolyTime_hashPairDensBound f p).comp hk) hp1.snd') fun _ => by
        simp only [Function.comp_apply])
    (polyTime_congr ((aiPRGCommon_spec f p).1.comp hk) fun _ => by
      simp only [Function.comp_apply])
    hadv (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)).congr fun _ => by
      simp only [aiTestRaw]

private theorem isPPTOn_aiTestLbl (f : AuxInputFunction) (p : Polynomial ℕ)
    {D : List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2)) :
    IsPPTOn (encPair (encPair encBits encUnary) encWordExtractionOutput) encBool
      (fun q => aiTestLbl f p D q.1.1 q.1.2 q.2) := by
  let eAI := encPair encBits encUnary
  let eIn := encPair eAI encWordExtractionOutput
  have h1 := ComputableInPolyTime.fst eAI encWordExtractionOutput
  have hk := isPolyTime_bitsLen''.comp h1.fst'
  have hfinish := ThreeSource.isPPTOn_finish
    ((isPolyTime_hashPairObsBound f p).comp hk)
    (EntropyGrid.isPolyTime_observationBits hk ((isPolyTime_hashPairSrcBits f p).comp hk)
      ((isPolyTime_hashPairDensBound f p).comp hk) h1.snd')
    (ComputableInPolyTime.snd eAI encWordExtractionOutput)
  have hf1 := ComputableInPolyTime.fst eIn encBits
  have hk1 := hk.comp hf1
  have hidx1 := h1.snd'.comp hf1
  have hrem := EntropyGrid.isPolyTime_remainingBits hk1
    ((isPolyTime_hashPairSrcBits f p).comp hk1)
    ((isPolyTime_hashPairDensBound f p).comp hk1) hidx1
  have hcs := ((isPolyTime_aiCount f p).comp hk1).unary_mul'
    ((isPolyTime_hashPairSrcBits f p).comp hk1)
  have hsuffix := ((hrem.unary_mul' hcs).unary_add' hrem).sampleList
  have hp2 := ComputableInPolyTime.fst (encPair eIn encBits) encBits
  have hraw := (isPPTOn_aiTestRaw f p hD).preprocess
    (hp2.fst'.fst'.prod (ComputableInPolyTime.bitsAppend hp2.snd'
      (ComputableInPolyTime.snd (encPair eIn encBits) encBits)))
  exact hfinish.bind_with (hsuffix.bind_with hraw)

theorem isPPTOn_aiTestSeq (f : AuxInputFunction) (p : Polynomial ℕ)
    {D : List Bool → List Bool → ProbComp Bool}
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2)) :
    IsPPTOn (encPair (encPair encBits encUnary) (encList (encPair encBits encBool))) encBool
      (fun q => aiTestSeq f p D q.1.1 q.1.2 q.2) := by
  let eAI := encPair encBits encUnary
  let eS := encList (encPair encBits encBool)
  have h1 := ComputableInPolyTime.fst eAI eS
  have hk := isPolyTime_bitsLen''.comp h1.fst'
  have hex := isPPTOn_extractWordLabels
    ((isPolyTime_aiCount f p).comp hk)
    (EntropyGrid.isPolyTime_labelBits hk ((isPolyTime_hashPairSrcBits f p).comp hk)
      ((isPolyTime_hashPairDensBound f p).comp hk) h1.snd')
    (ComputableInPolyTime.snd eAI eS)
  have hcont := (isPPTOn_aiTestLbl f p hD).preprocess
    (((ComputableInPolyTime.fst (encPair eAI eS) encWordExtractionOutput).fst').prod
      (ComputableInPolyTime.snd (encPair eAI eS) encWordExtractionOutput))
  exact hex.bind_with hcont

/-- Peeling `GeneratorXor`, `PRGStretch`, and `GeneratorPadding` relates the advantage of `D` on
`aiPRG f p` to `aiTestRaw` on the `idx`-th raw entropy-grid candidate. -/
private theorem aiTestRaw_advantage_eq (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) {idx : ℕ}
    (hidx : idx < aiPRGGridSize f p z.length) :
    Game.advantage
      (((uniformList ((aiPRG f p).inputLen z.length)).map ((aiPRG f p).eval z)).bind
        (fun w => ProbComp.eval (D z w)))
      ((uniformList ((aiPRG f p).outputLen z.length)).bind (fun w => ProbComp.eval (D z w))) =
    (aiStretchFactor f p z.length : ℝ≥0) *
      Game.advantage
        (((uniformList (EntropyGrid.seedLength z.length (hashPairSrcBits f p z.length)
            (hashPairObsBound f p z.length) (hashPairDensBound f p z.length) idx)).map
          (EntropyGrid.generate z.length (hashPairSrcBits f p z.length)
            (hashPairObsBound f p z.length) (hashPairDensBound f p z.length) idx
            (hashPairEval f p z))).bind
          (fun w => ProbComp.eval (aiTestRaw f p D z idx w)))
        ((uniformList (EntropyGrid.outputLength z.length (hashPairSrcBits f p z.length)
            (hashPairObsBound f p z.length) (hashPairDensBound f p z.length) idx)).bind
          (fun w => ProbComp.eval (aiTestRaw f p D z idx w))) := by
  set k := z.length
  have h1 := GeneratorXor.advantage_eq (aiPRGGridSize f p k) (aiPRGCommon f p k)
    (aiPRGInLen f p k + 1)
    (fun j s => EntropyGrid.amplifiedGenerate k (hashPairSrcBits f p k)
      (hashPairObsBound f p k) (hashPairDensBound f p k) (aiPRGCommon f p k) j
      (hashPairEval f p z) s)
    ⟨idx, hidx⟩ (D z)
  have hle_com : aiPRGCommon f p k ≤ aiPRGInLen f p k :=
    Nat.le_mul_of_pos_left _ (EntropyGrid.size_pos ..)
  have hsum : aiPRGCommon f p k + aiStretchCount f p k = aiPRGInLen f p k + 1 := by
    unfold aiStretchCount; omega
  have h2 := PRGStretch.test_advantage_eq
    (EntropyGrid.paddedGenerate k (hashPairSrcBits f p k) (hashPairObsBound f p k)
      (hashPairDensBound f p k) (aiPRGCommon f p k) idx (hashPairEval f p z))
    (aiPRGCommon f p k) (aiStretchCount f p k) (aiTestXor f p D z idx)
  have h3 := GeneratorPadding.advantage_eq
    (seedBits := EntropyGrid.seedLength k (hashPairSrcBits f p k)
      (hashPairObsBound f p k) (hashPairDensBound f p k) idx)
    (outputBits := EntropyGrid.outputLength k (hashPairSrcBits f p k)
      (hashPairObsBound f p k) (hashPairDensBound f p k) idx)
    (commonBits := aiPRGCommon f p k)
    (EntropyGrid.generate k (hashPairSrcBits f p k) (hashPairObsBound f p k)
      (hashPairDensBound f p k) idx (hashPairEval f p z))
    (aiTestStretch f p D z idx)
    ((aiPRGCommon_spec f p).2.2.2 k idx hidx)
    (EntropyGrid.seedLength_lt_outputLength ..)
  change Game.advantage
      (((uniformList (aiPRGGridSize f p k * aiPRGCommon f p k)).map
        (GeneratorXor.generate (aiPRGGridSize f p k) (aiPRGCommon f p k) (aiPRGInLen f p k + 1)
          (fun j s => EntropyGrid.amplifiedGenerate k (hashPairSrcBits f p k)
            (hashPairObsBound f p k) (hashPairDensBound f p k) (aiPRGCommon f p k) j
            (hashPairEval f p z) s))).bind (fun w => ProbComp.eval (D z w)))
      ((uniformList (aiPRGInLen f p k + 1)).bind (fun w => ProbComp.eval (D z w))) = _
  rw [h1]
  change Game.advantage
      (((uniformList (aiPRGCommon f p k)).map
        (PRGStretch.iterate
          (EntropyGrid.paddedGenerate k (hashPairSrcBits f p k) (hashPairObsBound f p k)
            (hashPairDensBound f p k) (aiPRGCommon f p k) idx (hashPairEval f p z))
          (aiPRGCommon f p k) (aiStretchCount f p k))).bind
        (fun w => ProbComp.eval (aiTestXor f p D z idx w)))
      ((uniformList (aiPRGInLen f p k + 1)).bind
        (fun w => ProbComp.eval (aiTestXor f p D z idx w))) = _
  rw [← hsum, h2]
  change (aiStretchFactor f p k : ℝ≥0) *
      Game.advantage
        (((uniformList (aiPRGCommon f p k)).map
          (GeneratorPadding.generate
            (EntropyGrid.seedLength k (hashPairSrcBits f p k) (hashPairObsBound f p k)
              (hashPairDensBound f p k) idx)
            (aiPRGCommon f p k)
            (EntropyGrid.generate k (hashPairSrcBits f p k) (hashPairObsBound f p k)
              (hashPairDensBound f p k) idx (hashPairEval f p z)))).bind
          (fun w => ProbComp.eval (aiTestStretch f p D z idx w)))
        ((uniformList (aiPRGCommon f p k + 1)).bind
          (fun w => ProbComp.eval (aiTestStretch f p D z idx w))) = _
  rw [h3]
  rfl

/-! ### Part 2: Pointwise statistical extraction transitions at fixed `z` -/

/-- Two-universality of flat linear hashing on `count` concatenated `width`-bit blocks. -/
private theorem isTwoUniversal_blocks (count width outBits : ℕ) :
    IsTwoUniversal (ProbComp.eval (ProbComp.uniform (BitString (outBits * (count * width)))))
      (fun key (values : Fin count → BitString width) =>
        LinearHash.hash (blocksEquiv (m := outBits) (k := count * width) key)
          (ofList (count * width) ((List.ofFn values).map List.ofFn).flatten)) := by
  simpa only [ProbComp.eval_uniform, List.map_ofFn, Function.comp_def, ← ofFn_blocksEquiv_symm,
    ofList_ofFn] using
    (LinearHash.isTwoUniversal_flat (count * width) outBits).precompose
      (blocksEquiv (m := count) (k := width)).symm.injective

/-- Finite sampler for `(aiAmpSeedOutput f p z bits, bits)`. -/
noncomputable def aiSeededPairComp (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) :
    ProbComp ((AIAmpObs f p z.length × Bool) × BitString (hashPairSrcBits f p z.length)) :=
  (fun s => (aiAmpSeedOutput f p z (ofList (hashPairSrcBits f p z.length) s),
    ofList (hashPairSrcBits f p z.length) s)) <$>
    BitString.sampleList (hashPairSrcBits f p z.length)

theorem eval_aiSeededPairComp (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    ProbComp.eval (aiSeededPairComp f p z) = aiAmpJointWithSeed f p z := by
  simp only [aiSeededPairComp, aiAmpJointWithSeed_eq, ProbComp.eval_map, BitString.eval_sampleList,
    uniformList, PMF.map_comp, Function.comp_def, ofList_ofFn]

/-- Finite sampler realizing `aiAmpJoint f p z`. -/
noncomputable def aiLatentComp (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) : ProbComp (AIAmpObs f p z.length × Bool) :=
  Prod.fst <$> aiSeededPairComp f p z

theorem eval_aiLatentComp (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    ProbComp.eval (aiLatentComp f p z) = aiAmpJoint f p z := by
  simp only [aiLatentComp, ProbComp.eval_map, eval_aiSeededPairComp, aiAmpJointWithSeed_map_fst]

theorem eval_aiLatentComp_encode (f : AuxInputFunction) (p : Polynomial ℕ) (z : List Bool) :
    ProbComp.eval ((fun x => (aiAmpEncObs f p z.length x.1, x.2)) <$> aiLatentComp f p z) =
      ProbComp.eval (HashPair.sample (ampEval f p z) (ampInLen f p z.length)) := by
  rw [ProbComp.eval_map, eval_aiLatentComp, ← eval_hashPairEval_eq_joint f p z,
    eval_hashPairEval f p z]

/-- Pointwise statistical bound replacing the remaining-seed hash with uniform bits. -/
private theorem aiAmp_replace_remaining_le (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) {idx : ℕ}
    (hvalid : EntropyGrid.Valid z.length (hashPairSrcBits f p z.length)
      (hashPairDensBound f p z.length) idx
      (PMF.entropy ((aiAmpJoint f p z).map Prod.fst))
      (PMF.conditionalEntropy (aiAmpJoint f p z))
      (1 / (2 * ((ampInLen f p z.length : ℝ) + 7))))
    (test : List Bool → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval (ThreeSource.extract (aiCount f p z.length) (hashPairSrcBits f p z.length)
        (hashPairObsBound f p z.length)
        (EntropyGrid.observationBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.remainingBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (do let seed ← BitString.sampleList (hashPairSrcBits f p z.length)
            return (hashPairEval f p z seed, seed)) >>= test))
      (ProbComp.eval (ThreeSource.withoutSeeds (aiCount f p z.length)
        (hashPairSrcBits f p z.length) (hashPairObsBound f p z.length)
        (EntropyGrid.observationBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.remainingBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (HashPair.sample (ampEval f p z) (ampInLen f p z.length)) >>= test)) : ℝ) ≤
      (ExtractionSchedule.error z.length : ℝ) := by
  set k := z.length
  set S := hashPairSrcBits f p k
  set B := hashPairObsBound f p k
  set D_b := hashPairDensBound f p k
  set cnt := aiCount f p k
  set obsB := EntropyGrid.observationBits k S D_b idx
  set lblB := EntropyGrid.labelBits k S D_b idx
  set remB := EntropyGrid.remainingBits k S D_b idx
  let post : List (AIAmpObs f p k × Bool) × BitString (remB * (cnt * S)) × BitString remB →
      PMF Bool := fun res =>
    ProbComp.eval (do
      let middle ← extractWordLabels cnt lblB
        (res.1.map fun q => (aiAmpEncObs f p k q.1, q.2))
      let front ← ThreeSource.finish B obsB middle
      test (front ++ (List.ofFn res.2.1 ++ List.ofFn res.2.2)))
  have hreal_eq :
      ProbComp.eval (ThreeSource.extract cnt S B obsB lblB remB
        (do let seed ← BitString.sampleList S; return (hashPairEval f p z seed, seed)) >>= test) =
      (ProbComp.eval (extractLabelsReal (aiSeededPairComp f p z) cnt
        (ProbComp.uniform (BitString (remB * (cnt * S))))
        (fun key vals => LinearHash.hash (blocksEquiv (m := remB) (k := cnt * S) key)
          (ofList (cnt * S) (vals.map List.ofFn).flatten)))).bind post := by
    have hsrc : ProbComp.eval (BitString.sampleList S >>= fun seed =>
          pure (hashPairEval f p z seed, seed)) =
        (ProbComp.eval (aiSeededPairComp f p z)).map
          (fun x => ((aiAmpEncObs f p k x.1.1, x.1.2), List.ofFn x.2)) := by
      rw [eval_aiSeededPairComp]
      simp only [aiAmpJointWithSeed_eq, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      dsimp only [S, k]
      congr 1 with a : 1
      rw [aiAmpSeedOutput_encode]
    simp only [ThreeSource.extract, ProbComp.eval_bind,
      ProbComp.eval_replicate_map hsrc cnt, PMF.bind_map, Function.comp_def]
    simp only [extractWordSeeds, eval_extractMatrixLabels, extractLabels,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, post, List.map_map, extractedSeed, extractedDigest]
  have hideal_eq :
      ProbComp.eval (ThreeSource.withoutSeeds cnt S B obsB lblB remB
        (HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= test) =
      (extractLabelsIdeal (Output := BitString remB) (Prod.fst <$> aiSeededPairComp f p z) cnt
        (ProbComp.uniform (BitString (remB * (cnt * S))))).bind post := by
    have h1 := congrArg (fun d : PMF (List Bool) => d.bind fun w => ProbComp.eval (test w))
      (ThreeSource.eval_ideal_remaining cnt S B obsB lblB remB
        (HashPair.sample (ampEval f p z) (ampInLen f p k))).symm
    simp only [ProbComp.eval_bind] at h1 ⊢
    rw [h1]
    have hsrc : ProbComp.eval (HashPair.sample (ampEval f p z) (ampInLen f p k)) =
        (ProbComp.eval (Prod.fst <$> aiSeededPairComp f p z)).map
          (fun x => (aiAmpEncObs f p k x.1, x.2)) := by
      rw [← eval_aiLatentComp_encode f p z]
      simp only [aiLatentComp, ProbComp.eval_map]
      rfl
    simp only [eval_extractMatrixLabelsIdeal, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, ProbComp.eval_replicate_map hsrc cnt, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, extractLabelsIdeal, extractedSeed, extractedDigest, post,
      monad_bind_eq_bind]
    rfl
  rw [hreal_eq, hideal_eq, Game.advantage_eq_nndist, coe_nndist]
  rcases hvalid.remaining_budget with hzero | hbud
  · have : Subsingleton (BitString remB) := by rw [show remB = 0 from hzero]; infer_instance
    rw [eval_extractLabels_of_subsingleton, dist_self]
    exact (ExtractionSchedule.error k).coe_nonneg
  · have hmass : ∀ x ∈ (ProbComp.eval (aiSeededPairComp f p z)).support,
        (2 : ℝ) ^ (-((S + k + 2 : ℕ) : ℝ)) ≤ (ProbComp.eval (aiSeededPairComp f p z) x).toReal := by
      intro x hx
      rw [eval_aiSeededPairComp] at hx ⊢
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (by exact_mod_cast (by omega : S ≤ S + k + 2)))).trans
        (aiAmpJointWithSeed_mass_ge f p z x hx)
    have hce : PMF.conditionalEntropy (ProbComp.eval (aiSeededPairComp f p z)) =
        S - PMF.entropy ((aiAmpJoint f p z).map Prod.fst) -
          PMF.conditionalEntropy (aiAmpJoint f p z) := by
      rw [eval_aiSeededPairComp]
      linarith [aiAmp_entropy_chain_rule f p z]
    have hle := extractLabels_dist_bind_le (aiSeededPairComp f p z) cnt (S + k + 2) hmass
      (ProbComp.uniform (BitString (remB * (cnt * S))))
      (fun key vals => LinearHash.hash (blocksEquiv (m := remB) (k := cnt * S) key)
        (ofList (cnt * S) (vals.map List.ofFn).flatten))
      (isTwoUniversal_blocks cnt S remB) le_rfl (Nat.cast_nonneg (aiSlack f p k)) post
    refine hle.trans ?_
    rw [hce]
    simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, cnt, aiCount, aiSlack, aiInvSlack] using
      ExtractionSchedule.error_le k S (aiInvSlack f p k) remB
        (S - PMF.entropy ((aiAmpJoint f p z).map Prod.fst) -
          PMF.conditionalEntropy (aiAmpJoint f p z))
        (by simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat, aiInvSlack] using hbud)

/-- Pointwise statistical bound replacing the observation hash with uniform bits. -/
private theorem aiAmp_replace_observations_le (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) {idx : ℕ}
    (hvalid : EntropyGrid.Valid z.length (hashPairSrcBits f p z.length)
      (hashPairDensBound f p z.length) idx
      (PMF.entropy ((aiAmpJoint f p z).map Prod.fst))
      (PMF.conditionalEntropy (aiAmpJoint f p z))
      (1 / (2 * ((ampInLen f p z.length : ℝ) + 7))))
    (test : List Bool → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval (ThreeSource.withoutLabels (aiCount f p z.length)
        (hashPairSrcBits f p z.length) (hashPairObsBound f p z.length)
        (EntropyGrid.observationBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (EntropyGrid.remainingBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx)
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p z.length)) >>= test))
      ((uniformList (EntropyGrid.outputLength z.length (hashPairSrcBits f p z.length)
        (hashPairObsBound f p z.length) (hashPairDensBound f p z.length) idx)).bind
        (fun w => ProbComp.eval (test w))) : ℝ) ≤
      (ExtractionSchedule.error z.length : ℝ) := by
  let k := z.length
  let S := hashPairSrcBits f p k; let B := hashPairObsBound f p k
  let D_b := hashPairDensBound f p k; let cnt := aiCount f p k
  let obsB := EntropyGrid.observationBits k S D_b idx
  let lblB := EntropyGrid.labelBits k S D_b idx
  let remB := EntropyGrid.remainingBits k S D_b idx
  let padObs (o : AIAmpObs f p k) : BitString (2 * B + 1) :=
    ofList (2 * B + 1) (padWord B (aiAmpEncObs f p k o))
  let src : ProbComp (Unit × BitString (2 * B + 1)) :=
    (fun x => ((), padObs x.1)) <$> aiLatentComp f p z
  let post : List Unit × BitString (obsB * (cnt * (2 * B + 1))) × BitString obsB →
      PMF Bool := fun res =>
    ProbComp.eval (do
      let middle ← BitString.sampleList (lblB * cnt + lblB)
      let third ← BitString.sampleList (remB * (cnt * S) + remB)
      test (((List.ofFn res.2.1 ++ List.ofFn res.2.2) ++ middle) ++ third))
  have hpublic : ProbComp.eval (padWord B <$>
      (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k))) =
      ProbComp.eval (List.ofFn <$> (Prod.snd <$> src)) := by
    simp only [ProbComp.eval_map]
    rw [← eval_aiLatentComp_encode f p z]
    simp only [src, ProbComp.eval_map, PMF.map_comp, Function.comp_def, padObs]
    congr 1 with x : 1
    exact (ofFn_ofList (length_padWord (aiAmpObs_length_le f p k x.1))).symm
  have hreal_eq :
      ProbComp.eval (ThreeSource.withoutLabels cnt S B obsB lblB remB
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= test) =
      (ProbComp.eval (extractLabelsReal src cnt
        (ProbComp.uniform (BitString (obsB * (cnt * (2 * B + 1)))))
        (fun key vals => LinearHash.hash (blocksEquiv (m := obsB) (k := cnt * (2 * B + 1)) key)
          (ofList (cnt * (2 * B + 1)) (vals.map List.ofFn).flatten)))).bind post := by
    have hex := LinearHash.eval_extract_replicate (Prod.snd <$> src) cnt obsB
    rw [ProbComp.eval_bind, ← ProbComp.eval_replicate_congr hpublic] at hex
    simp only [pmf_norm, OracleComp.replicate_map] at hex
    have hstep := congrArg (fun d : PMF (List Bool) => d.bind fun first => ProbComp.eval (do
      let middle ← BitString.sampleList (lblB * cnt + lblB)
      let third ← BitString.sampleList (remB * (cnt * S) + remB)
      test ((first ++ middle) ++ third))) hex
    simp only [ThreeSource.withoutLabels, extractWordObservations, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, OracleComp.replicate_map] at hstep ⊢
    rw [hstep]
    simp only [extractLabels, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def,
      List.map_map, post, seededHash_eq_bind]
  have hideal_eq :
      (uniformList (EntropyGrid.outputLength k S B D_b idx)).bind
        (fun w => ProbComp.eval (test w)) =
      (extractLabelsIdeal (Output := BitString obsB) (Prod.fst <$> src) cnt
        (ProbComp.uniform (BitString (obsB * (cnt * (2 * B + 1)))))).bind post := by
    have hsnd := congrArg (fun d : PMF (BitString (obsB * (cnt * (2 * B + 1))) × BitString obsB) =>
      d.bind fun p => ProbComp.eval (do
        let middle ← BitString.sampleList (lblB * cnt + lblB)
        let third ← BitString.sampleList (remB * (cnt * S) + remB)
        test (((List.ofFn p.1 ++ List.ofFn p.2) ++ middle) ++ third)))
      (extractLabelsIdeal_map_snd (Output := BitString obsB) (Prod.fst <$> src) cnt
        (ProbComp.uniform (BitString (obsB * (cnt * (2 * B + 1))))))
    simp only [PMF.bind_map, Function.comp_def] at hsnd
    change _ = (extractLabelsIdeal (Output := BitString obsB) (Prod.fst <$> src) cnt
      (ProbComp.uniform (BitString (obsB * (cnt * (2 * B + 1)))))).bind
        (fun x => ProbComp.eval (do
          let middle ← BitString.sampleList (lblB * cnt + lblB)
          let third ← BitString.sampleList (remB * (cnt * S) + remB)
          test (((List.ofFn x.2.1 ++ List.ofFn x.2.2) ++ middle) ++ third)))
    rw [hsnd]
    change (uniformList (ThreeSource.outputLength cnt S B obsB lblB remB)).bind _ = _
    rw [ThreeSource.outputLength, uniformList_add, uniformList_add, uniformList_add]
    simp only [uniformList, ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, List.append_assoc]
  rw [hreal_eq, hideal_eq, Game.advantage_eq_nndist, coe_nndist]
  rcases hvalid.observation_budget with hzero | hbud
  · have : Subsingleton (BitString obsB) := by rw [show obsB = 0 from hzero]; infer_instance
    rw [eval_extractLabels_of_subsingleton, dist_self]
    exact (ExtractionSchedule.error k).coe_nonneg
  · have hinj : Function.Injective padObs := by
      intro x y hxy
      exact (aiAmpEncObs f p k).injective
        (word_eq_of_paddedBits_eq (aiAmpObs_length_le f p k x) (aiAmpObs_length_le f p k y) hxy)
    have hce : PMF.conditionalEntropy (ProbComp.eval src) =
        PMF.entropy ((aiAmpJoint f p z).map Prod.fst) := by
      have hsrc_eq : ProbComp.eval src = (((aiAmpJoint f p z).map Prod.fst).map padObs).map
          ((), ·) := by
        simp only [src, ProbComp.eval_map, eval_aiLatentComp, PMF.map_comp, Function.comp_def]
      rw [hsrc_eq, PMF.conditionalEntropy_map_const, PMF.entropy_map_of_injective _ hinj]
    have hmass : ∀ x ∈ (ProbComp.eval src).support,
        (2 : ℝ) ^ (-((S + k + 2 : ℕ) : ℝ)) ≤ (ProbComp.eval src x).toReal := by
      intro x hx
      have hsrc_eq : ProbComp.eval src =
          (PMF.uniformOfFintype (BitString (hashPairSrcBits f p z.length))).map
            (fun bits => ((), padObs (aiAmpSeedOutput f p z bits).1)) := by
        simp only [src, ProbComp.eval_map, eval_aiLatentComp, ← aiAmpSeedOutput_dist f p z,
          PMF.map_comp, Function.comp_def]
      rw [hsrc_eq] at hx ⊢
      have hbase : (2 : ℝ) ^ (-(hashPairSrcBits f p z.length : ℝ)) ≤
          ((PMF.uniformOfFintype (BitString (hashPairSrcBits f p z.length))).map
            (fun bits => ((), padObs (aiAmpSeedOutput f p z bits).1)) x).toReal := by
        simpa [BitString, Fintype.card_fun, Real.logb_pow] using
          PMF.uniform_map_mass_ge (fun bits => ((), padObs (aiAmpSeedOutput f p z bits).1)) x hx
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (by exact_mod_cast (by omega : S ≤ S + k + 2)))).trans hbase
    have hle := extractLabels_dist_bind_le src cnt (S + k + 2) hmass
      (ProbComp.uniform (BitString (obsB * (cnt * (2 * B + 1)))))
      (fun key vals => LinearHash.hash (blocksEquiv (m := obsB) (k := cnt * (2 * B + 1)) key)
        (ofList (cnt * (2 * B + 1)) (vals.map List.ofFn).flatten))
      (isTwoUniversal_blocks cnt (2 * B + 1) obsB) le_rfl (Nat.cast_nonneg (aiSlack f p k)) post
    refine hle.trans ?_
    rw [hce]
    simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, cnt, aiCount, aiSlack, aiInvSlack] using
      ExtractionSchedule.error_le k S (aiInvSlack f p k) obsB
        (PMF.entropy ((aiAmpJoint f p z).map Prod.fst))
        (by simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat, aiInvSlack] using hbud)

/-- Combining `aiTestRaw_advantage_eq` with the two statistical extraction transitions yields a
lower bound on the label-extraction distinguishing advantage of `aiTestLbl` at `(z, idx)`. -/
theorem aiTestLbl_advantage_ge (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) {idx : ℕ}
    (hvalid : EntropyGrid.Valid z.length (hashPairSrcBits f p z.length)
      (hashPairDensBound f p z.length) idx
      (PMF.entropy ((aiAmpJoint f p z).map Prod.fst))
      (PMF.conditionalEntropy (aiAmpJoint f p z))
      (1 / (2 * ((ampInLen f p z.length : ℝ) + 7)))) :
    (Game.advantage
      (((uniformList ((aiPRG f p).inputLen z.length)).map ((aiPRG f p).eval z)).bind
        (fun w => ProbComp.eval (D z w)))
      ((uniformList ((aiPRG f p).outputLen z.length)).bind (fun w => ProbComp.eval (D z w))) : ℝ) /
        (aiStretchFactor f p z.length : ℝ) -
      2 * (ExtractionSchedule.error z.length : ℝ) ≤
    (Game.advantage
      (ProbComp.eval (do
        let samples ← OracleComp.replicate (aiCount f p z.length)
          (HashPair.sample (ampEval f p z) (ampInLen f p z.length))
        let mid ← extractWordLabels (aiCount f p z.length)
          (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
            (hashPairDensBound f p z.length) idx) samples
        aiTestLbl f p D z idx mid))
      (ProbComp.eval (extractWordLabelsIdeal
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p z.length))
        (aiCount f p z.length)
        (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx) >>= aiTestLbl f p D z idx)) : ℝ) := by
  let k := z.length
  let S := hashPairSrcBits f p k; let B := hashPairObsBound f p k; let D_b :=
    hashPairDensBound f p k
  let cnt := aiCount f p k; let obsB := EntropyGrid.observationBits k S D_b idx
  let lblB := EntropyGrid.labelBits k S D_b idx; let remB := EntropyGrid.remainingBits k S D_b idx
  have hobs_fit : ∀ seed : List Bool, seed.length = S → (hashPairEval f p z seed).1.length ≤ B := by
    intro seed hseed
    have hmem : hashPairEval f p z seed ∈ ((uniformList S).map (hashPairEval f p z)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨seed, mem_support_uniformList_iff.mpr hseed, rfl⟩
    rw [eval_hashPairEval_eq_joint f p z] at hmem
    obtain ⟨pair, _, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    rw [← hpair]
    exact aiAmpObs_length_le f p k pair.1
  have hraw := congrArg (fun x : ℝ≥0 => (x : ℝ)) (aiTestRaw_advantage_eq f p D z hvalid.index_lt)
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at hraw
  have hsf_pos : (0 : ℝ) < aiStretchFactor f p k := by exact_mod_cast aiStretchFactor_pos f p k
  have hdiv : (Game.advantage
      (((uniformList ((aiPRG f p).inputLen k)).map ((aiPRG f p).eval z)).bind
        (fun w => ProbComp.eval (D z w)))
      ((uniformList ((aiPRG f p).outputLen k)).bind (fun w => ProbComp.eval (D z w))) : ℝ) /
      (aiStretchFactor f p k : ℝ) =
      (Game.advantage
        (ProbComp.eval (ThreeSource.extract cnt S B obsB lblB remB
          (do let seed ← BitString.sampleList S; return (hashPairEval f p z seed, seed)) >>=
            aiTestRaw f p D z idx))
        ((uniformList (EntropyGrid.outputLength k S B D_b idx)).bind
          (fun w => ProbComp.eval (aiTestRaw f p D z idx w))) : ℝ) := by
    rw [hraw, mul_div_cancel_left₀ _ hsf_pos.ne']
    congr 2
    rw [ProbComp.eval_bind]
    exact congrArg (fun d => d.bind fun w => ProbComp.eval (aiTestRaw f p D z idx w))
      (ThreeSource.eval_generate cnt S B obsB lblB remB (hashPairEval f p z) hobs_fit)
  have htri1 := NNReal.coe_le_coe.mpr (Game.advantage_triangle
    (ProbComp.eval (ThreeSource.extract cnt S B obsB lblB remB
      (do let seed ← BitString.sampleList S; return (hashPairEval f p z seed, seed)) >>=
        aiTestRaw f p D z idx))
    (ProbComp.eval (ThreeSource.withoutSeeds cnt S B obsB lblB remB
      (HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= aiTestRaw f p D z idx))
    ((uniformList (EntropyGrid.outputLength k S B D_b idx)).bind
      (fun w => ProbComp.eval (aiTestRaw f p D z idx w))))
  have htri2 := NNReal.coe_le_coe.mpr (Game.advantage_triangle
    (ProbComp.eval (ThreeSource.withoutSeeds cnt S B obsB lblB remB
      (HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= aiTestRaw f p D z idx))
    (ProbComp.eval (ThreeSource.withoutLabels cnt S B obsB lblB remB
      (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= aiTestRaw f p D z idx))
    ((uniformList (EntropyGrid.outputLength k S B D_b idx)).bind
      (fun w => ProbComp.eval (aiTestRaw f p D z idx w))))
  simp only [NNReal.coe_add] at htri1 htri2
  have hrem := aiAmp_replace_remaining_le f p z hvalid (aiTestRaw f p D z idx)
  have hobs := aiAmp_replace_observations_le f p z hvalid (aiTestRaw f p D z idx)
  have hmid_real :
      ProbComp.eval (ThreeSource.withoutSeeds cnt S B obsB lblB remB
        (HashPair.sample (ampEval f p z) (ampInLen f p k)) >>= aiTestRaw f p D z idx) =
      ProbComp.eval (do
        let samples ← OracleComp.replicate cnt (HashPair.sample (ampEval f p z) (ampInLen f p k))
        let mid ← extractWordLabels cnt lblB samples
        aiTestLbl f p D z idx mid) := by
    simp only [ThreeSource.withoutSeeds, aiTestLbl, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  have hmid_ideal :
      ProbComp.eval (ThreeSource.withoutLabels cnt S B obsB lblB remB
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k)) >>=
          aiTestRaw f p D z idx) =
      ProbComp.eval (extractWordLabelsIdeal
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k)) cnt lblB >>=
          aiTestLbl f p D z idx) := by
    have h1 := congrArg (fun d : PMF (List Bool) => d.bind fun front => ProbComp.eval (do
      let suffix ← BitString.sampleList (remB * (cnt * S) + remB)
      aiTestRaw f p D z idx (front ++ suffix)))
      (ThreeSource.eval_ideal_labels cnt B obsB lblB
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p k)))
    simpa only [ThreeSource.withoutLabels, aiTestLbl, pmf_norm] using h1.symm
  rw [hmid_real] at htri1 htri2 hrem
  rw [hmid_ideal] at htri2 hobs
  linarith

end Papers.lipics_itcs_2021_29
