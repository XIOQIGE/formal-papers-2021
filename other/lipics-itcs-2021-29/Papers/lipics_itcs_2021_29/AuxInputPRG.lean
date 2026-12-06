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

public import Papers.lipics_itcs_2021_29.AuxInputPRGPeel
public import CslibFrontier.Crypto.Computational.Hybrid.SavedPrediction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Program
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Loop
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Progress
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Pseudoentropy.MaskedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordExtraction
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Auxiliary-Input Holenstein PRG Security Reduction

This module completes the proof of `aiPRG_distinguisher_to_inverter`: combining the peeled
label-extraction advantage from `AuxInputPRGPeel` with the clocked boosting sequence learner
(`SequenceLearner.predict`) and Goldreich–Levin hashed-parity word inversion
(`HashPair.wordInverter`), together with random grid-index sampling and a fair-coin fallback for
the high-entropy branch `H_lbl + gap > 1`, yields a uniform PPT inverter for `f`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Crypto.GoldreichLevin
open Cslib.Probability Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM Filter
open scoped NNReal ENNReal BigOperators

private theorem isPolyTime_bitsLen'' :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
  ComputableInPolyTime.encoding_length encBits

/-! ### Part 3: Pointwise boosting predictor and prediction-error bound -/

/-- Inverse distinguishing gap parameter for the boosting learner at length `k`. -/
noncomputable def aiInvGap (f : AuxInputFunction) (p qD : Polynomial ℕ) (k : ℕ) : ℕ :=
  dyadicSize (aiCount f p k) * 8 * qD.eval k * aiStretchFactor f p k

private theorem aiInvGap_pos (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (hqD : ∀ k, 0 < qD.eval k) (k : ℕ) : 0 < aiInvGap f p qD k := by
  unfold aiInvGap
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (dyadicSize_pos _) (by decide)) (hqD k))
    (aiStretchFactor_pos f p k)

private theorem isPolyTime_aiInvGap (f : AuxInputFunction) (p qD : Polynomial ℕ) :
    ComputableInPolyTime (aiInvGap f p qD) encUnary encUnary := by
  have h1 := (ComputableInPolyTime.unary_dyadicSize.comp (isPolyTime_aiCount f p)).unary_mul'
    (.const 8)
  have hq : ComputableInPolyTime (fun k => qD.eval k) encUnary encUnary :=
    polyTime_poly_eval qD
  exact (h1.unary_mul' hq).unary_mul' (isPolyTime_aiStretchFactor f p)

/-- Upper bound on the encoded length of `(z, idx)` for `idx < aiPRGGridSize f p |z|`. -/
@[expose] def aiBaseBound (f : AuxInputFunction) (p : Polynomial ℕ) (k : ℕ) : ℕ :=
  2 * k + 1 + (aiPRGGridSize f p k + 1)

private theorem aiBaseBound_ge (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) {idx : ℕ} (hidx : idx < aiPRGGridSize f p z.length) :
    (encPair encBits encUnary (z, idx)).length ≤ aiBaseBound f p z.length := by
  simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, aiBaseBound]
  omega

/-- Uniform code-length bound for saved coordinate predictors at length `k`. -/
@[expose] def aiCodeBound (f : AuxInputFunction) (p : Polynomial ℕ) (c_sl d_sl k : ℕ) : ℕ :=
  SavedPrediction.codeBound (aiBaseBound f p k) (aiCount f p k) c_sl d_sl
    (hashPairObsBound f p k) + 1

/-- Boosting parameters at `(k, idx)`. -/
noncomputable def aiLearnParams (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (c_sl d_sl k idx : ℕ) : Boosting.Parameters :=
  SequenceLearner.parameters k (EntropyGrid.numerator (hashPairDensBound f p k) idx)
    (hashPairDensBound f p k) (aiInvGap f p qD k) (aiCodeBound f p c_sl d_sl k)

private theorem isPolyTime_aiBaseBound (f : AuxInputFunction) (p : Polynomial ℕ) :
    ComputableInPolyTime (aiBaseBound f p) encUnary encUnary :=
  (((ComputableInPolyTime.const 2).unary_mul' ComputableInPolyTime.id').unary_add'
    (.const 1)).unary_add' ((isPolyTime_aiPRGGridSize f p).unary_add' (.const 1))

private theorem isPolyTime_aiCodeBound (f : AuxInputFunction) (p : Polynomial ℕ)
    (c_sl d_sl : ℕ) : ComputableInPolyTime (aiCodeBound f p c_sl d_sl) encUnary encUnary := by
  unfold aiCodeBound
  have h1 := isPolyTime_aiBaseBound f p
  have h2 := isPolyTime_aiCount f p
  have h3 := isPolyTime_hashPairObsBound f p
  fun_prop

private theorem isPolyTime_aiLearnParams (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (c_sl d_sl : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => aiLearnParams f p qD c_sl d_sl q.1 q.2)
      (encPair encUnary encUnary) Boosting.Parameters.encoding := by
  have hk := ComputableInPolyTime.fst encUnary encUnary
  have hidx := ComputableInPolyTime.snd encUnary encUnary
  exact SequenceLearner.isPolyTime_parameters hk
    (EntropyGrid.isPolyTime_numerator ((isPolyTime_hashPairDensBound f p).comp hk) hidx)
    ((isPolyTime_hashPairDensBound f p).comp hk)
    ((isPolyTime_aiInvGap f p qD).comp hk)
    ((isPolyTime_aiCodeBound f p c_sl d_sl).comp hk)

/-- Executable boosting predictor built from `eval_sl` at `(z, idx)`. -/
noncomputable def aiBoostPredict (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (c_sl d_sl : ℕ) (eval_sl : List Bool → List Bool → Bool)
    (z : List Bool) (idx : ℕ) (obs : List Bool) : ProbComp Bool :=
  let k := z.length
  SequenceLearner.predict eval_sl
    ((fun y => (aiAmpEncObs f p k y.1, y.2)) <$> aiLatentComp f p z)
    (encPair encBits encUnary (z, idx))
    (aiCount f p k) c_sl d_sl (hashPairObsBound f p k) (aiInvGap f p qD k)
    (aiLearnParams f p qD c_sl d_sl k idx) obs

private theorem isPPTOn_hashPairSample (f : AuxInputFunction) (p : Polynomial ℕ) :
    IsPPTOn encBits (encPair encBits encBool)
      (fun z => HashPair.sample (ampEval f p z) (ampInLen f p z.length)) := by
  have hsrc := (isPolyTime_hashPairSrcBits f p).comp isPolyTime_bitsLen''
  have hev := (isPolyTime_hashPairEval f p).isPPTOn
  have hprog : IsPPTOn encBits (encPair encBits encBool)
      (fun z => do let s ← BitString.sampleList (hashPairSrcBits f p z.length)
                   return hashPairEval f p z s) :=
    hsrc.sampleList.bind_with hev
  refine hprog.congr fun z => ?_
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.map,
    Function.comp_def] using eval_hashPairEval f p z

private theorem isPPTOn_aiBoostPredict (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (c_sl d_sl : ℕ) {eval_sl : List Bool → List Bool → Bool}
    (heval_sl : ComputableInPolyTime (fun pair => eval_sl pair.1 pair.2)
      (encPair encBits encBits) encBool) :
    IsPPTOn (encPair (encPair encBits encUnary) encBits) encBool
      (fun q => aiBoostPredict f p qD c_sl d_sl eval_sl q.1.1 q.1.2 q.2) := by
  let eIn := encPair (encPair encBits encUnary) encBits
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
  have hz := hp1.fst'
  have hidx := hp1.snd'
  have hk := isPolyTime_bitsLen''.comp hz
  have hbase : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => encPair encBits encUnary q.1) eIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encPair encBits encUnary) (encOut := encBits)
      (fun _ => rfl)).comp hp1
  have hsrc : IsPPTOn encBits (encPair encBits encBool)
      (fun z => (fun y => (aiAmpEncObs f p z.length y.1, y.2)) <$> aiLatentComp f p z) :=
    (isPPTOn_hashPairSample f p).congr fun z => (eval_aiLatentComp_encode f p z).symm
  exact SequenceLearner.isPPTOn_predict c_sl d_sl heval_sl
    (hsrc.preprocess hz) hbase
    (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)
    ((isPolyTime_aiCount f p).comp hk)
    ((isPolyTime_hashPairObsBound f p).comp hk)
    ((isPolyTime_aiInvGap f p qD).comp hk)
    ((isPolyTime_aiLearnParams f p qD c_sl d_sl).comp (hk.prod hidx))

/-- Any polynomially bounded sequence has `Nat.log 2 (g k) ≤ k` eventually. -/
private theorem eventually_natLog2_le {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∀ᶠ k in atTop, Nat.log 2 (g k) ≤ k := by
  have hdec := (negligible_geometric (ratio := (1 / 2 : ℝ≥0))
    (by norm_num)).polynomiallyBounded_mul hg
  filter_upwards [(negligible_iff_coe.mp hdec 0).eventually_le_const
    (by norm_num : (0 : ℝ) < 1)] with k hk
  simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_natCast, one_div, inv_pow,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : (g k : ℝ) ≤ (2 : ℝ) ^ k := by
    have := mul_le_mul_of_nonneg_right hk h2k.le
    rw [mul_assoc, inv_mul_cancel₀ h2k.ne', mul_one, one_mul] at this
    exact this
  have hleN : g k ≤ 2 ^ k := by exact_mod_cast hle
  exact (Nat.log_mono_right hleN).trans (by rw [Nat.log_pow (by decide)])

/-- Monotonicity of `SavedPrediction.codeBound` in `baseLength`. -/
private theorem codeBound_mono_base {b₁ b₂ count c d width : ℕ} (hb : b₁ ≤ b₂) :
    SavedPrediction.codeBound b₁ count c d width ≤
      SavedPrediction.codeBound b₂ count c d width := by
  unfold SavedPrediction.codeBound
  have hctx : SavedPrediction.contextBound b₁ count width ≤
      SavedPrediction.contextBound b₂ count width := by
    unfold SavedPrediction.contextBound
    omega
  have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right hctx (4 * width)) 6) d)
  dsimp only
  omega

private theorem exp_neg_div_mono {x c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (-2 * x ^ 2 / (c * a ^ 2)) ≤ Real.exp (-2 * x ^ 2 / (c * b ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hden : 0 < c * a ^ 2 := by positivity
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hdiv : 2 * x ^ 2 / (c * b ^ 2) ≤ 2 * x ^ 2 / (c * a ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left hsq hc.le)
  have h1 : -2 * x ^ 2 / (c * a ^ 2) = -(2 * x ^ 2 / (c * a ^ 2)) := by ring
  have h2 : -2 * x ^ 2 / (c * b ^ 2) = -(2 * x ^ 2 / (c * b ^ 2)) := by ring
  linarith

private theorem extractionSchedule_count_pos (k S inv : ℕ) :
    0 < ExtractionSchedule.count k S inv := by
  unfold ExtractionSchedule.count
  positivity

private theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem aiBoost_extraction_bound (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (c_sl d_sl k idx : ℕ)
    (hlogk : Nat.log 2 (2 * aiInvGap f p qD k * dyadicSize (hashPairDensBound f p k)) ≤ k) :
    2 * Real.exp (-2 * (aiSlack f p k : ℝ) ^ 2 /
        ((aiCount f p k : ℝ) *
          ((hashPairSrcBits f p k +
            Nat.log 2 (aiLearnParams f p qD c_sl d_sl k idx).rateBound + 2 : ℕ) : ℝ) ^ 2)) +
      Real.sqrt ((Fintype.card (BitString (EntropyGrid.labelBits k (hashPairSrcBits f p k)
          (hashPairDensBound f p k) idx)) : ℝ) *
        (2 * (2 : ℝ) ^ (-((aiCount f p k : ℝ) *
          (aiLearnParams f p qD c_sl d_sl k idx).delta - (aiSlack f p k : ℝ))))) / 2 ≤
      (ExtractionSchedule.error k : ℝ) := by
  let S := hashPairSrcBits f p k
  let D_b := hashPairDensBound f p k
  let slack := aiSlack f p k
  let cnt := aiCount f p k
  let lblB := EntropyGrid.labelBits k S D_b idx
  let rb := (aiLearnParams f p qD c_sl d_sl k idx).rateBound
  let δ := (aiLearnParams f p qD c_sl d_sl k idx).delta
  have hrb : rb = 2 * aiInvGap f p qD k * dyadicSize D_b := rfl
  have hinfo_le : ((S + Nat.log 2 rb + 2 : ℕ) : ℝ) ≤ ((S + k + 2 : ℕ) : ℝ) := by
    have hnat : S + Nat.log 2 rb + 2 ≤ S + k + 2 := by
      rw [hrb]; exact Nat.add_le_add_right (Nat.add_le_add_left hlogk S) 2
    exact_mod_cast hnat
  have hcnt_pos : (0 : ℝ) < (cnt : ℝ) :=
    Nat.cast_pos.mpr (extractionSchedule_count_pos k S (aiInvSlack f p k))
  have ha_pos : (0 : ℝ) < ((S + Nat.log 2 rb + 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.succ_pos (S + Nat.log 2 rb + 1))
  have hexp_mono := exp_neg_div_mono (x := (slack : ℝ)) hcnt_pos ha_pos hinfo_le
  have hbud' : (lblB : ℝ) + 2 * (slack : ℝ) ≤ (cnt : ℝ) * δ := by
    have hbud := EntropyGrid.label_budget k S D_b idx
    have hscale : (EntropyGrid.scale k S D_b : ℝ) = 2 * (slack : ℝ) := by
      have hnat : EntropyGrid.scale k S D_b = 2 * slack := rfl
      exact_mod_cast hnat
    have hcnt_eq : ExtractionSchedule.count k S (dyadicSize D_b - 1) = cnt := rfl
    have hdelta_eq : (EntropyGrid.numerator D_b idx : ℝ) / (dyadicSize D_b : ℝ) = δ := rfl
    have hlbl_eq : EntropyGrid.labelBits k S D_b idx = lblB := rfl
    rw [hscale, hcnt_eq, hdelta_eq, hlbl_eq] at hbud
    exact hbud.le
  have herr := ExtractionSchedule.error_le k S (aiInvSlack f p k) lblB δ hbud'
  have hcard : (Fintype.card (BitString lblB) : ℝ) = (2 : ℝ) ^ lblB := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  change 2 * Real.exp (-2 * (slack : ℝ) ^ 2 / ((cnt : ℝ) * ((S + Nat.log 2 rb + 2 : ℕ) : ℝ) ^ 2)) +
      Real.sqrt ((Fintype.card (BitString lblB) : ℝ) *
        (2 * (2 : ℝ) ^ (-((cnt : ℝ) * δ - (slack : ℝ))))) / 2 ≤
      (ExtractionSchedule.error k : ℝ)
  rw [hcard]
  have hcnt_eq' : (ExtractionSchedule.count k S (aiInvSlack f p k) : ℝ) = (cnt : ℝ) := rfl
  have hsl_eq' : (ExtractionSchedule.slack k S (aiInvSlack f p k) : ℝ) = (slack : ℝ) := rfl
  rw [hcnt_eq', hsl_eq'] at herr
  linarith

private theorem aiBoost_red_eq (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ)
    (s : List (List Bool × Bool)) :
    ProbComp.eval
      (extractLabels
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length)))
        (fun seed bits => LinearHash.hash (blocksEquiv seed) (ofList (aiCount f p z.length) bits))
        s >>=
        fun res => aiTestLbl f p D z idx (res.1, List.ofFn res.2.1, List.ofFn res.2.2)) =
    ProbComp.eval (aiTestSeq f p D z idx s) := by
  rw [aiTestSeq_eq, ProbComp.eval_bind, ProbComp.eval_bind, eval_extractWordLabels, PMF.bind_map]
  rfl

private theorem aiBoost_ideal_rew (f : AuxInputFunction) (p : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool) (idx : ℕ) :
    (extractLabelsIdeal
        (Output := BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx))
        ((fun x => aiAmpEncObs f p z.length x.1) <$> aiLatentComp f p z)
        (aiCount f p z.length)
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length)))).bind
        (fun res => ProbComp.eval
          (aiTestLbl f p D z idx (res.1, List.ofFn res.2.1, List.ofFn res.2.2))) =
    ProbComp.eval (extractWordLabelsIdeal
      (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p z.length))
      (aiCount f p z.length)
      (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
        (hashPairDensBound f p z.length) idx) >>= aiTestLbl f p D z idx) := by
  have henc := eval_aiLatentComp_encode f p z
  have hpub : ProbComp.eval ((fun x => aiAmpEncObs f p z.length x.1) <$> aiLatentComp f p z) =
      ProbComp.eval (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p z.length)) := by
    rw [ProbComp.eval_map, ProbComp.eval_map, ← henc, ProbComp.eval_map, PMF.map_comp]
    rfl
  rw [ProbComp.eval_bind, eval_extractWordLabelsIdeal, PMF.bind_map]
  have hid :
      extractLabelsIdeal
        (Output := BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx))
        ((fun x => aiAmpEncObs f p z.length x.1) <$> aiLatentComp f p z)
        (aiCount f p z.length)
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length))) =
      extractLabelsIdeal
        (Output := BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx))
        (Prod.fst <$> HashPair.sample (ampEval f p z) (ampInLen f p z.length))
        (aiCount f p z.length)
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length))) := by
    unfold extractLabelsIdeal
    rw [ProbComp.eval_replicate_congr hpub]
  rw [hid]
  rfl

private theorem aiBoost_close_err (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (c_sl d_sl : ℕ)
    (eval_sl : List Bool → List Bool → Bool) (z : List Bool) (idx : ℕ)
    [Fintype (AIAmpObs f p z.length)]
    (hlogk : Nat.log 2 (2 * aiInvGap f p qD z.length *
      dyadicSize (hashPairDensBound f p z.length)) ≤ z.length)
    (state : Boosting.State)
    (hdense : (aiLearnParams f p qD c_sl d_sl z.length idx).delta ≤
      Boosting.density (ProbComp.eval (aiLatentComp f p z))
        (aiLearnParams f p qD c_sl d_sl z.length idx).rate
        (fun x => state.margin (fun code x =>
          Boosting.signedPredict eval_sl code (aiAmpEncObs f p z.length x.1)) Prod.snd x -
            state.threshold)) :
    (Game.advantage
      ((ProbComp.eval (extractLabelsReal
        (maskedSample (aiLatentComp f p z) (fun x => aiAmpEncObs f p z.length x.1)
          Prod.snd (fun x => SequenceLearner.mask (Boosting.signedPredict eval_sl)
            (aiLearnParams f p qD c_sl d_sl z.length idx) state
            (aiAmpEncObs f p z.length x.1, x.2)))
        (aiCount f p z.length)
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length)))
        (fun s bits => LinearHash.hash
          (blocksEquiv (m := EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
            (hashPairDensBound f p z.length) idx) (k := aiCount f p z.length) s)
          (ofList (aiCount f p z.length) bits)))).bind
        (fun res => ProbComp.eval
          (aiTestLbl f p D z idx (res.1, List.ofFn res.2.1, List.ofFn res.2.2))))
      ((extractLabelsIdeal
        (Output := BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx))
        ((fun x => aiAmpEncObs f p z.length x.1) <$> aiLatentComp f p z)
        (aiCount f p z.length)
        (ProbComp.uniform (BitString (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
          (hashPairDensBound f p z.length) idx * aiCount f p z.length)))).bind
        (fun res => ProbComp.eval
          (aiTestLbl f p D z idx (res.1, List.ofFn res.2.1, List.ofFn res.2.2)))) : ℝ) ≤
    (ExtractionSchedule.error z.length : ℝ) := by
  let S := hashPairSrcBits f p z.length
  let D_b := hashPairDensBound f p z.length
  let cnt := aiCount f p z.length
  let lblB := EntropyGrid.labelBits z.length S D_b idx
  let params := aiLearnParams f p qD c_sl d_sl z.length idx
  let maskFn : AIAmpObs f p z.length × Bool → ProbComp Bool := fun x =>
    SequenceLearner.mask (Boosting.signedPredict eval_sl) params state
      (aiAmpEncObs f p z.length x.1, x.2)
  let seedComp : ProbComp (BitString (lblB * cnt)) := ProbComp.uniform (BitString (lblB * cnt))
  let hashFn : BitString (lblB * cnt) → List Bool → BitString lblB := fun s bits =>
    LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) s) (ofList cnt bits)
  let finTest : List (List Bool) × BitString (lblB * cnt) × BitString lblB → ProbComp Bool :=
    fun res => aiTestLbl f p D z idx (res.1, List.ofFn res.2.1, List.ofFn res.2.2)
  have hmass_src : ∀ x ∈ (ProbComp.eval (aiLatentComp f p z)).support,
      (2 : ℝ) ^ (-(S : ℝ)) ≤ (ProbComp.eval (aiLatentComp f p z) x).toReal := by
    intro x hx
    rw [eval_aiLatentComp] at hx ⊢
    exact aiAmpJoint_mass_ge f p z x hx
  have hhash : IsTwoUniversal (ProbComp.eval seedComp)
      (fun s (bits : Fin cnt → Bool) => hashFn s (List.ofFn bits)) := by
    simpa only [seedComp, hashFn, ProbComp.eval_uniform, ofList_ofFn] using
      LinearHash.isTwoUniversal_flat cnt lblB
  have hdense_w : params.delta ≤
      Boosting.density (ProbComp.eval (aiLatentComp f p z))
        ((1 : ℕ) / dyadicSize params.rateBound)
        (fun x => listVoteMargin
          (state.votes (Boosting.signedPredict eval_sl) (aiAmpEncObs f p z.length x.1)) x.2 -
          state.threshold) := by
    simpa only [params, Boosting.Parameters.rate, Boosting.Parameters.inverseRate,
      Boosting.State.margin, Boosting.State.votes, Nat.cast_one] using hdense
  have hclose := maskedSample_weight_extract_dist_bind_le (aiLatentComp f p z)
    (fun x => aiAmpEncObs f p z.length x.1) Prod.snd
    (fun x => state.votes (Boosting.signedPredict eval_sl) (aiAmpEncObs f p z.length x.1))
    cnt S params.rateBound 1 state.threshold hmass_src seedComp hashFn hhash hdense_w
    (Nat.cast_nonneg (aiSlack f p z.length)) (fun out => ProbComp.eval (finTest out))
  have hmask_eq :
      (fun value : AIAmpObs f p z.length × Bool =>
        Boosting.sampleWeight params.rateBound 1 state.threshold
          (state.votes (Boosting.signedPredict eval_sl) (aiAmpEncObs f p z.length value.1))
          value.2) = maskFn := by
    funext x
    simp only [maskFn, SequenceLearner.mask, Boosting.State.votes]
  rw [hmask_eq] at hclose
  rw [Game.advantage_eq_nndist, coe_nndist]
  exact hclose.trans (aiBoost_extraction_bound f p qD c_sl d_sl z.length idx hlogk)

private theorem advantage_transport {P1 P1a P1b P2 P2' P3 P3' : PMF Bool} {e : ℝ}
    (h1a : P1 = P1a) (h1b : P1 = P1b) (h2 : P2 = P2') (h3 : P3 = P3')
    (h : (Game.advantage P1 P2 : ℝ) - e ≤ (Game.advantage P1 P3 : ℝ)) :
    (Game.advantage P1a P2' : ℝ) - e ≤ |(P1b true).toReal - (P3' true).toReal| := by
  subst h1a; subst h2; subst h3; subst h1b
  simpa only [Game.coe_advantage, Game.coe_succProbability] using h

private theorem aiBoost_ideal_eq {Obs : Type}
    (latent : ProbComp (Obs × Bool)) (encObs : Obs → List Bool)
    (sampleWord : ProbComp (List Bool × Bool))
    (testLbl : List (List Bool) × List Bool × List Bool → ProbComp Bool)
    (cnt lblB : ℕ)
    (henc : ProbComp.eval ((fun x => (encObs x.1, x.2)) <$> latent) = ProbComp.eval sampleWord) :
    (extractLabelsIdeal (Output := BitString lblB)
      ((fun x => encObs x.1) <$> latent) cnt
      (ProbComp.uniform (BitString (lblB * cnt)))).bind
        (fun res => ProbComp.eval (testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2))) =
    ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> sampleWord) cnt lblB >>= testLbl) := by
  have hpub : ProbComp.eval ((fun x => encObs x.1) <$> latent) =
      ProbComp.eval (Prod.fst <$> sampleWord) := by
    rw [ProbComp.eval_map, ProbComp.eval_map, ← henc, ProbComp.eval_map, PMF.map_comp]
    congr 1
  rw [ProbComp.eval_bind, eval_extractWordLabelsIdeal, PMF.bind_map]
  have hid : extractLabelsIdeal (Output := BitString lblB)
        ((fun x => encObs x.1) <$> latent) cnt (ProbComp.uniform (BitString (lblB * cnt))) =
      extractLabelsIdeal (Output := BitString lblB)
        (Prod.fst <$> sampleWord) cnt (ProbComp.uniform (BitString (lblB * cnt))) := by
    unfold extractLabelsIdeal
    rw [ProbComp.eval_replicate_congr hpub]
  rw [hid]
  congr 1

private theorem aiBoost_seq_dist_core {Obs : Type}
    (latent : ProbComp (Obs × Bool)) (encObs : Obs → List Bool)
    (maskFn : Obs × Bool → ProbComp Bool)
    (sampleWord : ProbComp (List Bool × Bool))
    (testLbl : List (List Bool) × List Bool × List Bool → ProbComp Bool)
    (testSeq : List (List Bool × Bool) → ProbComp Bool)
    (cnt lblB : ℕ) (err gap : ℝ)
    (henc : ProbComp.eval ((fun x => (encObs x.1, x.2)) <$> latent) = ProbComp.eval sampleWord)
    (hred : ∀ s, ProbComp.eval (extractLabels
        (ProbComp.uniform (BitString (lblB * cnt)))
        (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed)
          (ofList cnt bits)) s >>=
        fun res => testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2)) =
      ProbComp.eval (testSeq s))
    (hseq_eq : ∀ s, testSeq s = (extractWordLabels cnt lblB s >>= testLbl))
    (hclose_err : (Game.advantage
      ((ProbComp.eval (extractLabelsReal
        (maskedSample latent (fun x => encObs x.1) Prod.snd maskFn)
        cnt (ProbComp.uniform (BitString (lblB * cnt)))
        (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed)
          (ofList cnt bits)))).bind
        (fun res => ProbComp.eval (testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2))))
      ((extractLabelsIdeal (Output := BitString lblB)
        ((fun x => encObs x.1) <$> latent) cnt
        (ProbComp.uniform (BitString (lblB * cnt)))).bind
        (fun res => ProbComp.eval (testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2)))) : ℝ) ≤
      err)
    (hfinal : gap ≤ (Game.advantage
      (ProbComp.eval (do
        let samples ← OracleComp.replicate cnt sampleWord
        let mid ← extractWordLabels cnt lblB samples
        testLbl mid))
      (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> sampleWord) cnt lblB >>= testLbl)) : ℝ) -
      err) :
    gap ≤ |Pr[OracleComp.replicate cnt ((fun x => (encObs x.1, x.2)) <$> latent) >>= testSeq] -
           Pr[OracleComp.replicate cnt
              (maskedSample latent (fun x => encObs x.1) Prod.snd maskFn) >>= testSeq]| := by
  have hreal_rew :
      ProbComp.eval (OracleComp.replicate cnt ((fun x => (encObs x.1, x.2)) <$> latent) >>=
        fun s => extractLabels (ProbComp.uniform (BitString (lblB * cnt)))
          (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed)
            (ofList cnt bits)) s >>=
          fun res => testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2)) =
      ProbComp.eval (do
        let samples ← OracleComp.replicate cnt sampleWord
        let mid ← extractWordLabels cnt lblB samples
        testLbl mid) := by
    rw [ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_replicate_congr henc]
    refine bind_congr_support _ _ _ fun s _ => ?_
    have h1 := hred s
    rw [hseq_eq s] at h1
    exact h1
  have hideal_rew := aiBoost_ideal_eq latent encObs sampleWord testLbl cnt lblB henc
  have hcomp_rew :
      ProbComp.eval (OracleComp.replicate cnt
          (maskedSample latent (fun x => encObs x.1) Prod.snd maskFn) >>=
        fun s => extractLabels (ProbComp.uniform (BitString (lblB * cnt)))
          (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed)
            (ofList cnt bits)) s >>=
          fun res => testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2)) =
      ProbComp.eval (OracleComp.replicate cnt
          (maskedSample latent (fun x => encObs x.1) Prod.snd maskFn) >>= testSeq) := by
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    exact bind_congr_support _ _ _ fun s _ => hred s
  have horig_rew :
      ProbComp.eval (OracleComp.replicate cnt ((fun x => (encObs x.1, x.2)) <$> latent) >>=
        fun s => extractLabels (ProbComp.uniform (BitString (lblB * cnt)))
          (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed)
            (ofList cnt bits)) s >>=
          fun res => testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2)) =
      ProbComp.eval (OracleComp.replicate cnt ((fun x => (encObs x.1, x.2)) <$> latent) >>=
        testSeq) := by
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    exact bind_congr_support _ _ _ fun s _ => hred s
  have hsub := extractLabels_sequence_gap_of_extraction_le
    ((fun x => (encObs x.1, x.2)) <$> latent)
    (maskedSample latent (fun x => encObs x.1) Prod.snd maskFn)
    cnt (ProbComp.uniform (BitString (lblB * cnt)))
    (fun seed bits => LinearHash.hash (blocksEquiv (m := lblB) (k := cnt) seed) (ofList cnt bits))
    (fun res => testLbl (res.1, List.ofFn res.2.1, List.ofFn res.2.2))
    (extractLabelsIdeal (Output := BitString lblB)
      ((fun x => encObs x.1) <$> latent) cnt (ProbComp.uniform (BitString (lblB * cnt))))
    hclose_err
  dsimp only at hsub
  exact hfinal.trans (advantage_transport hreal_rew horig_rew hideal_rew hcomp_rew hsub)

private theorem aiBoost_seq_dist (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (D : List Bool → List Bool → ProbComp Bool) (c_sl d_sl : ℕ)
    (eval_sl : List Bool → List Bool → Bool) (z : List Bool) (idx : ℕ)
    [Fintype (AIAmpObs f p z.length)]
    (hlogk : Nat.log 2 (2 * aiInvGap f p qD z.length *
      dyadicSize (hashPairDensBound f p z.length)) ≤ z.length)
    (herrk : (ExtractionSchedule.error z.length : ℝ) ≤
      1 / (8 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)))
    (hlbl_adv : 3 / (4 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) ≤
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
            (hashPairDensBound f p z.length) idx) >>= aiTestLbl f p D z idx)) : ℝ))
    (state : Boosting.State)
    (hdense : (aiLearnParams f p qD c_sl d_sl z.length idx).delta ≤
      Boosting.density (ProbComp.eval (aiLatentComp f p z))
        (aiLearnParams f p qD c_sl d_sl z.length idx).rate
        (fun x => state.margin (fun code x =>
          Boosting.signedPredict eval_sl code (aiAmpEncObs f p z.length x.1)) Prod.snd x -
            state.threshold)) :
    (dyadicSize (aiCount f p z.length) : ℝ) / (aiInvGap f p qD z.length : ℝ) ≤
      |Pr[OracleComp.replicate (aiCount f p z.length)
          ((fun x => (aiAmpEncObs f p z.length x.1, x.2)) <$> aiLatentComp f p z) >>=
            aiTestSeq f p D z idx] -
       Pr[OracleComp.replicate (aiCount f p z.length)
          (maskedSample (aiLatentComp f p z) (fun x => aiAmpEncObs f p z.length x.1) Prod.snd
            (fun x => SequenceLearner.mask (Boosting.signedPredict eval_sl)
              (aiLearnParams f p qD c_sl d_sl z.length idx) state
              (aiAmpEncObs f p z.length x.1, x.2))) >>=
            aiTestSeq f p D z idx]| := by
  have hgap_eq : (dyadicSize (aiCount f p z.length) : ℝ) / (aiInvGap f p qD z.length : ℝ) =
      1 / (8 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) := by
    have hdy : (dyadicSize (aiCount f p z.length) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne'
    have hmul : (aiInvGap f p qD z.length : ℝ) =
        (dyadicSize (aiCount f p z.length) : ℝ) *
          (8 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) := by
      simp only [aiInvGap, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hmul, ← div_div, div_self hdy]
  have hnum : (dyadicSize (aiCount f p z.length) : ℝ) / (aiInvGap f p qD z.length : ℝ) ≤
      3 / (4 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) -
        (ExtractionSchedule.error z.length : ℝ) := by
    rw [hgap_eq]
    have h34 :
        (3 : ℝ) / (4 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) =
        6 * (1 / (8 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ))) := by
      ring
    have h18 : (0 : ℝ) ≤
        1 / (8 * ((qD.eval z.length : ℕ) : ℝ) * (aiStretchFactor f p z.length : ℝ)) := by
      positivity
    linarith
  exact aiBoost_seq_dist_core (aiLatentComp f p z) (aiAmpEncObs f p z.length)
    (fun x => SequenceLearner.mask (Boosting.signedPredict eval_sl)
      (aiLearnParams f p qD c_sl d_sl z.length idx) state (aiAmpEncObs f p z.length x.1, x.2))
    (HashPair.sample (ampEval f p z) (ampInLen f p z.length))
    (aiTestLbl f p D z idx) (aiTestSeq f p D z idx)
    (aiCount f p z.length)
    (EntropyGrid.labelBits z.length (hashPairSrcBits f p z.length)
      (hashPairDensBound f p z.length) idx)
    (ExtractionSchedule.error z.length : ℝ)
    ((dyadicSize (aiCount f p z.length) : ℝ) / (aiInvGap f p qD z.length : ℝ))
    (eval_aiLatentComp_encode f p z) (aiBoost_red_eq f p D z idx)
    (fun s => aiTestSeq_eq f p D z idx s)
    (aiBoost_close_err f p qD D c_sl d_sl eval_sl z idx hlogk state hdense)
    (hnum.trans (sub_le_sub_right hlbl_adv _))

/-- Pointwise prediction-error bound of `aiBoostPredict` for any `|z| ≥ k_boost` and valid `idx`. -/
private theorem exists_boost_threshold (f : AuxInputFunction) (p qD : Polynomial ℕ)
    (hqD : ∀ k, 0 < qD.eval k)
    (D : List Bool → List Bool → ProbComp Bool) (k₀ : ℕ)
    (hdist : ∀ z : List Bool, k₀ ≤ z.length →
      (1 : ℝ) / ((qD.eval z.length : ℕ) : ℝ) ≤
        |(ProbComp.eval (do
            let s ← BitString.sampleList ((aiPRG f p).inputLen z.length)
            D z ((aiPRG f p).eval z s)) true).toReal -
         (ProbComp.eval (do
            let y ← BitString.sampleList ((aiPRG f p).outputLen z.length)
            D z y) true).toReal|)
    (c_sl d_sl : ℕ) (eval_sl : List Bool → List Bool → Bool)
    (hreal_sl : ∀ a {α : Type} (source : ProbComp α) (observe : α → List Bool) (truth : α → Bool)
        count width params state observation, observation.length ≤ width →
      ProbComp.eval ((fun code => eval_sl code observation) <$>
        SequenceLearner.candidates (Boosting.signedPredict eval_sl)
          ((fun x => (observe x, truth x)) <$> source)
          (encPair encBits encUnary a) count c_sl d_sl width params state) =
        ProbComp.eval (maskedSequencePredictor source observe truth
          (fun x => SequenceLearner.mask (Boosting.signedPredict eval_sl) params state
            (observe x, truth x))
          count (aiTestSeq f p D a.1 a.2) observation)) :
    ∃ k_boost : ℕ, k₀ ≤ k_boost ∧
      ∀ (z : List Bool), k_boost ≤ z.length →
        ∀ (idx : ℕ),
          EntropyGrid.Valid z.length (hashPairSrcBits f p z.length)
            (hashPairDensBound f p z.length) idx
            (PMF.entropy ((aiAmpJoint f p z).map Prod.fst))
            (PMF.conditionalEntropy (aiAmpJoint f p z))
            (1 / (2 * ((ampInLen f p z.length : ℝ) + 7))) →
          (ProbComp.eval (predictionGame (HashPair.sample (ampEval f p z))
            (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs)
            (ampInLen f p z.length)) false).toReal ≤
            (aiLearnParams f p qD c_sl d_sl z.length idx).delta / 2 -
              1 / (2 * ((aiLearnParams f p qD c_sl d_sl z.length idx).predictionInverseTolerance :
                ℝ)) := by
  have hlog_ev : ∀ᶠ k in atTop,
      Nat.log 2 (2 * aiInvGap f p qD k * dyadicSize (hashPairDensBound f p k)) ≤ k := by
    refine eventually_natLog2_le ?_
    exact (((PolynomiallyBounded.const 2).mul (isPolyTime_aiInvGap f p qD).polynomiallyBounded).mul
      (ComputableInPolyTime.unary_dyadicSize.comp
        (isPolyTime_hashPairDensBound f p)).polynomiallyBounded)
  have herr_ev : ∀ᶠ k in atTop,
      (ExtractionSchedule.error k : ℝ) ≤
        1 / (8 * ((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ)) := by
    have hpoly : PolynomiallyBounded (fun k => 8 * qD.eval k * aiStretchFactor f p k) :=
      ((PolynomiallyBounded.const 8).mul (polyTime_poly_eval qD).polynomiallyBounded).mul
        (isPolyTime_aiStretchFactor f p).polynomiallyBounded
    have hpos : ∀ k, 0 < 8 * qD.eval k * aiStretchFactor f p k :=
      fun k => Nat.mul_pos (Nat.mul_pos (by decide) (hqD k)) (aiStretchFactor_pos f p k)
    filter_upwards [ExtractionSchedule.error_negligible.eventually_le_inv_polynomial hpoly hpos]
      with k hk
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hk
  have hfail_ev : ∀ᶠ k in atTop,
      (SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl k 0)
        (aiInvGap f p qD k) : ℝ) ≤
        1 / (2 * ((aiLearnParams f p qD c_sl d_sl k 0).predictionInverseTolerance : ℝ)) := by
    have hconf :
        PolynomiallyBounded (fun k => (aiLearnParams f p qD c_sl d_sl k 0).confidence) := by
      simp only [aiLearnParams, SequenceLearner.parameters]
      exact .id
    have hdens :
        PolynomiallyBounded (fun k => (aiLearnParams f p qD c_sl d_sl k 0).densityBound) := by
      simp only [aiLearnParams, SequenceLearner.parameters]
      exact (isPolyTime_hashPairDensBound f p).polynomiallyBounded
    have hrate :
        PolynomiallyBounded (fun k => (aiLearnParams f p qD c_sl d_sl k 0).rateBound) := by
      simp only [aiLearnParams, SequenceLearner.parameters]
      exact (((PolynomiallyBounded.const 2).mul
        (isPolyTime_aiInvGap f p qD).polynomiallyBounded).mul
        (ComputableInPolyTime.unary_dyadicSize.comp
          (isPolyTime_hashPairDensBound f p)).polynomiallyBounded)
    refine SequenceLearner.failureBound_eventually_le
      (params := fun k => aiLearnParams f p qD c_sl d_sl k 0)
      (inverseGap := aiInvGap f p qD)
      hconf hdens hrate (isPolyTime_aiInvGap f p qD).polynomiallyBounded
      (fun _ => le_rfl)
  obtain ⟨k₁, hk₁⟩ := (hlog_ev.and (herr_ev.and hfail_ev)).exists_forall_of_atTop
  refine ⟨max k₀ k₁, le_max_left _ _, fun z hz idx hvalid => ?_⟩
  set k := z.length
  set m := ampInLen f p k
  set S := hashPairSrcBits f p k
  set B := hashPairObsBound f p k
  set D_b := hashPairDensBound f p k
  set cnt := aiCount f p k
  set lblB := EntropyGrid.labelBits k S D_b idx
  obtain ⟨hlogk, herrk, hfailk⟩ := hk₁ k (le_trans (le_max_right k₀ k₁) hz)
  have hparams_valid : (aiLearnParams f p qD c_sl d_sl k idx).Valid :=
    ⟨EntropyGrid.numerator_pos D_b idx, hvalid.numerator_le⟩
  have hfail_eq :
      SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl k idx) (aiInvGap f p qD k) =
      SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl k 0) (aiInvGap f p qD k) := rfl
  have htol_eq :
      (aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance =
      (aiLearnParams f p qD c_sl d_sl k 0).predictionInverseTolerance := rfl
  have hdist_z : (1 : ℝ) / ((qD.eval k : ℕ) : ℝ) ≤
      (Game.advantage
        (((uniformList ((aiPRG f p).inputLen k)).map ((aiPRG f p).eval z)).bind
          (fun w => ProbComp.eval (D z w)))
        ((uniformList ((aiPRG f p).outputLen k)).bind (fun w => ProbComp.eval (D z w))) : ℝ) := by
    have h0 := hdist z (le_trans (le_max_left k₀ k₁) hz)
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simpa only [ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_map, Function.comp_def]
      using h0
  have hlbl_adv : 3 / (4 * ((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ)) ≤
      (Game.advantage
        (ProbComp.eval (do
          let samples ← OracleComp.replicate cnt (HashPair.sample (ampEval f p z) m)
          let mid ← extractWordLabels cnt lblB samples
          aiTestLbl f p D z idx mid))
        (ProbComp.eval (extractWordLabelsIdeal
          (Prod.fst <$> HashPair.sample (ampEval f p z) m) cnt lblB >>=
            aiTestLbl f p D z idx)) : ℝ) := by
    have hsf_pos : (0 : ℝ) < aiStretchFactor f p k := by exact_mod_cast aiStretchFactor_pos f p k
    have h1 := aiTestLbl_advantage_ge f p D z hvalid
    have hk_eq : z.length = k := rfl
    have hm_eq : ampInLen f p k = m := rfl
    have hS_eq : hashPairSrcBits f p k = S := rfl
    have hDb_eq : hashPairDensBound f p k = D_b := rfl
    have hcnt_eq : aiCount f p k = cnt := rfl
    have hlblB_eq : EntropyGrid.labelBits k S D_b idx = lblB := rfl
    rw [hk_eq, hm_eq, hS_eq, hDb_eq, hcnt_eq, hlblB_eq] at h1
    have h2 : (1 : ℝ) / ((qD.eval k : ℕ) : ℝ) / (aiStretchFactor f p k : ℝ) ≤
        (Game.advantage
          (((uniformList ((aiPRG f p).inputLen k)).map ((aiPRG f p).eval z)).bind
            (fun w => ProbComp.eval (D z w)))
          ((uniformList ((aiPRG f p).outputLen k)).bind (fun w => ProbComp.eval (D z w))) : ℝ) /
          (aiStretchFactor f p k : ℝ) := div_le_div_of_nonneg_right hdist_z hsf_pos.le
    have h3 : (1 : ℝ) / ((qD.eval k : ℕ) : ℝ) / (aiStretchFactor f p k : ℝ) =
        1 / (((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ)) := by rw [div_div]
    have h4 : (1 : ℝ) / (((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ)) -
        2 * (1 / (8 * ((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ))) =
        3 / (4 * ((qD.eval k : ℕ) : ℝ) * (aiStretchFactor f p k : ℝ)) := by ring
    linarith
  have hk_eq : z.length = k := rfl
  have hm_eq : ampInLen f p k = m := rfl
  have hS_eq : hashPairSrcBits f p k = S := rfl
  have hDb_eq : hashPairDensBound f p k = D_b := rfl
  have hcnt_eq : aiCount f p k = cnt := rfl
  have hlblB_eq : EntropyGrid.labelBits k S D_b idx = lblB := rfl
  let _ : Fintype (AIAmpObs f p z.length) := Fintype.ofFinite _
  have hseq_dist := aiBoost_seq_dist f p qD D c_sl d_sl eval_sl z idx
    (by rw [hk_eq]; exact hlogk) (by rw [hk_eq]; exact herrk)
    (by rw [hk_eq, hm_eq, hS_eq, hDb_eq, hcnt_eq, hlblB_eq]; exact hlbl_adv)
  have hpred := SequenceLearner.predict_error (aiLatentComp f p z)
    (fun x => aiAmpEncObs f p z.length x.1) Prod.snd eval_sl (encPair encBits encUnary (z, idx))
    (aiCount f p z.length) c_sl d_sl B (aiInvGap f p qD z.length)
    (aiLearnParams f p qD c_sl d_sl z.length idx)
    (aiTestSeq f p D z idx) hparams_valid (aiInvGap_pos f p qD hqD k)
    (SequenceLearner.parameters_gamma_le _ _ _ _ _ hparams_valid (aiInvGap_pos f p qD hqD k))
    (fun x _ => aiAmpObs_length_le f p k x.1)
    (Nat.add_le_add_right (codeBound_mono_base (aiBaseBound_ge f p z hvalid.index_lt)) 1)
    (fun state x _ => hreal_sl (z, idx) (aiLatentComp f p z) (fun y => aiAmpEncObs f p k y.1)
      Prod.snd cnt B (aiLearnParams f p qD c_sl d_sl k idx) state (aiAmpEncObs f p k x.1)
      (aiAmpObs_length_le f p k x.1))
    hseq_dist
  have hlaw : ProbComp.eval (predictionGame (HashPair.sample (ampEval f p z))
      (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m) =
      ProbComp.eval (do
        let x ← aiLatentComp f p z
        (fun answer => answer == x.2) <$>
          SequenceLearner.predict eval_sl
            ((fun y => (aiAmpEncObs f p z.length y.1, y.2)) <$> aiLatentComp f p z)
            (encPair encBits encUnary (z, idx)) (aiCount f p z.length) c_sl d_sl B
            (aiInvGap f p qD z.length) (aiLearnParams f p qD c_sl d_sl z.length idx)
            (aiAmpEncObs f p z.length x.1)) := by
    rw [predictionGame, predictionExperiment, ProbComp.eval_bind, ← eval_aiLatentComp_encode f p z]
    simp only [aiBoostPredict, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    rfl
  rw [hlaw]
  set δ := (aiLearnParams f p qD c_sl d_sl z.length idx).delta
  set T : ℝ := ((aiLearnParams f p qD c_sl d_sl k 0).predictionInverseTolerance : ℝ)
  set F : ℝ := (SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl k 0)
    (aiInvGap f p qD k) : ℝ)
  have hfail_eq' : (SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl z.length idx)
      (aiInvGap f p qD z.length) : ℝ) = F := by
    change (SequenceLearner.failureBound (aiLearnParams f p qD c_sl d_sl k idx)
      (aiInvGap f p qD k) : ℝ) = F
    rw [hfail_eq]
  have htol_eq' : ((aiLearnParams f p qD c_sl d_sl z.length idx).predictionInverseTolerance : ℝ) =
      T := by
    change ((aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance : ℝ) = T
    rw [htol_eq]
  have hT_pos : 0 < (aiLearnParams f p qD c_sl d_sl k 0).predictionInverseTolerance :=
    Boosting.Parameters.predictionInverseTolerance_pos _
  have hT : T ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
  have h1 : (1 : ℝ) / T - 1 / (2 * T) = 1 / (2 * T) := by
    field_simp [hT]; ring
  rw [hfail_eq', htol_eq'] at hpred
  have hgoal_eq : (aiLearnParams f p qD c_sl d_sl k idx).delta / 2 -
      1 / (2 * ((aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance : ℝ)) =
      δ / 2 - 1 / (2 * T) := by
    rw [htol_eq]
  rw [hgoal_eq]
  linarith

/-! ### Part 4: Pointwise inversion via `HashPair.wordInverter` and final assembly -/

private theorem precision_three_ge {m : ℕ} (hm : 8 ≤ m) :
    8 * HashPair.hashCount m ≤ precision 3 m := by
  have hdy : HashPair.hashCount m ≤ 2 * (m + 6) := by
    unfold HashPair.hashCount dyadicSize
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hsq : 9 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
  have hcube : 16 * (m + 6) ≤ (m + 1) ^ 3 := by
    rw [pow_succ, pow_two]
    nlinarith
  simp only [precision] at *
  omega

/-- Polynomial budget domination: encoding `((z, idx), obs)` for `idx < aiPRGGridSize f p |z|`
is polynomially bounded by encoding `(ampInLen f p |z|, obs)`. -/
private theorem exists_ai_budget_le (f : AuxInputFunction) (p : Polynomial ℕ)
    (hp : ∀ n, 0 < p.eval n) (c d : ℕ) :
    ∃ c' d' : ℕ, ∀ (z obs : List Bool) (idx : ℕ), idx < aiPRGGridSize f p z.length →
      c * ((encPair (encPair encBits encUnary) encBits ((z, idx), obs)).length + 1) ^ d ≤
        c' * ((encPair encUnary encBits (ampInLen f p z.length, obs)).length + 1) ^ d' := by
  obtain ⟨C, D, hC⟩ :=
    polynomiallyBounded_iff_le.mp (isPolyTime_aiPRGGridSize f p).polynomiallyBounded
  refine ⟨c * (4 * C + 8) ^ d, (D + 1) * d, fun z obs idx hidx => ?_⟩
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  have hk_le_m : z.length ≤ ampInLen f p z.length := by
    have h1 : z.length ≤ ampBlocks f p z.length := by
      rw [ampBlocks_eq]
      have := hp (f.inputLen z.length)
      nlinarith
    have h2 : ampBlocks f p z.length ≤ ampInLen f p z.length :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact h1.trans h2
  set L := 2 * ampInLen f p z.length + 1 + obs.length + 1
  have hLD : L ≤ L ^ (D + 1) := Nat.le_self_pow (Nat.succ_ne_zero D) L
  have hCL : C * (z.length + 1) ^ D ≤ C * L ^ (D + 1) :=
    Nat.mul_le_mul_left C
      ((Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ D)))
  have hC1 : C ≤ C * L ^ (D + 1) := Nat.le_mul_of_pos_right C (by omega)
  have hidx_le : idx ≤ C * (z.length + 1) ^ D + C := by
    have := hC z.length; omega
  have h1 : 2 * (2 * z.length + 1) + obs.length + 2 ≤ 4 * L := by omega
  have hbase : 2 * (2 * z.length + 1 + idx) + 1 + obs.length + 1 ≤
      (4 * C + 8) * L ^ (D + 1) := by
    have hL1 : 1 ≤ L ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc c * (2 * (2 * z.length + 1 + idx) + 1 + obs.length + 1) ^ d
      ≤ c * ((4 * C + 8) * L ^ (D + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
    _ = c * (4 * C + 8) ^ d * L ^ ((D + 1) * d) := by rw [mul_pow, ← pow_mul, mul_assoc]

private theorem two_div_hashCount_sub_gap (m : ℕ) :
    1 / (2 * ((m : ℝ) + 7)) ≤
      2 / (HashPair.hashCount m : ℝ) - 1 / (2 * ((m : ℝ) + 7)) := by
  have hdy : (HashPair.hashCount m : ℝ) ≤ 2 * ((m : ℝ) + 6) := by
    have h1 : HashPair.hashCount m ≤ 2 * (m + 6) := by
      unfold HashPair.hashCount dyadicSize
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast h1
  have hhc_pos : (0 : ℝ) < HashPair.hashCount m := by
    exact_mod_cast dyadicSize_pos (m + 6)
  have h1 : 1 / ((m : ℝ) + 6) ≤ 2 / (HashPair.hashCount m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hhc_pos]; nlinarith
  have h2 : 1 / ((m : ℝ) + 7) ≤ 1 / ((m : ℝ) + 6) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1 / (2 * ((m : ℝ) + 7)) + 1 / (2 * ((m : ℝ) + 7)) = 1 / ((m : ℝ) + 7) := by
    field_simp; ring
  linarith

private theorem length_mem_support_wordInverter (fn : List Bool → List Bool)
    (evalPred : ℕ × List Bool → List Bool → Bool) (c d deg n : ℕ) (img pre : List Bool)
    (hpre : pre ∈ (ProbComp.eval (HashPair.wordInverter fn evalPred c d deg n img)).support) :
    pre.length = n := by
  simp only [HashPair.wordInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpre
  rcases hpre with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [wordDecode_eq_ofFn]
  exact List.length_ofFn

private theorem invertSuccessProb_eq_inversionGame (f : AuxInputFunction) (p : Polynomial ℕ)
    (z : List Bool) (inv : List Bool → ProbComp (List Bool))
    (hlen : ∀ y pre, pre ∈ (ProbComp.eval (inv y)).support → pre.length = ampInLen f p z.length) :
    invertSuccessProb (ampEval f p z) (ampInLen f p z.length) (fun y => ProbComp.eval (inv y)) =
      Pr[inversionGame (ampEval f p z) (fun _ y => inv y) (ampInLen f p z.length)] := by
  rw [invertSuccessProb_eq]
  unfold inversionGame inversionExperiment
  simp only [ProbComp.eval_bind, BitString.eval_sampleList]
  congr 1; congr 1
  ext b; simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun u => ?_
  congr 1
  refine tsum_congr fun pre => ?_
  by_cases hpre : ProbComp.eval (inv (ampEval f p z u)) pre = 0
  · simp [hpre]
  · have hl := hlen _ _ ((PMF.mem_support_iff _ _).mpr hpre)
    simp [hl, beq_eq_decide]

private theorem fair_coin_predictionGame (src : ℕ → ProbComp (List Bool × Bool)) (m : ℕ) :
    Pr[predictionGame src (fun _ _ => ProbComp.uniform Bool) m] = 1 / 2 := by
  have hlaw : ProbComp.eval (predictionGame src (fun _ _ => ProbComp.uniform Bool) m) =
      PMF.uniformOfFintype Bool := by
    simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    trans (ProbComp.eval (src m)).bind fun _ => PMF.uniformOfFintype Bool
    · refine bind_congr_support _ _ _ fun a _ => ?_
      cases a.2
      · let e : Bool ≃ Bool :=
          { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not,
            right_inv := Bool.not_not }
        have hnot : (fun ans : Bool => ans == false) = (e : Bool → Bool) := by
          funext b; cases b <;> rfl
        change (PMF.uniformOfFintype Bool).map (fun ans => ans == false) = _
        rw [hnot]
        exact PMF.uniformOfFintype_map_equiv e
      · have hid : (fun ans : Bool => ans == true) = id := by
          funext b; cases b <;> rfl
        change (PMF.uniformOfFintype Bool).map (fun ans => ans == true) = _
        rw [hid, PMF.map_id]
    · exact PMF.bind_const _ _
  simp [hlaw, PMF.uniformOfFintype_apply, Fintype.card_bool, one_div]

private theorem uniformList_map_headD {budget : ℕ} (hpos : 1 ≤ budget) :
    ProbComp.eval (ProbComp.uniform Bool) =
      (uniformList budget).map (fun tape => tape.headD false) := by
  rcases Nat.exists_eq_add_of_le' hpos with ⟨r, rfl⟩
  rw [show r + 1 = 1 + r by omega, uniformList_add]
  simp only [ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h1 : ∀ a ∈ (uniformList 1).support,
      (uniformList r).map (fun b => (a ++ b).headD false) = PMF.pure (a.headD false) := by
    intro a ha
    have haL : a.length = 1 := length_of_mem_support_uniformList ha
    cases a with
    | nil => simp at haL
    | cons x xs =>
      simp only [List.cons_append, List.headD_cons]
      exact PMF.map_const _ _
  have h2 : (uniformList 1).bind (fun a => (uniformList r).map (fun b =>
      (a ++ b).headD false)) = (uniformList 1).map (fun a => a.headD false) := by
    ext c; simp only [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : uniformList 1 a = 0
    · simp [ha]
    · have h1c := congrFun (congrArg DFunLike.coe (h1 a ((PMF.mem_support_iff _ _).mpr ha))) c
      simp only [PMF.map_apply, PMF.pure_apply] at h1c
      rw [h1c]; simp
  rw [h2]
  simp only [uniformList, PMF.map_comp, Function.comp_def]
  have h3 : (fun x : BitString 1 => (List.ofFn x).headD false) = fun x => x 0 := by
    funext x; simp [List.ofFn_succ]
  rw [h3]
  exact (PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool)).symm

/-- **Main auxiliary-input PRG security reduction (Stage 1 of Theorem 8)**:
any uniform PPT distinguisher achieving `1 / qD(|z|)` advantage against `aiPRG f p` on all
sufficiently long `z` yields a uniform PPT `(1 - 1 / p)`-inverter for `f`. -/
theorem aiPRG_distinguisher_to_inverter (f : AuxInputFunction) (p : Polynomial ℕ)
    (hp : ∀ k, 0 < p.eval k)
    (D : List Bool → List Bool → ProbComp Bool)
    (hD : IsPPTOn (encPair encBits encBits) encBool (fun q => D q.1 q.2))
    (qD : Polynomial ℕ) (hqD : ∀ k, 0 < qD.eval k) (k₀ : ℕ)
    (hdist : ∀ z : List Bool, k₀ ≤ z.length →
      (1 : ℝ) / ((qD.eval z.length : ℕ) : ℝ) ≤
        |(ProbComp.eval (do
            let s ← BitString.sampleList ((aiPRG f p).inputLen z.length)
            D z ((aiPRG f p).eval z s)) true).toReal -
         (ProbComp.eval (do
            let y ← BitString.sampleList ((aiPRG f p).outputLen z.length)
            D z y) true).toReal|) :
    ∃ A : List Bool → List Bool → ProbComp (List Bool),
      IsPPTOn (encPair encBits encBits) encBits (fun q => A q.1 q.2) ∧
      InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ))
        (fun q => ProbComp.eval (A q.1 q.2)) := by
  -- 1. Extract the saved-prediction evaluator for `aiTestSeq`.
  obtain ⟨c_sl, d_sl, eval_sl, heval_sl, hreal_sl⟩ :=
    SequenceLearner.exists_evaluator
      (test := fun (a : List Bool × ℕ) (s : List (List Bool × Bool)) => aiTestSeq f p D a.1 a.2 s)
      (isPPTOn_aiTestSeq f p hD)
  -- 2. Extract threshold `k_boost` for `aiBoostPredict`.
  obtain ⟨k_boost, hk₀_le, hboost⟩ :=
    exists_boost_threshold f p qD hqD D k₀ hdist c_sl d_sl eval_sl hreal_sl
  -- 3. Realize `aiBoostPredict` by a total seeded evaluator and dominate its coin budget.
  obtain ⟨c_p, d_p, eval_p, heval_p, _, hreal_p⟩ :=
    (isPPTOn_aiBoostPredict f p qD c_sl d_sl heval_sl).exists_total_seeded_evaluator
  obtain ⟨c', d', hbudget⟩ := exists_ai_budget_le f p hp c_p d_p
  -- 4. Build the two word inverters: fair-coin fallback (`W_fair`) and boosted (`W_boost`).
  let W_fair (z img : List Bool) : ProbComp (List Bool) :=
    HashPair.wordInverter (ampEval f p z) (fun _ tape => tape.headD false) 1 0 3
      (ampInLen f p z.length) img
  let W_boost (z : List Bool) (idx : ℕ) (img : List Bool) : ProbComp (List Bool) :=
    HashPair.wordInverter (ampEval f p z) (fun (_, obs) tape => eval_p ((z, idx), obs) tape)
      c' d' 3 (ampInLen f p z.length) img
  -- 5. Combine them uniformly without advice by flipping a fair coin and sampling `idx`.
  let B_inv (z img : List Bool) : ProbComp (List Bool) := do
    let coin ← ProbComp.uniform Bool
    if coin then
      W_fair z img
    else
      let idx ← ProbComp.sampleDyadicIndex (aiPRGGridSize f p z.length)
      if idx < aiPRGGridSize f p z.length then W_boost z idx img
      else pure (List.replicate (ampInLen f p z.length) false)
  -- 6. Certify `IsPPTOn` for `B_inv`.
  have hW_fair : IsPPTOn (encPair encBits encBits) encBits (fun q => W_fair q.1 q.2) := by
    have hfn : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        ampEval f p q.1.1 q.2) (encPair (encPair encBits encBits) encBits) encBits :=
      (isPolyTime_ampEval f p).comp
        (((ComputableInPolyTime.fst (encPair encBits encBits) encBits).fst').prod
          (ComputableInPolyTime.snd (encPair encBits encBits) encBits))
    have hev : ComputableInPolyTime
        (fun q : ((List Bool × List Bool) × (ℕ × List Bool)) × List Bool => q.2.headD false)
        (encPair (encPair (encPair encBits encBits) (encPair encUnary encBits)) encBits) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (ComputableInPolyTime.snd _ _)
    exact isPPTOn_wordInverter_captured hfn hev
      ((isPolyTime_ampInLen f p).comp (isPolyTime_bitsLen''.comp (.fst encBits encBits)))
      (.snd encBits encBits) 1 0 3
  have hW_boost : IsPPTOn (encPair (encPair encBits encBits) encUnary) encBits
      (fun q => W_boost q.1.1 q.2 q.1.2) := by
    let eIn := encPair (encPair encBits encBits) encUnary
    have hfn : ComputableInPolyTime (fun q : ((List Bool × List Bool) × ℕ) × List Bool =>
        ampEval f p q.1.1.1 q.2) (encPair eIn encBits) encBits :=
      (isPolyTime_ampEval f p).comp
        (((ComputableInPolyTime.fst eIn encBits).fst'.fst').prod
          (ComputableInPolyTime.snd eIn encBits))
    have hev : ComputableInPolyTime
        (fun q : (((List Bool × List Bool) × ℕ) × (ℕ × List Bool)) × List Bool =>
          eval_p ((q.1.1.1.1, q.1.1.2), q.1.2.2) q.2)
        (encPair (encPair eIn (encPair encUnary encBits)) encBits) encBool := by
      have hp1 := ComputableInPolyTime.fst (encPair eIn (encPair encUnary encBits)) encBits
      have htape := ComputableInPolyTime.snd (encPair eIn (encPair encUnary encBits)) encBits
      have harg := hp1.fst'
      have hobs := hp1.snd'.snd'
      exact heval_p.comp (((harg.fst'.fst'.prod harg.snd').prod hobs).prod htape)
    exact isPPTOn_wordInverter_captured hfn hev
      ((isPolyTime_ampInLen f p).comp
        (isPolyTime_bitsLen''.comp
          ((ComputableInPolyTime.fst (encPair encBits encBits) encUnary).fst')))
      ((ComputableInPolyTime.fst (encPair encBits encBits) encUnary).snd') c' d' 3
  have hB_ppt : IsPPTOn (encPair encBits encBits) encBits (fun q => B_inv q.1 q.2) := by
    have hgrid : ComputableInPolyTime
        (fun q : List Bool × List Bool => aiPRGGridSize f p q.1.length)
        (encPair encBits encBits) encUnary :=
      (isPolyTime_aiPRGGridSize f p).comp
        (isPolyTime_bitsLen''.comp (ComputableInPolyTime.fst encBits encBits))
    have hidx : IsPPTOn (encPair encBits encBits) encUnary
        (fun q => ProbComp.sampleDyadicIndex (aiPRGGridSize f p q.1.length)) :=
      isPPTOn_sampleDyadicIndex hgrid
    have hrep : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => List.replicate (ampInLen f p q.1.1.length) false)
        (encPair (encPair encBits encBits) encUnary) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp
        ((isPolyTime_ampInLen f p).comp (isPolyTime_bitsLen''.comp
          ((ComputableInPolyTime.fst (encPair encBits encBits) encUnary).fst')))
    have hcond : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => decide (q.2 < aiPRGGridSize f p q.1.1.length))
        (encPair (encPair encBits encBits) encUnary) encBool :=
      ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd (encPair encBits encBits) encUnary)
        (hgrid.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
    have hbranch2 : IsPPTOn (encPair (encPair encBits encBits) encUnary) encBits
        (fun q => if q.2 < aiPRGGridSize f p q.1.1.length then W_boost q.1.1 q.2 q.1.2
          else pure (List.replicate (ampInLen f p q.1.1.length) false)) :=
      (IsPPTOn.ite hcond hW_boost hrep.isPPTOn).congr fun q => by
        by_cases hlt : q.2 < aiPRGGridSize f p q.1.1.length <;> simp [hlt]
    have helse : IsPPTOn (encPair encBits encBits) encBits
        (fun q => do
          let idx ← ProbComp.sampleDyadicIndex (aiPRGGridSize f p q.1.length)
          if idx < aiPRGGridSize f p q.1.length then W_boost q.1 idx q.2
          else pure (List.replicate (ampInLen f p q.1.length) false)) := by
      refine (hidx.keep_input.bind hbranch2).congr fun q => ?_
      simp only [bind_map_left]
    have hcoinCond : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × Bool => decide (p.2 = true))
        (encPair (encPair encBits encBits) encBool) encBool :=
      (ComputableInPolyTime.snd (encPair encBits encBits) encBool).of_enc_eq fun p => by
        cases p.2 <;> rfl
    have htop := (isPPTOn_uniform_bool (encPair encBits encBits)).keep_input.bind
      (IsPPTOn.ite hcoinCond
        (hW_fair.preprocess (ComputableInPolyTime.fst (encPair encBits encBits) encBool))
        (helse.preprocess (ComputableInPolyTime.fst (encPair encBits encBits) encBool)))
    refine htop.congr fun q => ?_
    simp only [B_inv, bind_map_left]
  -- 7. Find a positive polynomial `qB` bounding the inverse success probability of `B_inv`.
  have hpoly_denom : PolynomiallyBounded (fun k =>
      512 * dyadicSize (aiPRGGridSize f p k) *
        dyadicSize (16 * HashPair.hashCount (ampInLen f p k)) ^ 2 *
        (ampInLen f p k + 7) + 1) := by
    have h1 := (ComputableInPolyTime.unary_dyadicSize.comp
      (isPolyTime_aiPRGGridSize f p)).polynomiallyBounded
    have h2 := (ComputableInPolyTime.unary_dyadicSize.comp
      ((ComputableInPolyTime.const 16).unary_mul'
        (HashPair.computableInPolyTime_hashCount (isPolyTime_ampInLen f p)))).polynomiallyBounded
    have h3 := ((isPolyTime_ampInLen f p).unary_add' (.const 7)).polynomiallyBounded
    exact (((((PolynomiallyBounded.const 512).mul h1).mul (h2.pow 2)).mul h3).add (.const 1))
  obtain ⟨Cq, Dq, hCq⟩ := polynomiallyBounded_iff_le.mp hpoly_denom
  let qB : Polynomial ℕ := Polynomial.C (Cq + 1) * (Polynomial.X + 1) ^ Dq + Polynomial.C (Cq + 1)
  have hqB_pos : ∀ k, 0 < qB.eval k := fun k => by
    simp only [qB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; positivity
  have hqB_gt : ∀ k,
      512 * dyadicSize (aiPRGGridSize f p k) *
        dyadicSize (16 * HashPair.hashCount (ampInLen f p k)) ^ 2 *
        (ampInLen f p k + 7) < qB.eval k := by
    intro k
    have h1 := hCq k
    have h2 : qB.eval k = (Cq + 1) * (k + 1) ^ Dq + (Cq + 1) := by
      simp [qB]
    rw [h2]
    have hpow : 1 ≤ (k + 1) ^ Dq := Nat.one_le_pow _ _ (by omega)
    nlinarith
  -- 8. Prove `1 / qB(|z|) < invertSuccessProb (ampEval f p z) (ampInLen f p |z|) (B_inv z)`.
  have hB_inv : ∀ z : List Bool, max k_boost 8 ≤ z.length →
      (1 : ℝ) / ((qB.eval z.length : ℕ) : ℝ) <
        invertSuccessProb (ampEval f p z) (ampInLen f p z.length)
          (fun y => ProbComp.eval (B_inv z y)) := by
    intro z hz
    set k := z.length
    set m := ampInLen f p k
    have hm_ge8 : 8 ≤ m := by
      have hk8 : 8 ≤ k := le_trans (le_max_right _ _) hz
      have h1 : k ≤ ampBlocks f p k := by
        rw [ampBlocks_eq]
        have := hp (f.inputLen k)
        nlinarith
      have h2 : ampBlocks f p k ≤ m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have hprec : 8 * HashPair.hashCount m ≤ precision 3 m := precision_three_ge hm_ge8
    have hlen_img : ∀ img : BitString (ampOutLen f p k),
        (aiAmpEncImg f p k img).length = ampOutLen f p k := fun _ => List.length_ofFn
    have hB_len : ∀ y pre, pre ∈ (ProbComp.eval (B_inv z y)).support → pre.length = m := by
      intro y pre hpre
      simp only [B_inv, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff] at hpre
      rcases hpre with ⟨coin, _, hpre⟩
      cases coin
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hpre
        rcases hpre with ⟨idx, _, hpre⟩
        split_ifs at hpre
        · exact length_mem_support_wordInverter _ _ _ _ _ _ _ _ hpre
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpre
          rw [hpre, List.length_replicate]
      · simp only [↓reduceIte] at hpre
        exact length_mem_support_wordInverter _ _ _ _ _ _ _ _ hpre
    rw [invertSuccessProb_eq_inversionGame f p z (B_inv z) hB_len]
    -- Lower bound `B_inv` by either the fair branch or any valid `idx` in the boosted branch.
    let B_else (y : List Bool) : ProbComp (List Bool) := do
      let idx ← ProbComp.sampleDyadicIndex (aiPRGGridSize f p k)
      if idx < aiPRGGridSize f p k then W_boost z idx y else pure (List.replicate m false)
    have hsplit : Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] =
        (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] +
        (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => B_else y) m] := by
      have hcomm : ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => B_inv z y) m) =
          (PMF.uniformOfFintype Bool).bind fun coin =>
            if coin then ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => W_fair z y) m)
            else ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => B_else y) m) := by
        simp only [inversionGame, inversionExperiment, B_inv, B_else, ProbComp.eval_bind,
          ProbComp.eval_uniform, BitString.eval_sampleList, PMF.bind_bind]
        rw [PMF.bind_comm]
        apply congrArg (PMF.bind _)
        funext coin
        cases coin <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, ProbComp.eval_bind, PMF.bind_bind]
        rfl
      simp only [hcomm, PMF.bind_apply, PMF.uniformOfFintype_apply,
        Fintype.card_bool, tsum_bool, Bool.false_eq_true, ite_true, ite_false]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      ring
    have hfair_le :
        (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] ≤
          Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] := by
      linarith [ENNReal.toReal_nonneg (a := ProbComp.eval
        (inversionGame (ampEval f p z) (fun _ y => B_else y) m) true)]
    have hboost_le : ∀ idx : ℕ, idx < aiPRGGridSize f p k →
        (1 / 2 : ℝ) * (1 / (dyadicSize (aiPRGGridSize f p k) : ℝ)) *
          Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m] ≤
          Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] := by
      intro idx hidx
      have hcomm2 : ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => B_else y) m) =
          (PMF.uniformOfFintype (Fin (dyadicSize (aiPRGGridSize f p k)))).bind fun i =>
            if i.val < aiPRGGridSize f p k then
              ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => W_boost z i.val y) m)
            else ProbComp.eval (inversionGame (ampEval f p z)
              (fun _ _ => pure (List.replicate m false)) m) := by
        simp only [inversionGame, inversionExperiment, B_else, ProbComp.eval_bind,
          ProbComp.eval_sampleDyadicIndex, BitString.eval_sampleList,
          PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        apply congrArg (PMF.bind _)
        funext i
        by_cases hi : i.val < aiPRGGridSize f p k <;> simp only [hi, ite_true, ite_false]
      have hidx_lt : idx < dyadicSize (aiPRGGridSize f p k) :=
        lt_of_lt_of_le hidx (lt_dyadicSize _).le
      let i₀ : Fin (dyadicSize (aiPRGGridSize f p k)) := ⟨idx, hidx_lt⟩
      have hterm : (1 / (dyadicSize (aiPRGGridSize f p k) : ℝ)) *
          Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m] ≤
          Pr[inversionGame (ampEval f p z) (fun _ y => B_else y) m] := by
        have hrew : ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => B_else y) m) true =
            ∑' i : Fin (dyadicSize (aiPRGGridSize f p k)),
              (dyadicSize (aiPRGGridSize f p k) : ℝ≥0∞)⁻¹ *
                (if i.val < aiPRGGridSize f p k then
                  ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => W_boost z i.val y) m)
                else ProbComp.eval (inversionGame (ampEval f p z)
                  (fun _ _ => pure (List.replicate m false)) m)) true := by
          simp only [hcomm2, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
        have hle_e : ((dyadicSize (aiPRGGridSize f p k) : ℝ≥0∞)⁻¹ *
            ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m) true) ≤
            ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => B_else y) m) true := by
          rw [hrew]
          have h1 := le_tsum (f := fun i : Fin (dyadicSize (aiPRGGridSize f p k)) =>
            (dyadicSize (aiPRGGridSize f p k) : ℝ≥0∞)⁻¹ *
              (if i.val < aiPRGGridSize f p k then
                ProbComp.eval (inversionGame (ampEval f p z) (fun _ y => W_boost z i.val y) m)
              else ProbComp.eval (inversionGame (ampEval f p z)
                (fun _ _ => pure (List.replicate m false)) m)) true) i₀
          simpa only [i₀, hidx, ite_true] using h1
        have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_e
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hreal
        exact hreal
      have hfair0 : 0 ≤ Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] :=
        ENNReal.toReal_nonneg
      calc (1 / 2 : ℝ) * (1 / (dyadicSize (aiPRGGridSize f p k) : ℝ)) *
              Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m]
          = (1 / 2 : ℝ) * ((1 / (dyadicSize (aiPRGGridSize f p k) : ℝ)) *
              Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m]) := by ring
        _ ≤ (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => B_else y) m] :=
            mul_le_mul_of_nonneg_left hterm (by norm_num)
        _ ≤ (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] +
            (1 / 2 : ℝ) * Pr[inversionGame (ampEval f p z) (fun _ y => B_else y) m] := by
            linarith
        _ = Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] := hsplit.symm
    set gap_m : ℝ := 1 / (2 * ((m : ℝ) + 7))
    have hD_pos : (0 : ℝ) < dyadicSize (16 * HashPair.hashCount m) := by
      exact_mod_cast dyadicSize_pos _
    have hG_pos : (0 : ℝ) < dyadicSize (aiPRGGridSize f p k) := by
      exact_mod_cast dyadicSize_pos _
    have hG_ge1 : (1 : ℝ) ≤ dyadicSize (aiPRGGridSize f p k) := by
      exact_mod_cast dyadicSize_pos (aiPRGGridSize f p k)
    by_cases hH : PMF.conditionalEntropy (aiAmpJoint f p z) + gap_m ≤ 1
    · -- Case 1: `H_lbl + gap_m ≤ 1`, so `EntropyGrid.exists_valid` gives a valid `idx`.
      have htot : PMF.entropy ((aiAmpJoint f p z).map Prod.fst) +
          PMF.conditionalEntropy (aiAmpJoint f p z) ≤ (hashPairSrcBits f p k : ℝ) := by
        linarith [aiAmp_entropy_chain_rule f p z,
          PMF.conditionalEntropy_nonneg (aiAmpJointWithSeed f p z)]
      obtain ⟨idx, hvalid⟩ := EntropyGrid.exists_valid k (hashPairSrcBits f p k)
        (hashPairDensBound f p k) (PMF.entropy_nonneg _) (PMF.conditionalEntropy_nonneg _)
        htot (EntropyGrid.four_steps_le_owf_gap m) hH
      have hpred_false := hboost z (le_trans (le_max_left _ _) hz) idx hvalid
      have hpred_sum :
          Pr[predictionGame (HashPair.sample (ampEval f p z))
              (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m] +
          (ProbComp.eval (predictionGame (HashPair.sample (ampEval f p z))
              (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m)
              false).toReal = 1 := by
        have h1 := PMF.tsum_coe (ProbComp.eval (predictionGame (HashPair.sample (ampEval f p z))
            (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m))
        rw [tsum_fintype, Fintype.sum_bool] at h1
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h2
        exact h2
      have hpred_ge :
          1 - gap_m ≤
            2 * Pr[predictionGame (HashPair.sample (ampEval f p z))
                (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m] - 1 +
              PMF.conditionalEntropy (aiAmpJoint f p z) := by
        have hden : (aiLearnParams f p qD c_sl d_sl k idx).delta ≤
            PMF.conditionalEntropy (aiAmpJoint f p z) + gap_m := hvalid.density_le
        have htol_pos : (0 : ℝ) <
            (aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance := by
          exact_mod_cast (aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance_pos
        have hpos_tol : (0 : ℝ) <
            1 / (2 * ((aiLearnParams f p qD c_sl d_sl k idx).predictionInverseTolerance : ℝ)) := by
          positivity
        linarith
      have hword := HashPair.word_prediction_entropy_le (ampEval f p z) (aiAmpFinFun f p z)
        (aiAmpEncImg f p k) (aiAmpFinFun_encode f p z) hlen_img
        (fun m' obs => if m' = m then aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs
          else pure false)
        (fun q tape => if q.1 = m then eval_p ((z, idx), q.2) tape else false) c' d'
        (fun m' obs budget hle => by
          by_cases hm' : m' = m
          · subst hm'
            simp only [↓reduceIte]
            exact hreal_p ((z, idx), obs) budget
              ((hbudget z obs idx hvalid.index_lt).trans hle)
          · simp only [hm', ↓reduceIte, ProbComp.eval_pure]
            exact (PMF.map_const _ _).symm)
        3 hprec
      have hpred_eq_if :
          Pr[predictionGame (HashPair.sample (ampEval f p z))
              (fun m' obs => if m' = m then aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs
                else pure false) m] =
          Pr[predictionGame (HashPair.sample (ampEval f p z))
              (fun _ obs => aiBoostPredict f p qD c_sl d_sl eval_sl z idx obs) m] := by
        simp [predictionGame, predictionExperiment]
      have hm_eq : ampInLen f p z.length = m := rfl
      have hinv_eq_if :
          Pr[inversionGame (ampEval f p z)
              (HashPair.wordInverter (ampEval f p z)
                (fun q tape => if q.1 = m then eval_p ((z, idx), q.2) tape else false) c' d' 3) m] =
          Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m] := by
        have hpwc :
            HashPair.predictWithCoins
              (fun q tape => if q.1 = m then eval_p ((z, idx), q.2) tape else false) m =
            HashPair.predictWithCoins (fun q tape => eval_p ((z, idx), q.2) tape) m := by
          funext img index matrix digest coins query
          simp [HashPair.predictWithCoins]
        simp only [W_boost, hm_eq, inversionGame, inversionExperiment, HashPair.wordInverter, hpwc]
      rw [← aiAmpJoint_eq f p z] at hword
      simp only [hm_eq, hpred_eq_if, hinv_eq_if] at hword
      have hgap_def : 1 / (2 * ((m : ℝ) + 7)) = gap_m := rfl
      have hgap2 := two_div_hashCount_sub_gap m
      rw [hgap_def] at hgap2
      have hinv_boost : gap_m ≤ 128 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2 *
          Pr[inversionGame (ampEval f p z) (fun _ y => W_boost z idx y) m] := by
        linarith
      have hinv_ge :
          1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
              dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) ≤
            Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] := by
        have h1 := hboost_le idx hvalid.index_lt
        have h2 : 1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
            dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) =
            (1 / 2 : ℝ) * (1 / (dyadicSize (aiPRGGridSize f p k) : ℝ)) *
              (gap_m / (128 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2)) := by
          simp only [gap_m, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
          field_simp; ring
        rw [h2]
        refine le_trans ?_ h1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hden_pos : (0 : ℝ) < ((512 * dyadicSize (aiPRGGridSize f p k) *
          dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) := by
        push_cast; positivity
      have hlt : (1 : ℝ) / ((qB.eval k : ℕ) : ℝ) <
          1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
              dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) := by
        apply one_div_lt_one_div_of_lt hden_pos
        exact_mod_cast hqB_gt k
      exact hlt.trans_le hinv_ge
    · -- Case 2: `H_lbl + gap_m > 1`, so the fair-coin predictor already inverts!
      push Not at hH
      have hfair_pred : Pr[predictionGame (HashPair.sample (ampEval f p z))
          (fun _ _ => ProbComp.uniform Bool) m] = 1 / 2 :=
        fair_coin_predictionGame (HashPair.sample (ampEval f p z)) m
      have hword := HashPair.word_prediction_entropy_le (ampEval f p z) (aiAmpFinFun f p z)
        (aiAmpEncImg f p k) (aiAmpFinFun_encode f p z) hlen_img
        (fun _ _ => ProbComp.uniform Bool)
        (fun _ tape => tape.headD false) 1 0
        (fun _ _ _ hle => uniformList_map_headD (by simpa using hle))
        3 hprec
      have hm_eq : ampInLen f p z.length = m := rfl
      rw [← aiAmpJoint_eq f p z] at hword
      simp only [hm_eq, hfair_pred] at hword
      have hgap_def : 1 / (2 * ((m : ℝ) + 7)) = gap_m := rfl
      have hgap2 := two_div_hashCount_sub_gap m
      rw [hgap_def] at hgap2
      have hW_eq :
          Pr[inversionGame (ampEval f p z)
            (HashPair.wordInverter (ampEval f p z) (fun _ tape => tape.headD false) 1 0 3) m] =
          Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] := by
        simp only [W_fair, inversionGame, inversionExperiment]
        rfl
      rw [hW_eq] at hword
      have hinv_fair : gap_m ≤ 128 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2 *
          Pr[inversionGame (ampEval f p z) (fun _ y => W_fair z y) m] := by
        linarith
      have hinv_ge :
          1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
              dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) ≤
            Pr[inversionGame (ampEval f p z) (fun _ y => B_inv z y) m] := by
        have h2 : 1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
            dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) ≤
            (1 / 2 : ℝ) * (gap_m / (128 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2)) := by
          have h1 : (1 / 2 : ℝ) *
              (gap_m / (128 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2)) =
              1 / (512 * (dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2 * ((m : ℝ) + 7)) := by
            simp only [gap_m]; field_simp; ring
          rw [h1]
          apply one_div_le_one_div_of_le (by positivity)
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
          have hmul : 512 * 1 * ((dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2 *
              ((m : ℝ) + 7)) ≤
              512 * (dyadicSize (aiPRGGridSize f p k) : ℝ) *
                ((dyadicSize (16 * HashPair.hashCount m) : ℝ) ^ 2 * ((m : ℝ) + 7)) :=
            mul_le_mul_of_nonneg_right (by linarith [hG_ge1]) (by positivity)
          linarith
        refine h2.trans (le_trans ?_ hfair_le)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hden_pos : (0 : ℝ) < ((512 * dyadicSize (aiPRGGridSize f p k) *
          dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) := by
        push_cast; positivity
      have hlt : (1 : ℝ) / ((qB.eval k : ℕ) : ℝ) <
          1 / ((512 * dyadicSize (aiPRGGridSize f p k) *
              dyadicSize (16 * HashPair.hashCount m) ^ 2 * (m + 7) : ℕ) : ℝ) := by
        apply one_div_lt_one_div_of_lt hden_pos
        exact_mod_cast hqB_gt k
      exact hlt.trans_le hinv_ge
  obtain ⟨A, hA_ppt, hA_inv⟩ :=
    aiAmp_invert_to_base f p qB hp hqB_pos (fun q => B_inv q.1 q.2) hB_ppt (max k_boost 8) hB_inv
  exact ⟨fun z y => A (z, y), hA_ppt, hA_inv⟩

end Papers.lipics_itcs_2021_29
