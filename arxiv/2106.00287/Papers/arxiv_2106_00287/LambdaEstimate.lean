module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.ImplicitJunta

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized-Influence Proxy Estimation Algorithms (§4.4 Algorithm 2 & §5.1 Algorithm 4)

Formalizes the query-bounded random-restriction estimation algorithms for coordinate and subset
normalized-influence proxies in Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard Lean
axioms:

* **Algorithm 2 (`algLambdaEstimate`, `main-no-comments.tex:730-752`)** and **Lemma 4.12
  (`lemma_lambda_i_correctness`, `main-no-comments.tex:755-764`)**, together with perturbation
  stability `abs_lambdaCoord_sub_le`.
* **Algorithm 4 (`algLambdaEstimateSet`, `main-no-comments.tex:1042-1065`)** and **Lemma 5.2
  (`lemma_lambda_U_correctness`, `main-no-comments.tex:1067-1082`)**, together with perturbation
  stability `abs_lambdaSet_sub_le`.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section LambdaEstimation

local instance instNeZeroTwoPowLambda (d : ℕ) : NeZero (2 ^ d) := ⟨by positivity⟩
local instance instNeZeroMaxOnePowLambda (n d : ℕ) : NeZero ((max 1 n) ^ d) := ⟨by positivity⟩

/-! ### Algorithm 2 (`algLambdaEstimate`) and Lemma 4.12 (`lemma_lambda_i_correctness`) -/

/-- Stability of `lambdaCoord` under uniform perturbation of bounded functions: if `|h₁ x| ≤ 1`,
`|h₂ x| ≤ 1`, and `|h₁ x - h₂ x| ≤ η` everywhere, then
`|lambdaCoord k i h₁ - lambdaCoord k i h₂| ≤ 2 * (lambdaCoordHorizon k + 1) * η`. -/
public theorem abs_lambdaCoord_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (i : ι) {h₁ h₂ : (ι → Bool) → ℝ} {η : ℝ}
    (hb₁ : ∀ x, |h₁ x| ≤ 1) (hb₂ : ∀ x, |h₂ x| ≤ 1)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ η) :
    |lambdaCoord k i h₁ - lambdaCoord k i h₂| ≤
      2 * ((lambdaCoordHorizon k : ℝ) + 1) * η := by
  rw [lambdaCoord_eq_sum_fin, lambdaCoord_eq_sum_fin, ← sum_sub_distrib]
  calc |∑ d : Fin (lambdaCoordHorizon k + 1),
          (lambdaCoordTerm d.val i h₁ - lambdaCoordTerm d.val i h₂)|
      ≤ ∑ d : Fin (lambdaCoordHorizon k + 1),
          |lambdaCoordTerm d.val i h₁ - lambdaCoordTerm d.val i h₂| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin (lambdaCoordHorizon k + 1), (2 * η) :=
        sum_le_sum fun d _ ↦ abs_lambdaCoordTerm_sub_le d.val i hb₁ hb₂ hdiff
    _ = 2 * ((lambdaCoordHorizon k : ℝ) + 1) * η := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Finite sample record for one random-restriction outer trial of Algorithm 2. -/
abbrev ScaleCoordSample (k' mIn : ℕ) : Type :=
  (Fin k' → Bool) × (Fin k' → Bool) × (Fin k' → Fin mIn → (Fin k' → Bool) × Bool)

/-- Clamped squared empirical Fourier score in `[0, 1]` for coordinate `r` from a
`ScaleCoordSample`. -/
noncomputable def scaleCoordScore {k' mIn : ℕ} (r : Fin k')
    (ω : ScaleCoordSample k' mIn) : ℝ :=
  if ω.1 r then
    let est := (∑ j : Fin mIn,
      signVal (ω.2.2 r j).2 * chi ℝ ({r} : Finset (Fin k')) (ω.2.2 r j).1) / (mIn : ℝ)
    min 1 (est ^ 2)
  else 0

private theorem abs_scaleCoordScore_le_one {k' mIn : ℕ} (r : Fin k')
    (ω : ScaleCoordSample k' mIn) : |scaleCoordScore r ω| ≤ 1 := by
  dsimp [scaleCoordScore]
  split_ifs
  · rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left 1 _
  · norm_num

/-- Single random-restriction outer trial at scale `2^{-d}` for Algorithm 2 (`alg:lambda_estimate`,
`main-no-comments.tex:739-745`). -/
noncomputable def lambdaCoordScaleTrial {Query : Type*} {spec : Query → Type}
    {k' : ℕ} (A : (Fin k' → Bool) → ProbOracleComp spec Bool) (d mIn : ℕ) :
    ProbOracleComp spec (ScaleCoordSample k' mIn) :=
  sampleUniform ((Fin k' → Fin (2 ^ d)) × (Fin k' → Bool)) >>= fun jz ↦
    let jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < 1)
    let J := maskFinset jb
    let z := jz.2
    (fun samples ↦ (jb, z, samples)) <$>
      finMapM fun r : Fin k' ↦
        if jb r then
          replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x z)))
        else pure (fun _ ↦ (fun _ ↦ false, false))

/-- Worst-case number of `A`-evaluations made by `algLambdaEstimate`. -/
@[expose] public noncomputable def lambdaCoordEvalCount
    (k k' : ℕ) (ε δ : ℝ) : ℕ :=
  let H := lambdaCoordHorizon k
  let ε_d := ε / ((H : ℝ) + 1)
  let η := min (1 / 2) (ε_d / 12)
  let mIn := fourierSampleCount η (ε_d / 4)
  let mOut := fourierSampleCount (ε_d / 2) (δ / (max 1 (k' : ℝ) * ((H : ℝ) + 1)))
  (H + 1) * (mOut * (k' * mIn))

/-- Monotonicity of `lambdaCoordEvalCount` in the active coordinate count `k'`. -/
public theorem lambdaCoordEvalCount_mono_k' (k : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ε δ : ℝ} (_hε : 0 < ε) (hδ : 0 < δ) :
    lambdaCoordEvalCount k k₁ ε δ ≤ lambdaCoordEvalCount k k₂ ε δ := by
  rw [lambdaCoordEvalCount, lambdaCoordEvalCount]
  set H := lambdaCoordHorizon k
  set ε_d := ε / ((H : ℝ) + 1)
  have hmax_le : max 1 (k₁ : ℝ) ≤ max 1 (k₂ : ℝ) :=
    max_le_max le_rfl (Nat.cast_le.mpr hk)
  have hmOut_le :
      fourierSampleCount (ε_d / 2) (δ / (max 1 (k₁ : ℝ) * ((H : ℝ) + 1))) ≤
      fourierSampleCount (ε_d / 2) (δ / (max 1 (k₂ : ℝ) * ((H : ℝ) + 1))) :=
    fourierSampleCount_anti_delta (by positivity)
      (div_le_div_of_nonneg_left hδ.le (by positivity)
        (mul_le_mul_of_nonneg_right hmax_le (by positivity)))
  exact Nat.mul_le_mul_left (H + 1)
    (Nat.mul_le_mul hmOut_le (Nat.mul_le_mul_right _ hk))

/-- Algorithm 2 (`alg:lambda_estimate`, `main-no-comments.tex:730-752`): estimates
`(lambdaCoord k r h)_{r : Fin k'}` using `lambdaCoordEvalCount k k' ε δ` calls to `A`. -/
public noncomputable def algLambdaEstimate {Query : Type*} {spec : Query → Type}
    {k' : ℕ} (A : (Fin k' → Bool) → ProbOracleComp spec Bool)
    (k : ℕ) (ε δ : ℝ) : ProbOracleComp spec (Fin k' → ℝ) :=
  let H := lambdaCoordHorizon k
  let ε_d := ε / ((H : ℝ) + 1)
  let η := min (1 / 2) (ε_d / 12)
  let mIn := fourierSampleCount η (ε_d / 4)
  let mOut := fourierSampleCount (ε_d / 2) (δ / (max 1 (k' : ℝ) * ((H : ℝ) + 1)))
  (fun scaleRuns : Fin (H + 1) → Fin mOut → ScaleCoordSample k' mIn ↦
    fun r : Fin k' ↦
      ∑ d : Fin (H + 1), (∑ t : Fin mOut, scaleCoordScore r (scaleRuns d t)) / (mOut : ℝ)) <$>
    finMapM fun d : Fin (H + 1) ↦
      replicateFin mOut (lambdaCoordScaleTrial A d.val mIn)

/-- Standalone worst-case query bound for `algLambdaEstimate`. -/
public theorem isQueryBounded_algLambdaEstimate {Query : Type*} {spec : Query → Type}
    {k' : ℕ} {A : (Fin k' → Bool) → ProbOracleComp spec Bool} {qA : ℕ}
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) qA)
    (k : ℕ) (ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (algLambdaEstimate A k ε δ)
      (lambdaCoordEvalCount k k' ε δ * qA) := by
  set H := lambdaCoordHorizon k
  set ε_d := ε / ((H : ℝ) + 1)
  set η := min (1 / 2) (ε_d / 12)
  set mIn := fourierSampleCount η (ε_d / 4)
  set δ_pair := δ / (max 1 (k' : ℝ) * ((H : ℝ) + 1))
  set mOut := fourierSampleCount (ε_d / 2) δ_pair
  have htrial_q (d : ℕ) :
      ProbOracleComp.IsQueryBounded (lambdaCoordScaleTrial A d mIn) (k' * (mIn * qA)) := by
    rw [show k' * (mIn * qA) = 0 + k' * (mIn * qA) by ring]
    refine (isQueryBounded_sampleUniform _).bind fun jz ↦
      isQueryBounded_map _ (isQueryBounded_finMapM fun r ↦ ?_)
    split_ifs
    · exact isQueryBounded_replicateFin mIn (isQueryBounded_fourierBoundedTrial fun _ ↦ hA_q _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  dsimp [algLambdaEstimate, lambdaCoordEvalCount]
  rw [show (H + 1) * (mOut * (k' * mIn)) * qA =
    (H + 1) * (mOut * (k' * (mIn * qA))) by ring]
  exact isQueryBounded_map _
    (isQueryBounded_finMapM fun d ↦ isQueryBounded_replicateFin mOut (htrial_q d.val))

/-- Lemma 4.12 (`lemma:lambda-i-correctness`, `main-no-comments.tex:755-764`): given a `qA`-query
randomized algorithm `A` for bounded `h : (Fin k' → Bool) → ℝ`, `algLambdaEstimate A k ε δ` makes at
most `lambdaCoordEvalCount k k' ε δ * qA` queries (`poly(k, k', 1/ε, log(1/δ)) * qA`) and with
probability at least `1 - δ` estimates `lambdaCoord k r h` within `±ε` simultaneously for all
`r : Fin k'`. -/
public theorem lemma_lambda_i_correctness {Query : Type*} {spec : Query → Type}
    {ora : (e : Query) → PMF (spec e)} {k' : ℕ}
    {h : (Fin k' → Bool) → ℝ}
    {A : (Fin k' → Bool) → ProbOracleComp spec Bool} {qA : ℕ}
    (hAlg : IsRandomizedBoundedAlg ora h A)
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) qA)
    (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ProbOracleComp.IsQueryBounded (algLambdaEstimate A k ε δ)
        (lambdaCoordEvalCount k k' ε δ * qA) ∧
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
          (algLambdaEstimate A k ε δ)).toOuterMeasure
        {lamEst | ¬∀ r : Fin k', |lamEst r - lambdaCoord k r h| ≤ ε}).toReal ≤ δ := by
  set H := lambdaCoordHorizon k
  set ε_d := ε / ((H : ℝ) + 1)
  have hε_d : 0 < ε_d := by positivity
  set η := min (1 / 2) (ε_d / 12)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h3η : 3 * η ≤ ε_d / 4 := by
    have : η ≤ ε_d / 12 := min_le_right _ _
    linarith
  set mIn := fourierSampleCount η (ε_d / 4)
  set δ_pair := δ / (max 1 (k' : ℝ) * ((H : ℝ) + 1))
  have hδ_pair : 0 < δ_pair := by positivity
  set mOut := fourierSampleCount (ε_d / 2) δ_pair
  refine ⟨isQueryBounded_algLambdaEstimate hA_q k ε δ, ?_⟩
  by_cases hk'0 : k' = 0
  · subst hk'0
    have hempty : {lamEst : Fin 0 → ℝ | ¬∀ r : Fin 0, |lamEst r - lambdaCoord k r h| ≤ ε} = ∅ := by
      ext lamEst; simp
    rw [hempty]
    simp [hδ.le]
  · have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk'0
    have hmax_k' : max 1 (k' : ℝ) = k' :=
      max_eq_right ((Nat.one_le_cast (α := ℝ)).mpr hk'1)
    set Handler := OracleComp.sumHandler ProbComp.unifOracle ora
    let pTrial (d : ℕ) : PMF (ScaleCoordSample k' mIn) :=
      OracleComp.evalWith Handler (lambdaCoordScaleTrial A d mIn)
    have hbias (d : ℕ) (r : Fin k') :
        |(∑ ω : ScaleCoordSample k' mIn, (pTrial d ω).toReal * scaleCoordScore r ω) -
          lambdaCoordTerm d r h| ≤ ε_d / 2 := by
      have hpTrial_eq : pTrial d =
          (PMF.uniformOfFintype ((Fin k' → Fin (2 ^ d)) × (Fin k' → Bool))).bind fun jz ↦
            let jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < 1)
            let J := maskFinset jb
            (OracleComp.evalWith Handler
              (finMapM fun r' : Fin k' ↦
                if jb r' then
                  replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2)))
                else pure (fun _ ↦ (fun _ ↦ false, false)))).map
              (fun samples ↦ (jb, jz.2, samples)) := by
        simp [pTrial, lambdaCoordScaleTrial, Handler]
      rw [hpTrial_eq, Cslib.Probability.PMF.sum_bind_mul,
        Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
      have hlam_term : lambdaCoordTerm d r h =
          𝔼 jz : (Fin k' → Fin (2 ^ d)) × (Fin k' → Bool),
            fourierCoeff (restrictCompl
              (maskFinset fun r' : Fin k' ↦ decide ((jz.1 r' : ℕ) < 1)) jz.2 h) {r} ^ 2 := by
        have hprod_exp : (𝔼 jz : (Fin k' → Fin (2 ^ d)) × (Fin k' → Bool),
            fourierCoeff (restrictCompl
              (maskFinset fun r' : Fin k' ↦ decide ((jz.1 r' : ℕ) < 1)) jz.2 h) {r} ^ 2) =
            𝔼 j : Fin k' → Fin (2 ^ d), 𝔼 z : Fin k' → Bool,
              fourierCoeff (restrictCompl
                (maskFinset fun r' : Fin k' ↦ decide ((j r' : ℕ) < 1)) z h) {r} ^ 2 := by
          simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
            Fintype.sum_prod_type, sum_div]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        rw [hprod_exp]
        have hbern := expect_fin_lt_eq_bernoulliAverage (ι := Fin k') (q := 2 ^ d) (a := 1)
          (by positivity) Nat.one_le_two_pow
          (fun J ↦ 𝔼 z : Fin k' → Bool, fourierCoeff (restrictCompl (maskFinset J) z h) {r} ^ 2)
        simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hbern
        rw [hbern, ← one_div_pow]
        rfl
      rw [hlam_term, ← expect_sub_distrib]
      refine (abs_expect_le _ _).trans
        ((expect_le_expect (g := fun _ ↦ ε_d / 2) fun jz _ ↦ ?_).trans
          (expect_const univ_nonempty (ε_d / 2)).le)
      set jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < 1)
      set J := maskFinset jb
      set fc := fourierCoeff (restrictCompl J jz.2 h) {r}
      let Ps (r' : Fin k') : ProbOracleComp spec (Fin mIn → (Fin k' → Bool) × Bool) :=
        if jb r' then
          replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2)))
        else pure (fun _ ↦ (fun _ ↦ false, false))
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hscore_proj (samples : Fin k' → Fin mIn → (Fin k' → Bool) × Bool) :
          scaleCoordScore r (jb, jz.2, samples) =
            if jb r then
              min 1 (((∑ j : Fin mIn,
                signVal (samples r j).2 * chi ℝ ({r} : Finset (Fin k')) (samples r j).1) /
                (mIn : ℝ)) ^ 2)
            else 0 := rfl
      simp_rw [hscore_proj]
      have hmarg_sum :
          (∑ samples : Fin k' → Fin mIn → (Fin k' → Bool) × Bool,
            ((OracleComp.evalWith Handler (finMapM Ps)) samples).toReal *
              (if jb r then
                min 1 (((∑ j : Fin mIn,
                  signVal (samples r j).2 * chi ℝ ({r} : Finset (Fin k')) (samples r j).1) /
                  (mIn : ℝ)) ^ 2)
              else 0)) =
          ∑ sr : Fin mIn → (Fin k' → Bool) × Bool,
            ((OracleComp.evalWith Handler (Ps r)) sr).toReal *
              (if jb r then
                min 1 (((∑ j : Fin mIn,
                  signVal (sr j).2 * chi ℝ ({r} : Finset (Fin k')) (sr j).1) /
                  (mIn : ℝ)) ^ 2)
              else 0) := by
        rw [← finMapM_map_eval Handler Ps r, Cslib.Probability.PMF.sum_map_mul]
      rw [hmarg_sum]
      by_cases hjbr : jb r = true
      · simp only [Ps, hjbr, ↓reduceIte]
        have hsub_alg : IsRandomizedBoundedAlg ora (restrictCompl J jz.2 h)
            (fun x ↦ A (J.piecewise x jz.2)) :=
          ⟨fun x ↦ hAlg.abs_le_one _, fun x ↦ hAlg.expect_eq _⟩
        have hest_sp := claim_estimate_fourier_bounded hsub_alg (fun x ↦ hA_q _) {r}
          hη (by positivity : 0 < ε_d / 4) le_rfl
        set pRep := OracleComp.evalWith Handler
          (replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2))))
        let estFn (sr : Fin mIn → (Fin k' → Bool) × Bool) : ℝ :=
          (∑ j : Fin mIn, signVal (sr j).2 * chi ℝ ({r} : Finset (Fin k')) (sr j).1) / (mIn : ℝ)
        have hfc_abs : |fc| ≤ 1 := by
          refine (abs_expect_le _ _).trans
            ((expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
              (expect_const univ_nonempty 1).le)
          rw [abs_mul, chi, Finset.abs_prod]
          simpa [abs_signVal] using abs_restrictCompl_le hAlg.abs_le_one J jz.2 x
        have hfc_sq_le1 : fc ^ 2 ≤ 1 := by
          have : |fc| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfc_abs 2
          rwa [sq_abs, one_pow] at this
        have htail_rep :
            (pRep.toOuterMeasure {sr | η ≤ |estFn sr - fc|}).toReal ≤ ε_d / 4 := by
          have hev_est : OracleComp.evalWith Handler
              (estimateFourierBounded (fun x ↦ A (J.piecewise x jz.2)) {r} mIn) =
              pRep.map estFn :=
            evalWith_estimateFourierBounded Handler (fun x ↦ A (J.piecewise x jz.2)) {r} mIn
          have h2 := hest_sp.2
          rwa [hev_est, PMF.toOuterMeasure_map_apply] at h2
        rw [show fc ^ 2 = ∑ sr, (pRep sr).toReal * fc ^ 2 by
          rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul], ← sum_sub_distrib]
        calc |∑ sr, ((pRep sr).toReal * min 1 (estFn sr ^ 2) - (pRep sr).toReal * fc ^ 2)|
            ≤ ∑ sr, |(pRep sr).toReal * (min 1 (estFn sr ^ 2) - fc ^ 2)| := by
              simp_rw [← mul_sub]; exact abs_sum_le_sum_abs _ _
          _ ≤ ∑ sr, (pRep sr).toReal *
                (3 * η + if sr ∈ {sr | η ≤ |estFn sr - fc|} then 1 else 0) := by
              refine sum_le_sum fun sr _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              by_cases hbad_e : η ≤ |estFn sr - fc|
              · have hmem : sr ∈ {sr | η ≤ |estFn sr - fc|} := hbad_e
                rw [ite_eq_left hmem]
                have hm0 : 0 ≤ min 1 (estFn sr ^ 2) := le_min zero_le_one (sq_nonneg _)
                have hm1 : min 1 (estFn sr ^ 2) ≤ 1 := min_le_left 1 _
                have hfc0 : 0 ≤ fc ^ 2 := sq_nonneg _
                have habs1 : |min 1 (estFn sr ^ 2) - fc ^ 2| ≤ 1 :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                linarith
              · have hnot : sr ∉ {sr | η ≤ |estFn sr - fc|} := hbad_e
                rw [ite_eq_right hnot, add_zero]
                have hlt_e : |estFn sr - fc| < η := not_le.mp hbad_e
                have hproj_le : |min 1 (estFn sr ^ 2) - fc ^ 2| ≤ |estFn sr ^ 2 - fc ^ 2| := by
                  rcases le_total (estFn sr ^ 2) 1 with hle1 | hge1
                  · rw [min_eq_right hle1]
                  · rw [min_eq_left hge1, abs_of_nonneg (by linarith),
                      abs_of_nonneg (by linarith)]
                    linarith
                have hest_abs : |estFn sr| ≤ 1 + η := by
                  have := abs_sub_abs_le_abs_sub (estFn sr) fc
                  linarith
                have hsq_diff : |estFn sr ^ 2 - fc ^ 2| ≤ 3 * η := by
                  calc |estFn sr ^ 2 - fc ^ 2|
                      = |estFn sr - fc| * |estFn sr + fc| := by rw [← abs_mul]; ring_nf
                    _ ≤ η * (|estFn sr| + |fc|) :=
                        mul_le_mul hlt_e.le (abs_add_le _ _) (abs_nonneg _) hη.le
                    _ ≤ η * 3 := mul_le_mul_of_nonneg_left (by linarith) hη.le
                    _ = 3 * η := by ring
                exact hproj_le.trans hsq_diff
          _ = 3 * η + (pRep.toOuterMeasure {sr | η ≤ |estFn sr - fc|}).toReal := by
              simp only [mul_add, sum_add_distrib, ← sum_mul,
                Cslib.Probability.PMF.sum_toReal, one_mul,
                ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          _ ≤ 3 * η + ε_d / 4 := by linarith
          _ ≤ ε_d / 2 := by linarith
      · have hr_notJ : r ∉ J := by simp [J, hjbr]
        have hfc0 : fc = 0 := by
          have hdep : DependsOn (restrictCompl J jz.2 h)
              ((univ.erase r : Finset (Fin k')) : Set (Fin k')) :=
            (dependsOn_restrictCompl J jz.2 h).mono fun j hj ↦ by
              have hjJ : j ∈ J := mem_coe.mp hj
              exact mem_coe.mpr (mem_erase.mpr ⟨fun heq ↦ hr_notJ (heq ▸ hjJ), mem_univ j⟩)
          exact fourierCoeff_eq_zero_of_dependsOn hdep (by simp)
        simp only [hjbr, Bool.false_eq_true, ↓reduceIte, mul_zero, sum_const_zero, hfc0,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, abs_zero]
        positivity
    let GoodScale (d : Fin (H + 1)) : Set (Fin mOut → ScaleCoordSample k' mIn) :=
      {ω | ∀ r : Fin k',
        |(∑ t : Fin mOut, scaleCoordScore r (ω t)) / (mOut : ℝ) - lambdaCoordTerm d.val r h| ≤ ε_d}
    have hGoodScale (d : Fin (H + 1)) :
        ((OracleComp.evalWith Handler
          (replicateFin mOut (lambdaCoordScaleTrial A d.val mIn))).toOuterMeasure
          (GoodScale d)ᶜ).toReal ≤ (k' : ℝ) * δ_pair := by
      rw [evalWith_replicateFin]
      set pPi := Cslib.Probability.PMF.pi fun _ : Fin mOut ↦ pTrial d.val
      have hsingle (r : Fin k') :
          (pPi.toOuterMeasure
            {ω | ε_d / 2 ≤ |(∑ t : Fin mOut, scaleCoordScore r (ω t)) / (mOut : ℝ) -
              ∑ v, (pTrial d.val v).toReal * scaleCoordScore r v|}).toReal ≤ δ_pair := by
        have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
          (m := mOut) (pTrial d.val) (scaleCoordScore r) (abs_scaleCoordScore_le_one r)
          (by positivity : 0 ≤ ε_d / 2)
        have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
        rw [ENNReal.toReal_ofReal (by positivity)] at htoR
        exact htoR.trans (two_mul_exp_neg_le_of_fourierSampleCount
          (by positivity : 0 < ε_d / 2) hδ_pair le_rfl)
      have hcov : (GoodScale d)ᶜ ⊆ ⋃ r ∈ (univ : Finset (Fin k')),
          {ω : Fin mOut → ScaleCoordSample k' mIn |
            ε_d / 2 ≤ |(∑ t : Fin mOut, scaleCoordScore r (ω t)) / (mOut : ℝ) -
              ∑ v, (pTrial d.val v).toReal * scaleCoordScore r v|} := by
        intro ω hω
        simp only [GoodScale, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨r, hr_gt⟩ := hω
        refine Set.mem_biUnion (mem_univ r) ?_
        simp only [Set.mem_ofPred_eq]
        have hb := hbias d.val r
        have htri := abs_add_le
          ((∑ t : Fin mOut, scaleCoordScore r (ω t)) / (mOut : ℝ) -
            ∑ v, (pTrial d.val v).toReal * scaleCoordScore r v)
          ((∑ v, (pTrial d.val v).toReal * scaleCoordScore r v) - lambdaCoordTerm d.val r h)
        rw [sub_add_sub_cancel] at htri
        linarith
      have hbu := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hcov).trans
        (MeasureTheory.measure_biUnion_finset_le univ _)
      have htoR := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun r _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hbu
      rw [ENNReal.toReal_sum fun r _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at htoR
      calc (pPi.toOuterMeasure (GoodScale d)ᶜ).toReal
          ≤ ∑ r : Fin k', (pPi.toOuterMeasure _).toReal := htoR
        _ ≤ ∑ _r : Fin k', δ_pair := sum_le_sum fun r _ ↦ hsingle r
        _ = (k' : ℝ) * δ_pair := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [algLambdaEstimate]
    rw [OracleComp.evalWith_map, PMF.toOuterMeasure_map_apply]
    have hall := toOuterMeasure_finMapM_compl_le Handler
      (fun d : Fin (H + 1) ↦ replicateFin mOut (lambdaCoordScaleTrial A d.val mIn))
      GoodScale (by positivity) hGoodScale
    refine le_trans ?_ (hall.trans ?_)
    · refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun scaleRuns hbad hgood ↦ hbad ?_)
      intro r
      have hlam_eq : lambdaCoord k r h =
          ∑ d : Fin (H + 1), lambdaCoordTerm d.val r h :=
        lambdaCoord_eq_sum_fin k r h
      rw [hlam_eq, ← sum_sub_distrib]
      calc |∑ d : Fin (H + 1),
              ((∑ t : Fin mOut, scaleCoordScore r (scaleRuns d t)) / (mOut : ℝ) -
                lambdaCoordTerm d.val r h)|
          ≤ ∑ d : Fin (H + 1),
              |(∑ t : Fin mOut, scaleCoordScore r (scaleRuns d t)) / (mOut : ℝ) -
                lambdaCoordTerm d.val r h| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : Fin (H + 1), ε_d := sum_le_sum fun d _ ↦ hgood d r
        _ = ε := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            dsimp [ε_d]
            exact mul_div_cancel₀ ε (by positivity)
    · rw [Nat.cast_add, Nat.cast_one]
      dsimp [δ_pair]
      rw [hmax_k']
      have hne : (k' : ℝ) * ((H : ℝ) + 1) ≠ 0 := by positivity
      exact le_of_eq (by field_simp)

/-! ### Algorithm 4 (`algLambdaEstimateSet`) and Lemma 5.2 (`lemma_lambda_U_correctness`) -/

/-- Stability of `lambdaSet` under uniform perturbation of bounded functions (`1 ≤ #U`). -/
public theorem abs_lambdaSet_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {U : Finset ι} (hU : U.Nonempty) {h₁ h₂ : (ι → Bool) → ℝ} {η : ℝ}
    (hb₁ : ∀ x, |h₁ x| ≤ 1) (hb₂ : ∀ x, |h₂ x| ≤ 1)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ η) :
    |lambdaSet k U h₁ - lambdaSet k U h₂| ≤
      2 * ((lambdaSetHorizon k U : ℝ) + 1) * η := by
  rw [lambdaSet_eq_sum_fin rfl, lambdaSet_eq_sum_fin rfl, ← sum_sub_distrib]
  calc |∑ d : Fin (lambdaSetHorizon k U + 1),
          (lambdaSetTerm d.val U h₁ - lambdaSetTerm d.val U h₂)|
      ≤ ∑ d : Fin (lambdaSetHorizon k U + 1),
          |lambdaSetTerm d.val U h₁ - lambdaSetTerm d.val U h₂| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin (lambdaSetHorizon k U + 1), (2 * η) :=
        sum_le_sum fun d _ ↦ abs_lambdaSetTerm_sub_le d.val hU hb₁ hb₂ hdiff
    _ = 2 * ((lambdaSetHorizon k U : ℝ) + 1) * η := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Canonical duplicate-free list of all `κ`-element subsets of `Fin k'`. -/
noncomputable def kappaSubsetsList (k' κ : ℕ) : List (Finset (Fin k')) :=
  ((univ : Finset (Fin k')).powersetCard κ).toList

private theorem length_kappaSubsetsList (k' κ : ℕ) :
    (kappaSubsetsList k' κ).length = k'.choose κ := by
  simp [kappaSubsetsList, Finset.length_toList, card_powersetCard]

/-- Finite sample record for one random-restriction outer trial of Algorithm 4. -/
abbrev ScaleSetSample (k' κ mIn : ℕ) : Type :=
  (Fin k' → Bool) × (Fin k' → Bool) ×
    (Fin (kappaSubsetsList k' κ).length → Fin mIn → (Fin k' → Bool) × Bool)

/-- Clamped squared empirical Fourier score in `[0, 1]` for the `idx`-th `κ`-subset. -/
noncomputable def scaleSetScore {k' κ mIn : ℕ}
    (idx : Fin (kappaSubsetsList k' κ).length)
    (ω : ScaleSetSample k' κ mIn) : ℝ :=
  let U := (kappaSubsetsList k' κ).get idx
  if U ⊆ maskFinset ω.1 then
    let est := (∑ j : Fin mIn,
      signVal (ω.2.2 idx j).2 * chi ℝ U (ω.2.2 idx j).1) / (mIn : ℝ)
    min 1 (est ^ 2)
  else 0

private theorem abs_scaleSetScore_le_one {k' κ mIn : ℕ}
    (idx : Fin (kappaSubsetsList k' κ).length)
    (ω : ScaleSetSample k' κ mIn) : |scaleSetScore idx ω| ≤ 1 := by
  dsimp [scaleSetScore]
  split_ifs
  · rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left 1 _
  · norm_num

/-- Single random-restriction outer trial at scale `(1 - 1/(2κ))^d` for Algorithm 4
(`alg:lambda_estimate_set`, `main-no-comments.tex:1052-1058`). -/
noncomputable def lambdaSetScaleTrial {Query : Type*} {spec : Query → Type}
    {k' : ℕ} (A : (Fin k' → Bool) → ProbOracleComp spec Bool) (κ d mIn : ℕ) :
    ProbOracleComp spec (ScaleSetSample k' κ mIn) :=
  sampleUniform ((Fin k' → Fin ((max 1 (2 * κ)) ^ d)) × (Fin k' → Bool)) >>= fun jz ↦
    let jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < (2 * κ - 1) ^ d)
    let J := maskFinset jb
    let z := jz.2
    (fun samples ↦ (jb, z, samples)) <$>
      finMapM fun idx : Fin (kappaSubsetsList k' κ).length ↦
        if (kappaSubsetsList k' κ).get idx ⊆ J then
          replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x z)))
        else pure (fun _ ↦ (fun _ ↦ false, false))

/-- Worst-case number of `A`-evaluations made by `algLambdaEstimateSet`. -/
@[expose] public noncomputable def lambdaSetEvalCount
    (k k' κ : ℕ) (ε δ : ℝ) : ℕ :=
  let H := 2 * κ * Nat.clog 2 (10 * k)
  let N_sub := k'.choose κ
  let ε_d := ε / ((H : ℝ) + 1)
  let η := min (1 / 2) (ε_d / 12)
  let mIn := fourierSampleCount η (ε_d / 4)
  let mOut := fourierSampleCount (ε_d / 2) (δ / (max 1 (N_sub : ℝ) * ((H : ℝ) + 1)))
  (H + 1) * (mOut * (N_sub * mIn))

/-- Algorithm 4 (`alg:lambda_estimate_set`, `main-no-comments.tex:1042-1065`): estimates
`lambdaSet k U h` simultaneously for all `U ⊆ Fin k'` of size `#U = κ` using
`lambdaSetEvalCount k k' κ ε δ` calls to `A`. -/
public noncomputable def algLambdaEstimateSet {Query : Type*} {spec : Query → Type}
    {k' : ℕ} (A : (Fin k' → Bool) → ProbOracleComp spec Bool)
    (k κ : ℕ) (ε δ : ℝ) : ProbOracleComp spec (Finset (Fin k') → ℝ) :=
  let H := 2 * κ * Nat.clog 2 (10 * k)
  let N_sub := k'.choose κ
  let ε_d := ε / ((H : ℝ) + 1)
  let η := min (1 / 2) (ε_d / 12)
  let mIn := fourierSampleCount η (ε_d / 4)
  let mOut := fourierSampleCount (ε_d / 2) (δ / (max 1 (N_sub : ℝ) * ((H : ℝ) + 1)))
  (fun scaleRuns : Fin (H + 1) → Fin mOut → ScaleSetSample k' κ mIn ↦
    fun U : Finset (Fin k') ↦
      ∑ idx : Fin (kappaSubsetsList k' κ).length,
        if (kappaSubsetsList k' κ).get idx = U then
          ∑ d : Fin (H + 1),
            (∑ t : Fin mOut, scaleSetScore idx (scaleRuns d t)) / (mOut : ℝ)
        else 0) <$>
    finMapM fun d : Fin (H + 1) ↦
      replicateFin mOut (lambdaSetScaleTrial A κ d.val mIn)

/-- Standalone worst-case query bound for `algLambdaEstimateSet`. -/
public theorem isQueryBounded_algLambdaEstimateSet {Query : Type*} {spec : Query → Type}
    {k' : ℕ} {A : (Fin k' → Bool) → ProbOracleComp spec Bool} {qA : ℕ}
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) qA)
    (k κ : ℕ) (ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (algLambdaEstimateSet A k κ ε δ)
      (lambdaSetEvalCount k k' κ ε δ * qA) := by
  set H := 2 * κ * Nat.clog 2 (10 * k)
  set N_sub := k'.choose κ
  set ε_d := ε / ((H : ℝ) + 1)
  set η := min (1 / 2) (ε_d / 12)
  set mIn := fourierSampleCount η (ε_d / 4)
  set δ_pair := δ / (max 1 (N_sub : ℝ) * ((H : ℝ) + 1))
  set mOut := fourierSampleCount (ε_d / 2) δ_pair
  have hlen : (kappaSubsetsList k' κ).length = N_sub := length_kappaSubsetsList k' κ
  have htrial_q (d : ℕ) :
      ProbOracleComp.IsQueryBounded (lambdaSetScaleTrial A κ d mIn) (N_sub * (mIn * qA)) := by
    rw [show N_sub * (mIn * qA) = 0 + (kappaSubsetsList k' κ).length * (mIn * qA) by
      rw [hlen]; ring]
    refine (isQueryBounded_sampleUniform _).bind fun jz ↦
      isQueryBounded_map _ (isQueryBounded_finMapM fun idx ↦ ?_)
    split_ifs
    · exact isQueryBounded_replicateFin mIn (isQueryBounded_fourierBoundedTrial fun _ ↦ hA_q _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  dsimp [algLambdaEstimateSet, lambdaSetEvalCount]
  rw [show (H + 1) * (mOut * (N_sub * mIn)) * qA =
    (H + 1) * (mOut * (N_sub * (mIn * qA))) by ring]
  exact isQueryBounded_map _
    (isQueryBounded_finMapM fun d ↦ isQueryBounded_replicateFin mOut (htrial_q d.val))

/-- Lemma 5.2 (`lemma:lambda-U-correctness`, `main-no-comments.tex:1067-1082`): given a `qA`-query
randomized algorithm `A` for bounded `h : (Fin k' → Bool) → ℝ` and `1 ≤ κ`,
`algLambdaEstimateSet A k κ ε δ` makes at most `lambdaSetEvalCount k k' κ ε δ * qA` queries and
with probability at least `1 - δ` estimates `lambdaSet k U h` within `±ε` simultaneously for all
subsets `U : Finset (Fin k')` of size `#U = κ`. -/
public theorem lemma_lambda_U_correctness {Query : Type*} {spec : Query → Type}
    {ora : (e : Query) → PMF (spec e)} {k' : ℕ}
    {h : (Fin k' → Bool) → ℝ}
    {A : (Fin k' → Bool) → ProbOracleComp spec Bool} {qA : ℕ}
    (hAlg : IsRandomizedBoundedAlg ora h A)
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) qA)
    (k : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ProbOracleComp.IsQueryBounded (algLambdaEstimateSet A k κ ε δ)
        (lambdaSetEvalCount k k' κ ε δ * qA) ∧
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
          (algLambdaEstimateSet A k κ ε δ)).toOuterMeasure
        {lamEst | ¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U h| ≤ ε}).toReal ≤
          δ := by
  set H := 2 * κ * Nat.clog 2 (10 * k)
  set N_sub := k'.choose κ
  set ε_d := ε / ((H : ℝ) + 1)
  have hε_d : 0 < ε_d := by positivity
  set η := min (1 / 2) (ε_d / 12)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h3η : 3 * η ≤ ε_d / 4 := by
    have : η ≤ ε_d / 12 := min_le_right _ _
    linarith
  set mIn := fourierSampleCount η (ε_d / 4)
  set δ_pair := δ / (max 1 (N_sub : ℝ) * ((H : ℝ) + 1))
  have hδ_pair : 0 < δ_pair := by positivity
  set mOut := fourierSampleCount (ε_d / 2) δ_pair
  have hlen : (kappaSubsetsList k' κ).length = N_sub := length_kappaSubsetsList k' κ
  refine ⟨isQueryBounded_algLambdaEstimateSet hA_q k κ ε δ, ?_⟩
  by_cases hN0 : N_sub = 0
  · have hgt : k' < κ := Nat.choose_eq_zero_iff.mp hN0
    have hempty : {lamEst : Finset (Fin k') → ℝ |
        ¬∀ U : Finset (Fin k'), #U = κ → |lamEst U - lambdaSet k U h| ≤ ε} = ∅ := by
      ext lamEst
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro U hU
      have hle : #U ≤ k' := by simpa using card_le_univ U
      omega
    rw [hempty]
    simp [hδ.le]
  · have hN1 : 1 ≤ N_sub := Nat.pos_of_ne_zero hN0
    have hmax_N : max 1 (N_sub : ℝ) = N_sub :=
      max_eq_right ((Nat.one_le_cast (α := ℝ)).mpr hN1)
    have hmax_2κ : max 1 (2 * κ) = 2 * κ := max_eq_right (by omega)
    set Handler := OracleComp.sumHandler ProbComp.unifOracle ora
    let pTrial (d : ℕ) : PMF (ScaleSetSample k' κ mIn) :=
      OracleComp.evalWith Handler (lambdaSetScaleTrial A κ d mIn)
    have hcard_idx (idx : Fin (kappaSubsetsList k' κ).length) :
        #((kappaSubsetsList k' κ).get idx) = κ := by
      have hmem : (kappaSubsetsList k' κ).get idx ∈ (univ : Finset (Fin k')).powersetCard κ :=
        Finset.mem_toList.mp (List.get_mem _ idx)
      exact (mem_powersetCard.mp hmem).2
    have hbias (d : ℕ) (idx : Fin (kappaSubsetsList k' κ).length) :
        |(∑ ω : ScaleSetSample k' κ mIn, (pTrial d ω).toReal * scaleSetScore idx ω) -
          lambdaSetTerm d ((kappaSubsetsList k' κ).get idx) h| ≤ ε_d / 2 := by
      set U := (kappaSubsetsList k' κ).get idx
      have hU_card : #U = κ := hcard_idx idx
      have hpTrial_eq : pTrial d =
          (PMF.uniformOfFintype ((Fin k' → Fin ((max 1 (2 * κ)) ^ d)) × (Fin k' → Bool))).bind
            fun jz ↦
              let jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < (2 * κ - 1) ^ d)
              let J := maskFinset jb
              (OracleComp.evalWith Handler
                (finMapM fun idx' : Fin (kappaSubsetsList k' κ).length ↦
                  if (kappaSubsetsList k' κ).get idx' ⊆ J then
                    replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2)))
                  else pure (fun _ ↦ (fun _ ↦ false, false)))).map
                (fun samples ↦ (jb, jz.2, samples)) := by
        simp [pTrial, lambdaSetScaleTrial, Handler]
      rw [hpTrial_eq, Cslib.Probability.PMF.sum_bind_mul,
        Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
      have hlam_term : lambdaSetTerm d U h =
          𝔼 jz : (Fin k' → Fin ((max 1 (2 * κ)) ^ d)) × (Fin k' → Bool),
            fourierCoeff (restrictCompl
              (maskFinset fun r' : Fin k' ↦ decide ((jz.1 r' : ℕ) < (2 * κ - 1) ^ d))
              jz.2 h) U ^ 2 := by
        have hprod_exp : (𝔼 jz : (Fin k' → Fin ((max 1 (2 * κ)) ^ d)) × (Fin k' → Bool),
            fourierCoeff (restrictCompl
              (maskFinset fun r' : Fin k' ↦ decide ((jz.1 r' : ℕ) < (2 * κ - 1) ^ d))
              jz.2 h) U ^ 2) =
            𝔼 j : Fin k' → Fin ((max 1 (2 * κ)) ^ d), 𝔼 z : Fin k' → Bool,
              fourierCoeff (restrictCompl
                (maskFinset fun r' : Fin k' ↦ decide ((j r' : ℕ) < (2 * κ - 1) ^ d))
                z h) U ^ 2 := by
          simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
            Fintype.sum_prod_type, sum_div]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        rw [hprod_exp]
        have hle_pow : (2 * κ - 1) ^ d ≤ (max 1 (2 * κ)) ^ d := by
          rw [hmax_2κ]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) d
        have hbern := expect_fin_lt_eq_bernoulliAverage (ι := Fin k')
          (q := (max 1 (2 * κ)) ^ d) (a := (2 * κ - 1) ^ d)
          (by positivity) hle_pow
          (fun J ↦ 𝔼 z : Fin k' → Bool, fourierCoeff (restrictCompl (maskFinset J) z h) U ^ 2)
        have hrate_eq : ((((2 * κ - 1) ^ d : ℕ) : ℝ) / (((max 1 (2 * κ)) ^ d : ℕ) : ℝ)) =
            lambdaSetRate U ^ d := by
          rw [hmax_2κ, Nat.cast_pow, Nat.cast_pow, ← div_pow, lambdaSetRate_of_card_eq hκ hU_card]
        rw [hbern, hrate_eq]
        rfl
      rw [hlam_term, ← expect_sub_distrib]
      refine (abs_expect_le _ _).trans
        ((expect_le_expect (g := fun _ ↦ ε_d / 2) fun jz _ ↦ ?_).trans
          (expect_const univ_nonempty (ε_d / 2)).le)
      set jb : Fin k' → Bool := fun r' ↦ decide ((jz.1 r' : ℕ) < (2 * κ - 1) ^ d)
      set J := maskFinset jb
      set fc := fourierCoeff (restrictCompl J jz.2 h) U
      let Ps (idx' : Fin (kappaSubsetsList k' κ).length) :
          ProbOracleComp spec (Fin mIn → (Fin k' → Bool) × Bool) :=
        if (kappaSubsetsList k' κ).get idx' ⊆ J then
          replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2)))
        else pure (fun _ ↦ (fun _ ↦ false, false))
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hscore_proj (samples : Fin (kappaSubsetsList k' κ).length →
          Fin mIn → (Fin k' → Bool) × Bool) :
          scaleSetScore idx (jb, jz.2, samples) =
            if U ⊆ J then
              min 1 (((∑ j : Fin mIn,
                signVal (samples idx j).2 * chi ℝ U (samples idx j).1) /
                (mIn : ℝ)) ^ 2)
            else 0 := rfl
      simp_rw [hscore_proj]
      have hmarg_sum :
          (∑ samples,
            ((OracleComp.evalWith Handler (finMapM Ps)) samples).toReal *
              (if U ⊆ J then
                min 1 (((∑ j : Fin mIn,
                  signVal (samples idx j).2 * chi ℝ U (samples idx j).1) /
                  (mIn : ℝ)) ^ 2)
              else 0)) =
          ∑ sr : Fin mIn → (Fin k' → Bool) × Bool,
            ((OracleComp.evalWith Handler (Ps idx)) sr).toReal *
              (if U ⊆ J then
                min 1 (((∑ j : Fin mIn,
                  signVal (sr j).2 * chi ℝ U (sr j).1) /
                  (mIn : ℝ)) ^ 2)
              else 0) := by
        rw [← finMapM_map_eval Handler Ps idx, Cslib.Probability.PMF.sum_map_mul]
      rw [hmarg_sum]
      by_cases hUJ : U ⊆ J
      · simp only [Ps, show (kappaSubsetsList k' κ).get idx = U from rfl, hUJ, ↓reduceIte]
        have hsub_alg : IsRandomizedBoundedAlg ora (restrictCompl J jz.2 h)
            (fun x ↦ A (J.piecewise x jz.2)) :=
          ⟨fun x ↦ hAlg.abs_le_one _, fun x ↦ hAlg.expect_eq _⟩
        have hest_sp := claim_estimate_fourier_bounded hsub_alg (fun x ↦ hA_q _) U
          hη (by positivity : 0 < ε_d / 4) le_rfl
        set pRep := OracleComp.evalWith Handler
          (replicateFin mIn (fourierBoundedTrial (fun x ↦ A (J.piecewise x jz.2))))
        let estFn (sr : Fin mIn → (Fin k' → Bool) × Bool) : ℝ :=
          (∑ j : Fin mIn, signVal (sr j).2 * chi ℝ U (sr j).1) / (mIn : ℝ)
        have hfc_abs : |fc| ≤ 1 := by
          refine (abs_expect_le _ _).trans
            ((expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
              (expect_const univ_nonempty 1).le)
          rw [abs_mul, chi, Finset.abs_prod]
          simpa [abs_signVal] using abs_restrictCompl_le hAlg.abs_le_one J jz.2 x
        have hfc_sq_le1 : fc ^ 2 ≤ 1 := by
          have : |fc| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfc_abs 2
          rwa [sq_abs, one_pow] at this
        have htail_rep :
            (pRep.toOuterMeasure {sr | η ≤ |estFn sr - fc|}).toReal ≤ ε_d / 4 := by
          have hev_est : OracleComp.evalWith Handler
              (estimateFourierBounded (fun x ↦ A (J.piecewise x jz.2)) U mIn) =
              pRep.map estFn :=
            evalWith_estimateFourierBounded Handler (fun x ↦ A (J.piecewise x jz.2)) U mIn
          have h2 := hest_sp.2
          rwa [hev_est, PMF.toOuterMeasure_map_apply] at h2
        rw [show fc ^ 2 = ∑ sr, (pRep sr).toReal * fc ^ 2 by
          rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul], ← sum_sub_distrib]
        calc |∑ sr, ((pRep sr).toReal * min 1 (estFn sr ^ 2) - (pRep sr).toReal * fc ^ 2)|
            ≤ ∑ sr, |(pRep sr).toReal * (min 1 (estFn sr ^ 2) - fc ^ 2)| := by
              simp_rw [← mul_sub]; exact abs_sum_le_sum_abs _ _
          _ ≤ ∑ sr, (pRep sr).toReal *
                (3 * η + if sr ∈ {sr | η ≤ |estFn sr - fc|} then 1 else 0) := by
              refine sum_le_sum fun sr _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              by_cases hbad_e : η ≤ |estFn sr - fc|
              · have hmem : sr ∈ {sr | η ≤ |estFn sr - fc|} := hbad_e
                rw [ite_eq_left hmem]
                have hm0 : 0 ≤ min 1 (estFn sr ^ 2) := le_min zero_le_one (sq_nonneg _)
                have hm1 : min 1 (estFn sr ^ 2) ≤ 1 := min_le_left 1 _
                have hfc0 : 0 ≤ fc ^ 2 := sq_nonneg _
                have habs1 : |min 1 (estFn sr ^ 2) - fc ^ 2| ≤ 1 :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                linarith
              · have hnot : sr ∉ {sr | η ≤ |estFn sr - fc|} := hbad_e
                rw [ite_eq_right hnot, add_zero]
                have hlt_e : |estFn sr - fc| < η := not_le.mp hbad_e
                have hproj_le : |min 1 (estFn sr ^ 2) - fc ^ 2| ≤ |estFn sr ^ 2 - fc ^ 2| := by
                  rcases le_total (estFn sr ^ 2) 1 with hle1 | hge1
                  · rw [min_eq_right hle1]
                  · rw [min_eq_left hge1, abs_of_nonneg (by linarith),
                      abs_of_nonneg (by linarith)]
                    linarith
                have hest_abs : |estFn sr| ≤ 1 + η := by
                  have := abs_sub_abs_le_abs_sub (estFn sr) fc
                  linarith
                have hsq_diff : |estFn sr ^ 2 - fc ^ 2| ≤ 3 * η := by
                  calc |estFn sr ^ 2 - fc ^ 2|
                      = |estFn sr - fc| * |estFn sr + fc| := by rw [← abs_mul]; ring_nf
                    _ ≤ η * (|estFn sr| + |fc|) :=
                        mul_le_mul hlt_e.le (abs_add_le _ _) (abs_nonneg _) hη.le
                    _ ≤ η * 3 := mul_le_mul_of_nonneg_left (by linarith) hη.le
                    _ = 3 * η := by ring
                exact hproj_le.trans hsq_diff
          _ = 3 * η + (pRep.toOuterMeasure {sr | η ≤ |estFn sr - fc|}).toReal := by
              simp only [mul_add, sum_add_distrib, ← sum_mul,
                Cslib.Probability.PMF.sum_toReal, one_mul,
                ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          _ ≤ 3 * η + ε_d / 4 := by linarith
          _ ≤ ε_d / 2 := by linarith
      · obtain ⟨r₀, hr₀U, hr₀_notJ⟩ := not_subset.mp hUJ
        have hfc0 : fc = 0 := by
          have hdep : DependsOn (restrictCompl J jz.2 h)
              ((univ.erase r₀ : Finset (Fin k')) : Set (Fin k')) :=
            (dependsOn_restrictCompl J jz.2 h).mono fun j hj ↦ by
              have hjJ : j ∈ J := mem_coe.mp hj
              exact mem_coe.mpr (mem_erase.mpr ⟨fun heq ↦ hr₀_notJ (heq ▸ hjJ), mem_univ j⟩)
          have hnot_sub : ¬U ⊆ univ.erase r₀ :=
            fun hsub ↦ (mem_erase.mp (hsub hr₀U)).1 rfl
          exact fourierCoeff_eq_zero_of_dependsOn hdep hnot_sub
        simp only [hUJ, ↓reduceIte, mul_zero, sum_const_zero, hfc0, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_self, abs_zero]
        positivity
    let GoodScale (d : Fin (H + 1)) : Set (Fin mOut → ScaleSetSample k' κ mIn) :=
      {ω | ∀ idx : Fin (kappaSubsetsList k' κ).length,
        |(∑ t : Fin mOut, scaleSetScore idx (ω t)) / (mOut : ℝ) -
          lambdaSetTerm d.val ((kappaSubsetsList k' κ).get idx) h| ≤ ε_d}
    have hGoodScale (d : Fin (H + 1)) :
        ((OracleComp.evalWith Handler
          (replicateFin mOut (lambdaSetScaleTrial A κ d.val mIn))).toOuterMeasure
          (GoodScale d)ᶜ).toReal ≤ (N_sub : ℝ) * δ_pair := by
      rw [evalWith_replicateFin]
      set pPi := Cslib.Probability.PMF.pi fun _ : Fin mOut ↦ pTrial d.val
      have hsingle (idx : Fin (kappaSubsetsList k' κ).length) :
          (pPi.toOuterMeasure
            {ω | ε_d / 2 ≤ |(∑ t : Fin mOut, scaleSetScore idx (ω t)) / (mOut : ℝ) -
              ∑ v, (pTrial d.val v).toReal * scaleSetScore idx v|}).toReal ≤ δ_pair := by
        have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
          (m := mOut) (pTrial d.val) (scaleSetScore idx) (abs_scaleSetScore_le_one idx)
          (by positivity : 0 ≤ ε_d / 2)
        have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
        rw [ENNReal.toReal_ofReal (by positivity)] at htoR
        exact htoR.trans (two_mul_exp_neg_le_of_fourierSampleCount
          (by positivity : 0 < ε_d / 2) hδ_pair le_rfl)
      have hcov : (GoodScale d)ᶜ ⊆ ⋃ idx ∈ (univ : Finset (Fin (kappaSubsetsList k' κ).length)),
          {ω : Fin mOut → ScaleSetSample k' κ mIn |
            ε_d / 2 ≤ |(∑ t : Fin mOut, scaleSetScore idx (ω t)) / (mOut : ℝ) -
              ∑ v, (pTrial d.val v).toReal * scaleSetScore idx v|} := by
        intro ω hω
        simp only [GoodScale, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨idx, hidx_gt⟩ := hω
        refine Set.mem_biUnion (mem_univ idx) ?_
        simp only [Set.mem_ofPred_eq]
        have hb := hbias d.val idx
        have htri := abs_add_le
          ((∑ t : Fin mOut, scaleSetScore idx (ω t)) / (mOut : ℝ) -
            ∑ v, (pTrial d.val v).toReal * scaleSetScore idx v)
          ((∑ v, (pTrial d.val v).toReal * scaleSetScore idx v) -
            lambdaSetTerm d.val ((kappaSubsetsList k' κ).get idx) h)
        rw [sub_add_sub_cancel] at htri
        linarith
      have hbu := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hcov).trans
        (MeasureTheory.measure_biUnion_finset_le univ _)
      have htoR := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun idx _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hbu
      rw [ENNReal.toReal_sum fun idx _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at htoR
      calc (pPi.toOuterMeasure (GoodScale d)ᶜ).toReal
          ≤ ∑ idx : Fin (kappaSubsetsList k' κ).length, (pPi.toOuterMeasure _).toReal := htoR
        _ ≤ ∑ _idx : Fin (kappaSubsetsList k' κ).length, δ_pair :=
            sum_le_sum fun idx _ ↦ hsingle idx
        _ = (N_sub : ℝ) * δ_pair := by
            rw [sum_const, card_univ, Fintype.card_fin, hlen, nsmul_eq_mul]
    dsimp [algLambdaEstimateSet]
    rw [OracleComp.evalWith_map, PMF.toOuterMeasure_map_apply]
    have hall := toOuterMeasure_finMapM_compl_le Handler
      (fun d : Fin (H + 1) ↦ replicateFin mOut (lambdaSetScaleTrial A κ d.val mIn))
      GoodScale (by positivity) hGoodScale
    have hnodup : (kappaSubsetsList k' κ).Nodup := Finset.nodup_toList _
    refine le_trans ?_ (hall.trans ?_)
    · refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun scaleRuns hbad hgood ↦ hbad ?_)
      intro U hU_card
      have hU_mem_list : U ∈ kappaSubsetsList k' κ :=
        Finset.mem_toList.mpr (mem_powersetCard.mpr ⟨subset_univ U, hU_card⟩)
      obtain ⟨idx₀, hidx₀⟩ := List.mem_iff_get.mp hU_mem_list
      have hidx₀' : (kappaSubsetsList k' κ)[idx₀.1] = U := by simpa using hidx₀
      have hlookup :
          (∑ idx : Fin (kappaSubsetsList k' κ).length,
            if (kappaSubsetsList k' κ)[idx.1] = U then
              ∑ d : Fin (H + 1),
                (∑ t : Fin mOut, scaleSetScore idx (scaleRuns d t)) / (mOut : ℝ)
            else 0) =
          ∑ d : Fin (H + 1),
            (∑ t : Fin mOut, scaleSetScore idx₀ (scaleRuns d t)) / (mOut : ℝ) := by
        rw [sum_eq_single idx₀]
        · rw [ite_eq_left hidx₀']
        · intro idx _ hne
          have hne_U : (kappaSubsetsList k' κ)[idx.1] ≠ U := by
            intro heq
            have hget_eq : (kappaSubsetsList k' κ).get idx = (kappaSubsetsList k' κ).get idx₀ := by
              simpa [hidx₀'] using heq
            exact hne ((List.Nodup.get_inj_iff hnodup).mp hget_eq)
          rw [ite_eq_right hne_U]
        · intro hnot; exact absurd (mem_univ idx₀) hnot
      change |(∑ idx : Fin (kappaSubsetsList k' κ).length,
          if (kappaSubsetsList k' κ)[idx.1] = U then
            ∑ d : Fin (H + 1),
              (∑ t : Fin mOut, scaleSetScore idx (scaleRuns d t)) / (mOut : ℝ)
          else 0) - lambdaSet k U h| ≤ ε
      rw [hlookup]
      have hhor_eq : lambdaSetHorizon k U = H := lambdaSetHorizon_of_card_eq k hU_card
      have hlam_eq := lambdaSet_eq_sum_fin hhor_eq h
      rw [hlam_eq, ← hidx₀, ← sum_sub_distrib]
      calc |∑ d : Fin (H + 1),
              ((∑ t : Fin mOut, scaleSetScore idx₀ (scaleRuns d t)) / (mOut : ℝ) -
                lambdaSetTerm d.val ((kappaSubsetsList k' κ).get idx₀) h)|
          ≤ ∑ d : Fin (H + 1),
              |(∑ t : Fin mOut, scaleSetScore idx₀ (scaleRuns d t)) / (mOut : ℝ) -
                lambdaSetTerm d.val ((kappaSubsetsList k' κ).get idx₀) h| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : Fin (H + 1), ε_d := sum_le_sum fun d _ ↦ hgood d idx₀
        _ = ε := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            dsimp [ε_d]
            exact mul_div_cancel₀ ε (by positivity)
    · rw [Nat.cast_add, Nat.cast_one]
      dsimp [δ_pair]
      rw [hmax_N]
      have hne : (N_sub : ℝ) * ((H : ℝ) + 1) ≠ 0 := by positivity
      exact le_of_eq (by field_simp)

end LambdaEstimation

end Papers.arxiv_2106_00287
