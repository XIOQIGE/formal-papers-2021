module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.CoverPombra

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential Achievability Embedding and Theorem 1 Capacity Equivalence

Achievability embedding of every deterministic sequential Kalman-filter policy into Cover–Pombra
strictly causal Gaussian policies (`kfToCPInput`, `seq_le_cp`), uniform finite-horizon Riccati and
mutual-information upper bounds (`dreUpperBound`, `dreSeq_le_bound`, `seqInfo_le_bound`), and the
exact finite-horizon Cover–Pombra / $n$-FTFI capacity equivalence (Theorem 1) together with initial
noise-state independence for `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.kfToCPInput`:
  explicit Cover–Pombra strictly causal policy realizing a sequential Kalman policy.
- `Papers.arxiv_2106_04969.seq_le_cp`:
  achievability embedding preserving average power and mutual information.
- `Papers.arxiv_2106_04969.dreUpperBound`, `Papers.arxiv_2106_04969.dreSeq_le_bound`,
  `Papers.arxiv_2106_04969.seqInfo_le_bound`:
  uniform policy-independent upper bounds on error variance and finite-horizon mutual information.
- `Papers.arxiv_2106_04969.coverPombraCapacity_eq_nFTFICapacity`,
  `Papers.arxiv_2106_04969.coverPombraCapacity_indep_initState`:
  Theorem 1 equivalence between Cover–Pombra capacity and sequential $n$-FTFI capacity, and
  independence from the initial noise state $S_0 = s$.

## Source correspondence

- Section 1 (`\ref{cp_11}`, `\ref{cp_in_1}`) and Section 2.1 (`\label{thm_FTFIi}`, `\ref{IH}`)
  of `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

None for the finite-horizon Cover–Pombra and sequential $n$-FTFI equivalence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2106_04969

/-! ### 4. Achievability: every sequential Kalman policy embeds into Cover–Pombra -/

section AchievabilityEmbedding

/-- Linear impulse-response weight of past noise innovations $W_j$ in the Kalman state-estimation
error $E_k = S_k - \widehat{S}_k$. -/
noncomputable def errWeightW (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, j =>
      let K := dreSeq a c kW 0 lamSeq kZSeq k
      if j = k then 1 - kalmanGain a c kW K (lamSeq k) (kZSeq k)
      else errCoeff a c kW K (lamSeq k) (kZSeq k) * errWeightW a c kW lamSeq kZSeq k j

/-- Linear impulse-response weight of past encoder innovations $Z_j$ in the Kalman state-estimation
error $E_k = S_k - \widehat{S}_k$. -/
noncomputable def errWeightZ (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, j =>
      let K := dreSeq a c kW 0 lamSeq kZSeq k
      if j = k then -kalmanGain a c kW K (lamSeq k) (kZSeq k)
      else errCoeff a c kW K (lamSeq k) (kZSeq k) * errWeightZ a c kW lamSeq kZSeq k j

private lemma kfErrSeq_eq_sum_errWeight (a c kW : ℝ) (lamSeq kZSeq W Z : ℕ → ℝ) (k : ℕ) :
    kfErrSeq a c kW lamSeq kZSeq W Z k =
      ∑ j ∈ Finset.range k,
        (errWeightW a c kW lamSeq kZSeq k j * W j +
          errWeightZ a c kW lamSeq kZSeq k j * Z j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [kfErrSeq_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
      have hcongr : ∑ j ∈ Finset.range k,
          (errWeightW a c kW lamSeq kZSeq (k + 1) j * W j +
            errWeightZ a c kW lamSeq kZSeq (k + 1) j * Z j) =
          ∑ j ∈ Finset.range k,
            errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              (errWeightW a c kW lamSeq kZSeq k j * W j +
                errWeightZ a c kW lamSeq kZSeq k j * Z j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ k := (Finset.mem_range.mp hj).ne
        simp only [errWeightW, errWeightZ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; ring
      rw [hcongr]
      simp only [errWeightW, errWeightZ, ↓reduceIte]; ring

private lemma armaStateSeq_eq_dual (s a c : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    armaStateSeq s c W k = armaStateSeq s a (armaNoiseSeq a c s W) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [armaStateSeq_succ, armaNoiseSeq_apply, ← ih]; ring

private lemma w_eq_armaNoise_sub (a c s : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    W k = armaNoiseSeq a c s W k -
      (c - a) * (a ^ k * s + ∑ r ∈ Finset.range k, a ^ (k - 1 - r) * armaNoiseSeq a c s W r) := by
  rw [← cpArmaStateSeq_linear_rep, ← armaStateSeq_eq_dual, armaNoiseSeq_apply]; ring

/-- Explicit Cover–Pombra `CPInput n` realization of a sequential Kalman policy
`(lamSeq, kZSeq)`. -/
noncomputable def kfToCPInput (n : ℕ) (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) : CPInput n :=
  let φW := errWeightW a c kW lamSeq kZSeq
  let φZ := errWeightZ a c kW lamSeq kZSeq
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun t j ↦
    if t = j then 1 else if j.val < t.val then lamSeq t.val * φZ t.val j.val else 0
  { Γ := Matrix.of fun t r ↦
      if r.val < t.val then
        lamSeq t.val * (φW t.val r.val - (c - a) * ∑ j : Fin n,
          if r.val < j.val ∧ j.val < t.val then φW t.val j.val * a ^ (j.val - 1 - r.val) else 0)
      else 0
    mean := fun t ↦ -lamSeq t.val * (c - a) *
      (∑ j : Fin n, if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s
    covZ := A * Matrix.diagonal (fun j : Fin n ↦ max 0 (kZSeq j.val)) * Aᵀ
    strictLower := fun i j hij ↦ by
      have hnl : ¬ j.val < i.val := not_lt.mpr hij
      rw [Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
    covZ_posSemidef := by
      have hD : (Matrix.diagonal fun j : Fin n ↦ max 0 (kZSeq j.val)).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun j ↦ le_max_left 0 _
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hD.mul_mul_conjTranspose_same A }

private noncomputable def kfToCPMap {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) :
    OmegaFin n →L[ℝ] OmegaCP n :=
  let φZ := errWeightZ a c kW lamSeq kZSeq
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun t j ↦
    if t = j then 1 else if j.val < t.val then lamSeq t.val * φZ t.val j.val else 0
  let L1 : OmegaFin n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun t ↦
      { toLinearMap :=
          { toFun := fun ω ↦ wFin t ω
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_fst.comp (continuous_apply t)) }
  let L20 : OmegaFin n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun t ↦
      { toLinearMap :=
          { toFun := fun ω ↦ zFin t ω
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_snd.comp (continuous_apply t)) }
  let L2 : OmegaFin n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp L20)
  L1.prod L2

private instance isGaussian_seqProb_cp (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) :
    IsGaussian (seqProb n kW kZSeq) := by
  let μ : Fin n → Measure (ℝ × ℝ) := fun t ↦
    (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal)
  have h_eval : ∀ t, HasGaussianLaw (fun ω : OmegaFin n ↦ ω t) (seqProb n kW kZSeq) := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, by
      rw [seqProb_def, (measurePreserving_eval μ t).map_eq]; infer_instance⟩
  have h_indep : iIndepFun (fun t (ω : OmegaFin n) ↦ ω t) (seqProb n kW kZSeq) := by
    rw [seqProb_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_id : HasGaussianLaw (fun (ω : OmegaFin n) (x : Fin n) ↦ ω x) (seqProb n kW kZSeq) :=
    h_indep.hasGaussianLaw h_eval
  have hfn : (fun (ω : OmegaFin n) (x : Fin n) ↦ ω x) = id := rfl
  rw [hfn] at h_id
  simpa using h_id.isGaussian_map

private lemma hasLaw_seq_wFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (wFin t) (gaussianReal 0 kW.toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [wFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_fst (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_fst.map_eq]

private lemma hasLaw_seq_zFin {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (zFin t) (gaussianReal 0 (kZSeq t.val).toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [zFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).2) = Prod.snd ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_snd (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_snd.map_eq]

private lemma memLp_fin_sum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin n → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (∑ i, f i) 2 μ := by
  classical
  have h : ∀ s : Finset (Fin n), MemLp (∑ i ∈ s, f i) 2 μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a).add ih
  exact h Finset.univ

private lemma memLp_fin_sum_pt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin n → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (fun ω ↦ ∑ i, f i ω) 2 μ := by
  have heq : (fun ω ↦ ∑ i, f i ω) = ∑ i, f i := by ext ω; simp [Finset.sum_apply]
  rw [heq]; exact memLp_fin_sum hf

private lemma map_kfToCPMap {n : ℕ} {a c s kW : ℝ} {lamSeq kZSeq : ℕ → ℝ} (hkW : 0 ≤ kW)
    (hkZ : ∀ k, 0 ≤ kZSeq k) :
    (seqProb n kW kZSeq).map (kfToCPMap (n := n) a c kW lamSeq kZSeq) =
      cpProb n kW (kfToCPInput n a c s kW lamSeq kZSeq).covZ := by
  let Pseq := seqProb n kW kZSeq
  let Φ : OmegaFin n →L[ℝ] OmegaCP n := kfToCPMap a c kW lamSeq kZSeq
  let covZ := (kfToCPInput n a c s kW lamSeq kZSeq).covZ
  let Pcp := cpProb n kW covZ
  have hcovZ_psd : covZ.PosSemidef := (kfToCPInput n a c s kW lamSeq kZSeq).covZ_posSemidef
  have hΦ_gauss : HasGaussianLaw (Φ : OmegaFin n → OmegaCP n) Pseq :=
    ⟨Φ.continuous.measurable.aemeasurable, inferInstance⟩
  have hΦ_isG : IsGaussian (Pseq.map Φ) := hΦ_gauss.isGaussian_map
  have hseq_mean_w : ∀ t, ∫ ω, wFin t ω ∂Pseq = 0 := fun t ↦ by
    rw [(hasLaw_seq_wFin kW kZSeq t).integral_eq, integral_id_gaussianReal]
  have hseq_mean_z : ∀ t, ∫ ω, zFin t ω ∂Pseq = 0 := fun t ↦ by
    rw [(hasLaw_seq_zFin kW kZSeq t).integral_eq, integral_id_gaussianReal]
  have hseq_var_w : ∀ t, Var[wFin t; Pseq] = kW := fun t ↦ by
    rw [(hasLaw_seq_wFin kW kZSeq t).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hkW]
  have hseq_var_z : ∀ t, Var[zFin t; Pseq] = kZSeq t.val := fun t ↦ by
    rw [(hasLaw_seq_zFin kW kZSeq t).variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (hkZ t.val)]
  have hseq_mem_w : ∀ t, MemLp (wFin t) 2 Pseq := fun t ↦
    (HasGaussianLaw.mk (hasLaw_seq_wFin kW kZSeq t).aemeasurable (by
      rw [(hasLaw_seq_wFin kW kZSeq t).map_eq]; infer_instance)).memLp_two
  have hseq_mem_z : ∀ t, MemLp (zFin t) 2 Pseq := fun t ↦
    (HasGaussianLaw.mk (hasLaw_seq_zFin kW kZSeq t).aemeasurable (by
      rw [(hasLaw_seq_zFin kW kZSeq t).map_eq]; infer_instance)).memLp_two
  have hseq_pi : iIndepFun (fun i (ω : OmegaFin n) ↦ ω i) Pseq := by
    change iIndepFun (fun i (ω : OmegaFin n) ↦ ω i) (seqProb n kW kZSeq)
    rw [seqProb_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hseq_cov_ww : ∀ {i j : Fin n}, i ≠ j → cov[wFin i, wFin j; Pseq] = 0 := fun hij ↦
    ((hseq_pi.indepFun hij).comp measurable_fst measurable_fst).covariance_eq_zero
      (hseq_mem_w _) (hseq_mem_w _)
  have hseq_cov_zz : ∀ {i j : Fin n}, i ≠ j → cov[zFin i, zFin j; Pseq] = 0 := fun hij ↦
    ((hseq_pi.indepFun hij).comp measurable_snd measurable_snd).covariance_eq_zero
      (hseq_mem_z _) (hseq_mem_z _)
  have hseq_cov_wz : ∀ i j : Fin n, cov[wFin i, zFin j; Pseq] = 0 := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · let μ : Fin n → Measure (ℝ × ℝ) := fun t ↦
        (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal)
      have hind : wFin i ⟂ᵢ[Pseq] zFin i := by
        refine (indepFun_iff_map_prod_eq_prod_map_map (hasLaw_seq_wFin kW kZSeq i).aemeasurable
          (hasLaw_seq_zFin kW kZSeq i).aemeasurable).mpr ?_
        have hmap : Pseq.map (fun ω ↦ (wFin i ω, zFin i ω)) = μ i := by
          change (seqProb n kW kZSeq).map (fun ω ↦ ω i) = μ i
          rw [seqProb_def]
          exact (measurePreserving_eval μ i).map_eq
        rw [hmap, (hasLaw_seq_wFin kW kZSeq i).map_eq, (hasLaw_seq_zFin kW kZSeq i).map_eq]
      exact hind.covariance_eq_zero (hseq_mem_w i) (hseq_mem_z i)
    · exact ((hseq_pi.indepFun hij).comp measurable_fst measurable_snd).covariance_eq_zero
        (hseq_mem_w i) (hseq_mem_z j)
  have hPcp_isG : IsGaussian Pcp := instIsGaussianCpProb n kW covZ
  have hPcp_int : Integrable (id : OmegaCP n → OmegaCP n) Pcp :=
    IsGaussian.integrable_id (μ := Pcp)
  have hΦ_mem : MemLp (id : OmegaCP n → OmegaCP n) 2 (Pseq.map Φ) :=
    IsGaussian.memLp_two_id (μ := Pseq.map Φ)
  have hPcp_mem : MemLp (id : OmegaCP n → OmegaCP n) 2 Pcp :=
    IsGaussian.memLp_two_id (μ := Pcp)
  refine @IsGaussian.ext_covarianceBilinDual (OmegaCP n) _ _ _ _ _ (Pseq.map Φ) _ Pcp
    hΦ_isG hPcp_isG ?_ ?_
  · have hPcp_mean : ∫ ω : OmegaCP n, ω ∂Pcp = 0 := by
      have h1 : (∫ ω : OmegaCP n, ω ∂Pcp).1 = 0 := by
        ext t
        have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) t).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)))
          |>.integral_comp_comm hPcp_int
        exact hc.symm.trans (integral_cpW kW covZ t)
      have h2 : (∫ ω : OmegaCP n, ω ∂Pcp).2 = 0 := by
        ext t
        have hc := (EuclideanSpace.proj (𝕜 := ℝ) t).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)))
          |>.integral_comp_comm hPcp_int
        exact hc.symm.trans (integral_cpZBar kW covZ t)
      exact Prod.ext h1 h2
    have hΦ_mean : ∫ ω : OmegaCP n, ω ∂(Pseq.map Φ) = 0 := by
      rw [integral_map (f := fun ω : OmegaCP n ↦ ω) hΦ_gauss.aemeasurable aestronglyMeasurable_id]
      have h1 : (∫ ω, Φ ω ∂Pseq).1 = 0 := by
        ext t
        have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) t).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)))).integral_comp_comm
          hΦ_gauss.integrable
        exact hc.symm.trans (hseq_mean_w t)
      have h2 : (∫ ω, Φ ω ∂Pseq).2 = 0 := by
        ext t
        have hsum_int : ∀ j : Fin n, Integrable (fun ω ↦ zFin j ω) Pseq := fun j ↦
          (hseq_mem_z j).integrable one_le_two
        have hc := ((EuclideanSpace.proj (𝕜 := ℝ) t).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
            (EuclideanSpace ℝ (Fin n)))).integral_comp_comm hΦ_gauss.integrable
        have hcomp : ∫ ω, ((EuclideanSpace.proj (𝕜 := ℝ) t).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)))) (Φ ω) ∂Pseq =
            0 := by
          have heval : ∀ ω : OmegaFin n, ((EuclideanSpace.proj (𝕜 := ℝ) t).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)))) (Φ ω) =
              ∑ j : Fin n, (if t = j then (1 : ℝ) else
                if j.val < t.val then lamSeq t.val * errWeightZ a c kW lamSeq kZSeq t.val j.val
                else 0) * zFin j ω := fun ω ↦ by
            change cpZBar t (Φ ω) = _
            simp only [cpZBar_apply, Φ, kfToCPMap, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_comp, Function.comp_apply,
              LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, Matrix.of_apply]
            rfl
          simp_rw [heval]
          rw [integral_finsetSum _ fun j _ ↦ (hsum_int j).const_mul _]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [integral_const_mul, hseq_mean_z j, mul_zero]
        exact hc.symm.trans hcomp
      exact Prod.ext h1 h2
    simpa only [id_eq] using hΦ_mean.trans hPcp_mean.symm
  · ext L₁ L₂
    rw [covarianceBilinDual_eq_covariance hΦ_mem L₁ L₂,
      covarianceBilinDual_eq_covariance hPcp_mem L₁ L₂,
      covariance_map_fun L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
        hΦ_gauss.aemeasurable]
    let eW : Fin n → OmegaCP n := fun t ↦ (Pi.single t 1, 0)
    let eZ : Fin n → OmegaCP n := fun t ↦ (0, EuclideanSpace.single t 1)
    have hL_decomp : ∀ (L : StrongDual ℝ (OmegaCP n)) (ω : OmegaCP n),
        L ω = ∑ t : Fin n, L (eW t) * cpW t ω + ∑ t : Fin n, L (eZ t) * cpZBar t ω := by
      intro L ⟨x, y⟩
      have hxy : (x, y) = (∑ t : Fin n, x t • eW t) + ∑ t : Fin n, y.ofLp t • eZ t := by
        refine Prod.ext ?_ ?_
        · ext t
          change x t = (∑ i : Fin n, x i • eW i).1 t + (∑ i : Fin n, y.ofLp i • eZ i).1 t
          rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
          simp [eW, eZ, Pi.single_apply]
        · ext t
          change y.ofLp t =
            (∑ i : Fin n, x i • eW i).2.ofLp t + (∑ i : Fin n, y.ofLp i • eZ i).2.ofLp t
          rw [Prod.snd_sum, Prod.snd_sum]
          simp [eW, eZ, Pi.single_apply]
      conv_lhs => rw [hxy]
      simp [map_add, map_sum, map_smul, smul_eq_mul, cpW_apply, cpZBar_apply, mul_comm]
    let φZ := errWeightZ a c kW lamSeq kZSeq
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun t j ↦
      if t = j then 1 else if j.val < t.val then lamSeq t.val * φZ t.val j.val else 0
    have h_cov_W_W_cp : ∀ i j : Fin n, cov[cpW i, cpW j; Pcp] = if i = j then kW else 0 := by
      intro i j; rcases eq_or_ne i j with rfl | hij
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hmem : MemLp (cpW i) 2 (cpProb n kW covZ) := memLp_two_linear kW covZ (cpWLin i)
        change cov[cpW i, cpW i; cpProb n kW covZ] = kW
        rw [covariance_self hmem.aemeasurable, variance_cpW hkW covZ i]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        have h0 := inner_cpLp_wLin_ne kW covZ hij
        rw [inner_cpLp] at h0
        have hmi : MemLp (cpW i) 2 (cpProb n kW covZ) := memLp_two_linear kW covZ (cpWLin i)
        have hmj : MemLp (cpW j) 2 (cpProb n kW covZ) := memLp_two_linear kW covZ (cpWLin j)
        change cov[cpW i, cpW j; cpProb n kW covZ] = 0
        rw [covariance_eq_sub hmi hmj, integral_cpW, integral_cpW, mul_zero, sub_zero]
        exact h0
    have h_cov_W_Z_cp : ∀ i j : Fin n, cov[cpW i, cpZBar j; Pcp] = 0 := fun i j ↦ by
      have h0 := inner_cpLp_wLin_zBarLin kW covZ i j
      rw [inner_cpLp] at h0
      have hmi : MemLp (cpW i) 2 (cpProb n kW covZ) := memLp_two_linear kW covZ (cpWLin i)
      have hmj : MemLp (cpZBar j) 2 (cpProb n kW covZ) := memLp_two_linear kW covZ (cpZBarLin j)
      change cov[cpW i, cpZBar j; cpProb n kW covZ] = 0
      rw [covariance_eq_sub hmi hmj, integral_cpW, integral_cpZBar, mul_zero, sub_zero]
      exact h0
    have h_cov_Z_Z_cp : ∀ i j : Fin n, cov[cpZBar i, cpZBar j; Pcp] = covZ i j := by
      intro i j
      have hmp : MeasurePreserving (Prod.snd : OmegaCP n → EuclideanSpace ℝ (Fin n)) Pcp
          (multivariateGaussian 0 covZ) := by
        change MeasurePreserving Prod.snd (cpProb n kW covZ) (multivariateGaussian 0 covZ)
        rw [cpProb_def]; exact measurePreserving_snd
      have hcp : cov[cpZBar i, cpZBar j; Pcp] =
          cov[fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i,
            fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j; multivariateGaussian 0 covZ] := by
        rw [← hmp.map_eq, covariance_map_fun (by fun_prop) (by fun_prop) hmp.aemeasurable]; rfl
      rw [hcp, ← TauCeti.covMatrix_apply (μ := multivariateGaussian 0 covZ) i j,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 hcovZ_psd]
    have h_cov_W_W_seq : ∀ i j : Fin n, cov[wFin i, wFin j; Pseq] = if i = j then kW else 0 := by
      intro i j; rcases eq_or_ne i j with rfl | hij
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          covariance_self (hseq_mem_w i).aemeasurable, hseq_var_w i]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hseq_cov_ww hij]
    have h_cov_Z_Z_seq : ∀ i j : Fin n,
        cov[fun ω ↦ ∑ r : Fin n, A i r * zFin r ω,
          fun ω ↦ ∑ s : Fin n, A j s * zFin s ω; Pseq] = covZ i j := by
      intro i j
      have h1 : (fun ω ↦ ∑ r : Fin n, A i r * zFin r ω) = ∑ r : Fin n, A i r • zFin r := by
        ext ω; simp [Finset.sum_apply, smul_eq_mul]
      have h2 : (fun ω ↦ ∑ s : Fin n, A j s * zFin s ω) = ∑ s : Fin n, A j s • zFin s := by
        ext ω; simp [Finset.sum_apply, smul_eq_mul]
      rw [h1, h2, covariance_sum_left (fun r ↦ (hseq_mem_z r).const_smul _)
          (memLp_fin_sum fun s ↦ (hseq_mem_z s).const_smul _)]
      simp_rw [covariance_sum_right (fun s ↦ (hseq_mem_z s).const_smul _)
        ((hseq_mem_z _).const_smul _)]
      have hterm : ∀ r s : Fin n,
          cov[A i r • zFin r, A j s • zFin s; Pseq] =
            A i r * A j s * (if r = s then kZSeq r.val else 0) := by
        intro r s
        rw [show (A i r • zFin r) = fun ω ↦ A i r * zFin r ω from rfl,
          show (A j s • zFin s) = fun ω ↦ A j s * zFin s ω from rfl,
          covariance_const_mul_left, covariance_const_mul_right]
        rcases eq_or_ne r s with rfl | hrs
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            covariance_self (hseq_mem_z r).aemeasurable, hseq_var_z r]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), hseq_cov_zz hrs]; ring
      have hsum_eval : ∑ r : Fin n, ∑ s : Fin n,
          cov[A i r • zFin r, A j s • zFin s; Pseq] =
          ∑ r : Fin n, A i r * A j r * kZSeq r.val := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hinner : ∑ s : Fin n, cov[A i r • zFin r, A j s • zFin s; Pseq] =
            ∑ s : Fin n, if r = s then A i r * A j s * kZSeq r.val else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hterm r s]; split_ifs <;> ring
        rw [hinner, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ r) h]
      rw [hsum_eval]
      change ∑ r : Fin n, A i r * A j r * kZSeq r.val =
        (A * Matrix.diagonal (fun r : Fin n ↦ max 0 (kZSeq r.val)) * Aᵀ) i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, max_eq_right (hkZ _)]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have h_cov_W_Z_seq : ∀ i j : Fin n,
        cov[wFin i, fun ω ↦ ∑ r : Fin n, A j r * zFin r ω; Pseq] = 0 := fun i j ↦ by
      rw [show (fun ω ↦ ∑ r : Fin n, A j r * zFin r ω) = ∑ r : Fin n, A j r • zFin r from by
        ext ω; simp [Finset.sum_apply, smul_eq_mul]]
      rw [covariance_sum_right (fun r ↦ (hseq_mem_z r).const_smul _) (hseq_mem_w i)]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [show (A j r • zFin r) = fun ω ↦ A j r * zFin r ω from rfl, covariance_const_mul_right,
          hseq_cov_wz i r, mul_zero]
    -- Expand both covariances via the basis decomposition
    have hL_seq_eq : ∀ L : StrongDual ℝ (OmegaCP n),
        (fun ω : OmegaFin n ↦ L (Φ ω)) =
          (∑ t : Fin n, L (eW t) • wFin t) +
            ∑ t : Fin n, L (eZ t) • fun ω ↦ ∑ j : Fin n, A t j * zFin j ω := by
      intro L; ext ω
      rw [hL_decomp L (Φ ω)]
      simp [Φ, kfToCPMap, cpW_apply, cpZBar_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, A, φZ, Finset.sum_apply, smul_eq_mul]
    have hL_cp_eq : ∀ L : StrongDual ℝ (OmegaCP n),
        (L : OmegaCP n → ℝ) =
          (∑ t : Fin n, L (eW t) • cpW t) + ∑ t : Fin n, L (eZ t) • cpZBar t := by
      intro L; ext ω
      rw [hL_decomp L ω]
      simp [Finset.sum_apply, smul_eq_mul]
    conv_lhs => rw [hL_seq_eq L₁, hL_seq_eq L₂]
    conv_rhs => rw [hL_cp_eq L₁, hL_cp_eq L₂]
    have hms1 : ∀ t : Fin n, MemLp (L₁ (eW t) • wFin t) 2 Pseq := fun t ↦
      (hseq_mem_w t).const_smul _
    have hms2 : ∀ t : Fin n, MemLp (L₂ (eW t) • wFin t) 2 Pseq := fun t ↦
      (hseq_mem_w t).const_smul _
    have hms3 : ∀ t : Fin n, MemLp (L₁ (eZ t) • fun ω ↦ ∑ j, A t j * zFin j ω) 2 Pseq :=
      fun t ↦ (memLp_fin_sum_pt fun j ↦ (hseq_mem_z j).const_mul _).const_smul _
    have hms4 : ∀ t : Fin n, MemLp (L₂ (eZ t) • fun ω ↦ ∑ j, A t j * zFin j ω) 2 Pseq :=
      fun t ↦ (memLp_fin_sum_pt fun j ↦ (hseq_mem_z j).const_mul _).const_smul _
    have hmc1 : ∀ t : Fin n, MemLp (L₁ (eW t) • cpW t) 2 Pcp := fun t ↦
      (memLp_two_linear kW covZ (cpWLin t)).const_smul _
    have hmc2 : ∀ t : Fin n, MemLp (L₂ (eW t) • cpW t) 2 Pcp := fun t ↦
      (memLp_two_linear kW covZ (cpWLin t)).const_smul _
    have hmc3 : ∀ t : Fin n, MemLp (L₁ (eZ t) • cpZBar t) 2 Pcp := fun t ↦
      (memLp_two_linear kW covZ (cpZBarLin t)).const_smul _
    have hmc4 : ∀ t : Fin n, MemLp (L₂ (eZ t) • cpZBar t) 2 Pcp := fun t ↦
      (memLp_two_linear kW covZ (cpZBarLin t)).const_smul _
    rw [covariance_add_left (memLp_fin_sum hms1) (memLp_fin_sum hms3)
        ((memLp_fin_sum hms2).add (memLp_fin_sum hms4)),
      covariance_add_right (memLp_fin_sum hms1) (memLp_fin_sum hms2) (memLp_fin_sum hms4),
      covariance_add_right (memLp_fin_sum hms3) (memLp_fin_sum hms2) (memLp_fin_sum hms4),
      covariance_add_left (memLp_fin_sum hmc1) (memLp_fin_sum hmc3)
        ((memLp_fin_sum hmc2).add (memLp_fin_sum hmc4)),
      covariance_add_right (memLp_fin_sum hmc1) (memLp_fin_sum hmc2) (memLp_fin_sum hmc4),
      covariance_add_right (memLp_fin_sum hmc3) (memLp_fin_sum hmc2) (memLp_fin_sum hmc4)]
    congr 1
    · congr 1
      · rw [covariance_sum_left hms1 (memLp_fin_sum hms2),
          covariance_sum_left hmc1 (memLp_fin_sum hmc2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_sum_right hms2 (hms1 i),
          covariance_sum_right hmc2 (hmc1 i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [show ∀ (c : ℝ) (f : OmegaFin n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          show ∀ (c : ℝ) (f : OmegaCP n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          covariance_const_mul_left, covariance_const_mul_right, h_cov_W_W_seq, h_cov_W_W_cp]
      · rw [covariance_sum_left hms1 (memLp_fin_sum hms4),
          covariance_sum_left hmc1 (memLp_fin_sum hmc4)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_sum_right hms4 (hms1 i),
          covariance_sum_right hmc4 (hmc1 i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [show ∀ (c : ℝ) (f : OmegaFin n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          show ∀ (c : ℝ) (f : OmegaCP n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          covariance_const_mul_left, covariance_const_mul_right, h_cov_W_Z_seq, h_cov_W_Z_cp]
    · congr 1
      · rw [covariance_sum_left hms3 (memLp_fin_sum hms2),
          covariance_sum_left hmc3 (memLp_fin_sum hmc2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_sum_right hms2 (hms3 i),
          covariance_sum_right hmc2 (hmc3 i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [show ∀ (c : ℝ) (f : OmegaFin n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          show ∀ (c : ℝ) (f : OmegaCP n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          covariance_const_mul_left, covariance_const_mul_right, covariance_comm _ (wFin j),
          covariance_comm _ (cpW j), h_cov_W_Z_seq, h_cov_W_Z_cp]
      · rw [covariance_sum_left hms3 (memLp_fin_sum hms4),
          covariance_sum_left hmc3 (memLp_fin_sum hmc4)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_sum_right hms4 (hms3 i),
          covariance_sum_right hmc4 (hmc3 i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [show ∀ (c : ℝ) (f : OmegaFin n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          show ∀ (c : ℝ) (f : OmegaCP n → ℝ), (c • f) = fun ω ↦ c * f ω from fun _ _ ↦ rfl,
          covariance_const_mul_left, covariance_const_mul_right, h_cov_Z_Z_seq, h_cov_Z_Z_cp]

private lemma cpNoise_comp_kfToCPMap {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n)
    (ω : OmegaFin n) :
    cpNoise a c s t (kfToCPMap a c kW lamSeq kZSeq ω) = armaNoiseFin a c s t ω := by
  simp only [cpNoise_apply, cpNoiseState_def, armaNoiseFin_apply, armaStateFin_def,
    cpW_apply, kfToCPMap, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  rfl

private lemma cpInput_comp_kfToCPMap {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n)
    (ω : OmegaFin n) :
    cpInput a c s (kfToCPInput n a c s kW lamSeq kZSeq) t (kfToCPMap a c kW lamSeq kZSeq ω) =
      kfInputFin a c kW lamSeq kZSeq t ω := by
  let W : ℕ → ℝ := fun k ↦ if h : k < n then wFin ⟨k, h⟩ ω else 0
  let Z : ℕ → ℝ := fun k ↦ if h : k < n then zFin ⟨k, h⟩ ω else 0
  let φW := errWeightW a c kW lamSeq kZSeq
  let φZ := errWeightZ a c kW lamSeq kZSeq
  have hE : kfErrFin a c kW lamSeq kZSeq t ω =
      ∑ j ∈ Finset.range t.val, (φW t.val j * W j + φZ t.val j * Z j) := by
    rw [kfErrFin_def, kfErrSeq_eq_sum_errWeight]
  have hV_nat : ∀ k (hk : k < n),
      armaNoiseFin a c s ⟨k, hk⟩ ω = armaNoiseSeq a c s W k := fun k hk ↦ by
    simp only [armaNoiseFin_apply, armaStateFin_def, armaNoiseSeq_apply, W, dite_eq_left hk]
  have hW_sub : ∀ j : Fin n, W j.val =
      armaNoiseFin a c s j ω - (c - a) * (a ^ j.val * s +
        ∑ r ∈ Finset.range j.val, a ^ (j.val - 1 - r) *
          (if hr : r < n then armaNoiseFin a c s ⟨r, hr⟩ ω else 0)) := by
    intro j
    have h1 := w_eq_armaNoise_sub a c s W j.val
    rw [hV_nat j.val j.isLt] at *
    rw [h1]; congr 2; congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := lt_trans (Finset.mem_range.mp hr) j.isLt
    rw [dite_eq_left hrn, hV_nat r hrn]
  have h_w_sum : ∑ j ∈ Finset.range t.val, φW t.val j * W j =
      (∑ r : Fin n, (if r.val < t.val then
          (φW t.val r.val - (c - a) * ∑ j : Fin n,
            if r.val < j.val ∧ j.val < t.val then φW t.val j.val * a ^ (j.val - 1 - r.val) else 0)
        else 0) * armaNoiseFin a c s r ω) -
        (c - a) * (∑ j : Fin n, if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s := by
    have hrange_w : ∑ j ∈ Finset.range t.val, φW t.val j * W j =
        ∑ j : Fin n, (if j.val < t.val then φW t.val j.val * W j.val else 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < t.val then φW t.val j * W j else 0) n,
        ← Finset.sum_filter, show (Finset.range n).filter (· < t.val) = Finset.range t.val by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega]
    rw [hrange_w]
    have hstep1 : ∑ j : Fin n, (if j.val < t.val then φW t.val j.val * W j.val else 0) =
        ∑ j : Fin n, (if j.val < t.val then φW t.val j.val * armaNoiseFin a c s j ω else 0) -
        (c - a) * (∑ j : Fin n, if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s -
        (c - a) * ∑ j : Fin n, ∑ r : Fin n,
          (if r.val < j.val ∧ j.val < t.val then
            φW t.val j.val * a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0) := by
      have hterm : ∀ j : Fin n, (if j.val < t.val then φW t.val j.val * W j.val else 0) =
          (if j.val < t.val then φW t.val j.val * armaNoiseFin a c s j ω else 0) -
          (c - a) * (if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s -
          (c - a) * ∑ r : Fin n, (if r.val < j.val ∧ j.val < t.val then
            φW t.val j.val * a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0) := by
        intro j
        by_cases hj : j.val < t.val
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hW_sub j]
          have hfin_r : ∑ r ∈ Finset.range j.val, a ^ (j.val - 1 - r) *
              (if hr : r < n then armaNoiseFin a c s ⟨r, hr⟩ ω else 0) =
              ∑ r : Fin n, if r.val < j.val then
                a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0 := by
            let g : ℕ → ℝ := fun r ↦ if r < j.val then a ^ (j.val - 1 - r) *
              (if hr : r < n then armaNoiseFin a c s ⟨r, hr⟩ ω else 0) else 0
            have h1 : (∑ r : Fin n, if r.val < j.val then
                a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0) =
                ∑ r : Fin n, g r.val :=
              Finset.sum_congr rfl fun r _ ↦ by simp [g, r.isLt]
            rw [h1, Fin.sum_univ_eq_sum_range g n]
            dsimp only [g]
            rw [← Finset.sum_filter,
              show (Finset.range n).filter (· < j.val) = Finset.range j.val by
                ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := j.isLt; omega]
          rw [hfin_r]
          have hmul : ∑ r : Fin n, (if r.val < j.val ∧ j.val < t.val then
              φW t.val j.val * a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0) =
              φW t.val j.val * ∑ r : Fin n, if r.val < j.val then
                a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [hj]; split_ifs <;> ring
          rw [hmul]; ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hfac_s : (∑ x : Fin n, ((c - a) * if x.val < t.val then φW t.val x.val * a ^ x.val
          else 0) * s) =
          (c - a) * (∑ x : Fin n, if x.val < t.val then φW t.val x.val * a ^ x.val else 0) * s := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac_s]
    rw [hstep1, Finset.sum_comm]
    have hswap : ∑ r : Fin n, ∑ j : Fin n,
        (if r.val < j.val ∧ j.val < t.val then
          φW t.val j.val * a ^ (j.val - 1 - r.val) * armaNoiseFin a c s r ω else 0) =
        ∑ r : Fin n, (if r.val < t.val then (∑ j : Fin n,
          if r.val < j.val ∧ j.val < t.val then φW t.val j.val * a ^ (j.val - 1 - r.val) else 0) *
          armaNoiseFin a c s r ω else 0) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r.val < t.val
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
        exact Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (lt_trans h1 h2) hr
    rw [hswap]
    have hcomb :
        ∑ r : Fin n, (if r.val < t.val then φW t.val r.val * armaNoiseFin a c s r ω else 0) -
        (c - a) * ∑ r : Fin n, (if r.val < t.val then (∑ j : Fin n,
          if r.val < j.val ∧ j.val < t.val then φW t.val j.val * a ^ (j.val - 1 - r.val) else 0) *
          armaNoiseFin a c s r ω else 0) =
        ∑ r : Fin n, (if r.val < t.val then (φW t.val r.val - (c - a) * ∑ j : Fin n,
          if r.val < j.val ∧ j.val < t.val then φW t.val j.val * a ^ (j.val - 1 - r.val) else 0)
          else 0) * armaNoiseFin a c s r ω := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    linarith
  have h_z_sum : cpZBar t (kfToCPMap a c kW lamSeq kZSeq ω) =
      zFin t ω + lamSeq t.val * ∑ j ∈ Finset.range t.val, φZ t.val j * Z j := by
    have hz_eval : cpZBar t (kfToCPMap a c kW lamSeq kZSeq ω) =
        ∑ j : Fin n, (if t = j then (1 : ℝ) else
          if j.val < t.val then lamSeq t.val * φZ t.val j.val else 0) * zFin j ω := by
      simp only [cpZBar_apply, kfToCPMap, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rfl
    rw [hz_eval]
    have h1 : ∀ j : Fin n,
        (if t = j then (1 : ℝ) else if j.val < t.val then lamSeq t.val * φZ t.val j.val else 0) *
          zFin j ω =
        (if j = t then zFin t ω else 0) +
          (if j.val < t.val then lamSeq t.val * (φZ t.val j.val * zFin j ω) else 0) := by
      intro j
      rcases lt_trichotomy j.val t.val with hlt | heq | hgt
      · have hne : j ≠ t := Fin.ne_of_val_ne hlt.ne
        simp [hne, hne.symm, hlt, mul_assoc]
      · have hjt : j = t := Fin.ext heq; subst hjt; simp
      · have hne : j ≠ t := Fin.ne_of_val_ne hgt.ne'
        simp [hne, hne.symm, not_lt.mpr hgt.le]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    have hrange_z : ∑ j ∈ Finset.range t.val, φZ t.val j * Z j =
        ∑ j : Fin n, (if j.val < t.val then φZ t.val j.val * zFin j ω else 0) := by
      let gz : ℕ → ℝ := fun j ↦ if j < t.val then φZ t.val j * Z j else 0
      have h1z : (∑ j : Fin n, if j.val < t.val then φZ t.val j.val * zFin j ω else 0) =
          ∑ j : Fin n, gz j.val :=
        Finset.sum_congr rfl fun j _ ↦ by simp [gz, Z]
      rw [h1z, Fin.sum_univ_eq_sum_range gz n]
      dsimp only [gz]
      rw [← Finset.sum_filter,
        show (Finset.range n).filter (· < t.val) = Finset.range t.val by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := t.isLt; omega]
    rw [hrange_z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> ring
  simp only [cpInput_apply, kfToCPInput, Matrix.of_apply, cpNoise_comp_kfToCPMap]
  rw [h_z_sum, kfInputFin_apply, hE, Finset.sum_add_distrib, mul_add, h_w_sum, Finset.mul_sum]
  have hgam : ∑ r : Fin n, (if r.val < t.val then lamSeq t.val * (φW t.val r.val - (c - a) *
      ∑ j : Fin n, if r.val < j.val ∧ j.val < t.val then
        φW t.val j.val * a ^ (j.val - 1 - r.val) else 0) else 0) * armaNoiseFin a c s r ω =
      lamSeq t.val * ∑ r : Fin n, (if r.val < t.val then (φW t.val r.val - (c - a) *
        ∑ j : Fin n, if r.val < j.val ∧ j.val < t.val then
          φW t.val j.val * a ^ (j.val - 1 - r.val) else 0) else 0) * armaNoiseFin a c s r ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have hs_fac : (∑ j : Fin n, -lamSeq t.val * (c - a) *
      if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s =
      -(lamSeq t.val * ((c - a) *
        (∑ j : Fin n, if j.val < t.val then φW t.val j.val * a ^ j.val else 0) * s)) := by
    rw [← Finset.mul_sum]; ring
  rw [hgam, hs_fac]
  simp only [φW, φZ]
  ring

/-- Every sequential Kalman policy `(lamSeq, kZSeq)` (`∀ k, 0 ≤ kZSeq k`) embeds into a
Cover–Pombra policy `inp := kfToCPInput n a c s kW lamSeq kZSeq` with identical power and
identical mutual information (`seq_le_cp`). -/
theorem seq_le_cp {n : ℕ} {a c : ℝ} (s : ℝ) {kW : ℝ} (hkW : 0 < kW)
    {lamSeq kZSeq : ℕ → ℝ} (hkZ : ∀ k, 0 ≤ kZSeq k) :
    cpPower n a c s kW (kfToCPInput n a c s kW lamSeq kZSeq) = seqPower n a c kW lamSeq kZSeq ∧
      cpMutualInfo n a c s kW (kfToCPInput n a c s kW lamSeq kZSeq) =
        seqInfo a c kW n lamSeq kZSeq := by
  let inp := kfToCPInput n a c s kW lamSeq kZSeq
  let Φ := kfToCPMap (n := n) a c kW lamSeq kZSeq
  have hmap : (seqProb n kW kZSeq).map Φ = cpProb n kW inp.covZ := map_kfToCPMap hkW.le hkZ
  have hcont_w : ∀ t : Fin n, Continuous (cpW (n := n) t) := fun t ↦
    (continuous_apply t).comp continuous_fst
  have hcont_z : ∀ t : Fin n, Continuous (cpZBar (n := n) t) := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) t).comp continuous_snd
  have hcont_state : ∀ k (t : Fin n), Continuous fun ω : OmegaCP n ↦
      armaStateSeq s c (fun j ↦ if h : j < n then cpW ⟨j, h⟩ ω else 0) k := by
    intro k
    induction k with
    | zero => intro _; exact continuous_const
    | succ k ih =>
        intro t
        simp only [armaStateSeq_succ]
        refine Continuous.add (continuous_const.mul (ih t)) ?_
        by_cases hk : k < n
        · simp only [dite_eq_left hk]; exact hcont_w ⟨k, hk⟩
        · simp only [dite_eq_right hk]; exact continuous_const
  have hcont_noise : ∀ t : Fin n, Continuous (cpNoise (n := n) a c s t) := fun t ↦ by
    change Continuous fun ω : OmegaCP n ↦
      (c - a) * armaStateSeq s c (fun k ↦ if h : k < n then cpW ⟨k, h⟩ ω else 0) t.val + cpW t ω
    exact (continuous_const.mul (hcont_state t.val t)).add (hcont_w t)
  have hcont_input : ∀ t : Fin n, Continuous (cpInput (n := n) a c s inp t) := fun t ↦ by
    change Continuous fun ω : OmegaCP n ↦
      (∑ j : Fin n, inp.Γ t j * cpNoise a c s j ω) + inp.mean t + cpZBar t ω
    have hsum : Continuous fun ω : OmegaCP n ↦ ∑ j : Fin n, inp.Γ t j * cpNoise a c s j ω := by
      fun_prop
    exact (hsum.add continuous_const).add (hcont_z t)
  have hpow : cpPower n a c s kW inp = seqPower n a c kW lamSeq kZSeq := by
    rw [← seqPower_eq_avg_integral_sq hkW hkZ, cpPower_apply, one_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcont : Continuous fun ω : OmegaCP n ↦ (cpInput a c s inp t ω) ^ 2 :=
      (hcont_input t).pow 2
    rw [← hmap, integral_map Φ.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1; ext ω; rw [cpInput_comp_kfToCPMap]
  have hinfo : cpMutualInfo n a c s kW inp = seqInfo a c kW n lamSeq kZSeq := by
    rw [cpMutualInfo_def, ← hmap]
    have hmy : ((seqProb n kW kZSeq).map Φ).map
          (WithLp.toLp 2 ∘ fun ω t ↦ cpOutput a c s inp t ω) =
        (seqProb n kW kZSeq).map
          (WithLp.toLp 2 ∘ fun ω t ↦ kfOutputFin a c s kW lamSeq kZSeq t ω) := by
      have hm1 : Measurable (WithLp.toLp 2 ∘ fun ω : OmegaCP n ↦ fun t : Fin n ↦
          cpOutput a c s inp t ω) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
          (measurable_pi_iff.mpr fun t ↦ ?_)
        exact ((hcont_input t).add (hcont_noise t)).measurable
      rw [Measure.map_map hm1 Φ.continuous.measurable]
      congr 1; ext ω t
      change cpInput a c s inp t (Φ ω) + cpNoise a c s t (Φ ω) =
        kfInputFin a c kW lamSeq kZSeq t ω + armaNoiseFin a c s t ω
      rw [cpInput_comp_kfToCPMap, cpNoise_comp_kfToCPMap]
    have hmv : ((seqProb n kW kZSeq).map Φ).map (WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω) =
        (seqProb n kW kZSeq).map (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω) := by
      have hm2 : Measurable (WithLp.toLp 2 ∘ fun ω : OmegaCP n ↦ fun t : Fin n ↦
          cpNoise a c s t ω) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.measurable.comp
          (measurable_pi_iff.mpr fun t ↦ ?_)
        exact (hcont_noise t).measurable
      rw [Measure.map_map hm2 Φ.continuous.measurable]
      have hfn_eq : ((WithLp.toLp 2 ∘ fun ω t ↦ cpNoise a c s t ω) ∘ Φ) =
          (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω) := by
        ext ω t; exact cpNoise_comp_kfToCPMap a c s kW lamSeq kZSeq t ω
      rw [hfn_eq]
    rw [hmy, hmv, diffEntropy_kfOutputFin_sub_armaNoiseFin s hkW hkZ, EReal.toReal_coe]
  exact ⟨hpow, hinfo⟩

end AchievabilityEmbedding

/-! ### 5. Uniform finite-horizon bounds and Theorem 1 capacity equivalence -/

section EquivalenceTheorem

/-- Policy-independent Riccati variance upper bound sequence
$B_0 = 0$, $B_{k+1} = c^2 B_k + K_W$. -/
noncomputable def dreUpperBound (c kW : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => c ^ 2 * dreUpperBound c kW k + kW

/-- Base case $B_0 = 0$ of `dreUpperBound`. -/
@[simp, grind =]
theorem dreUpperBound_zero (c kW : ℝ) : dreUpperBound c kW 0 = 0 := rfl

/-- Step equation $B_{k+1} = c^2 B_k + K_W$ of `dreUpperBound`. -/
@[simp, grind =]
theorem dreUpperBound_succ (c kW : ℝ) (k : ℕ) :
    dreUpperBound c kW (k + 1) = c ^ 2 * dreUpperBound c kW k + kW := rfl

private lemma dreUpperBound_nonneg (c : ℝ) {kW : ℝ} (hkW : 0 ≤ kW) (k : ℕ) :
    0 ≤ dreUpperBound c kW k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => unfold dreUpperBound; positivity

/-- Upper bound on the time-varying Kalman error variance `dreSeq a c kW 0 lamSeq kZSeq k`
independent of the feedback and innovation parameters `(lamSeq, kZSeq)`. -/
theorem dreSeq_le_bound {a c kW : ℝ} (hkW : 0 < kW) {lamSeq kZSeq : ℕ → ℝ}
    (hkZ : ∀ k, 0 ≤ kZSeq k) (k : ℕ) :
    dreSeq a c kW 0 lamSeq kZSeq k ≤ dreUpperBound c kW k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [dreSeq_succ, dreStep_apply, dreUpperBound_succ]
      have hK : 0 ≤ dreSeq a c kW 0 lamSeq kZSeq k := dreSeq_nonneg hkW le_rfl hkZ k
      have hI : 0 < innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) :=
        innovVar_pos hkW hK (hkZ k)
      have hq : 0 ≤ (kW + c * dreSeq a c kW 0 lamSeq kZSeq k * (lamSeq k + c - a)) ^ 2 /
          innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) :=
        div_nonneg (sq_nonneg _) hI.le
      nlinarith [sq_nonneg c]

/-- Uniform upper bound on `seqInfo` under an average power constraint `seqPower ≤ κ`. -/
theorem seqInfo_le_bound {n : ℕ} {a c kW κ : ℝ} (hkW : 0 < kW) (_hκ : 0 ≤ κ)
    {lamSeq kZSeq : ℕ → ℝ} (hkZ : ∀ k, 0 ≤ kZSeq k) (hpow : seqPower n a c kW lamSeq kZSeq ≤ κ) :
    seqInfo a c kW n lamSeq kZSeq ≤
      (1 / 2 : ℝ) * ∑ t : Fin n,
        Real.log ((2 * (n : ℝ) * κ + 2 * (c - a) ^ 2 * dreUpperBound c kW t.val + kW) / kW) := by
  rw [seqInfo_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hK : 0 ≤ dreSeq a c kW 0 lamSeq kZSeq t.val := dreSeq_nonneg hkW le_rfl hkZ t.val
  have hterm : lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val ≤
      (n : ℝ) * κ := by
    have hsum : lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val + kZSeq t.val ≤
        ∑ j : Fin n, (lamSeq j.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq j.val + kZSeq j.val) :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ lamSeq j.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq j.val + kZSeq j.val)
        (fun j _ ↦ add_nonneg (mul_nonneg (sq_nonneg _) (dreSeq_nonneg hkW le_rfl hkZ j.val))
          (hkZ j.val))
        (Finset.mem_univ t)
    rw [seqPower_apply] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    exact hsum.trans hmul
  have hlamK : lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val ≤ (n : ℝ) * κ := by
    linarith [hkZ t.val]
  have hkZt : kZSeq t.val ≤ (n : ℝ) * κ := by
    linarith [mul_nonneg (sq_nonneg (lamSeq t.val)) hK]
  have hI_pos : 0 < innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val)
      (kZSeq t.val) := innovVar_pos hkW hK (hkZ t.val)
  have hsq_lam : (lamSeq t.val + c - a) ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val ≤
      2 * lamSeq t.val ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val +
        2 * (c - a) ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val := by
    nlinarith [sq_nonneg (lamSeq t.val - (c - a)), hK]
  have hI_le : innovVar a c kW (dreSeq a c kW 0 lamSeq kZSeq t.val) (lamSeq t.val) (kZSeq t.val) ≤
      2 * (n : ℝ) * κ + 2 * (c - a) ^ 2 * dreUpperBound c kW t.val + kW := by
    rw [innovVar_apply]
    have h2 : dreSeq a c kW 0 lamSeq kZSeq t.val ≤ dreUpperBound c kW t.val :=
      dreSeq_le_bound hkW hkZ t.val
    have h3 : 2 * (c - a) ^ 2 * dreSeq a c kW 0 lamSeq kZSeq t.val ≤
        2 * (c - a) ^ 2 * dreUpperBound c kW t.val :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  exact Real.log_le_log (div_pos hI_pos hkW) (div_le_div_of_nonneg_right hI_le hkW.le)

/-- **Theorem 1 (Equivalence of Cover–Pombra and Sequential $n$-FTFI Capacity)**:
for any block length `n : ℕ`, $\mathrm{ARMA}(a,c)$ parameters $a, c \in \mathbb{R}$, initial noise
state $s \in \mathbb{R}$, innovation variance $K_W > 0$, and power budget $\kappa \ge 0$, the
Cover–Pombra $n$-block feedback capacity $C_n(\kappa, s)$ equals the sequential Kalman-filter
$n$-FTFI capacity (`nFTFICapacity n a c kW κ`). -/
theorem coverPombraCapacity_eq_nFTFICapacity (n : ℕ) (a c s : ℝ) {kW κ : ℝ} (hkW : 0 < kW)
    (hκ : 0 ≤ κ) :
    coverPombraCapacity n a c s kW κ = nFTFICapacity n a c kW κ := by
  let S_cp : Set ℝ :=
    {I : ℝ | ∃ inp : CPInput n, cpPower n a c s kW inp ≤ κ ∧ I = cpMutualInfo n a c s kW inp}
  let S_seq : Set ℝ :=
    {I : ℝ | ∃ lamSeq kZSeq : ℕ → ℝ, (∀ t, 0 ≤ kZSeq t) ∧
      seqPower n a c kW lamSeq kZSeq ≤ κ ∧ I = seqInfo a c kW n lamSeq kZSeq}
  let U : ℝ := (1 / 2 : ℝ) * ∑ t : Fin n,
    Real.log ((2 * (n : ℝ) * κ + 2 * (c - a) ^ 2 * dreUpperBound c kW t.val + kW) / kW)
  have hS_seq_ne : S_seq.Nonempty :=
    ⟨seqInfo a c kW n (fun _ ↦ 0) (fun _ ↦ 0), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl,
      by simp [seqPower_apply, hκ], rfl⟩
  have hS_seq_bdd : BddAbove S_seq :=
    ⟨U, fun I ⟨lamSeq, kZSeq, hkZ, hpow, hI⟩ ↦ hI ▸ seqInfo_le_bound hkW hκ hkZ hpow⟩
  have hS_cp_ne : S_cp.Nonempty := by
    obtain ⟨hpow0, hinfo0⟩ := seq_le_cp (n := n) (a := a) (c := c) s hkW
      (lamSeq := fun _ ↦ 0) (kZSeq := fun _ ↦ 0) (fun _ ↦ le_rfl)
    have hpow_le : cpPower n a c s kW (kfToCPInput n a c s kW (fun _ ↦ 0) (fun _ ↦ 0)) ≤ κ := by
      rw [hpow0]
      simp [seqPower_apply, hκ]
    exact ⟨seqInfo a c kW n (fun _ ↦ 0) (fun _ ↦ 0),
      kfToCPInput n a c s kW (fun _ ↦ 0) (fun _ ↦ 0), hpow_le, hinfo0.symm⟩
  have hS_cp_bdd : BddAbove S_cp := by
    refine ⟨U, fun I ⟨inp, hpow, hI⟩ ↦ ?_⟩
    obtain ⟨lamSeq, kZSeq, hkZ, hpow_le, hent⟩ := cp_le_seq s hkW inp
    have heq_I : I = seqInfo a c kW n lamSeq kZSeq := by
      rw [hI, cpMutualInfo_def, hent, EReal.toReal_coe]
    rw [heq_I]
    exact seqInfo_le_bound hkW hκ hkZ (hpow_le.trans hpow)
  apply le_antisymm
  · refine csSup_le hS_cp_ne fun I ⟨inp, hpow, hI⟩ ↦ ?_
    obtain ⟨lamSeq, kZSeq, hkZ, hpow_le, hent⟩ := cp_le_seq s hkW inp
    have heq_I : I = seqInfo a c kW n lamSeq kZSeq := by
      rw [hI, cpMutualInfo_def, hent, EReal.toReal_coe]
    rw [heq_I]
    exact le_csSup hS_seq_bdd ⟨lamSeq, kZSeq, hkZ, hpow_le.trans hpow, rfl⟩
  · refine csSup_le hS_seq_ne fun I ⟨lamSeq, kZSeq, hkZ, hpow, hI⟩ ↦ ?_
    obtain ⟨hpow_eq, hinfo_eq⟩ := seq_le_cp s hkW (lamSeq := lamSeq) (kZSeq := kZSeq) hkZ
    exact le_csSup hS_cp_bdd ⟨kfToCPInput n a c s kW lamSeq kZSeq, hpow_eq.le.trans hpow,
      hI.trans hinfo_eq.symm⟩

/-- Independence of the Cover–Pombra $n$-block feedback capacity $C_n(\kappa, s)$ from the initial
noise state $S_0 = s$. -/
theorem coverPombraCapacity_indep_initState (n : ℕ) (a c s₁ s₂ : ℝ) {kW κ : ℝ} (hkW : 0 < kW)
    (hκ : 0 ≤ κ) :
    coverPombraCapacity n a c s₁ kW κ = coverPombraCapacity n a c s₂ kW κ := by
  rw [coverPombraCapacity_eq_nFTFICapacity n a c s₁ hkW hκ,
    coverPombraCapacity_eq_nFTFICapacity n a c s₂ hkW hκ]

end EquivalenceTheorem

end Papers.arxiv_2106_04969

