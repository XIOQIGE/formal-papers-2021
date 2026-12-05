module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.BlockAdjacencyWoodbury

/-!
# Self-Consistent Variance Concentration for Block Resolvent Traces (`arXiv:2103.03204v1`)

This module proves `Lemma 4.3` (`main.tex` lines 976–1028): for sufficiently large
spectral height `η₀ > 0` and every `z : ℂ` with `η₀ ≤ z.im`, the maximum variance
`sup_{p, q} Var(tr(Q^{pq} G_r(z)))` of the block resolvent traces converges to `0` as `r → ∞`.

## Main declarations

* `Papers.«arxiv-2103.03204».blockUnitVec_bilinear_mean_and_var`: mean and variance bound for
  quadratic/bilinear forms `(X₁, M₀ X₂)` of independent isotropic block embeddings.
* `tendsto_sup_integral_norm_trace_blockCrossCov_mul_inv_blockAdjacencyMatrix`:
  `Lemma 4.3` (`sup_{p, q} Var(tr(Q^{pq} G_r(z))) → 0` at large `Im z`).

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `Lemma 4.3`,
  `Eq. (4.11)`, `Eq. (4.12)`, `Eq. (4.15)`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

section BlockTraceVariance

/-- Elementary `L²` triangle inequality `E[‖f + g‖²] ≤ 2 E[‖f‖²] + 2 E[‖g‖²]`. -/
theorem integral_norm_add_sq_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfgi := (memLp_two_iff_integrable_sq_norm (hf.add hg).aestronglyMeasurable).mp (hf.add hg)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hfi.const_mul 2) (hgi.const_mul 2)]
  refine integral_mono hfgi ((hfi.const_mul 2).add (hgi.const_mul 2)) fun ω ↦ ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Elementary `L²` difference bound `E[‖f - g‖²] ≤ 2 E[‖f‖²] + 2 E[‖g‖²]`. -/
theorem integral_norm_sub_sq_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  simpa [sub_eq_add_neg] using integral_norm_add_sq_le_two_mul hf hg.neg

/-- `L²` optimality of the mean: `E[‖Z - E[Z]‖²] ≤ E[‖Z - c‖²]` for any constant `c : ℂ`. -/
theorem integral_norm_sub_mean_sq_le_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) (c : ℂ) :
    ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖Z ω - c‖ ^ 2 ∂P := by
  let m := ∫ ω', Z ω' ∂P
  have hint : Integrable Z P := hZ.integrable one_le_two
  have hZm : MemLp (fun ω ↦ Z ω - m) 2 P := hZ.sub (memLp_const m)
  have h1 := (memLp_two_iff_integrable_sq_norm hZm.aestronglyMeasurable).mp hZm
  have hint_mc : Integrable (fun ω ↦ (Z ω - m) * star (m - c)) P :=
    (hint.sub (integrable_const m)).mul_const (star (m - c))
  have hre : Integrable (fun ω ↦ ((Z ω - m) * star (m - c)).re) P :=
    Complex.reCLM.integrable_comp hint_mc
  have hcross : ∫ ω, ((Z ω - m) * star (m - c)).re ∂P = 0 := by
    change ∫ ω, Complex.reCLM ((Z ω - m) * star (m - c)) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm hint_mc,
      integral_mul_const, integral_sub hint (integrable_const m), integral_const, probReal_univ]
    simp [m]
  have hpt (ω : Ω) : ‖Z ω - c‖ ^ 2 =
      ‖Z ω - m‖ ^ 2 + 2 * ((Z ω - m) * star (m - c)).re + ‖m - c‖ ^ 2 := by
    have hsplit : Z ω - c = (Z ω - m) + (m - c) := by ring
    rw [hsplit, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add]; simp only [starRingEnd_apply]; ring
  have h12 : Integrable (fun x ↦ ‖Z x - m‖ ^ 2 + 2 * ((Z x - m) * star (m - c)).re) P :=
    h1.add (hre.const_mul 2)
  rw [integral_congr_ae (.of_forall hpt),
    integral_add h12 (integrable_const _),
    integral_add h1 (hre.const_mul 2), integral_const_mul, hcross, integral_const, probReal_univ]
  simp only [one_smul]; linarith [sq_nonneg ‖m - c‖]

/-- Variance bound for a product of two bounded `L²` complex random variables. -/
theorem integral_norm_mul_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {B : ℝ}
    (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B) (hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B) :
    ∫ ω, ‖X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P‖ ^ 2 ∂P ≤
      2 * B ^ 2 * (∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P +
        ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P) := by
  have hB : 0 ≤ B := let ⟨_, h⟩ := hX_bdd.exists; (norm_nonneg _).trans h
  have hXY : MemLp (fun ω ↦ X ω * Y ω) 2 P :=
    (hY.norm.const_mul B).mono' (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
      (hX_bdd.mono fun ω hω ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  let mX := ∫ ω', X ω' ∂P
  let mY := ∫ ω', Y ω' ∂P
  have hmX : ‖mX‖ ≤ B := (norm_integral_le_integral_norm X).trans
    ((integral_mono_ae (hX.integrable one_le_two).norm
      (integrable_const B) hX_bdd).trans_eq (by simp))
  have hXm : MemLp (fun ω ↦ X ω - mX) 2 P := hX.sub (memLp_const mX)
  have hYm : MemLp (fun ω ↦ Y ω - mY) 2 P := hY.sub (memLp_const mY)
  have hm1 : MemLp (fun ω ↦ (X ω - mX) * Y ω) 2 P :=
    (hXm.norm.const_mul B).mono' (hXm.aestronglyMeasurable.mul hY.aestronglyMeasurable)
      (hY_bdd.mono fun ω hω ↦ by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have hm2 : MemLp (fun ω ↦ mX * (Y ω - mY)) 2 P := hYm.const_mul mX
  have h1_le : ∫ ω, ‖(X ω - mX) * Y ω‖ ^ 2 ∂P ≤ B ^ 2 * ∫ ω, ‖X ω - mX‖ ^ 2 ∂P := by
    have h1 := (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1
    have hi := (memLp_two_iff_integrable_sq_norm hXm.aestronglyMeasurable).mp hXm
    refine (integral_mono_ae h1 (hi.const_mul (B ^ 2)) (hY_bdd.mono fun ω hω ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    dsimp only; rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω 2) (sq_nonneg _)
  have h2_le : ∫ ω, ‖mX * (Y ω - mY)‖ ^ 2 ∂P ≤ B ^ 2 * ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P := by
    have h2 := (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
    have hi := (memLp_two_iff_integrable_sq_norm hYm.aestronglyMeasurable).mp hYm
    refine (integral_mono_ae h2 (hi.const_mul (B ^ 2)) (.of_forall fun ω ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    dsimp only; rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hmX 2) (sq_nonneg _)
  have hsplit : (fun ω ↦ ‖X ω * Y ω - mX * mY‖ ^ 2) =
      fun ω ↦ ‖(X ω - mX) * Y ω + mX * (Y ω - mY)‖ ^ 2 :=
    funext fun ω ↦ congrArg (‖·‖ ^ 2) (by ring)
  calc
    ∫ ω, ‖X ω * Y ω - ∫ ω', X ω' * Y ω' ∂P‖ ^ 2 ∂P
        ≤ ∫ ω, ‖X ω * Y ω - mX * mY‖ ^ 2 ∂P := integral_norm_sub_mean_sq_le_const hXY (mX * mY)
    _ = ∫ ω, ‖(X ω - mX) * Y ω + mX * (Y ω - mY)‖ ^ 2 ∂P :=
          integral_congr_ae (.of_forall (congr_fun hsplit))
    _ ≤ 2 * ∫ ω, ‖(X ω - mX) * Y ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖mX * (Y ω - mY)‖ ^ 2 ∂P :=
          integral_norm_add_sq_le_two_mul hm1 hm2
    _ ≤ 2 * (B ^ 2 * ∫ ω, ‖X ω - mX‖ ^ 2 ∂P) + 2 * (B ^ 2 * ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P) := by gcongr
    _ = 2 * B ^ 2 * (∫ ω, ‖X ω - mX‖ ^ 2 ∂P + ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P) := by ring

/-- `L²` integrability of `ω ↦ tr(Q^{pq} M₀(ω))` for a uniformly bounded `AEMeasurable` matrix. -/
theorem blockTrace_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ} (hD : 1 ≤ D) (p q : Fin R)
    {M₀ : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ} (hM₀ : AEMeasurable M₀ P)
    {B : ℝ} (hB : ∀ ω, ‖M₀ ω‖ ≤ B) :
    MemLp (fun ω ↦ (blockCrossCovℂ D p q * M₀ ω).trace) 2 P := by
  have hmeas : Measurable (fun M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ ↦
      (blockCrossCovℂ D p q * M).trace) :=
    Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul Matrix.measurable_apply
  exact MemLp.of_bound (hmeas.comp_aemeasurable hM₀).aestronglyMeasurable B
    (.of_forall fun ω ↦ (norm_trace_blockCrossCovℂ_mul_le hD p q (M₀ ω)).trans (hB ω))

/-- `AEMeasurable` of bilinear forms `(blockUnitVec k₁ (u ω), M ω *ᵥ blockUnitVec k₂ (u ω))`. -/
theorem aemeasurable_dotProduct_mulVec_blockUnitVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R D : ℕ} (k₁ k₂ : Fin R) {u : Ω → Fin D → ℝ} (hu : AEMeasurable u P)
    {M : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω ↦
      vecOfReal (blockUnitVec k₁ (u ω)) ⬝ᵥ (M ω *ᵥ vecOfReal (blockUnitVec k₂ (u ω)))) P := by
  simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, blockUnitVec_apply, Finset.mul_sum]
  refine Finset.aemeasurable_fun_sum Finset.univ fun (i : Fin R × Fin D) _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun (j : Fin R × Fin D) _ ↦ ?_
  exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
    (aemeasurable_const.mul ((measurable_pi_apply i.2).comp_aemeasurable hu))).mul
    (((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hM).mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        (aemeasurable_const.mul ((measurable_pi_apply j.2).comp_aemeasurable hu))))

/-- Independence of the leave-one-out resolvent `G^{(a)}` from the pair vector `v_a`. -/
theorem indepFun_eraseResolvent_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ} {ξ : UpperPair R → Ω → ℝ}
    (hξ : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv : ∀ b, AEMeasurable (v b) P) (hiv : iIndepFun v P)
    (hξv : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ v b ω) P)
    (a : UpperPair R) (z : ℂ) :
    IndepFun (fun ω ↦
      ((symmetricRankTwoSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map
        Complex.ofReal - z • 1)⁻¹) (v a) P := by
  have hiZ := iIndepFun_pair_of_indepFun hξ hiξ hv hiv hξv
  have h1 := iIndepFun_indepFun_erase (fun b ↦ (hξ b).prodMk (hv b)) hiZ.1 a
    (measurable_eraseResolventOfTuple (D := D) a z)
  rw [show (fun ω ↦
      ((symmetricRankTwoSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map
        Complex.ofReal - z • 1)⁻¹) =
      eraseResolventOfTuple (D := D) a z ∘
        fun ω (b : {b : UpperPair R // b ≠ a}) ↦ (ξ b.1 ω, v b.1 ω) from
    funext fun ω ↦ (eraseResolventOfTuple_apply (fun b ↦ ξ b ω) (fun b ↦ v b ω) a z).symm]
  exact h1.comp measurable_id measurable_snd

private lemma blockTraceVar_erase_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ} (hD : 1 ≤ D) (p q : Fin R)
    {ξ : UpperPair R → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv : ∀ b, AEMeasurable (v b) P)
    (a : UpperPair R) {C₀ η₀ : ℝ} (hC₀ : 0 ≤ C₀) (hη₀ : 1 ≤ η₀)
    (hbdd : ∀ᵐ ω ∂P, |ξ a ω| ≤ 1 ∧ ‖WithLp.toLp 2 (v a ω)‖ ^ 2 ≤ C₀)
    {z : ℂ} (hz : η₀ ≤ z.im) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹
    let G₀ : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((symmetricRankTwoSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map
        Complex.ofReal - z • 1)⁻¹
    let Z : Ω → ℂ := fun ω ↦ (blockCrossCovℂ D p q * G ω).trace
    let Z₀ : Ω → ℂ := fun ω ↦ (blockCrossCovℂ D p q * G₀ ω).trace
    (∀ᵐ ω ∂P, ‖(Z ω - ∫ ω', Z ω' ∂P) - (Z₀ ω - ∫ ω', Z₀ ω' ∂P)‖ ≤
      4 * C₀ / ((D : ℝ) * η₀ ^ 2)) ∧
    ∫ ω, ‖Z₀ ω - ∫ ω', Z₀ ω' ∂P‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P +
        2 * (4 * C₀ / ((D : ℝ) * η₀ ^ 2)) ^ 2 := by
  intro G G₀ Z Z₀
  have hz_pos : 0 < z.im := (zero_lt_one.trans_le hη₀).trans_le hz
  have hG_bdd (ω : Ω) : ‖G ω‖ ≤ |z.im|⁻¹ :=
    (isHermitian_blockAdjacencyMatrix _ _).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
  have hG₀_bdd (ω : Ω) : ‖G₀ ω‖ ≤ |z.im|⁻¹ :=
    (isHermitian_symmetricRankTwoSumErase _ _ _ a).map_ofReal.l2_opNorm_inv_sub_smul_one_le
      hz_pos.ne'
  have hZ : MemLp Z 2 P := blockTrace_memLp hD p q (aemeasurable_inv_blockAdjacency hξ hv z) hG_bdd
  have hZ₀ : MemLp Z₀ 2 P :=
    blockTrace_memLp hD p q (aemeasurable_inv_blockAdjacencyErase hξ hv a z) hG₀_bdd
  have hdiff_pt : ∀ᵐ ω ∂P, ‖Z ω - Z₀ ω‖ ≤ 2 * C₀ / ((D : ℝ) * η₀ ^ 2) := by
    filter_upwards [hbdd] with ω ⟨hξω, hvω⟩
    have h1 : ‖Z ω - Z₀ ω‖ ≤ 2 * |ξ a ω| * C₀ / ((D : ℝ) * z.im ^ 2) := by
      simpa only [Z, Z₀, G, G₀, ← Matrix.trace_sub, ← Matrix.mul_sub] using
        norm_trace_blockCrossCovℂ_mul_resolvent_sub_erase_le hD p q
          (fun b ↦ ξ b ω) (fun b ↦ v b ω) a hvω hz_pos.ne'
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hnum : 2 * |ξ a ω| * C₀ ≤ 2 * C₀ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξω zero_le_two) hC₀; linarith
    have hden : (D : ℝ) * η₀ ^ 2 ≤ (D : ℝ) * z.im ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hη₀) hz 2) hD_pos.le
    exact h1.trans (div_le_div₀ (by positivity) hnum (by positivity) hden)
  have hmean_diff : ‖∫ ω', Z ω' ∂P - ∫ ω', Z₀ ω' ∂P‖ ≤ 2 * C₀ / ((D : ℝ) * η₀ ^ 2) := by
    rw [← integral_sub (hZ.integrable one_le_two) (hZ₀.integrable one_le_two)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae ((hZ.sub hZ₀).integrable one_le_two).norm
        (integrable_const _) hdiff_pt).trans_eq (by simp))
  have hae_cen : ∀ᵐ ω ∂P,
      ‖(Z ω - ∫ ω', Z ω' ∂P) - (Z₀ ω - ∫ ω', Z₀ ω' ∂P)‖ ≤ 4 * C₀ / ((D : ℝ) * η₀ ^ 2) := by
    filter_upwards [hdiff_pt] with ω hω
    have hsplit : (Z ω - ∫ ω', Z ω' ∂P) - (Z₀ ω - ∫ ω', Z₀ ω' ∂P) =
        (Z ω - Z₀ ω) - (∫ ω', Z ω' ∂P - ∫ ω', Z₀ ω' ∂P) := by ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add hω hmean_diff).trans_eq (by ring))
  refine ⟨hae_cen, ?_⟩
  let f : Ω → ℂ := fun ω ↦ Z ω - ∫ ω', Z ω' ∂P
  let g : Ω → ℂ := fun ω ↦ (Z₀ ω - ∫ ω', Z₀ ω' ∂P) - (Z ω - ∫ ω', Z ω' ∂P)
  have hf : MemLp f 2 P := hZ.sub (memLp_const _)
  have hg : MemLp g 2 P := (hZ₀.sub (memLp_const _)).sub hf
  have hsq_eq : (fun ω ↦ ‖Z₀ ω - ∫ ω', Z₀ ω' ∂P‖ ^ 2) = fun ω ↦ ‖f ω + g ω‖ ^ 2 :=
    funext fun ω ↦ congrArg (‖·‖ ^ 2) (by dsimp only [f, g]; ring)
  have hg_le : ∫ ω, ‖g ω‖ ^ 2 ∂P ≤ (4 * C₀ / ((D : ℝ) * η₀ ^ 2)) ^ 2 := by
    have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    refine (integral_mono_ae hgi (integrable_const _) (hae_cen.mono fun ω hω ↦ ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    dsimp only [g]; rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  rw [integral_congr_ae (.of_forall (congr_fun hsq_eq))]
  exact (integral_norm_add_sq_le_two_mul hf hg).trans (by gcongr)

/-- Mean and variance bound (`Eq. (4.12)`) for bilinear forms `(X₁, M₀ X₂)` of independent
isotropic block embeddings `X₁ = blockUnitVec i₁ u`, `X₂ = blockUnitVec i₂ u`. -/
theorem blockUnitVec_bilinear_mean_and_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ} (hD : 1 ≤ D) (i₁ i₂ : Fin R) {u : Ω → Fin D → ℝ}
    (hu4 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 4 P)
    (hiso : secondMomentMatrix P u = (D : ℝ)⁻¹ • 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ M : Matrix (Fin D) (Fin D) ℝ, ‖M‖ = 1 →
      variance (fun ω ↦ u ω ⬝ᵥ (M *ᵥ u ω)) P ≤ ε)
    {M₀ : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ} (hM₀_meas : AEMeasurable M₀ P)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hM₀_bdd : ∀ ω, ‖M₀ ω‖ ≤ η₀⁻¹)
    (hind : IndepFun M₀ u P) :
    let X₁ : Ω → Fin R × Fin D → ℝ := fun ω ↦ blockUnitVec i₁ (u ω)
    let X₂ : Ω → Fin R × Fin D → ℝ := fun ω ↦ blockUnitVec i₂ (u ω)
    (∫ ω, vecOfReal (X₁ ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (X₂ ω)) ∂P =
      ∫ ω, (blockCrossCovℂ D i₂ i₁ * M₀ ω).trace ∂P) ∧
    (∫ ω, ‖vecOfReal (X₁ ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (X₂ ω)) -
        ∫ ω', (blockCrossCovℂ D i₂ i₁ * M₀ ω').trace ∂P‖ ^ 2 ∂P ≤
      2 * ε * η₀⁻¹ ^ 2 +
        ∫ ω, ‖(blockCrossCovℂ D i₂ i₁ * M₀ ω).trace -
          ∫ ω', (blockCrossCovℂ D i₂ i₁ * M₀ ω').trace ∂P‖ ^ 2 ∂P) := by
  intro X₁ X₂
  have _ := And.intro hD hη₀
  have hu2 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := hu4.mono_exponent (by norm_num)
  have hX_lp (i : Fin R) : MemLp (fun ω ↦ WithLp.toLp 2 (blockUnitVec i (u ω))) 4 P := by
    refine hu4.norm.mono' ?_ (.of_forall fun ω ↦ by rw [norm_toLp_blockUnitVec])
    have hmeas : Measurable (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (blockUnitVec i x)) := by
      refine (WithLp.measurable_toLp 2 (Fin R × Fin D → ℝ)).comp
        (measurable_pi_iff.2 fun q : Fin R × Fin D ↦ ?_)
      simp only [blockUnitVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
    exact (hmeas.comp_aemeasurable (aemeasurable_of_memLp_toLp hu4)).aestronglyMeasurable
  have hind_pair : IndepFun M₀ (fun ω ↦ (X₁ ω, X₂ ω)) P := by
    let φ : (Fin D → ℝ) → (Fin R × Fin D → ℝ) × (Fin R × Fin D → ℝ) :=
      fun x ↦ (blockUnitVec i₁ x, blockUnitVec i₂ x)
    have hφ : Measurable φ := by
      refine Measurable.prodMk ?_ ?_
      · refine measurable_pi_iff.2 fun q : Fin R × Fin D ↦ ?_
        simp only [blockUnitVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
      · refine measurable_pi_iff.2 fun q : Fin R × Fin D ↦ ?_
        simp only [blockUnitVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
    exact hind.comp measurable_id hφ
  have hcm : (crossMomentMatrix P X₂ X₁).map Complex.ofReal = blockCrossCovℂ D i₂ i₁ := by
    rw [crossMomentMatrix_blockUnitVec i₂ i₁ hu2 hiso, blockCrossCovℂ_def]
  have hmean : ∫ ω, vecOfReal (X₁ ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (X₂ ω)) ∂P =
      ∫ ω, (blockCrossCovℂ D i₂ i₁ * M₀ ω).trace ∂P := by
    rw [indepFun_integral_dotProduct_mulVec_eq
      hM₀_meas (.of_forall hM₀_bdd) (hX_lp i₁) (hX_lp i₂) hind_pair, hcm]
    exact integral_congr_ae (.of_forall fun ω ↦ Matrix.trace_mul_comm _ _)
  refine ⟨hmean, ?_⟩
  have hvar' : ∀ M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ, ‖M‖ = 1 →
      variance (fun ω ↦ X₁ ω ⬝ᵥ (M *ᵥ X₂ ω)) P ≤ ε := by
    intro M hM
    let B : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun α β ↦ M (i₁, α) (i₂, β)
    have hquad (x : Fin D → ℝ) :
        blockUnitVec i₁ x ⬝ᵥ (M *ᵥ blockUnitVec i₂ x) = x ⬝ᵥ (B *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockUnitVec_apply, B,
        Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    have hB : ‖B‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      let y : EuclideanSpace ℝ (Fin R × Fin D) := WithLp.toLp 2 (blockUnitVec i₂ x.ofLp)
      have hy : ‖y‖ = ‖x‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_blockUnitVec, WithLp.toLp_ofLp]
      have hmul_le : ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ^ 2 ≤ ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖ ^ 2 := by
        rw [norm_toLp_two_sq, norm_toLp_two_sq, Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
          (Finset.single_le_sum (f := fun i : Fin R ↦ ∑ α : Fin D, (M *ᵥ y.ofLp) (i, α) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁))
        have hent : (M *ᵥ y.ofLp) (i₁, α) = (B *ᵥ x.ofLp) α := by
          simp only [y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockUnitVec_apply, B,
            Matrix.of_apply]
          rw [Finset.sum_eq_single i₂]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₂) h
        rw [hent]
      have hop := M.l2_opNorm_mulVec y
      change ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖ ≤ ‖M‖ * ‖y‖ at hop
      rw [hM, one_mul, hy] at hop
      rw [one_mul]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmul_le).trans hop
    simp_rw [X₁, X₂, hquad]
    by_cases hB0 : ‖B‖ = 0
    · rw [norm_eq_zero.mp hB0,
        show (fun ω ↦ u ω ⬝ᵥ ((0 : Matrix (Fin D) (Fin D) ℝ) *ᵥ u ω)) = 0 from
          funext fun _ ↦ by simp, variance_zero]
      exact hε
    · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
      have hunit : ‖‖B‖⁻¹ • B‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos), inv_mul_cancel₀ hB0]
      have hscale : (fun ω ↦ u ω ⬝ᵥ (B *ᵥ u ω)) =
          fun ω ↦ ‖B‖ * (u ω ⬝ᵥ ((‖B‖⁻¹ • B) *ᵥ u ω)) := funext fun ω ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hB0, one_mul]
      rw [hscale, variance_const_mul]
      have hsq1 : ‖B‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg B]
      exact (mul_le_mul_of_nonneg_left (hvar _ hunit) (sq_nonneg ‖B‖)).trans (by nlinarith)
  have hsub := indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le
    hM₀_meas (.of_forall hM₀_bdd) (hX_lp i₁) (hX_lp i₂) hind_pair hε hvar'
  rw [hcm, hmean] at hsub
  have htr_eq (ω : Ω) :
      (M₀ ω * blockCrossCovℂ D i₂ i₁).trace = (blockCrossCovℂ D i₂ i₁ * M₀ ω).trace :=
    Matrix.trace_mul_comm _ _
  simp_rw [htr_eq] at hsub
  exact hsub

private lemma measurable_eraseResolvent_bilinear {R D : ℕ}
    (k₁ k₂ : Fin R) (a : UpperPair R) (z : ℂ) :
    Measurable (fun q : (Fin D → ℝ) ×
        (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
      vecOfReal (blockUnitVec k₁ q.1) ⬝ᵥ
        (eraseResolventOfTuple a z q.2 *ᵥ vecOfReal (blockUnitVec k₂ q.1))) := by
  have hG₀_m : Measurable (fun q : (Fin D → ℝ) ×
      (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
      eraseResolventOfTuple a z q.2) :=
    (measurable_eraseResolventOfTuple (D := D) a z).comp measurable_snd
  simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, blockUnitVec_apply, Finset.mul_sum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul ((measurable_pi_apply i.2).comp measurable_fst))).mul
    (((Matrix.measurable_apply (i := i) (j := j)).comp hG₀_m).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_pi_apply j.2).comp measurable_fst))))

private lemma measurable_eraseWoodburyStarKernel {R D : ℕ}
    (p₀ q₀ i₁ i₂ : Fin R) (a : UpperPair R) (z c : ℂ) :
    Measurable (fun q : (Fin D → ℝ) ×
        (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
      (woodburyNum (eraseResolventOfTuple a z q.2)
          (blockUnitVec q₀ q.1) (blockUnitVec i₁ q.1) (blockUnitVec i₂ q.1) /
        rankTwoDenom (eraseResolventOfTuple a z q.2) 1
          (blockUnitVec i₁ q.1) (blockUnitVec i₂ q.1)) *
        star ((blockCrossCovℂ D p₀ q₀ * eraseResolventOfTuple a z q.2).trace - c)) := by
  have hG₀_m : Measurable (fun q : (Fin D → ℝ) ×
      (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
      eraseResolventOfTuple a z q.2) :=
    (measurable_eraseResolventOfTuple (D := D) a z).comp measurable_snd
  have hbil (k₁ k₂ : Fin R) := measurable_eraseResolvent_bilinear (D := D) k₁ k₂ a z
  have htr_m : Measurable (fun q : (Fin D → ℝ) ×
      (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) ↦
      (blockCrossCovℂ D p₀ q₀ * eraseResolventOfTuple a z q.2).trace) := by
    simp_rw [trace_blockCrossCovℂ_mul_eq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun α _ ↦
      (Matrix.measurable_apply (i := (q₀, α)) (j := (p₀, α))).comp hG₀_m)
  simp only [woodburyNum_def, rankTwoDenom_def, Complex.ofReal_one, one_pow, one_mul]
  exact (((hbil q₀ i₁).mul (measurable_const.add (hbil i₁ i₂))).sub
    ((hbil i₁ i₁).mul (hbil q₀ i₂))).div
    (((measurable_const.add (hbil i₁ i₂)).pow_const 2).sub
      ((hbil i₂ i₂).mul (hbil i₁ i₁))) |>.mul
    (Complex.continuous_conj.measurable.comp (htr_m.sub measurable_const))

private lemma complex_mul_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {B : ℝ}
    (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P :=
  (hY.norm.const_mul B).mono' (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    (hX_bdd.mono fun ω hω ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private lemma complex_mul_memLp_two_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) {B : ℝ}
    (hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P :=
  (hX.norm.const_mul B).mono' (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    (hY_bdd.mono fun ω hω ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private lemma complex_diff_var_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℂ} (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    {U : ℝ} (hv₁ : ∫ ω, ‖X₁ ω - ∫ ω', X₁ ω' ∂P‖ ^ 2 ∂P ≤ 16 * U)
    (hv₂ : ∫ ω, ‖X₂ ω - ∫ ω', X₂ ω' ∂P‖ ^ 2 ∂P ≤ 16 * U) :
    ∫ ω, ‖(X₁ ω - X₂ ω) - ∫ ω', (X₁ ω' - X₂ ω') ∂P‖ ^ 2 ∂P ≤ 64 * U := by
  have hsub := integral_norm_sub_sq_le_two_mul
    (hX₁.sub (memLp_const (∫ ω', X₁ ω' ∂P))) (hX₂.sub (memLp_const (∫ ω', X₂ ω' ∂P)))
  have hint_sub : ∫ ω', (X₁ ω' - X₂ ω') ∂P = (∫ ω', X₁ ω' ∂P) - ∫ ω', X₂ ω' ∂P :=
    integral_sub (hX₁.integrable one_le_two) (hX₂.integrable one_le_two)
  have hrew (ω : Ω) : (X₁ ω - X₂ ω) - ∫ ω', (X₁ ω' - X₂ ω') ∂P =
      (X₁ ω - ∫ ω', X₁ ω' ∂P) - (X₂ ω - ∫ ω', X₂ ω' ∂P) := by
    rw [hint_sub]; ring
  simp_rw [hrew]; dsimp only [Pi.sub_apply] at hsub; exact hsub.trans (by linarith)

private lemma complex_prod_diff_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℂ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hX₂_bdd : ∀ᵐ ω ∂P, ‖X₂ ω‖ ≤ 2) (hY₁_bdd : ∀ᵐ ω ∂P, ‖Y₁ ω‖ ≤ 2) {U : ℝ}
    (hd1 : ∫ ω, ‖X₁ ω - Y₁ ω‖ ^ 2 ∂P ≤ 4 * U)
    (hd2 : ∫ ω, ‖X₂ ω - Y₂ ω‖ ^ 2 ∂P ≤ 4 * U) :
    ∫ ω, ‖X₁ ω * X₂ ω - Y₁ ω * Y₂ ω‖ ^ 2 ∂P ≤ 64 * U := by
  have hm1 := complex_mul_memLp_two_right (hX₁.sub hY₁) hX₂ hX₂_bdd
  have hm2 := complex_mul_memLp_two hY₁ (hX₂.sub hY₂) hY₁_bdd
  have hi1 : ∫ ω, ‖(X₁ ω - Y₁ ω) * X₂ ω‖ ^ 2 ∂P ≤ 4 * ∫ ω, ‖X₁ ω - Y₁ ω‖ ^ 2 ∂P := by
    have hi := (memLp_two_iff_integrable_sq_norm
      (hX₁.sub hY₁).aestronglyMeasurable).mp (hX₁.sub hY₁)
    have h1i := (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1
    refine (integral_mono_ae h1i (hi.const_mul 4) (hX₂_bdd.mono fun ω hω ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    dsimp only; rw [norm_mul, mul_pow]
    have : ‖X₂ ω‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (X₂ ω)]
    nlinarith [sq_nonneg ‖X₁ ω - Y₁ ω‖]
  have hi2 : ∫ ω, ‖Y₁ ω * (X₂ ω - Y₂ ω)‖ ^ 2 ∂P ≤ 4 * ∫ ω, ‖X₂ ω - Y₂ ω‖ ^ 2 ∂P := by
    have hi := (memLp_two_iff_integrable_sq_norm
      (hX₂.sub hY₂).aestronglyMeasurable).mp (hX₂.sub hY₂)
    have h2i := (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
    refine (integral_mono_ae h2i (hi.const_mul 4) (hY₁_bdd.mono fun ω hω ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    dsimp only; rw [norm_mul, mul_pow]
    have : ‖Y₁ ω‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Y₁ ω)]
    nlinarith [sq_nonneg ‖X₂ ω - Y₂ ω‖]
  have hrew (ω : Ω) : X₁ ω * X₂ ω - Y₁ ω * Y₂ ω =
      (X₁ ω - Y₁ ω) * X₂ ω + Y₁ ω * (X₂ ω - Y₂ ω) := by ring
  simp_rw [hrew]; have h2m := integral_norm_add_sq_le_two_mul hm1 hm2
  dsimp only [Pi.sub_apply] at h2m; linarith

private lemma blockWoodbury_denom_num_approx_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B1 B2 B3 B4 B5 T1 T2 T3 T4 : Ω → ℂ} {U : ℝ}
    (hB1_lp : MemLp B1 2 P) (hB2_lp : MemLp B2 2 P) (hB3_lp : MemLp B3 2 P)
    (hB4_lp : MemLp B4 2 P) (hB5_lp : MemLp B5 2 P)
    (hT1_lp : MemLp T1 2 P) (hT2_lp : MemLp T2 2 P)
    (hT3_lp : MemLp T3 2 P) (hT4_lp : MemLp T4 2 P)
    (hB1_bdd : ∀ᵐ ω ∂P, ‖B1 ω‖ ≤ 1) (hB2_bdd : ∀ᵐ ω ∂P, ‖B2 ω‖ ≤ 1)
    (hB3_bdd : ∀ᵐ ω ∂P, ‖B3 ω‖ ≤ 1) (hB4_bdd : ∀ᵐ ω ∂P, ‖B4 ω‖ ≤ 1)
    (hB5_bdd : ∀ᵐ ω ∂P, ‖B5 ω‖ ≤ 1)
    (hT1_bdd : ∀ ω, ‖T1 ω‖ ≤ 1) (hT2_bdd : ∀ ω, ‖T2 ω‖ ≤ 1)
    (hT3_bdd : ∀ ω, ‖T3 ω‖ ≤ 1) (hT4_bdd : ∀ ω, ‖T4 ω‖ ≤ 1)
    (hm1 : ∫ ω, B1 ω ∂P = ∫ ω, T1 ω ∂P) (hm2 : ∫ ω, B2 ω ∂P = ∫ ω, T2 ω ∂P)
    (hm3 : ∫ ω, B3 ω ∂P = ∫ ω, T3 ω ∂P) (hm4 : ∫ ω, B4 ω ∂P = ∫ ω, T4 ω ∂P)
    (hB2_v : ∫ ω, ‖B2 ω - ∫ ω', B2 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hB3_v : ∫ ω, ‖B3 ω - ∫ ω', B3 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hB5_v : ∫ ω, ‖B5 ω - ∫ ω', B5 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hB1_v : ∫ ω, ‖B1 ω - ∫ ω', B1 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hB4_v : ∫ ω, ‖B4 ω - ∫ ω', B4 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hT1_v : ∫ ω, ‖T1 ω - ∫ ω', T1 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hT2_v : ∫ ω, ‖T2 ω - ∫ ω', T2 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hT3_v : ∫ ω, ‖T3 ω - ∫ ω', T3 ω' ∂P‖ ^ 2 ∂P ≤ U)
    (hT4_v : ∫ ω, ‖T4 ω - ∫ ω', T4 ω' ∂P‖ ^ 2 ∂P ≤ U) :
    let A : Ω → ℂ := fun ω ↦ ((1 : ℂ) + B2 ω) * ((1 : ℂ) + B2 ω) - B5 ω * B3 ω
    let N : Ω → ℂ := fun ω ↦ B1 ω * ((1 : ℂ) + B2 ω) - B3 ω * B4 ω
    let Ψ : Ω → ℂ := fun ω ↦ T1 ω * ((1 : ℂ) + T2 ω) - T3 ω * T4 ω
    MemLp Ψ 2 P ∧
      ∫ ω, ‖A ω - ∫ ω', A ω' ∂P‖ ^ 2 ∂P ≤ 64 * U ∧
      ∫ ω, ‖Ψ ω - ∫ ω', Ψ ω' ∂P‖ ^ 2 ∂P ≤ 64 * U ∧
      ∫ ω, ‖N ω - Ψ ω‖ ^ 2 ∂P ≤ 256 * U := by
  intro A N Ψ; have hU : 0 ≤ U := (integral_nonneg fun _ ↦ sq_nonneg _).trans hB1_v
  have h1B2_bdd : ∀ᵐ ω ∂P, ‖(1 : ℂ) + B2 ω‖ ≤ 2 :=
    hB2_bdd.mono fun ω hω ↦ (norm_add_le _ _).trans (by simp only [norm_one]; linarith)
  have h1B2_lp : MemLp (fun ω ↦ (1 : ℂ) + B2 ω) 2 P := (memLp_const 1).add hB2_lp
  have h1T2_bdd : ∀ᵐ ω ∂P, ‖(1 : ℂ) + T2 ω‖ ≤ 2 :=
    .of_forall fun ω ↦
      (norm_add_le _ _).trans (by have := hT2_bdd ω; simp only [norm_one]; linarith)
  have h1T2_lp : MemLp (fun ω ↦ (1 : ℂ) + T2 ω) 2 P := (memLp_const 1).add hT2_lp
  have h12_T_lp : MemLp (fun ω ↦ T1 ω * ((1 : ℂ) + T2 ω)) 2 P :=
    complex_mul_memLp_two hT1_lp h1T2_lp (.of_forall hT1_bdd)
  have h34_T_lp : MemLp (fun ω ↦ T3 ω * T4 ω) 2 P :=
    complex_mul_memLp_two hT3_lp hT4_lp (.of_forall hT3_bdd)
  have hΨ_lp : MemLp Ψ 2 P := h12_T_lp.sub h34_T_lp
  have hA_var : ∫ ω, ‖A ω - ∫ ω', A ω' ∂P‖ ^ 2 ∂P ≤ 64 * U := by
    have hsq_v : ∫ ω, ‖((1 : ℂ) + B2 ω) * ((1 : ℂ) + B2 ω) -
        ∫ ω', ((1 : ℂ) + B2 ω') * ((1 : ℂ) + B2 ω') ∂P‖ ^ 2 ∂P ≤ 16 * U := by
      have h1 := integral_norm_mul_sub_mean_sq_le h1B2_lp h1B2_lp h1B2_bdd h1B2_bdd
      have hmean1 : ∫ ω', (1 : ℂ) + B2 ω' ∂P = 1 + ∫ ω', B2 ω' ∂P := by
        rw [integral_add (integrable_const 1) (hB2_lp.integrable one_le_two), integral_const,
          probReal_univ, one_smul]
      have hshift (ω : Ω) : ((1 : ℂ) + B2 ω) - ∫ ω', (1 : ℂ) + B2 ω' ∂P =
          B2 ω - ∫ ω', B2 ω' ∂P := by rw [hmean1]; ring
      simp_rw [hshift] at h1; linarith
    have hprod_v : ∫ ω, ‖B5 ω * B3 ω - ∫ ω', B5 ω' * B3 ω' ∂P‖ ^ 2 ∂P ≤ 16 * U := by
      have h1 := integral_norm_mul_sub_mean_sq_le hB5_lp hB3_lp hB5_bdd hB3_bdd
      norm_num at h1; linarith
    exact complex_diff_var_le (complex_mul_memLp_two h1B2_lp h1B2_lp h1B2_bdd)
      (complex_mul_memLp_two hB5_lp hB3_lp hB5_bdd) hsq_v hprod_v
  have hΨ_var : ∫ ω, ‖Ψ ω - ∫ ω', Ψ ω' ∂P‖ ^ 2 ∂P ≤ 64 * U := by
    have h12_v : ∫ ω, ‖T1 ω * ((1 : ℂ) + T2 ω) -
        ∫ ω', T1 ω' * ((1 : ℂ) + T2 ω') ∂P‖ ^ 2 ∂P ≤ 16 * U := by
      have h1 := integral_norm_mul_sub_mean_sq_le hT1_lp h1T2_lp
        (.of_forall fun ω ↦ (hT1_bdd ω).trans one_le_two) h1T2_bdd
      have hmean1 : ∫ ω', (1 : ℂ) + T2 ω' ∂P = 1 + ∫ ω', T2 ω' ∂P := by
        rw [integral_add (integrable_const 1) (hT2_lp.integrable one_le_two), integral_const,
          probReal_univ, one_smul]
      have hshift (ω : Ω) : ((1 : ℂ) + T2 ω) - ∫ ω', (1 : ℂ) + T2 ω' ∂P =
          T2 ω - ∫ ω', T2 ω' ∂P := by rw [hmean1]; ring
      simp_rw [hshift] at h1; linarith
    have h34_v : ∫ ω, ‖T3 ω * T4 ω - ∫ ω', T3 ω' * T4 ω' ∂P‖ ^ 2 ∂P ≤ 16 * U := by
      have h1 := integral_norm_mul_sub_mean_sq_le hT3_lp hT4_lp
        (.of_forall hT3_bdd) (.of_forall hT4_bdd)
      norm_num at h1; linarith
    exact complex_diff_var_le h12_T_lp h34_T_lp h12_v h34_v
  have hN_Ψ_sq : ∫ ω, ‖N ω - Ψ ω‖ ^ 2 ∂P ≤ 256 * U := by
    have hBT (B' T' : Ω → ℂ) (hBlp : MemLp B' 2 P) (hTlp : MemLp T' 2 P)
        (hm : ∫ ω, B' ω ∂P = ∫ ω, T' ω ∂P)
        (hvB : ∫ ω, ‖B' ω - ∫ ω', B' ω' ∂P‖ ^ 2 ∂P ≤ U)
        (hvT : ∫ ω, ‖T' ω - ∫ ω', T' ω' ∂P‖ ^ 2 ∂P ≤ U) :
        ∫ ω, ‖B' ω - T' ω‖ ^ 2 ∂P ≤ 4 * U := by
      have hrew (ω : Ω) : B' ω - T' ω =
          (B' ω - ∫ ω', B' ω' ∂P) - (T' ω - ∫ ω', T' ω' ∂P) := by rw [hm]; ring
      simp_rw [hrew]
      have h2m := integral_norm_sub_sq_le_two_mul
        (hBlp.sub (memLp_const (∫ ω', B' ω' ∂P))) (hTlp.sub (memLp_const (∫ ω', T' ω' ∂P)))
      dsimp only [Pi.sub_apply] at h2m; linarith
    have h1_diff := hBT B1 T1 hB1_lp hT1_lp hm1 hB1_v hT1_v
    have h2_diff := hBT B2 T2 hB2_lp hT2_lp hm2 hB2_v hT2_v
    have h3_diff := hBT B3 T3 hB3_lp hT3_lp hm3 hB3_v hT3_v
    have h4_diff := hBT B4 T4 hB4_lp hT4_lp hm4 hB4_v hT4_v
    have h2_shift (ω : Ω) : ((1 : ℂ) + B2 ω) - ((1 : ℂ) + T2 ω) = B2 ω - T2 ω := by ring
    have h12_diff := complex_prod_diff_sq_le hB1_lp h1B2_lp hT1_lp h1T2_lp h1B2_bdd
      (.of_forall fun ω ↦ (hT1_bdd ω).trans one_le_two) h1_diff
      (by simp_rw [h2_shift]; exact h2_diff)
    have h34_diff := complex_prod_diff_sq_le hB3_lp hB4_lp hT3_lp hT4_lp
      (hB4_bdd.mono fun _ h ↦ h.trans one_le_two)
      (.of_forall fun ω ↦ (hT3_bdd ω).trans one_le_two) h3_diff h4_diff
    have h12_lp : MemLp (fun ω ↦ B1 ω * ((1 : ℂ) + B2 ω) - T1 ω * ((1 : ℂ) + T2 ω)) 2 P :=
      (complex_mul_memLp_two hB1_lp h1B2_lp hB1_bdd).sub h12_T_lp
    have h34_lp : MemLp (fun ω ↦ B3 ω * B4 ω - T3 ω * T4 ω) 2 P :=
      (complex_mul_memLp_two hB3_lp hB4_lp hB3_bdd).sub h34_T_lp
    have hN_eq (ω : Ω) : N ω - Ψ ω =
        (B1 ω * ((1 : ℂ) + B2 ω) - T1 ω * ((1 : ℂ) + T2 ω)) -
          (B3 ω * B4 ω - T3 ω * T4 ω) := by dsimp only [N, Ψ]; ring
    simp_rw [hN_eq]; exact (integral_norm_sub_sq_le_two_mul h12_lp h34_lp).trans (by linarith)
  exact ⟨hΨ_lp, hA_var, hΨ_var, hN_Ψ_sq⟩

private lemma blockWoodbury_quotient_star_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N A Ψ Z : Ω → ℂ} {U : ℝ} (hU_nn : 0 ≤ U)
    (hN_lp : MemLp N 2 P) (hA_lp : MemLp A 2 P) (hΨ_lp : MemLp Ψ 2 P) (hZ_lp : MemLp Z 2 P)
    (hA_re : ∀ᵐ ω ∂P, 1 / 2 ≤ (A ω).re) (hN_norm : ∀ᵐ ω ∂P, ‖N ω‖ ≤ 2)
    (hZ_mean : ∫ ω, Z ω ∂P = 0) (hZ_sq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ U)
    (hA_var : ∫ ω, ‖A ω - ∫ ω', A ω' ∂P‖ ^ 2 ∂P ≤ 64 * U)
    (hΨ_var : ∫ ω, ‖Ψ ω - ∫ ω', Ψ ω' ∂P‖ ^ 2 ∂P ≤ 64 * U)
    (hN_Ψ_sq : ∫ ω, ‖N ω - Ψ ω‖ ^ 2 ∂P ≤ 256 * U) :
    ‖∫ ω, (N ω / A ω) * star (Z ω) ∂P‖ ≤ 2048 * U := by
  have hA_norm : ∀ᵐ ω ∂P, 1 / 2 ≤ ‖A ω‖ :=
    hA_re.mono fun ω hω ↦ hω.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  let mA : ℂ := ∫ ω', A ω' ∂P
  have hmA_re : 1 / 2 ≤ mA.re := by
    have hre_eq : mA.re = ∫ ω', (A ω').re ∂P :=
      (Complex.reCLM.integral_comp_comm (hA_lp.integrable one_le_two)).symm
    rw [hre_eq]
    exact ((by simp : (1 / 2 : ℝ) = ∫ _ : Ω, (1 / 2 : ℝ) ∂P)).trans_le
      (integral_mono_ae (integrable_const _)
        (Complex.reCLM.integrable_comp (hA_lp.integrable one_le_two)) hA_re)
  have hmA_norm : 1 / 2 ≤ ‖mA‖ :=
    hmA_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hmA_ne : mA ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsplit_quot : ∀ᵐ ω ∂P,
      (N ω / A ω) * star (Z ω) =
        mA⁻¹ * (N ω * star (Z ω)) + (N ω / (mA * A ω)) * (mA - A ω) * star (Z ω) := by
    filter_upwards [hA_norm] with ω hAω
    have hA_ne : A ω ≠ 0 := norm_pos_iff.mp (by linarith)
    apply mul_right_cancel₀ (mul_ne_zero hmA_ne hA_ne)
    field_simp [hmA_ne, hA_ne]; ring
  have hT1_bound : ‖mA⁻¹ * ∫ ω, N ω * star (Z ω) ∂P‖ ≤ 512 * U := by
    let Ψ_c : Ω → ℂ := fun ω ↦ Ψ ω - ∫ ω', Ψ ω' ∂P
    have hΨc_lp : MemLp Ψ_c 2 P := hΨ_lp.sub (memLp_const _)
    have hNΨ_lp : MemLp (fun ω ↦ N ω - Ψ ω) 2 P := hN_lp.sub hΨ_lp
    have hprod_int (X : Ω → ℂ) (hXlp : MemLp X 2 P) :
        Integrable (fun ω ↦ X ω * star (Z ω)) P := by
      have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Z ω‖ ^ 2)) P :=
        (((memLp_two_iff_integrable_sq_norm hXlp.aestronglyMeasurable).mp hXlp).add
          ((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp)).const_mul _
      refine hdom.mono'
        (hXlp.aestronglyMeasurable.mul
          (Complex.continuous_conj.measurable.comp_aemeasurable
            hZ_lp.aemeasurable).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (X ω), norm_nonneg (Z ω), sq_nonneg (‖X ω‖ - ‖Z ω‖)]
    have hstar_z_int : Integrable (fun ω ↦ star (Z ω)) P :=
      (hZ_lp.integrable one_le_two).norm.mono'
        (Complex.continuous_conj.measurable.comp_aemeasurable
          hZ_lp.aemeasurable).aestronglyMeasurable
        (.of_forall fun ω ↦ by simp)
    have hconst_zero : ∫ ω, (∫ ω', Ψ ω' ∂P) * star (Z ω) ∂P = 0 := by
      rw [integral_const_mul]; simp_rw [Complex.star_def]; rw [integral_conj, hZ_mean]; simp
    have hpt_split (ω : Ω) : N ω * star (Z ω) =
        ((N ω - Ψ ω) * star (Z ω) + Ψ_c ω * star (Z ω)) + (∫ ω', Ψ ω' ∂P) * star (Z ω) := by
      dsimp only [Ψ_c]; ring
    have h12_int : Integrable (fun ω ↦ (N ω - Ψ ω) * star (Z ω) + Ψ_c ω * star (Z ω)) P :=
      (hprod_int _ hNΨ_lp).add (hprod_int _ hΨc_lp)
    have hN_split : ∫ ω, N ω * star (Z ω) ∂P =
        (∫ ω, (N ω - Ψ ω) * star (Z ω) ∂P) + ∫ ω, Ψ_c ω * star (Z ω) ∂P := by
      rw [integral_congr_ae (.of_forall hpt_split),
        integral_add h12_int (hstar_z_int.const_mul _),
        integral_add (hprod_int _ hNΨ_lp) (hprod_int _ hΨc_lp), hconst_zero, add_zero]
    have hcs_half (X : Ω → ℂ) (hXlp : MemLp X 2 P) :
        ‖∫ ω, X ω * star (Z ω) ∂P‖ ≤
          (1 / 2 : ℝ) * (∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Z ω‖ ^ 2 ∂P) := by
      have hXi := (memLp_two_iff_integrable_sq_norm hXlp.aestronglyMeasurable).mp hXlp
      have hZi := (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hprod_int X hXlp).norm
        ((hXi.add hZi).const_mul (1 / 2)) fun ω ↦ ?_).trans_eq ?_)
      · simp only [Pi.add_apply]; rw [norm_mul, norm_star]
        nlinarith [norm_nonneg (X ω), norm_nonneg (Z ω), sq_nonneg (‖X ω‖ - ‖Z ω‖)]
      · simp only [Pi.add_apply]; rw [integral_const_mul, integral_add hXi hZi]
    have h1_b := hcs_half (fun ω ↦ N ω - Ψ ω) hNΨ_lp
    have h2_b := hcs_half Ψ_c hΨc_lp
    dsimp only [Ψ_c] at h2_b
    rw [norm_mul, norm_inv, hN_split]
    have hmA_inv : ‖mA‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hmA_norm).trans_eq (by norm_num)
    calc
      ‖mA‖⁻¹ * ‖(∫ ω, (N ω - Ψ ω) * star (Z ω) ∂P) + ∫ ω, Ψ_c ω * star (Z ω) ∂P‖
          ≤ 2 * (‖∫ ω, (N ω - Ψ ω) * star (Z ω) ∂P‖ + ‖∫ ω, Ψ_c ω * star (Z ω) ∂P‖) :=
        mul_le_mul hmA_inv (norm_add_le _ _) (norm_nonneg _) zero_le_two
      _ ≤ 512 * U := by dsimp only [Ψ_c]; linarith
  have hAc_lp : MemLp (fun ω ↦ mA - A ω) 2 P := (memLp_const mA).sub hA_lp
  have hdom_t2 : Integrable (fun ω ↦ 8 * (‖mA - A ω‖ ^ 2 + ‖Z ω‖ ^ 2)) P :=
    (((memLp_two_iff_integrable_sq_norm hAc_lp.aestronglyMeasurable).mp hAc_lp).add
      ((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp)).const_mul 8
  have hT2_pt : ∀ᵐ ω ∂P,
      ‖(N ω / (mA * A ω)) * (mA - A ω) * star (Z ω)‖ ≤
        8 * (‖mA - A ω‖ ^ 2 + ‖Z ω‖ ^ 2) := by
    filter_upwards [hN_norm, hA_norm] with ω hNω hAω
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_star]
    have hq : ‖N ω‖ / (‖mA‖ * ‖A ω‖) ≤ 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hq' : ‖N ω‖ / (‖mA‖ * ‖A ω‖) * ‖mA - A ω‖ * ‖Z ω‖ ≤ 8 * ‖mA - A ω‖ * ‖Z ω‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) (norm_nonneg _)
    exact hq'.trans (by nlinarith [sq_nonneg (‖mA - A ω‖ - ‖Z ω‖)])
  have hint_t2 : Integrable (fun ω ↦ (N ω / (mA * A ω)) * (mA - A ω) * star (Z ω)) P :=
    hdom_t2.mono'
      (((hN_lp.aestronglyMeasurable.aemeasurable.div
          (aemeasurable_const.mul hA_lp.aestronglyMeasurable.aemeasurable)).mul
          hAc_lp.aestronglyMeasurable.aemeasurable).mul
        (Complex.continuous_conj.measurable.comp_aemeasurable hZ_lp.aemeasurable)
        |>.aestronglyMeasurable)
      hT2_pt
  have hT2_bound : ‖∫ ω, (N ω / (mA * A ω)) * (mA - A ω) * star (Z ω) ∂P‖ ≤ 520 * U := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_t2.norm hdom_t2 hT2_pt).trans ?_)
    have hAci := (memLp_two_iff_integrable_sq_norm hAc_lp.aestronglyMeasurable).mp hAc_lp
    have hZi := (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp
    rw [integral_const_mul, integral_add hAci hZi]
    have hAc_var : ∫ ω, ‖mA - A ω‖ ^ 2 ∂P ≤ 64 * U := by simpa only [norm_sub_rev] using hA_var
    linarith
  have hint1 : Integrable (fun ω ↦ mA⁻¹ * (N ω * star (Z ω))) P := by
    have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖N ω‖ ^ 2 + ‖Z ω‖ ^ 2)) P :=
      (((memLp_two_iff_integrable_sq_norm hN_lp.aestronglyMeasurable).mp hN_lp).add
        ((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp)).const_mul _
    refine (hdom.mono'
      (hN_lp.aestronglyMeasurable.mul
        (Complex.continuous_conj.measurable.comp_aemeasurable
          hZ_lp.aemeasurable).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)).const_mul mA⁻¹
    change ‖N ω * star (Z ω)‖ ≤ _
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg (N ω), norm_nonneg (Z ω), sq_nonneg (‖N ω‖ - ‖Z ω‖)]
  rw [integral_congr_ae hsplit_quot, integral_add hint1 hint_t2, integral_const_mul]
  exact (norm_add_le _ _).trans (by linarith)

private lemma blockWoodbury_denom_and_num_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R D : ℕ} (q₀ i₁ i₂ : Fin R) {u : Ω → Fin D → ℝ} (hu_meas : AEMeasurable u P)
    {G₀ : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ} (hG₀_meas : AEMeasurable G₀ P)
    {C₀ η₀ : ℝ} (hC₀ : 0 ≤ C₀) (hη₀_ge1 : 1 ≤ η₀) (hη₀_pos : 0 < η₀) (hη₀_12 : 12 * C₀ ≤ η₀)
    (hG₀_bdd : ∀ ω, ‖G₀ ω‖ ≤ η₀⁻¹) (hu_bdd : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (u ω)‖ ^ 2 ≤ C₀)
    (hA_re : ∀ᵐ ω ∂P,
      1 / 2 ≤ (rankTwoDenom (G₀ ω) 1 (blockUnitVec i₁ (u ω)) (blockUnitVec i₂ (u ω))).re) :
    let N_fn : Ω → ℂ := fun ω ↦
      woodburyNum (G₀ ω) (blockUnitVec q₀ (u ω)) (blockUnitVec i₁ (u ω)) (blockUnitVec i₂ (u ω))
    let A_fn : Ω → ℂ := fun ω ↦
      rankTwoDenom (G₀ ω) 1 (blockUnitVec i₁ (u ω)) (blockUnitVec i₂ (u ω))
    AEMeasurable N_fn P ∧ AEMeasurable A_fn P ∧ (∀ᵐ ω ∂P, 1 / 2 ≤ ‖A_fn ω‖) ∧
      (∀ᵐ ω ∂P, ‖A_fn ω‖ ≤ 2) ∧ (∀ᵐ ω ∂P, ‖N_fn ω‖ ≤ 2) ∧ (∀ᵐ ω ∂P, ‖N_fn ω / A_fn ω‖ ≤ 4) := by
  intro N_fn A_fn
  have hB_meas (k₁ k₂ : Fin R) :=
    aemeasurable_dotProduct_mulVec_blockUnitVec k₁ k₂ hu_meas hG₀_meas
  have hN_meas : AEMeasurable N_fn P := by
    dsimp only [N_fn]; simp only [woodburyNum_def]
    exact ((hB_meas q₀ i₁).mul (aemeasurable_const.add (hB_meas i₁ i₂))).sub
      ((hB_meas i₁ i₁).mul (hB_meas q₀ i₂))
  have hA_meas : AEMeasurable A_fn P := by
    dsimp only [A_fn]; simp only [rankTwoDenom_def, Complex.ofReal_one, one_pow, one_mul]
    exact ((aemeasurable_const.add (hB_meas i₁ i₂)).pow_const 2).sub
      ((hB_meas i₂ i₂).mul (hB_meas i₁ i₁))
  have hA_norm : ∀ᵐ ω ∂P, 1 / 2 ≤ ‖A_fn ω‖ :=
    hA_re.mono fun ω hω ↦ hω.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hN_norm : ∀ᵐ ω ∂P, ‖N_fn ω‖ ≤ 2 := by
    filter_upwards [hu_bdd] with ω hvω
    have hw : ‖WithLp.toLp 2 (blockUnitVec q₀ (u ω))‖ ^ 2 ≤ C₀ := by simpa using hvω
    have hu₁ : ‖WithLp.toLp 2 (blockUnitVec i₁ (u ω))‖ ^ 2 ≤ C₀ := by simpa using hvω
    have hu₂ : ‖WithLp.toLp 2 (blockUnitVec i₂ (u ω))‖ ^ 2 ≤ C₀ := by simpa using hvω
    have hC_div : C₀ / η₀ ≤ 1 / 12 := by rw [div_le_iff₀ hη₀_pos]; linarith only [hη₀_12]
    have hC_nn : 0 ≤ C₀ / η₀ := div_nonneg hC₀ hη₀_pos.le
    exact (norm_woodburyNum_le hη₀_ge1 (hG₀_bdd ω) hw hu₁ hu₂).trans (by nlinarith)
  have hA_bdd_hi : ∀ᵐ ω ∂P, ‖A_fn ω‖ ≤ 2 := by
    filter_upwards [hu_bdd] with ω hvω
    let B (k₁ k₂ : Fin R) : ℂ :=
      vecOfReal (blockUnitVec k₁ (u ω)) ⬝ᵥ (G₀ ω *ᵥ vecOfReal (blockUnitVec k₂ (u ω)))
    have hform (k₁ k₂ : Fin R) : ‖B k₁ k₂‖ ≤ 1 / 12 := by
      have hb := norm_dotProduct_mulVec_vecOfReal_le (G₀ ω)
        (blockUnitVec k₁ (u ω)) (blockUnitVec k₂ (u ω))
      rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec, mul_assoc, ← sq] at hb
      have hC_div : η₀⁻¹ * C₀ ≤ 1 / 12 := by rw [inv_mul_eq_div, div_le_iff₀ hη₀_pos]; linarith
      exact hb.trans ((mul_le_mul (hG₀_bdd ω) hvω (sq_nonneg _) (by positivity)).trans hC_div)
    have h12 := hform i₁ i₂; have h22 := hform i₂ i₂; have h11 := hform i₁ i₁
    dsimp only [A_fn]; rw [rankTwoDenom_def]
    simp only [Complex.ofReal_one, one_mul, one_pow]
    change ‖((1 : ℂ) + B i₁ i₂) ^ 2 - B i₂ i₂ * B i₁ i₁‖ ≤ 2
    have hsub : ‖((1 : ℂ) + B i₁ i₂) ^ 2 - B i₂ i₂ * B i₁ i₁‖ ≤
        ‖(1 : ℂ) + B i₁ i₂‖ ^ 2 + ‖B i₂ i₂‖ * ‖B i₁ i₁‖ :=
      (norm_sub_le _ _).trans (by simp [norm_pow])
    have hadd := (norm_add_le (1 : ℂ) (B i₁ i₂)).trans
      (by simpa only [norm_one] using add_le_add_right h12 (1 : ℝ))
    have hsq : ‖(1 : ℂ) + B i₁ i₂‖ ^ 2 ≤ (1 + 1 / 12) ^ 2 := by
      nlinarith [norm_nonneg ((1 : ℂ) + B i₁ i₂)]
    have hprod : ‖B i₂ i₂‖ * ‖B i₁ i₁‖ ≤ (1 / 12) * (1 / 12) := by
      nlinarith [norm_nonneg (B i₂ i₂), norm_nonneg (B i₁ i₁)]
    linarith
  have hΦ_norm : ∀ᵐ ω ∂P, ‖N_fn ω / A_fn ω‖ ≤ 4 := by
    filter_upwards [hN_norm, hA_norm] with ω hNω hAω
    rw [norm_div]
    exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) hNω (by norm_num : (0 : ℝ) < 1 / 2) hAω).trans
      (by norm_num)
  exact ⟨hN_meas, hA_meas, hA_norm, hA_bdd_hi, hN_norm, hΦ_norm⟩

private lemma blockWoodbury_quotient_erase_err_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ} {ξ_a : Ω → ℝ} (hξ_meas : AEMeasurable ξ_a P)
    {p C₀ η₀ : ℝ} (hp0 : 0 ≤ p) (hC₀ : 0 ≤ C₀) (hη₀_ge1 : 1 ≤ η₀)
    (hξ_bern : P (ξ_a ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ_a ω ∈ ({0, 1} : Set ℝ))
    {N A Z_pq_c Z_er_c : Ω → ℂ} (hN_meas : AEMeasurable N P) (hA_meas : AEMeasurable A P)
    (hZpq_lp : MemLp Z_pq_c 2 P) (hZer_lp : MemLp Z_er_c 2 P)
    (hΦ_norm : ∀ᵐ ω ∂P, ‖N ω / A ω‖ ≤ 4)
    (hZ_diff : ∀ᵐ ω ∂P, ‖Z_pq_c ω - Z_er_c ω‖ ≤ 4 * C₀ / ((D : ℝ) * η₀ ^ 2)) :
    ‖∫ ω, (ξ_a ω : ℂ) * (N ω / A ω) * star (Z_pq_c ω) ∂P -
        ∫ ω, (ξ_a ω : ℂ) * (N ω / A ω) * star (Z_er_c ω) ∂P‖ ≤
      p * (16 * C₀ * (D : ℝ)⁻¹) := by
  have hξ_int : ∫ ω, ξ_a ω ∂P = p :=
    (bernoulli_moments hξ_meas hp0 hξ_bern.1 hξ_bern.2).2.1
  have hint_z (Z' : Ω → ℂ) (hZ' : MemLp Z' 2 P) :
      Integrable (fun ω ↦ (ξ_a ω : ℂ) * (N ω / A ω) * star (Z' ω)) P := by
    refine ((hZ'.integrable one_le_two).norm.const_mul 4).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable hξ_meas).mul
        (hN_meas.div hA_meas)).mul
        (Complex.continuous_conj.measurable.comp_aemeasurable hZ'.aemeasurable)
        |>.aestronglyMeasurable
    · filter_upwards [hξ_bern.2, hΦ_norm] with ω h01 hΦω
      have hξle : |ξ_a ω| ≤ 1 := by
        rcases mem_insert_iff.mp h01 with h0 | h1
        · simp [h0]
        · have h1' : ξ_a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
      rw [norm_mul, norm_mul, Complex.norm_real, norm_star]
      have : |ξ_a ω| * ‖N ω / A ω‖ ≤ 4 := by
        nlinarith [abs_nonneg (ξ_a ω), norm_nonneg (N ω / A ω)]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  rw [← integral_sub (hint_z Z_pq_c hZpq_lp) (hint_z Z_er_c hZer_lp)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hξ_int_m : Integrable (fun ω ↦ ξ_a ω * (16 * C₀ * (D : ℝ)⁻¹)) P :=
    (((bernoulli_moments hξ_meas hp0 hξ_bern.1 hξ_bern.2).1.mono_exponent
      (by norm_num)).integrable one_le_two).mul_const _
  refine (integral_mono_ae ((hint_z Z_pq_c hZpq_lp).sub (hint_z Z_er_c hZer_lp)).norm
    hξ_int_m ?_).trans_eq ?_
  · filter_upwards [hξ_bern.2, hΦ_norm, hZ_diff] with ω h01 hΦω hZd
    have hξ_nn : 0 ≤ ξ_a ω := by
      rcases mem_insert_iff.mp h01 with h0 | h1
      · simp [h0]
      · have h1' : ξ_a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
    have hsub : (ξ_a ω : ℂ) * (N ω / A ω) * star (Z_pq_c ω) -
        (ξ_a ω : ℂ) * (N ω / A ω) * star (Z_er_c ω) =
        (ξ_a ω : ℂ) * (N ω / A ω) * star (Z_pq_c ω - Z_er_c ω) := by
      rw [star_sub (Z_pq_c ω) (Z_er_c ω)]; ring
    rw [Pi.sub_apply, hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hξ_nn, norm_star]
    have hη1 : (1 : ℝ) ≤ η₀ ^ 2 := by nlinarith
    have hZd' : ‖Z_pq_c ω - Z_er_c ω‖ ≤ 4 * C₀ * (D : ℝ)⁻¹ := by
      have : 4 * C₀ / ((D : ℝ) * η₀ ^ 2) ≤ 4 * C₀ * (D : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hη1) (by positivity)).trans_eq
          (mul_one _)
      exact hZd.trans this
    calc
      ξ_a ω * ‖N ω / A ω‖ * ‖Z_pq_c ω - Z_er_c ω‖
          ≤ ξ_a ω * 4 * (4 * C₀ * (D : ℝ)⁻¹) := by gcongr
      _ = ξ_a ω * (16 * C₀ * (D : ℝ)⁻¹) := by ring
  · rw [integral_mul_const, hξ_int]

private theorem blockTraceVar_active_term_le
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r)
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hiv_ind : ∀ r, iIndepFun (v r) (P r))
    (hv4 : ∀ r (q : UpperPair (R r)), MemLp (fun ω ↦ WithLp.toLp 2 (v r q ω)) 4 (P r))
    (hv_meas : ∀ r q, AEMeasurable (v r q) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)),
      secondMomentMatrix (P r) (v r q) = ((D r : ℝ)⁻¹) • (1 : Matrix (Fin (D r)) (Fin (D r)) ℝ))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hv_bdd : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀)
    {η₀ : ℝ} (hη₀_ge1 : 1 ≤ η₀) (hη₀_pos : 0 < η₀) (hη₀_12 : 12 * C₀ ≤ η₀)
    {z : ℂ} (hz : η₀ ≤ z.im) (hz_pos : 0 < z.im) (h6C₀ : 6 * C₀ ≤ z.im)
    {V : ℕ → ℝ} (hV_nonneg : ∀ r, 0 ≤ V r)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {r : ℕ} (hDr : 1 ≤ D r) (hD_pos : (0 : ℝ) < D r)
    (hvar_q : ∀ (q : UpperPair (R r)) (M : Matrix (Fin (D r)) (Fin (D r)) ℝ),
      ‖M‖ = 1 → variance (fun ω ↦ v r q ω ⬝ᵥ (M *ᵥ v r q ω)) (P r) ≤ ε₀)
    (hG_meas : AEMeasurable (fun ω ↦ ((blockAdjacencyMatrix (fun q ↦ ξ r q ω)
      (fun q ↦ v r q ω)).map Complex.ofReal - z • 1)⁻¹) (P r))
    (hG_bdd : ∀ ω, ‖((blockAdjacencyMatrix (fun q ↦ ξ r q ω)
      (fun q ↦ v r q ω)).map Complex.ofReal - z • 1)⁻¹‖ ≤ η₀⁻¹)
    (hGer_bdd : ∀ a ω, ‖((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
      Complex.ofReal - z • 1)⁻¹‖ ≤ η₀⁻¹)
    (hGer_meas : ∀ a, AEMeasurable (fun ω ↦ ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
      Complex.ofReal - z • 1)⁻¹) (P r))
    (hGer_ind : ∀ a, IndepFun (fun ω ↦ ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
      Complex.ofReal - z • 1)⁻¹) (v r a) (P r))
    (htr_er_le : ∀ (a : UpperPair (R r)) (p' q' : Fin (R r)),
      ∫ ω, ‖(blockCrossCovℂ (D r) p' q' * ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
        (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
        Complex.ofReal - z • 1)⁻¹).trace -
        ∫ ω', (blockCrossCovℂ (D r) p' q' * ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω')
          (fun b ↦ blockUnitVec b.1.1 (v r b ω')) (fun b ↦ blockUnitVec b.1.2 (v r b ω')) a).map
          Complex.ofReal - z • 1)⁻¹).trace ∂(P r)‖ ^ 2 ∂(P r) ≤
      2 * V r + 32 * C₀ ^ 2 * (D r : ℝ)⁻¹)
    (p₀ q₀ : Fin (R r)) (a : UpperPair (R r)) (s : Bool) :
    let _ : Nonempty (Fin (R r) × Fin (D r)) := ⟨(p₀, ⟨0, hDr⟩)⟩
    let G : Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun ω ↦
      ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map Complex.ofReal - z • 1)⁻¹
    let Z_pq : Ω r → ℂ := fun ω ↦ (blockCrossCovℂ (D r) p₀ q₀ * G ω).trace
    let Z_pq_c : Ω r → ℂ := fun ω ↦ Z_pq ω - ∫ ω', Z_pq ω' ∂(P r)
    ‖∫ ω, (ξ r a ω : ℂ) *
        (vecOfReal (blockUnitVec q₀ (v r a ω)) ⬝ᵥ
          (G ω *ᵥ vecOfReal (pairLeft (fun b ↦ v r b ω) a s))) *
        star (Z_pq_c ω) ∂(P r)‖ ≤
      p r * (5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀) := by
  intro _ G Z_pq Z_pq_c
  let G_er_a : Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun ω ↦
    ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
      Complex.ofReal - z • 1)⁻¹
  let i₁ := pairLeftBlock a s
  let i₂ := pairRightBlock a s
  let N_a : Ω r → ℂ := fun ω ↦ woodburyNum (G_er_a ω)
    (blockUnitVec q₀ (v r a ω)) (blockUnitVec i₁ (v r a ω)) (blockUnitVec i₂ (v r a ω))
  let A_a : Ω r → ℂ := fun ω ↦
    rankTwoDenom (G_er_a ω) 1 (blockUnitVec i₁ (v r a ω)) (blockUnitVec i₂ (v r a ω))
  let Z_er : Ω r → ℂ := fun ω ↦ (blockCrossCovℂ (D r) p₀ q₀ * G_er_a ω).trace
  let Z_er_c : Ω r → ℂ := fun ω ↦ Z_er ω - ∫ ω', Z_er ω' ∂(P r)
  have hbdd_v := hv_bdd r a
  have hξ01 := (hξ_bern r a).2
  have hbdd_a : ∀ᵐ ω ∂(P r), |ξ r a ω| ≤ 1 ∧ ‖WithLp.toLp 2 (v r a ω)‖ ^ 2 ≤ C₀ := by
    filter_upwards [hξ01, hbdd_v] with ω h01 hvω
    refine ⟨?_, hvω⟩
    rcases mem_insert_iff.mp h01 with h0 | h1
    · simp [h0]
    · have h1' : ξ r a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
  have hA_re : ∀ᵐ ω ∂(P r), 1 / 2 ≤ (A_a ω).re := by
    filter_upwards [hbdd_v] with ω hvω
    have hS := isHermitian_symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a
    have hu₁ : ‖WithLp.toLp 2 (blockUnitVec i₁ (v r a ω))‖ ^ 2 ≤ C₀ := by simpa using hvω
    have hu₂ : ‖WithLp.toLp 2 (blockUnitVec i₂ (v r a ω))‖ ^ 2 ≤ C₀ := by simpa using hvω
    have hη' : 6 * |(1 : ℝ)| * C₀ ≤ |z.im| := by
      rw [abs_one, mul_one, abs_of_pos hz_pos]; exact h6C₀
    exact IsHermitian.re_rankTwoDenom_ge_half hS hu₁ hu₂ hz_pos.ne' hη'
  obtain ⟨hN_meas, hA_meas, hA_norm, hA_bdd_hi, hN_norm, hΦ_norm⟩ :=
    blockWoodbury_denom_and_num_bounds q₀ i₁ i₂ (hv_meas r a) (hGer_meas a)
      hC₀ hη₀_ge1 hη₀_pos hη₀_12 (hGer_bdd a) hbdd_v hA_re
  have hwood_ae : (fun ω ↦ (ξ r a ω : ℂ) *
      (vecOfReal (blockUnitVec q₀ (v r a ω)) ⬝ᵥ
        (G ω *ᵥ vecOfReal (pairLeft (fun b ↦ v r b ω) a s))) *
      star (Z_pq_c ω)) =ᵐ[P r]
      fun ω ↦ (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_pq_c ω) := by
    filter_upwards [hbdd_v, hξ01] with ω hvω h01
    have hw := woodbury_blockAdjacency_bilinear (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)
      a s hvω hz_pos.ne' h6C₀ h01 (blockUnitVec q₀ (v r a ω))
    dsimp only at hw ⊢
    rw [pairLeft_eq_blockUnitVec _ a s] at hw ⊢
    rw [pairRight_eq_blockUnitVec _ a s] at hw
    dsimp only [G, N_a, A_a, G_er_a, i₁, i₂]
    rw [hw]
  have hZ_diff := (blockTraceVar_erase_le hDr p₀ q₀ (hξ_meas r) (hv_meas r) a hC₀ hη₀_ge1
    hbdd_a hz).1
  have hA_lp : MemLp A_a 2 (P r) := MemLp.of_bound hA_meas.aestronglyMeasurable 2 hA_bdd_hi
  have hN_lp : MemLp N_a 2 (P r) := MemLp.of_bound hN_meas.aestronglyMeasurable 2 hN_norm
  have hZer_lp : MemLp Z_er_c 2 (P r) :=
    (blockTrace_memLp hDr p₀ q₀ (hGer_meas a) (hGer_bdd a)).sub (memLp_const _)
  have hZpq_lp : MemLp Z_pq_c 2 (P r) :=
    (blockTrace_memLp hDr p₀ q₀ hG_meas hG_bdd).sub (memLp_const _)
  have hR_err := blockWoodbury_quotient_erase_err_le (hξ_meas r a) (hp0 r) hC₀ hη₀_ge1
    (hξ_bern r a) hN_meas hA_meas hZpq_lp hZer_lp hΦ_norm hZ_diff
  have hfactor : ∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r) =
      (p r : ℂ) * ∫ ω, (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r) := by
    let c_er : ℂ := ∫ ω', Z_er ω' ∂(P r)
    let ψ : (Fin (D r) → ℝ) ×
        (∀ _ : {b : UpperPair (R r) // b ≠ a}, ℝ × (Fin (D r) → ℝ)) → ℂ := fun q ↦
      (woodburyNum (eraseResolventOfTuple a z q.2)
          (blockUnitVec q₀ q.1) (blockUnitVec i₁ q.1) (blockUnitVec i₂ q.1) /
        rankTwoDenom (eraseResolventOfTuple a z q.2) 1
          (blockUnitVec i₁ q.1) (blockUnitVec i₂ q.1)) *
        star ((blockCrossCovℂ (D r) p₀ q₀ * eraseResolventOfTuple a z q.2).trace - c_er)
    have hψ_meas : Measurable ψ := measurable_eraseWoodburyStarKernel p₀ q₀ i₁ i₂ a z c_er
    have hΦZ_int : Integrable (fun ω ↦ (N_a ω / A_a ω) * star (Z_er_c ω)) (P r) := by
      refine ((hZer_lp.integrable one_le_two).norm.const_mul 4).mono'
        (((hN_meas.div hA_meas).mul
          (Complex.continuous_conj.measurable.comp_aemeasurable
            hZer_lp.aemeasurable)).aestronglyMeasurable) ?_
      filter_upwards [hΦ_norm] with ω hΦω
      rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right hΦω (norm_nonneg _)
    have hcomp_eq : (fun ω ↦ (N_a ω / A_a ω) * star (Z_er_c ω)) =
        fun ω ↦ ψ (v r a ω, fun b ↦ (ξ r b.1 ω, v r b.1 ω)) := by
      ext ω; dsimp only [ψ, N_a, A_a, Z_er_c, Z_er, G_er_a, c_er]
      rw [eraseResolventOfTuple_apply (fun b ↦ ξ r b ω) (fun b ↦ v r b ω) a z]
    have hmul_eq : (fun ω ↦ (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_er_c ω)) =
        fun ω ↦ (ξ r a ω : ℂ) * ψ (v r a ω, fun b ↦ (ξ r b.1 ω, v r b.1 ω)) := by
      ext ω; rw [mul_assoc, ← congr_fun hcomp_eq ω]
    rw [hmul_eq, hcomp_eq]
    exact integral_xi_mul_of_indep_erase (hξ_meas r) (hiξ r) (hv_meas r) (hiv_ind r) (hξv r)
      a (hp0 r) (hξ_bern r a) hψ_meas (hcomp_eq ▸ hΦZ_int)
  have hB_stat (k₁ k₂ : Fin (R r)) :=
    blockUnitVec_bilinear_mean_and_var hDr k₁ k₂ (hv4 r a) (hv_iso r a) hε₀.le
      (hvar_q a) (hGer_meas a) hη₀_pos (hGer_bdd a) (hGer_ind a)
  have hB1 := hB_stat q₀ i₁; have hB2 := hB_stat i₁ i₂; have hB3 := hB_stat i₁ i₁
  have hB4 := hB_stat q₀ i₂; have hB5 := hB_stat i₂ i₂
  let B_f (k₁ k₂ : Fin (R r)) : Ω r → ℂ := fun ω ↦
    vecOfReal (blockUnitVec k₁ (v r a ω)) ⬝ᵥ (G_er_a ω *ᵥ vecOfReal (blockUnitVec k₂ (v r a ω)))
  let T_f (p' q' : Fin (R r)) : Ω r → ℂ := fun ω ↦ (blockCrossCovℂ (D r) p' q' * G_er_a ω).trace
  have hT_bdd (p' q' : Fin (R r)) (ω : Ω r) : ‖T_f p' q' ω‖ ≤ 1 :=
    (norm_trace_blockCrossCovℂ_mul_le hDr p' q' (G_er_a ω)).trans
      ((hGer_bdd a ω).trans (inv_le_one_of_one_le₀ hη₀_ge1))
  have hT_lp (p' q' : Fin (R r)) : MemLp (T_f p' q') 2 (P r) :=
    blockTrace_memLp hDr p' q' (hGer_meas a) (hGer_bdd a)
  have hB_bdd (k₁ k₂ : Fin (R r)) : ∀ᵐ ω ∂(P r), ‖B_f k₁ k₂ ω‖ ≤ 1 := by
    filter_upwards [hbdd_v] with ω hvω
    have hb := norm_dotProduct_mulVec_vecOfReal_le (G_er_a ω)
      (blockUnitVec k₁ (v r a ω)) (blockUnitVec k₂ (v r a ω))
    rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec, mul_assoc, ← sq] at hb
    have hC_div : η₀⁻¹ * C₀ ≤ 1 := by rw [inv_mul_eq_div, div_le_iff₀ hη₀_pos]; linarith
    exact (hb.trans (mul_le_mul (hGer_bdd a ω) hvω (sq_nonneg _) (by positivity))).trans hC_div
  have hB_lp (k₁ k₂ : Fin (R r)) : MemLp (B_f k₁ k₂) 2 (P r) :=
    MemLp.of_bound
      (aemeasurable_dotProduct_mulVec_blockUnitVec k₁ k₂ (hv_meas r a)
        (hGer_meas a)).aestronglyMeasurable 1 (hB_bdd k₁ k₂)
  let U_er : ℝ := 2 * V r + 32 * C₀ ^ 2 * (D r : ℝ)⁻¹ + 2 * ε₀
  have hη_sq_le : η₀⁻¹ ^ 2 ≤ 1 := by
    have h1 : η₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hη₀_ge1
    nlinarith only [h1, inv_nonneg.mpr hη₀_pos.le]
  have hVar_B {k₁ k₂ : Fin (R r)}
      (hB_sub : ∫ ω, ‖B_f k₁ k₂ ω - ∫ ω', T_f k₂ k₁ ω' ∂(P r)‖ ^ 2 ∂(P r) ≤
        2 * ε₀ * η₀⁻¹ ^ 2 +
          ∫ ω, ‖T_f k₂ k₁ ω - ∫ ω', T_f k₂ k₁ ω' ∂(P r)‖ ^ 2 ∂(P r))
      (hm : ∫ ω, B_f k₁ k₂ ω ∂(P r) = ∫ ω, T_f k₂ k₁ ω ∂(P r)) :
      ∫ ω, ‖B_f k₁ k₂ ω - ∫ ω', B_f k₁ k₂ ω' ∂(P r)‖ ^ 2 ∂(P r) ≤ U_er := by
    rw [hm]; have h1 := htr_er_le a k₂ k₁; dsimp only [U_er, T_f] at hB_sub ⊢; nlinarith
  have hT_v (p' q' : Fin (R r)) :
      ∫ ω, ‖T_f p' q' ω - ∫ ω', T_f p' q' ω' ∂(P r)‖ ^ 2 ∂(P r) ≤ U_er := by
    have := htr_er_le a p' q'; dsimp only [U_er, T_f] at this ⊢; linarith
  have happrox := blockWoodbury_denom_num_approx_var
    (hB_lp q₀ i₁) (hB_lp i₁ i₂) (hB_lp i₁ i₁) (hB_lp q₀ i₂) (hB_lp i₂ i₂)
    (hT_lp i₁ q₀) (hT_lp i₂ i₁) (hT_lp i₁ i₁) (hT_lp i₂ q₀)
    (hB_bdd q₀ i₁) (hB_bdd i₁ i₂) (hB_bdd i₁ i₁) (hB_bdd q₀ i₂) (hB_bdd i₂ i₂)
    (hT_bdd i₁ q₀) (hT_bdd i₂ i₁) (hT_bdd i₁ i₁) (hT_bdd i₂ q₀)
    hB1.1 hB2.1 hB3.1 hB4.1
    (hVar_B hB2.2 hB2.1) (hVar_B hB3.2 hB3.1) (hVar_B hB5.2 hB5.1)
    (hVar_B hB1.2 hB1.1) (hVar_B hB4.2 hB4.1)
    (hT_v i₁ q₀) (hT_v i₂ i₁) (hT_v i₁ i₁) (hT_v i₂ q₀)
  obtain ⟨hΨ_lp, hA_var, hΨ_var, hN_Ψ_sq⟩ := happrox
  have hA_eq : A_a = fun ω ↦ ((1 : ℂ) + B_f i₁ i₂ ω) * ((1 : ℂ) + B_f i₁ i₂ ω) -
      B_f i₂ i₂ ω * B_f i₁ i₁ ω := by
    ext ω; dsimp only [A_a, B_f]; rw [rankTwoDenom_def]
    simp only [Complex.ofReal_one, one_mul, one_pow]; ring
  have hN_eq : N_a = fun ω ↦ B_f q₀ i₁ ω * ((1 : ℂ) + B_f i₁ i₂ ω) -
      B_f i₁ i₁ ω * B_f q₀ i₂ ω := by
    ext ω; dsimp only [N_a, B_f]; rw [woodburyNum_def]
  have hU_nn : 0 ≤ U_er := by
    dsimp only [U_er]
    have := hV_nonneg r; have := sq_nonneg C₀; have := inv_nonneg.mpr hD_pos.le
    nlinarith only [this, ‹0 ≤ V r›, ‹0 ≤ C₀ ^ 2›, hε₀]
  have hZer_mean : ∫ ω, Z_er_c ω ∂(P r) = 0 := by
    rw [integral_sub ((hT_lp p₀ q₀).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]; dsimp only [T_f, Z_er]; exact sub_self _
  have hZer_sq : ∫ ω, ‖Z_er_c ω‖ ^ 2 ∂(P r) ≤ U_er := hT_v p₀ q₀
  have hmain_int : ‖∫ ω, (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r)‖ ≤ 2048 * U_er := by
    rw [hN_eq, hA_eq]; rw [hA_eq] at hA_lp; rw [hN_eq] at hN_lp
    exact blockWoodbury_quotient_star_integral_le hU_nn hN_lp hA_lp hΨ_lp hZer_lp
      (hA_re.mono fun ω hω ↦ by rwa [← congr_fun hA_eq ω])
      (hN_norm.mono fun ω hω ↦ by rwa [← congr_fun hN_eq ω])
      hZer_mean hZer_sq hA_var hΨ_var hN_Ψ_sq
  rw [integral_congr_ae hwood_ae]
  have htri : ‖∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_pq_c ω) ∂(P r)‖ ≤
      ‖∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_pq_c ω) ∂(P r) -
        ∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r)‖ +
      ‖∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r)‖ :=
    (norm_le_insert' _ _).trans_eq (add_comm _ _)
  have htri2 : ‖∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_er_c ω) ∂(P r)‖ ≤
      p r * (2048 * U_er) := by
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 r)]
    exact mul_le_mul_of_nonneg_left hmain_int (hp0 r)
  calc
    ‖∫ ω, (ξ r a ω : ℂ) * (N_a ω / A_a ω) * star (Z_pq_c ω) ∂(P r)‖
        ≤ p r * (16 * C₀ * (D r : ℝ)⁻¹) + p r * (2048 * U_er) :=
          htri.trans (add_le_add hR_err htri2)
    _ ≤ p r * (5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀) := by
        have hV := hV_nonneg r; have hC2 := sq_nonneg C₀; have hDi := inv_nonneg.mpr hD_pos.le
        dsimp only [U_er]; rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hV, hC2, hDi]) (hp0 r)

/-- **Lemma `\ref{l:var3}` (`main.tex` lines 976–1028)**: for sufficiently large spectral height
`η₀ > 0` and every `z : ℂ` with `η₀ ≤ z.im`, the maximum variance
`sup_{p, q : Fin (R r)} Var(tr(Q^{pq} G_r(z)))` of the isotropic block resolvent traces
converges to `0` as `r → ∞`. -/
theorem tendsto_sup_integral_norm_trace_blockCrossCov_mul_inv_blockAdjacencyMatrix
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)),
      secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₀ : ℝ}
    (hv_bdd : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀) :
    ∃ η₀ > 0, ∀ z : ℂ, η₀ ≤ z.im →
      Tendsto (fun r ↦ ⨆ (p₀ : Fin (R r)) (q₀ : Fin (R r)),
        ∫ ω, ‖((blockCrossCov (D r) p₀ q₀).map Complex.ofReal *
            ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map
              Complex.ofReal - z • 1)⁻¹).trace -
          ∫ ω', ((blockCrossCov (D r) p₀ q₀).map Complex.ofReal *
            ((blockAdjacencyMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).map
              Complex.ofReal - z • 1)⁻¹).trace ∂(P r)‖ ^ 2 ∂(P r))
        atTop (𝓝 0) := by
  obtain ⟨hv_ind_fin, hv_lp_fin, hv_var_fin⟩ :=
    (hasQuadraticFormConcentration_def _ _ _ _).mp hv_conc
  have hC₀ : 0 ≤ C₀ := by
    obtain ⟨r₀, hr₀⟩ := (hR.eventually (eventually_ge_atTop 2)).exists
    let q₀ : UpperPair (R r₀) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
    obtain ⟨ω₀, hω₀⟩ := (hv_bdd r₀ q₀).exists
    exact (sq_nonneg _).trans hω₀
  let K₀ : ℝ := (c + 1) * (2048 + 3072)
  let η₀ : ℝ := max (max 2 (12 * C₀)) (2 * K₀ + 1)
  have hη₀_ge2 : 2 ≤ η₀ := (le_max_left 2 _).trans (le_max_left _ _)
  have hη₀_ge1 : 1 ≤ η₀ := by linarith
  have hη₀_pos : 0 < η₀ := zero_lt_one.trans_le hη₀_ge1
  have hη₀_12 : 12 * C₀ ≤ η₀ := (le_max_right 2 _).trans (le_max_left _ _)
  have hη₀_K : 2 * K₀ + 1 ≤ η₀ := le_max_right _ _
  refine ⟨η₀, hη₀_pos, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := hη₀_pos.trans_le hz
  have hz_ge1 : 1 ≤ z.im := hη₀_ge1.trans hz
  have h6C₀ : 6 * C₀ ≤ z.im := by linarith
  have hiv_ind (r : ℕ) : iIndepFun (v r) (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    have hcomp : v r = (fun i ↦ v r (e.symm i)) ∘ e := funext fun q ↦ by simp [e]
    rw [hcomp]; exact (hv_ind_fin r).precomp (g := e) e.injective
  have hv4 (r : ℕ) (q : UpperPair (R r)) :
      MemLp (fun ω ↦ WithLp.toLp 2 (v r q ω)) 4 (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    simpa [e] using hv_lp_fin r (e q)
  have hv_meas (r : ℕ) (q : UpperPair (R r)) : AEMeasurable (v r q) (P r) :=
    aemeasurable_of_memLp_toLp (hv4 r q)
  simp_rw [← blockCrossCovℂ_def]
  let V : ℕ → ℝ := fun r ↦ ⨆ (p₀ : Fin (R r)) (q₀ : Fin (R r)),
    ∫ ω, ‖(blockCrossCovℂ (D r) p₀ q₀ *
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map
          Complex.ofReal - z • 1)⁻¹).trace -
      ∫ ω', (blockCrossCovℂ (D r) p₀ q₀ *
        ((blockAdjacencyMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).map
          Complex.ofReal - z • 1)⁻¹).trace ∂(P r)‖ ^ 2 ∂(P r)
  change Tendsto V atTop (𝓝 0)
  have hV_nonneg (r : ℕ) : 0 ≤ V r :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hhalf_pos : 0 < η₀ / 2 := half_pos hη₀_pos
  let ε₀ : ℝ := min 1 ((δ * (η₀ / 2)) / (2 * ((c + 1) * 4096 + 1)))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hev_R := hR.eventually (eventually_ge_atTop 2)
  have hev_D := hD.eventually (eventually_ge_atTop 1)
  have hev_c := hc_lim.eventually (Metric.ball_mem_nhds c zero_lt_one)
  have hev_var := hv_var_fin ε₀ hε₀
  have hrad_pos : 0 < δ * (η₀ / 2) / 2 := div_pos (mul_pos hδ hhalf_pos) zero_lt_two
  have hev_D_small : ∀ᶠ r in atTop,
      (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ < δ * (η₀ / 2) / 2 := by
    have hlim0 : Tendsto (fun r ↦ (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have h := (tendsto_natCast_atTop_atTop.comp hD).inv_tendsto_atTop.const_mul
        ((c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2))
      rwa [mul_zero] at h
    filter_upwards [hlim0.eventually (Metric.ball_mem_nhds (0 : ℝ) hrad_pos)] with r hr
    have hnn : 0 ≤ (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ :=
      mul_nonneg
        (mul_nonneg (by linarith only [hc])
          (by have := sq_nonneg C₀; nlinarith only [hC₀, ‹0 ≤ C₀ ^ 2›]))
        (inv_nonneg.mpr (Nat.cast_nonneg (D r)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr
    exact hr
  obtain ⟨N, hN⟩ :=
    (hev_R.and (hev_D.and (hev_c.and (hev_var.and hev_D_small)))).exists_forall_of_atTop
  refine ⟨N, fun r hr ↦ ?_⟩
  obtain ⟨hRr, hDr, hcr, hvar_r, hDr_small⟩ := hN r hr
  have hR_pos : 0 < R r := by omega
  have hD_pos : (0 : ℝ) < D r := Nat.cast_pos.mpr hDr
  have hcr_le : (R r : ℝ) * p r / (D r : ℝ) ≤ c + 1 := by
    rw [Real.dist_eq, abs_lt] at hcr; linarith
  have hvar_q (q : UpperPair (R r)) (M : Matrix (Fin (D r)) (Fin (D r)) ℝ) (hM : ‖M‖ = 1) :
      variance (fun ω ↦ v r q ω ⬝ᵥ (M *ᵥ v r q ω)) (P r) ≤ ε₀ := by
    let e := Fintype.equivFin (UpperPair (R r))
    simpa [e] using (hvar_r (e q) M hM).le
  let G : Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun ω ↦
    ((blockAdjacencyMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map Complex.ofReal - z • 1)⁻¹
  let G_er : UpperPair (R r) → Ω r →
      Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun a ω ↦
    ((symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω)) (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map
      Complex.ofReal - z • 1)⁻¹
  have hG_meas : AEMeasurable G (P r) := aemeasurable_inv_blockAdjacency (hξ_meas r) (hv_meas r) z
  have hG_bdd (ω : Ω r) : ‖G ω‖ ≤ η₀⁻¹ := by
    have hb := (isHermitian_blockAdjacencyMatrix (fun q ↦ ξ r q ω)
      (fun q ↦ v r q ω)).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz_pos.ne'
    change ‖G ω‖ ≤ |z.im|⁻¹ at hb
    rw [abs_of_pos hz_pos] at hb
    exact hb.trans (inv_anti₀ hη₀_pos hz)
  have hGer_bdd (a : UpperPair (R r)) (ω : Ω r) : ‖G_er a ω‖ ≤ η₀⁻¹ := by
    have hb := (isHermitian_symmetricRankTwoSumErase (fun b ↦ ξ r b ω)
      (fun b ↦ blockUnitVec b.1.1 (v r b ω))
      (fun b ↦ blockUnitVec b.1.2 (v r b ω)) a).map_ofReal.l2_opNorm_inv_sub_smul_one_le
      hz_pos.ne'
    change ‖G_er a ω‖ ≤ |z.im|⁻¹ at hb
    rw [abs_of_pos hz_pos] at hb
    exact hb.trans (inv_anti₀ hη₀_pos hz)
  have hGer_meas (a : UpperPair (R r)) : AEMeasurable (G_er a) (P r) :=
    aemeasurable_inv_blockAdjacencyErase (hξ_meas r) (hv_meas r) a z
  have hGer_ind (a : UpperPair (R r)) : IndepFun (G_er a) (v r a) (P r) :=
    indepFun_eraseResolvent_self (hξ_meas r) (hiξ r) (hv_meas r) (hiv_ind r) (hξv r) a z
  have htr_le (p' q' : Fin (R r)) :
      ∫ ω, ‖(blockCrossCovℂ (D r) p' q' * G ω).trace -
        ∫ ω', (blockCrossCovℂ (D r) p' q' * G ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤ V r := by
    dsimp only [V]
    let F_tr (p'' q'' : Fin (R r)) : ℝ :=
      ∫ ω, ‖(blockCrossCovℂ (D r) p'' q'' * G ω).trace -
        ∫ ω', (blockCrossCovℂ (D r) p'' q'' * G ω').trace ∂(P r)‖ ^ 2 ∂(P r)
    have h1 : F_tr p' q' ≤ ⨆ q'', F_tr p' q'' :=
      le_ciSup (f := fun q'' ↦ F_tr p' q'') (Finite.bddAbove_range _) q'
    have h2 : (⨆ q'', F_tr p' q'') ≤ ⨆ p'', ⨆ q'', F_tr p'' q'' :=
      le_ciSup (f := fun p'' ↦ ⨆ q'', F_tr p'' q'') (Finite.bddAbove_range _) p'
    exact h1.trans h2
  have htr_er_le (a : UpperPair (R r)) (p' q' : Fin (R r)) :
      ∫ ω, ‖(blockCrossCovℂ (D r) p' q' * G_er a ω).trace -
        ∫ ω', (blockCrossCovℂ (D r) p' q' * G_er a ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤
      2 * V r + 32 * C₀ ^ 2 * (D r : ℝ)⁻¹ := by
    have hbdd_a : ∀ᵐ ω ∂(P r), |ξ r a ω| ≤ 1 ∧ ‖WithLp.toLp 2 (v r a ω)‖ ^ 2 ≤ C₀ := by
      filter_upwards [(hξ_bern r a).2, hv_bdd r a] with ω hξ01 hvω
      refine ⟨?_, hvω⟩
      rcases mem_insert_iff.mp hξ01 with h0 | h1
      · simp [h0]
      · have h1' : ξ r a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
    have h1 := (blockTraceVar_erase_le hDr p' q' (hξ_meas r) (hv_meas r) a hC₀ hη₀_ge1
      hbdd_a hz).2
    have hD1 : (1 : ℝ) ≤ D r := by exact_mod_cast hDr
    have hD_sq : ((D r : ℝ))⁻¹ ^ 2 ≤ (D r : ℝ)⁻¹ := by
      nlinarith [inv_nonneg.mpr hD_pos.le, inv_le_one_of_one_le₀ hD1]
    have hη_inv : (η₀ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hrem : 2 * (4 * C₀ / ((D r : ℝ) * η₀ ^ 2)) ^ 2 ≤ 32 * C₀ ^ 2 * (D r : ℝ)⁻¹ := by
      have h1' : (η₀ ^ 2)⁻¹ ^ 2 ≤ 1 := by
        nlinarith only [hη_inv, inv_nonneg.mpr (sq_nonneg η₀)]
      calc
        2 * (4 * C₀ / ((D r : ℝ) * η₀ ^ 2)) ^ 2
            = 32 * C₀ ^ 2 * ((D r : ℝ)⁻¹ ^ 2 * (η₀ ^ 2)⁻¹ ^ 2) := by ring
        _ ≤ 32 * C₀ ^ 2 * ((D r : ℝ)⁻¹ * 1) := by gcongr
        _ = 32 * C₀ ^ 2 * (D r : ℝ)⁻¹ := by ring
    exact h1.trans (by linarith only [hrem, htr_le p' q'])
  have hactive (p₀ q₀ : Fin (R r)) (a : UpperPair (R r)) (s : Bool) :
      let Z_pq : Ω r → ℂ := fun ω ↦ (blockCrossCovℂ (D r) p₀ q₀ * G ω).trace
      let Z_pq_c : Ω r → ℂ := fun ω ↦ Z_pq ω - ∫ ω', Z_pq ω' ∂(P r)
      ‖∫ ω, (ξ r a ω : ℂ) *
          (vecOfReal (blockUnitVec q₀ (v r a ω)) ⬝ᵥ
            (G ω *ᵥ vecOfReal (pairLeft (fun b ↦ v r b ω) a s))) *
          star (Z_pq_c ω) ∂(P r)‖ ≤
        p r * (5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀) :=
    blockTraceVar_active_term_le hp0 hξ_meas hiξ hξ_bern hiv_ind hv4 hv_meas hξv hv_iso hC₀
      hv_bdd hη₀_ge1 hη₀_pos hη₀_12 hz hz_pos h6C₀ hV_nonneg hε₀ hDr hD_pos hvar_q
      hG_meas hG_bdd hGer_bdd hGer_meas hGer_ind htr_er_le p₀ q₀ a s
  have hvar_pq (p₀ q₀ : Fin (R r)) :
      η₀ * ∫ ω, ‖(blockCrossCovℂ (D r) p₀ q₀ * G ω).trace -
          ∫ ω', (blockCrossCovℂ (D r) p₀ q₀ * G ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤
        K₀ * V r + (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ +
          (c + 1) * 4096 * ε₀ := by
    let Z_pq : Ω r → ℂ := fun ω ↦ (blockCrossCovℂ (D r) p₀ q₀ * G ω).trace
    let Z_pq_c : Ω r → ℂ := fun ω ↦ Z_pq ω - ∫ ω', Z_pq ω' ∂(P r)
    have hZ_lp : MemLp Z_pq 2 (P r) := blockTrace_memLp hDr p₀ q₀ hG_meas hG_bdd
    have hZc_lp : MemLp Z_pq_c 2 (P r) := hZ_lp.sub (memLp_const _)
    have hres_id (ω : Ω r) : z * Z_pq ω + (blockCrossCovℂ (D r) p₀ q₀).trace =
        (blockCrossCovℂ (D r) p₀ q₀ *
          ((blockAdjacencyMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal *
            G ω)).trace := by
      have hinv : ((blockAdjacencyMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal -
          z • 1) * G ω = 1 :=
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
          ((isHermitian_blockAdjacencyMatrix _ _).map_ofReal.isUnit_sub_smul_one_of_im_ne_zero
            hz_pos.ne'))
      have h2 : (blockAdjacencyMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal *
          G ω = z • G ω + 1 := by
        have hsub : (blockAdjacencyMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal *
            G ω - z • G ω = 1 := by simpa [Matrix.sub_mul, Matrix.smul_mul] using hinv
        rw [← hsub]; simp
      rw [h2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
    have hcenter_id : z * ∫ ω, ‖Z_pq_c ω‖ ^ 2 ∂(P r) =
        ∫ ω, (z * Z_pq ω + (blockCrossCovℂ (D r) p₀ q₀).trace) * star (Z_pq_c ω) ∂(P r) := by
      have hpt (ω : Ω r) : (z * Z_pq ω + (blockCrossCovℂ (D r) p₀ q₀).trace) * star (Z_pq_c ω) =
          z * ((‖Z_pq_c ω‖ ^ 2 : ℝ) : ℂ) +
            (z * ∫ ω', Z_pq ω' ∂(P r) + (blockCrossCovℂ (D r) p₀ q₀).trace) * star (Z_pq_c ω) := by
        have h1 : Z_pq_c ω * star (Z_pq_c ω) = ((‖Z_pq_c ω‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have h2 : Z_pq ω = Z_pq_c ω + ∫ ω', Z_pq ω' ∂(P r) := by dsimp only [Z_pq_c]; ring
        rw [h2]; linear_combination z * h1
      have h1 : Integrable (fun ω ↦ z * ((‖Z_pq_c ω‖ ^ 2 : ℝ) : ℂ)) (P r) :=
        (((memLp_two_iff_integrable_sq_norm
          hZc_lp.aestronglyMeasurable).mp hZc_lp).ofReal).const_mul z
      have hstar_int : Integrable (fun ω ↦ star (Z_pq_c ω)) (P r) :=
        (hZc_lp.integrable one_le_two).norm.mono'
          (Complex.continuous_conj.measurable.comp_aemeasurable
            hZc_lp.aemeasurable).aestronglyMeasurable
          (.of_forall fun ω ↦ by simp)
      have h2 : Integrable (fun ω ↦
          (z * ∫ ω', Z_pq ω' ∂(P r) + (blockCrossCovℂ (D r) p₀ q₀).trace) *
            star (Z_pq_c ω)) (P r) :=
        hstar_int.const_mul _
      have hzero : ∫ ω, star (Z_pq_c ω) ∂(P r) = 0 := by
        simp_rw [Complex.star_def]
        rw [integral_conj, integral_sub (hZ_lp.integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul]; simp
      rw [integral_congr_ae (.of_forall hpt), integral_add h1 h2, integral_const_mul,
        integral_complex_ofReal, integral_const_mul, hzero, mul_zero, add_zero]
    have hGT (ω : Ω r) : (G ω)ᵀ = G ω :=
      IsHermitian.transpose_inv_map_ofReal_sub_smul_one (isHermitian_blockAdjacencyMatrix _ _) z
    simp_rw [hres_id, trace_blockCrossCovℂ_mul_blockAdjacency_mul p₀ q₀ _ _ (hGT _)] at hcenter_id
    let term_a (a : UpperPair (R r)) (ω : Ω r) : ℂ :=
      (ξ r a ω : ℂ) *
        ((if q₀ = a.1.1 then
            vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
              (G ω *ᵥ vecOfReal (blockUnitVec a.1.2 (v r a ω))) else 0) +
         (if q₀ = a.1.2 then
            vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
              (G ω *ᵥ vecOfReal (blockUnitVec a.1.1 (v r a ω))) else 0)) *
        star (Z_pq_c ω)
    have hsum_id : ∫ ω, ((D r : ℕ) : ℂ)⁻¹ *
        (∑ a : UpperPair (R r), (ξ r a ω : ℂ) *
          ((if q₀ = a.1.1 then
              vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec a.1.2 (v r a ω))) else 0) +
           (if q₀ = a.1.2 then
              vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec a.1.1 (v r a ω))) else 0))) *
        star (Z_pq_c ω) ∂(P r) =
        ((D r : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair (R r), ∫ ω, term_a a ω ∂(P r) := by
      have hint_a (a : UpperPair (R r)) : Integrable (term_a a) (P r) := by
        refine ((hZc_lp.integrable one_le_two).norm.const_mul (2 * C₀)).mono' ?_ ?_
        · have hm1 : AEMeasurable (fun ω ↦ if q₀ = a.1.1 then
              vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec a.1.2 (v r a ω))) else 0) (P r) := by
            split_ifs
            · exact aemeasurable_dotProduct_mulVec_blockUnitVec p₀ a.1.2 (hv_meas r a) hG_meas
            · exact aemeasurable_const
          have hm2 : AEMeasurable (fun ω ↦ if q₀ = a.1.2 then
              vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec a.1.1 (v r a ω))) else 0) (P r) := by
            split_ifs
            · exact aemeasurable_dotProduct_mulVec_blockUnitVec p₀ a.1.1 (hv_meas r a) hG_meas
            · exact aemeasurable_const
          exact ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hξ_meas r a)).mul
            (hm1.add hm2)).mul
            (Complex.continuous_conj.measurable.comp_aemeasurable hZc_lp.aemeasurable)
            |>.aestronglyMeasurable
        · filter_upwards [(hξ_bern r a).2, hv_bdd r a] with ω h01 hvω
          have hξle : |ξ r a ω| ≤ 1 := by
            rcases mem_insert_iff.mp h01 with h0 | h1
            · simp [h0]
            · have h1' : ξ r a ω = 1 := mem_singleton_iff.mp h1; simp [h1']
          have hfb (k : Fin (R r)) :
              ‖vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
                (G ω *ᵥ vecOfReal (blockUnitVec k (v r a ω)))‖ ≤ C₀ := by
            have hb := norm_dotProduct_mulVec_vecOfReal_le (G ω)
              (blockUnitVec p₀ (v r a ω)) (blockUnitVec k (v r a ω))
            rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec] at hb
            have hG1 : ‖G ω‖ ≤ 1 := (hG_bdd ω).trans (inv_le_one_of_one_le₀ hη₀_ge1)
            nlinarith [norm_nonneg (G ω), sq_nonneg ‖WithLp.toLp 2 (v r a ω)‖]
          dsimp only [term_a]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          let t1 : ℂ := if q₀ = a.1.1 then
            vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
              (G ω *ᵥ vecOfReal (blockUnitVec a.1.2 (v r a ω))) else 0
          let t2 : ℂ := if q₀ = a.1.2 then
            vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
              (G ω *ᵥ vecOfReal (blockUnitVec a.1.1 (v r a ω))) else 0
          have h1 : ‖t1‖ ≤ C₀ := by
            dsimp only [t1]; split_ifs
            · exact hfb _
            · simp [hC₀]
          have h2 : ‖t2‖ ≤ C₀ := by
            dsimp only [t2]; split_ifs
            · exact hfb _
            · simp [hC₀]
          have hsum_le : ‖t1 + t2‖ ≤ 2 * C₀ := (norm_add_le t1 t2).trans (by linarith)
          have hprod_le : |ξ r a ω| * ‖t1 + t2‖ ≤ 2 * C₀ := by
            nlinarith [abs_nonneg (ξ r a ω), norm_nonneg (t1 + t2)]
          exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      simp_rw [mul_assoc (((D r : ℕ) : ℂ)⁻¹), Finset.sum_mul]
      rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hint_a a]
    let S_act : Finset (UpperPair (R r)) :=
      Finset.univ.filter fun a : UpperPair (R r) ↦ q₀ = a.1.1 ∨ q₀ = a.1.2
    have hS_card : (S_act.card : ℝ) ≤ (R r : ℝ) := by
      let φ : S_act → Fin (R r) := fun x ↦ if q₀ = x.1.1.1 then x.1.1.2 else x.1.1.1
      have hinj : Function.Injective φ := by
        rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hφ
        have ha₁' := (Finset.mem_filter.mp ha₁).2; have ha₂' := (Finset.mem_filter.mp ha₂).2
        change (if q₀ = a₁.1.1 then a₁.1.2 else a₁.1.1) =
          (if q₀ = a₂.1.1 then a₂.1.2 else a₂.1.1) at hφ
        by_cases h1 : q₀ = a₁.1.1 <;> by_cases h2 : q₀ = a₂.1.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hφ
          ext1; ext1; exact Prod.ext (h1.symm.trans h2) hφ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hφ
          have hq : a₁.1.1 = a₂.1.2 := h1.symm.trans (ha₂'.resolve_left h2)
          have hlt : a₂.1.2 < a₂.1.1 := by rw [← hq, ← hφ]; exact a₁.2
          exact absurd hlt (lt_asymm a₂.2)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hφ
          have hq : a₂.1.1 = a₁.1.2 := h2.symm.trans (ha₁'.resolve_left h1)
          have hlt : a₁.1.2 < a₁.1.1 := by rw [← hq, hφ]; exact a₂.2
          exact absurd hlt (lt_asymm a₁.2)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hφ
          ext1; ext1; exact Prod.ext hφ ((ha₁'.resolve_left h1).symm.trans (ha₂'.resolve_left h2))
      have hle := Fintype.card_le_of_injective φ hinj
      simp only [Fintype.card_coe, Fintype.card_fin] at hle; exact_mod_cast hle
    let B_term : ℝ := p r * (5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀)
    have hterm_le (a : UpperPair (R r)) :
        ‖∫ ω, term_a a ω ∂(P r)‖ ≤ if a ∈ S_act then B_term else 0 := by
      have hbranch (s : Bool) (hmem : a ∈ S_act)
          (heq : term_a a = fun ω ↦ (ξ r a ω : ℂ) *
            (vecOfReal (blockUnitVec p₀ (v r a ω)) ⬝ᵥ
              (G ω *ᵥ vecOfReal (pairLeft (fun b ↦ v r b ω) a s))) * star (Z_pq_c ω)) :
          ‖∫ ω, term_a a ω ∂(P r)‖ ≤ if a ∈ S_act then B_term else 0 := by
        have htr_symm (ω : Ω r) :
            (blockCrossCovℂ (D r) q₀ p₀ * G ω).trace =
              (blockCrossCovℂ (D r) p₀ q₀ * G ω).trace := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul, hGT ω, transpose_blockCrossCovℂ,
            Matrix.trace_mul_comm]
        have ha := hactive q₀ p₀ a s; dsimp only at ha
        simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, heq, B_term, Z_pq_c, Z_pq, htr_symm]
          using ha
      by_cases hq1 : q₀ = a.1.1
      · refine hbranch false (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl hq1⟩)
          (funext fun ω ↦ ?_)
        simp [term_a, hq1, pairLeft_def, a.2.ne]
      · by_cases hq2 : q₀ = a.1.2
        · refine hbranch true (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr hq2⟩)
            (funext fun ω ↦ ?_)
          simp [term_a, hq2, pairLeft_def, a.2.ne']
        · have hnmem : a ∉ S_act := by simp [S_act, hq1, hq2]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnmem]; simp [term_a, hq1, hq2]
    have hnorm_lhs : η₀ * ∫ ω, ‖Z_pq_c ω‖ ^ 2 ∂(P r) ≤
        ‖z * (∫ ω, ‖Z_pq_c ω‖ ^ 2 ∂(P r) : ℝ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z)))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnorm_rhs : ‖z * (∫ ω, ‖Z_pq_c ω‖ ^ 2 ∂(P r) : ℝ)‖ =
        (D r : ℝ)⁻¹ * ‖∑ a : UpperPair (R r), ∫ ω, term_a a ω ∂(P r)‖ := by
      rw [hcenter_id, hsum_id, norm_mul, norm_inv, Complex.norm_natCast]
    rw [hnorm_rhs] at hnorm_lhs
    have hsum_act : ∑ a : UpperPair (R r), (if a ∈ S_act then B_term else 0) =
        (S_act.card : ℝ) * B_term := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hterm_nn : 0 ≤ 5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀ := by
      have := hV_nonneg r; have := sq_nonneg C₀; have := inv_nonneg.mpr hD_pos.le; nlinarith
    have hB_nn : 0 ≤ B_term := mul_nonneg (hp0 r) hterm_nn
    have h1 := hnorm_lhs.trans (mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ hterm_le a).trans_eq hsum_act))
      (inv_nonneg.mpr hD_pos.le))
    have h2 : (D r : ℝ)⁻¹ * ((S_act.card : ℝ) * B_term) ≤
        ((R r : ℝ) * p r / (D r : ℝ)) *
          (5120 * V r + (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + 4096 * ε₀) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_card hB_nn)
        (inv_nonneg.mpr hD_pos.le)).trans_eq (by dsimp only [B_term]; ring)
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right hcr_le hterm_nn).trans_eq
      (by dsimp only [K₀]; ring)))
  have : Nonempty (Fin (R r)) := ⟨⟨0, hR_pos⟩⟩
  have hsup_le : η₀ * V r ≤ K₀ * V r + (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ +
      (c + 1) * 4096 * ε₀ := by
    have h1 : V r ≤ (η₀)⁻¹ * (K₀ * V r +
        (c + 1) * (16 * C₀ + 5120 * 32 * C₀ ^ 2) * (D r : ℝ)⁻¹ + (c + 1) * 4096 * ε₀) :=
      ciSup_le fun p₀ ↦ ciSup_le fun q₀ ↦ by
        rw [inv_mul_eq_div, le_div_iff₀ hη₀_pos, mul_comm]; exact hvar_pq p₀ q₀
    rw [inv_mul_eq_div, le_div_iff₀ hη₀_pos, mul_comm] at h1; exact h1
  have hK_mul : K₀ * V r ≤ (η₀ / 2) * V r :=
    mul_le_mul_of_nonneg_right (by linarith) (hV_nonneg r)
  have hε_part : (c + 1) * 4096 * ε₀ ≤ δ * (η₀ / 2) / 2 := by
    have hden_pos : 0 < 2 * ((c + 1) * 4096 + 1) := by positivity
    exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith : (c + 1) * 4096 ≤ (c + 1) * 4096 + 1)
        (by positivity))).trans_eq (by field_simp [hden_pos.ne'])
  have hhalf : (η₀ / 2) * V r < δ * (η₀ / 2) := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg r)]
  exact lt_of_mul_lt_mul_right (by linarith) hhalf_pos.le

end BlockTraceVariance

end Papers.arxiv_2103_03204
