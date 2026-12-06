module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, "Characterization of
   Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields
   of Prime Characteristics", arXiv:2110.11243, https://arxiv.org/abs/2110.11243. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11243.ErrataCounterexamples

/-!
# Non-Degenerate $L = 1$ Nonhomogeneous Wavelet Bi-frame Witnesses for Arbitrary $s \in \mathbb{R}$

This module complements `exists_nonhomogWaveletBiframe_on_integerRing` ($L = 0$) in
`ErrataCounterexamples` by constructing explicit non-degenerate $L = 1$ nonhomogeneous wavelet
bi-frame witnesses over every local field $K$ of prime characteristic $p > 0$
(`IsNonarchimedeanLocalField K`, `[CharP K p]`):

* Taking $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K} \in H^s(K)$ and the
  unit-shell fine generator $\Psi_0 = \tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times} =
  \mathbf{1}_{\mathcal{O}_K \setminus \mathfrak{p}\mathcal{O}_K} \in H^s(K)$ (both nonzero for
  all $s \in \mathbb{R}$, with $\|\Psi_0\|_{H^s(K)}^2 = 2^s (1 - (p^c)^{-1}) > 0$), the dilated
  shells $\{\omega \in K : \mathfrak{p}^j \omega \in \mathcal{O}_K^\times\} =
  B_K(-j) \setminus B_K(1 - j)$ ($j \ge 0$) together with $B_K(1)$ partition $K \setminus \{0\}$.
* `exists_fine_nonhomogWaveletBiframe_on_fullSpace`: for **every** $s \in \mathbb{R}$, this
  $L = 1$ system satisfies `IsNonhomogWaveletBessel` on $(H^s(K), H^{-s}(K))$ ($\Omega = K$) with
  bounds $B_1 = \max(1, 2^s)$ and $B_2 = \max(1, 2^{-s})$, satisfies
  `IsNonhomogWaveletBiframeKernel` on $K$, and forms a genuine nonhomogeneous wavelet bi-frame on
  $(H^s(K), H^{-s}(K))$.
* `exists_fine_nonhomogWaveletBiframe_on_integerRing`: specializing to $s = 0$ and restricting to
  $\Omega = \mathcal{O}_K$ yields a Parseval-tight ($B_1 = B_2 = 1$) $L = 1$ nonhomogeneous
  wavelet bi-frame on $(FH^0(\mathcal{O}_K), FH^{-0}(\mathcal{O}_K))$ with nonzero $\psi_0$ and
  $\Psi_0$.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section UnitShellWaveletWitness

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma measurableSet_valuationBall_nat [MeasurableSpace K] [BorelSpace K]
    {π : Kˣ} (hπ : IsUniformizer K π) (m : ℕ) :
    MeasurableSet (valuationBall K (m : ℤ)) := by
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m : ℤ)]
  exact (Valuation.isOpen_integer.smul₀ (π ^ (m : ℤ)).ne_zero).measurableSet

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma measurableSet_valuationBall_int [MeasurableSpace K] [BorelSpace K]
    {π : Kˣ} (hπ : IsUniformizer K π) (m : ℤ) :
    MeasurableSet (valuationBall K m) := by
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) m]
  exact (Valuation.isOpen_integer.smul₀ (π ^ m).ne_zero).measurableSet

omit [CharP K p] in
/-- The coarse ball indicator $\psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K} \in H^s(K)$. -/
def ballOneIndicatorSobolev {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    SobolevFreqSpace K s :=
  (memLp_indicator_reducingSubspace hζ hπ (s := s) (measurableSet_valuationBall_one hπ) 0
    (fun _ hy ↦ integer_subset_valuationBall_zero hζ hπ
      (valuationBall_nat_subset_integer hζ hπ 1 hy))).toLp
    ((valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma ballOneIndicatorSobolev_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    (ballOneIndicatorSobolev hζ hπ s : K → ℂ) =ᵐ[localAddHaar K]
      (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
/-- The unit-shell fine wavelet generator
$\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times} = \mathbf{1}_{\mathcal{O}_K \setminus
\mathfrak{p}\mathcal{O}_K} \in H^s(K)$. -/
def unitShellIndicatorSobolev {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    SobolevFreqSpace K s :=
  (memLp_indicator_reducingSubspace hζ hπ (s := s)
    (Valuation.isOpen_integer.measurableSet.diff (measurableSet_valuationBall_one hπ)) 0
    (fun _ ⟨hy, _⟩ ↦ integer_subset_valuationBall_zero hζ hπ hy)).toLp
    (((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma unitShellIndicatorSobolev_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    (unitShellIndicatorSobolev hζ hπ s : K → ℂ) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
/-- The $s = 0$ unit-shell generator $\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times} \in H^0(K)$. -/
def unitShellIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K 0 :=
  unitShellIndicatorSobolev hζ hπ 0

omit [CharP K p] in
/-- Dual-space view $\tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times} \in H^{-0}(K)$. -/
def unitShellIndicatorSobolevNegZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K (-0) :=
  sobolevFreqSpaceOfEq neg_zero.symm (unitShellIndicatorSobolevZero hζ hπ)

/-- Singleton $L = 1$ fine generator family $\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times}$ in
$H^s(K)$. -/
def singletonUnitShellGeneratorsS {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    Fin 1 → SobolevFreqSpace K s :=
  fun _ ↦ unitShellIndicatorSobolev hζ hπ s

/-- Singleton $L = 1$ fine primal generator family at $s = 0$. -/
def singletonUnitShellGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K 0 :=
  singletonUnitShellGeneratorsS hζ hπ 0

/-- Singleton $L = 1$ fine dual generator family at $s = 0$. -/
def singletonUnitShellNegGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K (-0) :=
  fun _ ↦ unitShellIndicatorSobolevNegZero hζ hπ

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma normalizedAbsoluteValue_eq_one_of_mem_unitShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {ω : K} (hω : ω ∈ (𝒪[K] : Set K) \ valuationBall K 1) :
    normalizedAbsoluteValue K ω = 1 := by
  have hω_ne0 : ω ≠ 0 := by
    intro h0
    apply hω.2
    rw [h0, valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1, Set.mem_smul_set]
    exact ⟨0, zero_mem _, by simp⟩
  have hq_gt1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    rw [hζ.1]; exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  set v : ℤ := -(normalizedValuation K (Units.mk0 ω hω_ne0)).toAdd
  have habs_eq : normalizedAbsoluteValue K ω = (Nat.card 𝓀[K] : ℚ≥0) ^ v :=
    normalizedAbsoluteValue_apply_ne_zero ω hω_ne0
  have hv_le0 : v ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hle1 : normalizedAbsoluteValue K ω ≤ 1 :=
      (mem_integer_iff_normalizedAbsoluteValue_le_one ω).mp hω.1
    rw [habs_eq] at hle1
    have hlt : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) ^ v := one_lt_zpow₀ hq_gt1 hgt
    exact not_lt_of_ge hle1 hlt
  have hv_gt_neg1 : -1 < v := by
    by_contra hle; push Not at hle
    apply hω.2
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, habs_eq]
    exact zpow_le_zpow_right₀ hq_gt1.le (by omega)
  have hv0 : v = 0 := by omega
  rw [habs_eq, hv0, zpow_zero]

omit [CharP K p] in
lemma norm_sq_unitShellIndicatorSobolev {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    ‖unitShellIndicatorSobolev hζ hπ s‖ ^ 2 = (2 : ℝ) ^ s * (1 - (p ^ c : ℝ)⁻¹) := by
  have hU_meas : MeasurableSet ((𝒪[K] : Set K) \ valuationBall K 1) :=
    Valuation.isOpen_integer.measurableSet.diff (measurableSet_valuationBall_one hπ)
  have hB1_vol : localAddHaar K (valuationBall K 1) = ENNReal.ofReal ((p ^ c : ℝ)⁻¹) := by
    simpa using localAddHaar_valuationBall_nat hζ hπ 1
  have hsub1 : valuationBall K 1 ⊆ (𝒪[K] : Set K) := by
    simpa using valuationBall_nat_subset_integer hζ hπ 1
  have hU_vol : localAddHaar K ((𝒪[K] : Set K) \ valuationBall K 1) =
      ENNReal.ofReal (1 - (p ^ c : ℝ)⁻¹) := by
    rw [measure_sdiff hsub1
      (measurableSet_valuationBall_one hπ).nullMeasurableSet
      (by rw [hB1_vol]; exact ENNReal.ofReal_ne_top),
      localAddHaar_integer, hB1_vol, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
  rw [sobolevFreqSpace_norm_sq]
  have hcongr :
      (fun ω : K ↦ ‖(unitShellIndicatorSobolev hζ hπ s : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) =ᵐ[
        localAddHaar K]
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (2 : ℝ) ^ s) := by
    filter_upwards [unitShellIndicatorSobolev_coeFn hζ hπ s] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ (𝒪[K] : Set K) \ valuationBall K 1
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_one, one_pow, one_mul]
      simp only [sobolevWeight_def, normalizedAbsoluteValue_eq_one_of_mem_unitShell hζ hπ hmem,
        NNRat.cast_one, one_pow]
      norm_num
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero, sq, zero_mul,
        zero_mul]
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hinv_le : (p ^ c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_gt.le
  rw [integral_congr_ae hcongr, integral_indicator hU_meas, setIntegral_const,
    Measure.real, hU_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_le), smul_eq_mul, mul_comm]

omit [CharP K p] in
lemma norm_sq_unitShellIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ‖unitShellIndicatorSobolevZero hζ hπ‖ ^ 2 = 1 - (p ^ c : ℝ)⁻¹ := by
  simpa [unitShellIndicatorSobolevZero] using norm_sq_unitShellIndicatorSobolev hζ hπ 0

omit [CharP K p] in
lemma unitShellIndicatorSobolev_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    unitShellIndicatorSobolev hζ hπ s ≠ 0 := by
  intro h0
  have hsq := norm_sq_unitShellIndicatorSobolev hζ hπ s
  rw [h0, norm_zero, sq, zero_mul] at hsq
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hpos : 0 < (2 : ℝ) ^ s * (1 - (p ^ c : ℝ)⁻¹) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two s) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq_gt))
  linarith

omit [CharP K p] in
lemma ballOneIndicatorSobolev_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    ballOneIndicatorSobolev hζ hπ s ≠ 0 := by
  intro h0
  have hnorm0 : ‖ballOneIndicatorSobolev hζ hπ s‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, zero_mul]
  rw [sobolevFreqSpace_norm_sq] at hnorm0
  have hcongr :
      (fun ω : K ↦ ‖(ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) =ᵐ[
        localAddHaar K]
      (valuationBall K 1).indicator (fun ω : K ↦ sobolevWeight K s ω) := by
    filter_upwards [ballOneIndicatorSobolev_coeFn hζ hπ s] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ valuationBall K 1 <;> simp [hmem]
  rw [integral_congr_ae hcongr, integral_indicator (measurableSet_valuationBall_one hπ)] at hnorm0
  have hmin_pos : 0 < min (1 : ℝ) ((2 : ℝ) ^ s) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
  have hint_pos :
      0 < ∫ ω in valuationBall K 1, sobolevWeight K s ω ∂(localAddHaar K) := by
    have hconst_le :
        (∫ _ in valuationBall K 1, min (1 : ℝ) ((2 : ℝ) ^ s) ∂(localAddHaar K)) ≤
          ∫ ω in valuationBall K 1, sobolevWeight K s ω ∂(localAddHaar K) := by
      refine setIntegral_mono_on ?_ ?_ (measurableSet_valuationBall_one hπ) fun ω hω ↦ ?_
      · refine integrableOn_const (hs := ?_)
        have hB1_vol : localAddHaar K (valuationBall K 1) = ENNReal.ofReal ((p ^ c : ℝ)⁻¹) := by
          simpa using localAddHaar_valuationBall_nat hζ hπ 1
        rw [hB1_vol]
        exact ENNReal.ofReal_ne_top
      · have hmem : MemLp ((valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))) 2
            (sobolevFreqMeasure K s) :=
          memLp_indicator_reducingSubspace hζ hπ (s := s) (measurableSet_valuationBall_one hπ) 0
            (fun _ hy ↦ integer_subset_valuationBall_zero hζ hπ
              (valuationBall_nat_subset_integer hζ hπ 1 hy))
        have hint : Integrable (fun ω : K ↦
            ‖(valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) ω‖ ^ 2 * sobolevWeight K s ω)
            (localAddHaar K) :=
          ((memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight
            hmem.aestronglyMeasurable).mp hmem)
        change IntegrableOn (sobolevWeight K s) (valuationBall K 1) (localAddHaar K)
        rw [← integrable_indicator_iff (measurableSet_valuationBall_one hπ)]
        refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hmem_ω : ω ∈ valuationBall K 1 <;> simp [hmem_ω]
      · have habs_le : (normalizedAbsoluteValue K ω : ℝ) ≤ 1 := by
          exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one ω).mp
            (valuationBall_nat_subset_integer hζ hπ 1 hω)
        have h0_le : 0 ≤ (normalizedAbsoluteValue K ω : ℝ) :=
          Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
        have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
        have h2 : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤ 2 := by nlinarith
        rw [sobolevWeight_def]
        by_cases hs : 0 ≤ s
        · exact (min_le_left 1 _).trans (Real.one_le_rpow h1 hs)
        · push Not at hs
          exact (min_le_right 1 _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le)
    have hconst_pos :
        0 < ∫ _ in valuationBall K 1, min (1 : ℝ) ((2 : ℝ) ^ s) ∂(localAddHaar K) := by
      have hB1_vol : localAddHaar K (valuationBall K 1) = ENNReal.ofReal ((p ^ c : ℝ)⁻¹) := by
        simpa using localAddHaar_valuationBall_nat hζ hπ 1
      rw [setIntegral_const, Measure.real, hB1_vol,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
      exact mul_pos (by positivity) hmin_pos
    exact hconst_pos.trans_le hconst_le
  linarith

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma zpow_mul_mem_unitShell_iff {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) (ω : K) :
    ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ ((𝒪[K] : Set K) \ valuationBall K 1) ↔
      ω ∈ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) := by
  have h1 : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ (𝒪[K] : Set K) ↔
      ω ∈ valuationBall K (-(j : ℤ)) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(j : ℤ)), Set.mem_smul_set]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_mul]
    · rintro ⟨z, hz, rfl⟩
      rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul]
      exact hz
  have h2 : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ valuationBall K 1 ↔
      ω ∈ valuationBall K (1 - (j : ℤ)) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
      valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (1 - (j : ℤ)),
      Set.mem_smul_set, Set.mem_smul_set]
    constructor
    · rintro ⟨z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      rw [smul_eq_mul] at heq ⊢
      have hexp : (1 - (j : ℤ)) = -(j : ℤ) + 1 := by ring
      rw [hexp, zpow_add, Units.val_mul, mul_assoc, heq, ← mul_assoc, ← Units.val_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      have hexp : (j : ℤ) + (1 - (j : ℤ)) = (1 : ℤ) := by ring
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]
  simp only [Set.mem_sdiff, h1, h2]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma valuationBall_int_antitone {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {m₁ m₂ : ℤ} (hle : m₁ ≤ m₂) :
    valuationBall K m₂ ⊆ valuationBall K m₁ := by
  intro ω hω
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hω ⊢
  have hcard1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] := by
    rw [hζ.1]; exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
  exact hω.trans (zpow_le_zpow_right₀ hcard1 (by omega))

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma disjoint_negValuationShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (valuationBall K (-(j₁ : ℤ)) \ valuationBall K (1 - (j₁ : ℤ)))
      (valuationBall K (-(j₂ : ℤ)) \ valuationBall K (1 - (j₂ : ℤ))) := by
  rw [Set.disjoint_left]
  intro ω ⟨h₁a, h₁b⟩ ⟨h₂a, h₂b⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : valuationBall K (-(j₁ : ℤ)) ⊆ valuationBall K (1 - (j₂ : ℤ)) :=
      valuationBall_int_antitone hζ hπ (by omega)
    exact h₂b (hsub h₁a)
  · have hsub : valuationBall K (-(j₂ : ℤ)) ⊆ valuationBall K (1 - (j₁ : ℤ)) :=
      valuationBall_int_antitone hζ hπ (by omega)
    exact h₁b (hsub h₂a)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma disjoint_ballOne_negValuationShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) :
    Disjoint (valuationBall K 1)
      (valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ))) := by
  rw [Set.disjoint_left]
  intro ω hω1 ⟨_, hnot⟩
  exact hnot (valuationBall_int_antitone hζ hπ (by omega) hω1)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma exists_negValuationShell_of_notMem_ballOne {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {ω : K} (hnot : ω ∉ valuationBall K 1) :
    ∃ j : ℕ, ω ∈ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) := by
  classical
  have hex : ∃ M : ℕ, ω ∈ valuationBall K (-(M : ℤ)) := exists_valuationBall_neg_of_mem hζ hπ ω
  let j₀ := Nat.find hex
  refine ⟨j₀, Nat.find_spec hex, ?_⟩
  cases hj : j₀ with
  | zero => simpa [hj] using hnot
  | succ m =>
    have hlt : m < j₀ := by omega
    have hm := Nat.find_min hex hlt
    have hexp : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by omega
    simpa [hexp] using hm

omit [CharP K p] in
private lemma localAddHaar_singleton_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    localAddHaar K ({0} : Set K) = 0 := by
  have hle_m (m : ℕ) : localAddHaar K ({0} : Set K) ≤
      ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ m) := by
    rw [← localAddHaar_valuationBall_nat hζ hπ m]
    refine measure_mono ?_
    rw [Set.singleton_subset_iff,
      valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m : ℤ),
      Set.mem_smul_set]
    exact ⟨0, zero_mem _, by simp⟩
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hinv_lt : (p ^ c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle_m)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma sobolevWeight_le_on_ballOne {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) {ω : K} (hω : ω ∈ valuationBall K 1) :
    sobolevWeight K s ω ≤ max 1 ((2 : ℝ) ^ s) := by
  have habs_le : (normalizedAbsoluteValue K ω : ℝ) ≤ 1 := by
    exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one ω).mp
      (valuationBall_nat_subset_integer hζ hπ 1 hω)
  have h0_le : 0 ≤ (normalizedAbsoluteValue K ω : ℝ) := Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)
  have h1 : 1 ≤ 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
  have h2 : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤ 2 := by nlinarith
  rw [sobolevWeight_def]
  by_cases hs : 0 ≤ s
  · exact (Real.rpow_le_rpow (by positivity) h2 hs).trans (le_max_right 1 _)
  · push Not at hs
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hs.le).trans (le_max_left 1 _)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
private lemma scale_mul_sobolevWeight_le_on_negShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (j : ℕ) {ω : K}
    (hω : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ (𝒪[K] : Set K) \ valuationBall K 1) :
    ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) * sobolevWeight K s ω ≤ max 1 ((2 : ℝ) ^ s) := by
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hq_ge1 : (1 : ℝ) ≤ (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_le_pow c p (Fact.out : p.Prime).pos
  have habs1 := normalizedAbsoluteValue_eq_one_of_mem_unitShell hζ hπ hω
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hpi_abs : normalizedAbsoluteValue K (((π ^ (j : ℤ) : Kˣ) : K)) =
      ((p ^ c : ℚ≥0) ^ j)⁻¹ := by
    have hu : ((π ^ (j : ℤ) : Kˣ) : K) = (ϖ : K) ^ j := by simp [zpow_natCast, hϖ_eq]
    rw [hu, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1, inv_pow]
    push_cast; rfl
  have hω_abs : (normalizedAbsoluteValue K ω : ℝ) = (p ^ c : ℝ) ^ j := by
    rw [map_mul, hpi_abs] at habs1
    have hne : ((p ^ c : ℚ≥0) ^ j) ≠ 0 :=
      pow_ne_zero j (by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos c).ne')
    have hq_abs : normalizedAbsoluteValue K ω = (p ^ c : ℚ≥0) ^ j := by
      have hmul := congrArg (((p ^ c : ℚ≥0) ^ j) * ·) habs1
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using hmul
    rw [hq_abs]; push_cast; rfl
  have hbase_eq :
      ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) * sobolevWeight K s ω =
        ((p ^ c : ℝ) ^ (-2 * (j : ℝ)) + 1) ^ s := by
    rw [sobolevWeight_def]
    rw [hω_abs, ← Real.rpow_natCast (p ^ c : ℝ) j, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hq_pos.le]
    have hexp2 : ((j : ℝ) * ((2 : ℕ) : ℝ)) = 2 * (j : ℝ) := by push_cast; ring
    have hpos_r : 0 ≤ (p ^ c : ℝ) ^ (-2 * (j : ℝ)) := Real.rpow_nonneg hq_pos.le _
    have hexp_cancel : -2 * (j : ℝ) + 2 * (j : ℝ) = 0 := by ring
    rw [hexp2, Real.rpow_mul hq_pos.le (-2 * (j : ℝ)) s, ← Real.mul_rpow hpos_r (by positivity),
      mul_add, mul_one, ← Real.rpow_add hq_pos, hexp_cancel, Real.rpow_zero]
  rw [hbase_eq]
  have hle1 : (p ^ c : ℝ) ^ (-2 * (j : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq_ge1
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg j))
  have hpos_t : 0 < (p ^ c : ℝ) ^ (-2 * (j : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  have h1 : 1 ≤ (p ^ c : ℝ) ^ (-2 * (j : ℝ)) + 1 := by linarith
  have h2 : (p ^ c : ℝ) ^ (-2 * (j : ℝ)) + 1 ≤ 2 := by linarith
  by_cases hs : 0 ≤ s
  · exact (Real.rpow_le_rpow (by positivity) h2 hs).trans (le_max_right 1 _)
  · push Not at hs
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hs.le).trans (le_max_left 1 _)

private lemma tsum_sq_charPairing_eq_integral {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {h : K → ℂ} (hh_meas : Measurable h) (hh_supp : ∀ ω : K, ω ∉ (𝒪[K] : Set K) → h ω = 0)
    (hh_int : Integrable (fun ω : K ↦ ‖h ω‖ ^ 2) (localAddHaar K)) :
    Summable (fun k : ℕ ↦
      ‖∫ ω, h ω * charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K)‖ ^ 2) ∧
    (∑' k : ℕ,
      ‖∫ ω, h ω * charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K)‖ ^ 2) =
      ∫ ω, ‖h ω‖ ^ 2 ∂(localAddHaar K) := by
  have hmeas_O : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hh_memLp_O : MemLp (fun ω : K ↦ star (h ω)) 2 (integerAddHaar K) := by
    have hstar_meas : Measurable (fun ω : K ↦ star (h ω)) := continuous_star.measurable.comp hh_meas
    rw [memLp_two_iff_integrable_sq_norm hstar_meas.aestronglyMeasurable, integerAddHaar_def]
    exact hh_int.integrableOn.congr_fun (fun ω _ ↦ by rw [norm_star]) hmeas_O
  let h_conj : Lp ℂ 2 (integerAddHaar K) := hh_memLp_O.toLp _
  let z : l2CosetRep := inverseDiscreteFT hζ hπ h_conj
  have hnorm_term (k : ℕ) :
      ‖∫ ω, h ω * charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K)‖ = ‖z k‖ := by
    have hstar_int :
        star (∫ ω, h ω * charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K)) = z k := by
      rw [← starRingEnd_apply, ← integral_conj, inverseDiscreteFT_apply_eq_integral]
      have hcongr_O :
          (fun ω : K ↦ (h_conj : K → ℂ) ω *
            star (charPairing hζ hπ (cosetRep p c ζ π k) ω)) =ᵐ[integerAddHaar K]
          (fun ω : K ↦ star (h ω) * star (charPairing hζ hπ (cosetRep p c ζ π k) ω)) := by
        filter_upwards [MemLp.coeFn_toLp hh_memLp_O] with ω hω
        rw [hω]
      rw [integral_congr_ae hcongr_O, integerAddHaar_def, ← integral_indicator hmeas_O]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ (𝒪[K] : Set K)
      · simp [Set.indicator_of_mem hmem, map_mul]
      · simp [Set.indicator_of_notMem hmem, hh_supp ω hmem]
    rw [← norm_star, hstar_int]
  simp_rw [hnorm_term]
  have hsum_z : Summable (fun k : ℕ ↦ ‖z k‖ ^ 2) := by
    simpa [Real.rpow_two] using z.2.summable (by norm_num)
  have htsum_z : (∑' k : ℕ, ‖z k‖ ^ 2) = ‖z‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
    simpa [Real.rpow_two] using hlp.symm
  have hnorm_z_eq : ‖z‖ ^ 2 = ∫ ω, ‖h ω‖ ^ 2 ∂(localAddHaar K) := by
    have hz_norm : ‖z‖ = ‖h_conj‖ := (inverseDiscreteFT hζ hπ).norm_map h_conj
    rw [hz_norm, ← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      L2.inner_def]
    have hcongr_inner :
        (fun ω : K ↦ inner ℂ ((h_conj : K → ℂ) ω) ((h_conj : K → ℂ) ω)) =ᵐ[integerAddHaar K]
        fun ω : K ↦ ((‖h ω‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp hh_memLp_O] with ω hω
      rw [hω, RCLike.inner_apply, RCLike.mul_conj, norm_star]
      simp
    rw [integral_congr_ae hcongr_inner, integerAddHaar_def, ← integral_indicator hmeas_O,
      ← integral_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : ω ∈ (𝒪[K] : Set K)
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem, hh_supp ω hmem]
  exact ⟨hsum_z, htsum_z.trans hnorm_z_eq⟩

private lemma bessel_ballOne_unitShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    IsNonhomogWaveletBessel hζ hπ s (ballOneIndicatorSobolev hζ hπ s)
      (singletonUnitShellGeneratorsS hζ hπ s) ⊤ (max 1 ((2 : ℝ) ^ s)) := by
  have hB_pos : 0 < max (1 : ℝ) ((2 : ℝ) ^ s) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨hB_pos, fun f ↦ ?_⟩
  let f₀ : SobolevFreqSpace K s := (f : SobolevFreqSpace K s)
  have hf_int := integrable_sq_mul_sobolevWeight f₀
  have hB1_meas := measurableSet_valuationBall_one hπ
  have hU_meas : MeasurableSet ((𝒪[K] : Set K) \ valuationBall K 1) :=
    Valuation.isOpen_integer.measurableSet.diff hB1_meas
  let h_coarse : K → ℂ := (valuationBall K 1).indicator
    (fun ω ↦ (f₀ : K → ℂ) ω * ((sobolevWeight K s ω : ℝ) : ℂ))
  have hh_coarse_meas : Measurable h_coarse :=
    ((Lp.stronglyMeasurable f₀).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (sobolevWeight_measurable s))).indicator hB1_meas
  have hh_coarse_supp : ∀ ω : K, ω ∉ (𝒪[K] : Set K) → h_coarse ω = 0 := fun ω hω ↦
    Set.indicator_of_notMem (fun hmem ↦ hω (valuationBall_nat_subset_integer hζ hπ 1 hmem)) _
  have hh_coarse_int : Integrable (fun ω : K ↦ ‖h_coarse ω‖ ^ 2) (localAddHaar K) := by
    refine (hf_int.const_mul (max 1 ((2 : ℝ) ^ s))).mono'
      (hh_coarse_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hω : ω ∈ valuationBall K 1
    · dsimp only [h_coarse]
      rw [Set.indicator_of_mem hω, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevWeight_pos s ω).le, mul_pow]
      have hle := sobolevWeight_le_on_ballOne hζ hπ s hω
      calc ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ^ 2
        _ = sobolevWeight K s ω * (‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) := by ring
        _ ≤ max 1 ((2 : ℝ) ^ s) * (‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) := by
              gcongr
              exact mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le
    · dsimp only [h_coarse]
      rw [Set.indicator_of_notMem hω, norm_zero, sq, zero_mul]
      exact mul_nonneg hB_pos.le (mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le)
  have hparseval_coarse :=
    tsum_sq_charPairing_eq_integral hζ hπ hh_coarse_meas hh_coarse_supp hh_coarse_int
  have hcoarse_congr (k : ℕ) :
      (∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)) =
      ∫ ω, h_coarse ω * charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K) := by
    refine integral_congr_ae ?_
    filter_upwards [ballOneIndicatorSobolev_coeFn hζ hπ s] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ valuationBall K 1
    · simp [h_coarse, Set.indicator_of_mem hmem]; ring
    · simp [h_coarse, Set.indicator_of_notMem hmem]
  have hcoarse_sum :
      Summable (fun k : ℕ ↦
        ‖∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) := by
    simp_rw [hcoarse_congr]
    exact hparseval_coarse.1
  have hcoarse_le :
      (∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        max 1 ((2 : ℝ) ^ s) *
          ∫ ω in valuationBall K 1, ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
            ∂(localAddHaar K) := by
    simp_rw [hcoarse_congr]
    rw [hparseval_coarse.2, ← integral_const_mul, ← integral_indicator hB1_meas]
    have hrhs_int : Integrable ((valuationBall K 1).indicator fun a : K ↦
        max 1 ((2 : ℝ) ^ s) * (‖(f₀ : K → ℂ) a‖ ^ 2 * sobolevWeight K s a))
        (localAddHaar K) :=
      ((hf_int.indicator hB1_meas).const_mul (max 1 ((2 : ℝ) ^ s))).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hmem : ω ∈ valuationBall K 1 <;> simp [hmem])
    refine integral_mono hh_coarse_int hrhs_int fun ω ↦ ?_
    by_cases hmem : ω ∈ valuationBall K 1
    · dsimp only [h_coarse]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevWeight_pos s ω).le, mul_pow]
      have hle := sobolevWeight_le_on_ballOne hζ hπ s hmem
      calc ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ^ 2
        _ = sobolevWeight K s ω * (‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) := by ring
        _ ≤ max 1 ((2 : ℝ) ^ s) * (‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) := by
              gcongr
              exact mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le
    · simp [h_coarse, Set.indicator_of_notMem hmem]
  have hfine_j (j : ℕ) :
      Summable (fun k : ℕ ↦
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
      (∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        max 1 ((2 : ℝ) ^ s) *
          ∫ ω in valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)),
            ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
    let u_pos : Kˣ := π ^ (j : ℤ)
    let u_neg : Kˣ := π ^ (-(j : ℤ))
    let shell_j : Set K := valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ))
    have hshell_meas : MeasurableSet shell_j :=
      (measurableSet_valuationBall_int hπ _).diff (measurableSet_valuationBall_int hπ _)
    have hu_cancel1 : ∀ ω : K, (u_neg : K) * ((u_pos : K) * ω) = ω := fun ω ↦ by
      dsimp [u_neg, u_pos]
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_mul]
    have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
      dsimp [u_neg, u_pos]
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_mul]
    have hemb_pos : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) u_pos.ne_zero).measurableEmbedding
    have hemb_neg : MeasurableEmbedding (fun η : K ↦ (u_neg : K) * η) :=
      (Homeomorph.mulLeft₀ (u_neg : K) u_neg.ne_zero).measurableEmbedding
    have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
    have hcov_pos (F : K → ℂ) :
        (∫ ω, F ((u_pos : K) * ω) ∂(localAddHaar K)) =
          ((p ^ c : ℝ) ^ j : ℂ) * ∫ η, F η ∂(localAddHaar K) := by
      rw [← hemb_pos.integral_map, map_mulLeft_units_zpow_pos_haar hζ hπ j, integral_smul_measure]
      simp [ENNReal.toReal_pow, Complex.real_smul]
    have hcov_neg_r (F : K → ℝ) :
        (∫ η, F ((u_pos : K) * ((u_neg : K) * η)) ∂(localAddHaar K)) =
          ∫ η, F η ∂(localAddHaar K) := by
      simp_rw [hu_cancel2]
    have hcov_neg_haar (F : K → ℝ) :
        (∫ η, F ((u_neg : K) * η) ∂(localAddHaar K)) =
          (((p ^ c : ℝ)⁻¹) ^ j) * ∫ ω, F ω ∂(localAddHaar K) := by
      rw [← hemb_neg.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
      simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
    let sc : ℝ := (p ^ c : ℝ) ^ j * (p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))
    have hsc_sq : sc ^ 2 * ((p ^ c : ℝ)⁻¹) ^ j = (p ^ c : ℝ) ^ (-2 * (j : ℝ) * s) := by
      dsimp only [sc]
      rw [mul_pow, ← Real.rpow_natCast ((p ^ c : ℝ)) j, ← Real.rpow_natCast _ 2,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_add hq_pos, inv_pow, ← Real.rpow_natCast ((p ^ c : ℝ)) j,
        ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; push_cast; ring
    let h_fine : K → ℂ := ((𝒪[K] : Set K) \ valuationBall K 1).indicator
      (fun η ↦ (sc : ℂ) * (f₀ : K → ℂ) ((u_neg : K) * η) *
        ((sobolevWeight K s ((u_neg : K) * η) : ℝ) : ℂ))
    have hh_fine_meas : Measurable h_fine :=
      ((measurable_const.mul ((Lp.stronglyMeasurable f₀).measurable.comp
        (measurable_const_mul _))).mul (Complex.continuous_ofReal.measurable.comp
        ((sobolevWeight_measurable s).comp (measurable_const_mul _)))).indicator hU_meas
    have hh_fine_supp : ∀ η : K, η ∉ (𝒪[K] : Set K) → h_fine η = 0 := fun η hη ↦
      Set.indicator_of_notMem (s := (𝒪[K] : Set K) \ valuationBall K 1) (fun hmem ↦ hη hmem.1) _
    have h_fine_sq_eq (η : K) :
        ‖h_fine η‖ ^ 2 =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator
            (fun η ↦ sc ^ 2 * (‖(f₀ : K → ℂ) ((u_neg : K) * η)‖ ^ 2 *
              sobolevWeight K s ((u_neg : K) * η) ^ 2)) η := by
      by_cases hmem : η ∈ (𝒪[K] : Set K) \ valuationBall K 1
      · dsimp only [h_fine]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by dsimp [sc]; positivity),
          Real.norm_of_nonneg (sobolevWeight_pos s _).le]
        ring
      · simp [h_fine, Set.indicator_of_notMem hmem]
    have hh_fine_bound (η : K) :
        ‖h_fine η‖ ^ 2 ≤
          max 1 ((2 : ℝ) ^ s) * ((p ^ c : ℝ) ^ j *
            (shell_j.indicator
              (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ((u_neg : K) * η))) := by
      rw [h_fine_sq_eq]
      have h_eq : ((π ^ (j : ℤ) : Kˣ) : K) * ((u_neg : K) * η) = η := hu_cancel2 η
      by_cases hmem : η ∈ (𝒪[K] : Set K) \ valuationBall K 1
      · have hω_mem : (u_neg : K) * η ∈ shell_j :=
          (zpow_mul_mem_unitShell_iff hπ j _).mp (h_eq.symm ▸ hmem)
        have hpos_j : 0 ≤ (p ^ c : ℝ) ^ j := by positivity
        have hinv_cancel : ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s)) =
            sc ^ 2 * ((p ^ c : ℝ) ^ j)⁻¹ := by
          rw [← hsc_sq, inv_pow]
        have hmul_sc : sc ^ 2 = (p ^ c : ℝ) ^ j * (p ^ c : ℝ) ^ (-2 * (j : ℝ) * s) := by
          calc sc ^ 2
            _ = (p ^ c : ℝ) ^ j * (sc ^ 2 * ((p ^ c : ℝ) ^ j)⁻¹) := by
                  field_simp [hq_pos.ne']
            _ = (p ^ c : ℝ) ^ j * (p ^ c : ℝ) ^ (-2 * (j : ℝ) * s) := by rw [← hinv_cancel]
        have hle_w := scale_mul_sobolevWeight_le_on_negShell hζ hπ s j (h_eq.symm ▸ hmem)
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hω_mem, hmul_sc]
        calc (p ^ c : ℝ) ^ j * (p ^ c : ℝ) ^ (-2 * (j : ℝ) * s) *
              (‖(f₀ : K → ℂ) ((u_neg : K) * η)‖ ^ 2 *
                sobolevWeight K s ((u_neg : K) * η) ^ 2)
          _ = ((p ^ c : ℝ) ^ (-2 * (j : ℝ) * s) * sobolevWeight K s ((u_neg : K) * η)) *
                ((p ^ c : ℝ) ^ j *
                  (‖(f₀ : K → ℂ) ((u_neg : K) * η)‖ ^ 2 *
                    sobolevWeight K s ((u_neg : K) * η))) := by ring
          _ ≤ max 1 ((2 : ℝ) ^ s) *
                ((p ^ c : ℝ) ^ j *
                  (‖(f₀ : K → ℂ) ((u_neg : K) * η)‖ ^ 2 *
                    sobolevWeight K s ((u_neg : K) * η))) := by
                gcongr
                exact mul_nonneg hpos_j
                  (mul_nonneg (sq_nonneg _) (sobolevWeight_pos s _).le)
      · have hnot_shell : (u_neg : K) * η ∉ shell_j := fun hmem_s ↦
          hmem (h_eq ▸ (zpow_mul_mem_unitShell_iff hπ j _).mpr hmem_s)
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot_shell]
        simp
    have hdom_int :
        Integrable (fun η : K ↦ max 1 ((2 : ℝ) ^ s) * ((p ^ c : ℝ) ^ j *
          (shell_j.indicator
            (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ((u_neg : K) * η))))
          (localAddHaar K) := by
      have hbase : Integrable (fun η : K ↦ shell_j.indicator
          (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ((u_neg : K) * η))
          (localAddHaar K) := by
        change Integrable ((shell_j.indicator
          (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)) ∘
            fun η : K ↦ (u_neg : K) * η) (localAddHaar K)
        rw [← hemb_neg.integrable_map_iff, map_mulLeft_units_zpow_haar hζ hπ j]
        exact (hf_int.indicator hshell_meas).smul_measure ENNReal.coe_ne_top
      exact (hbase.const_mul _).const_mul _
    have hh_fine_int : Integrable (fun η : K ↦ ‖h_fine η‖ ^ 2) (localAddHaar K) := by
      refine hdom_int.mono' (hh_fine_meas.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hh_fine_bound η
    have hparseval :=
      tsum_sq_charPairing_eq_integral hζ hπ hh_fine_meas hh_fine_supp hh_fine_int
    have hscale_ae : ∀ᵐ ω ∂(localAddHaar K),
        (singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
            (((π ^ (j : ℤ) : Kˣ) : K) * ω) := by
      have hac : Measure.map (fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K) ≪
          localAddHaar K := by
        rw [map_mulLeft_units_zpow_pos_haar hζ hπ j]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact (hemb_pos.ae_map_iff (p := fun y ↦
        (singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ) y =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
        (hac (unitShellIndicatorSobolev_coeFn hζ hπ s))
    have hfine_congr (k : ℕ) :
        (∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ η, h_fine η * charPairing hζ hπ (cosetRep p c ζ π k) η ∂(localAddHaar K) := by
      have hae :
          (fun ω : K ↦ (f₀ : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ)) =ᵐ[localAddHaar K]
          fun ω ↦ (((p ^ c : ℝ) ^ j : ℂ)⁻¹) *
            ((fun η ↦ h_fine η * charPairing hζ hπ (cosetRep p c ζ π k) η)
              ((u_pos : K) * ω)) := by
        filter_upwards [hscale_ae] with ω hω
        rw [hω]
        by_cases hmem : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ (𝒪[K] : Set K) \ valuationBall K 1
        · change (f₀ : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
              star (((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
                ((u_pos : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω) *
              ((sobolevWeight K s ω : ℝ) : ℂ) =
            (((p ^ c : ℝ) ^ j : ℂ)⁻¹) *
              (h_fine ((u_pos : K) * ω) *
                charPairing hζ hπ (cosetRep p c ζ π k) ((u_pos : K) * ω))
          dsimp only [h_fine]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, star_one, mul_one, hu_cancel1]
          have hsc_def : (sc : ℂ) = ((p ^ c : ℝ) ^ j : ℂ) *
              ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) := by
            dsimp [sc]; push_cast; rfl
          have hq_ne : ((p ^ c : ℝ) ^ j : ℂ) ≠ 0 :=
            pow_ne_zero j (Complex.ofReal_ne_zero.mpr hq_pos.ne')
          rw [hsc_def]; field_simp [hq_ne]
        · change (f₀ : K → ℂ) ω * _ * star (((𝒪[K] : Set K) \ valuationBall K 1).indicator
              (fun _ : K ↦ (1 : ℂ)) ((u_pos : K) * ω)) * _ * _ =
            (((p ^ c : ℝ) ^ j : ℂ)⁻¹) * (h_fine ((u_pos : K) * ω) * _)
          dsimp only [h_fine]
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
          simp
      rw [integral_congr_ae hae, integral_const_mul,
        hcov_pos (fun η ↦ h_fine η * charPairing hζ hπ (cosetRep p c ζ π k) η)]
      have hq_ne : ((p ^ c : ℝ) ^ j : ℂ) ≠ 0 :=
        pow_ne_zero j (Complex.ofReal_ne_zero.mpr hq_pos.ne')
      rw [← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
    simp_rw [hfine_congr]
    refine ⟨hparseval.1, ?_⟩
    rw [hparseval.2]
    have hdom_eval :
        (∫ η, max 1 ((2 : ℝ) ^ s) * ((p ^ c : ℝ) ^ j *
          (shell_j.indicator
            (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ((u_neg : K) * η)))
          ∂(localAddHaar K)) =
        max 1 ((2 : ℝ) ^ s) *
          ∫ ω in shell_j, ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
      rw [integral_const_mul, integral_const_mul,
        hcov_neg_haar (fun ω ↦ shell_j.indicator
          (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ω),
        integral_indicator hshell_meas]
      have hcancel : (p ^ c : ℝ) ^ j * ((p ^ c : ℝ)⁻¹) ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      rw [← mul_assoc ((p ^ c : ℝ) ^ j), hcancel, one_mul]
    exact (integral_mono hh_fine_int hdom_int hh_fine_bound).trans_eq hdom_eval
  have hsum_j_le (J : ℕ) :
      (∑ j ∈ Finset.range J, ∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) +
      (∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        max 1 ((2 : ℝ) ^ s) * ‖f₀‖ ^ 2 := by
    let shell (j : ℕ) : Set K := valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ))
    have hshell_meas (j : ℕ) : MeasurableSet (shell j) :=
      (measurableSet_valuationBall_int hπ _).diff (measurableSet_valuationBall_int hπ _)
    have hfine_sum_le :
        (∑ j ∈ Finset.range J, ∑' k : ℕ,
          ‖∫ ω, (f₀ : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
            star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
          max 1 ((2 : ℝ) ^ s) *
            ∫ ω in ⋃ j ∈ Finset.range J, shell j,
              ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
      calc (∑ j ∈ Finset.range J, ∑' k : ℕ, _)
        _ ≤ ∑ j ∈ Finset.range J, max 1 ((2 : ℝ) ^ s) *
              ∫ ω in shell j, ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
                ∂(localAddHaar K) :=
              Finset.sum_le_sum fun j _ ↦ (hfine_j j).2
        _ = max 1 ((2 : ℝ) ^ s) *
              ∑ j ∈ Finset.range J,
                ∫ ω in shell j, ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
                  ∂(localAddHaar K) := (Finset.mul_sum _ _ _).symm
        _ = max 1 ((2 : ℝ) ^ s) *
              ∫ ω in ⋃ j ∈ Finset.range J, shell j,
                ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
              congr 1
              exact (integral_biUnion_finset (Finset.range J) (fun j _ ↦ hshell_meas j)
                (fun j₁ _ j₂ _ hne ↦ disjoint_negValuationShell hζ hπ hne)
                (fun j _ ↦ hf_int.integrableOn)).symm
    have hdisj_union :
        Disjoint (valuationBall K 1) (⋃ j ∈ Finset.range J, shell j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j _
      exact disjoint_ballOne_negValuationShell hζ hπ j
    have hunion_meas : MeasurableSet (⋃ j ∈ Finset.range J, shell j) :=
      Finset.measurableSet_biUnion (Finset.range J) fun j _ ↦ hshell_meas j
    have hadd_sets :
        (∫ ω in valuationBall K 1, ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω
            ∂(localAddHaar K)) +
          (∫ ω in ⋃ j ∈ Finset.range J, shell j,
            ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) =
          ∫ ω in valuationBall K 1 ∪ ⋃ j ∈ Finset.range J, shell j,
            ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K) := by
      rw [← integral_indicator (measurableSet_valuationBall_one hπ),
        ← integral_indicator hunion_meas,
        ← integral_indicator ((measurableSet_valuationBall_one hπ).union hunion_meas),
        ← integral_add (hf_int.indicator (measurableSet_valuationBall_one hπ))
          (hf_int.indicator hunion_meas)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact (congrFun (Set.indicator_union_of_disjoint hdisj_union
        (fun ω : K ↦ ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)) ω).symm
    have hset_le :
        (∫ ω in valuationBall K 1 ∪ ⋃ j ∈ Finset.range J, shell j,
            ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) ≤ ‖f₀‖ ^ 2 := by
      rw [sobolevFreqSpace_norm_sq]
      exact setIntegral_le_integral hf_int
        (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (sobolevWeight_pos s ω).le)
    calc (∑ j ∈ Finset.range J, _) + (∑' k : ℕ, _)
      _ ≤ max 1 ((2 : ℝ) ^ s) *
            (∫ ω in ⋃ j ∈ Finset.range J, shell j,
              ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) +
          max 1 ((2 : ℝ) ^ s) *
            (∫ ω in valuationBall K 1,
              ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) :=
            add_le_add hfine_sum_le hcoarse_le
      _ = max 1 ((2 : ℝ) ^ s) *
            ((∫ ω in valuationBall K 1,
                ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) +
              (∫ ω in ⋃ j ∈ Finset.range J, shell j,
                ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K))) := by ring
      _ = max 1 ((2 : ℝ) ^ s) *
            (∫ ω in valuationBall K 1 ∪ ⋃ j ∈ Finset.range J, shell j,
              ‖(f₀ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω ∂(localAddHaar K)) := by rw [hadd_sets]
      _ ≤ max 1 ((2 : ℝ) ^ s) * ‖f₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hset_le hB_pos.le
  have hfine_range_le (J : ℕ) :
      (∑ j ∈ Finset.range J, ∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        max 1 ((2 : ℝ) ^ s) * ‖f₀‖ ^ 2 -
          ∑' k : ℕ,
            ‖∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
              charPairing hζ hπ (cosetRep p c ζ π k) ω *
              ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 :=
    le_sub_iff_add_le.mpr (hsum_j_le J)
  have hsum_j :
      Summable (fun j : ℕ ↦ ∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hfine_range_le
  refine ⟨hcoarse_sum, fun l j ↦ by rw [Subsingleton.elim l 0]; exact (hfine_j j).1,
    fun l ↦ by rw [Subsingleton.elim l 0]; exact hsum_j, ?_⟩
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have htsum_j_le :
      (∑' j : ℕ, ∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + s)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) +
      (∑' k : ℕ,
        ‖∫ ω, (f₀ : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K s ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤
        max 1 ((2 : ℝ) ^ s) * ‖f₀‖ ^ 2 := by
    have hle := le_of_tendsto' hsum_j.hasSum.tendsto_sum_nat hfine_range_le
    linarith
  linarith

private lemma kernel_ballOne_unitShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    IsNonhomogWaveletBiframeKernel hζ hπ (ballOneIndicatorSobolev hζ hπ s)
      (ballOneIndicatorSobolev hζ hπ (-s))
      (singletonUnitShellGeneratorsS hζ hπ s)
      (singletonUnitShellGeneratorsS hζ hπ (-s)) Set.univ := by
  have hall_p : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (unitShellIndicatorSobolev hζ hπ s : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
          (((π ^ (j : ℤ) : Kˣ) : K) * ω) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    let u_pos : Kˣ := π ^ (j : ℤ)
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) u_pos.ne_zero).measurableEmbedding
    have hac : Measure.map (fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K) ≪ localAddHaar K := by
      rw [map_mulLeft_units_zpow_pos_haar hζ hπ j]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (hemb.ae_map_iff (p := fun y ↦
      (unitShellIndicatorSobolev hζ hπ s : K → ℂ) y =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
      (hac (unitShellIndicatorSobolev_coeFn hζ hπ s))
  have hall_n : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (unitShellIndicatorSobolev hζ hπ (-s) : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
          (((π ^ (j : ℤ) : Kˣ) : K) * ω) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    let u_pos : Kˣ := π ^ (j : ℤ)
    have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_pos : K) u_pos.ne_zero).measurableEmbedding
    have hac : Measure.map (fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K) ≪ localAddHaar K := by
      rw [map_mulLeft_units_zpow_pos_haar hζ hπ j]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (hemb.ae_map_iff (p := fun y ↦
      (unitShellIndicatorSobolev hζ hπ (-s) : K → ℂ) y =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
      (hac (unitShellIndicatorSobolev_coeFn hζ hπ (-s)))
  have hs_zero_summable : ∀ l : Fin 1, ∀ᵐ ω ∂(localAddHaar K), ω ∈ (Set.univ : Set K) →
      Summable (fun j : ℕ ↦
        (singletonUnitShellGeneratorsS hζ hπ s l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((singletonUnitShellGeneratorsS hζ hπ (-s) l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω))) := by
    intro l
    rw [Subsingleton.elim l 0]
    refine (hall_p.and hall_n).mono fun ω ⟨hωp, hωn⟩ _ ↦ ?_
    by_cases hB1 : ω ∈ valuationBall K 1
    · have hall0 (j : ℕ) :
          (singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((singletonUnitShellGeneratorsS hζ hπ (-s) 0 : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * ω)) = 0 := by
        dsimp [singletonUnitShellGeneratorsS]
        rw [hωp j, hωn j]
        have hnot : ω ∉ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) :=
          Set.disjoint_left.mp (disjoint_ballOne_negValuationShell hζ hπ j) hB1
        rw [Set.indicator_of_notMem (mt (zpow_mul_mem_unitShell_iff hπ j ω).mp hnot), zero_mul]
      simp_rw [hall0]
      exact summable_zero
    · obtain ⟨j₀, hj₀⟩ := exists_negValuationShell_of_notMem_ballOne hζ hπ hB1
      refine summable_of_ne_finset_zero (s := {j₀}) fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := Finset.mem_singleton.not.mp hj
      have hnot : ω ∉ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) :=
        Set.disjoint_right.mp (disjoint_negValuationShell hζ hπ hj_ne) hj₀
      dsimp [singletonUnitShellGeneratorsS]
      rw [hωp j, hωn j,
        Set.indicator_of_notMem (mt (zpow_mul_mem_unitShell_iff hπ j ω).mp hnot), zero_mul]
  have hs_zero :
      ∀ᵐ ω ∂(localAddHaar K), ω ∈ (Set.univ : Set K) →
        (ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω *
            star ((ballOneIndicatorSobolev hζ hπ (-s) : K → ℂ) ω) +
          (∑ l : Fin 1, ∑' j : ℕ,
            (singletonUnitShellGeneratorsS hζ hπ s l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((singletonUnitShellGeneratorsS hζ hπ (-s) l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 1 := by
    refine ((ballOneIndicatorSobolev_coeFn hζ hπ s).and
      ((ballOneIndicatorSobolev_coeFn hζ hπ (-s)).and (hall_p.and hall_n))).mono
      fun ω ⟨hbp, hbn, hωp, hωn⟩ _ ↦ ?_
    rw [hbp, hbn, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    by_cases hB1 : ω ∈ valuationBall K 1
    · have hall0 (j : ℕ) :
          (singletonUnitShellGeneratorsS hζ hπ s 0 : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((singletonUnitShellGeneratorsS hζ hπ (-s) 0 : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * ω)) = 0 := by
        dsimp [singletonUnitShellGeneratorsS]
        rw [hωp j, hωn j]
        have hnot : ω ∉ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) :=
          Set.disjoint_left.mp (disjoint_ballOne_negValuationShell hζ hπ j) hB1
        rw [Set.indicator_of_notMem (mt (zpow_mul_mem_unitShell_iff hπ j ω).mp hnot), zero_mul]
      rw [Set.indicator_of_mem hB1]
      simp_rw [hall0, tsum_zero]
      simp
    · obtain ⟨j₀, hj₀⟩ := exists_negValuationShell_of_notMem_ballOne hζ hπ hB1
      rw [Set.indicator_of_notMem hB1, zero_mul, zero_add, tsum_eq_single j₀]
      · dsimp [singletonUnitShellGeneratorsS]
        rw [hωp j₀, hωn j₀, Set.indicator_of_mem ((zpow_mul_mem_unitShell_iff hπ j₀ ω).mpr hj₀)]
        simp
      · intro j hj_ne
        have hnot : ω ∉ valuationBall K (-(j : ℤ)) \ valuationBall K (1 - (j : ℤ)) :=
          Set.disjoint_right.mp (disjoint_negValuationShell hζ hπ hj_ne) hj₀
        dsimp [singletonUnitShellGeneratorsS]
        rw [hωp j, hωn j,
          Set.indicator_of_notMem (mt (zpow_mul_mem_unitShell_iff hπ j ω).mp hnot), zero_mul]
  have hs_ge1 (r : ℕ) (hr : 1 ≤ r) :
      ∀ᵐ ω ∂(localAddHaar K),
        ω ∈ (Set.univ : Set K) ∧ ω + cosetRep p c ζ π r ∈ (Set.univ : Set K) →
        (ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω *
            star ((ballOneIndicatorSobolev hζ hπ (-s) : K → ℂ) (ω + cosetRep p c ζ π r)) +
          (∑ l : Fin 1, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
            (singletonUnitShellGeneratorsS hζ hπ s l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
              star ((singletonUnitShellGeneratorsS hζ hπ (-s) l : K → ℂ)
                (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0 := by
    have hemb_add : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π r) :=
      (Homeomorph.addRight (cosetRep p c ζ π r)).measurableEmbedding
    have hbn_shift : ∀ᵐ ω ∂(localAddHaar K),
        (ballOneIndicatorSobolev hζ hπ (-s) : K → ℂ) (ω + cosetRep p c ζ π r) =
          (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) (ω + cosetRep p c ζ π r) :=
      (hemb_add.ae_map_iff (p := fun y ↦
        (ballOneIndicatorSobolev hζ hπ (-s) : K → ℂ) y =
          (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
        ((map_add_right_eq_self (localAddHaar K) (cosetRep p c ζ π r)).symm ▸
          ballOneIndicatorSobolev_coeFn hζ hπ (-s))
    have hall_n_shift : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
        (unitShellIndicatorSobolev hζ hπ (-s) : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)) =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)) := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hsub := (hemb_add.ae_map_iff (p := fun y ↦
        (unitShellIndicatorSobolev hζ hπ (-s) : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * y) =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
            (((π ^ (j : ℤ) : Kˣ) : K) * y))).mp
        ((map_add_right_eq_self (localAddHaar K) (cosetRep p c ζ π r)).symm ▸
          (ae_all_iff.mp hall_n j))
      exact hsub
    refine ((ballOneIndicatorSobolev_coeFn hζ hπ s).and
      (hbn_shift.and (hall_p.and hall_n_shift))).mono fun ω ⟨hbp, hbn_s, hωp, hωns⟩ _ ↦ ?_
    have hcoarse0 :
        (ballOneIndicatorSobolev hζ hπ s : K → ℂ) ω *
          star ((ballOneIndicatorSobolev hζ hπ (-s) : K → ℂ) (ω + cosetRep p c ζ π r)) = 0 := by
      rw [hbp, hbn_s]
      by_cases hB1 : ω ∈ valuationBall K 1
      · have hnot_shift : ω + cosetRep p c ζ π r ∉ valuationBall K 1 := by
          intro hmem
          have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
            have h1 := valuationBall_nat_subset_integer hζ hπ 1 hB1
            have h2 := valuationBall_nat_subset_integer hζ hπ 1 hmem
            simpa using sub_mem h2 h1
          have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
          omega
        rw [Set.indicator_of_notMem hnot_shift, star_zero, mul_zero]
      · rw [Set.indicator_of_notMem hB1, zero_mul]
    have hfine0 :
        (∑ l : Fin 1, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
          (singletonUnitShellGeneratorsS hζ hπ s l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
            star ((singletonUnitShellGeneratorsS hζ hπ (-s) l : K → ℂ)
              (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0 := by
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ cosetOrder p c r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdvd : (p ^ c) ^ j ∣ r :=
        (pow_dvd_iff_le_cosetOrder (hc := hc) (by omega) j).mpr hj_le
      have hdiv_pos : 1 ≤ r / (p ^ c) ^ j := by
        have hqj_pos : 0 < (p ^ c) ^ j := pow_pos (pow_pos (Fact.out : p.Prime).pos c) j
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqj_pos
      have hscale_ur : ((π ^ (j : ℤ) : Kˣ) : K) * cosetRep p c ζ π r =
          cosetRep p c ζ π (r / (p ^ c) ^ j) := by
        have hm := cosetRep_mul_pow_eq (p := p) (hc := hc) ζ π j (r / (p ^ c) ^ j)
        rw [Nat.mul_div_cancel' hdvd] at hm
        simpa [zpow_natCast, Units.val_pow_eq_pow_val] using hm
      dsimp [singletonUnitShellGeneratorsS]
      rw [hωp j, hωns j]
      by_cases hmem : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ (𝒪[K] : Set K) \ valuationBall K 1
      · have hnot_shift : ((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r) ∉
            (𝒪[K] : Set K) \ valuationBall K 1 := by
          intro hmem_s
          have hur_int : cosetRep p c ζ π (r / (p ^ c) ^ j) ∈ 𝒪[K] := by
            have hdiff := sub_mem hmem_s.1 hmem.1
            have heq : ((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r) -
                ((π ^ (j : ℤ) : Kˣ) : K) * ω = cosetRep p c ζ π (r / (p ^ c) ^ j) := by
              rw [mul_add, add_sub_cancel_left, hscale_ur]
            exact heq ▸ hdiff
          have hq0 := (cosetRep_mem_integer_iff hζ hπ (r / (p ^ c) ^ j)).mp hur_int
          omega
        rw [Set.indicator_of_notMem hnot_shift]
        simp
      · rw [Set.indicator_of_notMem hmem, zero_mul]
    rw [hcoarse0, hfine0, add_zero]
  exact ⟨hs_zero_summable, hs_zero, hs_ge1⟩

/-- **Full-space $L = 1$ non-vacuity for arbitrary $s \in \mathbb{R}$**: over every local field
$K$ of prime characteristic $p > 0$ and for every Sobolev smoothness exponent $s \in \mathbb{R}$,
taking $\Omega = K$, $\psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K} \in H^s(K)$,
$\tilde{\psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K} \in H^{-s}(K)$, $L = 1$, and
$\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times} \in H^s(K)$,
$\tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times} \in H^{-s}(K)$ yields a genuine
non-degenerate nonhomogeneous wavelet bi-frame on $(H^s(K), H^{-s}(K))$ with Bessel bounds
$B_1 = \max(1, 2^s)$ and $B_2 = \max(1, 2^{-s})$. -/
theorem exists_fine_nonhomogWaveletBiframe_on_fullSpace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (s : ℝ) :
    ballOneIndicatorSobolev hζ hπ s ≠ 0 ∧
      singletonUnitShellGeneratorsS hζ hπ s 0 ≠ 0 ∧
      IsNonhomogWaveletBessel hζ hπ s (ballOneIndicatorSobolev hζ hπ s)
        (singletonUnitShellGeneratorsS hζ hπ s) ⊤ (max 1 ((2 : ℝ) ^ s)) ∧
      IsNonhomogWaveletBessel hζ hπ (-s) (ballOneIndicatorSobolev hζ hπ (-s))
        (singletonUnitShellGeneratorsS hζ hπ (-s)) ⊤ (max 1 ((2 : ℝ) ^ (-s))) ∧
      IsNonhomogWaveletBiframeKernel hζ hπ (ballOneIndicatorSobolev hζ hπ s)
        (ballOneIndicatorSobolev hζ hπ (-s))
        (singletonUnitShellGeneratorsS hζ hπ s)
        (singletonUnitShellGeneratorsS hζ hπ (-s)) Set.univ ∧
      IsNonhomogWaveletBiframe hζ hπ s (ballOneIndicatorSobolev hζ hπ s)
        (ballOneIndicatorSobolev hζ hπ (-s))
        (singletonUnitShellGeneratorsS hζ hπ s)
        (singletonUnitShellGeneratorsS hζ hπ (-s))
        Set.univ (max 1 ((2 : ℝ) ^ s)) (max 1 ((2 : ℝ) ^ (-s))) := by
  have hbess₁ := bessel_ballOne_unitShell hζ hπ s
  have hbess₂ := bessel_ballOne_unitShell hζ hπ (-s)
  have hker := kernel_ballOne_unitShell hζ hπ s
  have hbess₁' : IsNonhomogWaveletBessel hζ hπ s (ballOneIndicatorSobolev hζ hπ s)
      (singletonUnitShellGeneratorsS hζ hπ s) (reducingSubspace K s Set.univ)
      (max 1 ((2 : ℝ) ^ s)) := by
    simpa [reducingSubspace_univ] using hbess₁
  have hbess₂' : IsNonhomogWaveletBessel hζ hπ (-s) (ballOneIndicatorSobolev hζ hπ (-s))
      (singletonUnitShellGeneratorsS hζ hπ (-s)) (reducingSubspace K (-s) Set.univ)
      (max 1 ((2 : ℝ) ^ (-s))) := by
    simpa [reducingSubspace_univ] using hbess₂
  have hbiframe := nonhomogWaveletBiframe_of_kernel hζ hπ
    (ballOneIndicatorSobolev hζ hπ s) (ballOneIndicatorSobolev hζ hπ (-s))
    (singletonUnitShellGeneratorsS hζ hπ s) (singletonUnitShellGeneratorsS hζ hπ (-s))
    MeasurableSet.univ hbess₁' hbess₂' hker
  exact ⟨ballOneIndicatorSobolev_ne_zero hζ hπ s,
    unitShellIndicatorSobolev_ne_zero hζ hπ s, hbess₁, hbess₂, hker, hbiframe⟩

/-- **Intended-domain $L = 1$ fine-wavelet non-vacuity**: over every local field $K$ of prime
characteristic $p > 0$, on the reducing subspace $FH^0(\mathcal{O}_K)$ ($\Omega = \mathcal{O}_K$,
$s = 0$), the $L = 1$ system with $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$
and non-degenerate fine generator $\Psi_0 = \tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times}$
($\|\Psi_0\|_{H^0(K)}^2 = 1 - (p^c)^{-1} > 0$) satisfies `IsNonhomogWaveletBessel`,
`IsNonhomogWaveletBiframeKernel`, and `IsNonhomogWaveletBiframe` with Bessel bounds
$B_1 = B_2 = 1$. -/
theorem exists_fine_nonhomogWaveletBiframe_on_integerRing {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ballOneIndicatorSobolev hζ hπ 0 ≠ 0 ∧
      singletonUnitShellGenerators hζ hπ 0 ≠ 0 ∧
      IsNonhomogWaveletBessel hζ hπ 0 (ballOneIndicatorSobolev hζ hπ 0)
        (singletonUnitShellGenerators hζ hπ) (reducingSubspace K 0 (𝒪[K] : Set K)) 1 ∧
      IsNonhomogWaveletBiframeKernel hζ hπ (ballOneIndicatorSobolev hζ hπ 0)
        (sobolevFreqSpaceOfEq neg_zero.symm (ballOneIndicatorSobolev hζ hπ 0))
        (singletonUnitShellGenerators hζ hπ) (singletonUnitShellNegGenerators hζ hπ)
        (𝒪[K] : Set K) ∧
      IsNonhomogWaveletBiframe hζ hπ 0 (ballOneIndicatorSobolev hζ hπ 0)
        (sobolevFreqSpaceOfEq neg_zero.symm (ballOneIndicatorSobolev hζ hπ 0))
        (singletonUnitShellGenerators hζ hπ) (singletonUnitShellNegGenerators hζ hπ)
        (𝒪[K] : Set K) 1 1 := by
  have hbess0_univ := bessel_ballOne_unitShell hζ hπ 0
  have hmax0 : max (1 : ℝ) ((2 : ℝ) ^ (0 : ℝ)) = 1 := by norm_num
  rw [hmax0] at hbess0_univ
  have hbess : IsNonhomogWaveletBessel hζ hπ 0 (ballOneIndicatorSobolev hζ hπ 0)
      (singletonUnitShellGenerators hζ hπ) (reducingSubspace K 0 (𝒪[K] : Set K)) 1 := by
    refine ⟨hbess0_univ.1, fun f ↦ hbess0_univ.2 ⟨(f : SobolevFreqSpace K 0), trivial⟩⟩
  let ψtilde₀ := sobolevFreqSpaceOfEq neg_zero.symm (ballOneIndicatorSobolev hζ hπ 0)
  let Ψ := singletonUnitShellGenerators hζ hπ
  let Ψtilde := singletonUnitShellNegGenerators hζ hπ
  have hker_univ := kernel_ballOne_unitShell hζ hπ 0
  have hbess_tilde : IsNonhomogWaveletBessel hζ hπ (-0) ψtilde₀ Ψtilde
      (reducingSubspace K (-0) (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    let f0 : SobolevFreqSpace K 0 := sobolevFreqSpaceOfEq neg_zero f
    have hparseval := hbess0_univ.2 ⟨f0, trivial⟩
    have hpsi0_eq : (ψtilde₀ : K → ℂ) = (ballOneIndicatorSobolev hζ hπ 0 : K → ℂ) := by
      simp [ψtilde₀]
    have hPsi_eq : ∀ l : Fin 1, (Ψtilde l : K → ℂ) = (Ψ l : K → ℂ) := fun l ↦ by
      simp [Ψtilde, singletonUnitShellNegGenerators, unitShellIndicatorSobolevNegZero,
        unitShellIndicatorSobolevZero, Ψ, singletonUnitShellGenerators,
        singletonUnitShellGeneratorsS]
    have hcongr_k (k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, (f0 : K → ℂ) ω * star ((ballOneIndicatorSobolev hζ hπ 0 : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [f0, hpsi0_eq, sobolevWeight_zero]
    have hcongr_f (l : Fin 1) (j k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + (-0))))) : ℝ) : ℂ) *
          star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, (f0 : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ (-((j : ℝ) * ((1 : ℝ) / 2 + 0)))) : ℝ) : ℂ) *
          star ((singletonUnitShellGeneratorsS hζ hπ 0 l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [f0, hPsi_eq l, Ψ, singletonUnitShellGenerators, sobolevWeight_zero]
    simp_rw [hcongr_k, hcongr_f]
    have hnorm_eq : ‖f0‖ = ‖(f : SobolevFreqSpace K (-0))‖ := norm_sobolevFreqSpaceOfEq neg_zero _
    rw [← hnorm_eq]
    exact hparseval
  have hker : IsNonhomogWaveletBiframeKernel hζ hπ (ballOneIndicatorSobolev hζ hπ 0)
      ψtilde₀ Ψ Ψtilde (𝒪[K] : Set K) := by
    have hpsi_t : (ψtilde₀ : K → ℂ) = (ballOneIndicatorSobolev hζ hπ (-0) : K → ℂ) := by
      simp only [ψtilde₀, sobolevFreqSpaceOfEq_coeFn]
      exact congrArg (fun x : ℝ ↦ (ballOneIndicatorSobolev hζ hπ x : K → ℂ)) neg_zero.symm
    have hPsi_t : ∀ l : Fin 1, (Ψtilde l : K → ℂ) =
        (singletonUnitShellGeneratorsS hζ hπ (-0) l : K → ℂ) := fun l ↦ by
      simp only [Ψtilde, singletonUnitShellNegGenerators, unitShellIndicatorSobolevNegZero,
        unitShellIndicatorSobolevZero, singletonUnitShellGeneratorsS, sobolevFreqSpaceOfEq_coeFn]
      exact congrArg (fun x : ℝ ↦ (unitShellIndicatorSobolev hζ hπ x : K → ℂ)) neg_zero.symm
    refine ⟨fun l ↦ ?_, ?_, fun r hr ↦ ?_⟩
    · filter_upwards [hker_univ.1 l] with ω hω _
      simpa [Ψ, singletonUnitShellGenerators, hPsi_t l] using hω trivial
    · filter_upwards [hker_univ.2.1] with ω hω _
      simpa [hpsi_t, Ψ, singletonUnitShellGenerators, hPsi_t 0] using hω trivial
    · filter_upwards [hker_univ.2.2 r hr] with ω hω _
      simpa [hpsi_t, Ψ, singletonUnitShellGenerators, hPsi_t 0] using hω ⟨trivial, trivial⟩
  have hbiframe := nonhomogWaveletBiframe_of_kernel hζ hπ (ballOneIndicatorSobolev hζ hπ 0)
    ψtilde₀ Ψ Ψtilde Valuation.isOpen_integer.measurableSet hbess hbess_tilde hker
  exact ⟨ballOneIndicatorSobolev_ne_zero hζ hπ 0,
    unitShellIndicatorSobolev_ne_zero hζ hπ 0, hbess, hker, hbiframe⟩

end UnitShellWaveletWitness

end Papers.arxiv_2110_11243
