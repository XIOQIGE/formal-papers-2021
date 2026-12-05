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
# Non-Degenerate $L = 1$ Fine-Wavelet Bi-frame Witness on $FH^0(\mathcal{O}_K)$

This module complements `exists_nonhomogWaveletBiframe_on_integerRing` ($L = 0$) in
`ErrataCounterexamples` by constructing an explicit non-degenerate $L = 1$ pure fine-wavelet
bi-frame witness (`exists_fine_nonhomogWaveletBiframe_on_integerRing`) over every local field $K$
of prime characteristic $p > 0$ (`IsNonarchimedeanLocalField K`, `[CharP K p]`):

* Taking $\Omega = \mathcal{O}_K$, $s = 0$, $\psi_0 = \tilde{\psi}_0 = 0$, $L = 1$, and the
  unit-shell generator $\Psi_0 = \tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times} =
  \mathbf{1}_{\mathcal{O}_K \setminus \mathfrak{p}\mathcal{O}_K} \in H^0(K)$ with positive norm
  $\|\Psi_0\|_{H^0(K)}^2 = 1 - (p^c)^{-1} > 0$, the scales $\mathfrak{p}^j \mathcal{O}_K^\times$
  ($j \ge 0$) partition $\mathcal{O}_K \setminus \{0\}$ up to Haar measure zero, so every
  hypothesis of Theorem 3.1 (`t 3.1`, eq. `3.12`) holds (`OffResidueCrossTermsVanish`,
  `IsNonhomogWaveletBessel`, `IsNonhomogWaveletBiframeKernel`) and
  $(X^0(0; \Psi), X^{-0}(0; \tilde{\Psi}))$ forms a Parseval-tight nonhomogeneous wavelet bi-frame
  on $(FH^0(\mathcal{O}_K), FH^{-0}(\mathcal{O}_K))$ with Bessel bounds $B_1 = B_2 = 1$.
-/

@[expose] public section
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

omit [CharP K p] in
/-- The unit-shell fine wavelet generator
$\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times} = \mathbf{1}_{\mathcal{O}_K \setminus
\mathfrak{p}\mathcal{O}_K} \in H^0(K)$. -/
def unitShellIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K 0 :=
  (memLp_indicator_reducingSubspace hζ hπ (s := 0)
    (Valuation.isOpen_integer.measurableSet.diff (measurableSet_valuationBall_one hπ)) 0
    (fun _ ⟨hy, _⟩ ↦ integer_subset_valuationBall_zero hζ hπ hy)).toLp
    (((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma unitShellIndicatorSobolevZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (unitShellIndicatorSobolevZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
/-- Dual-space view $\tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times} \in H^{-0}(K)$. -/
def unitShellIndicatorSobolevNegZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K (-0) :=
  sobolevFreqSpaceOfEq neg_zero.symm (unitShellIndicatorSobolevZero hζ hπ)

omit [CharP K p] in
lemma unitShellIndicatorSobolevNegZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (unitShellIndicatorSobolevNegZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) := by
  simpa [unitShellIndicatorSobolevNegZero] using unitShellIndicatorSobolevZero_coeFn hζ hπ

/-- Singleton $L = 1$ fine primal generator family $\Psi_0 = \mathbf{1}_{\mathcal{O}_K^\times}$. -/
def singletonUnitShellGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K 0 :=
  fun _ ↦ unitShellIndicatorSobolevZero hζ hπ

/-- Singleton $L = 1$ fine dual generator family
$\tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times}$. -/
def singletonUnitShellNegGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K (-0) :=
  fun _ ↦ unitShellIndicatorSobolevNegZero hζ hπ

omit [CharP K p] in
lemma norm_sq_unitShellIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ‖unitShellIndicatorSobolevZero hζ hπ‖ ^ 2 = 1 - (p ^ c : ℝ)⁻¹ := by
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
      (fun ω : K ↦ ‖(unitShellIndicatorSobolevZero hζ hπ : K → ℂ) ω‖ ^ 2 *
        sobolevWeight K 0 ω) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℝ)) := by
    filter_upwards [unitShellIndicatorSobolevZero_coeFn hζ hπ] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ (𝒪[K] : Set K) \ valuationBall K 1 <;>
      simp [hmem, sobolevWeight_zero]
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hinv_le : (p ^ c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_gt.le
  rw [integral_congr_ae hcongr, integral_indicator hU_meas, setIntegral_const,
    Measure.real, hU_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_le), smul_eq_mul,
    mul_one]

omit [CharP K p] in
lemma unitShellIndicatorSobolevZero_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    unitShellIndicatorSobolevZero hζ hπ ≠ 0 := by
  intro h0
  have hsq := norm_sq_unitShellIndicatorSobolevZero hζ hπ
  rw [h0, norm_zero, sq, zero_mul] at hsq
  have hq_gt : (1 : ℝ) < (p ^ c : ℝ) := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hinv_lt : (p ^ c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt
  linarith

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma zpow_neg_mul_mem_unitShell_iff {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) (ω : K) :
    ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∈ ((𝒪[K] : Set K) \ valuationBall K 1) ↔
      ω ∈ valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ) := by
  have h1 : ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∈ (𝒪[K] : Set K) ↔
      ω ∈ valuationBall K (j : ℤ) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (j : ℤ), Set.mem_smul_set]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul]
    · rintro ⟨z, hz, rfl⟩
      rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_mul]
      exact hz
  have h2 : ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∈ valuationBall K 1 ↔
      ω ∈ valuationBall K ((j + 1 : ℕ) : ℤ) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
      valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) ((j + 1 : ℕ) : ℤ),
      Set.mem_smul_set, Set.mem_smul_set]
    constructor
    · rintro ⟨z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      rw [smul_eq_mul] at heq ⊢
      have hexp : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
      rw [hexp, zpow_add, Units.val_mul, mul_assoc, heq, ← mul_assoc, ← Units.val_mul,
        ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      have hexp : (-(j : ℤ)) + ((j + 1 : ℕ) : ℤ) = (1 : ℤ) := by omega
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]
  simp only [Set.mem_sdiff, h1, h2]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma valuationBall_nat_antitone {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    valuationBall K (m₂ : ℤ) ⊆ valuationBall K (m₁ : ℤ) := by
  intro ω hω
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m₂ : ℤ),
    Set.mem_smul_set] at hω
  rcases hω with ⟨z, hz, rfl⟩
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m₁ : ℤ), Set.mem_smul_set]
  have hd_mem : ((π ^ ((m₂ - m₁ : ℕ) : ℤ) : Kˣ) : K) * z ∈ (𝒪[K] : Set K) := by
    apply valuationBall_nat_subset_integer hζ hπ (m₂ - m₁)
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) ((m₂ - m₁ : ℕ) : ℤ),
      Set.mem_smul_set]
    exact ⟨z, hz, smul_eq_mul _ _⟩
  refine ⟨_, hd_mem, ?_⟩
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  have hexp : (m₁ : ℤ) + ((m₂ - m₁ : ℕ) : ℤ) = (m₂ : ℤ) := by omega
  rw [hexp]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma disjoint_valuationShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (valuationBall K (j₁ : ℤ) \ valuationBall K ((j₁ + 1 : ℕ) : ℤ))
      (valuationBall K (j₂ : ℤ) \ valuationBall K ((j₂ + 1 : ℕ) : ℤ)) := by
  rw [Set.disjoint_left]
  intro ω ⟨h₁a, h₁b⟩ ⟨h₂a, h₂b⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁b (valuationBall_nat_antitone hζ hπ (Nat.succ_le_of_lt hlt) h₂a)
  · exact h₂b (valuationBall_nat_antitone hζ hπ (Nat.succ_le_of_lt hgt) h₁a)

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma exists_valuationShell_of_mem_integer_ne_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {ω : K} (hω_int : ω ∈ (𝒪[K] : Set K)) (hω_ne : ω ≠ 0) :
    ∃ j : ℕ, ω ∈ valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ) := by
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hq_gt : (1 : ℚ≥0) < p ^ c := by
    exact_mod_cast Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hπ_abs : normalizedAbsoluteValue K (π : K) = (p ^ c : ℚ≥0)⁻¹ := by
    rw [← hϖ_eq, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
    push_cast; rfl
  have hπ_lt : normalizedAbsoluteValue K (π : K) < 1 := by
    rw [hπ_abs]; exact inv_lt_one_of_one_lt₀ hq_gt
  have hω_pos : 0 < normalizedAbsoluteValue K ω :=
    pos_iff_ne_zero.mpr (mt (map_eq_zero _).mp hω_ne)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hω_pos hπ_lt
  have hnot_M : ω ∉ valuationBall K (M : ℤ) := by
    intro hmem
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (M : ℤ),
      Set.mem_smul_set] at hmem
    rcases hmem with ⟨z, hz, rfl⟩
    rw [smul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val] at hM
    have hz_le : normalizedAbsoluteValue K z ≤ 1 :=
      (mem_integer_iff_normalizedAbsoluteValue_le_one z).mp hz
    have hle : normalizedAbsoluteValue K ((π : K) ^ M * z) ≤
        (normalizedAbsoluteValue K (π : K)) ^ M := by
      rw [map_mul, map_pow]
      exact (mul_le_mul_of_nonneg_left hz_le (by positivity)).trans_eq (mul_one _)
    exact not_lt_of_ge hle hM
  have h0 : ω ∈ valuationBall K (0 : ℤ) := by
    simpa using integer_subset_valuationBall_zero hζ hπ hω_int
  have hfind : ∀ N : ℕ, ω ∉ valuationBall K (N : ℤ) →
      ∃ j < N, ω ∈ valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero => intro hnot0; exact absurd h0 hnot0
    | succ N ih =>
      intro hnot_succ
      by_cases hN : ω ∈ valuationBall K (N : ℤ)
      · exact ⟨N, Nat.lt_succ_self N, ⟨hN, hnot_succ⟩⟩
      · obtain ⟨j, hj, hmem⟩ := ih hN
        exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
  obtain ⟨j, _, hj⟩ := hfind M hnot_M
  exact ⟨j, hj⟩

omit [CharP K p] in
lemma localAddHaar_singleton_zero {hc : 0 < c} {ζ : Fin c → K}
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

private lemma tsum_sq_fine_pairing_unitShell {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : SobolevFreqSpace K 0) (j : ℕ) :
    Summable (fun k : ℕ ↦
      ‖∫ ω, (f : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
    (∑' k : ℕ,
      ‖∫ ω, (f : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) =
      ∫ ω in valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ),
        ‖(f : K → ℂ) ω‖ ^ 2 ∂(localAddHaar K) := by
  have hU_meas : MeasurableSet ((𝒪[K] : Set K) \ valuationBall K 1) :=
    Valuation.isOpen_integer.measurableSet.diff (measurableSet_valuationBall_one hπ)
  let u_pos : Kˣ := π ^ (j : ℤ)
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hu_cancel2 : ∀ ω : K, (u_pos : K) * ((u_neg : K) * ω) = ω := fun ω ↦ by
    dsimp [u_neg, u_pos]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]
  have hemb_pos : MeasurableEmbedding (fun η : K ↦ (u_pos : K) * η) :=
    (Homeomorph.mulLeft₀ (u_pos : K) u_pos.ne_zero).measurableEmbedding
  have hemb_neg : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_neg : K) u_neg.ne_zero).measurableEmbedding
  have hmap_pos : Measure.map (fun η : K ↦ (u_pos : K) * η) (localAddHaar K) =
      (((p ^ c : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) • localAddHaar K := by
    ext E hE
    rw [Measure.map_apply hemb_pos.measurable hE, smul_apply, smul_eq_mul]
    have hpre : (fun η : K ↦ (u_pos : K) * η) ⁻¹' E = (u_neg : K) • E := by
      ext η
      simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      refine ⟨fun hη ↦ ⟨(u_pos : K) * η, hη, ?_⟩, ?_⟩
      · dsimp [u_neg, u_pos]
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]
      · rintro ⟨y, hy, rfl⟩
        exact (hu_cancel2 y).symm ▸ hy
    rw [hpre, addHaar_smul_of_isNonarchimedeanLocalField (localAddHaar K) u_neg]
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
    have habs : (normalizedAbsoluteValue K (u_neg : K) : ℝ≥0) = (p ^ c : ℝ≥0) ^ j := by
      ext
      have hu : (u_neg : K) = ((ϖ : K) ^ j)⁻¹ := by
        simp [u_neg, zpow_neg, zpow_natCast, hϖ_eq]
      change ((normalizedAbsoluteValue K (u_neg : K) : ℚ≥0) : ℝ) = ((p ^ c : ℝ≥0) ^ j : ℝ)
      rw [hu, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
      push_cast; rw [inv_pow, inv_inv]
    change ((normalizedAbsoluteValue K (u_neg : K) : ℝ≥0) : ℝ≥0∞) * localAddHaar K E =
      (((p ^ c : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) * localAddHaar K E
    rw [habs]
  let g_fn : K → ℂ :=
    ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun η ↦ (f : K → ℂ) ((u_pos : K) * η))
  have hg_meas : Measurable g_fn :=
    (((Lp.stronglyMeasurable f).measurable.comp
      (measurable_const_mul (u_pos : K)))).indicator hU_meas
  have hg_memLp : MemLp g_fn 2 (sobolevFreqMeasure K 0) := by
    rw [memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight hg_meas.aestronglyMeasurable]
    have hf_int := integrable_sq_mul_sobolevWeight f
    have hf_comp : Integrable (fun η : K ↦ ‖(f : K → ℂ) ((u_pos : K) * η)‖ ^ 2 *
        sobolevWeight K 0 ((u_pos : K) * η)) (localAddHaar K) := by
      change Integrable ((fun ω : K ↦ ‖(f : K → ℂ) ω‖ ^ 2 * sobolevWeight K 0 ω) ∘
        fun η : K ↦ (u_pos : K) * η) (localAddHaar K)
      rw [← hemb_pos.integrable_map_iff, hmap_pos]
      exact hf_int.smul_measure ENNReal.coe_ne_top
    refine hf_comp.mono' (hg_meas.norm.pow_const 2 |>.mul
      (sobolevWeight_measurable 0)).aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sobolevWeight_pos 0 η).le),
      sobolevWeight_zero, sobolevWeight_zero, mul_one, mul_one]
    by_cases hη : η ∈ (𝒪[K] : Set K) \ valuationBall K 1 <;> simp [g_fn, hη]
  let F_j : SobolevFreqSpace K 0 := hg_memLp.toLp g_fn
  have hFj_ae : (F_j : K → ℂ) =ᵐ[localAddHaar K] g_fn :=
    (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp hg_memLp)
  have hFj_sub : F_j ∈ reducingSubspace K 0 (𝒪[K] : Set K) := mem_reducingSubspace_iff.mpr
    (hFj_ae.mono fun η hη hnot ↦ by
      rw [hη]
      apply Set.indicator_of_notMem
      rintro ⟨hmem, _⟩
      exact hnot hmem)
  have hcov_c (H : K → ℂ) :
      (∫ ω, H ((u_neg : K) * ω) ∂(localAddHaar K)) =
      (((p ^ c : ℝ)⁻¹) ^ j : ℂ) * ∫ η, H η ∂(localAddHaar K) := by
    rw [← hemb_neg.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv, Complex.real_smul]
  have hcov_r (H : K → ℝ) :
      (∫ ω, H ((u_neg : K) * ω) ∂(localAddHaar K)) =
      (((p ^ c : ℝ)⁻¹) ^ j) * ∫ η, H η ∂(localAddHaar K) := by
    rw [← hemb_neg.integral_map, map_mulLeft_units_zpow_haar hζ hπ j, integral_smul_measure]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hsc_sq :
      ‖((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        (((p ^ c : ℝ)⁻¹) ^ j : ℂ)‖ ^ 2 = ((p ^ c : ℝ)⁻¹) ^ j := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _),
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast ((p ^ c : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le]
    have hexp : (j : ℝ) * ((1 : ℝ) / 2 - 0) * ((2 : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
    have hcancel : (p ^ c : ℝ) ^ j * (((p ^ c : ℝ)⁻¹) ^ j) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
    calc (p ^ c : ℝ) ^ j * ((((p ^ c : ℝ)⁻¹) ^ j) ^ 2)
      _ = ((p ^ c : ℝ) ^ j * (((p ^ c : ℝ)⁻¹) ^ j)) * (((p ^ c : ℝ)⁻¹) ^ j) := by ring
      _ = ((p ^ c : ℝ)⁻¹) ^ j := by rw [hcancel, one_mul]
  have hscale_ae : ∀ᵐ ω ∂(localAddHaar K),
      (unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) =
      ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) := by
    have hac : Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K) ≪
        localAddHaar K := by
      rw [map_mulLeft_units_zpow_haar hζ hπ j]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact (hemb_neg.ae_map_iff (p := fun y ↦
      (unitShellIndicatorSobolevZero hζ hπ : K → ℂ) y =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
      (hac (unitShellIndicatorSobolevZero_coeFn hζ hπ))
  have hterm_eq (k : ℕ) :
      ‖∫ ω, (f : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 =
      (((p ^ c : ℝ)⁻¹) ^ j) *
        ‖∫ η, (F_j : K → ℂ) η *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) η) *
          charPairing hζ hπ (cosetRep p c ζ π k) η *
          ((sobolevWeight K 0 η : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
    have hae_k :
        (fun ω : K ↦ (f : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ)) =ᵐ[localAddHaar K]
        fun ω : K ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          ((fun η : K ↦ g_fn η * charPairing hζ hπ (cosetRep p c ζ π k) η)
            ((u_neg : K) * ω)) := by
      filter_upwards [hscale_ae] with ω hω
      rw [hω, sobolevWeight_zero, Complex.ofReal_one, mul_one]
      change (f : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star (((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
            ((u_neg : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω) =
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          (g_fn ((u_neg : K) * ω) *
            charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω))
      by_cases hmem : (u_neg : K) * ω ∈ (𝒪[K] : Set K) \ valuationBall K 1
      · dsimp only [g_fn]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, star_one, mul_one,
          hu_cancel2 ω]
        ring
      · dsimp only [g_fn]
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, star_zero, mul_zero,
          zero_mul, mul_zero]
    have hae_Fj :
        (fun η : K ↦ g_fn η * charPairing hζ hπ (cosetRep p c ζ π k) η) =ᵐ[localAddHaar K]
        fun η : K ↦ (F_j : K → ℂ) η *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) η) *
          charPairing hζ hπ (cosetRep p c ζ π k) η *
          ((sobolevWeight K 0 η : ℝ) : ℂ) := by
      filter_upwards [hFj_ae] with η hη
      rw [hη, sobolevWeight_zero, Complex.ofReal_one, mul_one]
      by_cases hmem : η ∈ (𝒪[K] : Set K) \ valuationBall K 1
      · rcases hmem with ⟨hmem_O, _⟩
        rw [Set.indicator_of_mem hmem_O, star_one, mul_one]
      · dsimp only [g_fn]
        rw [Set.indicator_of_notMem hmem, zero_mul, zero_mul, zero_mul]
    rw [integral_congr_ae hae_k, integral_const_mul,
      hcov_c (fun η ↦ g_fn η * charPairing hζ hπ (cosetRep p c ζ π k) η),
      integral_congr_ae hae_Fj, ← mul_assoc, norm_mul, mul_pow, hsc_sq]
  simp_rw [hterm_eq]
  have hparseval := tsum_sq_coarse_pairing_integer hζ hπ ⟨F_j, hFj_sub⟩
  refine ⟨hparseval.1.mul_left _, ?_⟩
  rw [tsum_mul_left, hparseval.2, sobolevFreqSpace_norm_sq]
  have hFj_sq :
      (∫ η, ‖(F_j : K → ℂ) η‖ ^ 2 * sobolevWeight K 0 η ∂(localAddHaar K)) =
      ∫ η, ‖g_fn η‖ ^ 2 ∂(localAddHaar K) := by
    refine integral_congr_ae (hFj_ae.mono fun η hη ↦ ?_)
    dsimp only
    rw [hη, sobolevWeight_zero, mul_one]
  rw [hFj_sq, ← hcov_r (fun η ↦ ‖g_fn η‖ ^ 2)]
  have hshell_meas : MeasurableSet
      (valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ)) :=
    (measurableSet_valuationBall_nat hπ j).diff (measurableSet_valuationBall_nat hπ (j + 1))
  rw [← integral_indicator hshell_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hiff := zpow_neg_mul_mem_unitShell_iff hπ j ω
  by_cases hmem : ω ∈ valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ)
  · rw [Set.indicator_of_mem hmem]
    dsimp only [g_fn]
    rw [Set.indicator_of_mem (hiff.mpr hmem), hu_cancel2]
  · rw [Set.indicator_of_notMem hmem]
    dsimp only [g_fn]
    rw [Set.indicator_of_notMem (mt hiff.mp hmem), norm_zero, sq, zero_mul]

/-- **Intended-domain $L = 1$ fine-wavelet non-vacuity**: over every local field $K$ of prime
characteristic $p > 0$, on the reducing subspace $FH^0(\mathcal{O}_K)$ ($\Omega = \mathcal{O}_K$,
$s = 0$), the $L = 1$ pure fine-wavelet system with $\psi_0 = \tilde{\psi}_0 = 0$ and
non-degenerate generator $\Psi_0 = \tilde{\Psi}_0 = \mathbf{1}_{\mathcal{O}_K^\times}$
($\|\Psi_0\|_{H^0(K)}^2 = 1 - (p^c)^{-1} > 0$) satisfies `OffResidueCrossTermsVanish`,
`IsNonhomogWaveletBessel`, `IsNonhomogWaveletBiframeKernel`, and `IsNonhomogWaveletBiframe`
with Bessel bounds $B_1 = B_2 = 1$. -/
theorem exists_fine_nonhomogWaveletBiframe_on_integerRing {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    singletonUnitShellGenerators hζ hπ 0 ≠ 0 ∧
      OffResidueCrossTermsVanish hζ hπ
        (fun l ↦ (singletonUnitShellGenerators hζ hπ l : K → ℂ))
        (fun l ↦ (singletonUnitShellNegGenerators hζ hπ l : K → ℂ)) ∧
      IsNonhomogWaveletBessel hζ hπ 0 0
        (singletonUnitShellGenerators hζ hπ) (reducingSubspace K 0 (𝒪[K] : Set K)) 1 ∧
      IsNonhomogWaveletBiframeKernel hζ hπ (0 : SobolevFreqSpace K 0)
        (0 : SobolevFreqSpace K (-0))
        (singletonUnitShellGenerators hζ hπ) (singletonUnitShellNegGenerators hζ hπ)
        (𝒪[K] : Set K) ∧
      IsNonhomogWaveletBiframe hζ hπ 0 (0 : SobolevFreqSpace K 0)
        (0 : SobolevFreqSpace K (-0))
        (singletonUnitShellGenerators hζ hπ) (singletonUnitShellNegGenerators hζ hπ)
        (𝒪[K] : Set K) 1 1 := by
  let Ψ := singletonUnitShellGenerators hζ hπ
  let Ψtilde := singletonUnitShellNegGenerators hζ hπ
  have hΨ_supp : ∀ l : Fin 1, ∀ᵐ ω ∂(localAddHaar K),
      ω ∉ (𝒪[K] : Set K) → (Ψ l : K → ℂ) ω = 0 := fun _ ↦
    (unitShellIndicatorSobolevZero_coeFn hζ hπ).mono fun ω hω hnot ↦ by
      dsimp only [Ψ, singletonUnitShellGenerators]
      rw [hω]
      apply Set.indicator_of_notMem
      rintro ⟨hmem, _⟩
      exact hnot hmem
  have hΨtilde_supp : ∀ l : Fin 1, ∀ᵐ ω ∂(localAddHaar K),
      ω ∉ (𝒪[K] : Set K) → (Ψtilde l : K → ℂ) ω = 0 := fun _ ↦
    (unitShellIndicatorSobolevNegZero_coeFn hζ hπ).mono fun ω hω hnot ↦ by
      dsimp only [Ψtilde, singletonUnitShellNegGenerators]
      rw [hω]
      apply Set.indicator_of_notMem
      rintro ⟨hmem, _⟩
      exact hnot hmem
  have hcoe_eq : (fun l ↦ (Ψtilde l : K → ℂ)) = (fun l ↦ (Ψ l : K → ℂ)) :=
    funext fun l ↦ sobolevFreqSpaceOfEq_coeFn neg_zero.symm (Ψ l)
  have hoff_cross := offResidueCrossTermsVanish_of_subset_integer hζ hπ Ψ Ψtilde
    hΨ_supp hΨtilde_supp
  have hoff_self₁ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψ l : K → ℂ)) (fun l ↦ (Ψ l : K → ℂ)) := hcoe_eq ▸ hoff_cross
  have hoff_self₂ : OffResidueCrossTermsVanish hζ hπ
      (fun l ↦ (Ψtilde l : K → ℂ)) (fun l ↦ (Ψtilde l : K → ℂ)) := hcoe_eq ▸ hoff_self₁
  have hbess0 (f0 : SobolevFreqSpace K 0) :
      Summable (fun j : ℕ ↦ ∑' k : ℕ,
        ‖∫ ω, (f0 : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
      (∑' j : ℕ, ∑' k : ℕ,
        ‖∫ ω, (f0 : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤ ‖f0‖ ^ 2 := by
    let shell (j : ℕ) : Set K := valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ)
    have hshell_meas (j : ℕ) : MeasurableSet (shell j) :=
      (measurableSet_valuationBall_nat hπ j).diff (measurableSet_valuationBall_nat hπ (j + 1))
    have hf_int0 : Integrable (fun ω : K ↦ ‖(f0 : K → ℂ) ω‖ ^ 2) (localAddHaar K) := by
      refine (integrable_sq_mul_sobolevWeight f0).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [sobolevWeight_zero]
    have hrange_le (J : ℕ) :
        (∑ j ∈ Finset.range J, ∑' k : ℕ,
          ‖∫ ω, (f0 : K → ℂ) ω *
            ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
            star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
              (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
            charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
            ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ≤ ‖f0‖ ^ 2 := by
      have hsum_eq :
          (∑ j ∈ Finset.range J, ∑' k : ℕ,
            ‖∫ ω, (f0 : K → ℂ) ω *
              ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
              star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
                (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
              charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
              ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) =
          ∑ j ∈ Finset.range J, ∫ ω in shell j, ‖(f0 : K → ℂ) ω‖ ^ 2 ∂(localAddHaar K) :=
        Finset.sum_congr rfl fun j _ ↦ (tsum_sq_fine_pairing_unitShell hζ hπ f0 j).2
      rw [hsum_eq, ← integral_biUnion_finset (Finset.range J) (fun j _ ↦ hshell_meas j)
        (fun j₁ _ j₂ _ hne ↦ disjoint_valuationShell hζ hπ hne)
        (fun j _ ↦ hf_int0.integrableOn)]
      have hnorm_eq : ‖f0‖ ^ 2 = ∫ ω, ‖(f0 : K → ℂ) ω‖ ^ 2 ∂(localAddHaar K) := by
        rw [sobolevFreqSpace_norm_sq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp [sobolevWeight_zero]
      rw [hnorm_eq]
      exact setIntegral_le_integral hf_int0 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hsum_j : Summable (fun j : ℕ ↦ ∑' k : ℕ,
        ‖∫ ω, (f0 : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hrange_le
    exact ⟨hsum_j, le_of_tendsto' hsum_j.hasSum.tendsto_sum_nat hrange_le⟩
  have hbess : IsNonhomogWaveletBessel hζ hπ 0 0 Ψ (reducingSubspace K 0 (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    have hzero_coarse (k : ℕ) :
        ‖∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
          star (((0 : SobolevFreqSpace K 0) : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 = 0 := by
      have hae0 := (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq
        (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K 0))
      have hint0 :
          (∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
            star (((0 : SobolevFreqSpace K 0) : K → ℂ) ω) *
            charPairing hζ hπ (cosetRep p c ζ π k) ω *
            ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)) = 0 := by
        refine integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ ?_)
        dsimp only [Pi.zero_apply] at hω ⊢
        rw [hω, star_zero, mul_zero, zero_mul, zero_mul]
      rw [hint0, norm_zero, sq, zero_mul]
    simp_rw [hzero_coarse]
    refine ⟨summable_zero,
      fun _ j ↦ (tsum_sq_fine_pairing_unitShell hζ hπ (f : SobolevFreqSpace K 0) j).1,
      fun _ ↦ (hbess0 (f : SobolevFreqSpace K 0)).1, ?_⟩
    rw [tsum_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    exact (hbess0 (f : SobolevFreqSpace K 0)).2
  have hbess_tilde : IsNonhomogWaveletBessel hζ hπ (-0) 0 Ψtilde
      (reducingSubspace K (-0) (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    let f0 : SobolevFreqSpace K 0 := sobolevFreqSpaceOfEq neg_zero f
    have hzero_coarse (k : ℕ) :
        ‖∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω *
          star (((0 : SobolevFreqSpace K (-0)) : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 = 0 := by
      have hae0 := (haar_absolutelyContinuous_sobolevFreqMeasure (-0)).ae_eq
        (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K (-0)))
      have hint0 :
          (∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω *
            star (((0 : SobolevFreqSpace K (-0)) : K → ℂ) ω) *
            charPairing hζ hπ (cosetRep p c ζ π k) ω *
            ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)) = 0 := by
        refine integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ ?_)
        dsimp only [Pi.zero_apply] at hω ⊢
        rw [hω, star_zero, mul_zero, zero_mul, zero_mul]
      rw [hint0, norm_zero, sq, zero_mul]
    have hcongr_fine (j k : ℕ) :
        ‖∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - (-0)))) : ℝ) : ℂ) *
          star ((Ψtilde 0 : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 =
        ‖∫ ω, (f0 : K → ℂ) ω *
          ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
          star ((unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
          charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2 := by
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [f0, Ψtilde, singletonUnitShellNegGenerators, unitShellIndicatorSobolevNegZero]
    simp_rw [hzero_coarse]
    refine ⟨summable_zero,
      fun l j ↦ by
        rw [Subsingleton.elim l 0]
        simp_rw [hcongr_fine j]
        exact (tsum_sq_fine_pairing_unitShell hζ hπ f0 j).1,
      fun l ↦ by
        rw [Subsingleton.elim l 0]
        simp_rw [hcongr_fine]
        exact (hbess0 f0).1, ?_⟩
    rw [tsum_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul]
    simp_rw [hcongr_fine]
    have hnorm_eq : ‖f0‖ = ‖(f : SobolevFreqSpace K (-0))‖ := norm_sobolevFreqSpaceOfEq neg_zero _
    rw [← hnorm_eq]
    exact (hbess0 f0).2
  have hker : IsNonhomogWaveletBiframeKernel hζ hπ (0 : SobolevFreqSpace K 0)
      (0 : SobolevFreqSpace K (-0)) Ψ Ψtilde (𝒪[K] : Set K) := by
    have hall_scale : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
        (unitShellIndicatorSobolevZero hζ hπ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) =
        ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) := by
      refine ae_all_iff.mpr fun j ↦ ?_
      let u_neg : Kˣ := π ^ (-(j : ℤ))
      have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
        (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
      have hac : Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K) ≪
          localAddHaar K := by
        rw [map_mulLeft_units_zpow_haar hζ hπ j]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      exact (hemb.ae_map_iff (p := fun y ↦
        (unitShellIndicatorSobolevZero hζ hπ : K → ℂ) y =
          ((𝒪[K] : Set K) \ valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
        (hac (unitShellIndicatorSobolevZero_coeFn hζ hπ))
    have hae_ne_zero : ∀ᵐ ω ∂(localAddHaar K), ω ≠ 0 := by
      rw [ae_iff]
      simpa [Set.ofPred_eq_eq_singleton] using localAddHaar_singleton_zero hζ hπ
    have hae0 := (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq
      (Lp.coeFn_zero ℂ 2 (sobolevFreqMeasure K 0))
    refine ⟨?_, fun r hr ↦ ?_⟩
    · filter_upwards [hae0, hall_scale, hae_ne_zero] with ω hω0 hω_scale hω_ne hω_int
      rw [hω0, Pi.zero_apply, zero_mul, zero_add, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      obtain ⟨j₀, hj₀⟩ := exists_valuationShell_of_mem_integer_ne_zero hζ hπ hω_int hω_ne
      rw [tsum_eq_single j₀]
      · dsimp only [Ψ, Ψtilde, singletonUnitShellGenerators, singletonUnitShellNegGenerators,
          unitShellIndicatorSobolevNegZero]
        rw [sobolevFreqSpaceOfEq_coeFn, hω_scale j₀,
          Set.indicator_of_mem ((zpow_neg_mul_mem_unitShell_iff hπ j₀ ω).mpr hj₀)]
        simp
      · intro j hj_ne
        dsimp only [Ψ, Ψtilde, singletonUnitShellGenerators, singletonUnitShellNegGenerators,
          unitShellIndicatorSobolevNegZero]
        have hnot_j : ω ∉ valuationBall K (j : ℤ) \ valuationBall K ((j + 1 : ℕ) : ℤ) :=
          Set.disjoint_right.mp (disjoint_valuationShell hζ hπ hj_ne) hj₀
        rw [sobolevFreqSpaceOfEq_coeFn, hω_scale j,
          Set.indicator_of_notMem (mt (zpow_neg_mul_mem_unitShell_iff hπ j ω).mp hnot_j)]
        simp
    · filter_upwards with ω ⟨hω_int, hω_shift⟩
      have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
        have hdiff : (ω + cosetRep p c ζ π r) - ω ∈ 𝒪[K] := sub_mem hω_shift hω_int
        simpa using hdiff
      have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
      omega
  have hbiframe : IsNonhomogWaveletBiframe hζ hπ 0 0 0 Ψ Ψtilde (𝒪[K] : Set K) 1 1 :=
    nonhomogWaveletBiframe_of_kernel hζ hπ 0 0 Ψ Ψtilde hoff_self₁ hoff_self₂ hoff_cross
      Valuation.isOpen_integer.measurableSet hbess hbess_tilde hker
  exact ⟨unitShellIndicatorSobolevZero_ne_zero hζ hπ, hoff_cross, hbess, hker, hbiframe⟩

end UnitShellWaveletWitness

end Papers.arxiv_2110_11243
