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

public import Papers.arxiv_2110_11243.SobolevBiframeTheorem

/-!
# Intended-Domain Non-Vacuity, Domain Counterexample, and Off-Residue Cross-Term Sharpness

This module establishes three results over every local field $K$ of prime characteristic $p > 0$
(`IsNonarchimedeanLocalField K`, `[CharP K p]`):

1. **Intended-domain coarse non-vacuity (`exists_nonhomogWaveletBiframe_on_integerRing`)**:
   On the reducing subspace $FH^0(\mathcal{O}_K)$ ($\Omega = \mathcal{O}_K$, $s = 0$), the coarse
   Haar-type generator $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K}$ ($L = 0$) satisfies
   every hypothesis of Theorem 3.3 (`t 3.1`, eq. `3.12`) and forms a genuine nonhomogeneous
   wavelet bi-frame with Bessel bounds $B_1 = B_2 = 1$ (complemented at $L = 1$ with non-degenerate
   fine wavelet generators in `UnitShellWaveletWitness`).
2. **Necessity domain counterexample (`counterexample_theorem_3_1_necessity_off_shifted_support`)**:
   In `main.tex` (Theorem 3.3, `t 3.1`, eq. `3.12`, lines 354–356), the
   characterization kernel equation is stated a.e. on $\Omega$ for all $k \in \mathbb{N}_0$. Taking
   $\Omega = \mathcal{O}_K$, $s = 0$, $L = 0$, and
   $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))} \in H^0(K)$
   yields a genuine nonhomogeneous wavelet bi-frame on $(FH^0(\mathcal{O}_K), FH^0(\mathcal{O}_K))$
   whose $k = 1$ kernel equals $1 \neq 0$ everywhere on $\Omega = \mathcal{O}_K$ (which has
   positive Haar measure $1$). Thus necessity for $k \ge 1$ holds a.e. on
   $\Omega \cap (\Omega - u(k))$, not a.e. on $\Omega$.
3. **Off-residue cross-term sharpness (`counterexample_theorem_3_1_off_residue_cross_term`)**:
   Under the literal contractive frequency dilation $\mathfrak{p}^{-j}\omega$ written in
   `main.tex` eqs. `(3.1)`, `(3.5)`, and `(3.12)` (`nonhomogFineAtomFreqContractive`), taking
   $\Omega = \mathcal{O}_K$, $s = 0$, $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K}$,
   $L = 1$, $\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$, and
   $\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)}$ satisfies both the
   expansive and contractive frequency-domain kernel identities on $\Omega = \mathcal{O}_K$, yet
   violates `OffResidueCrossTermsVanish` and produces a nonzero off-residue fine-scale pairing
   product $(p^c)^{-3} \neq 0$ at $j = 1, k = 1$ against $f = \mathbf{1}_{\mathcal{O}_K}$.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section ErrataCounterexamples

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Transport an element of $H^{s_1}(K)$ along an equality $s_1 = s_2$. -/
def sobolevFreqSpaceOfEq {s₁ s₂ : ℝ} (h : s₁ = s₂) (f : SobolevFreqSpace K s₁) :
    SobolevFreqSpace K s₂ :=
  h ▸ f

@[simp]
lemma sobolevFreqSpaceOfEq_coeFn {s₁ s₂ : ℝ} (h : s₁ = s₂) (f : SobolevFreqSpace K s₁) :
    (sobolevFreqSpaceOfEq h f : K → ℂ) = (f : K → ℂ) := by
  subst h; rfl

@[simp]
lemma norm_sobolevFreqSpaceOfEq {s₁ s₂ : ℝ} (h : s₁ = s₂) (f : SobolevFreqSpace K s₁) :
    ‖sobolevFreqSpaceOfEq h f‖ = ‖f‖ := by
  subst h; rfl

/-- Empty family of fine wavelet generators ($L = 0$). -/
def emptyFineGenerators (s : ℝ) : Fin 0 → SobolevFreqSpace K s :=
  Fin.elim0

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Membership of $\mathcal{O}_K$ in $B_K(0)$. -/
lemma integer_subset_valuationBall_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (𝒪[K] : Set K) ⊆ valuationBall K (-(0 : ℤ)) := by
  have hv := cosetRep_vadd_integer_subset_valuationBall hζ hπ 0 0 (by simp)
  rw [cosetRep_zero, zero_vadd] at hv
  exact hv

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Membership of $\mathcal{O}_K \cup (\mathcal{O}_K + u(1))$ in $B_K(-1)$. -/
lemma integer_union_shift_one_subset_ball {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ((𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))) ⊆
      valuationBall K (-(1 : ℤ)) := by
  have hq_gt : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have h0 : (𝒪[K] : Set K) ⊆ valuationBall K (-(1 : ℤ)) := by
    have hv := cosetRep_vadd_integer_subset_valuationBall hζ hπ 1 0 (by positivity)
    rw [cosetRep_zero, zero_vadd] at hv
    exact hv
  have h1 : ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K)) ⊆
      valuationBall K (-(1 : ℤ)) := by
    have hv := cosetRep_vadd_integer_subset_valuationBall hζ hπ 1 1 (by simpa using hq_gt)
    intro x hx
    apply hv
    rcases hx with ⟨y, hy, rfl⟩
    rw [Set.mem_vadd_set]
    exact ⟨y, hy, add_comm _ _⟩
  exact Set.union_subset h0 h1

omit [CharP K p] in
/-- The canonical indicator $\mathbf{1}_{\mathcal{O}_K}$ viewed in $H^0(K)$. -/
def integerIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K 0 :=
  (memLp_indicator_reducingSubspace hζ hπ (s := 0)
    Valuation.isOpen_integer.measurableSet 0 (integer_subset_valuationBall_zero hζ hπ)).toLp
    ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma integerIndicatorSobolevZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (integerIndicatorSobolevZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      (𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
lemma integerIndicatorSobolevZero_mem_reducingSubspace {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    integerIndicatorSobolevZero hζ hπ ∈ reducingSubspace K 0 (𝒪[K] : Set K) := by
  rw [mem_reducingSubspace_iff]
  filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ] with ω hω hnot
  rw [hω, Set.indicator_of_notMem hnot]

omit [CharP K p] in
lemma norm_integerIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ‖integerIndicatorSobolevZero hζ hπ‖ = 1 := by
  have hsq : ‖integerIndicatorSobolevZero hζ hπ‖ ^ 2 = 1 := by
    rw [sobolevFreqSpace_norm_sq]
    have hcongr :
        (fun ω : K ↦ ‖(integerIndicatorSobolevZero hζ hπ : K → ℂ) ω‖ ^ 2 *
          sobolevWeight K 0 ω) =ᵐ[localAddHaar K]
        (𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℝ)) := by
      filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ] with ω hω
      rw [hω]
      by_cases hmem : ω ∈ (𝒪[K] : Set K) <;> simp [hmem, sobolevWeight_zero]
    rw [integral_congr_ae hcongr, integral_indicator Valuation.isOpen_integer.measurableSet,
      setIntegral_const, Measure.real, localAddHaar_integer]
    simp
  nlinarith [norm_nonneg (integerIndicatorSobolevZero hζ hπ)]

/-- Parseval identity for any element $f \in FH^0(\mathcal{O}_K)$ paired against the integer-ring
character system $\{\chi_{u(k)} \mathbf{1}_{\mathcal{O}_K} : k \in \mathbb{N}\}$:
$\sum_{k=0}^\infty |\int_{\mathcal{O}_K} \widehat{f}(\omega) \chi_{u(k)}(\omega)\,d\omega|^2 =
\|f\|_{H^0(K)}^2$. -/
lemma tsum_sq_coarse_pairing_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : reducingSubspace K 0 (𝒪[K] : Set K)) :
    Summable (fun k : ℕ ↦
      ‖∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
        star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) ∧
    (∑' k : ℕ,
      ‖∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
        star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ ^ 2) =
      ‖(f : SobolevFreqSpace K 0)‖ ^ 2 := by
  have hmeas_O : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hf_memLp0 : MemLp ((f : SobolevFreqSpace K 0) : K → ℂ) 2 (localAddHaar K) :=
    sobolevFreqMeasure_zero (K := K) ▸ Lp.memLp (f : SobolevFreqSpace K 0)
  have hf_conj_memLp_O : MemLp (fun ω : K ↦ star (((f : SobolevFreqSpace K 0) : K → ℂ) ω)) 2
      (integerAddHaar K) := by
    rw [integerAddHaar_def]
    exact hf_memLp0.star.restrict _
  let fO_conj : Lp ℂ 2 (integerAddHaar K) := hf_conj_memLp_O.toLp _
  let z : l2CosetRep := inverseDiscreteFT hζ hπ fO_conj
  have hnorm_term (k : ℕ) :
      ‖∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
        star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
        charPairing hζ hπ (cosetRep p c ζ π k) ω *
        ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)‖ = ‖z k‖ := by
    have h_eq_ind :
        (∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω in (𝒪[K] : Set K),
          ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
            charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K) := by
      rw [← integral_indicator hmeas_O]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : ω ∈ (𝒪[K] : Set K) <;> simp [hmem, sobolevWeight_zero]
    have hstar_int :
        star (∫ ω in (𝒪[K] : Set K),
          ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
            charPairing hζ hπ (cosetRep p c ζ π k) ω ∂(localAddHaar K)) = z k := by
      rw [← starRingEnd_apply, ← integral_conj, inverseDiscreteFT_apply_eq_integral]
      have hcongr_O :
          (fun ω : K ↦ (fO_conj : K → ℂ) ω *
            star (charPairing hζ hπ (cosetRep p c ζ π k) ω)) =ᵐ[integerAddHaar K]
          (fun ω : K ↦ star (((f : SobolevFreqSpace K 0) : K → ℂ) ω) *
            star (charPairing hζ hπ (cosetRep p c ζ π k) ω)) := by
        filter_upwards [MemLp.coeFn_toLp hf_conj_memLp_O] with ω hω
        rw [hω]
      rw [integral_congr_ae hcongr_O, integerAddHaar_def]
      refine setIntegral_congr_fun hmeas_O fun ω _ ↦ ?_
      exact map_mul (starRingEnd ℂ) _ _
    rw [h_eq_ind, ← norm_star, hstar_int]
  simp_rw [hnorm_term]
  have hsum_z : Summable (fun k : ℕ ↦ ‖z k‖ ^ 2) := by
    simpa [Real.rpow_two] using z.2.summable (by norm_num)
  have htsum_z : (∑' k : ℕ, ‖z k‖ ^ 2) = ‖z‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
    simpa [Real.rpow_two] using hlp.symm
  have hnorm_z_eq : ‖z‖ ^ 2 = ‖(f : SobolevFreqSpace K 0)‖ ^ 2 := by
    have hz_norm : ‖z‖ = ‖fO_conj‖ := (inverseDiscreteFT hζ hπ).norm_map fO_conj
    rw [hz_norm, ← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      L2.inner_def, sobolevFreqSpace_norm_sq]
    have hcongr_inner :
        (fun ω : K ↦ inner ℂ ((fO_conj : K → ℂ) ω) ((fO_conj : K → ℂ) ω)) =ᵐ[
          integerAddHaar K]
        fun ω : K ↦ ((‖((f : SobolevFreqSpace K 0) : K → ℂ) ω‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp hf_conj_memLp_O] with ω hω
      rw [hω, RCLike.inner_apply, RCLike.mul_conj, norm_star]
      simp
    rw [integral_congr_ae hcongr_inner, integerAddHaar_def, ← integral_indicator hmeas_O,
      ← integral_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [mem_reducingSubspace_iff.mp f.2] with ω hω_not
    by_cases hmem : ω ∈ (𝒪[K] : Set K)
    · simp [hmem, sobolevWeight_zero]
    · simp [hmem, hω_not hmem]
  exact ⟨hsum_z, htsum_z.trans hnorm_z_eq⟩

/-- **Intended-domain non-vacuity**: over every local field $K$ of prime characteristic $p > 0$,
on the reducing subspace $FH^0(\mathcal{O}_K)$ ($\Omega = \mathcal{O}_K$, $s = 0$), the coarse
indicator $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K}$ ($L = 0$) satisfies every
hypothesis of Theorem 3.3 (`t 3.1`, eq. `3.12`) and forms a genuine nonhomogeneous wavelet
bi-frame with Bessel bounds $B_1 = B_2 = 1$. -/
theorem exists_nonhomogWaveletBiframe_on_integerRing {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBessel hζ hπ 0 (integerIndicatorSobolevZero hζ hπ)
        (emptyFineGenerators (K := K) 0) (reducingSubspace K 0 (𝒪[K] : Set K)) 1 ∧
      IsNonhomogWaveletBiframeKernel hζ hπ (integerIndicatorSobolevZero hζ hπ)
        (sobolevFreqSpaceOfEq neg_zero.symm (integerIndicatorSobolevZero hζ hπ))
        (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0))
        (𝒪[K] : Set K) ∧
      IsNonhomogWaveletBiframe hζ hπ 0 (integerIndicatorSobolevZero hζ hπ)
        (sobolevFreqSpaceOfEq neg_zero.symm (integerIndicatorSobolevZero hζ hπ))
        (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0))
        (𝒪[K] : Set K) 1 1 := by
  let ψ₀ := integerIndicatorSobolevZero hζ hπ
  let ψtilde₀ : SobolevFreqSpace K (-0) := sobolevFreqSpaceOfEq neg_zero.symm ψ₀
  let Ψ := emptyFineGenerators (K := K) 0
  let Ψtilde := emptyFineGenerators (K := K) (-0)
  have hbess : IsNonhomogWaveletBessel hζ hπ 0 ψ₀ Ψ (reducingSubspace K 0 (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    have hparseval := tsum_sq_coarse_pairing_integer hζ hπ f
    have hcongr_k (k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae ?_
      filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ] with ω hω
      rw [hω]
    simp_rw [hcongr_k]
    refine ⟨hparseval.1, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    exact hparseval.2.le
  have hbess_tilde : IsNonhomogWaveletBessel hζ hπ (-0) ψtilde₀ Ψtilde
      (reducingSubspace K (-0) (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    let f0 : SobolevFreqSpace K 0 := sobolevFreqSpaceOfEq neg_zero f
    have hf0_mem : f0 ∈ reducingSubspace K 0 (𝒪[K] : Set K) := by
      rw [mem_reducingSubspace_iff]
      filter_upwards [mem_reducingSubspace_iff.mp f.2] with ω hω hnot
      simpa [f0] using hω hnot
    have hparseval := tsum_sq_coarse_pairing_integer hζ hπ ⟨f0, hf0_mem⟩
    have hcongr_k (k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, ((f0 : SobolevFreqSpace K 0) : K → ℂ) ω *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae ?_
      filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ] with ω hω
      have hψt : (ψtilde₀ : K → ℂ) ω = (𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω := by
        simpa [ψtilde₀, ψ₀] using hω
      have hf_eq : ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω =
          ((f0 : SobolevFreqSpace K 0) : K → ℂ) ω := by
        simp [f0]
      rw [hψt, hf_eq]
      simp [sobolevWeight_zero]
    simp_rw [hcongr_k]
    refine ⟨hparseval.1, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    have hnorm_eq : ‖f0‖ = ‖(f : SobolevFreqSpace K (-0))‖ := norm_sobolevFreqSpaceOfEq neg_zero _
    rw [← hnorm_eq]
    exact hparseval.2.le
  have hker : IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (𝒪[K] : Set K) := by
    refine ⟨fun l ↦ Fin.elim0 l, ?_, fun r hr ↦ ?_⟩
    · filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ] with ω hω hω_int
      have hψt : (ψtilde₀ : K → ℂ) ω = (𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω := by
        simpa [ψtilde₀, ψ₀] using hω
      rw [hω, hψt, Set.indicator_of_mem hω_int]
      simp
    · filter_upwards with ω ⟨hω_int, hω_shift⟩
      have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
        have hdiff : (ω + cosetRep p c ζ π r) - ω ∈ 𝒪[K] := sub_mem hω_shift hω_int
        simpa using hdiff
      have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
      omega
  have hbiframe : IsNonhomogWaveletBiframe hζ hπ 0 ψ₀ ψtilde₀ Ψ Ψtilde (𝒪[K] : Set K) 1 1 :=
    nonhomogWaveletBiframe_of_kernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
      Valuation.isOpen_integer.measurableSet hbess hbess_tilde hker
  exact ⟨hbess, hker, hbiframe⟩

omit [CharP K p] in
/-- The indicator $\mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))} \in H^0(K)$. -/
def shiftOneUnionIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K 0 :=
  (memLp_indicator_reducingSubspace hζ hπ (s := 0)
    (Valuation.isOpen_integer.measurableSet.union
      ((Homeomorph.addRight (cosetRep p c ζ π 1)).measurableEmbedding.measurableSet_image.mpr
        Valuation.isOpen_integer.measurableSet))
    1 (integer_union_shift_one_subset_ball hζ hπ)).toLp
    (((𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))).indicator
      (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma shiftOneUnionIndicatorSobolevZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (shiftOneUnionIndicatorSobolevZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))).indicator
        (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
/-- Dual-space view $\tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))} \in
H^{-0}(K)$. -/
def shiftOneUnionIndicatorSobolevNegZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K (-0) :=
  sobolevFreqSpaceOfEq neg_zero.symm (shiftOneUnionIndicatorSobolevZero hζ hπ)

omit [CharP K p] in
lemma shiftOneUnionIndicatorSobolevNegZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (shiftOneUnionIndicatorSobolevNegZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      ((𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))).indicator
        (fun _ : K ↦ (1 : ℂ)) := by
  simpa [shiftOneUnionIndicatorSobolevNegZero] using shiftOneUnionIndicatorSobolevZero_coeFn hζ hπ

/-- Frequency-domain bi-frame kernel expression at coset shift $u(r)$ and point $\omega \in K$. -/
def biframeKernelExpr {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (r : ℕ) (ω : K) : ℂ :=
  (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
    if r = 0 then
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω)))
    else
      (∑ l : Fin L, ∑ j ∈ Finset.range (cosetOrder p c r + 1),
        (Ψ l : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * (ω + cosetRep p c ζ π r))))

/-- The coarse pair
$\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))}$ ($L = 0$)
forms a nonhomogeneous wavelet bi-frame on $(FH^0(\mathcal{O}_K), FH^{-0}(\mathcal{O}_K))$ with
Bessel bounds $B_1 = B_2 = 1$. -/
lemma shiftOneUnion_isNonhomogWaveletBiframe {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBiframe hζ hπ 0 (shiftOneUnionIndicatorSobolevZero hζ hπ)
      (shiftOneUnionIndicatorSobolevNegZero hζ hπ)
      (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0))
      (𝒪[K] : Set K) 1 1 := by
  let ψ₀ := shiftOneUnionIndicatorSobolevZero hζ hπ
  let ψtilde₀ := shiftOneUnionIndicatorSobolevNegZero hζ hπ
  let Ψ := emptyFineGenerators (K := K) 0
  let Ψtilde := emptyFineGenerators (K := K) (-0)
  let E₁ : Set K := (𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))
  have hψ₀_ae := shiftOneUnionIndicatorSobolevZero_coeFn hζ hπ
  have hψtilde₀_ae := shiftOneUnionIndicatorSobolevNegZero_coeFn hζ hπ
  have hbess : IsNonhomogWaveletBessel hζ hπ 0 ψ₀ Ψ (reducingSubspace K 0 (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    have hparseval := tsum_sq_coarse_pairing_integer hζ hπ f
    have hcongr_k (k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω * star ((ψ₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, ((f : SobolevFreqSpace K 0) : K → ℂ) ω *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae ?_
      filter_upwards [hψ₀_ae, mem_reducingSubspace_iff.mp f.2] with ω hω hf_not
      by_cases hmem : ω ∈ (𝒪[K] : Set K)
      · have hE₁_mem : ω ∈ E₁ := Or.inl hmem
        have hψ₀_val : (ψ₀ : K → ℂ) ω = 1 := by
          rw [show (ψ₀ : K → ℂ) ω = E₁.indicator (fun _ : K ↦ (1 : ℂ)) ω from hω,
            Set.indicator_of_mem hE₁_mem]
        rw [hψ₀_val, Set.indicator_of_mem hmem]
      · simp [hmem, hf_not hmem]
    simp_rw [hcongr_k]
    refine ⟨hparseval.1, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    exact hparseval.2.le
  have hbess_tilde : IsNonhomogWaveletBessel hζ hπ (-0) ψtilde₀ Ψtilde
      (reducingSubspace K (-0) (𝒪[K] : Set K)) 1 := by
    refine ⟨zero_lt_one, fun f ↦ ?_⟩
    let f0 : SobolevFreqSpace K 0 := sobolevFreqSpaceOfEq neg_zero f
    have hf0_mem : f0 ∈ reducingSubspace K 0 (𝒪[K] : Set K) := by
      rw [mem_reducingSubspace_iff]
      filter_upwards [mem_reducingSubspace_iff.mp f.2] with ω hω hnot
      simpa [f0] using hω hnot
    have hparseval := tsum_sq_coarse_pairing_integer hζ hπ ⟨f0, hf0_mem⟩
    have hcongr_k (k : ℕ) :
        (∫ ω, ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K (-0) ω : ℝ) : ℂ) ∂(localAddHaar K)) =
        ∫ ω, ((f0 : SobolevFreqSpace K 0) : K → ℂ) ω *
          star ((𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) ω) *
          charPairing hζ hπ (cosetRep p c ζ π k) ω *
          ((sobolevWeight K 0 ω : ℝ) : ℂ) ∂(localAddHaar K) := by
      refine integral_congr_ae ?_
      filter_upwards [hψtilde₀_ae, mem_reducingSubspace_iff.mp f.2] with ω hω hf_not
      have hf_eq : ((f : SobolevFreqSpace K (-0)) : K → ℂ) ω =
          ((f0 : SobolevFreqSpace K 0) : K → ℂ) ω := by
        simp [f0]
      by_cases hmem : ω ∈ (𝒪[K] : Set K)
      · have hE₁_mem : ω ∈ E₁ := Or.inl hmem
        have hψt_val : (ψtilde₀ : K → ℂ) ω = 1 := by
          rw [show (ψtilde₀ : K → ℂ) ω = E₁.indicator (fun _ : K ↦ (1 : ℂ)) ω from hω,
            Set.indicator_of_mem hE₁_mem]
        rw [hf_eq, hψt_val, Set.indicator_of_mem hmem]
        simp [sobolevWeight_zero]
      · rw [hf_eq] at hf_not ⊢
        rw [hf_not hmem]
        simp
    simp_rw [hcongr_k]
    refine ⟨hparseval.1, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    have hnorm_eq : ‖f0‖ = ‖(f : SobolevFreqSpace K (-0))‖ := norm_sobolevFreqSpaceOfEq neg_zero _
    rw [← hnorm_eq]
    exact hparseval.2.le
  have hker : IsNonhomogWaveletBiframeKernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde (𝒪[K] : Set K) := by
    refine ⟨fun l ↦ Fin.elim0 l, ?_, fun r hr ↦ ?_⟩
    · refine (hψ₀_ae.and hψtilde₀_ae).mono fun ω ⟨hω, hωt⟩ hω_int ↦ ?_
      have hE₁_mem : ω ∈ E₁ := Or.inl hω_int
      rw [hω, hωt, Set.indicator_of_mem hE₁_mem]
      simp only [star_one, mul_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    · filter_upwards with ω ⟨hω_int, hω_shift⟩
      have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
        have hdiff : (ω + cosetRep p c ζ π r) - ω ∈ 𝒪[K] := sub_mem hω_shift hω_int
        simpa using hdiff
      have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
      omega
  exact nonhomogWaveletBiframe_of_kernel hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde
    Valuation.isOpen_integer.measurableSet hbess hbess_tilde hker

omit [CharP K p] in
lemma biframeKernelExpr_fin_zero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    (Ψ : Fin 0 → SobolevFreqSpace K s) (Ψtilde : Fin 0 → SobolevFreqSpace K (-s))
    (r : ℕ) (ω : K) :
    biframeKernelExpr hζ hπ ψ₀ ψtilde₀ Ψ Ψtilde r ω =
      (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) := by
  unfold biframeKernelExpr
  split_ifs <;> simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

omit [CharP K p] in
/-- For $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))}$
($L = 0$), the $k = 1$ kernel equals $1$ a.e. on $\Omega = \mathcal{O}_K$. -/
lemma shiftOneUnion_kernel_one_ae_eq_one {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ∀ᵐ ω ∂(localAddHaar K), ω ∈ (𝒪[K] : Set K) →
      biframeKernelExpr hζ hπ (shiftOneUnionIndicatorSobolevZero hζ hπ)
        (shiftOneUnionIndicatorSobolevNegZero hζ hπ)
        (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0)) 1 ω = 1 := by
  let E₁ : Set K := (𝒪[K] : Set K) ∪ ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' (𝒪[K] : Set K))
  have hψ₀_ae := shiftOneUnionIndicatorSobolevZero_coeFn hζ hπ
  have hψtilde₀_ae := shiftOneUnionIndicatorSobolevNegZero_coeFn hζ hπ
  have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π 1) :=
    (Homeomorph.addRight (cosetRep p c ζ π 1)).measurableEmbedding
  have hmap : Measure.map (fun ω : K ↦ ω + cosetRep p c ζ π 1) (localAddHaar K) =
      localAddHaar K := map_add_right_eq_self (localAddHaar K) (cosetRep p c ζ π 1)
  have hψtilde₀_shift_ae :
      ∀ᵐ ω ∂(localAddHaar K),
        (shiftOneUnionIndicatorSobolevNegZero hζ hπ : K → ℂ) (ω + cosetRep p c ζ π 1) =
          E₁.indicator (fun _ : K ↦ (1 : ℂ)) (ω + cosetRep p c ζ π 1) :=
    (hemb.ae_map_iff (p := fun y ↦
      (shiftOneUnionIndicatorSobolevNegZero hζ hπ : K → ℂ) y =
        E₁.indicator (fun _ : K ↦ (1 : ℂ)) y)).mp (hmap.symm ▸ hψtilde₀_ae)
  refine (hψ₀_ae.and hψtilde₀_shift_ae).mono fun ω ⟨hω, hω_shift⟩ hω_int ↦ ?_
  have hE₁_0 : ω ∈ E₁ := Or.inl hω_int
  have hE₁_1 : ω + cosetRep p c ζ π 1 ∈ E₁ := Or.inr ⟨ω, hω_int, rfl⟩
  rw [biframeKernelExpr_fin_zero, hω, hω_shift, Set.indicator_of_mem hE₁_0,
    Set.indicator_of_mem hE₁_1]
  simp only [star_one, mul_one]

/-- **Counterexample to necessity off $\Omega \cap (\Omega - u(k))$**: in Theorem 3.3 (`t 3.1`,
eq. `3.12`, `main.tex` line 355), the kernel vanishing for $k \ge 1$
is stated a.e. on $\Omega$. Over any local field $K$ of prime characteristic $p > 0$, taking
$\Omega = \mathcal{O}_K$, $s = 0$, $L = 0$, and
$\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K \cup (\mathcal{O}_K + u(1))} \in H^0(K)$
produces a genuine nonhomogeneous wavelet bi-frame on $(FH^0(\mathcal{O}_K), FH^0(\mathcal{O}_K))$
for which the $k = 1$ kernel equals $1 \neq 0$ at every point $\omega \in \Omega = \mathcal{O}_K$
(a set of Haar measure $1$). -/
theorem counterexample_theorem_3_1_necessity_off_shifted_support {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBiframe hζ hπ 0 (shiftOneUnionIndicatorSobolevZero hζ hπ)
        (shiftOneUnionIndicatorSobolevNegZero hζ hπ)
        (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0))
        (𝒪[K] : Set K) 1 1 ∧
      ∀ᵐ ω ∂(localAddHaar K), ω ∈ (𝒪[K] : Set K) →
        biframeKernelExpr hζ hπ (shiftOneUnionIndicatorSobolevZero hζ hπ)
          (shiftOneUnionIndicatorSobolevNegZero hζ hπ)
          (emptyFineGenerators (K := K) 0) (emptyFineGenerators (K := K) (-0)) 1 ω = 1 :=
  ⟨shiftOneUnion_isNonhomogWaveletBiframe hζ hπ, shiftOneUnion_kernel_one_ae_eq_one hζ hπ⟩

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Inclusion $B_K(m) \subseteq \mathcal{O}_K$ for $m \in \mathbb{N}$. -/
lemma valuationBall_nat_subset_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m : ℕ) :
    valuationBall K (m : ℤ) ⊆ (𝒪[K] : Set K) := by
  intro y hy
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m : ℤ),
    Set.mem_smul_set] at hy
  rcases hy with ⟨z, hz, rfl⟩
  rw [smul_eq_mul]
  refine mul_mem ?_ hz
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
  have hval : ((π ^ (m : ℤ) : Kˣ) : K) = (ϖ : K) ^ m := by simp [zpow_natCast, hϖ_eq]
  rw [hval, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
  have hq_pos : 1 ≤ p ^ c := Nat.one_le_pow c p (Fact.out : p.Prime).pos
  have hq1 : (1 : ℚ≥0) ≤ ((p ^ c : ℕ) : ℚ≥0) := by exact_mod_cast hq_pos
  rw [inv_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)

omit [CharP K p] in
/-- Volume of the valuation ball $B_K(m) = \mathfrak{p}^m \mathcal{O}_K$ for $m \in \mathbb{N}$. -/
lemma localAddHaar_valuationBall_nat {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m : ℕ) :
    localAddHaar K (valuationBall K (m : ℤ)) = ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ m) := by
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (m : ℤ),
    addHaar_smul_of_isNonarchimedeanLocalField (localAddHaar K) (π ^ (m : ℤ) : Kˣ),
    localAddHaar_integer, mul_one]
  have hval_nn :
      (normalizedAbsoluteValue K ((π ^ (m : ℤ) : Kˣ) : K) : ℝ≥0) =
        ⟨((p ^ c : ℝ)⁻¹) ^ m, by positivity⟩ := by
    ext
    have hval : ((π ^ (m : ℤ) : Kˣ) : K) = (ϖ : K) ^ m := by simp [zpow_natCast, hϖ_eq]
    change ((normalizedAbsoluteValue K ((π ^ (m : ℤ) : Kˣ) : K) : ℚ≥0) : ℝ) = ((p ^ c : ℝ)⁻¹) ^ m
    rw [hval, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hζ.1]
    push_cast; ring
  change ((normalizedAbsoluteValue K ((π ^ (m : ℤ) : Kˣ) : K) : ℝ≥0) : ℝ≥0∞) =
    ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ m)
  rw [hval_nn, ENNReal.ofReal]
  congr 1
  exact (Real.toNNReal_of_nonneg (by positivity)).symm

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma measurableSet_valuationBall_one [MeasurableSpace K] [BorelSpace K]
    {π : Kˣ} (hπ : IsUniformizer K π) :
    MeasurableSet (valuationBall K 1) := by
  rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1]
  exact (Valuation.isOpen_integer.smul₀ (π ^ (1 : ℤ)).ne_zero).measurableSet

omit [CharP K p] in
/-- Dual-space view $\tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K} \in H^{-0}(K)$. -/
def integerIndicatorSobolevNegZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K (-0) :=
  sobolevFreqSpaceOfEq neg_zero.symm (integerIndicatorSobolevZero hζ hπ)

omit [CharP K p] in
lemma integerIndicatorSobolevNegZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (integerIndicatorSobolevNegZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      (𝒪[K] : Set K).indicator (fun _ : K ↦ (1 : ℂ)) := by
  simpa [integerIndicatorSobolevNegZero] using integerIndicatorSobolevZero_coeFn hζ hπ

omit [CharP K p] in
/-- The fine primal generator $\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K} \in H^0(K)$. -/
def ballOneIndicatorSobolevZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K 0 :=
  (memLp_indicator_reducingSubspace hζ hπ (s := 0) (measurableSet_valuationBall_one hπ) 0
    (fun _ hy ↦ integer_subset_valuationBall_zero hζ hπ
      (valuationBall_nat_subset_integer hζ hπ 1 hy))).toLp
    ((valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)))

omit [CharP K p] in
lemma ballOneIndicatorSobolevZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp _)

omit [CharP K p] in
/-- The shifted fine dual generator
$\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)} \in H^{-0}(K)$. -/
def ballOneShiftOneIndicatorSobolevNegZero {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    SobolevFreqSpace K (-0) :=
  sobolevFreqSpaceOfEq neg_zero.symm
    ((memLp_indicator_reducingSubspace hζ hπ (s := 0)
      ((Homeomorph.addRight (cosetRep p c ζ π 1)).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_valuationBall_one hπ))
      1
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact integer_union_shift_one_subset_ball hζ hπ
          (Or.inr ⟨y, valuationBall_nat_subset_integer hζ hπ 1 hy, rfl⟩))).toLp
      (((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1).indicator
        (fun _ : K ↦ (1 : ℂ))))

omit [CharP K p] in
lemma ballOneShiftOneIndicatorSobolevNegZero_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ) =ᵐ[localAddHaar K]
      ((fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1).indicator
        (fun _ : K ↦ (1 : ℂ)) := by
  simpa [ballOneShiftOneIndicatorSobolevNegZero] using
    (haar_absolutelyContinuous_sobolevFreqMeasure 0).ae_eq (MemLp.coeFn_toLp _)

/-- Singleton fine primal generator family $\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$. -/
def singletonBallOneGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K 0 :=
  fun _ ↦ ballOneIndicatorSobolevZero hζ hπ

/-- Singleton shifted fine dual generator family
$\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)}$. -/
def singletonBallOneShiftOneGenerators {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Fin 1 → SobolevFreqSpace K (-0) :=
  fun _ ↦ ballOneShiftOneIndicatorSobolevNegZero hζ hπ

omit [CharP K p] in
lemma quasiMeasurePreserving_mulLeft_units_zpow_neg {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (j : ℕ) :
    MeasureTheory.QuasiMeasurePreserving
      (fun ω : K ↦ ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)
      (localAddHaar K) (localAddHaar K) := by
  refine ⟨(measurable_const_mul (((π ^ (-(j : ℤ)) : Kˣ) : K))).aemeasurable, ?_⟩
  rw [map_mulLeft_units_zpow_haar hζ hπ j]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
lemma cosetRep_one_eq_inv_uniformizer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π) :
    cosetRep p c ζ π 1 = ((π⁻¹ : Kˣ) : K) := by
  have hq_gt : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hstep := cosetRep_step p c hc ζ π 1
  rw [Nat.mod_eq_of_lt hq_gt, Nat.div_eq_of_lt hq_gt, cosetRep_zero, zero_mul, add_zero] at hstep
  have hdb1 : digitBlock p c ζ π 1 = ((π⁻¹ : Kˣ) : K) := by
    rw [digitBlock_def, Finset.sum_eq_single ⟨0, hc⟩]
    · simp [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, hζ.2.2.1]
    · intro i _ hi
      have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
      have h1_lt_pi : 1 < p ^ (i : ℕ) := Nat.one_lt_pow hi_pos.ne' (Fact.out : p.Prime).one_lt
      simp [Nat.div_eq_of_lt h1_lt_pi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hstep, hdb1]

private lemma memLp_fineAtomFnContractive {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) :
    MemLp (fun ω : K ↦
      ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)))
      2 (sobolevFreqMeasure K s) := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hcard : Nat.card 𝓀[K] = p ^ c := hζ.1
  rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ_irr, hϖ_eq⟩
  have hw_bound : ∀ ω : K,
      sobolevWeight K s ω ≤
        max 1 (((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s)) *
          sobolevWeight K s ((u_neg : K) * ω) := by
    intro ω
    have hu_val : (u_neg : K) = ((ϖ : K) ^ j)⁻¹ := by
      simp [u_neg, zpow_neg, zpow_natCast, hϖ_eq]
    have habs_u : (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) =
        (p ^ c : ℝ) ^ j * (normalizedAbsoluteValue K ω : ℝ) := by
      rw [map_mul, hu_val, map_inv₀, map_pow, normalizedAbsoluteValue_irreducible hϖ_irr, hcard]
      push_cast; simp
    have hq_ge1 : (1 : ℝ) ≤ (p ^ c : ℝ) := by
      exact_mod_cast (Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt).le
    have hqj_ge1 : (1 : ℝ) ≤ (p ^ c : ℝ) ^ j := one_le_pow₀ hq_ge1
    have hqj2_ge1 : (1 : ℝ) ≤ ((p ^ c : ℝ) ^ j) ^ 2 := one_le_pow₀ hqj_ge1
    have hbase_le : 1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2 ≤
        1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2 := by
      rw [habs_u, mul_pow]
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
    have hbase_ge : 1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2 ≤
        ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) * (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) := by
      rw [habs_u, mul_pow]
      have hpow_eq : ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) = ((p ^ c : ℝ) ^ j) ^ 2 := by
        rw [← Real.rpow_natCast ((p ^ c : ℝ) ^ j) 2, ← Real.rpow_natCast (p ^ c : ℝ) j,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hpow_eq]
      nlinarith [sq_nonneg (normalizedAbsoluteValue K ω : ℝ)]
    rw [sobolevWeight_def, sobolevWeight_def]
    by_cases hs : 0 ≤ s
    · exact (Real.rpow_le_rpow (by positivity) hbase_le hs).trans
        (le_mul_of_one_le_left (Real.rpow_pos_of_pos (by positivity) s).le (le_max_left _ _))
    · push Not at hs
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_ge hs.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
      have hpos_pow : 0 < ((p ^ c : ℝ) ^ (2 : ℝ)) ^ ((j : ℝ) * s) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hmul_inv : ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s) *
          ((p ^ c : ℝ) ^ (2 : ℝ)) ^ ((j : ℝ) * s) = 1 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h2 : (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) ^ s ≤
          ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s) *
            (1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2) ^ s := by
        calc (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) ^ s
          _ = ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s) *
                (((p ^ c : ℝ) ^ (2 : ℝ)) ^ ((j : ℝ) * s) *
                  (1 + (normalizedAbsoluteValue K ω : ℝ) ^ 2) ^ s) := by
              rw [← mul_assoc, hmul_inv, one_mul]
          _ ≤ ((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s) *
                (1 + (normalizedAbsoluteValue K ((u_neg : K) * ω) : ℝ) ^ 2) ^ s :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_pos_of_pos (by positivity) s).le)
  let scale : ℂ := ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ)
  let C : ℝ := max 1 (((p ^ c : ℝ) ^ (2 : ℝ)) ^ (-(j : ℝ) * s))
  have hψ_int : Integrable (fun ω ↦ ‖(ψₗ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω)
      (localAddHaar K) :=
    integrable_sq_mul_sobolevWeight ψₗ
  have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
  have hcomp_int : Integrable
      (fun ω ↦ ‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 * sobolevWeight K s ((u_neg : K) * ω))
      (localAddHaar K) := by
    change Integrable ((fun ω ↦ ‖(ψₗ : K → ℂ) ω‖ ^ 2 * sobolevWeight K s ω) ∘
      (fun ω : K ↦ (u_neg : K) * ω)) (localAddHaar K)
    rw [← hemb.integrable_map_iff, map_mulLeft_units_zpow_haar hζ hπ j]
    exact hψ_int.smul_measure ENNReal.coe_ne_top
  have haesm_fn : AEStronglyMeasurable (fun ω : K ↦
      scale * (ψₗ : K → ℂ) ((u_neg : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)))
      (sobolevFreqMeasure K s) := by
    have hψ_ae_haar : AEStronglyMeasurable (ψₗ : K → ℂ) (localAddHaar K) :=
      (Lp.aestronglyMeasurable ψₗ).mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)
    have hcomp_ae : AEStronglyMeasurable (fun ω : K ↦ (ψₗ : K → ℂ) ((u_neg : K) * ω))
        (localAddHaar K) := by
      have h1 : AEStronglyMeasurable (ψₗ : K → ℂ)
          (Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K)) := by
        rw [map_mulLeft_units_zpow_haar hζ hπ j]
        exact hψ_ae_haar.smul_measure _
      exact h1.comp_measurable hemb.measurable
    have hchar_cont : Continuous (fun ω : K ↦
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω))) := by
      simp_rw [charPairing_apply]
      exact continuous_star.comp (hchar.1.comp (continuous_const.mul
        (continuous_const.mul continuous_id)))
    have hae_haar : AEStronglyMeasurable (fun ω : K ↦
        scale * (ψₗ : K → ℂ) ((u_neg : K) * ω) *
          star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω)))
        (localAddHaar K) :=
      (aestronglyMeasurable_const.mul hcomp_ae).mul hchar_cont.aestronglyMeasurable
    exact hae_haar.mono_ac (sobolevFreqMeasure_absolutelyContinuous_haar s)
  refine (memLp_sobolevFreqSpace_iff_integrable_sq_mul_weight haesm_fn).mpr ?_
  refine (hcomp_int.const_mul (‖scale‖ ^ 2 * C)).mono'
    (((haesm_fn.mono_ac (haar_absolutelyContinuous_sobolevFreqMeasure s)).norm.pow 2).mul
      (sobolevWeight_measurable (K := K) s).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm_fn :
      ‖scale * (ψₗ : K → ℂ) ((u_neg : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) ((u_neg : K) * ω))‖ =
      ‖scale‖ * ‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ := by
    rw [norm_mul, norm_mul, norm_star, charPairing_apply, hchar.2.1, mul_one]
  have hnonneg :
      0 ≤ ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 * sobolevWeight K s ω :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sobolevWeight_pos s ω).le
  rw [hnorm_fn, mul_pow, Real.norm_of_nonneg hnonneg]
  calc ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 * sobolevWeight K s ω
    _ ≤ ‖scale‖ ^ 2 * ‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 *
          (C * sobolevWeight K s ((u_neg : K) * ω)) := by
        gcongr; exact hw_bound ω
    _ = ‖scale‖ ^ 2 * C *
          (‖(ψₗ : K → ℂ) ((u_neg : K) * ω)‖ ^ 2 * sobolevWeight K s ((u_neg : K) * ω)) := by
        ring

/-- Frequency-domain fine wavelet atom under the literal contractive frequency dilation
$\mathfrak{p}^{-j}\omega$ written in `main.tex` eqs. `(3.1)`, `(3.5)`, and `(3.12)`:
$\widehat{\psi_{\ell,j,k}^{s,\mathrm{ctr}}}(\omega) =
q^{j(1/2 - s)}\widehat{\psi_\ell}(\mathfrak{p}^{-j}\omega)
\overline{\chi_{u(k)}(\mathfrak{p}^{-j}\omega)}$. -/
def nonhomogFineAtomFreqContractive {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) : SobolevFreqSpace K s :=
  (memLp_fineAtomFnContractive hζ hπ s ψₗ j k).toLp _

lemma nonhomogFineAtomFreqContractive_coeFn {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (j k : ℕ) :
    (nonhomogFineAtomFreqContractive hζ hπ s ψₗ j k : K → ℂ) =ᵐ[localAddHaar K]
      fun ω ↦ ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) :=
  (haar_absolutelyContinuous_sobolevFreqMeasure s).ae_eq
    (MemLp.coeFn_toLp (memLp_fineAtomFnContractive hζ hπ s ψₗ j k))

lemma sobolevDualityPairing_nonhomogFineAtomFreqContractive_right {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (f : SobolevFreqSpace K s) (ψtildeₗ : SobolevFreqSpace K (-s)) (j k : ℕ) :
    sobolevDualityPairing f (nonhomogFineAtomFreqContractive hζ hπ (-s) ψtildeₗ j k) =
      ∫ ω, (f : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 + s))) : ℝ) : ℂ) *
        star ((ψtildeₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)
        ∂(localAddHaar K) := by
  rw [sobolevDualityPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogFineAtomFreqContractive_coeFn hζ hπ (-s) ψtildeₗ j k] with ω hω
  rw [hω, star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  have hneg : (j : ℝ) * ((1 : ℝ) / 2 - -s) = (j : ℝ) * ((1 : ℝ) / 2 + s) := by ring
  rw [hneg]; ring

lemma sobolevDualityPairing_nonhomogFineAtomFreqContractive_left {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (s : ℝ) (ψₗ : SobolevFreqSpace K s) (g : SobolevFreqSpace K (-s)) (j k : ℕ) :
    sobolevDualityPairing (nonhomogFineAtomFreqContractive hζ hπ s ψₗ j k) g =
      ∫ ω, ((((p ^ c : ℝ) ^ ((j : ℝ) * ((1 : ℝ) / 2 - s))) : ℝ) : ℂ) *
        (ψₗ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π k) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) *
        star ((g : K → ℂ) ω) ∂(localAddHaar K) := by
  rw [sobolevDualityPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [nonhomogFineAtomFreqContractive_coeFn hζ hπ s ψₗ j k] with ω hω
  rw [hω]

/-- Frequency-domain kernel condition under the literal contractive frequency dilation
$\mathfrak{p}^{-j}\omega$ written in `main.tex` eq. `(3.12)`. -/
@[expose] def IsNonhomogWaveletBiframeKernelContractive {hc : 0 < c} {ζ : Fin c → K}
    (_hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (_hπ : IsUniformizer K π)
    {s : ℝ} (ψ₀ : SobolevFreqSpace K s) (ψtilde₀ : SobolevFreqSpace K (-s))
    {L : ℕ} (Ψ : Fin L → SobolevFreqSpace K s) (Ψtilde : Fin L → SobolevFreqSpace K (-s))
    (Ω : Set K) : Prop :=
  (∀ l : Fin L, ∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
    Summable (fun j : ℕ ↦
      (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)))) ∧
  (∀ᵐ ω ∂(localAddHaar K), ω ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) ω) +
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω))) = 1) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂(localAddHaar K),
    ω ∈ Ω ∧ ω + cosetRep p c ζ π r ∈ Ω →
    (ψ₀ : K → ℂ) ω * star ((ψtilde₀ : K → ℂ) (ω + cosetRep p c ζ π r)) +
      (∑ l : Fin L, ∑' j : ℕ,
        (Ψ l : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((Ψtilde l : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * (ω + cosetRep p c ζ π r)))) = 0)

omit [CharP K p] in
private lemma ae_eq_mul_units_zpow_pos {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {f g : K → ℂ} (hfg : f =ᵐ[localAddHaar K] g) (j : ℕ) :
    ∀ᵐ ω ∂(localAddHaar K),
      f (((π ^ (j : ℤ) : Kˣ) : K) * ω) = g (((π ^ (j : ℤ) : Kˣ) : K) * ω) := by
  let u_pos : Kˣ := π ^ (j : ℤ)
  have hemb : MeasurableEmbedding (fun ω : K ↦ (u_pos : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_pos : K) (Units.ne_zero u_pos)).measurableEmbedding
  have hac : Measure.map (fun ω : K ↦ (u_pos : K) * ω) (localAddHaar K) ≪ localAddHaar K := by
    rw [map_mulLeft_units_zpow_pos_haar hζ hπ j]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact (hemb.ae_map_iff (p := fun y ↦ f y = g y)).mp (hac hfg)

omit [CharP K p] in
private lemma ae_eq_mul_units_zpow_neg {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {f g : K → ℂ} (hfg : f =ᵐ[localAddHaar K] g) (j : ℕ) :
    ∀ᵐ ω ∂(localAddHaar K),
      f (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) = g (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) := by
  let u_neg : Kˣ := π ^ (-(j : ℤ))
  have hemb : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
    (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
  have hac : Measure.map (fun ω : K ↦ (u_neg : K) * ω) (localAddHaar K) ≪ localAddHaar K := by
    rw [map_mulLeft_units_zpow_haar hζ hπ j]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact (hemb.ae_map_iff (p := fun y ↦ f y = g y)).mp (hac hfg)

/-- The configuration $\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K}$,
$\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$,
$\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)}$ satisfies the expansive
frequency-domain kernel identity `(3.12)` on $\Omega = \mathcal{O}_K$. -/
lemma ballOne_off_residue_biframeKernel {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBiframeKernel hζ hπ (integerIndicatorSobolevZero hζ hπ)
      (integerIndicatorSobolevNegZero hζ hπ)
      (singletonBallOneGenerators hζ hπ) (singletonBallOneShiftOneGenerators hζ hπ)
      (𝒪[K] : Set K) := by
  let S₁ : Set K := (fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1
  have hball1_sub_O : valuationBall K 1 ⊆ (𝒪[K] : Set K) :=
    valuationBall_nat_subset_integer hζ hπ 1
  have hψ₀_ae := integerIndicatorSobolevZero_coeFn hζ hπ
  have hψ₀_neg_ae := integerIndicatorSobolevNegZero_coeFn hζ hπ
  have hψtilde_neg_ae := ballOneShiftOneIndicatorSobolevNegZero_coeFn hζ hπ
  have hdisj : Disjoint (𝒪[K] : Set K) S₁ := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hyO := hball1_sub_O hy
    have hu1 : cosetRep p c ζ π 1 ∈ 𝒪[K] := by
      have hdiff : (y + cosetRep p c ζ π 1) - y ∈ 𝒪[K] := sub_mem hx hyO
      simpa using hdiff
    exact absurd ((cosetRep_mem_integer_iff hζ hπ 1).mp hu1) one_ne_zero
  have hall_scale : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (ballOneIndicatorSobolevZero hζ hπ : K → ℂ)
        (((π ^ (j : ℤ) : Kˣ) : K) * ω) =
      (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
        (((π ^ (j : ℤ) : Kˣ) : K) * ω) :=
    ae_all_iff.mpr fun j ↦
      ae_eq_mul_units_zpow_pos hζ hπ (ballOneIndicatorSobolevZero_coeFn hζ hπ) j
  have hall_scale_tilde : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
        (((π ^ (j : ℤ) : Kˣ) : K) * ω) =
      S₁.indicator (fun _ : K ↦ (1 : ℂ)) (((π ^ (j : ℤ) : Kˣ) : K) * ω) :=
    ae_all_iff.mpr fun j ↦ ae_eq_mul_units_zpow_pos hζ hπ hψtilde_neg_ae j
  have hterm_zero : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (singletonBallOneGenerators hζ hπ 0 : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
          (((π ^ (j : ℤ) : Kˣ) : K) * ω)) = 0 := by
    refine (hall_scale.and hall_scale_tilde).mono fun ω ⟨hω_p, hω_t⟩ j ↦ ?_
    change (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
        star ((ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
          (((π ^ (j : ℤ) : Kˣ) : K) * ω)) = 0
    rw [hω_p j, hω_t j]
    by_cases hmem_S₁ : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∈ S₁
    · have hnot_O : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∉ (𝒪[K] : Set K) :=
        Set.disjoint_right.mp hdisj hmem_S₁
      have hnot_B1 : ((π ^ (j : ℤ) : Kˣ) : K) * ω ∉ valuationBall K 1 :=
        fun hmem ↦ hnot_O (hball1_sub_O hmem)
      rw [Set.indicator_of_notMem hnot_B1, zero_mul]
    · rw [Set.indicator_of_notMem hmem_S₁, star_zero, mul_zero]
  refine ⟨fun l ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · fin_cases l
    refine hterm_zero.mono fun ω hω _ ↦ ?_
    exact summable_zero.congr fun j ↦ (hω j).symm
  · refine (hψ₀_ae.and (hψ₀_neg_ae.and hterm_zero)).mono fun ω ⟨hω, hω_neg, hzero⟩ hω_int ↦ ?_
    rw [hω, hω_neg, Set.indicator_of_mem hω_int, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hts : (∑' j : ℕ,
        (singletonBallOneGenerators hζ hπ 0 : K → ℂ) (((π ^ (j : ℤ) : Kˣ) : K) * ω) *
          star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
            (((π ^ (j : ℤ) : Kˣ) : K) * ω))) = 0 := by
      simp_rw [hzero, tsum_zero]
    rw [hts]
    simp only [star_one, mul_one, add_zero]
  · filter_upwards with ω ⟨hω_int, hω_shift⟩
    have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
      have hdiff : (ω + cosetRep p c ζ π r) - ω ∈ 𝒪[K] := sub_mem hω_shift hω_int
      simpa using hdiff
    have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
    omega

/-- The same configuration also satisfies the literal contractive frequency-domain kernel
identity on $\Omega = \mathcal{O}_K$. -/
lemma ballOne_off_residue_biframeKernelContractive {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBiframeKernelContractive hζ hπ (integerIndicatorSobolevZero hζ hπ)
      (integerIndicatorSobolevNegZero hζ hπ)
      (singletonBallOneGenerators hζ hπ) (singletonBallOneShiftOneGenerators hζ hπ)
      (𝒪[K] : Set K) := by
  let S₁ : Set K := (fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1
  have hball1_sub_O : valuationBall K 1 ⊆ (𝒪[K] : Set K) :=
    valuationBall_nat_subset_integer hζ hπ 1
  have hψ₀_ae := integerIndicatorSobolevZero_coeFn hζ hπ
  have hψ₀_neg_ae := integerIndicatorSobolevNegZero_coeFn hζ hπ
  have hψtilde_neg_ae := ballOneShiftOneIndicatorSobolevNegZero_coeFn hζ hπ
  have hdisj : Disjoint (𝒪[K] : Set K) S₁ := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hyO := hball1_sub_O hy
    have hu1 : cosetRep p c ζ π 1 ∈ 𝒪[K] := by
      have hdiff : (y + cosetRep p c ζ π 1) - y ∈ 𝒪[K] := sub_mem hx hyO
      simpa using hdiff
    exact absurd ((cosetRep_mem_integer_iff hζ hπ 1).mp hu1) one_ne_zero
  have hall_scale : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (ballOneIndicatorSobolevZero hζ hπ : K → ℂ)
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) =
      (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ))
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) :=
    ae_all_iff.mpr fun j ↦
      ae_eq_mul_units_zpow_neg hζ hπ (ballOneIndicatorSobolevZero_coeFn hζ hπ) j
  have hall_scale_tilde : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
        (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) =
      S₁.indicator (fun _ : K ↦ (1 : ℂ)) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) :=
    ae_all_iff.mpr fun j ↦ ae_eq_mul_units_zpow_neg hζ hπ hψtilde_neg_ae j
  have hterm_zero : ∀ᵐ ω ∂(localAddHaar K), ∀ j : ℕ,
      (singletonBallOneGenerators hζ hπ 0 : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) = 0 := by
    refine (hall_scale.and hall_scale_tilde).mono fun ω ⟨hω_p, hω_t⟩ j ↦ ?_
    change (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
        star ((ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
          (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω)) = 0
    rw [hω_p j, hω_t j]
    by_cases hmem_S₁ : ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∈ S₁
    · have hnot_O : ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∉ (𝒪[K] : Set K) :=
        Set.disjoint_right.mp hdisj hmem_S₁
      have hnot_B1 : ((π ^ (-(j : ℤ)) : Kˣ) : K) * ω ∉ valuationBall K 1 :=
        fun hmem ↦ hnot_O (hball1_sub_O hmem)
      rw [Set.indicator_of_notMem hnot_B1, zero_mul]
    · rw [Set.indicator_of_notMem hmem_S₁, star_zero, mul_zero]
  refine ⟨fun l ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · fin_cases l
    refine hterm_zero.mono fun ω hω _ ↦ ?_
    exact summable_zero.congr fun j ↦ (hω j).symm
  · refine (hψ₀_ae.and (hψ₀_neg_ae.and hterm_zero)).mono fun ω ⟨hω, hω_neg, hzero⟩ hω_int ↦ ?_
    rw [hω, hω_neg, Set.indicator_of_mem hω_int, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hts : (∑' j : ℕ,
        (singletonBallOneGenerators hζ hπ 0 : K → ℂ) (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω) *
          star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
            (((π ^ (-(j : ℤ)) : Kˣ) : K) * ω))) = 0 := by
      simp_rw [hzero, tsum_zero]
    rw [hts]
    simp only [star_one, mul_one, add_zero]
  · filter_upwards with ω ⟨hω_int, hω_shift⟩
    have hur_int : cosetRep p c ζ π r ∈ 𝒪[K] := by
      have hdiff : (ω + cosetRep p c ζ π r) - ω ∈ 𝒪[K] := sub_mem hω_shift hω_int
      simpa using hdiff
    have hr0 := (cosetRep_mem_integer_iff hζ hπ r).mp hur_int
    omega

omit [CharP K p] in
/-- The pair $\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$,
$\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)}$ violates
`OffResidueCrossTermsVanish` at $j = 1, r = 0, s = 1$. -/
lemma ballOne_off_residue_not_crossTermsVanish {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ¬ OffResidueCrossTermsVanish hζ hπ
        (fun l ↦ (singletonBallOneGenerators hζ hπ l : K → ℂ))
        (fun l ↦ (singletonBallOneShiftOneGenerators hζ hπ l : K → ℂ)) := by
  intro hoff
  have hq_gt : 1 < (p ^ c) ^ 1 := by
    simpa using Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hae := hoff 0 1 le_rfl 0 1 le_rfl hq_gt
  let S₁ : Set K := (fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1
  let u_neg : Kˣ := π ^ (-((1 : ℕ) : ℤ))
  have hae1 : ∀ᵐ ω ∂(localAddHaar K),
      (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) ((u_neg : K) * ω) =
        (valuationBall K 1).indicator (fun _ : K ↦ (1 : ℂ)) ((u_neg : K) * ω) :=
    ae_eq_mul_units_zpow_neg hζ hπ (ballOneIndicatorSobolevZero_coeFn hζ hπ) 1
  have hae2 : ∀ᵐ ω ∂(localAddHaar K),
      (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
          ((u_neg : K) * ω + cosetRep p c ζ π 1) =
        S₁.indicator (fun _ : K ↦ (1 : ℂ)) ((u_neg : K) * ω + cosetRep p c ζ π 1) := by
    let φ : K → K := fun ω ↦ (u_neg : K) * ω + cosetRep p c ζ π 1
    have hφ_eq : φ = (fun y : K ↦ y + cosetRep p c ζ π 1) ∘ (fun ω : K ↦ (u_neg : K) * ω) := rfl
    have hemb1 : MeasurableEmbedding (fun ω : K ↦ (u_neg : K) * ω) :=
      (Homeomorph.mulLeft₀ (u_neg : K) (Units.ne_zero u_neg)).measurableEmbedding
    have hemb2 : MeasurableEmbedding (fun y : K ↦ y + cosetRep p c ζ π 1) :=
      (Homeomorph.addRight _).measurableEmbedding
    have hemb : MeasurableEmbedding φ := hφ_eq ▸ hemb2.comp hemb1
    have hac : Measure.map φ (localAddHaar K) ≪ localAddHaar K := by
      rw [hφ_eq, ← Measure.map_map hemb2.measurable hemb1.measurable,
        map_mulLeft_units_zpow_haar hζ hπ 1, Measure.map_smul, localAddHaar_def,
        (MeasureTheory.measurePreserving_add_right _ _).map_eq, ← localAddHaar_def]
      · exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
      · exact hemb2.measurable.aemeasurable
    exact (hemb.ae_map_iff (p := fun y ↦
      (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ) y =
        S₁.indicator (fun _ : K ↦ (1 : ℂ)) y)).mp
      (hac (ballOneShiftOneIndicatorSobolevNegZero_coeFn hζ hπ))
  have hvol_pos : 0 < localAddHaar K (valuationBall K ((2 : ℕ) : ℤ)) := by
    rw [localAddHaar_valuationBall_nat hζ hπ 2]
    have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hscaled_mem : ∀ {ω : K}, ω ∈ valuationBall K ((2 : ℕ) : ℤ) →
      (u_neg : K) * ω ∈ valuationBall K 1 := by
    intro ω hωB2
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) ((2 : ℕ) : ℤ),
      Set.mem_smul_set] at hωB2
    rcases hωB2 with ⟨z, hz, rfl⟩
    rw [smul_eq_mul]
    have hinv_pi1_mul : (u_neg : K) * ((π : Kˣ) : K) = 1 := by
      simp [u_neg]
    have hpi2_split :
        ((π ^ ((2 : ℕ) : ℤ) : Kˣ) : K) = ((π : Kˣ) : K) * ((π : Kˣ) : K) := by
      rw [← Units.val_mul]; congr 1; exact zpow_two π
    have hscaled : (u_neg : K) * (((π ^ ((2 : ℕ) : ℤ) : Kˣ) : K) * z) =
        ((π : Kˣ) : K) * z := by
      rw [hpi2_split, ← mul_assoc, ← mul_assoc, hinv_pi1_mul, one_mul]
    rw [hscaled, valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1, Set.mem_smul_set]
    exact ⟨z, hz, by rw [smul_eq_mul, zpow_one]⟩
  have hnull : ∀ᵐ ω ∂(localAddHaar K), ω ∉ valuationBall K ((2 : ℕ) : ℤ) := by
    refine (hae1.and (hae2.and hae)).mono fun ω ⟨h1, h2, h0⟩ hmem ↦ ?_
    have hmem_B1 := hscaled_mem hmem
    have hmem_S1 : (u_neg : K) * ω + cosetRep p c ζ π 1 ∈ S₁ :=
      ⟨(u_neg : K) * ω, hmem_B1, rfl⟩
    have h1' : (singletonBallOneGenerators hζ hπ 0 : K → ℂ) ((u_neg : K) * ω) = 1 := by
      change (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) ((u_neg : K) * ω) = 1
      rw [h1, Set.indicator_of_mem hmem_B1]
    have h2' : (singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
          ((u_neg : K) * (ω + cosetRep p c ζ π 0) + cosetRep p c ζ π 1) = 1 := by
      change (ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
        ((u_neg : K) * (ω + cosetRep p c ζ π 0) + cosetRep p c ζ π 1) = 1
      rw [cosetRep_zero, add_zero, h2, Set.indicator_of_mem hmem_S1]
    dsimp only at h0
    change (singletonBallOneGenerators hζ hπ 0 : K → ℂ) ((u_neg : K) * ω) *
        star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
          ((u_neg : K) * (ω + cosetRep p c ζ π 0) + cosetRep p c ζ π 1)) = 0 at h0
    rw [h1', h2', star_one, mul_one] at h0
    exact one_ne_zero h0
  rw [ae_iff] at hnull
  have hsub : valuationBall K ((2 : ℕ) : ℤ) ⊆ {ω | ¬ (ω ∉ valuationBall K ((2 : ℕ) : ℤ))} :=
    fun _ hω ↦ not_not.mpr hω
  exact hvol_pos.ne' (measure_mono_null hsub hnull)

/-- Dual off-residue contractive inner product $\langle \mathbf{1}_{\mathcal{O}_K},
\tilde{\psi}_{1,1,1}^{-0,\mathrm{ctr}}\rangle = (p^c)^{1/2} (p^c)^{-2}$. -/
lemma ballOne_off_residue_pairing_tilde_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    sobolevDualityPairing (integerIndicatorSobolevZero hζ hπ)
        (nonhomogFineAtomFreqContractive hζ hπ (-0)
          (singletonBallOneShiftOneGenerators hζ hπ 0) 1 1) =
      ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 2) := by
  let S₁ : Set K := (fun ω : K ↦ ω + cosetRep p c ζ π 1) '' valuationBall K 1
  have hu1_eq := cosetRep_one_eq_inv_uniformizer hζ hπ
  have hpi1_inv_mul : ((π : Kˣ) : K) * (((π ^ (-(1 : ℤ)) : Kˣ) : K)) = 1 := by
    rw [← Units.val_mul, zpow_neg, zpow_one, mul_inv_cancel, Units.val_one]
  have hinv_pi1_mul : (((π ^ (-(1 : ℤ)) : Kˣ) : K)) * ((π : Kˣ) : K) = 1 := by
    rw [mul_comm, hpi1_inv_mul]
  have hpi1_u1 : ((π : Kˣ) : K) * cosetRep p c ζ π 1 = 1 := by
    rw [hu1_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpi2_split : ((π ^ (2 : ℤ) : Kˣ) : K) = ((π : Kˣ) : K) * ((π : Kˣ) : K) := by
    rw [← Units.val_mul]; congr 1; exact zpow_two π
  have hball2_meas : MeasurableSet (valuationBall K (2 : ℤ)) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ)]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (2 : ℤ)).ne_zero).measurableSet
  have hball2_sub_O : valuationBall K (2 : ℤ) ⊆ (𝒪[K] : Set K) :=
    valuationBall_nat_subset_integer hζ hπ 2
  have hball2_vol : localAddHaar K (valuationBall K (2 : ℤ)) =
      ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ 2) := localAddHaar_valuationBall_nat hζ hπ 2
  let B2_shift : Set K := (fun x : K ↦ x + (1 : K)) '' valuationBall K (2 : ℤ)
  have hB2shift_meas : MeasurableSet B2_shift :=
    (Homeomorph.addRight (1 : K)).measurableEmbedding.measurableSet_image.mpr hball2_meas
  have hB2shift_vol : localAddHaar K B2_shift = ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ 2) := by
    have hpre : (fun x : K ↦ x + (1 : K)) ⁻¹' B2_shift = valuationBall K (2 : ℤ) := by
      ext x
      simp [B2_shift]
    have hmp := (measurePreserving_add_right (localAddHaar K) (1 : K)).measure_preimage
      hB2shift_meas.nullMeasurableSet
    rw [hpre, hball2_vol] at hmp
    exact hmp.symm
  rw [sobolevDualityPairing_nonhomogFineAtomFreqContractive_right]
  have hexp1 : ((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 + 0) = (1 : ℝ) / 2 := by norm_num
  have hcongr :
      (fun ω : K ↦ (integerIndicatorSobolevZero hζ hπ : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 + 0))) : ℝ) : ℂ) *
        star ((singletonBallOneShiftOneGenerators hζ hπ 0 : K → ℂ)
          (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π 1) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω)) =ᵐ[
          localAddHaar K]
      fun ω : K ↦ ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
        B2_shift.indicator (fun _ : K ↦ (1 : ℂ)) ω := by
    filter_upwards [integerIndicatorSobolevZero_coeFn hζ hπ,
      (quasiMeasurePreserving_mulLeft_units_zpow_neg hζ hπ 1).ae_eq_comp
        (ballOneShiftOneIndicatorSobolevNegZero_coeFn hζ hπ)] with ω hω0 hω_tilde
    dsimp only [Function.comp_apply] at hω_tilde
    change (integerIndicatorSobolevZero hζ hπ : K → ℂ) ω *
        ((((p ^ c : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 + 0))) : ℝ) : ℂ) *
        star ((ballOneShiftOneIndicatorSobolevNegZero hζ hπ : K → ℂ)
          (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω)) *
        charPairing hζ hπ (cosetRep p c ζ π 1) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω) =
      ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) * B2_shift.indicator (fun _ : K ↦ (1 : ℂ)) ω
    rw [hω0, hω_tilde, hexp1]
    simp only [Nat.cast_one]
    by_cases hωB : ω ∈ B2_shift
    · rcases hωB with ⟨y, hy, rfl⟩
      have hy1_O : y + 1 ∈ (𝒪[K] : Set K) := add_mem (hball2_sub_O hy) (one_mem 𝒪[K])
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
        Set.mem_smul_set] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [smul_eq_mul] at hy1_O ⊢
      have hscaled :
          ((π ^ (-(1 : ℤ)) : Kˣ) : K) * (((π ^ (2 : ℤ) : Kˣ) : K) * z + 1) =
            ((π : Kˣ) : K) * z + cosetRep p c ζ π 1 := by
        rw [mul_add, hpi2_split, ← mul_assoc, ← mul_assoc, hinv_pi1_mul, one_mul]
        congr 1
        calc ((π ^ (-(1 : ℤ)) : Kˣ) : K) * 1
          _ = ((π ^ (-(1 : ℤ)) : Kˣ) : K) * (((π : Kˣ) : K) * cosetRep p c ζ π 1) := by
                rw [hpi1_u1]
          _ = (((π ^ (-(1 : ℤ)) : Kˣ) : K) * ((π : Kˣ) : K)) * cosetRep p c ζ π 1 := by ring
          _ = cosetRep p c ζ π 1 := by rw [hinv_pi1_mul, one_mul]
      have hmem_S₁ :
          ((π ^ (-(1 : ℤ)) : Kˣ) : K) * (((π ^ (2 : ℤ) : Kˣ) : K) * z + 1) ∈ S₁ := by
        rw [hscaled]
        refine ⟨((π : Kˣ) : K) * z, ?_, rfl⟩
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
          Set.mem_smul_set]
        exact ⟨z, hz, by rw [smul_eq_mul, zpow_one]⟩
      have hmem_B : ((π ^ (2 : ℤ) : Kˣ) : K) * z + 1 ∈ B2_shift := by
        refine ⟨((π ^ (2 : ℤ) : Kˣ) : K) * z, ?_, rfl⟩
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
          Set.mem_smul_set]
        exact ⟨z, hz, smul_eq_mul _ _⟩
      rw [Set.indicator_of_mem hy1_O, Set.indicator_of_mem hmem_S₁, Set.indicator_of_mem hmem_B,
        hscaled]
      simp only [star_one, one_mul, mul_one]
      have hchar_z :
          charPairing hζ hπ (cosetRep p c ζ π 1) (((π : Kˣ) : K) * z + cosetRep p c ζ π 1) = 1 := by
        rw [AddChar.map_add_eq_mul, charPairing_cosetRep_cosetRep, mul_one,
          charPairing_apply, hu1_eq]
        have hcancel_z : ((π⁻¹ : Kˣ) : K) * (((π : Kˣ) : K) * z) = z := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        rw [hcancel_z]
        exact explicitChar_of_mem_integer hζ hπ hz
      rw [hchar_z, mul_one]
    · have hnot_S₁ : ((π ^ (-(1 : ℤ)) : Kˣ) : K) * ω ∉ S₁ := by
        rintro ⟨y, hy, heq⟩
        apply hωB
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
          Set.mem_smul_set] at hy
        rcases hy with ⟨z, hz, rfl⟩
        rw [smul_eq_mul, zpow_one] at heq
        refine ⟨((π ^ (2 : ℤ) : Kˣ) : K) * z, ?_, ?_⟩
        · rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
            Set.mem_smul_set]
          exact ⟨z, hz, smul_eq_mul _ _⟩
        · calc ((π ^ (2 : ℤ) : Kˣ) : K) * z + 1
            _ = ((π : Kˣ) : K) * (((π : Kˣ) : K) * z + cosetRep p c ζ π 1) := by
                  rw [hpi2_split, mul_add, mul_assoc, hpi1_u1]
            _ = ((π : Kˣ) : K) * (((π ^ (-(1 : ℤ)) : Kˣ) : K) * ω) := by rw [← heq]
            _ = ω := by rw [← mul_assoc, hpi1_inv_mul, one_mul]
      rw [Set.indicator_of_notMem hnot_S₁, Set.indicator_of_notMem hωB]
      simp
  rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator hB2shift_meas,
    setIntegral_const, Measure.real, hB2shift_vol, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_one]

/-- Primal off-residue contractive inner product $\langle \psi_{1,1,1}^{0,\mathrm{ctr}},
\mathbf{1}_{\mathcal{O}_K}\rangle = (p^c)^{1/2} (p^c)^{-2}$. -/
lemma ballOne_off_residue_pairing_primal_eq {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    sobolevDualityPairing
        (nonhomogFineAtomFreqContractive hζ hπ 0 (singletonBallOneGenerators hζ hπ 0) 1 1)
        (integerIndicatorSobolevNegZero hζ hπ) =
      ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 2) := by
  have hu1_eq := cosetRep_one_eq_inv_uniformizer hζ hπ
  have hpi1_inv_mul : ((π : Kˣ) : K) * (((π ^ (-(1 : ℤ)) : Kˣ) : K)) = 1 := by
    rw [← Units.val_mul, zpow_neg, zpow_one, mul_inv_cancel, Units.val_one]
  have hinv_pi1_mul : (((π ^ (-(1 : ℤ)) : Kˣ) : K)) * ((π : Kˣ) : K) = 1 := by
    rw [mul_comm, hpi1_inv_mul]
  have hpi2_split : ((π ^ (2 : ℤ) : Kˣ) : K) = ((π : Kˣ) : K) * ((π : Kˣ) : K) := by
    rw [← Units.val_mul]; congr 1; exact zpow_two π
  have hball2_meas : MeasurableSet (valuationBall K (2 : ℤ)) := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ)]
    exact (Valuation.isOpen_integer.smul₀ (π ^ (2 : ℤ)).ne_zero).measurableSet
  have hball2_sub_O : valuationBall K (2 : ℤ) ⊆ (𝒪[K] : Set K) :=
    valuationBall_nat_subset_integer hζ hπ 2
  have hball2_vol : localAddHaar K (valuationBall K (2 : ℤ)) =
      ENNReal.ofReal (((p ^ c : ℝ)⁻¹) ^ 2) := localAddHaar_valuationBall_nat hζ hπ 2
  rw [sobolevDualityPairing_nonhomogFineAtomFreqContractive_left]
  have hexp1 : ((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 0) = (1 : ℝ) / 2 := by norm_num
  have hcongr :
      (fun ω : K ↦ ((((p ^ c : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        (singletonBallOneGenerators hζ hπ 0 : K → ℂ) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π 1) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω)) *
        star ((integerIndicatorSobolevNegZero hζ hπ : K → ℂ) ω)) =ᵐ[localAddHaar K]
      fun ω : K ↦ ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
        (valuationBall K (2 : ℤ)).indicator (fun _ : K ↦ (1 : ℂ)) ω := by
    filter_upwards [integerIndicatorSobolevNegZero_coeFn hζ hπ,
      (quasiMeasurePreserving_mulLeft_units_zpow_neg hζ hπ 1).ae_eq_comp
        (ballOneIndicatorSobolevZero_coeFn hζ hπ)] with ω hω0 hω_scale
    dsimp only [Function.comp_apply] at hω_scale
    change ((((p ^ c : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 0))) : ℝ) : ℂ) *
        (ballOneIndicatorSobolevZero hζ hπ : K → ℂ) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω) *
        star (charPairing hζ hπ (cosetRep p c ζ π 1) (((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) * ω)) *
        star ((integerIndicatorSobolevNegZero hζ hπ : K → ℂ) ω) =
      ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
        (valuationBall K (2 : ℤ)).indicator (fun _ : K ↦ (1 : ℂ)) ω
    rw [hω0, hω_scale, hexp1]
    simp only [Nat.cast_one]
    by_cases hωB : ω ∈ valuationBall K (2 : ℤ)
    · have hωO : ω ∈ (𝒪[K] : Set K) := hball2_sub_O hωB
      have hωB' := hωB
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
        Set.mem_smul_set] at hωB'
      rcases hωB' with ⟨z, hz, rfl⟩
      rw [smul_eq_mul] at hωO ⊢
      have hscaled : ((π ^ (-(1 : ℤ)) : Kˣ) : K) * (((π ^ (2 : ℤ) : Kˣ) : K) * z) =
          ((π : Kˣ) : K) * z := by
        rw [hpi2_split, ← mul_assoc, ← mul_assoc, hinv_pi1_mul, one_mul]
      have hmem_ball1 : ((π : Kˣ) : K) * z ∈ valuationBall K 1 := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
          Set.mem_smul_set]
        exact ⟨z, hz, by rw [smul_eq_mul, zpow_one]⟩
      have hmem_ball2 : ((π ^ (2 : ℤ) : Kˣ) : K) * z ∈ valuationBall K (2 : ℤ) := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
          Set.mem_smul_set]
        exact ⟨z, hz, smul_eq_mul _ _⟩
      rw [hscaled, Set.indicator_of_mem hmem_ball1, Set.indicator_of_mem hωO,
        Set.indicator_of_mem hmem_ball2]
      simp only [star_one, mul_one]
      have hchar1 : charPairing hζ hπ (cosetRep p c ζ π 1) (((π : Kˣ) : K) * z) = 1 := by
        rw [charPairing_apply, hu1_eq]
        have hcancel_z : ((π⁻¹ : Kˣ) : K) * (((π : Kˣ) : K) * z) = z := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        rw [hcancel_z]
        exact explicitChar_of_mem_integer hζ hπ hz
      rw [hchar1, star_one, mul_one]
    · have hnot_ball1 : ((π ^ (-(1 : ℤ)) : Kˣ) : K) * ω ∉ valuationBall K 1 := by
        intro hmem
        apply hωB
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1,
          Set.mem_smul_set] at hmem
        rcases hmem with ⟨z, hz, heq⟩
        rw [smul_eq_mul, zpow_one] at heq
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (2 : ℤ),
          Set.mem_smul_set]
        refine ⟨z, hz, ?_⟩
        rw [smul_eq_mul, hpi2_split, mul_assoc, heq, ← mul_assoc, hpi1_inv_mul, one_mul]
      rw [Set.indicator_of_notMem hnot_ball1, Set.indicator_of_notMem hωB]
      simp
  rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator hball2_meas,
    setIntegral_const, Measure.real, hball2_vol, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_one]

/-- **Sharpness of off-residue cross-term vanishing under contractive frequency dilation**:
over any local field $K$ of prime characteristic $p > 0$, taking $\Omega = \mathcal{O}_K$, $s = 0$,
$\psi_0 = \tilde{\psi}_0 = \mathbf{1}_{\mathcal{O}_K}$, $L = 1$,
$\Psi_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K}$, and
$\tilde{\Psi}_0 = \mathbf{1}_{\mathfrak{p}\mathcal{O}_K + u(1)}$ satisfies both the expansive
(`IsNonhomogWaveletBiframeKernel`) and literal contractive
(`IsNonhomogWaveletBiframeKernelContractive`) frequency-domain kernel identities `(3.12)`
identically on $\Omega = \mathcal{O}_K$, yet violates
`OffResidueCrossTermsVanish`, and for $f = \mathbf{1}_{\mathcal{O}_K} \in FH^0(\mathcal{O}_K)$
the off-residue contractive fine-scale term at $j = 1$ and $k = 1 = q^1 \cdot 0 + 1$
($1 \le 1 < q$) is nonzero:
$\langle f, \tilde{\psi}_{1,1,1}^{-0,\mathrm{ctr}}\rangle
\langle \psi_{1,1,1}^{0,\mathrm{ctr}}, f\rangle = (p^c)^{-3} \neq 0$. -/
theorem counterexample_theorem_3_1_off_residue_cross_term {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsNonhomogWaveletBiframeKernel hζ hπ (integerIndicatorSobolevZero hζ hπ)
        (integerIndicatorSobolevNegZero hζ hπ)
        (singletonBallOneGenerators hζ hπ) (singletonBallOneShiftOneGenerators hζ hπ)
        (𝒪[K] : Set K) ∧
      IsNonhomogWaveletBiframeKernelContractive hζ hπ (integerIndicatorSobolevZero hζ hπ)
        (integerIndicatorSobolevNegZero hζ hπ)
        (singletonBallOneGenerators hζ hπ) (singletonBallOneShiftOneGenerators hζ hπ)
        (𝒪[K] : Set K) ∧
      ¬ OffResidueCrossTermsVanish hζ hπ
        (fun l ↦ (singletonBallOneGenerators hζ hπ l : K → ℂ))
        (fun l ↦ (singletonBallOneShiftOneGenerators hζ hπ l : K → ℂ)) ∧
      sobolevDualityPairing (integerIndicatorSobolevZero hζ hπ)
          (nonhomogFineAtomFreqContractive hζ hπ (-0)
            (singletonBallOneShiftOneGenerators hζ hπ 0) 1 1) *
        sobolevDualityPairing
          (nonhomogFineAtomFreqContractive hζ hπ 0 (singletonBallOneGenerators hζ hπ 0) 1 1)
          (integerIndicatorSobolevNegZero hζ hπ) =
        (((p ^ c : ℝ)⁻¹ : ℂ) ^ 3) ∧
      sobolevDualityPairing (integerIndicatorSobolevZero hζ hπ)
          (nonhomogFineAtomFreqContractive hζ hπ (-0)
            (singletonBallOneShiftOneGenerators hζ hπ 0) 1 1) *
        sobolevDualityPairing
          (nonhomogFineAtomFreqContractive hζ hπ 0 (singletonBallOneGenerators hζ hπ 0) 1 1)
          (integerIndicatorSobolevNegZero hζ hπ) ≠ 0 := by
  have hq_pos : (0 : ℝ) < (p ^ c : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos c
  have hq_ne : ((p ^ c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hprod :
      sobolevDualityPairing (integerIndicatorSobolevZero hζ hπ)
          (nonhomogFineAtomFreqContractive hζ hπ (-0)
            (singletonBallOneShiftOneGenerators hζ hπ 0) 1 1) *
        sobolevDualityPairing
          (nonhomogFineAtomFreqContractive hζ hπ 0 (singletonBallOneGenerators hζ hπ 0) 1 1)
          (integerIndicatorSobolevNegZero hζ hπ) =
        (((p ^ c : ℝ)⁻¹ : ℂ) ^ 3) := by
    rw [ballOne_off_residue_pairing_tilde_eq hζ hπ, ballOne_off_residue_pairing_primal_eq hζ hπ]
    have hsqrt_sq :
        ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
          ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) = ((p ^ c : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hq_pos]
      norm_num
    have hinv : ((p ^ c : ℝ) : ℂ) * ((p ^ c : ℝ)⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hq_ne
    calc (((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 2)) *
          (((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 2))
      _ = (((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) *
            ((((p ^ c : ℝ) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)) *
            ((((p ^ c : ℝ)⁻¹ : ℂ) ^ 2) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 2)) := by ring
      _ = (((p ^ c : ℝ) : ℂ) * ((p ^ c : ℝ)⁻¹ : ℂ)) * (((p ^ c : ℝ)⁻¹ : ℂ) ^ 3) := by
            rw [hsqrt_sq]; ring
      _ = (((p ^ c : ℝ)⁻¹ : ℂ) ^ 3) := by rw [hinv, one_mul]
  exact ⟨ballOne_off_residue_biframeKernel hζ hπ,
    ballOne_off_residue_biframeKernelContractive hζ hπ,
    ballOne_off_residue_not_crossTermsVanish hζ hπ,
    hprod, hprod ▸ pow_ne_zero 3 (inv_ne_zero hq_ne)⟩

end ErrataCounterexamples

end Papers.arxiv_2110_11243
