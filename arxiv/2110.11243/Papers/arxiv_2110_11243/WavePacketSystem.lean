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

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.NumberTheory.LocalField.LocalFourier
public import Papers.arxiv_2110_11243.LocalFieldCharacter
public import TauCeti.NumberTheory.LocalField.NormedField
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local Fourier Transform, $\ell^2(\mathcal{Z})$ Duality, and Wave Packet Systems

This module formalizes Section 2.2 of M. Y. Bhat, *Characterization of Nonhomogeneous Wavelet
Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of Prime Characteristics*
(`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».localFieldFT`,
  `Papers.«arxiv-2110.11243».norm_localFieldFT_le_lintegral`,
  `Papers.«arxiv-2110.11243».localFieldFT_schwartz_inversion_plancherel`,
  `Papers.«arxiv-2110.11243».localFieldFTL2`: the Fourier transform on $L^1(K)$, Schwartz--Bruhat
  inversion and Plancherel isometry via `TauCeti.poonenTate_local_fourier_plancherel`, and the
  unitary Plancherel extension to $L^2(K)$.
* `Papers.«arxiv-2110.11243».integerCharHilbertBasis`: the complete orthonormal basis
  $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ of $L^2(\mathcal{O}_K)$.

## Source correspondence

* `main.tex` (Section 2.2, lines 99–133):
  - Local Fourier transform on $L^1(K)$ and $L^2(K)$ (lines 102–121): `localFieldFT`,
    `norm_localFieldFT_le_lintegral`, `localFieldFT_schwartz_inversion_plancherel`,
    `localFieldFTL2`.
  - Complete orthonormal system on $\mathfrak{D}$ and Parseval's identity (lines 70, 125–133):
    `integerCharHilbertBasis`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section LocalFieldFourier

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The Fourier transform on $K$ (Section 2.2, lines 102–108):
$$\widehat{f}(\omega) = \int_K f(x)\,\overline{\chi_\omega(x)}\,d\mu_K(x).$$ -/
noncomputable def localFieldFT {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : K → ℂ) (ω : K) : ℂ :=
  ∫ x, f x * star (charPairing hζ hπ ω x) ∂(localAddHaar K)

theorem localFieldFT_def {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : K → ℂ) (ω : K) :
    localFieldFT hζ hπ f ω = ∫ x, f x * star (charPairing hζ hπ ω x) ∂(localAddHaar K) := by rfl

/-- Equivalent form $\widehat{f}(\omega) = \int_K f(x)\,\chi(-\omega x)\,d\mu_K(x)$ (line 107). -/
theorem localFieldFT_eq_integral_neg {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (f : K → ℂ) (ω : K) :
    localFieldFT hζ hπ f ω = ∫ x, f x * explicitChar hζ hπ (-(ω * x)) ∂(localAddHaar K) := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  simp only [localFieldFT_def, charPairing_apply, ← hchar.apply_neg]

/-- $L^1 \to L^\infty$ bound $\|\widehat{f}\|_\infty \le \|f\|_1$ (Section 2.2, line 112). -/
theorem norm_localFieldFT_le_lintegral {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {f : K → ℂ} (_hf : Integrable f (localAddHaar K)) (ω : K) :
    ‖localFieldFT hζ hπ f ω‖ ≤ ∫ x, ‖f x‖ ∂(localAddHaar K) := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  rw [localFieldFT_def]
  calc ‖∫ x, f x * star (charPairing hζ hπ ω x) ∂(localAddHaar K)‖
    _ ≤ ∫ x, ‖f x * star (charPairing hζ hπ ω x)‖ ∂(localAddHaar K) :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ ∂(localAddHaar K) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, norm_star, charPairing_apply, hchar.2.1, mul_one]

/-- Linearity of `localFieldFT` on $L^1(K)$. -/
theorem localFieldFT_add {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {f g : K → ℂ} (hf : Integrable f (localAddHaar K)) (hg : Integrable g (localAddHaar K)) :
    localFieldFT hζ hπ (f + g) = localFieldFT hζ hπ f + localFieldFT hζ hπ g := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  have hcont (ω : K) : Continuous (fun x : K ↦ star (charPairing hζ hπ ω x)) := by
    simp_rw [charPairing_apply]
    exact (hchar.1.comp (continuous_const.mul continuous_id)).star
  have hbdd (ω : K) : ∀ x : K, ‖star (charPairing hζ hπ ω x)‖ ≤ 1 := fun x ↦ by
    rw [norm_star, charPairing_apply, hchar.2.1]
  ext ω
  simp only [localFieldFT_def, Pi.add_apply, add_mul]
  exact integral_add
    (hf.mul_bdd (hcont ω).aestronglyMeasurable (Filter.Eventually.of_forall (hbdd ω)))
    (hg.mul_bdd (hcont ω).aestronglyMeasurable (Filter.Eventually.of_forall (hbdd ω)))

theorem localFieldFT_smul {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (a : ℂ) (f : K → ℂ) :
    localFieldFT hζ hπ (a • f) = a • localFieldFT hζ hπ f := by
  ext ω
  simp only [localFieldFT_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul a _

/-- `localFieldFT` of the indicator of $\mathcal{O}_K$ is the indicator of $\mathcal{O}_K$. -/
theorem localFieldFT_indicator_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    localFieldFT hζ hπ ((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) =
      (𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ) := by
  have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  ext ω
  rw [localFieldFT_def]
  have hind (x : K) :
      ((𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℂ)) x) * star (charPairing hζ hπ ω x) =
        (𝒪[K] : Set K).indicator (fun z ↦ explicitChar hζ hπ (-(ω * z))) x := by
    by_cases hx : x ∈ (𝒪[K] : Set K)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul, charPairing_apply,
        hchar.apply_neg]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp_rw [hind, integral_indicator hO_meas]
  by_cases hω : ω ∈ (𝒪[K] : Set K)
  · rw [Set.indicator_of_mem hω]
    have htriv : Set.EqOn (fun z ↦ explicitChar hζ hπ (-(ω * z))) (fun _ ↦ (1 : ℂ))
        (𝒪[K] : Set K) := fun z hz ↦
      explicitChar_of_mem_integer hζ hπ (neg_mem (mul_mem hω hz))
    rw [setIntegral_congr_fun hO_meas htriv, setIntegral_const, Measure.real,
      localAddHaar_integer, ENNReal.toReal_one, one_smul]
  · rw [Set.indicator_of_notMem hω]
    set n := cosetIndex hζ hπ ω
    have hn0 : n ≠ 0 := fun h0 ↦ hω (by
      have hsub := sub_cosetRep_cosetIndex_mem_integer hζ hπ ω
      simp only [n, h0, cosetRep_zero, sub_zero] at hsub; exact hsub)
    have hdiff : ω - cosetRep p c ζ π n ∈ (𝒪[K] : Set K) :=
      sub_cosetRep_cosetIndex_mem_integer hζ hπ ω
    have heq_on : Set.EqOn (fun z ↦ explicitChar hζ hπ (-(ω * z)))
        (fun z ↦ charPairing hζ hπ (cosetRep p c ζ π 0) z *
          star (charPairing hζ hπ (cosetRep p c ζ π n) z)) (𝒪[K] : Set K) := by
      intro z hz
      dsimp only
      have hωz : -(ω * z) = -((ω - cosetRep p c ζ π n) * z) + -(cosetRep p c ζ π n * z) := by ring
      rw [hωz, AddChar.map_add_eq_mul,
        explicitChar_of_mem_integer hζ hπ (neg_mem (mul_mem hdiff hz)), one_mul,
        cosetRep_zero, charPairing_apply, zero_mul, AddChar.map_zero_eq_one, one_mul,
        charPairing_apply, hchar.apply_neg]
    rw [setIntegral_congr_fun hO_meas heq_on, integral_integer_charPairing_cosetRep hζ hπ 0 n,
      ite_eq_right_iff]
    exact fun h ↦ absurd h hn0.symm

/-- Schwartz--Bruhat Fourier inversion and Plancherel isometry for `localFieldFT` wrt
`TauCeti.localAddHaar K`, deduced from `TauCeti.poonenTate_local_fourier_plancherel`. -/
theorem localFieldFT_schwartz_inversion_plancherel {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    (∀ f ∈ localSchwartz K,
      localFieldFT hζ hπ f ∈ localSchwartz K ∧
      localFieldFT hζ hπ (localFieldFT hζ hπ f) = (fun x ↦ f (-x)) ∧
      ∫ ω, ‖localFieldFT hζ hπ f ω‖ ^ 2 ∂(localAddHaar K) = ∫ x, ‖f x‖ ^ 2 ∂(localAddHaar K)) ∧
    Dense {g : Lp ℂ 2 (localAddHaar K) | ∃ (f : K → ℂ) (hf : f ∈ localSchwartz K),
      g = (localSchwartz_memLp (localAddHaar K) hf).toLp f} := by
  let _ : MeasurableSpace (Fin 1 → K) := borel (Fin 1 → K)
  have _ : BorelSpace (Fin 1 → K) := ⟨rfl⟩
  let B : LinearMap.BilinForm K (Fin 1 → K) :=
    -(Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) K)).flip
  have hB_apply (u v : Fin 1 → K) : B u v = -(u 0 * v 0) := by
    change -((Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) K)) v u) = _
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]; simp [dotProduct, mul_comm]
  have hB_nondeg : B.Nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · ext i; fin_cases i
      have h0 := hu (fun _ ↦ 1)
      rw [hB_apply, mul_one, neg_eq_zero] at h0; exact h0
    · ext i; fin_cases i
      have h0 := hv (fun _ ↦ 1)
      rw [hB_apply, one_mul, neg_eq_zero] at h0; exact h0
  have hB_symm : B.IsSymm := ⟨fun u v ↦ by rw [hB_apply, hB_apply, mul_comm]⟩
  obtain ⟨μ, μ', hμ, _, hself, hinv, hplanch, hdense, _⟩ :=
    poonenTate_local_fourier_plancherel (isSmoothUnitaryAddChar_explicitChar hζ hπ) hB_nondeg
  have hμμ' : μ = μ' := hself (Or.inl hB_symm)
  let e : K ≃ₜ (Fin 1 → K) := (Homeomorph.funUnique (Fin 1) K).symm
  let e_add : K ≃+ (Fin 1 → K) := (AddEquiv.funUnique (Fin 1) K).symm
  let ν : Measure K := μ.map e.symm
  have hν_haar : ν.IsAddHaarMeasure :=
    e_add.symm.isAddHaarMeasure_map μ e.symm.continuous e.continuous
  have hμ_map : μ = ν.map e := by
    dsimp only [ν]; rw [Measure.map_map e.measurable e.symm.measurable]
    have hcomp : (e ∘ e.symm : (Fin 1 → K) → (Fin 1 → K)) = id := by ext u; simp
    rw [hcomp, Measure.map_id]
  let a : ℝ≥0 := addHaarScalarFactor ν (localAddHaar K)
  have ha_pos : 0 < a := addHaarScalarFactor_pos_of_isAddHaarMeasure ν (localAddHaar K)
  have hν_eq : ν = (a : ℝ≥0∞) • localAddHaar K :=
    isAddLeftInvariant_eq_smul_of_regular ν (localAddHaar K)
  have hft_rel_a (f : K → ℂ) (ω : K) :
      localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm) (e ω) =
        (a : ℂ) * localFieldFT hζ hπ f ω := by
    rw [localFourierTransform_def, hμ_map, e.measurableEmbedding.integral_map, hν_eq,
      integral_smul_measure, localFieldFT_eq_integral_neg]
    simp only [ENNReal.coe_toReal, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have he1 : e.symm (e x) = x := e.symm_apply_apply x
    rw [Function.comp_apply, he1, hB_apply]
    change f x * explicitChar hζ hπ (-(x * ω)) = f x * explicitChar hζ hπ (-(ω * x))
    rw [mul_comm x ω]
  have h_ind_s : ((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz K :=
    localSchwartz_indicator_isCompact_isOpen
      (IsNonarchimedeanLocalField.isCompact_closedBall K 1) Valuation.isOpen_integer 1
  have h_ind_s1 : (((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) ∈
      localSchwartz (Fin 1 → K) :=
    localSchwartz_comp_homeomorph h_ind_s e.symm
  have ha_one : (a : ℝ) = 1 := by
    have hpl := hplanch (((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) h_ind_s1
    rw [← hμμ', hμ_map, e.measurableEmbedding.integral_map,
      e.measurableEmbedding.integral_map] at hpl
    have hlhs : ∫ x, ‖localFourierTransform B (explicitChar hζ hπ) (Measure.map e ν)
        (((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) (e x)‖ ^ 2 ∂ν =
        (a : ℝ) ^ 3 := by
      rw [← hμ_map]
      have hint_eq : ∀ x : K,
          ‖localFourierTransform B (explicitChar hζ hπ) μ
            (((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) (e x)‖ ^ 2 =
          (a : ℝ) ^ 2 * ‖((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) x‖ ^ 2 := by
        intro x
        calc ‖localFourierTransform B (explicitChar hζ hπ) μ
                (((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) (e x)‖ ^ 2
          _ = ‖((a : ℝ) : ℂ) * ((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) x‖ ^ 2 := by
              rw [hft_rel_a, localFieldFT_indicator_integer]
          _ = (‖((a : ℝ) : ℂ)‖ * ‖((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) x‖) ^ 2 := by
              rw [norm_mul]
          _ = (a : ℝ) ^ 2 * ‖((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) x‖ ^ 2 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg a), mul_pow]
      simp_rw [hint_eq, integral_const_mul, hν_eq, integral_smul_measure, ENNReal.coe_toReal,
        smul_eq_mul]
      have hint1 : ∫ x, ‖(𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 ∂(localAddHaar K) =
          1 := by
        have hsq (x : K) : ‖(𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 =
            (𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx : x ∈ (𝒪[K] : Set K) <;> simp [hx]
        simp_rw [hsq, integral_indicator_const _ Valuation.isOpen_integer.measurableSet,
          smul_eq_mul, mul_one, Measure.real, localAddHaar_integer, ENNReal.toReal_one]
      rw [hint1]; ring
    have hrhs : ∫ x, ‖(((𝒪[K] : Set K).indicator fun _ ↦ (1 : ℂ)) ∘ e.symm) (e x)‖ ^ 2 ∂ν =
        (a : ℝ) := by
      simp_rw [Function.comp_apply, e.symm_apply_apply]
      rw [hν_eq, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
      have hint1 : ∫ x, ‖(𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 ∂(localAddHaar K) =
          1 := by
        have hsq (x : K) : ‖(𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 =
            (𝒪[K] : Set K).indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx : x ∈ (𝒪[K] : Set K) <;> simp [hx]
        simp_rw [hsq, integral_indicator_const _ Valuation.isOpen_integer.measurableSet,
          smul_eq_mul, mul_one, Measure.real, localAddHaar_integer, ENNReal.toReal_one]
      rw [hint1, mul_one]
    rw [hlhs, hrhs] at hpl
    have ha_pos_real : (0 : ℝ) < (a : ℝ) := ha_pos
    nlinarith [sq_nonneg ((a : ℝ) - 1), sq_nonneg ((a : ℝ) * ((a : ℝ) - 1))]
  have hν_haar_eq : ν = localAddHaar K := by
    have ha1 : a = 1 := NNReal.eq ha_one
    rw [hν_eq, ha1, ENNReal.coe_one, one_smul]
  have hft_rel (f : K → ℂ) (ω : K) :
      localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm) (e ω) =
        localFieldFT hζ hπ f ω := by
    rw [hft_rel_a, show (a : ℂ) = 1 from by exact_mod_cast ha_one, one_mul]
  have hflip : -B.flip = -B := LinearMap.BilinForm.ext fun u v ↦ by
    change -(B v u) = -(B u v); rw [hB_apply, hB_apply, mul_comm]
  have hft_neg_rel (g : (Fin 1 → K) → ℂ) (x : K) :
      localFourierTransform (-B) (explicitChar hζ hπ) μ g (e x) =
        localFourierTransform B (explicitChar hζ hπ) μ g (e (-x)) := by
    rw [localFourierTransform_def, localFourierTransform_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hneg_apply : (-B) u (e x) = B u (e (-x)) := by
      change -(B u (e x)) = B u (e (-x))
      rw [hB_apply, hB_apply]
      have hex : e x 0 = x := rfl
      have henx : e (-x) 0 = -x := rfl
      rw [hex, henx]; ring
    rw [hneg_apply]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · have hf1 : f ∘ e.symm ∈ localSchwartz (Fin 1 → K) := localSchwartz_comp_homeomorph hf e.symm
    obtain ⟨hFs, _, hinv1, _⟩ := hinv (f ∘ e.symm) hf1
    have hft_eq : localFieldFT hζ hπ f =
        (localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm)) ∘ e := by
      ext ω; exact (hft_rel f ω).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hft_eq]; exact localSchwartz_comp_homeomorph hFs e
    · ext ω
      have hcomp_id : ((localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm)) ∘ e) ∘ e.symm =
          localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm) := by ext u; simp
      calc localFieldFT hζ hπ (localFieldFT hζ hπ f) ω
        _ = localFourierTransform B (explicitChar hζ hπ) μ
              ((localFieldFT hζ hπ f) ∘ e.symm) (e ω) := (hft_rel _ ω).symm
        _ = localFourierTransform B (explicitChar hζ hπ) μ
              (localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm)) (e ω) := by
            rw [hft_eq, hcomp_id]
        _ = localFourierTransform (-B) (explicitChar hζ hπ) μ
              (localFourierTransform B (explicitChar hζ hπ) μ (f ∘ e.symm)) (e (-ω)) := by
            rw [hft_neg_rel, neg_neg]
        _ = (f ∘ e.symm) (e (-ω)) := by
            rw [hflip, ← hμμ'] at hinv1
            exact congrFun hinv1 (e (-ω))
        _ = f (-ω) := by simp
    · have hpl := hplanch (f ∘ e.symm) hf1
      rw [← hμμ', hμ_map, e.measurableEmbedding.integral_map,
        e.measurableEmbedding.integral_map, ← hμ_map, hν_haar_eq] at hpl
      convert hpl using 2
      · ext x; rw [hft_rel]
      · ext x; rw [Function.comp_apply, e.symm_apply_apply]
  · rw [Metric.dense_iff]
    intro g ε hε
    have hmp : MeasurePreserving e.symm μ (localAddHaar K) := by
      have hmap_id : μ.map e.symm = localAddHaar K := by
        rw [hμ_map, hν_haar_eq, Measure.map_map e.symm.measurable e.measurable]
        have hid : (e.symm ∘ e : K → K) = id := by ext x; simp
        rw [hid, Measure.map_id]
      rw [← hmap_id]
      exact e.symm.measurable.measurePreserving μ
    let g_mu : Lp ℂ 2 μ := Lp.compMeasurePreserving (⇑e.symm) hmp g
    obtain ⟨h_mu, hh_dist, ⟨f₁, hf₁, rfl⟩⟩ := Metric.dense_iff.mp hdense g_mu ε hε
    refine ⟨(localSchwartz_memLp (localAddHaar K)
      (localSchwartz_comp_homeomorph hf₁ e)).toLp (f₁ ∘ e), ?_,
      ⟨f₁ ∘ e, localSchwartz_comp_homeomorph hf₁ e, rfl⟩⟩
    rw [Metric.mem_ball] at hh_dist ⊢
    have hdist_eq : dist ((localSchwartz_memLp (localAddHaar K)
        (localSchwartz_comp_homeomorph hf₁ e)).toLp (f₁ ∘ e)) g =
        dist ((localSchwartz_memLp μ hf₁).toLp f₁) g_mu := by
      rw [dist_eq_norm, dist_eq_norm, ← Lp.norm_compMeasurePreserving _ hmp, map_sub]
      congr 1
      rw [Lp.ext_iff]
      have hto_ae := hmp.quasiMeasurePreserving.ae
        (MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K)
          (localSchwartz_comp_homeomorph hf₁ e)))
      filter_upwards [Lp.coeFn_sub
          ((Lp.compMeasurePreserving (⇑e.symm) hmp) ((localSchwartz_memLp (localAddHaar K)
            (localSchwartz_comp_homeomorph hf₁ e)).toLp (f₁ ∘ e)))
          ((Lp.compMeasurePreserving (⇑e.symm) hmp) g),
        Lp.coeFn_sub ((localSchwartz_memLp μ hf₁).toLp f₁) g_mu,
        hto_ae,
        Lp.coeFn_compMeasurePreserving ((localSchwartz_memLp (localAddHaar K)
          (localSchwartz_comp_homeomorph hf₁ e)).toLp (f₁ ∘ e)) hmp,
        MemLp.coeFn_toLp (localSchwartz_memLp μ hf₁)] with u hs1 hs2 h1 h2 h3
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, h2, Function.comp_apply, h1, h3,
        Function.comp_apply, e.apply_symm_apply]
    rwa [hdist_eq]

/-- The unitary Plancherel Fourier transform $\mathcal{F} : L^2(K) \simeq_{\mathbb{C}} L^2(K)$
(Section 2.2, lines 118–121) extending `localFieldFT` from `localSchwartz K`. -/
noncomputable def localFieldFTL2 {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Lp ℂ 2 (localAddHaar K) ≃ₗᵢ[ℂ] Lp ℂ 2 (localAddHaar K) := by
  obtain ⟨hinv, hdense⟩ := localFieldFT_schwartz_inversion_plancherel hζ hπ
  let S : Submodule ℂ (Lp ℂ 2 (localAddHaar K)) :=
    { carrier := {g | ∃ (f : K → ℂ) (hf : f ∈ localSchwartz K),
        g = (localSchwartz_memLp (localAddHaar K) hf).toLp f}
      add_mem' := by
        rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
        exact ⟨f₁ + f₂, add_mem hf₁ hf₂, (MemLp.toLp_add _ _).symm⟩
      zero_mem' := ⟨0, zero_mem _, by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_zero ℂ 2 (localAddHaar K),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (zero_mem (localSchwartz K)))]
          with x h1 h2
        rw [h1, h2]⟩
      smul_mem' := by
        rintro a _ ⟨f, hf, rfl⟩
        refine ⟨a • f, (localSchwartz K).smul_mem a hf, ?_⟩
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_smul a ((localSchwartz_memLp (localAddHaar K) hf).toLp f),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K)
            ((localSchwartz K).smul_mem a hf))] with x h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3]; rfl }
  have hS_dense : Dense (S : Set (Lp ℂ 2 (localAddHaar K))) := hdense
  have cont_ae_eq {g₁ g₂ : K → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
      (hae : g₁ =ᵐ[localAddHaar K] g₂) : g₁ = g₂ := by
    ext x
    by_contra hne
    have hopen : IsOpen {z : K | g₁ z ≠ g₂ z} := isOpen_ne_fun hg₁ hg₂
    have hpos : 0 < localAddHaar K {z : K | g₁ z ≠ g₂ z} :=
      hopen.measure_pos (localAddHaar K) ⟨x, hne⟩
    have hzero : localAddHaar K {z : K | g₁ z ≠ g₂ z} = 0 := hae
    exact hpos.ne' hzero
  let F₀ : S →ₗᵢ[ℂ] Lp ℂ 2 (localAddHaar K) :=
    { toFun := fun g ↦
        let f : K → ℂ := Classical.choose g.2
        have hf : f ∈ localSchwartz K := (Classical.choose_spec g.2).1
        (localSchwartz_memLp (localAddHaar K) (hinv f hf).1).toLp (localFieldFT hζ hπ f)
      map_add' := fun g₁ g₂ ↦ by
        set f₁ := Classical.choose g₁.2
        set f₂ := Classical.choose g₂.2
        set f₁₂ := Classical.choose (g₁ + g₂).2
        have hf₁ : f₁ ∈ localSchwartz K := (Classical.choose_spec g₁.2).1
        have hf₂ : f₂ ∈ localSchwartz K := (Classical.choose_spec g₂.2).1
        have hf₁₂ : f₁₂ ∈ localSchwartz K := (Classical.choose_spec (g₁ + g₂).2).1
        have hae : f₁₂ =ᵐ[localAddHaar K] f₁ + f₂ := by
          have h1 := (Classical.choose_spec (g₁ + g₂).2).2
          have h2 := (Classical.choose_spec g₁.2).2
          have h3 := (Classical.choose_spec g₂.2).2
          have hlp : (localSchwartz_memLp (localAddHaar K) hf₁₂).toLp f₁₂ =
              (localSchwartz_memLp (localAddHaar K) (add_mem hf₁ hf₂)).toLp (f₁ + f₂) := by
            rw [← h1, Submodule.coe_add, h2, h3, MemLp.toLp_add]
          filter_upwards [MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf₁₂),
            MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (add_mem hf₁ hf₂)),
            Lp.ext_iff.mp hlp] with x hx1 hx2 hx3
          rw [← hx1, hx3, hx2]
        have heq_fn : f₁₂ = f₁ + f₂ :=
          cont_ae_eq hf₁₂.1.continuous (hf₁.1.add hf₂.1).continuous hae
        dsimp only
        change (localSchwartz_memLp (localAddHaar K) (hinv f₁₂ hf₁₂).1).toLp
            (localFieldFT hζ hπ f₁₂) =
          (localSchwartz_memLp (localAddHaar K) (hinv f₁ hf₁).1).toLp
            (localFieldFT hζ hπ f₁) +
          (localSchwartz_memLp (localAddHaar K) (hinv f₂ hf₂).1).toLp
            (localFieldFT hζ hπ f₂)
        generalize hf12_var : f₁₂ = g₁₂ at hf₁₂ heq_fn ⊢
        subst heq_fn
        rw [Lp.ext_iff]
        filter_upwards
          [MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (hinv (f₁ + f₂) hf₁₂).1),
          Lp.coeFn_add
            ((localSchwartz_memLp (localAddHaar K) (hinv f₁ hf₁).1).toLp (localFieldFT hζ hπ f₁))
            ((localSchwartz_memLp (localAddHaar K) (hinv f₂ hf₂).1).toLp (localFieldFT hζ hπ f₂)),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (hinv f₁ hf₁).1),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (hinv f₂ hf₂).1)]
          with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.add_apply, hx3, hx4,
          localFieldFT_add hζ hπ (localSchwartz_integrable (localAddHaar K) hf₁)
            (localSchwartz_integrable (localAddHaar K) hf₂)]
        rfl
      map_smul' := fun a g ↦ by
        set f := Classical.choose g.2
        set fa := Classical.choose (a • g).2
        have hf : f ∈ localSchwartz K := (Classical.choose_spec g.2).1
        have hfa : fa ∈ localSchwartz K := (Classical.choose_spec (a • g).2).1
        have hae : fa =ᵐ[localAddHaar K] a • f := by
          have h1 := (Classical.choose_spec (a • g).2).2
          have h2 := (Classical.choose_spec g.2).2
          have hlp : (localSchwartz_memLp (localAddHaar K) hfa).toLp fa =
              (localSchwartz_memLp (localAddHaar K) ((localSchwartz K).smul_mem a hf)).toLp
                (a • f) := by
            rw [← h1, Submodule.coe_smul, h2]
            rw [Lp.ext_iff]
            filter_upwards [Lp.coeFn_smul a ((localSchwartz_memLp (localAddHaar K) hf).toLp f),
              MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf),
              MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K)
                ((localSchwartz K).smul_mem a hf))] with x hx1 hx2 hx3
            rw [hx1, Pi.smul_apply, hx2, hx3]; rfl
          filter_upwards [MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hfa),
            MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K)
              ((localSchwartz K).smul_mem a hf)),
            Lp.ext_iff.mp hlp] with x hx1 hx2 hx3
          rw [← hx1, hx3, hx2]
        have heq_fn : fa = a • f :=
          cont_ae_eq hfa.1.continuous (continuous_const.smul hf.1.continuous) hae
        dsimp only [RingHom.id_apply]
        change (localSchwartz_memLp (localAddHaar K) (hinv fa hfa).1).toLp
            (localFieldFT hζ hπ fa) =
          a • (localSchwartz_memLp (localAddHaar K) (hinv f hf).1).toLp
            (localFieldFT hζ hπ f)
        generalize hfa_var : fa = ga at hfa heq_fn ⊢
        subst heq_fn
        rw [Lp.ext_iff]
        filter_upwards
          [MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (hinv (a • f) hfa).1),
          Lp.coeFn_smul a ((localSchwartz_memLp (localAddHaar K) (hinv f hf).1).toLp
            (localFieldFT hζ hπ f)),
          MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) (hinv f hf).1)] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, localFieldFT_smul hζ hπ a f]
        rfl
      norm_map' := fun g ↦ by
        set f := Classical.choose g.2
        have hf : f ∈ localSchwartz K := (Classical.choose_spec g.2).1
        have hg_eq : (g : Lp ℂ 2 (localAddHaar K)) =
            (localSchwartz_memLp (localAddHaar K) hf).toLp f :=
          (Classical.choose_spec g.2).2
        have norm_toLp_sq (φ : K → ℂ) (hφ : MemLp φ 2 (localAddHaar K)) :
            ‖hφ.toLp φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂(localAddHaar K) := by
          rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
            L2.inner_def, ← integral_ofReal]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hφ] with x hx
          rw [hx, RCLike.inner_apply, RCLike.mul_conj]
          push_cast; rfl
        dsimp only
        change ‖(localSchwartz_memLp (localAddHaar K) (hinv f hf).1).toLp
            (localFieldFT hζ hπ f)‖ = ‖(g : Lp ℂ 2 (localAddHaar K))‖
        rw [hg_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_sq, norm_toLp_sq,
          (hinv f hf).2.2] }
  have hS_di : IsDenseInducing (Subtype.val : S → Lp ℂ 2 (localAddHaar K)) :=
    ⟨Topology.IsInducing.subtypeVal, by simpa using hS_dense⟩
  have hS_dr : DenseRange (Subtype.val : S → Lp ℂ 2 (localAddHaar K)) :=
    denseRange_iff_closure_range.mpr (by simpa [Subtype.range_coe] using hS_dense.closure_eq)
  have hF_cont : Continuous (hS_di.extend F₀) :=
    hS_di.continuous_extend_of_cauchy fun b ↦ by
      have hc : Cauchy (Filter.comap (Subtype.val : S → Lp ℂ 2 (localAddHaar K)) (𝓝 b)) := by
        refine ⟨hS_di.comap_nhds_neBot b, ?_⟩
        rw [uniformity_subtype]
        refine Filter.map_le_iff_le_comap.mp ?_
        rw [← Filter.prod_map_map_eq]
        exact (Filter.prod_mono Filter.map_comap_le Filter.map_comap_le).trans
          (cauchy_nhds (a := b)).2
      exact hc.map F₀.isometry.uniformContinuous
  let F : Lp ℂ 2 (localAddHaar K) →ₗᵢ[ℂ] Lp ℂ 2 (localAddHaar K) :=
    { toFun := hS_di.extend F₀
      map_add' := fun x y ↦ by
        have hy_step (gy : S) :
            hS_di.extend F₀ (x + gy) = hS_di.extend F₀ x + hS_di.extend F₀ gy := by
          refine DenseRange.induction_on hS_dr x
            (isClosed_eq (hF_cont.comp (continuous_id.add continuous_const))
              (hF_cont.add continuous_const)) fun gx ↦ ?_
          change hS_di.extend F₀ ((gx + gy : S) : Lp ℂ 2 (localAddHaar K)) =
            hS_di.extend F₀ (gx : Lp ℂ 2 (localAddHaar K)) +
              hS_di.extend F₀ (gy : Lp ℂ 2 (localAddHaar K))
          rw [hS_di.extend_eq F₀.continuous (gx + gy), hS_di.extend_eq F₀.continuous gx,
            hS_di.extend_eq F₀.continuous gy, map_add]
        exact DenseRange.induction_on hS_dr y
          (isClosed_eq (hF_cont.comp (continuous_const.add continuous_id))
            (continuous_const.add hF_cont)) hy_step
      map_smul' := fun a x ↦ by
        dsimp only [RingHom.id_apply]
        refine DenseRange.induction_on hS_dr x
          (isClosed_eq (hF_cont.comp (continuous_const_smul a))
            ((continuous_const_smul a).comp hF_cont)) fun gx ↦ ?_
        change hS_di.extend F₀ ((a • gx : S) : Lp ℂ 2 (localAddHaar K)) =
          a • hS_di.extend F₀ (gx : Lp ℂ 2 (localAddHaar K))
        rw [hS_di.extend_eq F₀.continuous (a • gx), hS_di.extend_eq F₀.continuous gx, map_smul]
      norm_map' := fun x ↦ by
        refine DenseRange.induction_on hS_dr x
          (isClosed_eq (continuous_norm.comp hF_cont) continuous_norm) fun gx ↦ ?_
        change ‖hS_di.extend F₀ (gx : Lp ℂ 2 (localAddHaar K))‖ =
          ‖(gx : Lp ℂ 2 (localAddHaar K))‖
        rw [hS_di.extend_eq F₀.continuous gx, F₀.norm_map]; rfl }
  have hF_schwartz (f : K → ℂ) (hf : f ∈ localSchwartz K) :
      F ((localSchwartz_memLp (localAddHaar K) hf).toLp f) =
        (localSchwartz_memLp (localAddHaar K) (hinv f hf).1).toLp (localFieldFT hζ hπ f) := by
    let g : S := ⟨(localSchwartz_memLp (localAddHaar K) hf).toLp f, ⟨f, hf, rfl⟩⟩
    have hFg : F g = F₀ g := hS_di.extend_eq F₀.continuous g
    set f' := Classical.choose g.2
    have hf' : f' ∈ localSchwartz K := (Classical.choose_spec g.2).1
    have hae : f' =ᵐ[localAddHaar K] f := by
      have h1 := (Classical.choose_spec g.2).2
      filter_upwards [MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf'),
        MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf)] with x hx1 hx2
      have hx3 : (MemLp.toLp f (localSchwartz_memLp (localAddHaar K) hf) : K → ℂ) x =
          (MemLp.toLp f' (localSchwartz_memLp (localAddHaar K) hf') : K → ℂ) x :=
        congrArg (fun z : Lp ℂ 2 (localAddHaar K) ↦ (z : K → ℂ) x) h1
      rw [← hx1, ← hx3, hx2]
    have heq_fn : f' = f := cont_ae_eq hf'.1.continuous hf.1.continuous hae
    dsimp only [F₀, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hFg
    change F g = (localSchwartz_memLp (localAddHaar K) (hinv f' hf').1).toLp
      (localFieldFT hζ hπ f') at hFg
    revert hf'
    rw [heq_fn]
    intro hf' hFg
    exact hFg
  have hneg_map : (localAddHaar K).map (fun x : K ↦ -x) = localAddHaar K := by
    let ν_neg : Measure K := (localAddHaar K).map (fun x : K ↦ -x)
    have hν_haar : ν_neg.IsAddHaarMeasure :=
      (AddEquiv.neg K).isAddHaarMeasure_map (localAddHaar K) continuous_neg continuous_neg
    let b : ℝ≥0 := addHaarScalarFactor ν_neg (localAddHaar K)
    have hb_eq : ν_neg = (b : ℝ≥0∞) • localAddHaar K :=
      isAddLeftInvariant_eq_smul_of_regular ν_neg (localAddHaar K)
    have hb1 : b = 1 := by
      have h1 : ν_neg (𝒪[K] : Set K) = 1 := by
        rw [Measure.map_apply measurable_neg Valuation.isOpen_integer.measurableSet]
        have hpre : Neg.neg ⁻¹' (𝒪[K] : Set K) = (𝒪[K] : Set K) := by
          ext x; simp
        rw [hpre, localAddHaar_integer]
      rw [hb_eq, smul_apply, localAddHaar_integer, smul_eq_mul, mul_one] at h1
      exact NNReal.eq (by exact_mod_cast h1)
    change ν_neg = localAddHaar K
    rw [hb_eq, hb1, ENNReal.coe_one, one_smul]
  have hmp_neg : MeasurePreserving (fun x : K ↦ -x) (localAddHaar K) (localAddHaar K) :=
    ⟨measurable_neg, hneg_map⟩
  let negL2 : Lp ℂ 2 (localAddHaar K) →ₗᵢ[ℂ] Lp ℂ 2 (localAddHaar K) :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun x : K ↦ -x) hmp_neg
  have hneg_schwartz (f : K → ℂ) (hf : f ∈ localSchwartz K) :
      negL2 ((localSchwartz_memLp (localAddHaar K) hf).toLp f) =
        (localSchwartz_memLp (localAddHaar K)
          (localSchwartz_comp_homeomorph (E := ℂ) hf (Homeomorph.neg K))).toLp
            (fun x ↦ f (-x)) := by
    rw [Lp.ext_iff]
    change (⇑((Lp.compMeasurePreserving (fun x : K ↦ -x) hmp_neg)
      ((localSchwartz_memLp (localAddHaar K) hf).toLp f))) =ᵐ[localAddHaar K] _
    filter_upwards [Lp.coeFn_compMeasurePreserving
        ((localSchwartz_memLp (localAddHaar K) hf).toLp f) hmp_neg,
      hmp_neg.quasiMeasurePreserving.ae
        (MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K) hf)),
      MemLp.coeFn_toLp (localSchwartz_memLp (localAddHaar K)
        (localSchwartz_comp_homeomorph (E := ℂ) hf (Homeomorph.neg K)))] with x h1 h2 h3
    rw [h1, Function.comp_apply, h2]
    exact h3.symm
  have hneg_invol : ∀ x : Lp ℂ 2 (localAddHaar K), negL2 (negL2 x) = x := by
    intro x
    rw [Lp.ext_iff]
    change (⇑((Lp.compMeasurePreserving (fun x : K ↦ -x) hmp_neg)
      ((Lp.compMeasurePreserving (fun x : K ↦ -x) hmp_neg) x))) =ᵐ[localAddHaar K] ⇑x
    filter_upwards [Lp.coeFn_compMeasurePreserving
        ((Lp.compMeasurePreserving (fun x : K ↦ -x) hmp_neg) x) hmp_neg,
      hmp_neg.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving x hmp_neg)] with u h1 h2
    rw [h1, Function.comp_apply, h2, Function.comp_apply, neg_neg]
  have hFF : ∀ x : Lp ℂ 2 (localAddHaar K), F (F x) = negL2 x := by
    intro x
    refine DenseRange.induction_on hS_dr x
      (isClosed_eq (F.continuous.comp F.continuous) negL2.continuous) ?_
    rintro ⟨_, f, hf, rfl⟩
    rw [hF_schwartz f hf, hF_schwartz (localFieldFT hζ hπ f) (hinv f hf).1, hneg_schwartz f hf]
    congr 1; exact (hinv f hf).2.1
  have hF_comm_neg : ∀ x : Lp ℂ 2 (localAddHaar K), F (negL2 x) = negL2 (F x) := by
    intro x
    calc F (negL2 x)
      _ = F (F (F x)) := by rw [hFF x]
      _ = negL2 (F x) := hFF (F x)
  exact
    { toLinearEquiv :=
        { toFun := F
          map_add' := F.map_add
          map_smul' := F.map_smul
          invFun := negL2.comp F
          left_inv := fun x ↦ by
            simp only [LinearIsometry.coe_comp, Function.comp_apply, hFF x, hneg_invol x]
          right_inv := fun x ↦ by
            dsimp only [LinearIsometry.coe_comp, Function.comp_apply]
            rw [hF_comm_neg (F x), hFF x, hneg_invol x] }
      norm_map' := F.norm_map }

end LocalFieldFourier

end Papers.arxiv_2110_11243
