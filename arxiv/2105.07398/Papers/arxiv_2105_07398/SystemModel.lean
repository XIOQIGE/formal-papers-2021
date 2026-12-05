module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Daniel
   Benevides da Costa, and Le-Nam Tran, "On the Secrecy Rate of Downlink NOMA in Underlay
   Spectrum Sharing with Imperfect CSI", arXiv:2105.07398 (v1),
   https://arxiv.org/abs/2105.07398. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.DeriveFintype
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# System Model and Ergodic Secrecy Rates for Downlink NOMA in Underlay Spectrum Sharing

Formalization of the system model, channel laws, instantaneous SINRs, and ergodic secrecy rate
(ESR) definitions and expectation decompositions from Sections II–III of Kumar, Flanagan, da Costa,
and Tran (`arXiv:2105.07398v1`).

## Main declarations

- **Link index & complex Gaussian law**: `LinkIndex`, `card_linkIndex`, `complexGaussianMeasure`,
  `complexGaussianMeasure_def`, `complexGaussianMeasure_apply`, `complexGaussianMeasure_one`,
  `hasLaw_norm_sq_of_complexGaussian`, `hasLaw_add_of_complexGaussian`.
- **Variances, gains, transmit power & SINRs**: `channelVariance`, `estChannelVariance`,
  `linkEstVariance`, `estGain`, `primaryMaxGain`, `transmitPower`, `strongEstGain`, `weakEstGain`,
  `strongUserSINR`, `weakUserSINR`, `eaveStrongSINR`, `eaveWeakSINR`, `hatStrongGain`,
  `hatWeakGain`, `checkWeakGain`, `hatEaveGain`, `checkEaveGain`.
- **Ergodic secrecy rates**: `strongUserESR`, `weakUserESR`, `nomaSumSecrecyRate`,
  `omaStrongUserESR`, `omaWeakUserESR`, `omaSumSecrecyRate`, `asympStrongUserESR`,
  `asympWeakUserESR`, `asympNomaSumSecrecyRate`.
- **Probabilistic laws & logarithmic decompositions**: `iIndepFun_estGain`, `hasLaw_estGain`,
  `ae_pos_estGain`, `ae_pos_primaryMaxGain`, `ae_pos_transmitPower`, `ae_le_Pmax_transmitPower`,
  `strongUserESR_eq_shifted`, `strongUserESR_eq_log_ite`, `weakUserESR_eq_shifted`,
  `weak_secrecy_ratio_lt_iff`, `weak_secrecy_integrand_eq_split`, `weakUserESR_eq_log_sub`,
  `asympStrongUserESR_eq_log_ite`, `asympWeakUserESR_eq_log_sub`, `tendsto_strongUserESR_atTop`,
  `tendsto_weakUserESR_atTop`, `tendsto_nomaSumSecrecyRate_atTop`.
- **Canonical product space & Section IV witnesses**: `CanonicalSampleSpace`,
  `canonicalChannelMeasure`, `iIndepFun_canonicalChannel`, `hasLaw_canonicalChannel`,
  `sectionIV_parameter_witness`, `sectionIV_canonical_witness`.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`, Sections II–V, Eqs. (1), (9), and (15)).

## Implementation notes

- In Eq. (15), the source writes the OMA secrecy rate with $\tilde{g}_k P$ rather than dividing by
  $1 + \sigma_\epsilon^2 P$; `omaStrongUserESR` and `omaWeakUserESR` formalize the exact compiled
  formula Eq. (15).
- In Section III, the definition of $\Xi_{\ell,\mathrm{e}}$ following Eq. (2) writes
  $\tilde{\Omega}^{-1}$ for $\tilde{\Omega}_{\mathrm{e}}^{-1}$, and Eq. (6) writes
  $\Xi_{\ell,2}$ for $\Xi_{\ell,\mathrm{e}}$ (outside the definitions formalized in this module).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2105_07398

/-! ### 1. Link Index and Complex Gaussian Channel Law -/

section ChannelLaw

/-- Communication link index in an underlay NOMA network with one near user (`near`),
one far user (`far`), one eavesdropper (`eave`), and `M` primary receivers (`primary m`). -/
inductive LinkIndex (M : ℕ) : Type
  | near | far | eave | primary (m : Fin M)
  deriving DecidableEq, Fintype, Repr

instance instNonemptyLinkIndex (M : ℕ) : Nonempty (LinkIndex M) := ⟨.near⟩

private def linkIndexEquivSum (M : ℕ) : LinkIndex M ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin M where
  toFun
    | .near => Sum.inl ()
    | .far => Sum.inr (Sum.inl ())
    | .eave => Sum.inr (Sum.inr (Sum.inl ()))
    | .primary m => Sum.inr (Sum.inr (Sum.inr m))
  invFun
    | Sum.inl () => .near
    | Sum.inr (Sum.inl ()) => .far
    | Sum.inr (Sum.inr (Sum.inl ())) => .eave
    | Sum.inr (Sum.inr (Sum.inr m)) => .primary m
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨⟩ | ⟨⟩ | m <;> rfl

/-- The link index type `LinkIndex M` has cardinality `M + 3`. -/
theorem card_linkIndex (M : ℕ) : Fintype.card (LinkIndex M) = M + 3 := by
  rw [Fintype.card_congr (linkIndexEquivSum M)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- Circularly symmetric complex Gaussian probability measure $\mathcal{CN}(0, v)$ on `ℂ`. -/
noncomputable def complexGaussianMeasure (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ))).map (fun w ↦ w 0)

theorem complexGaussianMeasure_def (v : ℝ) :
    complexGaussianMeasure v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ))).map (fun w ↦ w 0) := rfl

@[simp, grind =]
theorem complexGaussianMeasure_apply (v : ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    complexGaussianMeasure v s =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ))) ((fun w : Fin 1 → ℂ ↦ w 0) ⁻¹' s) := by
  rw [complexGaussianMeasure_def, Measure.map_apply (measurable_pi_apply 0) hs]

instance isProbabilityMeasure_complexGaussianMeasure (v : ℝ) :
    IsProbabilityMeasure (complexGaussianMeasure v) := by
  rw [complexGaussianMeasure_def]; infer_instance

/-- Unit-variance circularly symmetric complex Gaussian coincides with
`ProbabilityTheory.stdComplexGaussianMeasure`. -/
theorem complexGaussianMeasure_one :
    complexGaussianMeasure 1 = ProbabilityTheory.stdComplexGaussianMeasure := by
  rw [complexGaussianMeasure_def, stdComplexGaussianMeasure_def]
  congr 2; ext i j; fin_cases i; fin_cases j; simp

private lemma posSemidef_oneByOne_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Complex.conj_ofReal]
  · simp only [Finsupp.sum_fintype, Fin.sum_univ_one, Matrix.of_apply, Complex.star_def,
      map_zero, zero_mul, mul_zero, implies_true]
    rw [mul_right_comm, Complex.conj_mul']; norm_cast
    exact mul_nonneg (sq_nonneg _) hv

/-- The squared modulus of a $\mathcal{CN}(0, v)$ random variable with `0 < v` has exponential law
`expMeasure v⁻¹`. -/
theorem hasLaw_norm_sq_of_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {v : ℝ} (hv : 0 < v) (hh : HasLaw h (complexGaussianMeasure v) P) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (ProbabilityTheory.expMeasure v⁻¹) P := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ : Fin 1 ↦ (v : ℂ)
  have hmap : (complexGaussianMeasure v).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      ProbabilityTheory.expMeasure v⁻¹ := by
    rw [complexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun w : Fin 1 → ℂ ↦ w 0) =
        fun w : Fin 1 → ℂ ↦ ‖w 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 := by ext w; simp
    rw [hcomp, TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      0 (posSemidef_oneByOne_ofReal hv.le) 0]
    simp only [Matrix.of_apply, Complex.ofReal_re]
    simpa [one_div] using TauCeti.Probability.expMeasure_map_const_mul (r := (1 : ℝ)) hv
  exact (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
    hmap).fun_comp hh

private lemma hasLaw_finTwo_of_indep_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₁ h₂ : Ω → ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hind : ProbabilityTheory.IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (complexGaussianMeasure v₁) P)
    (hh₂ : HasLaw h₂ (complexGaussianMeasure v₂) P) :
    HasLaw (fun ω ↦ ![h₁ ω, h₂ ω])
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        (Matrix.diagonal ![(v₁ : ℂ), (v₂ : ℂ)])) P := by
  have _ : IsProbabilityMeasure P := hh₁.isProbabilityMeasure
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(Real.sqrt v₁ : ℂ), (Real.sqrt v₂ : ℂ)]
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(v₁ : ℂ), (v₂ : ℂ)]
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.zero_le_real.mpr ‹_›
  let μ₁ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) C
  have hμ_eq : μ₁.map (fun w ↦ A *ᵥ w) = μ := by
    have hcov : A * Aᴴ = C := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, C, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt, hv₁, hv₂]
    simpa [μ₁, μ, hcov] using TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin 2 → ℂ) Matrix.PosSemidef.one A 0
  have hind_w : IndepFun (fun w : Fin 2 → ℂ ↦ w 0) (fun w : Fin 2 → ℂ ↦ w 1) μ₁ := by
    rw [show μ₁ = Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) from
      properComplexGaussianMeasure_zero_one_eq_pi (Fin 2)]
    exact (iIndepFun_pi (μ := fun _ : Fin 2 ↦ stdComplexGaussianMeasure)
      (fun _ ↦ aemeasurable_id)).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hind_z : IndepFun (fun z : Fin 2 → ℂ ↦ z 0) (fun z : Fin 2 → ℂ ↦ z 1) μ := by
    have hind_A : IndepFun (fun w : Fin 2 → ℂ ↦ (A *ᵥ w) 0)
        (fun w : Fin 2 → ℂ ↦ (A *ᵥ w) 1) μ₁ := by
      convert hind_w.comp (measurable_const_mul (Real.sqrt v₁ : ℂ))
        (measurable_const_mul (Real.sqrt v₂ : ℂ)) using 1 <;>
        ext w <;> simp [A, Matrix.mulVec_diagonal]
    rw [← hμ_eq, indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (measurable_pi_apply 0) (by fun_prop),
      Measure.map_map (measurable_pi_apply 1) (by fun_prop)]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_A
  have hmarg : ∀ (k : Fin 2) (vk : ℝ), C k k = (vk : ℂ) →
      HasLaw (fun z : Fin 2 → ℂ ↦ z k) (complexGaussianMeasure vk) μ := by
    intro k vk hvk
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    have hc := TauCeti.Probability.map_comp_properComplexGaussianMeasure (0 : Fin 2 → ℂ) hC
      (fun _ : Fin 1 ↦ k)
    have hsub : C.submatrix (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ k) =
        Matrix.of fun _ _ : Fin 1 ↦ (vk : ℂ) := by ext a b; fin_cases a; fin_cases b; simp [hvk]
    have hzero : (0 : Fin 2 → ℂ) ∘ (fun _ : Fin 1 ↦ k) = 0 := rfl
    rw [hsub, hzero] at hc
    rw [complexGaussianMeasure_def, ← hc, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hmap_h := (HasLaw.mk (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ![p.1, p.2]).aemeasurable
    rfl).comp (hind.hasLaw_prod hh₁ hh₂)
  have hmap_z := (HasLaw.mk (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ![p.1, p.2]).aemeasurable
    rfl).comp (hind_z.hasLaw_prod (hmarg 0 v₁ (by simp [C])) (hmarg 1 v₂ (by simp [C])))
  have hid : ((fun p : ℂ × ℂ ↦ ![p.1, p.2]) ∘ fun z : Fin 2 → ℂ ↦ (z 0, z 1)) = id := by
    ext z i; fin_cases i <;> rfl
  have hμ_prod : ((complexGaussianMeasure v₁).prod (complexGaussianMeasure v₂)).map
      (fun p : ℂ × ℂ ↦ ![p.1, p.2]) = μ := by
    simpa [hid, Measure.map_id] using hmap_z.map_eq.symm
  exact ⟨(by fun_prop : Measurable fun p : ℂ × ℂ ↦ ![p.1, p.2]).comp_aemeasurable
    (hh₁.aemeasurable.prodMk hh₂.aemeasurable), hmap_h.map_eq.trans hμ_prod⟩

/-- Independent centered complex Gaussians add in variance: if `h₁ ~ 𝒞𝒩(0, v₁)` and
`h₂ ~ 𝒞𝒩(0, v₂)` are independent with `0 ≤ v₁, v₂`, then `h₁ + h₂ ~ 𝒞𝒩(0, v₁ + v₂)`. -/
theorem hasLaw_add_of_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₁ h₂ : Ω → ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hind : ProbabilityTheory.IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (complexGaussianMeasure v₁) P)
    (hh₂ : HasLaw h₂ (complexGaussianMeasure v₂) P) :
    HasLaw (fun ω ↦ h₁ ω + h₂ ω) (complexGaussianMeasure (v₁ + v₂)) P := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(v₁ : ℂ), (v₂ : ℂ)]
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.zero_le_real.mpr ‹_›
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hL_aff := (hasLaw_finTwo_of_indep_complexGaussian hv₁ hv₂ hind hh₁ hh₂)
    |>.affine_properComplexGaussianMeasure hC L 0
  have hL_cov : L * C * Lᴴ = Matrix.of fun _ _ : Fin 1 ↦ ((v₁ + v₂ : ℝ) : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [L, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hL_mean : L *ᵥ (0 : Fin 2 → ℂ) + 0 = 0 := by ext i; fin_cases i; simp
  rw [hL_cov, hL_mean] at hL_aff
  refine ((HasLaw.mk (measurable_pi_apply (0 : Fin 1)).aemeasurable
    (complexGaussianMeasure_def (v₁ + v₂)).symm).comp hL_aff).congr (ae_of_all P fun ω ↦ ?_)
  rw [Function.comp_apply, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  change h₁ ω + h₂ ω = 1 * h₁ ω + 1 * h₂ ω
  ring

end ChannelLaw

/-! ### 2. Channel Variances, Gains, Transmit Power, SINRs, and Ergodic Secrecy Rates -/

section SystemDefinitions

variable {M : ℕ} {Ω : Type*}

/-- Channel fading variance $\Omega_i = d_i^{-\alpha}$. -/
noncomputable def channelVariance (d alpha : ℝ) : ℝ := d ^ (-alpha)
theorem channelVariance_def (d alpha : ℝ) : channelVariance d alpha = d ^ (-alpha) := rfl
@[simp, grind =]
theorem channelVariance_apply (d alpha : ℝ) : channelVariance d alpha = d ^ (-alpha) := rfl

/-- Estimated channel fading variance $\tilde{\Omega}_i = d_i^{-\alpha} - \sigma_\epsilon^2$. -/
noncomputable def estChannelVariance (d alpha sigmaSq : ℝ) : ℝ := d ^ (-alpha) - sigmaSq
theorem estChannelVariance_def (d alpha sigmaSq : ℝ) :
    estChannelVariance d alpha sigmaSq = d ^ (-alpha) - sigmaSq := rfl
@[simp, grind =]
theorem estChannelVariance_apply (d alpha sigmaSq : ℝ) :
    estChannelVariance d alpha sigmaSq = d ^ (-alpha) - sigmaSq := rfl

/-- Link-indexed estimated channel variances $\tilde{\Omega}_i$ across `i : LinkIndex M`. -/
noncomputable def linkEstVariance (dN dF dE : ℝ) (dPR : Fin M → ℝ) (alpha sigmaSq : ℝ) :
    LinkIndex M → ℝ
  | .near => estChannelVariance dN alpha sigmaSq
  | .far => estChannelVariance dF alpha sigmaSq
  | .eave => estChannelVariance dE alpha sigmaSq
  | .primary m => estChannelVariance (dPR m) alpha sigmaSq
theorem linkEstVariance_def (dN dF dE : ℝ) (dPR : Fin M → ℝ) (alpha sigmaSq : ℝ) :
    linkEstVariance dN dF dE dPR alpha sigmaSq = fun i ↦ match i with
      | .near => estChannelVariance dN alpha sigmaSq
      | .far => estChannelVariance dF alpha sigmaSq
      | .eave => estChannelVariance dE alpha sigmaSq
      | .primary m => estChannelVariance (dPR m) alpha sigmaSq := by
  ext i; cases i <;> rfl
@[simp, grind =]
theorem linkEstVariance_apply (dN dF dE : ℝ) (dPR : Fin M → ℝ) (alpha sigmaSq : ℝ)
    (i : LinkIndex M) :
    linkEstVariance dN dF dE dPR alpha sigmaSq i = match i with
      | .near => dN ^ (-alpha) - sigmaSq
      | .far => dF ^ (-alpha) - sigmaSq
      | .eave => dE ^ (-alpha) - sigmaSq
      | .primary m => dPR m ^ (-alpha) - sigmaSq := by
  cases i <;> rfl

/-- Estimated channel gain $\tilde{g}_i = |\tilde{h}_i|^2$ on link `i`. -/
noncomputable def estGain (hTilde : LinkIndex M → Ω → ℂ) (i : LinkIndex M) (ω : Ω) : ℝ :=
  ‖hTilde i ω‖ ^ 2
theorem estGain_def (hTilde : LinkIndex M → Ω → ℂ) (i : LinkIndex M) :
    estGain hTilde i = fun ω ↦ ‖hTilde i ω‖ ^ 2 := rfl
@[simp, grind =]
theorem estGain_apply (hTilde : LinkIndex M → Ω → ℂ) (i : LinkIndex M) (ω : Ω) :
    estGain hTilde i ω = ‖hTilde i ω‖ ^ 2 := rfl

/-- Maximum estimated channel gain $\tilde{g}_{\mathrm{p}} = \max_m \tilde{g}_m$ across PRs. -/
noncomputable def primaryMaxGain (hM : 1 ≤ M) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦ estGain hTilde (.primary m) ω
theorem primaryMaxGain_def (hM : 1 ≤ M) (hTilde : LinkIndex M → Ω → ℂ) :
    primaryMaxGain hM hTilde = fun ω ↦
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        estGain hTilde (.primary m) ω := rfl
@[simp, grind =]
theorem primaryMaxGain_apply (hM : 1 ≤ M) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    primaryMaxGain hM hTilde ω =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2 := rfl

/-- Instantaneous transmit power $P = \min\{P_{\max}, I_{\mathrm{p}} / \tilde{g}_{\mathrm{p}}\}$. -/
noncomputable def transmitPower (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ)
    (ω : Ω) : ℝ :=
  min Pmax (Ip / primaryMaxGain hM hTilde ω)
theorem transmitPower_def (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    transmitPower hM Pmax Ip hTilde = fun ω ↦ min Pmax (Ip / primaryMaxGain hM hTilde ω) := rfl
@[simp, grind =]
theorem transmitPower_apply (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    transmitPower hM Pmax Ip hTilde ω =
      min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2)) := rfl

/-- Strong user estimated gain $\tilde{g}_{\mathrm{s}} = \max(\tilde{g}_{\mathrm{n}},
\tilde{g}_{\mathrm{f}})$. -/
noncomputable def strongEstGain (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  max (estGain hTilde .near ω) (estGain hTilde .far ω)
theorem strongEstGain_def (hTilde : LinkIndex M → Ω → ℂ) :
    strongEstGain hTilde = fun ω ↦ max (estGain hTilde .near ω) (estGain hTilde .far ω) := rfl
@[simp, grind =]
theorem strongEstGain_apply (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    strongEstGain hTilde ω = max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) := rfl

/-- Weak user estimated gain $\tilde{g}_{\mathrm{w}} = \min(\tilde{g}_{\mathrm{n}},
\tilde{g}_{\mathrm{f}})$. -/
noncomputable def weakEstGain (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  min (estGain hTilde .near ω) (estGain hTilde .far ω)
theorem weakEstGain_def (hTilde : LinkIndex M → Ω → ℂ) :
    weakEstGain hTilde = fun ω ↦ min (estGain hTilde .near ω) (estGain hTilde .far ω) := rfl
@[simp, grind =]
theorem weakEstGain_apply (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    weakEstGain hTilde ω = min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) := rfl

/-- Strong-user post-SIC SINR $\gamma_{\mathrm{s}} = \frac{a_{\mathrm{s}} \tilde{g}_{\mathrm{s}}
P}{1 + \sigma_\epsilon^2 P}$. -/
noncomputable def strongUserSINR (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  (aS * strongEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
    (1 + sigmaSq * transmitPower hM Pmax Ip hTilde ω)
theorem strongUserSINR_def (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    strongUserSINR hM Pmax Ip sigmaSq aS hTilde = fun ω ↦
      (aS * strongEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + sigmaSq * transmitPower hM Pmax Ip hTilde ω) := rfl
@[simp, grind =]
theorem strongUserSINR_apply (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    strongUserSINR hM Pmax Ip sigmaSq aS hTilde ω =
      let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2))
      (aS * max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) * p) / (1 + sigmaSq * p) := rfl

/-- Weak-user SINR $\gamma_{\mathrm{w}} = \frac{a_{\mathrm{w}} \tilde{g}_{\mathrm{w}} P}{1 +
a_{\mathrm{s}} \tilde{g}_{\mathrm{w}} P + \sigma_\epsilon^2 P}$. -/
noncomputable def weakUserSINR (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  (aW * weakEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
    (1 + aS * weakEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω +
      sigmaSq * transmitPower hM Pmax Ip hTilde ω)
theorem weakUserSINR_def (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    weakUserSINR hM Pmax Ip sigmaSq aS aW hTilde = fun ω ↦
      (aW * weakEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + aS * weakEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω +
          sigmaSq * transmitPower hM Pmax Ip hTilde ω) := rfl
@[simp, grind =]
theorem weakUserSINR_apply (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    weakUserSINR hM Pmax Ip sigmaSq aS aW hTilde ω =
      let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2))
      let gw := min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2)
      (aW * gw * p) / (1 + aS * gw * p + sigmaSq * p) := rfl

/-- Eavesdropper SINR $\gamma_{\mathrm{e,s}} = \frac{a_{\mathrm{s}} \tilde{g}_{\mathrm{e}} P}{1
+ \sigma_\epsilon^2 P}$ when decoding the strong user. -/
noncomputable def eaveStrongSINR (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  (aS * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω) /
    (1 + sigmaSq * transmitPower hM Pmax Ip hTilde ω)
theorem eaveStrongSINR_def (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    eaveStrongSINR hM Pmax Ip sigmaSq aS hTilde = fun ω ↦
      (aS * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + sigmaSq * transmitPower hM Pmax Ip hTilde ω) := rfl
@[simp, grind =]
theorem eaveStrongSINR_apply (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    eaveStrongSINR hM Pmax Ip sigmaSq aS hTilde ω =
      let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2))
      (aS * ‖hTilde .eave ω‖ ^ 2 * p) / (1 + sigmaSq * p) := rfl

/-- Eavesdropper SINR $\gamma_{\mathrm{e,w}} = \frac{a_{\mathrm{w}} \tilde{g}_{\mathrm{e}} P}{1
+ a_{\mathrm{s}} \tilde{g}_{\mathrm{e}} P + \sigma_\epsilon^2 P}$ when decoding the weak user. -/
noncomputable def eaveWeakSINR (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  (aW * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω) /
    (1 + aS * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω +
      sigmaSq * transmitPower hM Pmax Ip hTilde ω)
theorem eaveWeakSINR_def (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    eaveWeakSINR hM Pmax Ip sigmaSq aS aW hTilde = fun ω ↦
      (aW * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + aS * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω +
          sigmaSq * transmitPower hM Pmax Ip hTilde ω) := rfl
@[simp, grind =]
theorem eaveWeakSINR_apply (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    eaveWeakSINR hM Pmax Ip sigmaSq aS aW hTilde ω =
      let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
        ‖hTilde (.primary m) ω‖ ^ 2))
      (aW * ‖hTilde .eave ω‖ ^ 2 * p) / (1 + aS * ‖hTilde .eave ω‖ ^ 2 * p + sigmaSq * p) := rfl

/-- Shifted strong-user effective gain $\hat{g}_{\mathrm{s}} = \sigma_\epsilon^2 +
a_{\mathrm{s}} \tilde{g}_{\mathrm{s}}$. -/
noncomputable def hatStrongGain (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  sigmaSq + aS * strongEstGain hTilde ω
theorem hatStrongGain_def (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    hatStrongGain sigmaSq aS hTilde = fun ω ↦ sigmaSq + aS * strongEstGain hTilde ω := rfl
@[simp, grind =]
theorem hatStrongGain_apply (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    hatStrongGain sigmaSq aS hTilde ω =
      sigmaSq + aS * max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) := rfl

/-- Shifted weak-user effective gain $\hat{g}_{\mathrm{w}} = \sigma_\epsilon^2 +
a_{\mathrm{s}} \tilde{g}_{\mathrm{w}}$. -/
noncomputable def hatWeakGain (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  sigmaSq + aS * weakEstGain hTilde ω
theorem hatWeakGain_def (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    hatWeakGain sigmaSq aS hTilde = fun ω ↦ sigmaSq + aS * weakEstGain hTilde ω := rfl
@[simp, grind =]
theorem hatWeakGain_apply (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    hatWeakGain sigmaSq aS hTilde ω =
      sigmaSq + aS * min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) := rfl

/-- Checked weak-user effective gain $\check{g}_{\mathrm{w}} = \sigma_\epsilon^2 +
\tilde{g}_{\mathrm{w}}$. -/
noncomputable def checkWeakGain (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  sigmaSq + weakEstGain hTilde ω
theorem checkWeakGain_def (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    checkWeakGain sigmaSq hTilde = fun ω ↦ sigmaSq + weakEstGain hTilde ω := rfl
@[simp, grind =]
theorem checkWeakGain_apply (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    checkWeakGain sigmaSq hTilde ω =
      sigmaSq + min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) := rfl

/-- Shifted eavesdropper effective gain $\hat{g}_{\mathrm{e}} = \sigma_\epsilon^2 +
a_{\mathrm{s}} \tilde{g}_{\mathrm{e}}$. -/
noncomputable def hatEaveGain (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  sigmaSq + aS * estGain hTilde .eave ω
theorem hatEaveGain_def (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    hatEaveGain sigmaSq aS hTilde = fun ω ↦ sigmaSq + aS * estGain hTilde .eave ω := rfl
@[simp, grind =]
theorem hatEaveGain_apply (sigmaSq aS : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    hatEaveGain sigmaSq aS hTilde ω = sigmaSq + aS * ‖hTilde .eave ω‖ ^ 2 := rfl

/-- Checked eavesdropper effective gain $\check{g}_{\mathrm{e}} = \sigma_\epsilon^2 +
\tilde{g}_{\mathrm{e}}$. -/
noncomputable def checkEaveGain (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) : ℝ :=
  sigmaSq + estGain hTilde .eave ω
theorem checkEaveGain_def (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    checkEaveGain sigmaSq hTilde = fun ω ↦ sigmaSq + estGain hTilde .eave ω := rfl
@[simp, grind =]
theorem checkEaveGain_apply (sigmaSq : ℝ) (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    checkEaveGain sigmaSq hTilde ω = sigmaSq + ‖hTilde .eave ω‖ ^ 2 := rfl

section SecrecyRates

variable [MeasurableSpace Ω]

/-- Ergodic secrecy rate $\bar{R}_{\mathrm{s}}$ of the strong NOMA user (Eq. (1)). -/
noncomputable def strongUserESR (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, max (Real.logb 2 (1 + strongUserSINR hM Pmax Ip sigmaSq aS hTilde ω) -
    Real.logb 2 (1 + eaveStrongSINR hM Pmax Ip sigmaSq aS hTilde ω)) 0 ∂P
theorem strongUserESR_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      ∫ ω, max (Real.logb 2 (1 + strongUserSINR hM Pmax Ip sigmaSq aS hTilde ω) -
        Real.logb 2 (1 + eaveStrongSINR hM Pmax Ip sigmaSq aS hTilde ω)) 0 ∂P := rfl
@[simp, grind =]
theorem strongUserESR_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      ∫ ω,
        let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
          ‖hTilde (.primary m) ω‖ ^ 2))
        max (Real.logb 2 (1 + (aS * max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) * p) /
            (1 + sigmaSq * p)) -
          Real.logb 2 (1 + (aS * ‖hTilde .eave ω‖ ^ 2 * p) / (1 + sigmaSq * p))) 0 ∂P := rfl

/-- Ergodic secrecy rate $\bar{R}_{\mathrm{w}}$ of the weak NOMA user (Eq. (9)). -/
noncomputable def weakUserESR (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, max (Real.logb 2 (1 + weakUserSINR hM Pmax Ip sigmaSq aS aW hTilde ω) -
    Real.logb 2 (1 + eaveWeakSINR hM Pmax Ip sigmaSq aS aW hTilde ω)) 0 ∂P
theorem weakUserESR_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      ∫ ω, max (Real.logb 2 (1 + weakUserSINR hM Pmax Ip sigmaSq aS aW hTilde ω) -
        Real.logb 2 (1 + eaveWeakSINR hM Pmax Ip sigmaSq aS aW hTilde ω)) 0 ∂P := rfl
@[simp, grind =]
theorem weakUserESR_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      ∫ ω,
        let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
          ‖hTilde (.primary m) ω‖ ^ 2))
        let gw := min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2)
        max (Real.logb 2 (1 + (aW * gw * p) / (1 + aS * gw * p + sigmaSq * p)) -
          Real.logb 2 (1 + (aW * ‖hTilde .eave ω‖ ^ 2 * p) /
            (1 + aS * ‖hTilde .eave ω‖ ^ 2 * p + sigmaSq * p))) 0 ∂P := rfl

/-- Ergodic sum secrecy rate $\bar{R}_{\mathrm{sum}} = \bar{R}_{\mathrm{s}} +
\bar{R}_{\mathrm{w}}$ of the downlink NOMA system. -/
noncomputable def nomaSumSecrecyRate (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  strongUserESR P hM Pmax Ip sigmaSq aS hTilde + weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde
theorem nomaSumSecrecyRate_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde =
      strongUserESR P hM Pmax Ip sigmaSq aS hTilde +
        weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde := rfl
@[simp, grind =]
theorem nomaSumSecrecyRate_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde =
      strongUserESR P hM Pmax Ip sigmaSq aS hTilde +
        weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde := rfl

/-- Ergodic secrecy rate $\bar{R}_{\mathrm{s,OMA}}$ of the strong user in OMA
(Eq. (15)). -/
noncomputable def omaStrongUserESR (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * max (Real.logb 2 ((1 + strongEstGain hTilde ω *
    transmitPower hM Pmax Ip hTilde ω) /
    (1 + estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P
theorem omaStrongUserESR_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaStrongUserESR P hM Pmax Ip hTilde =
      ∫ ω, (1 / 2 : ℝ) * max (Real.logb 2 ((1 + strongEstGain hTilde ω *
        transmitPower hM Pmax Ip hTilde ω) /
        (1 + estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P := rfl
@[simp, grind =]
theorem omaStrongUserESR_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaStrongUserESR P hM Pmax Ip hTilde =
      ∫ ω,
        let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
          ‖hTilde (.primary m) ω‖ ^ 2))
        (1 / 2 : ℝ) * max (Real.logb 2 ((1 + max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) *
          p) / (1 + ‖hTilde .eave ω‖ ^ 2 * p))) 0 ∂P := rfl

/-- Ergodic secrecy rate $\bar{R}_{\mathrm{w,OMA}}$ of the weak user in OMA
(Eq. (15)). -/
noncomputable def omaWeakUserESR (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * max (Real.logb 2 ((1 + weakEstGain hTilde ω *
    transmitPower hM Pmax Ip hTilde ω) /
    (1 + estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P
theorem omaWeakUserESR_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaWeakUserESR P hM Pmax Ip hTilde =
      ∫ ω, (1 / 2 : ℝ) * max (Real.logb 2 ((1 + weakEstGain hTilde ω *
        transmitPower hM Pmax Ip hTilde ω) /
        (1 + estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P := rfl
@[simp, grind =]
theorem omaWeakUserESR_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaWeakUserESR P hM Pmax Ip hTilde =
      ∫ ω,
        let p := min Pmax (Ip / (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M ↦
          ‖hTilde (.primary m) ω‖ ^ 2))
        (1 / 2 : ℝ) * max (Real.logb 2 ((1 + min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) *
          p) / (1 + ‖hTilde .eave ω‖ ^ 2 * p))) 0 ∂P := rfl

/-- Ergodic sum secrecy rate $\bar{R}_{\mathrm{sum,OMA}} = \bar{R}_{\mathrm{s,OMA}} +
\bar{R}_{\mathrm{w,OMA}}$ (Eq. (15)). -/
noncomputable def omaSumSecrecyRate (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  omaStrongUserESR P hM Pmax Ip hTilde + omaWeakUserESR P hM Pmax Ip hTilde
theorem omaSumSecrecyRate_def (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaSumSecrecyRate P hM Pmax Ip hTilde =
      omaStrongUserESR P hM Pmax Ip hTilde + omaWeakUserESR P hM Pmax Ip hTilde := rfl
@[simp, grind =]
theorem omaSumSecrecyRate_apply (P : Measure Ω) (hM : 1 ≤ M) (Pmax Ip : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    omaSumSecrecyRate P hM Pmax Ip hTilde =
      omaStrongUserESR P hM Pmax Ip hTilde + omaWeakUserESR P hM Pmax Ip hTilde := rfl

/-- Asymptotic ($I_{\mathrm{p}} \to \infty$, $P = P_{\max}$) strong-user ESR. -/
noncomputable def asympStrongUserESR (P : Measure Ω) (Pmax sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, max
    (Real.logb 2 (1 + (aS * strongEstGain hTilde ω * Pmax) / (1 + sigmaSq * Pmax)) -
      Real.logb 2 (1 + (aS * estGain hTilde .eave ω * Pmax) / (1 + sigmaSq * Pmax))) 0 ∂P
theorem asympStrongUserESR_def (P : Measure Ω) (Pmax sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympStrongUserESR P Pmax sigmaSq aS hTilde =
      ∫ ω, max
        (Real.logb 2 (1 + (aS * strongEstGain hTilde ω * Pmax) / (1 + sigmaSq * Pmax)) -
          Real.logb 2 (1 + (aS * estGain hTilde .eave ω * Pmax) / (1 + sigmaSq * Pmax))) 0 ∂P :=
  rfl
@[simp, grind =]
theorem asympStrongUserESR_apply (P : Measure Ω) (Pmax sigmaSq aS : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympStrongUserESR P Pmax sigmaSq aS hTilde =
      ∫ ω, max
        (Real.logb 2 (1 + (aS * max (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2) * Pmax) /
            (1 + sigmaSq * Pmax)) -
          Real.logb 2 (1 + (aS * ‖hTilde .eave ω‖ ^ 2 * Pmax) / (1 + sigmaSq * Pmax))) 0 ∂P :=
  rfl

/-- Asymptotic ($I_{\mathrm{p}} \to \infty$, $P = P_{\max}$) weak-user ESR. -/
noncomputable def asympWeakUserESR (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  ∫ ω, max
    (Real.logb 2 (1 + (aW * weakEstGain hTilde ω * Pmax) /
        (1 + aS * weakEstGain hTilde ω * Pmax + sigmaSq * Pmax)) -
      Real.logb 2 (1 + (aW * estGain hTilde .eave ω * Pmax) /
        (1 + aS * estGain hTilde .eave ω * Pmax + sigmaSq * Pmax))) 0 ∂P
theorem asympWeakUserESR_def (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      ∫ ω, max
        (Real.logb 2 (1 + (aW * weakEstGain hTilde ω * Pmax) /
            (1 + aS * weakEstGain hTilde ω * Pmax + sigmaSq * Pmax)) -
          Real.logb 2 (1 + (aW * estGain hTilde .eave ω * Pmax) /
            (1 + aS * estGain hTilde .eave ω * Pmax + sigmaSq * Pmax))) 0 ∂P := rfl
@[simp, grind =]
theorem asympWeakUserESR_apply (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      ∫ ω,
        let gw := min (‖hTilde .near ω‖ ^ 2) (‖hTilde .far ω‖ ^ 2)
        max (Real.logb 2 (1 + (aW * gw * Pmax) / (1 + aS * gw * Pmax + sigmaSq * Pmax)) -
          Real.logb 2 (1 + (aW * ‖hTilde .eave ω‖ ^ 2 * Pmax) /
            (1 + aS * ‖hTilde .eave ω‖ ^ 2 * Pmax + sigmaSq * Pmax))) 0 ∂P := rfl

/-- Asymptotic ($I_{\mathrm{p}} \to \infty$, $P = P_{\max}$) NOMA ergodic sum secrecy rate. -/
noncomputable def asympNomaSumSecrecyRate (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) : ℝ :=
  asympStrongUserESR P Pmax sigmaSq aS hTilde + asympWeakUserESR P Pmax sigmaSq aS aW hTilde
theorem asympNomaSumSecrecyRate_def (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde =
      asympStrongUserESR P Pmax sigmaSq aS hTilde +
        asympWeakUserESR P Pmax sigmaSq aS aW hTilde := rfl
@[simp, grind =]
theorem asympNomaSumSecrecyRate_apply (P : Measure Ω) (Pmax sigmaSq aS aW : ℝ)
    (hTilde : LinkIndex M → Ω → ℂ) :
    asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde =
      asympStrongUserESR P Pmax sigmaSq aS hTilde +
        asympWeakUserESR P Pmax sigmaSq aS aW hTilde := rfl

end SecrecyRates

end SystemDefinitions

/-! ### 3. Probabilistic Laws, Positivity, and Logarithmic Decompositions -/

section Identities

variable {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent estimated complex channel coefficients induce mutually independent estimated
channel gains `estGain hTilde`. -/
theorem iIndepFun_estGain {hTilde : LinkIndex M → Ω → ℂ} (hind : iIndepFun hTilde P) :
    iIndepFun (estGain hTilde) P :=
  hind.comp (fun (_ : LinkIndex M) (z : ℂ) ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)

/-- Each link's estimated channel gain `estGain hTilde i` has exponential law
`expMeasure (v i)⁻¹` when `hTilde i ~ 𝒞𝒩(0, v i)` with `0 < v i`. -/
theorem hasLaw_estGain {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (i : LinkIndex M) :
    HasLaw (estGain hTilde i) (ProbabilityTheory.expMeasure (v i)⁻¹) P :=
  hasLaw_norm_sq_of_complexGaussian (hv i) (hlaw i)

/-- Every estimated link gain `estGain hTilde i` is almost surely strictly positive. -/
theorem ae_pos_estGain {v : ℝ} (hv : 0 < v) {hTilde : LinkIndex M → Ω → ℂ}
    {i : LinkIndex M} (hlaw : HasLaw (hTilde i) (complexGaussianMeasure v) P) :
    ∀ᵐ ω ∂P, 0 < estGain hTilde i ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_norm_sq_of_complexGaussian hv hlaw)

/-- The primary maximum gain `primaryMaxGain hM hTilde` is almost surely strictly positive. -/
theorem ae_pos_primaryMaxGain (hM : 1 ≤ M) {v : Fin M → ℝ} (hv : ∀ m, 0 < v m)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ m, HasLaw (hTilde (.primary m)) (complexGaussianMeasure (v m)) P) :
    ∀ᵐ ω ∂P, 0 < primaryMaxGain hM hTilde ω := by
  filter_upwards [ae_pos_estGain (hv ⟨0, hM⟩) (hlaw ⟨0, hM⟩)] with ω hω
  exact lt_of_lt_of_le hω (Finset.le_sup' (fun m : Fin M ↦ estGain hTilde (.primary m) ω)
    (Finset.mem_univ ⟨0, hM⟩))

/-- The instantaneous transmit power `transmitPower hM Pmax Ip hTilde` is almost surely strictly
positive when `0 < Pmax`, `0 < Ip`, and all primary links have positive variance. -/
theorem ae_pos_transmitPower (hM : 1 ≤ M) {Pmax Ip : ℝ} (hPmax : 0 < Pmax) (hIp : 0 < Ip)
    {v : Fin M → ℝ} (hv : ∀ m, 0 < v m) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ m, HasLaw (hTilde (.primary m)) (complexGaussianMeasure (v m)) P) :
    ∀ᵐ ω ∂P, 0 < transmitPower hM Pmax Ip hTilde ω := by
  filter_upwards [ae_pos_primaryMaxGain hM hv hlaw] with ω hgp
  rw [transmitPower_def]; exact lt_min hPmax (div_pos hIp hgp)

omit [MeasurableSpace Ω] in
private lemma transmitPower_nonneg (hM : 1 ≤ M) {Pmax Ip : ℝ} (hPmax : 0 ≤ Pmax) (hIp : 0 ≤ Ip)
    (hTilde : LinkIndex M → Ω → ℂ) (ω : Ω) :
    0 ≤ transmitPower hM Pmax Ip hTilde ω := by
  rw [transmitPower_def]
  have hgp : 0 ≤ primaryMaxGain hM hTilde ω :=
    le_trans (sq_nonneg _) (Finset.le_sup' (fun m : Fin M ↦ estGain hTilde (.primary m) ω)
      (Finset.mem_univ ⟨0, hM⟩))
  exact le_min hPmax (div_nonneg hIp hgp)

/-- The instantaneous transmit power `transmitPower hM Pmax Ip hTilde` is bounded above by `Pmax`
almost surely under `P`. -/
theorem ae_le_Pmax_transmitPower (hM : 1 ≤ M) (Pmax Ip : ℝ) (hTilde : LinkIndex M → Ω → ℂ) :
    ∀ᵐ ω ∂P, transmitPower hM Pmax Ip hTilde ω ≤ Pmax :=
  ae_of_all P fun _ ↦ min_le_left _ _

private lemma logb_two_sub_nonneg {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    0 ≤ Real.logb 2 A - Real.logb 2 B := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]; rw [← sub_div]
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hB hBA)) hlog2.le

private lemma logb_two_sub_nonpos {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Real.logb 2 A - Real.logb 2 B ≤ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]; rw [← sub_div]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hA hAB)) hlog2.le

private lemma strong_sinr_log_sub_eq {sigmaSq aS gS gE pwr : ℝ} (hsigma : 0 ≤ sigmaSq)
    (haS : 0 ≤ aS) (hgS : 0 ≤ gS) (hgE : 0 ≤ gE) (hpwr : 0 ≤ pwr) :
    Real.logb 2 (1 + (aS * gS * pwr) / (1 + sigmaSq * pwr)) -
        Real.logb 2 (1 + (aS * gE * pwr) / (1 + sigmaSq * pwr)) =
      Real.logb 2 (1 + (sigmaSq + aS * gS) * pwr) -
        Real.logb 2 (1 + (sigmaSq + aS * gE) * pwr) := by
  have hd : 0 < 1 + sigmaSq * pwr := by positivity
  have hs : 0 < 1 + (sigmaSq + aS * gS) * pwr := by positivity
  have he : 0 < 1 + (sigmaSq + aS * gE) * pwr := by positivity
  have h1 : 1 + (aS * gS * pwr) / (1 + sigmaSq * pwr) =
      (1 + (sigmaSq + aS * gS) * pwr) / (1 + sigmaSq * pwr) := by field_simp; ring
  have h2 : 1 + (aS * gE * pwr) / (1 + sigmaSq * pwr) =
      (1 + (sigmaSq + aS * gE) * pwr) / (1 + sigmaSq * pwr) := by field_simp; ring
  rw [h1, h2, Real.logb_div hs.ne' hd.ne', Real.logb_div he.ne' hd.ne']; ring

private lemma strong_max_logb_eq_ite {gHatS gHatE pwr : ℝ} (hgS : 0 ≤ gHatS) (hgE : 0 ≤ gHatE)
    (hpwr : 0 ≤ pwr) :
    max (Real.logb 2 (1 + gHatS * pwr) - Real.logb 2 (1 + gHatE * pwr)) 0 =
      (Real.log 2)⁻¹ * (if gHatE < gHatS then
        Real.log (1 + gHatS * pwr) - Real.log (1 + gHatE * pwr) else 0) := by
  rcases eq_or_lt_of_le hpwr with rfl | hpwr_pos
  · simp
  · have hs : 0 < 1 + gHatS * pwr := by positivity
    have he : 0 < 1 + gHatE * pwr := by positivity
    by_cases hlt : gHatE < gHatS
    · rw [ite_eq_left hlt, max_eq_left (logb_two_sub_nonneg he (by nlinarith))]
      simp only [Real.logb]; ring
    · rw [ite_eq_right hlt,
        max_eq_right (logb_two_sub_nonpos hs (by nlinarith [not_lt.mp hlt])), mul_zero]

/-- Shifted-gain representation of the strong user's ergodic secrecy rate $\bar{R}_{\mathrm{s}}$
(Eq. (1)). -/
theorem strongUserESR_eq_shifted (hM : 1 ≤ M) {Pmax Ip sigmaSq aS : ℝ} (hPmax : 0 ≤ Pmax)
    (hIp : 0 ≤ Ip) (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS)
    (hTilde : LinkIndex M → Ω → ℂ) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      ∫ ω, max (Real.logb 2 (1 + hatStrongGain sigmaSq aS hTilde ω *
          transmitPower hM Pmax Ip hTilde ω) -
        Real.logb 2 (1 + hatEaveGain sigmaSq aS hTilde ω *
          transmitPower hM Pmax Ip hTilde ω)) 0 ∂P := by
  rw [strongUserESR_def]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [strongUserSINR_def, eaveStrongSINR_def, hatStrongGain_def, hatEaveGain_def]
  exact congrArg (max · 0) (strong_sinr_log_sub_eq hsigma haS (le_max_of_le_left (sq_nonneg _))
    (sq_nonneg _) (transmitPower_nonneg hM hPmax hIp hTilde ω))

/-- Logarithmic indicator expectation formula for the strong user's ergodic secrecy rate
$\bar{R}_{\mathrm{s}}$. -/
theorem strongUserESR_eq_log_ite (hM : 1 ≤ M) {Pmax Ip sigmaSq aS : ℝ} (hPmax : 0 ≤ Pmax)
    (hIp : 0 ≤ Ip) (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS)
    (hTilde : LinkIndex M → Ω → ℂ) :
    strongUserESR P hM Pmax Ip sigmaSq aS hTilde =
      (Real.log 2)⁻¹ * ∫ ω, (if hatEaveGain sigmaSq aS hTilde ω <
          hatStrongGain sigmaSq aS hTilde ω then
        Real.log (1 + hatStrongGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω) -
          Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω)
      else 0) ∂P := by
  rw [strongUserESR_eq_shifted hM hPmax hIp hsigma haS hTilde, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  exact strong_max_logb_eq_ite
    (add_nonneg hsigma (mul_nonneg haS (le_max_of_le_left (sq_nonneg _))))
    (add_nonneg hsigma (mul_nonneg haS (sq_nonneg _)))
    (transmitPower_nonneg hM hPmax hIp hTilde ω)

private lemma weak_sinr_log_sub_eq {sigmaSq aS aW gW gE pwr : ℝ} (hsigma : 0 ≤ sigmaSq)
    (haS : 0 ≤ aS) (ha_sum : aS + aW = 1) (hgW : 0 ≤ gW) (hgE : 0 ≤ gE) (hpwr : 0 ≤ pwr) :
    Real.logb 2 (1 + (aW * gW * pwr) / (1 + aS * gW * pwr + sigmaSq * pwr)) -
        Real.logb 2 (1 + (aW * gE * pwr) / (1 + aS * gE * pwr + sigmaSq * pwr)) =
      Real.logb 2 ((1 + (sigmaSq + gW) * pwr) / (1 + (sigmaSq + aS * gW) * pwr)) -
        Real.logb 2 ((1 + (sigmaSq + gE) * pwr) / (1 + (sigmaSq + aS * gE) * pwr)) := by
  have hdW : 1 + aS * gW * pwr + sigmaSq * pwr ≠ 0 := by positivity
  have hdE : 1 + aS * gE * pwr + sigmaSq * pwr ≠ 0 := by positivity
  have ha1 : aW = 1 - aS := by linarith
  have h1 : 1 + (aW * gW * pwr) / (1 + aS * gW * pwr + sigmaSq * pwr) =
      (1 + (sigmaSq + gW) * pwr) / (1 + (sigmaSq + aS * gW) * pwr) := by
    field_simp; rw [ha1]; ring
  have h2 : 1 + (aW * gE * pwr) / (1 + aS * gE * pwr + sigmaSq * pwr) =
      (1 + (sigmaSq + gE) * pwr) / (1 + (sigmaSq + aS * gE) * pwr) := by
    field_simp; rw [ha1]; ring
  rw [h1, h2]

/-- Shifted-gain representation of the weak user's ergodic secrecy rate $\bar{R}_{\mathrm{w}}$
(Eq. (9)). -/
theorem weakUserESR_eq_shifted (hM : 1 ≤ M) {Pmax Ip sigmaSq aS aW : ℝ} (hPmax : 0 ≤ Pmax)
    (hIp : 0 ≤ Ip) (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) (ha_sum : aS + aW = 1)
    (hTilde : LinkIndex M → Ω → ℂ) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      ∫ ω, max
        (Real.logb 2 ((1 + checkWeakGain sigmaSq hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + hatWeakGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω)) -
          Real.logb 2 ((1 + checkEaveGain sigmaSq hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + hatEaveGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P := by
  rw [weakUserESR_def]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [weakUserSINR_def, eaveWeakSINR_def, checkWeakGain_def, hatWeakGain_def, checkEaveGain_def,
    hatEaveGain_def]
  exact congrArg (max · 0) (weak_sinr_log_sub_eq hsigma haS ha_sum
    (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    (transmitPower_nonneg hM hPmax hIp hTilde ω))

/-- Monotonicity equivalence for the weak-user ratio in `gW` versus `gE`. -/
theorem weak_secrecy_ratio_lt_iff {P aS aW sigmaSq gW gE : ℝ} (hP : 0 < P) (haW : 0 < aW)
    (ha_sum : aS + aW = 1) (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) (hgW : 0 ≤ gW) (hgE : 0 ≤ gE) :
    (1 + (sigmaSq + gE) * P) / (1 + (sigmaSq + aS * gE) * P) <
        (1 + (sigmaSq + gW) * P) / (1 + (sigmaSq + aS * gW) * P) ↔
      gE < gW := by
  have hdE : 0 < 1 + (sigmaSq + aS * gE) * P := by positivity
  have hdW : 0 < 1 + (sigmaSq + aS * gW) * P := by positivity
  rw [div_lt_div_iff₀ hdE hdW]
  have hdiff : (1 + (sigmaSq + gW) * P) * (1 + (sigmaSq + aS * gE) * P) -
      (1 + (sigmaSq + gE) * P) * (1 + (sigmaSq + aS * gW) * P) =
      P * aW * (1 + sigmaSq * P) * (gW - gE) := by
    have ha1 : 1 - aS = aW := by linarith
    calc
      (1 + (sigmaSq + gW) * P) * (1 + (sigmaSq + aS * gE) * P) -
          (1 + (sigmaSq + gE) * P) * (1 + (sigmaSq + aS * gW) * P) =
          P * (1 - aS) * (1 + sigmaSq * P) * (gW - gE) := by ring
      _ = P * aW * (1 + sigmaSq * P) * (gW - gE) := by rw [ha1]
  have hpos : 0 < P * aW * (1 + sigmaSq * P) := by positivity
  exact ⟨fun hlt ↦ sub_pos.mp (pos_of_mul_pos_right (by linarith) hpos.le),
    fun hlt ↦ by have hsub := mul_pos hpos (sub_pos.mpr hlt); linarith⟩

/-- Pointwise logarithmic indicator splitting for the weak-user secrecy integrand. -/
theorem weak_secrecy_integrand_eq_split {P aS aW sigmaSq gW gE : ℝ} (hP : 0 < P)
    (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1) (hsigma : 0 ≤ sigmaSq)
    (hgW : 0 ≤ gW) (hgE : 0 ≤ gE) :
    max (Real.logb 2 ((1 + (sigmaSq + gW) * P) / (1 + (sigmaSq + aS * gW) * P)) -
        Real.logb 2 ((1 + (sigmaSq + gE) * P) / (1 + (sigmaSq + aS * gE) * P))) 0 =
      (Real.log 2)⁻¹ *
        ((if sigmaSq + gE < sigmaSq + gW then
            Real.log (1 + (sigmaSq + gW) * P) - Real.log (1 + (sigmaSq + gE) * P)
          else 0) -
         (if sigmaSq + aS * gE < sigmaSq + aS * gW then
            Real.log (1 + (sigmaSq + aS * gW) * P) - Real.log (1 + (sigmaSq + aS * gE) * P)
          else 0)) := by
  have hcW : 0 < 1 + (sigmaSq + gW) * P := by positivity
  have hhW : 0 < 1 + (sigmaSq + aS * gW) * P := by positivity
  have hcE : 0 < 1 + (sigmaSq + gE) * P := by positivity
  have hhE : 0 < 1 + (sigmaSq + aS * gE) * P := by positivity
  have hrW : 0 < (1 + (sigmaSq + gW) * P) / (1 + (sigmaSq + aS * gW) * P) := div_pos hcW hhW
  have hrE : 0 < (1 + (sigmaSq + gE) * P) / (1 + (sigmaSq + aS * gE) * P) := div_pos hcE hhE
  have hiff1 : sigmaSq + gE < sigmaSq + gW ↔ gE < gW := add_lt_add_iff_left sigmaSq
  have hiff2 : sigmaSq + aS * gE < sigmaSq + aS * gW ↔ gE < gW :=
    (add_lt_add_iff_left sigmaSq).trans
      ⟨fun h ↦ lt_of_mul_lt_mul_left h haS.le, fun h ↦ mul_lt_mul_of_pos_left h haS⟩
  have hiff_r := weak_secrecy_ratio_lt_iff hP haW ha_sum hsigma haS.le hgW hgE
  by_cases hlt : gE < gW
  · rw [ite_eq_left (hiff1.mpr hlt), ite_eq_left (hiff2.mpr hlt),
      max_eq_left (logb_two_sub_nonneg hrE (hiff_r.mpr hlt).le), Real.logb, Real.logb,
      Real.log_div hcW.ne' hhW.ne', Real.log_div hcE.ne' hhE.ne']
    ring
  · rw [ite_eq_right (mt hiff1.mp hlt), ite_eq_right (mt hiff2.mp hlt),
      max_eq_right (logb_two_sub_nonpos hrW (not_lt.mp (mt hiff_r.mp hlt))), sub_self, mul_zero]

private lemma integrable_estGain_of_hasLaw {v : ℝ} (hv : 0 < v) {X : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.expMeasure v⁻¹) P) : Integrable X P := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure v⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hv)
  have hint_map : Integrable id (P.map X) := by
    rw [hX.map_eq]
    convert TauCeti.Probability.integrable_pow_expMeasure (inv_pos.mpr hv) 1
    simp
  exact (integrable_map_measure hint_map.aestronglyMeasurable hX.aemeasurable).mp hint_map

private lemma integrable_log_ite_gain {v : ℝ} (hv : 0 < v) {X : Ω → ℝ}
    (hX : HasLaw X (ProbabilityTheory.expMeasure v⁻¹) P) {gW gE pwr : Ω → ℝ}
    (hgW_meas : AEMeasurable gW P) (hgE_meas : AEMeasurable gE P) (hpwr_meas : AEMeasurable pwr P)
    (hgW_nn : ∀ ω, 0 ≤ gW ω) (hgE_nn : ∀ ω, 0 ≤ gE ω) (hpwr_nn : ∀ ω, 0 ≤ pwr ω)
    (c₀ c₁ Pmax : ℝ) (hPmax : 0 ≤ Pmax)
    (hgW_le : ∀ ω, gW ω ≤ c₀ + c₁ * X ω) (hpwr_le : ∀ ω, pwr ω ≤ Pmax) :
    Integrable (fun ω ↦ if gE ω < gW ω then
      Real.log (1 + gW ω * pwr ω) - Real.log (1 + gE ω * pwr ω) else 0) P := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure v⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hv)
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have haesm : AEStronglyMeasurable (fun ω ↦ if gE ω < gW ω then
      Real.log (1 + gW ω * pwr ω) - Real.log (1 + gE ω * pwr ω) else 0) P := by
    have hm : Measurable (fun ω ↦ if hgE_meas.mk gE ω < hgW_meas.mk gW ω then
        Real.log (1 + hgW_meas.mk gW ω * hpwr_meas.mk pwr ω) -
          Real.log (1 + hgE_meas.mk gE ω * hpwr_meas.mk pwr ω) else 0) :=
      Measurable.ite (measurableSet_lt hgE_meas.measurable_mk hgW_meas.measurable_mk)
        ((Real.measurable_log.comp (measurable_const.add
          (hgW_meas.measurable_mk.mul hpwr_meas.measurable_mk))).sub
          (Real.measurable_log.comp (measurable_const.add
            (hgE_meas.measurable_mk.mul hpwr_meas.measurable_mk)))) measurable_const
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hgW_meas.ae_eq_mk, hgE_meas.ae_eq_mk, hpwr_meas.ae_eq_mk] with ω h1 h2 h3
    simp [h1, h2, h3]
  have hdom : Integrable (fun ω ↦ (c₀ + c₁ * X ω) * Pmax) P :=
    ((integrable_const c₀).add ((integrable_estGain_of_hasLaw hv hX).const_mul c₁)).mul_const Pmax
  refine hdom.mono' haesm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbound : 0 ≤ (c₀ + c₁ * X ω) * Pmax :=
    mul_nonneg (le_trans (hgW_nn ω) (hgW_le ω)) hPmax
  by_cases hlt : gE ω < gW ω
  · rw [ite_eq_left hlt]
    have h1 : 1 ≤ 1 + gE ω * pwr ω := le_add_of_nonneg_right (mul_nonneg (hgE_nn ω) (hpwr_nn ω))
    have h2 : 1 + gE ω * pwr ω ≤ 1 + gW ω * pwr ω := by
      linarith [mul_le_mul_of_nonneg_right hlt.le (hpwr_nn ω)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2))]
    have hlog_le : Real.log (1 + gW ω * pwr ω) ≤ gW ω * pwr ω := by
      linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (h1.trans h2))]
    calc
      Real.log (1 + gW ω * pwr ω) - Real.log (1 + gE ω * pwr ω) ≤
          Real.log (1 + gW ω * pwr ω) := sub_le_self _ (Real.log_nonneg h1)
      _ ≤ gW ω * pwr ω := hlog_le
      _ ≤ (c₀ + c₁ * X ω) * Pmax :=
          mul_le_mul (hgW_le ω) (hpwr_le ω) (hpwr_nn ω) (le_trans (hgW_nn ω) (hgW_le ω))
  · rw [ite_eq_right hlt, abs_zero]; exact hbound

private lemma aemeasurable_estGain {v : LinkIndex M → ℝ} {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) (i : LinkIndex M) :
    AEMeasurable (estGain hTilde i) P :=
  (continuous_norm.pow 2).measurable.comp_aemeasurable (hlaw i).aemeasurable

private lemma aemeasurable_primaryMaxGain (hM : 1 ≤ M) {v : LinkIndex M → ℝ}
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    AEMeasurable (primaryMaxGain hM hTilde) P := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hfun : primaryMaxGain hM hTilde =
      fun ω ↦ ⨆ m : Fin M, estGain hTilde (.primary m) ω := by
    ext ω; rw [primaryMaxGain_def]
    exact Finset.sup'_univ_eq_ciSup fun m : Fin M ↦ estGain hTilde (.primary m) ω
  rw [hfun]
  exact AEMeasurable.iSup fun m ↦ aemeasurable_estGain hlaw (.primary m)

private lemma aemeasurable_transmitPower (hM : 1 ≤ M) (Pmax Ip : ℝ) {v : LinkIndex M → ℝ}
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    AEMeasurable (transmitPower hM Pmax Ip hTilde) P := by
  rw [transmitPower_def]
  exact aemeasurable_const.min (aemeasurable_const.div (aemeasurable_primaryMaxGain hM hlaw))

private lemma weakUserESR_eq_log_sub_of_pwr {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 ≤ Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P)
    {pwr : Ω → ℝ} (hpwr_meas : AEMeasurable pwr P) (hpwr_ae_pos : ∀ᵐ ω ∂P, 0 < pwr ω)
    (hpwr_nn : ∀ ω, 0 ≤ pwr ω) (hpwr_le : ∀ ω, pwr ω ≤ Pmax) :
    ∫ ω, max
        (Real.logb 2 ((1 + checkWeakGain sigmaSq hTilde ω * pwr ω) /
            (1 + hatWeakGain sigmaSq aS hTilde ω * pwr ω)) -
          Real.logb 2 ((1 + checkEaveGain sigmaSq hTilde ω * pwr ω) /
            (1 + hatEaveGain sigmaSq aS hTilde ω * pwr ω))) 0 ∂P =
      (Real.log 2)⁻¹ *
        ((∫ ω, (if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
            Real.log (1 + checkWeakGain sigmaSq hTilde ω * pwr ω) -
              Real.log (1 + checkEaveGain sigmaSq hTilde ω * pwr ω)
          else 0) ∂P) -
         (∫ ω, (if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
            Real.log (1 + hatWeakGain sigmaSq aS hTilde ω * pwr ω) -
              Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * pwr ω)
          else 0) ∂P)) := by
  let f₁ : Ω → ℝ := fun ω ↦
    if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
      Real.log (1 + checkWeakGain sigmaSq hTilde ω * pwr ω) -
        Real.log (1 + checkEaveGain sigmaSq hTilde ω * pwr ω) else 0
  let f₂ : Ω → ℝ := fun ω ↦
    if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
      Real.log (1 + hatWeakGain sigmaSq aS hTilde ω * pwr ω) -
        Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * pwr ω) else 0
  have hae : (fun ω ↦ max
      (Real.logb 2 ((1 + checkWeakGain sigmaSq hTilde ω * pwr ω) /
          (1 + hatWeakGain sigmaSq aS hTilde ω * pwr ω)) -
        Real.logb 2 ((1 + checkEaveGain sigmaSq hTilde ω * pwr ω) /
          (1 + hatEaveGain sigmaSq aS hTilde ω * pwr ω))) 0) =ᵐ[P]
      fun ω ↦ (Real.log 2)⁻¹ * (f₁ ω - f₂ ω) := by
    filter_upwards [hpwr_ae_pos] with ω hP_pos
    simp only [f₁, f₂, checkWeakGain_def, hatWeakGain_def, checkEaveGain_def, hatEaveGain_def]
    exact weak_secrecy_integrand_eq_split hP_pos haS haW ha_sum hsigma
      (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hm_near := aemeasurable_estGain hlaw .near
  have hm_weak : AEMeasurable (weakEstGain hTilde) P :=
    hm_near.min (aemeasurable_estGain hlaw .far)
  have hm_eave := aemeasurable_estGain hlaw .eave
  have hlaw_near := hasLaw_estGain hv hlaw .near
  have hmin_le : ∀ ω, weakEstGain hTilde ω ≤ estGain hTilde .near ω :=
    fun ω ↦ min_le_left (estGain hTilde .near ω) (estGain hTilde .far ω)
  have hf₁ : Integrable f₁ P :=
    integrable_log_ite_gain (hv .near) hlaw_near (aemeasurable_const.add hm_weak)
      (aemeasurable_const.add hm_eave) hpwr_meas
      (fun ω ↦ add_nonneg hsigma (le_min (sq_nonneg _) (sq_nonneg _)))
      (fun ω ↦ add_nonneg hsigma (sq_nonneg _)) hpwr_nn sigmaSq 1 Pmax hPmax
      (fun ω ↦ by rw [checkWeakGain_def, one_mul]; exact add_le_add_right (hmin_le ω) sigmaSq)
      hpwr_le
  have hf₂ : Integrable f₂ P :=
    integrable_log_ite_gain (hv .near) hlaw_near
      (aemeasurable_const.add (hm_weak.const_mul aS))
      (aemeasurable_const.add (hm_eave.const_mul aS)) hpwr_meas
      (fun ω ↦ add_nonneg hsigma (mul_nonneg haS.le (le_min (sq_nonneg _) (sq_nonneg _))))
      (fun ω ↦ add_nonneg hsigma (mul_nonneg haS.le (sq_nonneg _))) hpwr_nn sigmaSq aS Pmax hPmax
      (fun ω ↦ by
        rw [hatWeakGain_def]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hmin_le ω) haS.le) sigmaSq)
      hpwr_le
  rw [integral_congr_ae hae, integral_const_mul, integral_sub hf₁ hf₂]

/-- Logarithmic indicator difference decomposition of the weak user's ergodic secrecy rate
$\bar{R}_{\mathrm{w}}$. -/
theorem weakUserESR_eq_log_sub (hM : 1 ≤ M) {Pmax Ip sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax)
    (hIp : 0 < Ip) (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde =
      (Real.log 2)⁻¹ *
        ((∫ ω, (if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
            Real.log (1 + checkWeakGain sigmaSq hTilde ω * transmitPower hM Pmax Ip hTilde ω) -
              Real.log (1 + checkEaveGain sigmaSq hTilde ω * transmitPower hM Pmax Ip hTilde ω)
          else 0) ∂P) -
         (∫ ω, (if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
            Real.log (1 + hatWeakGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω) -
              Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * transmitPower hM Pmax Ip hTilde ω)
          else 0) ∂P)) := by
  rw [weakUserESR_eq_shifted hM hPmax.le hIp.le hsigma haS.le ha_sum hTilde]
  exact weakUserESR_eq_log_sub_of_pwr hPmax.le hsigma haS haW ha_sum hv hlaw
    (aemeasurable_transmitPower hM Pmax Ip hlaw)
    (ae_pos_transmitPower hM hPmax hIp (fun m ↦ hv (.primary m)) (fun m ↦ hlaw (.primary m)))
    (transmitPower_nonneg hM hPmax.le hIp.le hTilde) (fun ω ↦ min_le_left _ _)

/-- Asymptotic ($P = P_{\max}$) logarithmic indicator formula for the strong user's ergodic
secrecy rate. -/
theorem asympStrongUserESR_eq_log_ite {Pmax sigmaSq aS : ℝ} (hPmax : 0 ≤ Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) (hTilde : LinkIndex M → Ω → ℂ) :
    asympStrongUserESR P Pmax sigmaSq aS hTilde =
      (Real.log 2)⁻¹ * ∫ ω, (if hatEaveGain sigmaSq aS hTilde ω <
          hatStrongGain sigmaSq aS hTilde ω then
        Real.log (1 + hatStrongGain sigmaSq aS hTilde ω * Pmax) -
          Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * Pmax)
      else 0) ∂P := by
  rw [asympStrongUserESR_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [hatStrongGain_def, hatEaveGain_def]
  dsimp only
  have h1 := strong_sinr_log_sub_eq hsigma haS (le_max_of_le_left (sq_nonneg _))
    (sq_nonneg _) hPmax (gS := strongEstGain hTilde ω) (gE := estGain hTilde .eave ω)
  have h2 := strong_max_logb_eq_ite
    (gHatS := sigmaSq + aS * strongEstGain hTilde ω)
    (gHatE := sigmaSq + aS * estGain hTilde .eave ω)
    (add_nonneg hsigma (mul_nonneg haS (le_max_of_le_left (sq_nonneg _))))
    (add_nonneg hsigma (mul_nonneg haS (sq_nonneg _))) hPmax
  exact (congrArg (max · 0) h1).trans h2

/-- Asymptotic ($P = P_{\max}$) logarithmic indicator difference decomposition of the weak user's
ergodic secrecy rate. -/
theorem asympWeakUserESR_eq_log_sub {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 < Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 < aS) (haW : 0 < aW) (ha_sum : aS + aW = 1)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      (Real.log 2)⁻¹ *
        ((∫ ω, (if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
            Real.log (1 + checkWeakGain sigmaSq hTilde ω * Pmax) -
              Real.log (1 + checkEaveGain sigmaSq hTilde ω * Pmax)
          else 0) ∂P) -
         (∫ ω, (if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
            Real.log (1 + hatWeakGain sigmaSq aS hTilde ω * Pmax) -
              Real.log (1 + hatEaveGain sigmaSq aS hTilde ω * Pmax)
          else 0) ∂P)) := by
  have hshifted : asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      ∫ ω, max
        (Real.logb 2 ((1 + checkWeakGain sigmaSq hTilde ω * Pmax) /
            (1 + hatWeakGain sigmaSq aS hTilde ω * Pmax)) -
          Real.logb 2 ((1 + checkEaveGain sigmaSq hTilde ω * Pmax) /
            (1 + hatEaveGain sigmaSq aS hTilde ω * Pmax))) 0 ∂P := by
    rw [asympWeakUserESR_def]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [checkWeakGain_def, hatWeakGain_def, checkEaveGain_def, hatEaveGain_def]
    exact congrArg (max · 0) (weak_sinr_log_sub_eq hsigma haS.le ha_sum
      (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _) hPmax.le)
  rw [hshifted]
  exact weakUserESR_eq_log_sub_of_pwr hPmax.le hsigma haS haW ha_sum hv hlaw aemeasurable_const
    (ae_of_all P fun _ ↦ hPmax) (fun _ ↦ hPmax.le) (fun _ ↦ le_rfl)

private lemma tendsto_transmitPower_atTop (hM : 1 ≤ M) {Pmax : ℝ}
    {v : Fin M → ℝ} (hv : ∀ m, 0 < v m) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ m, HasLaw (hTilde (.primary m)) (complexGaussianMeasure (v m)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun Ip : ℝ ↦ transmitPower hM Pmax Ip hTilde ω) atTop (𝓝 Pmax) := by
  filter_upwards [ae_pos_primaryMaxGain hM hv hlaw] with ω hgp
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop (Pmax * primaryMaxGain hM hTilde ω)] with Ip hIp
  rw [transmitPower_def]
  exact min_eq_left ((le_div_iff₀ hgp).mpr hIp)

private lemma tendsto_max_logb_sinr_atTop (hM : 1 ≤ M) {Pmax : ℝ} (hPmax : 0 ≤ Pmax)
    {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i) {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P)
    {num1 num2 den1 den2 dom : Ω → ℝ}
    (hm1 : AEMeasurable num1 P) (hm2 : AEMeasurable num2 P)
    (hd1 : AEMeasurable den1 P) (hd2 : AEMeasurable den2 P)
    (h1_nn : ∀ ω, 0 ≤ num1 ω) (h2_nn : ∀ ω, 0 ≤ num2 ω)
    (hd1_nn : ∀ ω, 0 ≤ den1 ω) (hd2_nn : ∀ ω, 0 ≤ den2 ω)
    (h1_le : ∀ ω, num1 ω ≤ dom ω) (hint_dom : Integrable dom P) :
    Tendsto (fun Ip : ℝ ↦ ∫ ω, max
        (Real.logb 2 (1 + (num1 ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω)) -
          Real.logb 2 (1 + (num2 ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + den2 ω * transmitPower hM Pmax Ip hTilde ω))) 0 ∂P)
      atTop
      (𝓝 (∫ ω, max
        (Real.logb 2 (1 + (num1 ω * Pmax) / (1 + den1 ω * Pmax)) -
          Real.logb 2 (1 + (num2 ω * Pmax) / (1 + den2 ω * Pmax))) 0 ∂P)) := by
  let F : ℝ → Ω → ℝ := fun Ip ω ↦ max
    (Real.logb 2 (1 + (num1 ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω)) -
      Real.logb 2 (1 + (num2 ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + den2 ω * transmitPower hM Pmax Ip hTilde ω))) 0
  let F_lim : Ω → ℝ := fun ω ↦ max
    (Real.logb 2 (1 + (num1 ω * Pmax) / (1 + den1 ω * Pmax)) -
      Real.logb 2 (1 + (num2 ω * Pmax) / (1 + den2 ω * Pmax))) 0
  have hmeas : ∀ᶠ Ip in atTop, AEStronglyMeasurable (F Ip) P := by
    filter_upwards with Ip
    have hpwr := aemeasurable_transmitPower hM Pmax Ip hlaw
    have mlogb : Measurable (Real.logb 2) := Real.measurable_log.div_const (Real.log 2)
    have ms : ∀ {n d : Ω → ℝ}, AEMeasurable n P → AEMeasurable d P →
        AEMeasurable (fun ω ↦ (n ω * transmitPower hM Pmax Ip hTilde ω) /
          (1 + d ω * transmitPower hM Pmax Ip hTilde ω)) P :=
      fun hn hd ↦ (hn.mul hpwr).div (aemeasurable_const.add (hd.mul hpwr))
    exact ((mlogb.comp_aemeasurable (aemeasurable_const.add (ms hm1 hd1))).sub
      (mlogb.comp_aemeasurable (aemeasurable_const.add (ms hm2 hd2)))).max
      aemeasurable_const |>.aestronglyMeasurable
  let bound : Ω → ℝ := fun ω ↦ (Real.log 2)⁻¹ * (dom ω * Pmax)
  have hbound_int : Integrable bound P := (hint_dom.mul_const Pmax).const_mul (Real.log 2)⁻¹
  have hbound : ∀ᶠ Ip in atTop, ∀ᵐ ω ∂P, ‖F Ip ω‖ ≤ bound ω := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ip hIp
    refine ae_of_all P fun ω ↦ ?_
    have hpwr := transmitPower_nonneg hM hPmax hIp hTilde ω
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsinr_nn : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        0 ≤ (a * transmitPower hM Pmax Ip hTilde ω) /
          (1 + b * transmitPower hM Pmax Ip hTilde ω) :=
      fun ha hb ↦ div_nonneg (mul_nonneg ha hpwr) (by positivity)
    have hF_nn : 0 ≤ F Ip ω := le_max_right _ _
    have hF_le : F Ip ω ≤ Real.logb 2 (1 + (num1 ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω)) :=
      max_le (sub_le_self _ (Real.logb_nonneg (by norm_num)
          (le_add_of_nonneg_right (hsinr_nn (h2_nn ω) (hd2_nn ω)))))
        (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (hsinr_nn (h1_nn ω) (hd1_nn ω))))
    have hlog_le : Real.logb 2 (1 + (num1 ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω)) ≤
        (Real.log 2)⁻¹ * ((num1 ω * transmitPower hM Pmax Ip hTilde ω) /
          (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω)) := by
      rw [Real.logb, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlog2).le
      linarith [Real.log_le_sub_one_of_pos
        (add_pos_of_pos_of_nonneg zero_lt_one (hsinr_nn (h1_nn ω) (hd1_nn ω)))]
    have hs1_le : (num1 ω * transmitPower hM Pmax Ip hTilde ω) /
        (1 + den1 ω * transmitPower hM Pmax Ip hTilde ω) ≤ dom ω * Pmax :=
      (div_le_self (mul_nonneg (h1_nn ω) hpwr)
        (le_add_of_nonneg_right (mul_nonneg (hd1_nn ω) hpwr))).trans
        (mul_le_mul (h1_le ω) (min_le_left _ _) hpwr (le_trans (h1_nn ω) (h1_le ω)))
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    exact hF_le.trans (hlog_le.trans (mul_le_mul_of_nonneg_left hs1_le (inv_pos.mpr hlog2).le))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun Ip : ℝ ↦ F Ip ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [tendsto_transmitPower_atTop hM (fun m ↦ hv (.primary m))
      (fun m ↦ hlaw (.primary m))] with ω hp_lim
    have hsinr_lim : ∀ a b : ℝ, 0 ≤ b →
        Tendsto (fun Ip : ℝ ↦ (a * transmitPower hM Pmax Ip hTilde ω) /
          (1 + b * transmitPower hM Pmax Ip hTilde ω))
          atTop (𝓝 ((a * Pmax) / (1 + b * Pmax))) :=
      fun a b hb ↦ (tendsto_const_nhds.mul hp_lim).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hp_lim)) (by positivity)
    have hne : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 + (a * Pmax) / (1 + b * Pmax) ≠ 0 :=
      fun a b ha hb ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (mul_nonneg ha hPmax) (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg hb hPmax)).le))
    exact (((Real.continuousAt_logb (b := 2) (hne _ _ (h1_nn ω) (hd1_nn ω))).tendsto.comp
      (tendsto_const_nhds.add (hsinr_lim _ _ (hd1_nn ω)))).sub
      ((Real.continuousAt_logb (b := 2) (hne _ _ (h2_nn ω) (hd2_nn ω))).tendsto.comp
      (tendsto_const_nhds.add (hsinr_lim _ _ (hd2_nn ω))))).max tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim

/-- As the interference threshold $I_{\mathrm{p}} \to \infty$, the strong user's ergodic secrecy
rate converges to `asympStrongUserESR`. -/
theorem tendsto_strongUserESR_atTop (hM : 1 ≤ M) {Pmax sigmaSq aS : ℝ} (hPmax : 0 ≤ Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    Tendsto (fun Ip : ℝ ↦ strongUserESR P hM Pmax Ip sigmaSq aS hTilde)
      atTop (𝓝 (asympStrongUserESR P Pmax sigmaSq aS hTilde)) := by
  have _ : IsProbabilityMeasure P := (hlaw .near).isProbabilityMeasure
  have hm_near := aemeasurable_estGain hlaw .near
  have hm_far := aemeasurable_estGain hlaw .far
  have hm_eave := aemeasurable_estGain hlaw .eave
  have hint_near := integrable_estGain_of_hasLaw (hv .near) (hasLaw_estGain hv hlaw .near)
  have hint_far := integrable_estGain_of_hasLaw (hv .far) (hasLaw_estGain hv hlaw .far)
  have hlim := tendsto_max_logb_sinr_atTop hM hPmax hv hlaw
    ((hm_near.max hm_far).const_mul aS) (hm_eave.const_mul aS)
    aemeasurable_const aemeasurable_const
    (fun ω ↦ mul_nonneg haS (le_max_of_le_left (sq_nonneg _)))
    (fun ω ↦ mul_nonneg haS (sq_nonneg _)) (fun _ ↦ hsigma) (fun _ ↦ hsigma)
    (fun ω ↦ mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_left (sq_nonneg _))) haS)
    ((hint_near.add hint_far).const_mul aS)
  simpa only [strongUserESR_def, asympStrongUserESR_def, strongUserSINR_def, eaveStrongSINR_def,
    strongEstGain_def] using hlim

/-- As the interference threshold $I_{\mathrm{p}} \to \infty$, the weak user's ergodic secrecy
rate converges to `asympWeakUserESR`. -/
theorem tendsto_weakUserESR_atTop (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 ≤ Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) (haW : 0 ≤ aW) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    Tendsto (fun Ip : ℝ ↦ weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde)
      atTop (𝓝 (asympWeakUserESR P Pmax sigmaSq aS aW hTilde)) := by
  have hm_near := aemeasurable_estGain hlaw .near
  have hm_far := aemeasurable_estGain hlaw .far
  have hm_eave := aemeasurable_estGain hlaw .eave
  have hint_near := integrable_estGain_of_hasLaw (hv .near) (hasLaw_estGain hv hlaw .near)
  have hlim := tendsto_max_logb_sinr_atTop hM hPmax hv hlaw
    ((hm_near.min hm_far).const_mul aW) (hm_eave.const_mul aW)
    (((hm_near.min hm_far).const_mul aS).add_const sigmaSq)
    ((hm_eave.const_mul aS).add_const sigmaSq)
    (fun ω ↦ mul_nonneg haW (le_min (sq_nonneg _) (sq_nonneg _)))
    (fun ω ↦ mul_nonneg haW (sq_nonneg _))
    (fun ω ↦ add_nonneg (mul_nonneg haS (le_min (sq_nonneg _) (sq_nonneg _))) hsigma)
    (fun ω ↦ add_nonneg (mul_nonneg haS (sq_nonneg _)) hsigma)
    (fun ω ↦ mul_le_mul_of_nonneg_left
      (min_le_left (estGain hTilde .near ω) (estGain hTilde .far ω)) haW)
    (hint_near.const_mul aW)
  have hden_eq : ∀ a b c d : ℝ, 1 + a * b * d + c * d = 1 + (a * b + c) * d :=
    fun _ _ _ _ ↦ by ring
  have h_lhs : (fun Ip : ℝ ↦ weakUserESR P hM Pmax Ip sigmaSq aS aW hTilde) =
      fun Ip : ℝ ↦ ∫ ω, max
        (Real.logb 2 (1 + (aW * weakEstGain hTilde ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + (aS * weakEstGain hTilde ω + sigmaSq) * transmitPower hM Pmax Ip hTilde ω)) -
          Real.logb 2 (1 + (aW * estGain hTilde .eave ω * transmitPower hM Pmax Ip hTilde ω) /
            (1 + (aS * estGain hTilde .eave ω + sigmaSq) * transmitPower hM Pmax Ip hTilde ω)))
        0 ∂P := by
    ext Ip; rw [weakUserESR_def]; simp only [weakUserSINR_def, eaveWeakSINR_def, hden_eq]
  have h_rhs : asympWeakUserESR P Pmax sigmaSq aS aW hTilde =
      ∫ ω, max
        (Real.logb 2 (1 + (aW * weakEstGain hTilde ω * Pmax) /
            (1 + (aS * weakEstGain hTilde ω + sigmaSq) * Pmax)) -
          Real.logb 2 (1 + (aW * estGain hTilde .eave ω * Pmax) /
            (1 + (aS * estGain hTilde .eave ω + sigmaSq) * Pmax))) 0 ∂P := by
    rw [asympWeakUserESR_def]; simp only [hden_eq]
  rw [h_lhs, h_rhs]
  simpa only [weakEstGain_def] using hlim

/-- As the interference threshold $I_{\mathrm{p}} \to \infty$, the NOMA ergodic sum secrecy rate
converges to `asympNomaSumSecrecyRate`. -/
theorem tendsto_nomaSumSecrecyRate_atTop (hM : 1 ≤ M) {Pmax sigmaSq aS aW : ℝ} (hPmax : 0 ≤ Pmax)
    (hsigma : 0 ≤ sigmaSq) (haS : 0 ≤ aS) (haW : 0 ≤ aW) {v : LinkIndex M → ℝ} (hv : ∀ i, 0 < v i)
    {hTilde : LinkIndex M → Ω → ℂ}
    (hlaw : ∀ i, HasLaw (hTilde i) (complexGaussianMeasure (v i)) P) :
    Tendsto (fun Ip : ℝ ↦ nomaSumSecrecyRate P hM Pmax Ip sigmaSq aS aW hTilde)
      atTop (𝓝 (asympNomaSumSecrecyRate P Pmax sigmaSq aS aW hTilde)) := by
  simp_rw [nomaSumSecrecyRate_def, asympNomaSumSecrecyRate_def]
  exact (tendsto_strongUserESR_atTop hM hPmax hsigma haS hv hlaw).add
    (tendsto_weakUserESR_atTop hM hPmax hsigma haS haW hv hlaw)

end Identities

/-! ### 4. Canonical Product Probability Space and Section IV Witness -/

section CanonicalModel

/-- Canonical sample space `LinkIndex M → ℂ` carrying all link fading realizations. -/
abbrev CanonicalSampleSpace (M : ℕ) : Type := LinkIndex M → ℂ

/-- Canonical product complex Gaussian channel measure $\bigotimes_{i} \mathcal{CN}(0,
\tilde{\Omega}_i)$ on `CanonicalSampleSpace M`. -/
noncomputable def canonicalChannelMeasure {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) : Measure (CanonicalSampleSpace M) :=
  Measure.pi fun i ↦ complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq i)

theorem canonicalChannelMeasure_def {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) :
    canonicalChannelMeasure dN dF dE dPR alpha sigmaSq =
      Measure.pi fun i ↦ complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq i) :=
  rfl

@[simp, grind =]
theorem canonicalChannelMeasure_apply {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) (s : Set (CanonicalSampleSpace M)) :
    canonicalChannelMeasure dN dF dE dPR alpha sigmaSq s =
      (Measure.pi fun i ↦
        complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq i)) s :=
  rfl

instance isProbabilityMeasure_canonicalChannelMeasure {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) :
    IsProbabilityMeasure (canonicalChannelMeasure dN dF dE dPR alpha sigmaSq) := by
  rw [canonicalChannelMeasure_def]; infer_instance

/-- Coordinate projections on `CanonicalSampleSpace M` are mutually independent under
`canonicalChannelMeasure`. -/
theorem iIndepFun_canonicalChannel {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) :
    iIndepFun (fun (i : LinkIndex M) (ω : CanonicalSampleSpace M) ↦ ω i)
      (canonicalChannelMeasure dN dF dE dPR alpha sigmaSq) := by
  rw [canonicalChannelMeasure_def]; exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Each coordinate projection on `CanonicalSampleSpace M` has law
`complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq i)` under
`canonicalChannelMeasure`. -/
theorem hasLaw_canonicalChannel {M : ℕ} (dN dF dE : ℝ) (dPR : Fin M → ℝ)
    (alpha sigmaSq : ℝ) (i : LinkIndex M) :
    HasLaw (fun ω : CanonicalSampleSpace M ↦ ω i)
      (complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq i))
      (canonicalChannelMeasure dN dF dE dPR alpha sigmaSq) := by
  rw [canonicalChannelMeasure_def]
  exact ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval
    (fun j ↦ complexGaussianMeasure (linkEstVariance dN dF dE dPR alpha sigmaSq j)) i).map_eq⟩

private def sectionIVCode : LinkIndex 4 → ℕ
  | .near => 0
  | .far => 1
  | .eave => 2
  | .primary m => m.1 + 3

private lemma sectionIVCode_lt (u : LinkIndex 4) : sectionIVCode u < 7 := by
  cases u with
  | near => decide
  | far => decide
  | eave => decide
  | primary m => exact Nat.add_lt_add_right m.isLt 3

private lemma sectionIVCode_injective : Function.Injective sectionIVCode := by
  intro a b hab
  rcases a with _ | _ | _ | m <;> rcases b with _ | _ | _ | n <;>
    dsimp [sectionIVCode] at hab
  all_goals first
    | rfl
    | cases hab
    | exact congrArg LinkIndex.primary (Fin.ext (Nat.add_right_cancel hab))

/-- Intended-domain parameter non-vacuity witness on the numerical configuration of Section V
($M = 4$, $d_{\mathrm{n}} = 30$, $d_{\mathrm{f}} = 100$, $d_{\mathrm{e}} = 150$,
$d_{\mathrm{PR}} = (200, 205, 210, 215)$, $\alpha = 2$, $\sigma_\epsilon^2 = 2 \times 10^{-5}$,
$a_{\mathrm{s}} = 1/5$, $a_{\mathrm{w}} = 4/5$, $P_{\max} = 10^5$, $I_{\mathrm{p}} = 10$). -/
theorem sectionIV_parameter_witness :
    let dPR : Fin 4 → ℝ := ![200, 205, 210, 215]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 2 * (10 : ℝ) ^ (-5 : ℤ)
    let aS : ℝ := 1 / 5
    let aW : ℝ := 4 / 5
    let Pmax : ℝ := (10 : ℝ) ^ 5
    let Ip : ℝ := 10
    (1 ≤ 4) ∧ (0 < Pmax) ∧ (0 < Ip) ∧ (0 < sigmaSq) ∧
      (0 < aS) ∧ (0 < aW) ∧ (aS < aW) ∧ (aS + aW = 1) ∧
      (∀ i : LinkIndex 4, 0 < linkEstVariance 30 100 150 dPR alpha sigmaSq i) ∧
      (∀ i j : LinkIndex 4, i ≠ j →
        linkEstVariance 30 100 150 dPR alpha sigmaSq i ≠
          linkEstVariance 30 100 150 dPR alpha sigmaSq j) := by
  dsimp only
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · cases i with
    | near => simp; norm_num
    | far => simp; norm_num
    | eave => simp; norm_num
    | primary m => fin_cases m <;> simp <;> norm_num
  · let dist : Fin 7 → ℝ := ![30, 100, 150, 200, 205, 210, 215]
    have hdist_mono : StrictMono dist := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      fin_cases k <;> simp [dist] <;> norm_num
    have hdist_pos : ∀ k : Fin 7, 0 < dist k := fun k ↦ by
      fin_cases k <;> simp [dist]
    have hvar_eq : ∀ u : LinkIndex 4,
        linkEstVariance 30 100 150 ![200, 205, 210, 215] 2 (2 * (10 : ℝ) ^ (-5 : ℤ)) u =
          (dist ⟨sectionIVCode u, sectionIVCode_lt u⟩) ^ (-2 : ℝ) -
            2 * (10 : ℝ) ^ (-5 : ℤ) := by
      intro u
      cases u with
      | near => simp [dist, sectionIVCode]
      | far => simp [dist, sectionIVCode]
      | eave => simp [dist, sectionIVCode]
      | primary m => fin_cases m <;> simp [dist, sectionIVCode]
    rw [hvar_eq i, hvar_eq j]
    have hx := hdist_pos ⟨sectionIVCode i, sectionIVCode_lt i⟩
    have hy := hdist_pos ⟨sectionIVCode j, sectionIVCode_lt j⟩
    intro heq
    have hpow : (dist ⟨sectionIVCode i, sectionIVCode_lt i⟩) ^ (-2 : ℝ) =
        (dist ⟨sectionIVCode j, sectionIVCode_lt j⟩) ^ (-2 : ℝ) := sub_left_inj.mp heq
    rw [Real.rpow_neg hx.le 2, Real.rpow_neg hy.le 2] at hpow
    have hsq : dist ⟨sectionIVCode i, sectionIVCode_lt i⟩ ^ 2 =
        dist ⟨sectionIVCode j, sectionIVCode_lt j⟩ ^ 2 := by
      exact_mod_cast inv_inj.mp hpow
    have hdist_eq : dist ⟨sectionIVCode i, sectionIVCode_lt i⟩ =
        dist ⟨sectionIVCode j, sectionIVCode_lt j⟩ := by nlinarith
    have hfin_eq := hdist_mono.injective hdist_eq
    exact sectionIVCode_injective.ne hij (congrArg Fin.val hfin_eq)

/-- Canonical probability-space non-vacuity witness instantiating the Section V system parameters
and verifying independence, exponential channel gains, almost-sure transmit-power positivity, and
the exact logarithmic ESR decompositions. -/
theorem sectionIV_canonical_witness :
    let dPR : Fin 4 → ℝ := ![200, 205, 210, 215]
    let alpha : ℝ := 2
    let sigmaSq : ℝ := 2 * (10 : ℝ) ^ (-5 : ℤ)
    let aS : ℝ := 1 / 5
    let aW : ℝ := 4 / 5
    let Pmax : ℝ := (10 : ℝ) ^ 5
    let Ip : ℝ := 10
    let P := canonicalChannelMeasure 30 100 150 dPR alpha sigmaSq
    let hTilde : LinkIndex 4 → CanonicalSampleSpace 4 → ℂ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
      iIndepFun (estGain hTilde) P ∧
      (∀ i : LinkIndex 4, HasLaw (estGain hTilde i)
        (ProbabilityTheory.expMeasure (linkEstVariance 30 100 150 dPR alpha sigmaSq i)⁻¹) P) ∧
      (∀ᵐ ω ∂P, 0 < transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω) ∧
      (∀ᵐ ω ∂P, transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω ≤ Pmax) ∧
      (strongUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS hTilde =
        (Real.log 2)⁻¹ * ∫ ω, (if hatEaveGain sigmaSq aS hTilde ω <
            hatStrongGain sigmaSq aS hTilde ω then
          Real.log (1 + hatStrongGain sigmaSq aS hTilde ω *
              transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω) -
            Real.log (1 + hatEaveGain sigmaSq aS hTilde ω *
              transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω)
        else 0) ∂P) ∧
      (weakUserESR P (by omega : 1 ≤ 4) Pmax Ip sigmaSq aS aW hTilde =
        (Real.log 2)⁻¹ *
          ((∫ ω, (if checkEaveGain sigmaSq hTilde ω < checkWeakGain sigmaSq hTilde ω then
              Real.log (1 + checkWeakGain sigmaSq hTilde ω *
                  transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω) -
                Real.log (1 + checkEaveGain sigmaSq hTilde ω *
                  transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω)
            else 0) ∂P) -
           (∫ ω, (if hatEaveGain sigmaSq aS hTilde ω < hatWeakGain sigmaSq aS hTilde ω then
              Real.log (1 + hatWeakGain sigmaSq aS hTilde ω *
                  transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω) -
                Real.log (1 + hatEaveGain sigmaSq aS hTilde ω *
                  transmitPower (by omega : 1 ≤ 4) Pmax Ip hTilde ω)
            else 0) ∂P))) := by
  dsimp only
  have hpar := sectionIV_parameter_witness
  rcases hpar with ⟨_, hPmax, hIp, hsigma, haS, haW, _, ha_sum, hvar, _⟩
  let hlaw := hasLaw_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2 (2 * (10 : ℝ) ^ (-5 : ℤ))
  exact ⟨inferInstance,
    iIndepFun_estGain (iIndepFun_canonicalChannel 30 100 150 ![200, 205, 210, 215] 2
      (2 * (10 : ℝ) ^ (-5 : ℤ))),
    hasLaw_estGain hvar hlaw,
    ae_pos_transmitPower (by omega) hPmax hIp (fun m ↦ hvar (.primary m))
      (fun m ↦ hlaw (.primary m)),
    ae_le_Pmax_transmitPower (by omega) _ _ _,
    strongUserESR_eq_log_ite (by omega) hPmax.le hIp.le hsigma.le haS.le _,
    weakUserESR_eq_log_sub (by omega) hPmax hIp hsigma.le haS haW ha_sum hvar hlaw⟩

end CanonicalModel

end Papers.arxiv_2105_07398
