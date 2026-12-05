module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.FresnelIntegrals
public import Papers.arxiv_2102_11795.GreensEvolution
public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shifted Contour Representation and Continuous Dependence (Theorem 3.6)

This module establishes the shifted contour integral representation along $x + y e^{i\beta}$
and continuous dependence of the Green's function wave function $\Psi(t, x; F)$ on compact
subsets of $[0, T) \times \mathbb{R}$ (`Theorem 3.6` / `satz_Convergence_wavefunction` of
`arXiv:2102.11795`).

## Main declarations

* `Papers.«arxiv-2102.11795».waveFunction_eq_shiftedRotatedIntegral`: Shifted contour integral
  representation $\Psi(t, x; F) = e^{i\beta} \int_{\mathbb{R}} G(t, x, x + y e^{i\beta})
  F(x + y e^{i\beta})\,dy$.
* `Papers.«arxiv-2102.11795».exists_doubleSector_shift_subset_Icc`: Existence of a uniform sector
  angle $\beta \in (0, \alpha]$ valid on a compact spatial interval $[x_1, x_2]$.
* `Papers.«arxiv-2102.11795».waveFunctionExt`: Extension of $\Psi(t, x; F)$ to $t = 0$ via
  $\Psi(0, x; F) = F(x)$.
* `Papers.«arxiv-2102.11795».waveFunction_tendsto_uniformlyOn_compact` and
  `Papers.«arxiv-2102.11795».waveFunction_tendsto_uniformlyOn_compact_of_sSup`: Theorem 3.6
  (`satz_Convergence_wavefunction`), proving uniform convergence $\Psi(t, x; F_n) \to
  \Psi(t, x; F)$ on compact subsets of $[0, T) \times \mathbb{R}$.

## Source correspondence

* `Eq_Psi_beta` (`main.tex:688`): `waveFunction_eq_shiftedRotatedIntegral`.
* Theorem 3.6 (`main.tex:672-701`):
  `waveFunction_tendsto_uniformlyOn_compact` and `waveFunction_tendsto_uniformlyOn_compact_of_sSup`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

private lemma doubleSector_mono {β α : ℝ} (hβα : β ≤ α) :
    doubleSector β ⊆ doubleSector α := by
  intro z hz
  rw [mem_doubleSector_iff] at hz ⊢
  rcases hz with hz | hz
  · left
    rw [mem_sectorPlus_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans hβα⟩
  · right
    rw [mem_sectorPlus_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans hβα⟩

/-- **Shifted contour representation** (`Eq_Psi_beta`, `main.tex:688`):
If `β ∈ (0, hG.α]` satisfies `x + S_β ⊆ hG.Ω`, then
`waveFunction G (fun y => F y) t x =
  exp (I * β) * ∫ y : ℝ, G t x (x + y * exp (I * β)) * F (x + y * exp (I * β))`. -/
theorem waveFunction_eq_shiftedRotatedIntegral {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ)
    {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) hG.α)
    (hβ_sub : ∀ z ∈ doubleSector β, (x : ℂ) + z ∈ hG.Ω) :
    Integrable (fun y : ℝ =>
      G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
        F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) ∧
    waveFunction G (fun y : ℝ => F y) t x =
      Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
        G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
          F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) := by
  have hβ_lt_pi2 : β < Real.pi / 2 := hβ.2.trans_lt hG.hαπ
  have hSβ : doubleSector β ⊆ hG.Ω := (doubleSector_mono hβ.2).trans hG.hS
  have hprod_holo : DifferentiableOn ℂ (fun z => hG.Gtilde t x z * F z) hG.Ω :=
    (gtilde_differentiableOn hG ht x).mul hf
  have hprod_bound : ∀ z ∈ doubleSector β,
      ‖hG.Gtilde t x z * F z‖ ≤ (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
    intro z hz
    have hzΩ : z ∈ hG.Ω := hSβ hz
    rw [norm_mul]
    calc
      ‖hG.Gtilde t x z‖ * ‖F z‖
        ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * ‖z‖)) * (A * Real.exp (B * ‖z‖)) :=
          mul_le_mul (hG.hbound₀ t ht x z hzΩ) (hbound z hzΩ) (norm_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht x) (Real.exp_nonneg _))
      _ = (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨_, _, hlim_y0⟩ := fresnelReal_quadShift_tendsto_of_expNormBound (y₁ := x)
    (hG.ha_pos t ht) hG.hΩ hβ.1 hβ_lt_pi2 hSβ hprod_holo
    (mul_nonneg (hG.hA₀_nn t ht x) hA) (add_nonneg (hG.hB₀_nn t ht x) hB) hprod_bound 0
  obtain ⟨_, _, hlim_yx⟩ := fresnelReal_quadShift_tendsto_of_expNormBound (y₁ := x)
    (hG.ha_pos t ht) hG.hΩ hβ.1 hβ_lt_pi2 hSβ hprod_holo
    (mul_nonneg (hG.hA₀_nn t ht x) hA) (add_nonneg (hG.hB₀_nn t ht x) hB) hprod_bound x
  let Ω_x : Set ℂ := (fun z : ℂ => (x : ℂ) + z) ⁻¹' hG.Ω
  have hΩ_x : IsOpen Ω_x := hG.hΩ.preimage (continuous_const.add continuous_id)
  let g_x : ℂ → ℂ := fun z => hG.Gtilde t x ((x : ℂ) + z) * F ((x : ℂ) + z)
  have hg_x_holo : DifferentiableOn ℂ g_x Ω_x :=
    hprod_holo.comp (differentiable_const _ |>.add differentiable_id).differentiableOn
      fun z hz => hz
  have hg_x_bound : ∀ z ∈ doubleSector β,
      ‖g_x z‖ ≤ (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * |x|)) *
        Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
    intro z hz
    have hzΩ : (x : ℂ) + z ∈ hG.Ω := hβ_sub z hz
    have hnorm_le : ‖(x : ℂ) + z‖ ≤ |x| + ‖z‖ := by
      simpa [Complex.norm_real] using norm_add_le (x : ℂ) z
    dsimp only [g_x]
    rw [norm_mul]
    calc
      ‖hG.Gtilde t x ((x : ℂ) + z)‖ * ‖F ((x : ℂ) + z)‖
        ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * ‖(x : ℂ) + z‖)) *
            (A * Real.exp (B * ‖(x : ℂ) + z‖)) :=
          mul_le_mul (hG.hbound₀ t ht x _ hzΩ) (hbound _ hzΩ) (norm_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht x) (Real.exp_nonneg _))
      _ = (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * ‖(x : ℂ) + z‖) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * (|x| + ‖z‖)) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hnorm_le (add_nonneg (hG.hB₀_nn t ht x) hB)))
            (mul_nonneg (hG.hA₀_nn t ht x) hA)
      _ = (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * |x|)) *
            Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
          rw [mul_add, Real.exp_add]; ring
  obtain ⟨_, hint_shift, hlim_shift⟩ := fresnelReal_quadShift_tendsto_of_expNormBound
    (A := hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * |x|))
    (B := hG.B₀ t x + B) (y₁ := 0)
    (hG.ha_pos t ht) hΩ_x hβ.1 hβ_lt_pi2 hβ_sub hg_x_holo
    (mul_nonneg (mul_nonneg (hG.hA₀_nn t ht x) hA) (Real.exp_nonneg _))
    (add_nonneg (hG.hB₀_nn t ht x) hB) hg_x_bound 0
  have hshift_ray : ∀ y : ℝ,
      Complex.exp (Complex.I * (hG.a t : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (0 : ℝ)) ^ 2) *
        g_x ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) =
      G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
        F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) := by
    intro y
    have hzΩ : (x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) ∈ hG.Ω :=
      hβ_sub _ (mul_cexp_mem_doubleSector hβ.1.le (by linarith [hβ_lt_pi2, Real.pi_pos]) y)
    dsimp only [g_x]
    rw [hG.hdecomp t ht x _ hzΩ]
    simp only [Complex.ofReal_zero, sub_zero, add_sub_cancel_left]
    ring
  refine ⟨hint_shift.congr (Filter.Eventually.of_forall hshift_ray), ?_⟩
  have hlim_y0' : Tendsto (fun ε : ℝ => ∫ y : ℝ,
      Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
        Complex.exp (Complex.I * (hG.a t : ℂ) *
            ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (x : ℂ)) ^ 2) *
          (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)))))) := by
    refine hlim_y0.congr fun ε => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hG.hdecomp t ht x y (hG.hS (ofReal_mem_doubleSector hG.hα₀.le))]
    simp only [Complex.ofReal_zero, sub_zero]
    ring
  have hlim_yx' : Tendsto (fun ε : ℝ => ∫ y : ℝ,
      Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) * G t x y * F y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
        Complex.exp (Complex.I * (hG.a t : ℂ) *
            ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (x : ℂ)) ^ 2) *
          (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)))))) := by
    refine hlim_yx.congr fun ε => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hG.hdecomp t ht x y (hG.hS (ofReal_mem_doubleSector hG.hα₀.le))]
    ring
  have hlim_shift' : Tendsto (fun ε : ℝ => ∫ y : ℝ,
      Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) * G t x y * F y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
        G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
          F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))))) := by
    have h1 : Tendsto (fun ε : ℝ => ∫ y : ℝ,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) *
          G t x ((x + y : ℝ) : ℂ) * F ((x + y : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
          G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
            F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))))) := by
      have hcongr1 : ∀ ε : ℝ,
          (∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) * g_x y) =
          ∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) *
            G t x ((x + y : ℝ) : ℂ) * F ((x + y : ℝ) : ℂ) := by
        intro ε
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        have hyΩ : (x : ℂ) + (y : ℂ) ∈ hG.Ω := by
          simpa using hG.hS (ofReal_mem_doubleSector (x := x + y) hG.hα₀.le)
        dsimp only [g_x]
        push_cast
        rw [hG.hdecomp t ht x ((x : ℂ) + (y : ℂ)) hyΩ]
        simp only [sub_zero, add_sub_cancel_left]
        ring
      have hcongr2 : (Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
          Complex.exp (Complex.I * (hG.a t : ℂ) *
              ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (0 : ℝ)) ^ 2) *
            g_x ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ)))) =
          Complex.exp (Complex.I * (β : ℂ)) * ∫ y : ℝ,
            G t x ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) *
              F ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall hshift_ray)
      simpa only [hcongr1, hcongr2] using hlim_shift
    refine h1.congr fun ε => ?_
    rw [← integral_add_left_eq_self
      (fun y : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) * G t x y * F y) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    push_cast
    simp only [add_sub_cancel_left]
  rw [waveFunction_def, hlim_y0'.limUnder_eq]
  exact tendsto_nhds_unique hlim_yx' hlim_shift'

/-- Uniform shifted-sector containment on a compact interval `[x₁, x₂]`: there exists a single
angle `β ∈ (0, α]` such that `x + S_β ⊆ Ω` for every `x ∈ [x₁, x₂]`. -/
lemma exists_doubleSector_shift_subset_Icc {Ω : Set ℂ} {α : ℝ} (hΩ : IsOpen Ω)
    (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (hS : doubleSector α ⊆ Ω) (x₁ x₂ : ℝ) :
    ∃ β ∈ Ioc (0 : ℝ) α, ∀ x ∈ Icc x₁ x₂, ∀ z ∈ doubleSector β, (x : ℂ) + z ∈ Ω := by
  let M : ℝ := max 1 (2 * max |x₁| |x₂|)
  have hM_pos : 0 < M := by positivity
  let K : Set ℂ := (fun y : ℝ => (y : ℂ)) '' Icc (x₁ - M) (x₂ + M)
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨_, _, rfl⟩
    exact hS (ofReal_mem_doubleSector hα₀.le)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hΩ hK_sub
  let t₀ : ℝ := min (Real.tan α / 2) (δ / (2 * M))
  have ht₀_pos : 0 < t₀ := by
    have : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
    positivity
  let β : ℝ := Real.arctan t₀
  have hβ_pos : 0 < β := Real.arctan_pos.mpr ht₀_pos
  have hβ_le_α : β ≤ α := by
    have htan_le : t₀ ≤ Real.tan α := (min_le_left _ _).trans (by
      have : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
      linarith)
    have hle := Real.arctan_mono htan_le
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hαπ] at hle
  have hβ_lt_pi2 : β < Real.pi / 2 := hβ_le_α.trans_lt hαπ
  refine ⟨β, ⟨hβ_pos, hβ_le_α⟩, ?_⟩
  have htanβ : Real.tan β = t₀ := Real.tan_arctan t₀
  intro x hx z hz
  have hx_abs : |x| ≤ M / 2 := by
    rw [abs_le]
    have h1 : -max |x₁| |x₂| ≤ x₁ := (neg_abs_le x₁).trans' (neg_le_neg (le_max_left _ _))
    have h2 : x₂ ≤ max |x₁| |x₂| := (le_abs_self x₂).trans (le_max_right _ _)
    have hM2 : 2 * max |x₁| |x₂| ≤ M := le_max_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [mem_doubleSector_iff] at hz
  rcases hz with hw | hneg
  · rw [mem_sectorPlus_iff_re_im hβ_pos.le hβ_lt_pi2] at hw
    obtain ⟨hw_re, hw_im, hw_tan⟩ := hw
    rw [htanβ] at hw_tan
    by_cases hwM : z.re ≤ M
    · have hmemK : ((x + z.re : ℝ) : ℂ) ∈ K :=
        ⟨x + z.re, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
      have hdist : dist ((x : ℂ) + z) ((x + z.re : ℝ) : ℂ) < δ := by
        rw [dist_eq_norm]
        have hdiff : ((x : ℂ) + z) - ((x + z.re : ℝ) : ℂ) = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hw_im]
        have ht₀_le : t₀ ≤ δ / (2 * M) := min_le_right _ _
        have h1 : z.im ≤ t₀ * M := hw_tan.trans (mul_le_mul_of_nonneg_left hwM ht₀_pos.le)
        have h2 : t₀ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht₀_le hM_pos.le
        have h3 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM_pos.ne']
        linarith
      exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨_, hmemK, hdist⟩)
    · push Not at hwM
      have hsec : (x : ℂ) + z ∈ sectorPlus α := by
        rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
        simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
        have hre_pos : z.re / 2 ≤ x + z.re := by linarith [neg_le_abs x]
        have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
        have ht₀_le : t₀ ≤ Real.tan α / 2 := min_le_left _ _
        have h1 : z.im ≤ (Real.tan α / 2) * z.re :=
          hw_tan.trans (mul_le_mul_of_nonneg_right ht₀_le hw_re)
        have h2 : (z.re / 2) * Real.tan α ≤ (x + z.re) * Real.tan α :=
          mul_le_mul_of_nonneg_right hre_pos htan_pos.le
        exact ⟨by linarith, hw_im,
          by linarith [show (Real.tan α / 2) * z.re = (z.re / 2) * Real.tan α by ring]⟩
      exact hS (sectorPlus_subset_doubleSector α hsec)
  · rw [mem_sectorPlus_iff_re_im hβ_pos.le hβ_lt_pi2] at hneg
    obtain ⟨hre_n, him_n, htan_n⟩ := hneg
    simp only [neg_re, neg_im] at hre_n him_n htan_n
    rw [htanβ] at htan_n
    by_cases hzM : -z.re ≤ M
    · have hmemK : ((x + z.re : ℝ) : ℂ) ∈ K :=
        ⟨x + z.re, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
      have hdist : dist ((x : ℂ) + z) ((x + z.re : ℝ) : ℂ) < δ := by
        rw [dist_eq_norm]
        have hdiff : ((x : ℂ) + z) - ((x + z.re : ℝ) : ℂ) = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonpos (by linarith)]
        have ht₀_le : t₀ ≤ δ / (2 * M) := min_le_right _ _
        have h1 : -z.im ≤ t₀ * M := htan_n.trans (mul_le_mul_of_nonneg_left hzM ht₀_pos.le)
        have h2 : t₀ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht₀_le hM_pos.le
        have h3 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM_pos.ne']
        linarith
      exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨_, hmemK, hdist⟩)
    · push Not at hzM
      have hsec : -((x : ℂ) + z) ∈ sectorPlus α := by
        rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
        simp only [neg_add_rev, add_re, neg_re, ofReal_re, add_im, neg_im, ofReal_im, neg_zero,
          add_zero]
        have hre_pos : (-z.re) / 2 ≤ -z.re + -x := by linarith [le_abs_self x]
        have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
        have ht₀_le : t₀ ≤ Real.tan α / 2 := min_le_left _ _
        have h1 : -z.im ≤ (Real.tan α / 2) * (-z.re) :=
          htan_n.trans (mul_le_mul_of_nonneg_right ht₀_le hre_n)
        have h2 : ((-z.re) / 2) * Real.tan α ≤ (-z.re + -x) * Real.tan α :=
          mul_le_mul_of_nonneg_right hre_pos htan_pos.le
        exact ⟨by linarith, him_n,
          by linarith [show (Real.tan α / 2) * (-z.re) = ((-z.re) / 2) * Real.tan α by ring]⟩
      exact hS (by simpa using neg_mem_doubleSector (sectorPlus_subset_doubleSector α hsec))

/-- Wave function extended to `t = 0` by `Ψ(0, x; F) = F(x)`. -/
noncomputable def waveFunctionExt (G : ℝ → ℝ → ℂ → ℂ) (F : ℝ → ℂ) (t x : ℝ) : ℂ :=
  if t = 0 then F x else waveFunction G F t x

@[simp]
theorem waveFunctionExt_zero (G : ℝ → ℝ → ℂ → ℂ) (F : ℝ → ℂ) (x : ℝ) :
    waveFunctionExt G F 0 x = F x :=
  ite_eq_left_iff.mpr fun h => False.elim (h rfl)

theorem waveFunctionExt_of_ne_zero (G : ℝ → ℝ → ℂ → ℂ) (F : ℝ → ℂ) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    waveFunctionExt G F t x = waveFunction G F t x :=
  ite_eq_right_iff.mpr fun h => False.elim (ht h)

private lemma integrable_exp_neg_quad_add_lin_abs {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-p * y ^ 2 + q * |y|)) := by
  have hint := integrable_exp_neg_mul_sq hp
  have hshift_pos := (hint.comp_sub_right (q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  have hshift_neg := (hint.comp_sub_right (-q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine hshift_neg.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only [Function.comp_def]
    rw [abs_of_nonpos hy, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring
  · refine hshift_pos.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only [Function.comp_def]
    rw [abs_of_nonneg hy.le, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring

private lemma re_I_mul_mul_cexp_sq (a β y : ℝ) :
    (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) ^ 2).re =
      -a * Real.sin (2 * β) * y ^ 2 := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℂ) * (Complex.I * (β : ℂ)) = ((2 * β : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, mul_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add, sq]
  nlinarith [Real.sin_two_mul β]

/-- **Theorem 3.6** (`satz_Convergence_wavefunction`, `main.tex:672-701`):
Suppose `F` and `F_n` are holomorphic on `hG.Ω` with exponential norm bounds, and
`‖F z - F_n z‖ ≤ L n * exp (C * ‖z‖)` on `hG.Ω` with `L n → 0` as `n → ∞`. Then
`waveFunctionExt G (fun y => F_n y) t x → waveFunctionExt G (fun y => F y) t x` uniformly on
every compact subset `K ⊆ timeIntervalZero T ×ˢ univ`. -/
theorem waveFunction_tendsto_uniformlyOn_compact {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {Fn : ℕ → ℂ → ℂ} (hfn : ∀ n : ℕ, DifferentiableOn ℂ (Fn n) hG.Ω)
    {An Bn : ℕ → ℝ} (hAn : ∀ n : ℕ, 0 ≤ An n) (hBn : ∀ n : ℕ, 0 ≤ Bn n)
    (hboundn : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖Fn n z‖ ≤ An n * Real.exp (Bn n * ‖z‖))
    {C : ℝ} (hC : 0 ≤ C) {L : ℕ → ℝ} (hL_nn : ∀ n : ℕ, 0 ≤ L n)
    (hL_bound : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖F z - Fn n z‖ ≤ L n * Real.exp (C * ‖z‖))
    (hL_lim : Tendsto L atTop (𝓝 0))
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ timeIntervalZero T ×ˢ univ) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => Fn n y) p.1 p.2)
      (fun (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => F y) p.1 p.2)
      atTop K := by
  by_cases hK_emp : K = ∅
  · subst hK_emp
    simp [TendstoUniformlyOn]
  have hK_ne : K.Nonempty := nonempty_iff_ne_empty.mpr hK_emp
  obtain ⟨⟨t₀, x₀⟩, htx₀⟩ := hK_ne
  have ht₀_mem : t₀ ∈ timeIntervalZero T := (hK_sub htx₀).1
  rw [mem_timeIntervalZero_iff] at ht₀_mem
  have hK₁_comp : IsCompact (Prod.fst '' K) := hK_comp.image continuous_fst
  have hK₂_comp : IsCompact (Prod.snd '' K) := hK_comp.image continuous_snd
  obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
    hK₁_comp.exists_isMaxOn ⟨t₀, (t₀, x₀), htx₀, rfl⟩ continuousOn_id
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hK₂_comp.exists_isMinOn ⟨x₀, (t₀, x₀), htx₀, rfl⟩ continuousOn_id
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ :=
    hK₂_comp.exists_isMaxOn ⟨x₀, (t₀, x₀), htx₀, rfl⟩ continuousOn_id
  have htmax_T : (tmax : EReal) < T := by
    obtain ⟨p, hpK, rfl⟩ := htmax_mem
    exact (mem_timeIntervalZero_iff.mp (hK_sub hpK).1).2
  have hbox_sub : (Icc 0 tmax ×ˢ Icc xmin xmax) ⊆ timeIntervalZero T ×ˢ univ := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    refine ⟨?_, mem_univ x⟩
    rw [mem_timeIntervalZero_iff]
    exact ⟨EReal.coe_nonneg.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) htmax_T⟩
  have hbox_comp : IsCompact (Icc 0 tmax ×ˢ Icc xmin xmax) :=
    isCompact_Icc.prod isCompact_Icc
  have hbox_ne : (Icc 0 tmax ×ˢ Icc xmin xmax).Nonempty := by
    refine ⟨(0, xmin), ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩
    · exact (EReal.coe_nonneg.mp ht₀_mem.1).trans (htmax_max (mem_image_of_mem _ htx₀))
    · exact (hxmin_min (mem_image_of_mem _ htx₀)).trans (hxmax_max (mem_image_of_mem _ htx₀))
  obtain ⟨β, hβ, hβ_sub⟩ := exists_doubleSector_shift_subset_Icc
    hG.hΩ hG.hα₀ hG.hαπ hG.hS xmin xmax
  have hβ_lt_pi2 : β < Real.pi / 2 := hβ.2.trans_lt hG.hαπ
  have hsin2β_pos : 0 < Real.sin (2 * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith)
  obtain ⟨p_A, _, hp_A⟩ := hbox_comp.exists_isMaxOn hbox_ne (hG.hA₀_cont.mono hbox_sub)
  obtain ⟨p_B, _, hp_B⟩ := hbox_comp.exists_isMaxOn hbox_ne (hG.hB₀_cont.mono hbox_sub)
  let A₀_max : ℝ := max 0 (hG.A₀_ext p_A.1 p_A.2)
  let B₀_max : ℝ := max 0 (hG.B₀_ext p_B.1 p_B.2)
  have hA₀_le : ∀ t ∈ Icc 0 tmax, ∀ x ∈ Icc xmin xmax, hG.A₀_ext t x ≤ A₀_max :=
    fun t ht x hx => (hp_A (show (t, x) ∈ Icc 0 tmax ×ˢ Icc xmin xmax from ⟨ht, hx⟩)).trans
      (le_max_right _ _)
  have hB₀_le : ∀ t ∈ Icc 0 tmax, ∀ x ∈ Icc xmin xmax, hG.B₀_ext t x ≤ B₀_max :=
    fun t ht x hx => (hp_B (show (t, x) ∈ Icc 0 tmax ×ˢ Icc xmin xmax from ⟨ht, hx⟩)).trans
      (le_max_right _ _)
  have ha_lb : ∃ a_min > 0, ∀ t ∈ Ioc 0 tmax, a_min ≤ hG.a t := by
    by_cases htm0 : tmax ≤ 0
    · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
      linarith [ht.1, ht.2]
    · have hlim_ev : ∀ᶠ t in 𝓝[>] 0, 1 ≤ hG.a t := hG.ha_lim (eventually_ge_atTop 1)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_ev
      obtain ⟨δ, hδ_pos, hδ_a⟩ := hlim_ev
      let t₁ : ℝ := min (δ / 2) tmax
      have ht₁_pos : 0 < t₁ := lt_min (by positivity) (not_le.mp htm0)
      have ht₁_le : t₁ ≤ tmax := min_le_right _ _
      have hIcc_sub : Icc t₁ tmax ⊆ timeInterval T := by
        intro t ht
        rw [mem_timeInterval_iff]
        exact ⟨EReal.coe_pos.mpr (ht₁_pos.trans_le ht.1),
          lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) htmax_T⟩
      have ha_cont : ContinuousOn hG.a (Icc t₁ tmax) := by
        have hac := (hG.ha_ac.continuousOn (convex_timeInterval T)).mono hIcc_sub
        exact Complex.continuous_re.comp_continuousOn hac
      obtain ⟨t_m, ht_m, ht_m_min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr ht₁_le) ha_cont
      refine ⟨min 1 (hG.a t_m), lt_min zero_lt_one (hG.ha_pos t_m (hIcc_sub ht_m)), ?_⟩
      intro t ht
      by_cases hlt : t < δ
      · have hdist : dist t 0 < δ := by
          simpa [Real.dist_eq, abs_of_pos ht.1] using hlt
        exact (min_le_left _ _).trans (hδ_a hdist ht.1)
      · push Not at hlt
        have ht_in : t ∈ Icc t₁ tmax := ⟨(min_le_left _ _).trans (by linarith), ht.2⟩
        exact (min_le_right _ _).trans (ht_m_min ht_in)
  obtain ⟨a_min, ha_min_pos, ha_min_le⟩ := ha_lb
  let X_max : ℝ := max |xmin| |xmax|
  have hX_le : ∀ x ∈ Icc xmin xmax, |x| ≤ X_max := by
    intro x hx
    rw [abs_le]
    have h1 : -X_max ≤ xmin := (neg_abs_le xmin).trans' (neg_le_neg (le_max_left _ _))
    have h2 : xmax ≤ X_max := (le_abs_self xmax).trans (le_max_right _ _)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let q_max : ℝ := (B₀_max + C) / Real.sqrt a_min
  let C_int : ℝ := ∫ u : ℝ, Real.exp (-Real.sin (2 * β) * u ^ 2 + q_max * |u|)
  let M_box : ℝ :=
    max (Real.exp (C * X_max)) (A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int)
  have hdiff_bound : ∀ n : ℕ, ∀ p ∈ K,
      ‖waveFunctionExt G (fun y : ℝ => Fn n y) p.1 p.2 -
        waveFunctionExt G (fun y : ℝ => F y) p.1 p.2‖ ≤ M_box * L n := by
    intro n ⟨t, x⟩ hpK
    rw [norm_sub_rev]
    have ht_zero_mem := mem_timeIntervalZero_iff.mp (hK_sub hpK).1
    have ht_mem : t ∈ Icc 0 tmax :=
      ⟨EReal.coe_nonneg.mp ht_zero_mem.1, htmax_max (mem_image_of_mem _ hpK)⟩
    have hx_mem : x ∈ Icc xmin xmax :=
      ⟨hxmin_min (mem_image_of_mem _ hpK), hxmax_max (mem_image_of_mem _ hpK)⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [waveFunctionExt_zero]
      have hxΩ : (x : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
      have hb := hL_bound n x hxΩ
      rw [Complex.norm_real] at hb
      calc
        ‖F x - Fn n x‖ ≤ L n * Real.exp (C * |x|) := hb
        _ ≤ L n * Real.exp (C * X_max) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hX_le x hx_mem) hC)) (hL_nn n)
        _ ≤ L n * M_box := mul_le_mul_of_nonneg_left (le_max_left _ _) (hL_nn n)
        _ = M_box * L n := mul_comm _ _
    · have ht_T : t ∈ timeInterval T :=
        mem_timeInterval_iff.mpr
          ⟨EReal.coe_pos.mpr (lt_of_le_of_ne ht_mem.1 (Ne.symm ht0)), ht_zero_mem.2⟩
      have ht_Ioc : t ∈ Ioc 0 tmax := ⟨lt_of_le_of_ne ht_mem.1 (Ne.symm ht0), ht_mem.2⟩
      rw [waveFunctionExt_of_ne_zero G _ ht0, waveFunctionExt_of_ne_zero G _ ht0]
      obtain ⟨hint_F, hrot_F⟩ := waveFunction_eq_shiftedRotatedIntegral
        hG hf hA hB hbound ht_T x hβ (hβ_sub x hx_mem)
      obtain ⟨hint_Fn, hrot_Fn⟩ := waveFunction_eq_shiftedRotatedIntegral
        hG (hfn n) (hAn n) (hBn n) (hboundn n) ht_T x hβ (hβ_sub x hx_mem)
      rw [hrot_F, hrot_Fn, ← mul_sub, ← integral_sub hint_F hint_Fn, norm_mul,
        mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
      let γx : ℝ → ℂ := fun y => (x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))
      have hint_dom : Integrable (fun y : ℝ =>
          L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
            Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (B₀_max + C) * |y|)) := by
        simpa [neg_mul] using
          (integrable_exp_neg_quad_add_lin_abs (mul_pos (hG.ha_pos t ht_T) hsin2β_pos)
            (B₀_max + C)).const_mul (L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max))
      have hnorm_le : ‖∫ y : ℝ, (G t x (γx y) * F (γx y) - G t x (γx y) * Fn n (γx y))‖ ≤
          ∫ y : ℝ, L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
            Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (B₀_max + C) * |y|) := by
        refine norm_integral_le_of_norm_le hint_dom (Filter.Eventually.of_forall fun y => ?_)
        have hzΩ : γx y ∈ hG.Ω := hβ_sub x hx_mem _
          (mul_cexp_mem_doubleSector hβ.1.le (by linarith [hβ_lt_pi2, Real.pi_pos]) y)
        have hsub_eq : G t x (γx y) * F (γx y) - G t x (γx y) * Fn n (γx y) =
            Complex.exp (Complex.I * (hG.a t : ℂ) *
              ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) ^ 2) *
              hG.Gtilde t x (γx y) * (F (γx y) - Fn n (γx y)) := by
          dsimp only [γx]
          rw [hG.hdecomp t ht_T x _ hzΩ]
          have hexp_eq : Complex.I * (hG.a t : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ)) - (x : ℂ)) ^ 2 =
              Complex.I * (hG.a t : ℂ) *
                ((y : ℂ) * Complex.exp (Complex.I * (β : ℂ))) ^ 2 := by ring
          rw [hexp_eq]
          ring
        have hnorm_γx : ‖γx y‖ ≤ X_max + |y| := by
          dsimp only [γx]
          calc
            ‖(x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖
              ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ := norm_add_le _ _
            _ = |x| + |y| := by
                rw [norm_mul, mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
                simp only [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ X_max + |y| := by linarith [hX_le x hx_mem]
        rw [hsub_eq, norm_mul, norm_mul, Complex.norm_exp, re_I_mul_mul_cexp_sq]
        have h1 : ‖hG.Gtilde t x (γx y)‖ ≤ hG.A₀ t x * Real.exp (hG.B₀ t x * (X_max + |y|)) :=
          (hG.hbound₀ t ht_T x _ hzΩ).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hnorm_γx (hG.hB₀_nn t ht_T x))) (hG.hA₀_nn t ht_T x))
        have h2 : ‖F (γx y) - Fn n (γx y)‖ ≤ L n * Real.exp (C * (X_max + |y|)) :=
          (hL_bound n _ hzΩ).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hnorm_γx hC)) (hL_nn n))
        have hB₀_max : hG.B₀ t x ≤ B₀_max := by
          rw [hG.hB₀_eq t ht_T x]
          exact hB₀_le t ht_mem x hx_mem
        have hmul_pos : 0 ≤ Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
            (hG.A₀ t x * Real.exp (hG.B₀ t x * (X_max + |y|))) :=
          mul_nonneg (Real.exp_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht_T x) (Real.exp_nonneg _))
        have hle_prod : Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
            ‖hG.Gtilde t x (γx y)‖ * ‖F (γx y) - Fn n (γx y)‖ ≤
            Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
              (hG.A₀ t x * Real.exp (hG.B₀ t x * (X_max + |y|))) *
              (L n * Real.exp (C * (X_max + |y|))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)) h2
            (norm_nonneg _) hmul_pos
        have heq_prod : Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
              (hG.A₀ t x * Real.exp (hG.B₀ t x * (X_max + |y|))) *
              (L n * Real.exp (C * (X_max + |y|))) =
            L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
              Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (hG.B₀ t x + C) * |y|) := by
          calc
            Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
                  (hG.A₀ t x * Real.exp (hG.B₀ t x * (X_max + |y|))) *
                  (L n * Real.exp (C * (X_max + |y|)))
              = Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
                  (hG.A₀ t x * (Real.exp (hG.B₀ t x * X_max) * Real.exp (hG.B₀ t x * |y|))) *
                  (L n * (Real.exp (C * X_max) * Real.exp (C * |y|))) := by
                rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
            _ = L n * hG.A₀ t x * (Real.exp (hG.B₀ t x * X_max) * Real.exp (C * X_max)) *
                  (Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2) *
                    Real.exp (hG.B₀ t x * |y|) * Real.exp (C * |y|)) := by ring
            _ = L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
                  Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (hG.B₀ t x + C) * |y|) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                have e1 : hG.B₀ t x * X_max + C * X_max = (hG.B₀ t x + C) * X_max := by ring
                have e2 : -hG.a t * Real.sin (2 * β) * y ^ 2 + hG.B₀ t x * |y| + C * |y| =
                    -hG.a t * Real.sin (2 * β) * y ^ 2 + (hG.B₀ t x + C) * |y| := by ring
                rw [e1, e2]
        have hmono_prod : L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
              Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (hG.B₀ t x + C) * |y|) ≤
            L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
              Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (B₀_max + C) * |y|) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg (mul_nonneg (hL_nn n) (hG.hA₀_nn t ht_T x)) (Real.exp_nonneg _))
          linarith [mul_le_mul_of_nonneg_right (add_le_add_right hB₀_max C) (abs_nonneg y)]
        exact (hle_prod.trans_eq heq_prod).trans hmono_prod
      let s : ℝ := Real.sqrt (hG.a t)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (hG.ha_pos t ht_T)
      have hs_sq : s ^ 2 = hG.a t := Real.sq_sqrt (hG.ha_pos t ht_T).le
      have hscale : (∫ y : ℝ, Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (B₀_max + C) * |y|)) =
          s⁻¹ * ∫ u : ℝ, Real.exp (-Real.sin (2 * β) * u ^ 2 +
            ((B₀_max + C) / s) * |u|) := by
        have hcomp := Measure.integral_comp_mul_left
          (fun u : ℝ => Real.exp (-Real.sin (2 * β) * u ^ 2 + ((B₀_max + C) / s) * |u|))
          s
        rw [abs_inv, abs_of_pos hs_pos, smul_eq_mul] at hcomp
        rw [← hcomp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        congr 1
        rw [abs_mul, abs_of_pos hs_pos, ← hs_sq]
        field_simp [hs_pos.ne']
      have hint_le_C : (∫ u : ℝ, Real.exp (-Real.sin (2 * β) * u ^ 2 +
          ((B₀_max + C) / s) * |u|)) ≤ C_int := by
        refine integral_mono
          (integrable_exp_neg_quad_add_lin_abs hsin2β_pos _)
          (integrable_exp_neg_quad_add_lin_abs hsin2β_pos _) fun u => ?_
        refine Real.exp_le_exp.mpr ?_
        have hdiv_le : (B₀_max + C) / s ≤ q_max :=
          div_le_div_of_nonneg_left (add_nonneg (le_max_left _ _) hC)
            (Real.sqrt_pos.mpr ha_min_pos) (Real.sqrt_le_sqrt (ha_min_le t ht_Ioc))
        linarith [mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg u)]
      have hA₀_s : hG.A₀ t x * s⁻¹ ≤ A₀_max := by
        rw [← div_eq_mul_inv, hG.hA₀_eq t ht_T x]
        exact hA₀_le t ht_mem x hx_mem
      have hB₀_exp : Real.exp ((hG.B₀ t x + C) * X_max) ≤ Real.exp ((B₀_max + C) * X_max) := by
        gcongr
        rw [hG.hB₀_eq t ht_T x]
        exact hB₀_le t ht_mem x hx_mem
      have hC_int_nn : 0 ≤ C_int := integral_nonneg fun _ => Real.exp_nonneg _
      have hint_u_nn : 0 ≤ ∫ u : ℝ,
          Real.exp (-Real.sin (2 * β) * u ^ 2 + ((B₀_max + C) / s) * |u|) :=
        integral_nonneg fun _ => Real.exp_nonneg _
      have heq_rhs : (∫ y : ℝ, L n * hG.A₀ t x * Real.exp ((hG.B₀ t x + C) * X_max) *
          Real.exp (-hG.a t * Real.sin (2 * β) * y ^ 2 + (B₀_max + C) * |y|)) =
          L n * (hG.A₀ t x * s⁻¹) * Real.exp ((hG.B₀ t x + C) * X_max) *
            ∫ u : ℝ, Real.exp (-Real.sin (2 * β) * u ^ 2 + ((B₀_max + C) / s) * |u|) := by
        rw [integral_const_mul, hscale]
        ring
      have hle_rhs : L n * (hG.A₀ t x * s⁻¹) * Real.exp ((hG.B₀ t x + C) * X_max) *
            ∫ u : ℝ, Real.exp (-Real.sin (2 * β) * u ^ 2 + ((B₀_max + C) / s) * |u|) ≤
          L n * A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int := by
        have h1 : L n * (hG.A₀ t x * s⁻¹) ≤ L n * A₀_max :=
          mul_le_mul_of_nonneg_left hA₀_s (hL_nn n)
        have h2 : L n * (hG.A₀ t x * s⁻¹) * Real.exp ((hG.B₀ t x + C) * X_max) ≤
            L n * A₀_max * Real.exp ((B₀_max + C) * X_max) :=
          mul_le_mul h1 hB₀_exp (Real.exp_nonneg _) (mul_nonneg (hL_nn n) (le_max_left _ _))
        exact mul_le_mul h2 hint_le_C hint_u_nn
          (mul_nonneg (mul_nonneg (hL_nn n) (le_max_left _ _)) (Real.exp_nonneg _))
      have hnorm_le' : ‖∫ y : ℝ, (G t x (γx y) * F (γx y) - G t x (γx y) * Fn n (γx y))‖ ≤
          L n * A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int :=
        (hnorm_le.trans_eq heq_rhs).trans hle_rhs
      have hfinal : L n * A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int ≤ M_box * L n := by
        calc
          L n * A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int
            = (A₀_max * Real.exp ((B₀_max + C) * X_max) * C_int) * L n := by ring
          _ ≤ M_box * L n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hL_nn n)
      convert hnorm_le'.trans hfinal using 2
      simp [γx, mul_comm]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim' : Tendsto (fun n : ℕ => M_box * L n) atTop (𝓝 0) := by
    simpa using hL_lim.const_mul M_box
  filter_upwards [hlim' (Iio_mem_nhds hε)] with n hn p hpK
  rw [dist_eq_norm, norm_sub_rev]
  exact (hdiff_bound n p hpK).trans_lt hn

/-- Corollary of **Theorem 3.6** (`satz_Convergence_wavefunction`, `Eq_A1_convergence`,
`main.tex:675`):
Formulation in terms of `L_n := sSup {‖F z - F_n z‖ * exp (-C * ‖z‖) | z ∈ hG.Ω} → 0`. -/
theorem waveFunction_tendsto_uniformlyOn_compact_of_sSup {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {Fn : ℕ → ℂ → ℂ} (hfn : ∀ n : ℕ, DifferentiableOn ℂ (Fn n) hG.Ω)
    {An Bn : ℕ → ℝ} (hAn : ∀ n : ℕ, 0 ≤ An n) (hBn : ∀ n : ℕ, 0 ≤ Bn n)
    (hboundn : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖Fn n z‖ ≤ An n * Real.exp (Bn n * ‖z‖))
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n : ℕ, BddAbove ((fun z : ℂ => ‖F z - Fn n z‖ * Real.exp (-C * ‖z‖)) '' hG.Ω))
    (hsup_lim : Tendsto (fun n : ℕ =>
      sSup ((fun z : ℂ => ‖F z - Fn n z‖ * Real.exp (-C * ‖z‖)) '' hG.Ω)) atTop (𝓝 0))
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ timeIntervalZero T ×ˢ univ) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => Fn n y) p.1 p.2)
      (fun (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => F y) p.1 p.2)
      atTop K := by
  let L : ℕ → ℝ := fun n =>
    sSup ((fun z : ℂ => ‖F z - Fn n z‖ * Real.exp (-C * ‖z‖)) '' hG.Ω)
  have hL_nn : ∀ n : ℕ, 0 ≤ L n := by
    intro n
    have h0Ω : (0 : ℂ) ∈ hG.Ω := hG.hS (by simpa using ofReal_mem_doubleSector (x := 0) hG.hα₀.le)
    exact le_trans (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (le_csSup (hbdd n) ⟨0, h0Ω, rfl⟩)
  have hL_bound : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖F z - Fn n z‖ ≤ L n * Real.exp (C * ‖z‖) := by
    intro n z hz
    have hle := le_csSup (hbdd n) ⟨z, hz, rfl⟩
    calc
      ‖F z - Fn n z‖
        = (‖F z - Fn n z‖ * Real.exp (-C * ‖z‖)) * Real.exp (C * ‖z‖) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
      _ ≤ L n * Real.exp (C * ‖z‖) := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  exact waveFunction_tendsto_uniformlyOn_compact hG hf hA hB hbound hfn hAn hBn hboundn
    hC hL_nn hL_bound hsup_lim hK_comp hK_sub

end Papers.arxiv_2102_11795
