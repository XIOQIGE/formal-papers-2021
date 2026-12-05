module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5.2: Single Particle Model with Phase Transition and Mass Conservation

Formalizes Section 5.2 of Koga and Krstic (`arXiv:2111.11617v1`): interfacial area, molar flux
balance, Butler-Volmer kinetics and unique overpotential solvability, electrode potentials and
output voltage, moving-boundary volumetric averages, Lemma 2 (`lemma2_lithium_mass_conservation`),
shrinking-core monotonicity (`Ch8:rem:shrinking`), the multi-phase non-equilibrium interface mass
balance (`root.tex:1308-1315`), and Table 3 LFP non-vacuity witnesses.

## Formalization Notes

None for the SPM model equations and mass-conservation identities formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11617

open Filter MeasureTheory Set Topology PDE.Backstepping

/-! ### 1. Interfacial Area, Molar Fluxes, and Butler-Volmer Kinetics -/

/-- Interfacial surface area per unit volume `a_{s,±} = 3 ε_{s,±} / R_{p,±}`. -/
def interfacialArea (eps Rp : ℝ) : ℝ := 3 * eps / Rp

/-- Definitional unfolding of `interfacialArea`. -/
theorem interfacialArea_def (eps Rp : ℝ) : interfacialArea eps Rp = 3 * eps / Rp := by rfl

/-- Ionic molar flux at the positive electrode `j_{n,+} = -I / (a_{s,+} F L_+)`. -/
def molarFluxPos (epsPos RpPos LPos F I : ℝ) : ℝ :=
  -(I / (interfacialArea epsPos RpPos * F * LPos))

/-- Definitional unfolding of `molarFluxPos`. -/
theorem molarFluxPos_def (epsPos RpPos LPos F I : ℝ) :
    molarFluxPos epsPos RpPos LPos F I =
      -(I / (interfacialArea epsPos RpPos * F * LPos)) := by rfl

/-- Ionic molar flux at the negative electrode `j_{n,-} = I / (a_{s,-} F L_-)`. -/
def molarFluxNeg (epsNeg RpNeg LNeg F I : ℝ) : ℝ :=
  I / (interfacialArea epsNeg RpNeg * F * LNeg)

/-- Definitional unfolding of `molarFluxNeg`. -/
theorem molarFluxNeg_def (epsNeg RpNeg LNeg F I : ℝ) :
    molarFluxNeg epsNeg RpNeg LNeg F I =
      I / (interfacialArea epsNeg RpNeg * F * LNeg) := by rfl

/-- Exact balance of total ionic molar fluxes across the two electrodes:
`-a_{s,-} L_- j_{n,-} - a_{s,+} L_+ j_{n,+} = 0`. -/
theorem molarFlux_balance {epsNeg RpNeg LNeg epsPos RpPos LPos F I : ℝ}
    (hNeg : interfacialArea epsNeg RpNeg * LNeg ≠ 0)
    (hPos : interfacialArea epsPos RpPos * LPos ≠ 0) (hF : F ≠ 0) :
    -(interfacialArea epsNeg RpNeg * LNeg * molarFluxNeg epsNeg RpNeg LNeg F I) -
      interfacialArea epsPos RpPos * LPos * molarFluxPos epsPos RpPos LPos F I = 0 := by
  rw [molarFluxNeg_def, molarFluxPos_def]
  field_simp [left_ne_zero_of_mul hNeg, right_ne_zero_of_mul hNeg,
    left_ne_zero_of_mul hPos, right_ne_zero_of_mul hPos, hF]; ring

/-- Exchange current density
`i_{0,±} = F k_± c_{ss,±}^{α_c} (c_{e,0} (c_{s,max,±} - c_{ss,±}))^{α_a}`. -/
def exchangeCurrentDensity (F k css ce0 csMax ac aa : ℝ) : ℝ :=
  F * k * css ^ ac * (ce0 * (csMax - css)) ^ aa

/-- Definitional unfolding of `exchangeCurrentDensity`. -/
theorem exchangeCurrentDensity_def (F k css ce0 csMax ac aa : ℝ) :
    exchangeCurrentDensity F k css ce0 csMax ac aa =
      F * k * css ^ ac * (ce0 * (csMax - css)) ^ aa := by rfl

/-- Positivity of the exchange current density for `0 < c_{ss} < c_{s,max}` and positive kinetic
and electrolyte parameters. -/
theorem exchangeCurrentDensity_pos {F k css ce0 csMax ac aa : ℝ}
    (hF : 0 < F) (hk : 0 < k) (hcss_pos : 0 < css) (hcss_lt : css < csMax) (hce0 : 0 < ce0) :
    0 < exchangeCurrentDensity F k css ce0 csMax ac aa := by
  rw [exchangeCurrentDensity_def]
  have h1 := Real.rpow_pos_of_pos hcss_pos ac
  have h2 := Real.rpow_pos_of_pos (mul_pos hce0 (sub_pos.mpr hcss_lt)) aa
  positivity

/-- Butler-Volmer molar flux relation:
`(i_0 / F) * (exp((α_a F / (R T)) η) - exp(-(α_c F / (R T)) η))`. -/
def butlerVolmerFlux (i0 F aa ac R T η : ℝ) : ℝ :=
  (i0 / F) * (Real.exp ((aa * F / (R * T)) * η) - Real.exp (-(ac * F / (R * T)) * η))

/-- Definitional unfolding of `butlerVolmerFlux`. -/
theorem butlerVolmerFlux_def (i0 F aa ac R T η : ℝ) :
    butlerVolmerFlux i0 F aa ac R T η =
      (i0 / F) *
        (Real.exp ((aa * F / (R * T)) * η) - Real.exp (-(ac * F / (R * T)) * η)) := by rfl

/-- Electrode solid electric potential
`φ_{s,±} = η_± + U_±(c_{ss,±}) + R_{f,±} F j_{n,±}`. -/
def electrodePotential (η Ucss Rf F jn : ℝ) : ℝ := η + Ucss + Rf * F * jn

/-- Definitional unfolding of `electrodePotential`. -/
theorem electrodePotential_def (η Ucss Rf F jn : ℝ) :
    electrodePotential η Ucss Rf F jn = η + Ucss + Rf * F * jn := by rfl

/-- Cell output voltage `V = φ_{s,+} - φ_{s,-}`. -/
def cellOutputVoltage (phiPos phiNeg : ℝ) : ℝ := phiPos - phiNeg

/-- Definitional unfolding of `cellOutputVoltage`. -/
theorem cellOutputVoltage_def (phiPos phiNeg : ℝ) :
    cellOutputVoltage phiPos phiNeg = phiPos - phiNeg := by rfl

/-- Unique solvability of the Butler-Volmer algebraic equation for the overpotential `η`:
given positive parameters `i_0, F, α_a, α_c, R, T` and any target molar flux `j_n : ℝ`, there
exists a unique overpotential `η` satisfying `butlerVolmerFlux i0 F aa ac R T η = jn`. -/
theorem exists_unique_butlerVolmer_overpotential
    {i0 F aa ac R T : ℝ} (hi0 : 0 < i0) (hF : 0 < F)
    (haa : 0 < aa) (hac : 0 < ac) (hR : 0 < R) (hT : 0 < T) (jn : ℝ) :
    ∃! η : ℝ, butlerVolmerFlux i0 F aa ac R T η = jn := by
  let a := aa * F / (R * T); let b := ac * F / (R * T); let c := i0 / F
  have ⟨ha, hb, hc⟩ : 0 < a ∧ 0 < b ∧ 0 < c := ⟨by positivity, by positivity, by positivity⟩
  let g : ℝ → ℝ := fun η ↦ c * (Real.exp (a * η) - Real.exp (-(b * η)))
  have hg_eq : g = butlerVolmerFlux i0 F aa ac R T :=
    funext fun η ↦ by simp only [g, c, a, b, butlerVolmerFlux_def, neg_mul]
  have hg_mono : StrictMono g := fun x y hxy ↦ mul_lt_mul_of_pos_left
    (sub_lt_sub (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ha))
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy hb)))) hc
  have htop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop ha)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
    simpa only [g, sub_eq_add_neg, Function.comp_apply, id_eq] using mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hη))) _) hc.le
  have hbot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (((tendsto_const_nhds (x := (1 : ℝ))).add_atBot
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atBot_of_neg (neg_neg_of_pos hb))))).const_mul_atBot hc)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    simpa only [g, neg_mul, sub_eq_add_neg, Function.comp_apply, id_eq] using
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ha.le hη)) _) hc.le
  obtain ⟨x₁, hx₁⟩ := (hbot.eventually (eventually_le_atBot jn)).exists
  obtain ⟨x₂, hx₂, hx₁₂⟩ :=
    ((htop.eventually (eventually_ge_atTop jn)).and (eventually_ge_atTop x₁)).exists
  obtain ⟨η, _, hη⟩ := intermediate_value_Icc hx₁₂ (by dsimp only [g]; fun_prop) ⟨hx₁, hx₂⟩
  rw [hg_eq] at hη hg_mono
  exact ⟨η, hη, fun η' hη' ↦ hg_mono.injective (hη'.trans hη.symm)⟩

/-! ### 2. Volumetric Averages, Total Lithium, and Moving-Boundary Calculus -/

/-- Volumetric average lithium concentration in a single-phase spherical particle of radius `Rp`:
`\bar{c}(t) = (3 / Rp^3) ∫_0^{Rp} c(r, t) r^2 dr`. -/
def volAvgSinglePhase (Rp : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / Rp ^ 3) * ∫ r in (0 : ℝ)..Rp, c r t * r ^ 2

/-- Definitional unfolding of `volAvgSinglePhase`. -/
theorem volAvgSinglePhase_def (Rp : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) :
    volAvgSinglePhase Rp c t = (3 / Rp ^ 3) * ∫ r in (0 : ℝ)..Rp, c r t * r ^ 2 := by rfl

/-- Volumetric average lithium concentration in a core-shell two-phase spherical particle of
radius `Rp` with uniform `α`-phase concentration `cα` on `(0, rp(t))` and `β`-phase
concentration `c(r, t)` on `(rp(t), Rp)`. -/
def volAvgTwoPhase (Rp cα : ℝ) (rp : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / Rp ^ 3) * (cα * rp t ^ 3 / 3 + ∫ r in rp t..Rp, c r t * r ^ 2)

/-- Definitional unfolding of `volAvgTwoPhase`. -/
theorem volAvgTwoPhase_def (Rp cα : ℝ) (rp : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) :
    volAvgTwoPhase Rp cα rp c t =
      (3 / Rp ^ 3) * (cα * rp t ^ 3 / 3 + ∫ r in rp t..Rp, c r t * r ^ 2) := by rfl

/-- The two-phase volumetric average equals `(3 / Rp^3) ∫_0^{Rp} c_full(r, t) r^2 dr`, where
`c_full(r, t) = cα` for `r < rp(t)` and `c_full(r, t) = c(r, t)` for `r ≥ rp(t)`. -/
theorem volAvgTwoPhase_eq_piecewise_integral {Rp cα : ℝ} {rp : ℝ → ℝ} {c : ℝ → ℝ → ℝ} {t : ℝ}
    (hrp_nn : 0 ≤ rp t) (hrp_le : rp t ≤ Rp)
    (hc : ContinuousOn (fun r ↦ c r t) (Set.Icc (rp t) Rp)) :
    volAvgTwoPhase Rp cα rp c t =
      (3 / Rp ^ 3) * ∫ r in (0 : ℝ)..Rp, (if r < rp t then cα else c r t) * r ^ 2 := by
  rw [volAvgTwoPhase_def]; congr 1
  have h1_ae : (fun r : ℝ ↦ cα * r ^ 2) =ᵐ[volume.restrict (Set.uIoc 0 (rp t))]
      (fun r : ℝ ↦ (if r < rp t then cα else c r t) * r ^ 2) := by
    have hne : ∀ᵐ r ∂volume, r ∉ ({rp t} : Set ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with r hr_ne hr
    rw [Set.uIoc_of_le hrp_nn] at hr; simp [lt_of_le_of_ne hr.2 hr_ne]
  have h2_ae : (fun r : ℝ ↦ c r t * r ^ 2) =ᵐ[volume.restrict (Set.uIoc (rp t) Rp)]
      (fun r : ℝ ↦ (if r < rp t then cα else c r t) * r ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Set.uIoc_of_le hrp_le] at hr; simp [not_lt.mpr hr.1.le]
  have h1_int : IntervalIntegrable (fun r ↦ cα * r ^ 2) volume 0 (rp t) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 (rp t)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1_int.congr_ae h1_ae)
    (((hc.mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hrp_le).congr_ae h2_ae),
    ← intervalIntegral.integral_congr_ae_restrict h1_ae,
    ← intervalIntegral.integral_congr_ae_restrict h2_ae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ cα * x ^ 3 / 3)
      (fun r _ ↦ by convert ((hasDerivAt_pow 3 r).const_mul cα).div_const 3 using 1; ring)
      h1_int]
  ring

/-- Total amount of solid-phase lithium `n_Li(t)` (moles per unit area) across both electrodes:
`n_Li(t) = ε_{s,-} L_- \bar{c}_{s,-}(t) + ε_{s,+} L_+ \bar{c}_{s,+}(t)`. -/
def totalLithium (epsNeg LNeg RpNeg epsPos LPos RpPos cα : ℝ)
    (rp : ℝ → ℝ) (cNeg cPos : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  epsNeg * LNeg * volAvgSinglePhase RpNeg cNeg t +
    epsPos * LPos * volAvgTwoPhase RpPos cα rp cPos t

/-- Definitional unfolding of `totalLithium`. -/
theorem totalLithium_def (epsNeg LNeg RpNeg epsPos LPos RpPos cα : ℝ)
    (rp : ℝ → ℝ) (cNeg cPos : ℝ → ℝ → ℝ) (t : ℝ) :
    totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t =
      epsNeg * LNeg * volAvgSinglePhase RpNeg cNeg t +
        epsPos * LPos * volAvgTwoPhase RpPos cα rp cPos t := by rfl

private lemma continuousOn_integral_moving_lower {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    {rp : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hrp_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ rp t) (hrp_le : ∀ t ∈ Set.Icc 0 T, rp t ≤ b)
    (hrp_cont : ContinuousOn rp (Set.Icc 0 T))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun t ↦ ∫ r in rp t..b, F r t) (Set.Icc 0 T) := by
  let R := Set.Icc 0 b ×ˢ Set.Icc 0 T; let G : ℝ × ℝ → ℝ := fun p ↦ F (max p.1 (rp p.2)) p.2
  have hG_cont : ContinuousOn G R := hF_cont.comp ((continuous_fst.continuousOn.sup
    (hrp_cont.comp continuous_snd.continuousOn (fun _ (hp : _ ∈ R) ↦ hp.2))).prodMk
      continuous_snd.continuousOn) fun p hp ↦ ⟨hp.2, le_max_right _ _,
        max_le hp.1.2 (hrp_le p.2 hp.2)⟩
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨pM, _, hpM_max⟩ :=
    hR_comp.exists_isMaxOn ⟨(b, 0), ⟨⟨hb, le_rfl⟩, ⟨le_rfl, hT⟩⟩⟩ hG_cont.norm
  set M := ‖G pM‖ + 1; have hM_pos : 0 < M := by positivity
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hR_comp.uniformContinuousOn_of_continuous hG_cont) (ε / (2 * (b + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousOn_iff.mp hrp_cont t₀ ht₀ (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hdist₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hrp_close : |rp t - rp t₀| < ε / (2 * M) := by
    simpa [Real.dist_eq] using hδ₂ t ht (lt_of_lt_of_le hdist (min_le_right _ _))
  have hint_eq (τ) (hτ : τ ∈ Set.Icc 0 T) :
      (∫ r in rp τ..b, F r τ) = ∫ r in rp τ..b, G (r, τ) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le (hrp_le τ hτ)] at hr; simp only [G, max_eq_left hr.1]
  have hint_Icc {τ u v : ℝ} (hτ : τ ∈ Set.Icc 0 T) (hu : u ∈ Set.Icc 0 b) (hv : v ∈ Set.Icc 0 b) :
      IntervalIntegrable (fun r ↦ G (r, τ)) volume u v :=
    ((hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r
      (hr : r ∈ Set.Icc 0 b) ↦ ⟨hr, hτ⟩).mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  have hrt : rp t ∈ Set.Icc 0 b := ⟨hrp_nn t ht, hrp_le t ht⟩
  have hrt0 : rp t₀ ∈ Set.Icc 0 b := ⟨hrp_nn t₀ ht₀, hrp_le t₀ ht₀⟩
  have hmain : |∫ r in rp t..b, (G (r, t) - G (r, t₀))| < ε / 2 := by
    have hle : |∫ r in rp t..b, (G (r, t) - G (r, t₀))| ≤ ε / (2 * (b + 1)) * (b - rp t) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr (hrp_le t ht))]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := rp t) (b := b) (f := fun r ↦ G (r, t) - G (r, t₀)) (C := ε / (2 * (b + 1)))
        fun r hr ↦ by
          rw [Set.uIoc_of_le (hrp_le t ht)] at hr
          simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ₁
            (r, t) ⟨⟨(hrp_nn t ht).trans hr.1.le, hr.2⟩, ht⟩ (r, t₀)
            ⟨⟨(hrp_nn t ht).trans hr.1.le, hr.2⟩, ht₀⟩
            (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])).le
    linarith [show ε / (2 * (b + 1)) * (b - rp t) < ε / 2 by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [hrp_nn t ht]]
  have htail : |∫ r in rp t..rp t₀, G (r, t₀)| < ε / 2 := by
    have hle : |∫ r in rp t..rp t₀, G (r, t₀)| ≤ M * |rp t₀ - rp t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := rp t) (b := rp t₀) (f := fun r ↦ G (r, t₀)) (C := M) fun r hr ↦ by
          simpa only [Real.norm_eq_abs] using (hpM_max
            ⟨Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hrt hrt0) hr, ht₀⟩).trans
              (by linarith : ‖G pM‖ ≤ M)
    rw [abs_sub_comm] at hle; have hlt := mul_lt_mul_of_pos_left hrp_close hM_pos
    rw [show M * (ε / (2 * M)) = ε / 2 by field_simp [hM_pos.ne']] at hlt; linarith
  have hsplit : (∫ r in rp t..b, G (r, t)) - (∫ r in rp t₀..b, G (r, t₀)) =
      (∫ r in rp t..b, (G (r, t) - G (r, t₀))) + ∫ r in rp t..rp t₀, G (r, t₀) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint_Icc ht₀ hrt hrt0)
      (hint_Icc ht₀ hrt0 ⟨hb, le_rfl⟩), intervalIntegral.integral_sub
        (hint_Icc ht hrt ⟨hb, le_rfl⟩) (hint_Icc ht₀ hrt ⟨hb, le_rfl⟩)]
  rw [hint_eq t ht, hint_eq t₀ ht₀, Real.dist_eq, hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Set.Icc 0 t)) (hderiv : ∀ τ > 0, HasDerivAt f 0 τ) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f ht_pos hcont fun τ hτ ↦
      (hderiv τ hτ.1).differentiableAt.differentiableWithinAt
    rw [(hderiv c hc.1).deriv, sub_zero] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne']

/-- Continuity on `[0, T]` of the single-phase volumetric average `volAvgSinglePhase Rp c`. -/
theorem continuousOn_volAvgSinglePhase {Rp T : ℝ} {c : ℝ → ℝ → ℝ} (hT : 0 ≤ T) (hRp : 0 ≤ Rp)
    (hc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1 p.2) (Set.Icc 0 Rp ×ˢ Set.Ici 0)) :
    ContinuousOn (volAvgSinglePhase Rp c) (Set.Icc 0 T) := by
  convert (continuousOn_const (c := 3 / Rp ^ 3)).mul (continuousOn_integral_moving_lower
    (rp := fun _ ↦ 0) (F := fun r τ ↦ c r τ * r ^ 2) hT hRp (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ hRp) continuousOn_const ((hc_cont.mono (show
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 ≤ p.1 ∧ p.1 ≤ Rp} ⊆ Set.Icc 0 Rp ×ˢ Set.Ici 0 from
      fun p hp ↦ ⟨⟨hp.2.1, hp.2.2⟩, hp.1.1⟩)).mul (continuous_fst.pow 2).continuousOn)) using 1
  ext τ; simp [volAvgSinglePhase_def]

/-- Continuity on `[0, T]` of the two-phase volumetric average `volAvgTwoPhase Rp cα rp c`. -/
theorem continuousOn_volAvgTwoPhase {Rp cα T : ℝ} {rp : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hRp : 0 ≤ Rp) (hrp_bounds : ∀ t ≥ 0, 0 ≤ rp t ∧ rp t ≤ Rp)
    (hrp_cont : ContinuousOn rp (Set.Ici 0))
    (hc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}) :
    ContinuousOn (volAvgTwoPhase Rp cα rp c) (Set.Icc 0 T) := by
  have hint := continuousOn_integral_moving_lower (rp := rp) (F := fun r τ ↦ c r τ * r ^ 2)
    hT hRp (fun τ hτ ↦ (hrp_bounds τ hτ.1).1) (fun τ hτ ↦ (hrp_bounds τ hτ.1).2)
    (hrp_cont.mono (fun τ (hτ : τ ∈ Set.Icc 0 T) ↦ hτ.1)) ((hc_cont.mono (show
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp} ⊆
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp} from fun p hp ↦ ⟨hp.1.1, hp.2⟩)).mul
        (continuous_fst.pow 2).continuousOn)
  have hcore : ContinuousOn (fun τ ↦ cα * rp τ ^ 3 / 3) (Set.Icc 0 T) :=
    (continuousOn_const.mul ((hrp_cont.mono fun _ h ↦ And.left h).pow 3)).div_const 3
  convert (continuousOn_const (c := 3 / Rp ^ 3)).mul (hcore.add hint) using 1
  ext τ; simp [volAvgTwoPhase_def]

private lemma hasDerivAt_weighted_moving_lower
    {b D : ℝ} {r0 : ℝ → ℝ} {c c_r c_t P : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hr0_le : ∀ t ≥ 0, r0 t ≤ b) (hr0_cont : ContinuousOn r0 (Set.Ici 0))
    (hr0_diff : DifferentiableAt ℝ r0 t₀)
    (hc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ r0 p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hct_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c_t p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ r0 p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hct_deriv : ∀ r t, 0 < t → r0 t < r → r ≤ b → HasDerivAt (fun τ ↦ c r τ) (c_t r t) t)
    (hflux_cont : ContinuousOn (fun r ↦ D * r ^ 2 * c_r r t₀) (Set.Icc (r0 t₀) b))
    (hP_int : IntervalIntegrable (fun r ↦ P r t₀ * r ^ 2) volume (r0 t₀) b)
    (hpde : ∀ r ∈ Set.Ioo (r0 t₀) b,
      HasDerivAt (fun ρ ↦ D * ρ ^ 2 * c_r ρ t₀) ((c_t r t₀ - P r t₀) * r ^ 2) r) :
    HasDerivAt (fun t ↦ ∫ r in r0 t..b, c r t * r ^ 2)
      (-deriv r0 t₀ * (c (r0 t₀) t₀ * r0 t₀ ^ 2) +
        (D * b ^ 2 * c_r b t₀ - D * r0 t₀ ^ 2 * c_r (r0 t₀) t₀ +
          ∫ r in r0 t₀..b, P r t₀ * r ^ 2)) t₀ := by
  let δ := t₀ / 2; have hδ := half_pos ht₀
  have hIcc_pos : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), 0 < t := fun t ht ↦ by
    dsimp only [δ] at ht; linarith [ht.1]
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ r0 p.2 ≤ p.1 ∧ p.1 ≤ b}
  have hFt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c_t p.1 p.2 * p.1 ^ 2) S :=
    (hct_cont.mono (show S ⊆ {p | 0 < p.2 ∧ r0 p.2 ≤ p.1 ∧ p.1 ≤ b} from fun p hp ↦
      ⟨hIcc_pos p.2 hp.1, hp.2⟩)).mul (continuous_fst.pow 2).continuousOn
  have hleib := hasDerivAt_integral_moving_lower (b := b) (t₀ := t₀) (δ := δ)
    (r' := deriv r0 t₀) (r := r0) (F := fun r t ↦ c r t * r ^ 2)
    (Ft := fun r t ↦ c_t r t * r ^ 2) hδ (fun t ht ↦ hr0_le t (hIcc_pos t ht).le)
    (hr0_cont.mono (fun t ht ↦ (hIcc_pos t ht).le)) hr0_diff.hasDerivAt
    ((hc_cont.mono (show S ⊆ {p | 0 ≤ p.2 ∧ r0 p.2 ≤ p.1 ∧ p.1 ≤ b} from fun p hp ↦
      ⟨(hIcc_pos p.2 hp.1).le, hp.2⟩)).mul (continuous_fst.pow 2).continuousOn) hFt_cont
    fun r t ht hlt hle ↦ (hct_deriv r t (hIcc_pos t ⟨ht.1.le, ht.2.le⟩) hlt hle).mul_const _
  have hint_ct : IntervalIntegrable (fun r ↦ c_t r t₀ * r ^ 2) volume (r0 t₀) b :=
    (hFt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r (hr : r ∈ Set.Icc (r0 t₀) b) ↦ by
        dsimp only [S, δ]; exact ⟨⟨by linarith, by linarith⟩, hr.1, hr.2⟩))
      |>.intervalIntegrable_of_Icc (hr0_le t₀ ht₀.le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hr0_le t₀ ht₀.le)
    hflux_cont hpde (by simpa only [sub_mul] using hint_ct.sub hP_int)
  simp only [sub_mul, intervalIntegral.integral_sub hint_ct hP_int] at hftc
  rwa [show (∫ r in r0 t₀..b, c_t r t₀ * r ^ 2) = D * b ^ 2 * c_r b t₀ -
    D * r0 t₀ ^ 2 * c_r (r0 t₀) t₀ + ∫ r in r0 t₀..b, P r t₀ * r ^ 2 by linarith] at hleib

/-- Forced time-derivative identity for the single-phase spherical volumetric average
`volAvgSinglePhase Rp c` under spherical diffusion with forcing `P(r, t)`. -/
theorem hasDerivAt_volAvgSinglePhase_forced
    {Rp D : ℝ} {c c_r c_t P : ℝ → ℝ → ℝ} {t₀ : ℝ} (hRp : 0 < Rp) (ht₀ : 0 < t₀)
    (hc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1 p.2) (Set.Icc 0 Rp ×ˢ Set.Ici 0))
    (hct_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c_t p.1 p.2) (Set.Icc 0 Rp ×ˢ Set.Ioi 0))
    (hct_deriv : ∀ r ∈ Set.Icc 0 Rp, ∀ t > 0, HasDerivAt (fun τ ↦ c r τ) (c_t r t) t)
    (hflux_cont : ContinuousOn (fun r ↦ D * r ^ 2 * c_r r t₀) (Set.Icc 0 Rp))
    (hP_int : IntervalIntegrable (fun r ↦ P r t₀ * r ^ 2) volume 0 Rp)
    (hpde : ∀ r ∈ Set.Ioo 0 Rp,
      HasDerivAt (fun ρ ↦ D * ρ ^ 2 * c_r ρ t₀) ((c_t r t₀ - P r t₀) * r ^ 2) r) :
    HasDerivAt (volAvgSinglePhase Rp c)
      ((3 / Rp ^ 3) * (D * Rp ^ 2 * c_r Rp t₀ + ∫ r in (0 : ℝ)..Rp, P r t₀ * r ^ 2)) t₀ := by
  have hleib := hasDerivAt_weighted_moving_lower (r0 := fun _ ↦ 0) (b := Rp) (D := D) (P := P)
    ht₀ (fun _ _ ↦ hRp.le) continuousOn_const (differentiableAt_const 0)
    (hc_cont.mono fun p hp ↦ ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩)
    (hct_cont.mono fun p hp ↦ ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩)
    (fun r t ht h0r hr ↦ hct_deriv r ⟨h0r.le, hr⟩ t ht) hflux_cont hP_int hpde
  simp only [deriv_const, neg_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, zero_add] at hleib
  convert hleib.const_mul (3 / Rp ^ 3) using 1; ext τ; simp [volAvgSinglePhase_def]

/-- Forced time-derivative identity for the two-phase core-shell volumetric average
`volAvgTwoPhase Rp cα rp c` under spherical diffusion on `(rp(t), Rp)` with forcing `P(r, t)`
and interface Dirichlet condition `c(rp(t), t) = cβ`. -/
theorem hasDerivAt_volAvgTwoPhase_forced
    {Rp cα cβ D : ℝ} {rp : ℝ → ℝ} {c c_r c_t P : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hrp_le : ∀ t ≥ 0, rp t ≤ Rp) (hrp_cont : ContinuousOn rp (Set.Ici 0))
    (hrp_diff : DifferentiableAt ℝ rp t₀)
    (hc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp})
    (hct_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c_t p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp})
    (hct_deriv : ∀ r t, 0 < t → rp t < r → r ≤ Rp → HasDerivAt (fun τ ↦ c r τ) (c_t r t) t)
    (hflux_cont : ContinuousOn (fun r ↦ D * r ^ 2 * c_r r t₀) (Set.Icc (rp t₀) Rp))
    (hP_int : IntervalIntegrable (fun r ↦ P r t₀ * r ^ 2) volume (rp t₀) Rp)
    (hpde : ∀ r ∈ Set.Ioo (rp t₀) Rp,
      HasDerivAt (fun ρ ↦ D * ρ ^ 2 * c_r ρ t₀) ((c_t r t₀ - P r t₀) * r ^ 2) r)
    (hbc_int : c (rp t₀) t₀ = cβ) :
    HasDerivAt (volAvgTwoPhase Rp cα rp c)
      ((3 / Rp ^ 3) * (D * Rp ^ 2 * c_r Rp t₀ -
        rp t₀ ^ 2 * (deriv rp t₀ * (cβ - cα) + D * c_r (rp t₀) t₀) +
        ∫ r in rp t₀..Rp, P r t₀ * r ^ 2)) t₀ := by
  have hleib := hasDerivAt_weighted_moving_lower ht₀ hrp_le hrp_cont hrp_diff
    hc_cont hct_cont hct_deriv hflux_cont hP_int hpde
  have hcore : HasDerivAt (fun t ↦ cα * rp t ^ 3 / 3) (cα * rp t₀ ^ 2 * deriv rp t₀) t₀ := by
    convert ((hrp_diff.hasDerivAt.pow 3).const_mul cα).div_const 3 using 1; ring
  rw [hbc_int] at hleib
  convert (hcore.add hleib).const_mul (3 / Rp ^ 3) using 1
  · ext τ; simp [volAvgTwoPhase_def]
  · ring

/-! ### 3. Classical SPM Solution, Lemma 2, and Shrinking-Core Discharge Monotonicity -/

/-- A classical radial diffusion solution of the Single Particle Model with a single-phase
negative electrode on `(0, RpNeg)` and a shrinking-core two-phase positive electrode on
`(rp(t), RpPos)`. -/
structure IsSPMBatterySolution
    (epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ)
    (I rp : ℝ → ℝ) (cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ) : Prop where
  /-- Positive negative-electrode active volume fraction. -/
  epsNeg_pos : 0 < epsNeg
  /-- Positive negative-electrode thickness. -/
  LNeg_pos : 0 < LNeg
  /-- Positive negative-electrode particle radius. -/
  RpNeg_pos : 0 < RpNeg
  /-- Positive negative-electrode diffusion coefficient. -/
  DNeg_pos : 0 < DNeg
  /-- Positive positive-electrode active volume fraction. -/
  epsPos_pos : 0 < epsPos
  /-- Positive positive-electrode thickness. -/
  LPos_pos : 0 < LPos
  /-- Positive positive-electrode particle radius. -/
  RpPos_pos : 0 < RpPos
  /-- Positive positive-electrode diffusion coefficient. -/
  DPos_pos : 0 < DPos
  /-- Positive Faraday constant. -/
  F_pos : 0 < F
  /-- Moving interface stays inside `[0, RpPos]` for all `t ≥ 0`. -/
  rp_bounds : ∀ t ≥ 0, 0 ≤ rp t ∧ rp t ≤ RpPos
  /-- Continuity of the moving interface on `[0, ∞)`. -/
  rp_cont : ContinuousOn rp (Set.Ici 0)
  /-- Differentiability of the moving interface for all `t > 0`. -/
  rp_diff : ∀ t > 0, DifferentiableAt ℝ rp t
  /-- Joint continuity of the negative-electrode concentration. -/
  cNeg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cNeg p.1 p.2) (Set.Icc 0 RpNeg ×ˢ Set.Ici 0)
  /-- Joint continuity of the negative-electrode concentration time derivative. -/
  cNeg_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cNeg_t p.1 p.2) (Set.Icc 0 RpNeg ×ˢ Set.Ioi 0)
  /-- Time differentiability of the negative-electrode concentration. -/
  cNeg_hasDeriv_t : ∀ r ∈ Set.Icc 0 RpNeg, ∀ t > 0,
    HasDerivAt (fun τ ↦ cNeg r τ) (cNeg_t r t) t
  /-- Spatial differentiability of the negative-electrode concentration matching `cNeg_r`. -/
  cNeg_hasDeriv_r : ∀ t > 0, ∀ r ∈ Set.Icc 0 RpNeg,
    HasDerivWithinAt (fun ρ ↦ cNeg ρ t) (cNeg_r r t) (Set.Icc 0 RpNeg) r
  /-- Continuity of the weighted radial flux `r ↦ DNeg * r^2 * cNeg_r(r, t)` on `[0, RpNeg]`. -/
  cNeg_flux_cont : ∀ t > 0, ContinuousOn (fun r ↦ DNeg * r ^ 2 * cNeg_r r t) (Set.Icc 0 RpNeg)
  /-- Spherical Fick diffusion in the negative electrode:
  `∂_r (D_{s,-} r^2 ∂_r c_{s,-}) = r^2 ∂_t c_{s,-}` on `(0, RpNeg)`. -/
  cNeg_pde : ∀ t > 0, ∀ r ∈ Set.Ioo 0 RpNeg,
    HasDerivAt (fun ρ ↦ DNeg * ρ ^ 2 * cNeg_r ρ t) (cNeg_t r t * r ^ 2) r
  /-- Symmetry boundary condition at `r = 0` for the negative electrode. -/
  cNeg_bc_zero : ∀ t > 0, cNeg_r 0 t = 0
  /-- Surface flux boundary condition at `r = RpNeg` for the negative electrode. -/
  cNeg_bc_surf : ∀ t > 0, DNeg * cNeg_r RpNeg t = -molarFluxNeg epsNeg RpNeg LNeg F (I t)
  /-- Joint continuity of the positive-electrode concentration on the moving shell domain. -/
  cPos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cPos p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Joint continuity of the positive-electrode concentration time derivative on the shell. -/
  cPos_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cPos_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Time differentiability of the positive-electrode shell concentration. -/
  cPos_hasDeriv_t : ∀ r t, 0 < t → rp t < r → r ≤ RpPos →
    HasDerivAt (fun τ ↦ cPos r τ) (cPos_t r t) t
  /-- Spatial differentiability of the positive-electrode shell concentration matching
  `cPos_r`. -/
  cPos_hasDeriv_r : ∀ t > 0, ∀ r ∈ Set.Icc (rp t) RpPos,
    HasDerivWithinAt (fun ρ ↦ cPos ρ t) (cPos_r r t) (Set.Icc (rp t) RpPos) r
  /-- Continuity of the weighted radial flux on `[rp(t), RpPos]`. -/
  cPos_flux_cont : ∀ t > 0,
    ContinuousOn (fun r ↦ DPos * r ^ 2 * cPos_r r t) (Set.Icc (rp t) RpPos)
  /-- Spherical Fick diffusion in the positive electrode shell:
  `∂_r (D_{s,+} r^2 ∂_r c_{s,+}) = r^2 ∂_t c_{s,+}` on `(rp(t), RpPos)`. -/
  cPos_pde : ∀ t > 0, ∀ r ∈ Set.Ioo (rp t) RpPos,
    HasDerivAt (fun ρ ↦ DPos * ρ ^ 2 * cPos_r ρ t) (cPos_t r t * r ^ 2) r
  /-- Phase equilibrium boundary condition at the moving interface `r = rp(t)`. -/
  cPos_bc_int : ∀ t ≥ 0, cPos (rp t) t = cβ
  /-- Surface flux boundary condition at `r = RpPos` for the positive electrode. -/
  cPos_bc_surf : ∀ t > 0, DPos * cPos_r RpPos t = -molarFluxPos epsPos RpPos LPos F (I t)
  /-- Stefan mass-balance ODE for the moving phase boundary `r_p(t)`. -/
  rp_ode : ∀ t > 0, (cβ - cα) * deriv rp t = -DPos * cPos_r (rp t) t

/-- Intermediate time-derivative identity for total solid-phase lithium before cancelling the
molar flux balance and moving-interface Stefan condition. -/
theorem hasDerivAt_totalLithium_eq
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos)
      (-(interfacialArea epsNeg RpNeg * LNeg * molarFluxNeg epsNeg RpNeg LNeg F (I t)) -
        interfacialArea epsPos RpPos * LPos * molarFluxPos epsPos RpPos LPos F (I t) -
        (3 * epsPos * LPos / RpPos ^ 3) * rp t ^ 2 *
          (deriv rp t * (cβ - cα) + DPos * cPos_r (rp t) t)) t := by
  have hNeg := (hasDerivAt_volAvgSinglePhase_forced (P := fun _ _ ↦ 0)
    hsol.RpNeg_pos ht hsol.cNeg_cont hsol.cNeg_t_cont hsol.cNeg_hasDeriv_t
    (hsol.cNeg_flux_cont t ht) (by simp [intervalIntegrable_const]) (fun r hr ↦ by
      simpa only [sub_zero] using hsol.cNeg_pde t ht r hr)).const_mul (epsNeg * LNeg)
  have hPos := (hasDerivAt_volAvgTwoPhase_forced (cα := cα) (P := fun _ _ ↦ 0)
    ht (fun τ hτ ↦ (hsol.rp_bounds τ hτ).2) hsol.rp_cont (hsol.rp_diff t ht)
    hsol.cPos_cont hsol.cPos_t_cont hsol.cPos_hasDeriv_t (hsol.cPos_flux_cont t ht)
    (by simp [intervalIntegrable_const]) (fun r hr ↦ by
      simpa only [sub_zero] using hsol.cPos_pde t ht r hr)
    (hsol.cPos_bc_int t ht.le)).const_mul (epsPos * LPos)
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hNeg hPos
  convert hNeg.add hPos using 1
  · ext τ; simp [totalLithium_def]
  · rw [interfacialArea_def, interfacialArea_def, show DNeg * RpNeg ^ 2 * cNeg_r RpNeg t =
        RpNeg ^ 2 * (-molarFluxNeg epsNeg RpNeg LNeg F (I t)) by
      linear_combination RpNeg ^ 2 * hsol.cNeg_bc_surf t ht, show DPos * RpPos ^ 2 *
        cPos_r RpPos t = RpPos ^ 2 * (-molarFluxPos epsPos RpPos LPos F (I t)) by
      linear_combination RpPos ^ 2 * hsol.cPos_bc_surf t ht]
    field_simp [hsol.RpNeg_pos.ne', hsol.RpPos_pos.ne']; ring

/-- Conservation of total solid-phase lithium in the Single Particle Model with a phase-transition
positive electrode: `dn_Li/dt = 0` for all `t > 0`, and `n_Li(t) = n_Li(0)` for all `t ≥ 0`. -/
theorem lemma2_lithium_mass_conservation
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t) :
    (∀ t > 0, HasDerivAt (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos) 0 t) ∧
    ∀ t ≥ 0,
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 := by
  have hderiv : ∀ t > 0,
      HasDerivAt (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos) 0 t := by
    intro t ht
    have hNeg_ne : interfacialArea epsNeg RpNeg * LNeg ≠ 0 := by
      rw [interfacialArea_def]; have := hsol.epsNeg_pos; have := hsol.RpNeg_pos
      have := hsol.LNeg_pos; positivity
    have hPos_ne : interfacialArea epsPos RpPos * LPos ≠ 0 := by
      rw [interfacialArea_def]; have := hsol.epsPos_pos; have := hsol.RpPos_pos
      have := hsol.LPos_pos; positivity
    convert hasDerivAt_totalLithium_eq hsol ht using 1
    rw [show deriv rp t * (cβ - cα) + DPos * cPos_r (rp t) t = 0 by linarith [hsol.rp_ode t ht],
      mul_zero, sub_zero, molarFlux_balance (I := I t) hNeg_ne hPos_ne hsol.F_pos.ne']
  refine ⟨hderiv, fun t ht ↦ eq_at_zero_of_hasDerivAt_zero ht ?_ hderiv⟩
  convert ((continuousOn_const (c := epsNeg * LNeg)).mul
      (continuousOn_volAvgSinglePhase ht hsol.RpNeg_pos.le hsol.cNeg_cont)).add
    ((continuousOn_const (c := epsPos * LPos)).mul (continuousOn_volAvgTwoPhase (cα := cα) ht
      hsol.RpPos_pos.le hsol.rp_bounds hsol.rp_cont hsol.cPos_cont)) using 1
  ext τ; simp [totalLithium_def]

/-- During discharge (`I > 0`), the positive-electrode ionic molar flux is strictly negative
(`j_{n,+} < 0`), corresponding to lithium-ion intercalation into the positive particle. -/
theorem molarFluxPos_neg_of_pos_current {epsPos RpPos LPos F I : ℝ}
    (hepsPos : 0 < epsPos) (hRpPos : 0 < RpPos) (hLPos : 0 < LPos) (hF : 0 < F) (hI : 0 < I) :
    molarFluxPos epsPos RpPos LPos F I < 0 := by
  rw [molarFluxPos_def, interfacialArea_def]
  exact neg_lt_zero.mpr (by positivity)

/-- Shrinking-core velocity negativity (`Ch8:rem:shrinking`): whenever `cα < cβ` and the inner
shell concentration gradient is strictly positive (`∂_r c_{s,+}(r_p(t), t) > 0`), the moving
phase boundary shrinks strictly (`dr_p/dt < 0`). -/
theorem shrinking_core_deriv_neg_of_pos_slope
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hαβ : cα < cβ) {t : ℝ} (ht : 0 < t) (hslope : 0 < cPos_r (rp t) t) :
    deriv rp t < 0 := by
  have hode := hsol.rp_ode t ht; have hdiff : 0 < cβ - cα := sub_pos.mpr hαβ
  nlinarith [mul_pos hsol.DPos_pos hslope]

/-- During discharge, if the `β`-phase shell concentration stays at or above the phase-equilibrium
value `cβ` on `[r_p(t), R_{p,+}]` and `∂_r c_{s,+}(·, t)` is continuous up to `r_p(t)`, then
`0 ≤ ∂_r c_{s,+}(r_p(t), t)` and hence `dr_p/dt ≤ 0`. -/
theorem shrinking_core_deriv_nonpos_of_conc_ge
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hαβ : cα < cβ) {t : ℝ} (ht : 0 < t) (hrp_lt : rp t < RpPos)
    (hc_ge : ∀ r ∈ Set.Icc (rp t) RpPos, cβ ≤ cPos r t)
    (hc_r_cont : ContinuousWithinAt (fun r ↦ cPos_r r t) (Set.Ioi (rp t)) (rp t)) :
    0 ≤ cPos_r (rp t) t ∧ deriv rp t ≤ 0 := by
  let x : ℕ → ℝ := fun n ↦ rp t + (RpPos - rp t) / ((n : ℝ) + 2)
  have hx_mem (n : ℕ) : rp t < x n ∧ x n < RpPos :=
    ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hrp_lt) (by positivity)),
      by linarith [div_lt_self (sub_pos.mpr hrp_lt) (by linarith : (1 : ℝ) < (n : ℝ) + 2)]⟩
  have hξ_ex : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo (rp t) (x n), 0 ≤ cPos_r ξ t := fun n ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun ρ ↦ cPos ρ t)
      (fun r ↦ cPos_r r t) (hx_mem n).1
      ((hsol.cPos_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r (hr : r ∈ Set.Icc (rp t) RpPos) ↦ ⟨ht.le, hr.1, hr.2⟩).mono
          (Set.Icc_subset_Icc_right (hx_mem n).2.le))
      (fun r hr ↦ (hsol.cPos_hasDeriv_r t ht r ⟨hr.1.le, (hr.2.trans (hx_mem n).2).le⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans (hx_mem n).2)))
    refine ⟨ξ, hξ_mem, ?_⟩; rw [hξ_eq, hsol.cPos_bc_int t ht.le]
    exact div_nonneg (sub_nonneg.mpr (hc_ge _ ⟨(hx_mem n).1.le, (hx_mem n).2.le⟩))
      (sub_pos.mpr (hx_mem n).1).le
  choose ξ hξ_mem hξ_nonneg using hξ_ex
  have hx_tend : Tendsto x atTop (𝓝 (rp t)) := by
    simpa only [x, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hξ_tend : Tendsto ξ atTop (𝓝 (rp t)) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hx_tend (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le)
  have hslope_nn : 0 ≤ cPos_r (rp t) t := ge_of_tendsto (hc_r_cont.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hξ_tend, Eventually.of_forall fun n ↦ (hξ_mem n).1⟩))
    (Eventually.of_forall hξ_nonneg)
  have hdiff : 0 < cβ - cα := sub_pos.mpr hαβ
  exact ⟨hslope_nn, by nlinarith [hsol.rp_ode t ht, mul_nonneg hsol.DPos_pos.le hslope_nn]⟩

/-- Strict upper confinement (`\eqref{Ch8:property2}`): if `r_p(0) < R_{p,+}` and `r_p'(t) ≤ 0`
for all `t > 0`, then `0 ≤ r_p(t) < R_{p,+}` for all `t ≥ 0`. -/
theorem shrinking_core_bounds_of_deriv_nonpos
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ : ℝ}
    {I rp : ℝ → ℝ} {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hrp0 : rp 0 < RpPos) (hderiv : ∀ τ > 0, deriv rp τ ≤ 0) :
    ∀ t ≥ 0, 0 ≤ rp t ∧ rp t < RpPos := by
  intro t ht; refine ⟨(hsol.rp_bounds t ht).1, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hrp0
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope rp ht_pos
      (hsol.rp_cont.mono (fun τ hτ ↦ hτ.1))
      (fun τ hτ ↦ (hsol.rp_diff τ hτ.1).differentiableWithinAt)
    have hle0 : (rp t - rp 0) / (t - 0) ≤ 0 := hslope.symm ▸ hderiv ξ hξ.1
    rw [sub_zero, div_le_iff₀ ht_pos, zero_mul] at hle0; linarith

/-! ### 4. Multi-Phase Non-Equilibrium Interface Mass Balance -/

/-- Volumetric average concentration in a spherical particle of radius `Rp` with two diffusing
phases `c_a` on `(0, r_i(t))` and `c_b` on `(r_i(t), Rp)`:
`(3 / Rp^3) (∫_0^{r_i(t)} c_a(r, t) r^2 dr + ∫_{r_i(t)}^{Rp} c_b(r, t) r^2 dr)`. -/
def multiPhaseTwoZoneTotalLithium (Rp : ℝ) (ri : ℝ → ℝ) (ca cb : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / Rp ^ 3) * ((∫ r in (0 : ℝ)..ri t, ca r t * r ^ 2) + ∫ r in ri t..Rp, cb r t * r ^ 2)

/-- Definitional unfolding of `multiPhaseTwoZoneTotalLithium`. -/
theorem multiPhaseTwoZoneTotalLithium_def (Rp : ℝ) (ri : ℝ → ℝ) (ca cb : ℝ → ℝ → ℝ) (t : ℝ) :
    multiPhaseTwoZoneTotalLithium Rp ri ca cb t =
      (3 / Rp ^ 3) *
        ((∫ r in (0 : ℝ)..ri t, ca r t * r ^ 2) + ∫ r in ri t..Rp, cb r t * r ^ 2) := by rfl

/-- Multi-phase non-equilibrium mass conservation (`root.tex:1308-1315`): when both phases
`a` and `b` obey spherical Fick diffusion with distinct diffusivities `D_a, D_b`, distinct
interface equilibrium concentrations `c_a(r_i(t), t) = c_{eq,a}`, `c_b(r_i(t), t) = c_{eq,b}`,
no-flux center `∂_r c_a(0, t) = 0`, outer surface flux `D_b ∂_r c_b(R_p, t) = -j_n(t)`, and
two-sided Stefan interface dynamics
`(c_{eq,b} - c_{eq,a}) r_i'(t) = D_a ∂_r c_a(r_i(t), t) - D_b ∂_r c_b(r_i(t), t)`,
the volumetric average satisfies `d\bar{c}/dt = -(a_s / ε) j_n(t)`. -/
theorem multiPhase_interface_mass_conservation
    {eps Rp Da Db cEqA cEqB : ℝ} (heps : eps ≠ 0) (hRp : 0 < Rp)
    {ri jn : ℝ → ℝ} {ca ca_r ca_t cb cb_r cb_t : ℝ → ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hri_bounds : ∀ t ≥ 0, 0 ≤ ri t ∧ ri t ≤ Rp) (hri_cont : ContinuousOn ri (Set.Ici 0))
    (hri_diff : DifferentiableAt ℝ ri t₀)
    (hca_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ca p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ ri p.2})
    (hcat_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ca_t p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ ri p.2})
    (hcat_deriv : ∀ r t, 0 < t → 0 ≤ r → r < ri t → HasDerivAt (fun τ ↦ ca r τ) (ca_t r t) t)
    (hca_flux_cont : ContinuousOn (fun r ↦ Da * r ^ 2 * ca_r r t₀) (Set.Icc 0 (ri t₀)))
    (hca_pde : ∀ r ∈ Set.Ioo 0 (ri t₀),
      HasDerivAt (fun ρ ↦ Da * ρ ^ 2 * ca_r ρ t₀) (ca_t r t₀ * r ^ 2) r)
    (hca_bc_zero : ca_r 0 t₀ = 0) (hca_bc_int : ca (ri t₀) t₀ = cEqA)
    (hcb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cb p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ ri p.2 ≤ p.1 ∧ p.1 ≤ Rp})
    (hcbt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cb_t p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ ri p.2 ≤ p.1 ∧ p.1 ≤ Rp})
    (hcbt_deriv : ∀ r t, 0 < t → ri t < r → r ≤ Rp → HasDerivAt (fun τ ↦ cb r τ) (cb_t r t) t)
    (hcb_flux_cont : ContinuousOn (fun r ↦ Db * r ^ 2 * cb_r r t₀) (Set.Icc (ri t₀) Rp))
    (hcb_pde : ∀ r ∈ Set.Ioo (ri t₀) Rp,
      HasDerivAt (fun ρ ↦ Db * ρ ^ 2 * cb_r ρ t₀) (cb_t r t₀ * r ^ 2) r)
    (hcb_bc_int : cb (ri t₀) t₀ = cEqB) (hcb_bc_surf : Db * cb_r Rp t₀ = -jn t₀)
    (hri_ode : (cEqB - cEqA) * deriv ri t₀ = Da * ca_r (ri t₀) t₀ - Db * cb_r (ri t₀) t₀) :
    HasDerivAt (multiPhaseTwoZoneTotalLithium Rp ri ca cb)
      (-(interfacialArea eps Rp) * jn t₀ / eps) t₀ := by
  let δ := t₀ / 2; have hδ := half_pos ht₀
  have hIcc_pos : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), 0 < t := fun t ht ↦ by
    dsimp only [δ] at ht; linarith [ht.1]
  let Sa : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc (t₀ - δ) (t₀ + δ) ∧ 0 ≤ p.1 ∧ p.1 ≤ ri p.2}
  have hFat_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ca_t p.1 p.2 * p.1 ^ 2) Sa :=
    (hcat_cont.mono (show Sa ⊆ {p | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ ri p.2} from fun p hp ↦
      ⟨hIcc_pos p.2 hp.1, hp.2⟩)).mul (continuous_fst.pow 2).continuousOn
  have hleib_a := hasDerivAt_integral_moving_upper (a := 0) (t₀ := t₀) (δ := δ)
    (s' := deriv ri t₀) (s := ri) (F := fun r t ↦ ca r t * r ^ 2)
    (Ft := fun r t ↦ ca_t r t * r ^ 2) hδ (fun t ht ↦ (hri_bounds t (hIcc_pos t ht).le).1)
    (hri_cont.mono (fun t ht ↦ (hIcc_pos t ht).le)) hri_diff.hasDerivAt
    ((hca_cont.mono (show Sa ⊆ {p | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ ri p.2} from fun p hp ↦
      ⟨(hIcc_pos p.2 hp.1).le, hp.2⟩)).mul (continuous_fst.pow 2).continuousOn) hFat_cont
    fun r t ht h0r hri ↦ (hcat_deriv r t (hIcc_pos t ⟨ht.1.le, ht.2.le⟩) h0r hri).mul_const _
  have hftc_a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hri_bounds t₀ ht₀.le).1
    hca_flux_cont hca_pde ((hFat_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r (hr : r ∈ Set.Icc 0 (ri t₀)) ↦ by dsimp only [Sa, δ]; exact ⟨⟨by linarith,
        by linarith⟩, hr.1, hr.2⟩).intervalIntegrable_of_Icc (hri_bounds t₀ ht₀.le).1)
  rw [hca_bc_zero, mul_zero, sub_zero] at hftc_a
  have hleib_b := hasDerivAt_weighted_moving_lower (P := fun _ _ ↦ 0) ht₀
    (fun t ht ↦ (hri_bounds t ht).2) hri_cont hri_diff hcb_cont hcbt_cont hcbt_deriv
    hcb_flux_cont (by simp [intervalIntegrable_const]) (fun r hr ↦ by
      simpa only [sub_zero] using hcb_pde r hr)
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hleib_b
  have hsum := (hleib_a.add hleib_b).const_mul (3 / Rp ^ 3)
  rw [hftc_a, hca_bc_int, hcb_bc_int] at hsum
  convert hsum using 1
  · ext τ; simp [multiPhaseTwoZoneTotalLithium_def]
  · rw [interfacialArea_def, show deriv ri t₀ * (cEqA * ri t₀ ^ 2) +
      Da * ri t₀ ^ 2 * ca_r (ri t₀) t₀ + (-deriv ri t₀ * (cEqB * ri t₀ ^ 2) +
        (Db * Rp ^ 2 * cb_r Rp t₀ - Db * ri t₀ ^ 2 * cb_r (ri t₀) t₀)) = -(Rp ^ 2 * jn t₀) by
      linear_combination -(ri t₀ ^ 2) * hri_ode + Rp ^ 2 * hcb_bc_surf]
    field_simp [heps, hRp.ne']

/-! ### 5. Joint Non-Vacuity Witnesses (Table 3 LFP Parameters) -/

/-- Non-vacuity witness for `IsSPMBatterySolution`: the positive-parameter LFP configuration
from Table 3 (`\label{Ch8:table:param}`, with `cα = 0.048 * 20950 < cβ = 0.892 * 20950`)
satisfies all hypotheses of `lemma2_lithium_mass_conservation` at equilibrium. -/
theorem exists_nontrivial_isSPMBatterySolution :
    IsSPMBatterySolution 0.33 (50e-6) (11e-6) (9e-14)
      0.27 (74e-6) (52e-9) (8e-18) 96487 (0.048 * 20950) (0.892 * 20950)
      (fun _ ↦ 0) (fun _ ↦ 26e-9)
      (fun _ _ ↦ 13880) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0.892 * 20950) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ by norm_num, continuousOn_const,
    fun _ _ ↦ differentiableAt_const _, continuousOn_const, continuousOn_const,
    fun _ _ t _ ↦ hasDerivAt_const t _,
    fun _ _ r _ ↦ hasDerivWithinAt_const r _ _,
    fun _ _ ↦ by simpa using continuousOn_const (c := (0 : ℝ)),
    fun _ _ r _ ↦ by simpa using hasDerivAt_const r (0 : ℝ), fun _ _ ↦ rfl,
    fun _ _ ↦ by simp [molarFluxNeg_def], continuousOn_const, continuousOn_const,
    fun _ t _ _ _ ↦ hasDerivAt_const t _,
    fun _ _ r _ ↦ hasDerivWithinAt_const r _ _,
    fun _ _ ↦ by simpa using continuousOn_const (c := (0 : ℝ)),
    fun _ _ r _ ↦ by simpa using hasDerivAt_const r (0 : ℝ), fun _ _ ↦ rfl,
    fun _ _ ↦ by simp [molarFluxPos_def], fun _ _ ↦ by simp [deriv_const]⟩

/-- Joint Butler-Volmer, voltage, and shrinking-flux consistency witness on the positive LFP
parameters from Table 3. -/
theorem exists_nontrivial_lfp_butlerVolmer_voltage :
    let F : ℝ := 96487; let R : ℝ := 8.314472; let T : ℝ := 298; let ce0 : ℝ := 1000
    let i0Pos := exchangeCurrentDensity F (3e-17) (0.892 * 20950) ce0 20950 0.5 0.5
    let i0Neg := exchangeCurrentDensity F (3e-5) 13880 ce0 27760 0.5 0.5
    (0.048 * 20950 : ℝ) < 0.892 * 20950 ∧ 0 < i0Pos ∧ 0 < i0Neg ∧
    molarFluxPos 0.27 (52e-9) (74e-6) F 1 < 0 ∧
    (∃! ηPos : ℝ, butlerVolmerFlux i0Pos F 0.5 0.5 R T ηPos =
      molarFluxPos 0.27 (52e-9) (74e-6) F 1) ∧
    (∃! ηNeg : ℝ, butlerVolmerFlux i0Neg F 0.5 0.5 R T ηNeg =
      molarFluxNeg 0.33 (11e-6) (50e-6) F 1) ∧
    cellOutputVoltage (electrodePotential 0 3.42 0 F 0) (electrodePotential 0 0.10 (1e-5) F 0) =
      3.32 := by
  extract_lets F R T ce0 i0Pos i0Neg
  have hi0P : 0 < i0Pos := exchangeCurrentDensity_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hi0N : 0 < i0Neg := exchangeCurrentDensity_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, hi0P, hi0N, molarFluxPos_neg_of_pos_current (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) one_pos,
    exists_unique_butlerVolmer_overpotential hi0P (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _,
    exists_unique_butlerVolmer_overpotential hi0N (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _,
    by simp [cellOutputVoltage_def, electrodePotential_def]; norm_num⟩

end Papers.arxiv_2111_11617

end

end
