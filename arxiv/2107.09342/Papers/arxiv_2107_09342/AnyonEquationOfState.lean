module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09342.AnyonNoncommutativeBounds

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Anyon Equation of State and Spatial Uncertainty Area Parameter

This module formalizes the section *"Anyon equation of state and the NC parameter `Θ_{xy}`"* from
`arXiv:2107.09342v2` (`EPL_clean.tex:370-388`, Eqs. (37)-(39)), under standard Lean axioms:

1. Squared thermal de Broglie wavelength `thermalWavelengthSq` (`λ² = 2 π ħ² / (m k_B T)`,
   `EPL_clean.tex:375`) and its positivity `thermalWavelengthSq_pos`.
2. Dimensionless 2D virial pressure ratio `virialPressureRatio`
   (`P / (ν k_B T) = 1 + a_2 (ν Θ) + a_3 (ν Θ)² + ...`, Eqs. (38)-(39)), zero-density limit
   `virialPressureRatio_zero_density`, second-virial decomposition
   `virialPressureRatio_eq_add_second_virial`, and convergence `virialPressureRatio_tendsto_one`
   to the 2D ideal gas law as density `ν → 0`.
3. Radial-state virial lower bound `virialPressureRatio_ideal_bound_of_radial` connecting the
   repaired radial uncertainty bound `λ / (4 m²) ≤ anyonDispersionX lam m v` (and sharp bound
   `λ (1 + 2 λ) / (4 m²)` for `0 ≤ λ ≤ 1`, from `anyonDispersionXY_radial_ge`) to the first-order
   virial shift.

**Formalization note (`EPL_clean.tex:388`)**: The paper explicitly marks Section 6 as a heuristic
discussion of a possible physical significance of `Θ_{xy}`. Substituting a universal positive
constant `Θ_{xy(0)} ≈ 0.002` into Eq. (39) relies on the refuted Eq. (28) claim
(`not_exists_pos_lower_bound_paperNcRayleighD0`), whereas the repaired covariant theory yields
`Δx² ≥ λ / (4 m²) > 0` (`λ > 0`) for radial states (`anyonDispersionXY_radial_ge`) and
`sInf (Δx² Δy²) = 0` over unrestricted smooth compactly supported states
(`sInf_anyonDispersion_prod_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology

/-! ## Thermal de Broglie Wavelength and 2D Virial Pressure Ratio -/

/-- Squared thermal de Broglie wavelength `λ² = 2 π ħ² / (m k_B T)` (`EPL_clean.tex:375`). -/
def thermalWavelengthSq (hbar m kB T : ℝ) : ℝ :=
  2 * Real.pi * hbar ^ 2 / (m * kB * T)

theorem thermalWavelengthSq_def :
    thermalWavelengthSq = fun hbar m kB T ↦ 2 * Real.pi * hbar ^ 2 / (m * kB * T) := by
  funext _ _ _ _; rw [thermalWavelengthSq]

@[simp]
theorem thermalWavelengthSq_apply (hbar m kB T : ℝ) :
    thermalWavelengthSq hbar m kB T = 2 * Real.pi * hbar ^ 2 / (m * kB * T) := by
  rw [thermalWavelengthSq]

/-- Positivity of `thermalWavelengthSq hbar m kB T` for `ħ ≠ 0`, `0 < m`, `0 < k_B`, `0 < T`. -/
theorem thermalWavelengthSq_pos {hbar m kB T : ℝ} (hh : hbar ≠ 0) (hm : 0 < m)
    (hk : 0 < kB) (hT : 0 < T) : 0 < thermalWavelengthSq hbar m kB T := by
  rw [thermalWavelengthSq_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh2 : 0 < hbar ^ 2 := sq_pos_iff.mpr hh
  positivity

/-- Dimensionless 2D virial pressure ratio `P / (ν k_B T) = 1 + ∑_{n ≥ 0} a_{n+2} (ν Θ)^{n+1}`
(`EPL_clean.tex:381, 386`), where `areaParam` represents `λ²` (Eq. (38)) or `Θ_{xy}` (Eq. (39)). -/
def virialPressureRatio (a : ℕ → ℝ) (ν areaParam : ℝ) : ℝ :=
  1 + ∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1)

theorem virialPressureRatio_def :
    virialPressureRatio = fun a ν areaParam ↦
      1 + ∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1) := by
  funext _ _ _; rw [virialPressureRatio]

@[simp]
theorem virialPressureRatio_apply (a : ℕ → ℝ) (ν areaParam : ℝ) :
    virialPressureRatio a ν areaParam =
      1 + ∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1) := by
  rw [virialPressureRatio]

/-- Zero-density ideal-gas value `virialPressureRatio a 0 areaParam = 1`. -/
theorem virialPressureRatio_zero_density (a : ℕ → ℝ) (areaParam : ℝ) :
    virialPressureRatio a 0 areaParam = 1 := by
  simp [virialPressureRatio_apply]

/-- Second-virial decomposition peeling off the `n = 0` term `a 2 * (ν * areaParam)` from
`virialPressureRatio` under summability (`EPL_clean.tex:381, 386`). -/
theorem virialPressureRatio_eq_add_second_virial {a : ℕ → ℝ} {ν areaParam : ℝ}
    (hsum : Summable (fun n : ℕ ↦ a (n + 2) * (ν * areaParam) ^ (n + 1))) :
    virialPressureRatio a ν areaParam =
      1 + a 2 * (ν * areaParam) + ∑' n : ℕ, a (n + 3) * (ν * areaParam) ^ (n + 2) := by
  rw [virialPressureRatio_apply, hsum.tsum_eq_zero_add]
  simp only [Nat.zero_add, pow_one]
  rw [add_assoc]

/-- Ideal-gas limit `virialPressureRatio a ν areaParam → 1` as number density `ν → 0`, whenever
the virial series converges absolutely at some positive density scale `R > 0`. -/
theorem virialPressureRatio_tendsto_one (a : ℕ → ℝ) (areaParam : ℝ)
    (hR : ∃ R > 0, Summable (fun n : ℕ ↦ ‖a (n + 2)‖ * (R * |areaParam|) ^ (n + 1))) :
    Tendsto (fun ν ↦ virialPressureRatio a ν areaParam) (𝓝 0) (𝓝 1) := by
  obtain ⟨R, hRpos, hsumR⟩ := hR
  let M : ℝ := ∑' n : ℕ, ‖a (n + 2)‖ * (R * |areaParam|) ^ (n + 1)
  have hbound : ∀ᶠ ν : ℝ in 𝓝 0,
      ‖∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1)‖ ≤ (|ν| / R) * M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hRpos] with ν hν
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hν
    refine tsum_of_norm_bounded (hsumR.hasSum.mul_left (|ν| / R)) fun n ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs (ν * areaParam), abs_mul, mul_pow]
    have hpow : |ν| ^ (n + 1) ≤ (|ν| / R) * R ^ (n + 1) := by
      calc |ν| ^ (n + 1) = |ν| * |ν| ^ n := by ring
        _ ≤ |ν| * R ^ n := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg ν) hν.le n) (abs_nonneg ν)
        _ = (|ν| / R) * R ^ (n + 1) := by
            rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hRpos.ne']
    calc ‖a (n + 2)‖ * (|ν| ^ (n + 1) * |areaParam| ^ (n + 1))
        ≤ ‖a (n + 2)‖ * (((|ν| / R) * R ^ (n + 1)) * |areaParam| ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (pow_nonneg (abs_nonneg areaParam) _))
            (norm_nonneg _)
      _ = (|ν| / R) * (‖a (n + 2)‖ * (R * |areaParam|) ^ (n + 1)) := by rw [mul_pow]; ring
  have hlim_bound : Tendsto (fun ν : ℝ ↦ (|ν| / R) * M) (𝓝 0) (𝓝 0) :=
    ((continuous_abs.div_const R).mul_const M).tendsto' 0 0 (by simp)
  have htsum_lim :
      Tendsto (fun ν ↦ ∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1)) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_bound)
  have hres :
      Tendsto (fun ν ↦ 1 + ∑' n : ℕ, a (n + 2) * (ν * areaParam) ^ (n + 1)) (𝓝 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add htsum_lim
  rw [add_zero] at hres
  simp only [virialPressureRatio_apply]
  exact hres

/-! ## Connection to Repaired Radial Anyon Uncertainty Bounds -/

/-- Radial-state virial lower bound: for radially symmetric envelopes `v` with `0 ≤ λ`, `0 < m`,
`0 < ν`, `0 ≤ a 2`, summable virial series, and nonnegative higher-order tail, the repaired
bound `λ / (4 m²) ≤ anyonDispersionX lam m v` (and sharp bound `λ (1 + 2 λ) / (4 m²)` when
`λ ≤ 1`) bounds both the second-order truncation and `virialPressureRatio` from below. -/
theorem virialPressureRatio_ideal_bound_of_radial {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0))
    (hpos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2)
    {a : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν) (ha2 : 0 ≤ a 2)
    (hsum : Summable (fun n : ℕ ↦ a (n + 2) * (ν * anyonDispersionX lam m v) ^ (n + 1)))
    (htail : 0 ≤ ∑' n : ℕ, a (n + 3) * (ν * anyonDispersionX lam m v) ^ (n + 2)) :
    1 + a 2 * (ν * (lam / (4 * m ^ 2))) ≤ 1 + a 2 * (ν * anyonDispersionX lam m v) ∧
      1 + a 2 * (ν * (lam / (4 * m ^ 2))) ≤ virialPressureRatio a ν (anyonDispersionX lam m v) ∧
      (lam ≤ 1 →
        1 + a 2 * (ν * (lam * (1 + 2 * lam) / (4 * m ^ 2))) ≤
          1 + a 2 * (ν * anyonDispersionX lam m v) ∧
        1 + a 2 * (ν * (lam * (1 + 2 * lam) / (4 * m ^ 2))) ≤
          virialPressureRatio a ν (anyonDispersionX lam m v)) := by
  obtain ⟨hlow, _, _, hsharp, _⟩ :=
    anyonDispersionXY_radial_ge hlam hm hv_eq hv hv0 hv1 hpos
  have hvir := virialPressureRatio_eq_add_second_virial hsum
  have htrunc : 1 + a 2 * (ν * (lam / (4 * m ^ 2))) ≤ 1 + a 2 * (ν * anyonDispersionX lam m v) :=
    by linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hν.le) ha2]
  refine ⟨htrunc, by linarith, fun hlam1 ↦ ?_⟩
  have hlow_sharp := (hsharp hlam1).1
  have htrunc_sharp :
      1 + a 2 * (ν * (lam * (1 + 2 * lam) / (4 * m ^ 2))) ≤
        1 + a 2 * (ν * anyonDispersionX lam m v) := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow_sharp hν.le) ha2]
  exact ⟨htrunc_sharp, by linarith⟩

/-- Joint non-vacuity witness for `thermalWavelengthSq_pos`, `virialPressureRatio_tendsto_one`,
and `virialPressureRatio_ideal_bound_of_radial` on genuine physical parameters (`λ = 1 / 2`,
`m = 1`), a geometric virial sequence `a n = (1 / 2) ^ n`, and a nontrivial `C^∞` compactly
supported radial envelope. -/
theorem equation_of_state_witness :
    ∃ (hbar kB T lam m ν : ℝ) (a : ℕ → ℝ) (v_rad : ℝ → ℂ) (v : ℝ × ℝ → ℂ),
      hbar ≠ 0 ∧ 0 < kB ∧ 0 < T ∧ 0 < lam ∧ lam ≤ 1 ∧ 0 < m ∧ 0 < ν ∧
      0 < thermalWavelengthSq hbar m kB T ∧
      0 < a 2 ∧
      (∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ 0 < anyonNormSq v ∧
      Summable (fun n : ℕ ↦ a (n + 2) * (ν * anyonDispersionX lam m v) ^ (n + 1)) ∧
      0 ≤ ∑' n : ℕ, a (n + 3) * (ν * anyonDispersionX lam m v) ^ (n + 2) ∧
      (∃ R > 0, Summable (fun n : ℕ ↦
        ‖a (n + 2)‖ * (R * |anyonDispersionX lam m v|) ^ (n + 1))) ∧
      1 + a 2 * (ν * (lam * (1 + 2 * lam) / (4 * m ^ 2))) ≤
        virialPressureRatio a ν (anyonDispersionX lam m v) := by
  obtain ⟨φ, hφ_supp, _, hφ_sm, _, hφ_val⟩ :=
    exists_contDiff_tsupport_subset (s := Ioo (1 : ℝ) 3) (x := (2 : ℝ)) (n := (⊤ : ℕ∞))
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hφ_cc : tsupport φ ⊆ Icc (1 : ℝ) 3 := hφ_supp.trans Ioo_subset_Icc_self
  let v_rad : ℝ → ℂ := fun r ↦ (φ r : ℂ)
  have hvr_sm : ContDiff ℝ ∞ v_rad := Complex.ofRealCLM.contDiff.comp hφ_sm
  have hvr_cc : tsupport v_rad ⊆ Icc (1 : ℝ) 3 :=
    (closure_minimal (fun r hr ↦ subset_closure (by simpa [v_rad] using hr)) isClosed_closure).trans
      hφ_cc
  let v : ℝ × ℝ → ℂ := radialExtension v_rad
  obtain ⟨hv_sm, hv_cs⟩ := contDiff_radialExtension zero_lt_one hvr_sm hvr_cc
  have hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2) :=
    fun px py _ ↦ radialExtension_apply v_rad (px, py)
  have hvr1 : ContDiff ℝ 1 v_rad := hvr_sm.of_le (by simp)
  have hv_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (deriv v_rad r) r := fun r _ ↦
    (hvr1.differentiable_one r).hasDerivAt
  have hv_zero_out : ∀ r, r ∉ Icc (1 : ℝ) 3 → v_rad r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hr (hvr_cc h)
  have hdv_zero_out : ∀ r, r ∉ Icc (1 : ℝ) 3 → deriv v_rad r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hr (hvr_cc (tsupport_deriv_subset h))
  have hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0) :=
    ((continuous_id.mul (hvr_sm.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 3))
        fun r hr ↦ by by_contra hn; exact hr (by simp [hv_zero_out r hn]))).integrableOn
  have hv1 : IntegrableOn (fun r ↦ r * ‖deriv v_rad r‖ ^ 2) (Ioi 0) :=
    ((continuous_id.mul (hvr1.continuous_deriv_one.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 3))
        fun r hr ↦ by by_contra hn; exact hr (by simp [hdv_zero_out r hn]))).integrableOn
  have hnorm2d : 0 < anyonNormSq v := by
    rw [anyonNormSq_apply]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (2, 0))
      (hv_sm.continuous.norm.pow 2) ?_ (fun _ ↦ sq_nonneg _) ?_
    · exact (hv_sm.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((hv_cs.comp_left norm_zero).comp_left (zero_pow (by norm_num)))
    · have hv2 : v (2, 0) = 1 := by
        rw [hv_eq 2 0 (by norm_num), zero_pow (by norm_num), add_zero, Real.sqrt_sq (by norm_num)]
        simp [v_rad, hφ_val]
      simp [hv2]
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2 := by
    have hnorm_rad := integral_norm_sq_radial hv_eq
    rw [← anyonNormSq_apply] at hnorm_rad
    exact pos_of_mul_pos_right (hnorm_rad ▸ hnorm2d) (by positivity)
  let lam : ℝ := 1 / 2
  let m : ℝ := 1
  let dx : ℝ := anyonDispersionX lam m v
  have hdx_nn : 0 ≤ dx := anyonDispersionX_nonneg (by norm_num) zero_lt_one v
  let ν : ℝ := 1 / (2 * (dx + 1))
  have hν : 0 < ν := by dsimp [ν]; positivity
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hνdx_le : ν * dx ≤ 1 / 2 := by
    dsimp [ν]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) * (ν * dx)) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hsum : Summable (fun n : ℕ ↦ a (n + 2) * (ν * dx) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ a (n + 2) * (ν * dx) ^ (n + 1)) =
        fun n ↦ ((1 / 2 : ℝ) ^ 2 * (ν * dx)) * ((1 / 2 : ℝ) * (ν * dx)) ^ n := by
      ext n; dsimp [a]; ring
    rw [heq]
    exact hgeom.mul_left _
  have htail : 0 ≤ ∑' n : ℕ, a (n + 3) * (ν * dx) ^ (n + 2) :=
    tsum_nonneg fun n ↦ mul_nonneg (by dsimp [a]; positivity) (pow_nonneg (by positivity) _)
  have hR : ∃ R > 0, Summable (fun n : ℕ ↦ ‖a (n + 2)‖ * (R * |dx|) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ ‖a (n + 2)‖ * (ν * |dx|) ^ (n + 1)) =
        fun n ↦ a (n + 2) * (ν * dx) ^ (n + 1) := by
      ext n; rw [Real.norm_of_nonneg (by dsimp [a]; positivity), abs_of_nonneg hdx_nn]
    exact ⟨ν, hν, heq ▸ hsum⟩
  have hbound := virialPressureRatio_ideal_bound_of_radial (by norm_num : (0 : ℝ) ≤ lam)
    zero_lt_one hv_eq hv_deriv hv0 hv1 hpos hν (by dsimp [a]; positivity) hsum htail
  exact ⟨1, 1, 1, lam, m, ν, a, v_rad, v, one_ne_zero, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, zero_lt_one, hν,
    thermalWavelengthSq_pos one_ne_zero zero_lt_one zero_lt_one zero_lt_one,
    by dsimp [a]; norm_num, hv_eq, hv_sm, hv_cs, hnorm2d, hsum, htail, hR,
    (hbound.2.2 (by norm_num)).2⟩

end Papers.arxiv_2107_09342

end

end
