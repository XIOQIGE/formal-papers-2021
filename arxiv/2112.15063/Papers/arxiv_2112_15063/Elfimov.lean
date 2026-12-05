module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2112_15063.IsochronousFlow

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2112_15063.WallisAbel
import TauCeti.Analysis.Analytic.Inverse

/-!
# Elfimov's Separable Isochronous Hamiltonians

Formalization of N. Elfimov's existence theorem (§1.3 Example 2 of D. Treschev,
*Isochronicity in 1 DOF*, `arXiv:2112.15063v1`), proved under standard Lean axioms: for any
real-analytic function `f : ℝ → ℝ` at `0` with `f 0 = 1` and `deriv f 0 = 1`, there exists a
real-analytic function `φ : ℝ → ℝ` at `0` with `φ 0 = 1` and `deriv φ 0 = 1` such that the
separable Hamiltonian `H(x, y) = φ(y ^ 2) * f(x ^ 2)` is locally isochronous with period `π`, and
`π * H(x, y)` is locally isochronous with period `1`.

## Main declarations

- `Papers.arxiv_2112_15063.exists_analyticAt_elfimov_isIsochronousWithPeriod_pi`
- `Papers.arxiv_2112_15063.exists_analyticAt_elfimov_rescaled_isIsochronousWithPeriod_one`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.3 Example 2 (lines 269–278): `exists_analyticAt_elfimov_isIsochronousWithPeriod_pi`,
  `exists_analyticAt_elfimov_rescaled_isIsochronousWithPeriod_one`.

## Formalization Notes

See `README.md#formalization-notes` and `IsochronousFlow.lean` for the period normalization
(`π` vs `1`) of `H(x, y) = φ(y ^ 2) * f(x ^ 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15063

open Filter Finset Set intervalIntegral
open scoped Nat Topology

private lemma hasFDerivAt_elfimovHamiltonian' {f phi : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (p.1 ^ 2)) (hphi : DifferentiableAt ℝ phi (p.2 ^ 2)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ phi (q.2 ^ 2) * f (q.1 ^ 2))
      ((innerSL ℝ (2 * p.1 * phi (p.2 ^ 2) * deriv f (p.1 ^ 2))).coprod
        (innerSL ℝ (2 * p.2 * deriv phi (p.2 ^ 2) * f (p.1 ^ 2)))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * p.1) • .fst ℝ ℝ ℝ) p := by
    simpa [Nat.cast_ofNat, pow_one] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • .snd ℝ ℝ ℝ) p := by
    simpa [Nat.cast_ofNat, pow_one] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).pow 2
  have hf_c : HasFDerivAt (fun q : ℝ × ℝ ↦ f (q.1 ^ 2))
      (deriv f (p.1 ^ 2) • (2 * p.1) • .fst ℝ ℝ ℝ) p := hf.hasDerivAt.comp_hasFDerivAt p h1
  have hphi_c : HasFDerivAt (fun q : ℝ × ℝ ↦ phi (q.2 ^ 2))
      (deriv phi (p.2 ^ 2) • (2 * p.2) • .snd ℝ ℝ ℝ) p := hphi.hasDerivAt.comp_hasFDerivAt p h2
  refine (hphi_c.mul hf_c).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma hamiltonianVectorField_elfimov_apply' {f phi : ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (p.1 ^ 2)) (hphi : DifferentiableAt ℝ phi (p.2 ^ 2)) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun q : ℝ × ℝ ↦ phi (q.2 ^ 2) * f (q.1 ^ 2)) p =
      (2 * p.2 * deriv phi (p.2 ^ 2) * f (p.1 ^ 2),
        -(2 * p.1 * phi (p.2 ^ 2) * deriv f (p.1 ^ 2))) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_elfimovHamiltonian' hf hphi)

private lemma two_mul_factorial_le_four_pow_mul_sq (n : ℕ) : (2 * n)! ≤ 4 ^ n * (n)! * (n)! := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! by
        change (2 * k + 2)! = _; rw [Nat.factorial_succ, Nat.factorial_succ]; ring,
      show 4 ^ (k + 1) * (k + 1)! * (k + 1)! =
          (2 * k + 2) * (2 * k + 2) * (4 ^ k * (k)! * (k)!) by
        rw [pow_succ, Nat.factorial_succ]; ring]
    exact Nat.mul_le_mul (by nlinarith) ih

private lemma exists_odd_coord_of_analyticAt {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 1) :
    ∃ (Ξ A : ℝ → ℝ) (δ₁ : ℝ),
      0 < δ₁ ∧ AnalyticAt ℝ A 0 ∧ A 0 = 1 ∧ (∀ z, Ξ (-z) = -Ξ z) ∧ Ξ 0 = 0 ∧
      ∀ z, |z| < δ₁ →
        HasDerivAt Ξ (A (z ^ 2)) z ∧ 0 < A (z ^ 2) ∧ f (Ξ z ^ 2) = Real.exp (z ^ 2) ∧
        DifferentiableAt ℝ f (Ξ z ^ 2) ∧ AnalyticAt ℝ A (z ^ 2) := by
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ f p.2 - Real.exp p.1
  have hF₁ : AnalyticAt ℝ F₁ (0, 0) :=
    (hf.comp_of_eq analyticAt_snd rfl).sub analyticAt_fst.rexp'
  have hdF₁ : deriv (fun s ↦ F₁ (0, s)) 0 ≠ 0 := by
    have hd : HasDerivAt (fun s ↦ F₁ (0, s)) (deriv f 0 - 0) 0 :=
      hf.differentiableAt.hasDerivAt.sub (hasDerivAt_const 0 (Real.exp 0))
    rw [hd.deriv, hdf0, sub_zero]; exact one_ne_zero
  obtain ⟨Φ_f, hΦ_f, hΦ_f0, hΦ_feq, -⟩ :=
    hF₁.exists_analyticAt_eventually_eq_zero_iff (by simp [F₁, hf0]) hdF₁
  dsimp only at hΦ_f hΦ_f0 hΦ_feq
  have hfeq_exp : (fun u ↦ f (Φ_f u)) =ᶠ[𝓝 0] Real.exp := by
    filter_upwards [hΦ_feq] with u hu using sub_eq_zero.mp hu
  have hdΦ_f0 : deriv Φ_f 0 = 1 := by
    have hf' : HasDerivAt f (deriv f 0) (Φ_f 0) := by
      rw [hΦ_f0]; exact hf.differentiableAt.hasDerivAt
    have hd_rhs : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hu := (hd_rhs.congr_of_eventuallyEq hfeq_exp).unique
      (hf'.comp 0 hΦ_f.differentiableAt.hasDerivAt)
    rw [hdf0, one_mul] at hu; exact hu.symm
  let q_f : ℝ → ℝ := dslope Φ_f 0
  have hq_f : AnalyticAt ℝ q_f 0 := hΦ_f.dslope 0
  have hq_f0 : q_f 0 = 1 := by simp [q_f, dslope_same, hdΦ_f0]
  have hmul_qf : ∀ u : ℝ, u * q_f u = Φ_f u := fun u ↦ by
    simpa [q_f, hΦ_f0] using sub_smul_dslope Φ_f 0 u
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 - q_f p.1
  have hF₂ : AnalyticAt ℝ F₂ (0, 1) :=
    (analyticAt_snd.pow 2).sub (hq_f.comp_of_eq analyticAt_fst rfl)
  have hdF₂ : deriv (fun w : ℝ ↦ F₂ (0, w)) 1 ≠ 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ F₂ (0, w)) (((2 : ℕ) : ℝ) * (1 : ℝ) ^ 1 - 0) 1 :=
      (hasDerivAt_pow 2 (1 : ℝ)).sub (hasDerivAt_const 1 (q_f 0))
    rw [hd.deriv]; norm_num
  obtain ⟨r_f, hr_f, hr_f0, hr_feq, -⟩ :=
    hF₂.exists_analyticAt_eventually_eq_zero_iff (by simp [F₂, hq_f0]) hdF₂
  dsimp only at hr_f hr_f0 hr_feq
  let Ξ : ℝ → ℝ := fun z ↦ z * r_f (z ^ 2)
  let A : ℝ → ℝ := fun u ↦ r_f u + 2 * u * deriv r_f u
  have hA : AnalyticAt ℝ A 0 := hr_f.add ((analyticAt_const.mul analyticAt_id).mul hr_f.deriv)
  have hA0 : A 0 = 1 := by simp [A, hr_f0]
  have hsq_c : ContinuousAt (fun z : ℝ ↦ z ^ 2) 0 := (continuous_pow 2).continuousAt
  have hΞ_c : ContinuousAt (fun z : ℝ ↦ Ξ z ^ 2) 0 :=
    (continuousAt_id.mul (ContinuousAt.comp_of_eq hr_f.continuousAt hsq_c (by simp))).pow 2
  have hnhds : ∀ᶠ z : ℝ in 𝓝 0,
      AnalyticAt ℝ r_f (z ^ 2) ∧ AnalyticAt ℝ A (z ^ 2) ∧ 0 < A (z ^ 2) ∧
      f (Φ_f (z ^ 2)) - Real.exp (z ^ 2) = 0 ∧ r_f (z ^ 2) ^ 2 - q_f (z ^ 2) = 0 ∧
      AnalyticAt ℝ f (Ξ z ^ 2) := by
    filter_upwards [hsq_c.eventually ((isOpen_analyticAt ℝ r_f).mem_nhds (by simpa using hr_f)),
      hsq_c.eventually ((isOpen_analyticAt ℝ A).mem_nhds (by simpa using hA)),
      hsq_c.eventually (by simpa using
        hA.continuousAt.eventually (Ioi_mem_nhds (by simp [hA0] : (0 : ℝ) < A 0))),
      hsq_c.eventually (by simpa using hΦ_feq), hsq_c.eventually (by simpa using hr_feq),
      hΞ_c.eventually ((isOpen_analyticAt ℝ f).mem_nhds (by simpa [Ξ] using hf))]
      with z h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨Ξ, A, δ₁, hδ₁, hA, hA0, fun z ↦ by simp [Ξ], by simp [Ξ], fun z hz ↦ ?_⟩
  obtain ⟨hrz, hAz, hApos, hfeq, hreq, hfz⟩ := hball (by simpa [Real.dist_eq] using hz)
  have hΞ_d : HasDerivAt Ξ (A (z ^ 2)) z := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ r_f (x ^ 2))
        (deriv r_f (z ^ 2) * (((2 : ℕ) : ℝ) * z ^ 1)) z :=
      HasDerivAt.comp (h₂ := r_f) (h := fun x : ℝ ↦ x ^ 2) z
        hrz.differentiableAt.hasDerivAt (hasDerivAt_pow 2 z)
    refine ((hasDerivAt_id z).mul hcomp).congr_deriv ?_
    simp only [A, id_eq, Nat.cast_ofNat, pow_one]; ring
  have hΞ_sq : Ξ z ^ 2 = Φ_f (z ^ 2) := by
    rw [show Ξ z ^ 2 = z ^ 2 * r_f (z ^ 2) ^ 2 by simp [Ξ]; ring, sub_eq_zero.mp hreq, hmul_qf]
  exact ⟨hΞ_d, hApos, by rw [hΞ_sq, sub_eq_zero.mp hfeq], hfz.differentiableAt, hAz⟩

private lemma summable_norm_powerSeries_of_abs_le {c : ℕ → ℝ} {K v : ℝ}
    (hc : ∀ m, |c m| ≤ K ^ m) (hK : 0 < K) (hv : |v| < K⁻¹) :
    Summable (fun m ↦ ‖c m * v ^ m‖) := by
  have hKv : K * |v| < 1 := (mul_lt_mul_of_pos_left hv hK).trans_eq (mul_inv_cancel₀ hK.ne')
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (mul_nonneg hK.le (abs_nonneg v)) hKv)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (hc m) (pow_nonneg (abs_nonneg v) m)

private lemma analyticAt_tsum_of_abs_le_pow {c : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : ∀ m, |c m| ≤ K ^ m) :
    AnalyticAt ℝ (fun v : ℝ ↦ ∑' m, c m * v ^ m) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hp_coeff : ∀ m, p.coeff m = c m := fun m ↦ by
    change p m (fun _ ↦ 1) = c m; rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp
  refine (hasFPowerSeriesAt_iff.mpr ?_).analyticAt (p := p)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hK)] with v hv
  have hv' : |v| < K⁻¹ := by simpa [Metric.mem_ball, Real.dist_eq] using hv
  have hfn : (fun m ↦ v ^ m • p.coeff m) = fun m ↦ c m * v ^ m :=
    funext fun m ↦ by rw [hp_coeff, smul_eq_mul, mul_comm]
  rw [zero_add, hfn]
  exact (summable_norm_powerSeries_of_abs_le hc hK hv').of_norm.hasSum

private lemma exists_phi_and_odd_coord_of_beta {c : ℕ → ℝ} {K : ℝ}
    (hc0 : c 0 = 1) (hK : 0 < K) (hc : ∀ m, |c m| ≤ K ^ m) :
    ∃ (phi Ψ B : ℝ → ℝ) (δ₂ : ℝ),
      0 < δ₂ ∧ AnalyticAt ℝ phi 0 ∧ phi 0 = 1 ∧ deriv phi 0 = 1 ∧
      (∀ v, |v| ≤ (2 * K)⁻¹ → HasSum (fun m ↦ c m * v ^ m) (B v)) ∧
      (∀ w, Ψ (-w) = -Ψ w) ∧ Ψ 0 = 0 ∧
      ∀ w, |w| < δ₂ →
        HasDerivAt Ψ (B (w ^ 2)) w ∧ 0 < B (w ^ 2) ∧ phi (Ψ w ^ 2) = Real.exp (w ^ 2) ∧
        DifferentiableAt ℝ phi (Ψ w ^ 2) ∧ AnalyticAt ℝ B (w ^ 2) := by
  let B : ℝ → ℝ := fun v ↦ ∑' m, c m * v ^ m
  have hB : AnalyticAt ℝ B 0 := analyticAt_tsum_of_abs_le_pow hK hc
  have hB0 : B 0 = 1 := by
    dsimp only [B]; rw [tsum_eq_single 0]; · simp [hc0]
    · intro m hm; simp [zero_pow hm]
  have hB_sum : ∀ v, |v| ≤ (2 * K)⁻¹ → HasSum (fun m ↦ c m * v ^ m) (B v) := fun v hv ↦
    (summable_norm_powerSeries_of_abs_le hc hK
      (hv.trans_lt (inv_strictAnti₀ hK (by linarith)))).of_norm.hasSum
  let c_int : ℕ → ℝ := fun m ↦ c m / (2 * (m : ℝ) + 1)
  have hc_int_le : ∀ m, |c_int m| ≤ K ^ m := fun m ↦ by
    have hden : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (hc m).trans (by simpa using mul_le_mul_of_nonneg_left hden (pow_nonneg hK.le m))
  let g_B : ℝ → ℝ := fun v ↦ ∑' m, c_int m * v ^ m
  have hg_B : AnalyticAt ℝ g_B 0 := analyticAt_tsum_of_abs_le_pow hK hc_int_le
  have hg_B0 : g_B 0 = 1 := by
    dsimp only [g_B]; rw [tsum_eq_single 0]; · simp [c_int, hc0]
    · intro m hm; simp [zero_pow hm]
  let Ψ : ℝ → ℝ := fun w ↦ w * g_B (w ^ 2)
  let r₀ : ℝ := Real.sqrt ((2 * K)⁻¹)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (inv_pos.mpr (by positivity))
  have hΨ_deriv_ball : ∀ w ∈ Ioo (-r₀) r₀, HasDerivAt Ψ (B (w ^ 2)) w := fun w hw ↦ by
    let g_term : ℕ → ℝ → ℝ := fun m z ↦ c_int m * z ^ (2 * m + 1)
    let g_deriv : ℕ → ℝ → ℝ := fun m z ↦ c m * (z ^ 2) ^ m
    have hg_d : ∀ m y, y ∈ Ioo (-r₀) r₀ → HasDerivAt (g_term m) (g_deriv m y) y := fun m y _ ↦ by
      refine ((hasDerivAt_pow (2 * m + 1) y).const_mul (c_int m)).congr_deriv ?_
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      simp only [c_int, g_deriv, ← pow_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      field_simp [hne]
    have hg_b : ∀ m y, y ∈ Ioo (-r₀) r₀ → ‖g_deriv m y‖ ≤ (1 / 2 : ℝ) ^ m := fun m y hy ↦ by
      have hy_sq : y ^ 2 ≤ (2 * K)⁻¹ := by
        have h1 := pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le 2
        rw [sq_abs] at h1; exact h1.trans_eq (Real.sq_sqrt (inv_nonneg.mpr (by positivity)))
      have hKy : K * y ^ 2 ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hy_sq hK.le).trans_eq (by field_simp [hK.ne'])
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg y)]
      exact (mul_le_mul_of_nonneg_right (hc m) (pow_nonneg (sq_nonneg y) m)).trans
        ((mul_pow K (y ^ 2) m).symm ▸ pow_le_pow_left₀ (mul_nonneg hK.le (sq_nonneg y)) hKy m)
    have hg0_sum : Summable (fun m ↦ g_term m 0) := by
      simp only [g_term, zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) isOpen_Ioo isPreconnected_Ioo
      hg_d hg_b (by simp [hr₀] : (0 : ℝ) ∈ Ioo (-r₀) r₀) hg0_sum hw
    have hfun_eq : (fun z : ℝ ↦ ∑' m, g_term m z) = Ψ := funext fun z ↦ by
      have hterm : ∀ m, g_term m z = z * (c_int m * (z ^ 2) ^ m) := fun m ↦ by
        simp only [g_term, pow_succ, pow_mul]; ring
      simp_rw [hterm, tsum_mul_left]; rfl
    rwa [hfun_eq] at htsum
  let Φ_phi : ℝ → ℝ := fun v ↦ v * g_B v ^ 2
  have hΦ_phi : AnalyticAt ℝ Φ_phi 0 := analyticAt_id.mul (hg_B.pow 2)
  have hΦ_phi0 : Φ_phi 0 = 0 := by simp [Φ_phi]
  have hdΦ_phi0 : deriv Φ_phi 0 = 1 :=
    (((hasDerivAt_id (0 : ℝ)).mul ((hg_B.differentiableAt.hasDerivAt).pow 2)).congr_deriv
      (by simp [hg_B0]) : HasDerivAt Φ_phi 1 0).deriv
  let F_inv : ℝ × ℝ → ℝ := fun p ↦ Φ_phi p.2 - p.1
  have hF_inv : AnalyticAt ℝ F_inv (0, 0) :=
    (hΦ_phi.comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hdF_inv : deriv (fun v : ℝ ↦ F_inv (0, v)) 0 ≠ 0 := by
    have hd : HasDerivAt (fun v : ℝ ↦ F_inv (0, v)) (deriv Φ_phi 0 - 0) 0 :=
      hΦ_phi.differentiableAt.hasDerivAt.sub (hasDerivAt_const 0 (0 : ℝ))
    rw [hd.deriv, hdΦ_phi0]; norm_num
  obtain ⟨V_phi, hV_phi, hV_phi0, -, hV_iff⟩ :=
    hF_inv.exists_analyticAt_eventually_eq_zero_iff (by simp [F_inv, hΦ_phi0]) hdF_inv
  dsimp only at hV_phi hV_phi0 hV_iff
  have hV_left : ∀ᶠ v : ℝ in 𝓝 0, V_phi (Φ_phi v) = v := by
    filter_upwards [(hΦ_phi.continuousAt.prodMk continuousAt_id).eventually
      (by simpa [hΦ_phi0] using hV_iff)] with v hv using hv.mp (sub_self (Φ_phi v))
  have hdV_phi0 : deriv V_phi 0 = 1 := by
    have hv' : HasDerivAt V_phi (deriv V_phi 0) (Φ_phi 0) := by
      rw [hΦ_phi0]; exact hV_phi.differentiableAt.hasDerivAt
    have hu := ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hV_left).unique
      (hv'.comp 0 hΦ_phi.differentiableAt.hasDerivAt)
    rw [hdΦ_phi0, mul_one] at hu; exact hu.symm
  let phi : ℝ → ℝ := fun y2 ↦ Real.exp (V_phi y2)
  have hphi : AnalyticAt ℝ phi 0 := hV_phi.rexp'
  have hphi0 : phi 0 = 1 := by simp [phi, hV_phi0]
  have hdphi0 : deriv phi 0 = 1 := by
    have hd : HasDerivAt phi (Real.exp (V_phi 0) * deriv V_phi 0) 0 :=
      HasDerivAt.comp (h₂ := Real.exp) (h := V_phi) 0
        (Real.hasDerivAt_exp (V_phi 0)) hV_phi.differentiableAt.hasDerivAt
    rw [hd.deriv, hV_phi0, hdV_phi0, Real.exp_zero, mul_one]
  have hsq_c : ContinuousAt (fun w : ℝ ↦ w ^ 2) 0 := (continuous_pow 2).continuousAt
  have hΨ_c : ContinuousAt (fun w : ℝ ↦ Ψ w ^ 2) 0 :=
    (continuousAt_id.mul (ContinuousAt.comp_of_eq hg_B.continuousAt hsq_c (by simp))).pow 2
  have hnhds : ∀ᶠ w : ℝ in 𝓝 0,
      |w| < r₀ ∧ AnalyticAt ℝ B (w ^ 2) ∧ 0 < B (w ^ 2) ∧
      V_phi (Φ_phi (w ^ 2)) = w ^ 2 ∧ AnalyticAt ℝ phi (Ψ w ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀,
      hsq_c.eventually ((isOpen_analyticAt ℝ B).mem_nhds (by simpa using hB)),
      hsq_c.eventually (by simpa using
        hB.continuousAt.eventually (Ioi_mem_nhds (by simp [hB0] : (0 : ℝ) < B 0))),
      hsq_c.eventually (by simpa using hV_left),
      hΨ_c.eventually ((isOpen_analyticAt ℝ phi).mem_nhds (by simpa [Ψ] using hphi))]
      with w h1 h2 h3 h4 h5
      using ⟨by simpa [Metric.mem_ball, Real.dist_eq] using h1, h2, h3, h4, h5⟩
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨phi, Ψ, B, δ₂, hδ₂, hphi, hphi0, hdphi0, hB_sum,
    fun w ↦ by simp [Ψ], by simp [Ψ], fun w hw ↦ ?_⟩
  obtain ⟨hwr₀, hBw, hBpos, hVw, hphiw⟩ := hball (by simpa [Real.dist_eq] using hw)
  have hΨ_sq : Ψ w ^ 2 = Φ_phi (w ^ 2) := by simp [Ψ, Φ_phi]; ring
  exact ⟨hΨ_deriv_ball w (abs_lt.mp hwr₀), hBpos, by simp [phi, hΨ_sq, hVw],
    hphiw.differentiableAt, hBw⟩

private lemma geom_trig_term_bound {c : ℕ → ℝ} {C R ε : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hε : 0 ≤ ε)
    (hRε : R * ε ≤ 1 / 2) (hc_le : ∀ n, |c n| ≤ C * R ^ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (k : ℕ) : ‖c k * (ε * s) ^ k‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  have hle : R * (ε * s) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε hs1) hR.le).trans hRε
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mul_nonneg hε hs0)]
  calc
    |c k| * (ε * s) ^ k ≤ (C * R ^ k) * (ε * s) ^ k :=
      mul_le_mul_of_nonneg_right (hc_le k) (pow_nonneg (mul_nonneg hε hs0) k)
    _ = C * (R * (ε * s)) ^ k := by rw [mul_pow]; ring
    _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle k) hC

private lemma abel_integral_eq_pi_div_two_mul_exp {A B : ℝ → ℝ} {α c : ℕ → ℝ}
    {C_A R_A K ε : ℝ} (hCA : 0 ≤ C_A) (hRA : 0 < R_A) (hK : 0 < K) (hε : 0 ≤ ε)
    (hRAε : R_A * ε ≤ 1 / 2) (hKε : K * ε ≤ 1 / 2)
    (hA_sum : ∀ u, |u| ≤ ε → HasSum (fun n ↦ α n * u ^ n) (A u))
    (hB_sum : ∀ v, |v| ≤ ε → HasSum (fun m ↦ c m * v ^ m) (B v))
    (hα_le : ∀ n, |α n| ≤ C_A * R_A ^ n) (hc_le : ∀ m, |c m| ≤ K ^ m)
    (hinv : ∀ N, ∑ k ∈ Finset.range (N + 1),
      (α k * ((2 * k)! : ℝ) / ((4 ^ k * (k)! : ℕ) : ℝ)) *
        (c (N - k) * ((2 * (N - k))! : ℝ) / ((4 ^ (N - k) * (N - k)! : ℕ) : ℝ)) = 1) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), A (ε * Real.cos θ ^ 2) * B (ε * Real.sin θ ^ 2) =
      (Real.pi / 2) * Real.exp ε := by
  let d : ℕ → ℝ → ℝ := fun N θ ↦ ∑ k ∈ Finset.range (N + 1),
    (α k * (ε * Real.cos θ ^ 2) ^ k) * (c (N - k) * (ε * Real.sin θ ^ 2) ^ (N - k))
  let u_A : ℕ → ℝ := fun k ↦ C_A * (1 / 2 : ℝ) ^ k
  let u_B : ℕ → ℝ := fun m ↦ 1 * (1 / 2 : ℝ) ^ m
  have huA_s : Summable u_A := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have huB_s : Summable u_B := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have huA_n : Summable (fun k ↦ ‖u_A k‖) :=
    huA_s.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
  have huB_n : Summable (fun m ↦ ‖u_B m‖) :=
    huB_s.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm
  let u_dom : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range (N + 1), u_A k * u_B (N - k)
  have hudom_s : Summable u_dom := summable_sum_mul_range_of_summable_norm' huA_n huA_s huB_n huB_s
  have hterm_A : ∀ k θ, ‖α k * (ε * Real.cos θ ^ 2) ^ k‖ ≤ u_A k := fun k θ ↦
    geom_trig_term_bound hCA hRA hε hRAε hα_le (sq_nonneg _)
      (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]) k
  have hterm_B : ∀ m θ, ‖c m * (ε * Real.sin θ ^ 2) ^ m‖ ≤ u_B m := fun m θ ↦
    geom_trig_term_bound zero_le_one hK hε hKε (fun n ↦ by simpa using hc_le n) (sq_nonneg _)
      (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]) m
  have hpt : ∀ θ, Tendsto (fun M ↦ ∑ N ∈ Finset.range M, d N θ) atTop
      (𝓝 (A (ε * Real.cos θ ^ 2) * B (ε * Real.sin θ ^ 2))) := fun θ ↦ by
    have hu_le : |ε * Real.cos θ ^ 2| ≤ ε := by
      rw [abs_of_nonneg (mul_nonneg hε (sq_nonneg _))]
      exact mul_le_of_le_one_right hε
        (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)])
    have hv_le : |ε * Real.sin θ ^ 2| ≤ ε := by
      rw [abs_of_nonneg (mul_nonneg hε (sq_nonneg _))]
      exact mul_le_of_le_one_right hε
        (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)])
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_A k θ) huA_s)
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_B m θ) huB_s)
    rw [(hA_sum _ hu_le).tsum_eq, (hB_sum _ hv_le).tsum_eq] at hcauchy
    exact hcauchy.tendsto_sum_nat
  have hbound : ∀ M θ, ‖∑ N ∈ Finset.range M, d N θ‖ ≤ ∑' N, u_dom N := fun M θ ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun N _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hterm_A k θ) (hterm_B (N - k) θ) (norm_nonneg _) (by positivity))).trans
      (hudom_s.sum_le_tsum (Finset.range M) fun N _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (by positivity)))
  have htend_lhs := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ∑' N, u_dom N)
    (Eventually.of_forall fun M ↦
      (by fun_prop : Continuous fun θ ↦ ∑ N ∈ Finset.range M, d N θ).aestronglyMeasurable)
    (Eventually.of_forall fun M ↦ Filter.Eventually.of_forall fun θ _ ↦ hbound M θ)
    (continuous_const.intervalIntegrable 0 (Real.pi / 2) (μ := MeasureTheory.volume))
    (Filter.Eventually.of_forall fun θ _ ↦ hpt θ)
  have hint_d : ∀ N, (∫ θ in (0 : ℝ)..(Real.pi / 2), d N θ) =
      (Real.pi / 2) * (ε ^ N / ((N)! : ℝ)) := fun N ↦ by
    simp only [d]; rw [intervalIntegral.integral_finsetSum]
    · have hterm_int : ∀ k ∈ Finset.range (N + 1),
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            (α k * (ε * Real.cos θ ^ 2) ^ k) * (c (N - k) * (ε * Real.sin θ ^ 2) ^ (N - k))) =
          (Real.pi / 2) * (ε ^ N / ((N)! : ℝ)) *
            ((α k * ((2 * k)! : ℝ) / ((4 ^ k * (k)! : ℕ) : ℝ)) *
              (c (N - k) * ((2 * (N - k))! : ℝ) / ((4 ^ (N - k) * (N - k)! : ℕ) : ℝ))) := by
        intro k hk
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrew : (fun θ : ℝ ↦
            (α k * (ε * Real.cos θ ^ 2) ^ k) * (c (N - k) * (ε * Real.sin θ ^ 2) ^ (N - k))) =
            fun θ : ℝ ↦ (α k * c (N - k) * ε ^ N) *
              (Real.cos θ ^ (2 * k) * Real.sin θ ^ (2 * (N - k))) := funext fun θ ↦ by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
            show ε ^ N = ε ^ k * ε ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hkN]]
          ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_mul_sin_pow,
          Nat.add_sub_of_le hkN]
        push_cast
        rw [show (4 : ℝ) ^ N = (4 : ℝ) ^ k * (4 : ℝ) ^ (N - k) by
          rw [← pow_add, Nat.add_sub_of_le hkN]]
        have hd_k : ((k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hd_nk : ((N - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
        have hd_N : ((N)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
      rw [Finset.sum_congr rfl hterm_int, ← Finset.mul_sum, hinv N, mul_one]
    · exact fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have htend_rhs : Tendsto (fun M ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ N ∈ Finset.range M, d N θ)
      atTop (𝓝 ((Real.pi / 2) * Real.exp ε)) := by
    have hsum_eq : ∀ M, (∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ N ∈ Finset.range M, d N θ) =
        (Real.pi / 2) * ∑ N ∈ Finset.range M, ε ^ N / ((N)! : ℝ) := fun M ↦ by
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [hint_d, ← Finset.mul_sum]
      · exact fun N _ ↦ (by fun_prop : Continuous (d N)).intervalIntegrable 0 (Real.pi / 2)
    simp_rw [hsum_eq]; rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ε).tendsto_sum_nat.const_mul (Real.pi / 2)
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma exists_periodic_angle_solution {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ ϑ, 0 < g ϑ) (hg_per : ∀ ϑ, g (ϑ + Real.pi) = g ϑ)
    (hg_symm : ∀ ϑ, g (Real.pi - ϑ) = g ϑ)
    (hg_int : ∫ ϑ in (0 : ℝ)..(Real.pi / 2), g ϑ = Real.pi / 4) (θ₀ : ℝ) :
    ∃ Θ : ℝ → ℝ, Θ 0 = θ₀ ∧ (∀ t, Θ (t + Real.pi) = Θ t + 2 * Real.pi) ∧
      ∀ t, HasDerivAt Θ (g (Θ t))⁻¹ t := by
  have hg_2pi : Function.Periodic g (2 * Real.pi) := fun ϑ ↦ by
    rw [show ϑ + 2 * Real.pi = (ϑ + Real.pi) + Real.pi by ring, hg_per, hg_per]
  have hint_pi : ∫ ϑ in (0 : ℝ)..Real.pi, g ϑ = Real.pi / 2 := by
    have hsplit := (integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2) (μ := MeasureTheory.volume))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi (μ := MeasureTheory.volume))).symm
    have hc := integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    simp only [hg_symm, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    linarith
  have hint_2pi : ∀ θ, ∫ ϑ in θ..(θ + 2 * Real.pi), g ϑ = Real.pi := by
    have hsplit := (integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi (μ := MeasureTheory.volume))
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi) (μ := MeasureTheory.volume))).symm
    have hc := integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    simp only [hg_per, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hc
    intro θ
    have hd_zero : ∀ x : ℝ, HasDerivAt (fun u ↦ ∫ ϑ in u..(u + 2 * Real.pi), g ϑ) 0 x := fun x ↦ by
      have hsub : (fun u : ℝ ↦ ∫ ϑ in u..(u + 2 * Real.pi), g ϑ) =
          fun u ↦ (∫ ϑ in (0 : ℝ)..(u + 2 * Real.pi), g ϑ) - ∫ ϑ in (0 : ℝ)..u, g ϑ :=
        funext fun u ↦ eq_sub_of_add_eq' (integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 u (μ := MeasureTheory.volume))
          (hg_cont.intervalIntegrable u (u + 2 * Real.pi) (μ := MeasureTheory.volume)))
      rw [hsub]
      have h1 : HasDerivAt (fun u ↦ ∫ ϑ in (0 : ℝ)..(u + 2 * Real.pi), g ϑ) (g x) x :=
        (HasDerivAt.comp (h₂ := fun y ↦ ∫ ϑ in (0 : ℝ)..y, g ϑ) (h := fun u ↦ u + 2 * Real.pi) x
          (hg_cont.integral_hasStrictDerivAt 0 (x + 2 * Real.pi)).hasDerivAt
          ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by rw [mul_one, hg_2pi x])
      exact (h1.sub (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_deriv (sub_self _)
    have hconst : (∫ ϑ in θ..(θ + 2 * Real.pi), g ϑ) = ∫ ϑ in (0 : ℝ)..(0 + 2 * Real.pi), g ϑ :=
      is_const_of_deriv_eq_zero (fun x ↦ (hd_zero x).differentiableAt)
        (fun x ↦ (hd_zero x).deriv) θ 0
    rw [zero_add] at hconst; linarith
  obtain ⟨ϑ_m, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.pi_pos.le)
    hg_cont.continuousOn
  let c_min : ℝ := g ϑ_m
  have hc_pos : 0 < c_min := hg_pos ϑ_m
  have hg_ge : ∀ ϑ, c_min ≤ g ϑ := fun ϑ ↦ by
    let k : ℤ := ⌊ϑ / Real.pi⌋
    have heq : g (ϑ - k * Real.pi) = g ϑ := by
      simpa [sub_eq_add_neg] using (Function.Periodic.sub_zsmul_eq hg_per k (x := ϑ))
    rw [← heq]
    exact hmin ⟨Int.sub_floor_div_mul_nonneg ϑ Real.pi_pos,
      (Int.sub_floor_div_mul_lt ϑ Real.pi_pos).le⟩
  let τ : ℝ → ℝ := fun θ ↦ ∫ ϑ in θ₀..θ, g ϑ
  have hτ_d : ∀ θ, HasDerivAt τ (g θ) θ := fun θ ↦
    (hg_cont.integral_hasStrictDerivAt θ₀ θ).hasDerivAt
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun θ ↦ (hτ_d θ).continuousAt
  have hτ_diff : ∀ a b, a ≤ b → c_min * (b - a) ≤ τ b - τ a := fun a b hab ↦ by
    have hadj := integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable θ₀ a (μ := MeasureTheory.volume))
      (hg_cont.intervalIntegrable a b (μ := MeasureTheory.volume))
    have h1 : τ b - τ a = ∫ ϑ in a..b, g ϑ := by dsimp only [τ]; linarith
    rw [h1, ← show (∫ _ in a..b, c_min) = c_min * (b - a) by simp [mul_comm]]
    exact integral_mono_on hab (continuous_const.intervalIntegrable a b)
      (hg_cont.intervalIntegrable a b) fun ϑ _ ↦ hg_ge ϑ
  have hτ_mono : StrictMono τ := fun a b hab ↦ by
    linarith [hτ_diff a b hab.le, mul_pos hc_pos (sub_pos.mpr hab)]
  have hτ_surj : Function.Surjective τ := fun t ↦ by
    let L : ℝ := (|t| + 1) / c_min
    have hL : 0 < L := div_pos (by positivity) hc_pos
    have hτ0 : τ θ₀ = 0 := by simp [τ]
    have hmul : c_min * L = |t| + 1 := mul_div_cancel₀ _ hc_pos.ne'
    have hlow : τ (θ₀ - L) ≤ t := by
      linarith [hτ_diff (θ₀ - L) θ₀ (by linarith), neg_abs_le t]
    have hhigh : t ≤ τ (θ₀ + L) := by
      linarith [hτ_diff θ₀ (θ₀ + L) (by linarith), le_abs_self t]
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by linarith) hτ_cont.continuousOn ⟨hlow, hhigh⟩
    exact ⟨a, ha⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ_mono hτ_surj
  let Θ : ℝ → ℝ := e.symm
  have hτ_Θ : ∀ t, τ (Θ t) = t := e.apply_symm_apply
  refine ⟨Θ, hτ_mono.injective (by rw [hτ_Θ 0]; simp [τ]), fun t ↦ hτ_mono.injective ?_,
    fun t ↦ HasDerivAt.of_local_left_inverse e.toHomeomorph.symm.continuous.continuousAt
      (hτ_d (Θ t)) (hg_pos (Θ t)).ne' (Eventually.of_forall hτ_Θ)⟩
  have hadj := integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable θ₀ (Θ t) (μ := MeasureTheory.volume))
    (hg_cont.intervalIntegrable (Θ t) (Θ t + 2 * Real.pi) (μ := MeasureTheory.volume))
  rw [hτ_Θ (t + Real.pi)]; dsimp only [τ] at hadj ⊢; linarith [hint_2pi (Θ t), hτ_Θ t]

private lemma exp_coord_deriv_ident {f Ξ A : ℝ → ℝ} {δ : ℝ}
    (hprop : ∀ z, |z| < δ → HasDerivAt Ξ (A (z ^ 2)) z ∧ 0 < A (z ^ 2) ∧
      f (Ξ z ^ 2) = Real.exp (z ^ 2) ∧ DifferentiableAt ℝ f (Ξ z ^ 2) ∧ AnalyticAt ℝ A (z ^ 2))
    {z : ℝ} (hz : |z| < δ) :
    2 * Ξ z * deriv f (Ξ z ^ 2) * A (z ^ 2) = 2 * z * Real.exp (z ^ 2) := by
  have hball_z : z ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hz
  have hev : (fun x ↦ f (Ξ x ^ 2)) =ᶠ[𝓝 z] (fun x ↦ Real.exp (x ^ 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball_z] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact (hprop x hx).2.2.1
  have hpz := hprop z hz
  have hsq_Ξ : HasDerivAt (fun x ↦ Ξ x ^ 2) (2 * Ξ z * A (z ^ 2)) z := by
    convert hpz.1.pow 2 using 1; ring
  have hsq_x : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
    simpa [Nat.cast_ofNat, pow_one] using hasDerivAt_pow 2 z
  linarith [(((Real.hasDerivAt_exp (z ^ 2)).comp z hsq_x).congr_of_eventuallyEq hev).unique
    (hpz.2.2.2.1.hasDerivAt.comp z hsq_Ξ)]

private lemma exists_preimage_of_odd_deriv_pos {Ξ A : ℝ → ℝ} {δ δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_δ : δ₀ < δ) (hodd : ∀ z, Ξ (-z) = -Ξ z) (h0 : Ξ 0 = 0)
    (hprop : ∀ z, |z| < δ → HasDerivAt Ξ (A (z ^ 2)) z ∧ 0 < A (z ^ 2) ∧ (True : Prop)) :
    0 < Ξ δ₀ ∧ ∀ x, |x| ≤ Ξ δ₀ → ∃ z ∈ Icc (-δ₀) δ₀, Ξ z = x := by
  have hcont : ContinuousOn Ξ (Icc (-δ₀) δ₀) := fun z hz ↦
    (hprop z ((abs_le.mpr hz).trans_lt hδ₀_δ)).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn Ξ (Icc (-δ₀) δ₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-δ₀) δ₀) hcont fun z hz ↦ by
      have hlt := (abs_le.mpr (interior_subset hz)).trans_lt hδ₀_δ
      rw [(hprop z hlt).1.deriv]; exact (hprop z hlt).2.1
  have hpos : 0 < Ξ δ₀ := by
    rw [← h0]; exact hmono ⟨by linarith, hδ₀.le⟩ ⟨by linarith, le_rfl⟩ hδ₀
  refine ⟨hpos, fun x hx ↦ intermediate_value_Icc (by linarith) hcont ?_⟩
  exact ⟨by rw [hodd]; linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩

private lemma exists_geom_bound_of_analyticAt {A : ℝ → ℝ} (hA : AnalyticAt ℝ A 0)
    (hA0 : A 0 = 1) :
    ∃ (α : ℕ → ℝ) (r₁ C_A : ℝ),
      0 < r₁ ∧ 0 < C_A ∧ α 0 = 1 ∧ (∀ n, |α n| ≤ C_A * (r₁⁻¹) ^ n) ∧
      ∀ u, |u| ≤ r₁ → HasSum (fun n ↦ α n * u ^ n) (A u) := by
  obtain ⟨pA, hpA⟩ := hA
  let α : ℕ → ℝ := fun n ↦ pA.coeff n
  obtain ⟨r_ps, hr_ps, hps_ball⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp hpA)
  let r₁ : ℝ := r_ps / 2
  have hr₁ : 0 < r₁ := half_pos hr_ps
  have hA_sum : ∀ u, |u| ≤ r₁ → HasSum (fun n ↦ α n * u ^ n) (A u) := fun u hu ↦ by
    have hdu : dist u 0 < r_ps := by
      rw [Real.dist_eq, sub_zero]; exact hu.trans_lt (half_lt_self hr_ps)
    have hfn : (fun n ↦ u ^ n • pA.coeff n) = fun n ↦ α n * u ^ n :=
      funext fun n ↦ by simp [α, mul_comm]
    simpa only [zero_add, hfn] using hps_ball hdu
  have hsum_r₁ := hA_sum r₁ (abs_of_pos hr₁).le
  obtain ⟨C_b, hCb⟩ := Metric.isBounded_range_iff.mp
    (Metric.isBounded_range_of_tendsto _ hsum_r₁.summable.tendsto_atTop_zero)
  let C_A : ℝ := max (C_b + ‖α 0 * r₁ ^ 0‖) 1
  refine ⟨α, r₁, C_A, hr₁, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hA0 ▸ hpA.coeff_zero 1, fun n ↦ ?_, hA_sum⟩
  have hdist : ‖α n * r₁ ^ n - α 0 * r₁ ^ 0‖ ≤ C_b := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using hCb n 0
  have hn_le : ‖α n * r₁ ^ n‖ ≤ C_A := by
    linarith [norm_le_insert' (α n * r₁ ^ n) (α 0 * r₁ ^ 0),
      (le_max_left (C_b + ‖α 0 * r₁ ^ 0‖) 1 : C_b + ‖α 0 * r₁ ^ 0‖ ≤ C_A)]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr₁] at hn_le
  rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr₁ n)]

/-- **Elfimov's separable isochronicity (period `π`).** For every real-analytic function
`f : ℝ → ℝ` at `0` with `f 0 = 1` and `deriv f 0 = 1`, there exists a real-analytic function
`phi : ℝ → ℝ` at `0` with `phi 0 = 1` and `deriv phi 0 = 1` such that
`p ↦ phi (p.2 ^ 2) * f (p.1 ^ 2)` is locally isochronous with period `Real.pi`. -/
theorem exists_analyticAt_elfimov_isIsochronousWithPeriod_pi {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 1) :
    ∃ phi : ℝ → ℝ, AnalyticAt ℝ phi 0 ∧ phi 0 = 1 ∧ deriv phi 0 = 1 ∧
      IsIsochronousWithPeriod (fun p : ℝ × ℝ ↦ phi (p.2 ^ 2) * f (p.1 ^ 2)) Real.pi := by
  obtain ⟨Ξ, A, δ₁, hδ₁, hA, hA0, hΞ_odd, hΞ0, hΞ_prop⟩ :=
    exists_odd_coord_of_analyticAt hf hf0 hdf0
  obtain ⟨α, r₁, C_A, hr₁, hCA_pos, hα0, hα_geom, hA_sum⟩ :=
    exists_geom_bound_of_analyticAt hA hA0
  let tildeAlpha : ℕ → ℝ := fun n ↦
    α n * ((Nat.factorial (2 * n) : ℕ) : ℝ) / ((4 ^ n * Nat.factorial n : ℕ) : ℝ)
  have hta0 : tildeAlpha 0 = 1 := by simp [tildeAlpha, hα0]
  let R_A : ℝ := r₁⁻¹
  have hRA : 0 < R_A := inv_pos.mpr hr₁
  have hta_le : ∀ n ≥ 1, |tildeAlpha n| ≤ C_A * R_A ^ n * (Nat.factorial n : ℝ) := fun n _ ↦ by
    have hp1 : (0 : ℝ) ≤ ((Nat.factorial (2 * n) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hp2 : (0 : ℝ) < ((4 ^ n * Nat.factorial n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (Nat.factorial_pos n))
    rw [abs_div, abs_mul, abs_of_nonneg hp1, abs_of_pos hp2, div_le_iff₀ hp2]
    have hfac : ((Nat.factorial (2 * n) : ℕ) : ℝ) ≤
        ((4 ^ n * Nat.factorial n : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      exact_mod_cast two_mul_factorial_le_four_pow_mul_sq n
    exact (mul_le_mul (hα_geom n) hfac hp1 (by positivity)).trans_eq (by ring)
  let K : ℝ := 4 * max (2 * R_A * (1 + 2 * C_A)) 2
  have hK : 0 < K := by
    have : (2 : ℝ) ≤ max (2 * R_A * (1 + 2 * C_A)) 2 := le_max_right _ _
    positivity
  have hbeta_le : ∀ m, |beta tildeAlpha m| ≤ K ^ m := abs_beta_le hCA_pos.le hRA hta_le
  obtain ⟨phi, Ψ, B, δ₂, hδ₂, hphi, hphi0, hdphi0, hB_sum, hΨ_odd, hΨ0, hΨ_prop⟩ :=
    exists_phi_and_odd_coord_of_beta (beta_zero tildeAlpha) hK hbeta_le
  refine ⟨phi, hphi, hphi0, hdphi0, ?_⟩
  let ε_max : ℝ := min (min r₁ ((2 * R_A)⁻¹)) ((2 * K)⁻¹)
  have hε_max : 0 < ε_max :=
    lt_min (lt_min hr₁ (inv_pos.mpr (by positivity))) (inv_pos.mpr (by positivity))
  let ρ_max : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (Real.sqrt ε_max)
  have hρ_max : 0 < ρ_max :=
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (Real.sqrt_pos.mpr hε_max)
  let δ₀ : ℝ := ρ_max / 2
  have hδ₀ : 0 < δ₀ := half_pos hρ_max
  have hδ₀_δ₁ : δ₀ < δ₁ := by
    have hle : ρ_max ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [δ₀]; linarith
  have hδ₀_δ₂ : δ₀ < δ₂ := by
    have hle : ρ_max ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ₀]; linarith
  obtain ⟨hΞ_pos, hΞ_surj⟩ := exists_preimage_of_odd_deriv_pos hδ₀ hδ₀_δ₁ hΞ_odd hΞ0
    fun z hz ↦ ⟨(hΞ_prop z hz).1, (hΞ_prop z hz).2.1, trivial⟩
  obtain ⟨hΨ_pos, hΨ_surj⟩ := exists_preimage_of_odd_deriv_pos hδ₀ hδ₀_δ₂ hΨ_odd hΨ0
    fun w hw ↦ ⟨(hΨ_prop w hw).1, (hΨ_prop w hw).2.1, trivial⟩
  refine ⟨min (Ξ δ₀) (Ψ δ₀), lt_min hΞ_pos hΨ_pos, fun p hp ↦ ?_⟩
  have hp_norm : ‖p‖ < min (Ξ δ₀) (Ψ δ₀) := by simpa [Metric.mem_ball, dist_zero_right] using hp
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hΞ_surj p.1
    (((Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans hp_norm.le).trans (min_le_left _ _))
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hΨ_surj p.2
    (((Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hp_norm.le).trans (min_le_right _ _))
  by_cases hzw0 : z₀ = 0 ∧ w₀ = 0
  · have hp0 : p = (0, 0) := Prod.ext (by rw [← hz₀_eq, hzw0.1, hΞ0])
      (by rw [← hw₀_eq, hzw0.2, hΨ0])
    refine ⟨fun _ ↦ (0, 0), hp0.symm, fun t ↦ ?_, fun _ ↦ rfl⟩
    rw [hamiltonianVectorField_elfimov_apply' (by simpa using hf.differentiableAt)
      (by simpa using hphi.differentiableAt)]
    exact (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).congr_deriv (Prod.ext (by simp) (by simp))
  · let ε : ℝ := z₀ ^ 2 + w₀ ^ 2
    have hε_pos : 0 < ε := by
      by_contra! hle
      exact hzw0 ⟨by nlinarith [sq_nonneg z₀, sq_nonneg w₀],
        by nlinarith [sq_nonneg z₀, sq_nonneg w₀]⟩
    let ρ : ℝ := Real.sqrt ε
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hε_pos
    have hρ_sq : ρ ^ 2 = ε := Real.sq_sqrt hε_pos.le
    have hε_lt_ρmax : ε < ρ_max ^ 2 := by
      have hz_sq := pow_le_pow_left₀ (abs_nonneg z₀) (abs_le.mpr hz₀_mem) 2
      have hw_sq := pow_le_pow_left₀ (abs_nonneg w₀) (abs_le.mpr hw₀_mem) 2
      rw [sq_abs] at hz_sq hw_sq
      have hδ₀_sq : δ₀ ^ 2 = ρ_max ^ 2 / 4 := by dsimp only [δ₀]; ring
      dsimp only [ε]; linarith [sq_pos_of_pos hρ_max]
    have hρ_lt : ρ < ρ_max := (Real.sqrt_sq hρ_max.le) ▸ Real.sqrt_lt_sqrt hε_pos.le hε_lt_ρmax
    have hρ_δ₁ : ρ < δ₁ := hρ_lt.trans ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
    have hρ_δ₂ : ρ < δ₂ := hρ_lt.trans ((min_le_left _ _).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
    have hε_le : ε ≤ ε_max := by
      have := pow_le_pow_left₀ hρ_pos.le (hρ_lt.le.trans (min_le_right _ _)) 2
      rwa [hρ_sq, Real.sq_sqrt hε_max.le] at this
    let ζ : ℂ := ⟨z₀, -w₀⟩
    have hζ_norm : ‖ζ‖ = ρ := by rw [Complex.norm_def, Complex.normSq_mk]; simp [ρ, ε, sq]
    let θ₀ : ℝ := ζ.arg
    have hz₀_pol : ρ * Real.cos θ₀ = z₀ := by
      simpa [hζ_norm, θ₀, ζ] using Complex.norm_mul_cos_arg ζ
    have hw₀_pol : -(ρ * Real.sin θ₀) = w₀ := by
      have him := Complex.norm_mul_sin_arg ζ; simp only [hζ_norm, ζ] at him; linarith
    have hcos_lt : ∀ ϑ, |ρ * Real.cos ϑ| < δ₁ := fun ϑ ↦ by
      rw [abs_mul, abs_of_pos hρ_pos]
      exact (mul_le_of_le_one_right hρ_pos.le (Real.abs_cos_le_one ϑ)).trans_lt hρ_δ₁
    have hsin_lt : ∀ ϑ, |-(ρ * Real.sin ϑ)| < δ₂ := fun ϑ ↦ by
      rw [abs_neg, abs_mul, abs_of_pos hρ_pos]
      exact (mul_le_of_le_one_right hρ_pos.le (Real.abs_sin_le_one ϑ)).trans_lt hρ_δ₂
    let g : ℝ → ℝ := fun ϑ ↦
      (2 * Real.exp ε)⁻¹ * (A ((ρ * Real.cos ϑ) ^ 2) * B ((-(ρ * Real.sin ϑ)) ^ 2))
    have hg_cont : Continuous g := by
      refine continuous_const.mul ((continuous_iff_continuousAt.mpr fun ϑ ↦ ?_).mul
        (continuous_iff_continuousAt.mpr fun ϑ ↦ ?_))
      · exact ContinuousAt.comp (g := A) (f := fun x : ℝ ↦ (ρ * Real.cos x) ^ 2)
          (hΞ_prop _ (hcos_lt ϑ)).2.2.2.2.continuousAt
          ((by fun_prop : Continuous fun x : ℝ ↦ (ρ * Real.cos x) ^ 2).continuousAt)
      · exact ContinuousAt.comp (g := B) (f := fun x : ℝ ↦ (-(ρ * Real.sin x)) ^ 2)
          (hΨ_prop _ (hsin_lt ϑ)).2.2.2.2.continuousAt
          ((by fun_prop : Continuous fun x : ℝ ↦ (-(ρ * Real.sin x)) ^ 2).continuousAt)
    have hg_pos : ∀ ϑ, 0 < g ϑ := fun ϑ ↦ mul_pos (inv_pos.mpr (by positivity))
      (mul_pos (hΞ_prop _ (hcos_lt ϑ)).2.1 (hΨ_prop _ (hsin_lt ϑ)).2.1)
    have hg_per : ∀ ϑ, g (ϑ + Real.pi) = g ϑ := fun ϑ ↦ by
      simp only [g, Real.cos_add_pi, Real.sin_add_pi]; ring_nf
    have hg_symm : ∀ ϑ, g (Real.pi - ϑ) = g ϑ := fun ϑ ↦ by
      simp only [g, Real.cos_pi_sub, Real.sin_pi_sub]; ring_nf
    have hg_int : ∫ ϑ in (0 : ℝ)..(Real.pi / 2), g ϑ = Real.pi / 4 := by
      have hrew : g = fun ϑ ↦ (2 * Real.exp ε)⁻¹ *
          (A (ε * Real.cos ϑ ^ 2) * B (ε * Real.sin ϑ ^ 2)) := funext fun ϑ ↦ by
        simp only [g, mul_pow, neg_sq, hρ_sq]
      have hRAε : R_A * ε ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
          hRA.le).trans_eq (by field_simp [hRA.ne'])
      have hKε : K * ε ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hε_le.trans (min_le_right _ _)) hK.le).trans_eq
          (by field_simp [hK.ne'])
      have hinv : ∀ N, ∑ k ∈ Finset.range (N + 1),
          (α k * ((Nat.factorial (2 * k) : ℕ) : ℝ) / ((4 ^ k * Nat.factorial k : ℕ) : ℝ)) *
            (beta tildeAlpha (N - k) * ((Nat.factorial (2 * (N - k)) : ℕ) : ℝ) /
              ((4 ^ (N - k) * Nat.factorial (N - k) : ℕ) : ℝ)) = 1 := fun N ↦ by
        have hterm_eq : ∀ k ∈ Finset.range (N + 1),
            (α k * ((Nat.factorial (2 * k) : ℕ) : ℝ) / ((4 ^ k * Nat.factorial k : ℕ) : ℝ)) *
              (beta tildeAlpha (N - k) * ((Nat.factorial (2 * (N - k)) : ℕ) : ℝ) /
                ((4 ^ (N - k) * Nat.factorial (N - k) : ℕ) : ℝ)) =
            tildeAlpha k * tildeBeta tildeAlpha (N - k) := fun k _ ↦ by
          rw [beta_apply]
          have h1 : ((Nat.factorial (2 * (N - k)) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2 : ((4 ^ (N - k) * Nat.factorial (N - k) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero _))
          dsimp only [tildeAlpha]; field_simp
        rw [Finset.sum_congr rfl hterm_eq, sum_tildeAlpha_mul_tildeBeta hta0 N]
      rw [hrew, intervalIntegral.integral_const_mul, abel_integral_eq_pi_div_two_mul_exp
        hCA_pos.le hRA hK hε_pos.le hRAε hKε
        (fun u hu ↦ hA_sum u (hu.trans (hε_le.trans ((min_le_left _ _).trans (min_le_left _ _)))))
        (fun v hv ↦ hB_sum v (hv.trans (hε_le.trans (min_le_right _ _))))
        hα_geom hbeta_le hinv]
      have hexp_ne : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
      field_simp; ring
    obtain ⟨Θ, hΘ0, hΘ_per, hΘ_d⟩ :=
      exists_periodic_angle_solution hg_cont hg_pos hg_per hg_symm hg_int θ₀
    let z : ℝ → ℝ := fun t ↦ ρ * Real.cos (Θ t)
    let w : ℝ → ℝ := fun t ↦ -(ρ * Real.sin (Θ t))
    refine ⟨fun t ↦ (Ξ (z t), Ψ (w t)), Prod.ext (by dsimp only; rw [show z 0 = z₀ by
      rw [← hz₀_pol]; simp [z, hΘ0], hz₀_eq]) (by dsimp only; rw [show w 0 = w₀ by
        rw [← hw₀_pol]; simp [w, hΘ0], hw₀_eq]), fun t ↦ ?_, fun t ↦ ?_⟩
    · have hzt_lt : |z t| < δ₁ := hcos_lt (Θ t)
      have hwt_lt : |w t| < δ₂ := hsin_lt (Θ t)
      have hpz := hΞ_prop (z t) hzt_lt
      have hpw := hΨ_prop (w t) hwt_lt
      have hz_d : HasDerivAt z (w t * (g (Θ t))⁻¹) t :=
        (((Real.hasDerivAt_cos (Θ t)).comp t (hΘ_d t)).const_mul ρ).congr_deriv
          (by simp only [w]; ring)
      have hw_d : HasDerivAt w (-z t * (g (Θ t))⁻¹) t :=
        ((((Real.hasDerivAt_sin (Θ t)).comp t (hΘ_d t)).const_mul ρ).neg).congr_deriv
          (by simp only [z]; ring)
      rw [hamiltonianVectorField_elfimov_apply' hpz.2.2.2.1 hpw.2.2.2.1]
      refine ((hpz.1.comp t hz_d).hasFDerivAt.prodMk
        (hpw.1.comp t hw_d).hasFDerivAt).hasDerivAt.congr_deriv ?_
      have hzw_sq : z t ^ 2 + w t ^ 2 = ε := by
        simp only [z, w, neg_sq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, hρ_sq]
      have hexp_prod : Real.exp (w t ^ 2) * Real.exp (z t ^ 2) = Real.exp ε := by
        rw [← Real.exp_add, add_comm, hzw_sq]
      have hA_ne : A (z t ^ 2) ≠ 0 := hpz.2.1.ne'
      have hB_ne : B (w t ^ 2) ≠ 0 := hpw.2.1.ne'
      have hf_eq : 2 * Ξ (z t) * deriv f (Ξ (z t) ^ 2) =
          2 * z t * Real.exp (z t ^ 2) / A (z t ^ 2) :=
        eq_div_of_mul_eq hA_ne (exp_coord_deriv_ident hΞ_prop hzt_lt)
      have hphi_eq : 2 * Ψ (w t) * deriv phi (Ψ (w t) ^ 2) =
          2 * w t * Real.exp (w t ^ 2) / B (w t ^ 2) :=
        eq_div_of_mul_eq hB_ne (exp_coord_deriv_ident hΨ_prop hwt_lt)
      have hg_val : g (Θ t) = (2 * Real.exp ε)⁻¹ * (A (z t ^ 2) * B (w t ^ 2)) := rfl
      refine Prod.ext ?_ ?_
      · simp [hpz.2.2.1, hphi_eq, hg_val, div_mul_eq_mul_div, mul_assoc (2 * w t), hexp_prod]
        field_simp [hA_ne, hB_ne, (Real.exp_pos ε).ne']
      · simp [hpw.2.2.1, show 2 * Ξ (z t) * Real.exp (w t ^ 2) * deriv f (Ξ (z t) ^ 2) =
          (2 * Ξ (z t) * deriv f (Ξ (z t) ^ 2)) * Real.exp (w t ^ 2) by ring, hf_eq, hg_val,
          div_mul_eq_mul_div, mul_assoc (2 * z t), mul_comm (Real.exp (z t ^ 2)), hexp_prod]
        field_simp [hA_ne, hB_ne, (Real.exp_pos ε).ne']
    · simp only [z, w, hΘ_per t, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Elfimov's separable isochronicity (`π`-rescaled period `1`).** For every real-analytic
`f : ℝ → ℝ` at `0` with `f 0 = 1` and `deriv f 0 = 1`, there exists a real-analytic `phi : ℝ → ℝ`
at `0` with `phi 0 = 1` and `deriv phi 0 = 1` such that
`p ↦ Real.pi * (phi (p.2 ^ 2) * f (p.1 ^ 2))` is locally isochronous with period `1`. -/
theorem exists_analyticAt_elfimov_rescaled_isIsochronousWithPeriod_one {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 1) (hdf0 : deriv f 0 = 1) :
    ∃ phi : ℝ → ℝ, AnalyticAt ℝ phi 0 ∧ phi 0 = 1 ∧ deriv phi 0 = 1 ∧
      IsIsochronousWithPeriod
        (fun p : ℝ × ℝ ↦ Real.pi * (phi (p.2 ^ 2) * f (p.1 ^ 2))) 1 := by
  obtain ⟨phi, hphi, hphi0, hdphi0, hiso⟩ :=
    exists_analyticAt_elfimov_isIsochronousWithPeriod_pi hf hf0 hdf0
  refine ⟨phi, hphi, hphi0, hdphi0, ?_⟩
  simpa [div_self Real.pi_ne_zero] using hiso.const_mul Real.pi_ne_zero

end Papers.arxiv_2112_15063
