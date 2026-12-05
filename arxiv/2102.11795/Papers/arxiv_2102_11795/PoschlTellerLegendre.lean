module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.PoschlTellerSpecial
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Associated Legendre Hyperbolic Addition and Sum Identities for Pöschl–Teller

This module proves the holomorphic associated Legendre hyperbolic addition theorem and the
hyperbolic sum identity (`main.tex:1087`) required to verify the Schrödinger PDE for the
Pöschl–Teller Green's function in Section 5 (`EXAMP`, paragraph (IV)) of Aharonov, Behrndt,
Colombo, and Schlosser (`arXiv:2102.11795`):

* `poschlTellerQ_cosh_sum`: Holomorphic hyperbolic addition theorem for $Q_l^m(z)$ deduced from
  `SphericalHarmonic.legendre_sphericalCos` by analytic continuation on `poschlTellerDomain`.
* `poschlTellerQ_sinh_sum`: The associated Legendre hyperbolic sum identity (`main.tex:1087`)
  $$\sum_{m=1}^l \frac{m(l-m)!}{(l+m)!} Q_l^m(z) \sinh(m(z-x)) Q_l^m(x) =
    \frac{l(l+1)}{4}(\tanh z - \tanh x)$$
  for all $z, x \in \mathrm{poschlTellerDomain}$.
* `poschlTellerQ_boundary_sum`: The $x$-derivative boundary identity deduced from
  `poschlTellerQ_sinh_sum` and used directly in verifying the Pöschl–Teller Schrödinger PDE.

## Source correspondence

* Hyperbolic Legendre identity (`main.tex:1087`): `poschlTellerQ_sinh_sum` and
  `poschlTellerQ_boundary_sum`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter Set Topology
open scoped Polynomial

/-! ### Associated Legendre hyperbolic sum identity and boundary identities -/

private lemma derivative_legendre_eval_one (l : ℕ) :
    (Polynomial.derivative (Polynomial.legendre l)).eval 1 = ((l : ℝ) * (l + 1)) / 2 := by
  have hode := congr_arg (Polynomial.eval 1) (Polynomial.legendre_ode l)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.legendre_eval_one, one_pow, sub_self, zero_mul, zero_sub] at hode
  linarith

private lemma norm_cosh_sq_eq (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
    simp [Complex.cosh, Complex.exp_re, Real.cosh_eq]
    ring
  have him : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
    simp [Complex.cosh, Complex.exp_im, Real.sinh_eq]
    ring
  rw [hre, him]
  linear_combination
    (Real.cos z.im) ^ 2 * Real.cosh_sq_sub_sinh_sq z.re +
      (Real.sinh z.re) ^ 2 * Real.sin_sq_add_cos_sq z.im

private lemma isPreconnected_poschlTellerDomain : IsPreconnected poschlTellerDomain := by
  rw [isPreconnected_iff_preconnectedSpace]
  suffices hpc : PathConnectedSpace poschlTellerDomain from inferInstance
  refine PathConnectedSpace.mk ⟨⟨0, ofReal_mem_poschlTellerDomain 0⟩⟩ ?_
  rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
  have hre_ne_zero_mem : ∀ w : ℂ, w.re ≠ 0 → w ∈ poschlTellerDomain := by
    intro w hw h0
    have hnorm := norm_cosh_sq_eq w
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hsinh0 : Real.sinh w.re = 0 := by nlinarith [sq_nonneg (Real.cos w.im)]
    exact hw (Real.sinh_eq_zero.mp hsinh0)
  have hjoin1 : ∀ z : ℂ, (hz : z ∈ poschlTellerDomain) →
      Joined (⟨z, hz⟩ : poschlTellerDomain) ⟨1, ofReal_mem_poschlTellerDomain 1⟩ := by
    intro z hz
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_poschlTellerDomain z hz
    have hex_y : ∃ y' : ℝ, |y' - z.im| < r ∧ Real.cos y' ≠ 0 := by
      by_cases hcos : Real.cos z.im ≠ 0
      · exact ⟨z.im, by simp [hr_pos], hcos⟩
      · push Not at hcos
        let δ : ℝ := min (r / 2) 1
        have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
        have hδ_le : δ ≤ 1 := min_le_right _ _
        refine ⟨z.im + δ,
          by rw [add_sub_cancel_left, abs_of_pos hδ_pos]; linarith [min_le_left (r / 2) 1], ?_⟩
        rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_ne_zero]
        intro hmul
        rcases mul_eq_zero.mp hmul with hsin0 | hsinδ
        · have := Real.sin_sq_add_cos_sq z.im
          rw [hcos, hsin0] at this; norm_num at this
        · have hpos_sin : 0 < Real.sin δ :=
            Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.two_le_pi])
          exact hpos_sin.ne' hsinδ
    obtain ⟨y', hy'_dist, hy'_cos⟩ := hex_y
    let p₁ : ℂ := (z.re : ℂ) + Complex.I * (y' : ℂ)
    have hp₁_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • z + t • p₁ ∈ poschlTellerDomain := by
      intro t ht
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : ((1 - t) • z + t • p₁) - z = t • (p₁ - z) := by
        simp only [Complex.real_smul]
        push_cast
        ring
      have hp₁_sub : p₁ - z = Complex.I * ((y' - z.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [p₁]
      rw [hdiff, hp₁_sub, Complex.real_smul, norm_mul, Complex.norm_real, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc
        t * |y' - z.im| ≤ 1 * |y' - z.im| :=
          mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < r := by simpa using hy'_dist
    have hj_z_p₁ : Joined (⟨z, hz⟩ : poschlTellerDomain)
        ⟨p₁, by simpa using hp₁_mem 1 ⟨zero_le_one, le_rfl⟩⟩ := by
      refine ⟨{
        toFun := fun t => ⟨(1 - (t : ℝ)) • z + (t : ℝ) • p₁, hp₁_mem t.1 t.2⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := by ext; simp
        target' := by ext; simp }⟩
    let p₂ : ℂ := (1 : ℂ) + Complex.I * (y' : ℂ)
    have hp₂_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • p₁ + t • p₂ ∈ poschlTellerDomain := by
      intro t _ h0
      let w : ℂ := (1 - t) • p₁ + t • p₂
      have hw_im : w.im = y' := by
        dsimp only [w, p₁, p₂]
        simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
          one_im, zero_mul, mul_zero, one_mul, add_zero]
        ring
      have hnorm := norm_cosh_sq_eq w
      rw [h0, norm_zero, zero_pow two_ne_zero, hw_im] at hnorm
      have hcos0 : Real.cos y' = 0 := by nlinarith [sq_nonneg (Real.sinh w.re)]
      exact hy'_cos hcos0
    have hj_p₁_p₂ :
        Joined (⟨p₁, by simpa using hp₁_mem 1 ⟨zero_le_one, le_rfl⟩⟩ : poschlTellerDomain)
          ⟨p₂, by simpa using hp₂_mem 1 ⟨zero_le_one, le_rfl⟩⟩ := by
      refine ⟨{
        toFun := fun t => ⟨(1 - (t : ℝ)) • p₁ + (t : ℝ) • p₂, hp₂_mem t.1 t.2⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := by ext; simp
        target' := by ext; simp }⟩
    have hp₃_mem : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • p₂ + t • (1 : ℂ) ∈ poschlTellerDomain := by
      intro t _
      apply hre_ne_zero_mem
      dsimp only [p₂]
      simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        one_re, zero_mul, mul_zero, sub_zero, add_zero]
      linarith
    have hj_p₂_1 :
        Joined (⟨p₂, by simpa using hp₂_mem 1 ⟨zero_le_one, le_rfl⟩⟩ : poschlTellerDomain)
          ⟨1, ofReal_mem_poschlTellerDomain 1⟩ := by
      refine ⟨{
        toFun := fun t => ⟨(1 - (t : ℝ)) • p₂ + (t : ℝ) • (1 : ℂ), hp₃_mem t.1 t.2⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := by ext; simp
        target' := by ext; simp }⟩
    exact (hj_z_p₁.trans hj_p₁_p₂).trans hj_p₂_1
  exact (hjoin1 z₁ hz₁).trans (hjoin1 z₂ hz₂).symm

private lemma eq_zero_of_holomorphic_eq_zero_on_reals {f : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → f (x : ℂ) = 0) :
    EqOn f 0 U := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hW_open.inter hU_open) 0 ⟨h0W, h0⟩
    have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨hwW, hwU⟩ := hr_sub hmem
    exact ⟨((r / 2 : ℝ) : ℂ), hWV ⟨hwW, by simp [hr_pos.ne']⟩, hreal (r / 2) hwU⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hf.analyticOnNhd hU_open) (analyticOnNhd_const (v := (0 : ℂ))) hU_conn h0 hfreq

private lemma sum_Icc_neg_to_pos (l : ℕ) (F : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, F m =
      F 0 + ∑ k ∈ Finset.Icc 1 l, (F (k : ℤ) + F (-(k : ℤ))) := by
  induction l with
  | zero => simp
  | succ n ih =>
    have hIcc1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ)
          (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 :
        ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : -((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hm3 : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, hIcc2, Finset.sum_insert hm3]
    ring

/-- Holomorphic hyperbolic addition theorem for `poschlTellerQ`: for all
$z, x \in \mathrm{poschlTellerDomain}$ and all $w \in \mathbb{C}$,
$$P_l\!\left(\tanh z \tanh x + \frac{\cosh w}{\cosh z \cosh x}\right) =
  Q_l^0(z) Q_l^0(x) + 2 \sum_{m=1}^l \frac{(l-m)!}{(l+m)!} Q_l^m(z) Q_l^m(x) \cosh(m w).$$ -/
theorem poschlTellerQ_cosh_sum (l : ℕ) {z x : ℂ}
    (hz : z ∈ poschlTellerDomain) (hx : x ∈ poschlTellerDomain) (w : ℂ) :
    Polynomial.aeval (Complex.tanh z * Complex.tanh x +
        Complex.cosh w / (Complex.cosh z * Complex.cosh x)) (Polynomial.legendre l) =
      poschlTellerQ l 0 z * poschlTellerQ l 0 x +
        2 * ∑ m ∈ Finset.Icc 1 l,
          ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
            poschlTellerQ l m z * poschlTellerQ l m x * Complex.cosh ((m : ℂ) * w) := by
  have hreal_case : ∀ x₀ z₀ θ : ℝ,
      Polynomial.aeval (Complex.tanh (z₀ : ℂ) * Complex.tanh (x₀ : ℂ) +
          Complex.cosh (Complex.I * (θ : ℂ)) /
            (Complex.cosh (z₀ : ℂ) * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) =
        poschlTellerQ l 0 (z₀ : ℂ) * poschlTellerQ l 0 (x₀ : ℂ) +
          2 * ∑ m ∈ Finset.Icc 1 l,
            ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
              poschlTellerQ l m (z₀ : ℂ) * poschlTellerQ l m (x₀ : ℂ) *
                Complex.cosh ((m : ℂ) * (Complex.I * (θ : ℂ))) := by
    intro x₀ z₀ θ
    have htanh_le : ∀ r : ℝ, -1 ≤ Real.tanh r ∧ Real.tanh r ≤ 1 := by
      intro r
      have hsq : Real.tanh r ^ 2 < 1 := by
        have h1 : 1 - Real.tanh r ^ 2 = (Real.cosh r)⁻¹ ^ 2 := by
          rw [Real.tanh_eq_sinh_div_cosh]
          field_simp [(Real.cosh_pos r).ne']
          linarith [Real.cosh_sq_sub_sinh_sq r]
        have hpos : 0 < (Real.cosh r)⁻¹ ^ 2 := by positivity
        linarith
      exact ⟨by nlinarith, by nlinarith⟩
    let φ : ℝ := Real.arccos (Real.tanh z₀)
    let φ' : ℝ := Real.arccos (Real.tanh x₀)
    have hφ_mem : φ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hφ'_mem : φ' ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos_φ : Real.cos φ = Real.tanh z₀ :=
      Real.cos_arccos (htanh_le z₀).1 (htanh_le z₀).2
    have hcos_φ' : Real.cos φ' = Real.tanh x₀ :=
      Real.cos_arccos (htanh_le x₀).1 (htanh_le x₀).2
    have hsin_φ : Real.sin φ = (Real.cosh z₀)⁻¹ := by
      rw [Real.sin_arccos]
      have h1 : 1 - Real.tanh z₀ ^ 2 = (Real.cosh z₀)⁻¹ ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos z₀).ne']
        linarith [Real.cosh_sq_sub_sinh_sq z₀]
      rw [h1, Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos z₀).le)]
    have hsin_φ' : Real.sin φ' = (Real.cosh x₀)⁻¹ := by
      rw [Real.sin_arccos]
      have h1 : 1 - Real.tanh x₀ ^ 2 = (Real.cosh x₀)⁻¹ ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos x₀).ne']
        linarith [Real.cosh_sq_sub_sinh_sq x₀]
      rw [h1, Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos x₀).le)]
    have hadd := SphericalHarmonic.legendre_sphericalCos l θ 0 hφ_mem hφ'_mem
    have hscos : SphericalHarmonic.sphericalCos θ φ 0 φ' =
        Real.tanh z₀ * Real.tanh x₀ + Real.cos θ / (Real.cosh z₀ * Real.cosh x₀) := by
      rw [SphericalHarmonic.sphericalCos_def, sub_zero, hcos_φ, hcos_φ', hsin_φ, hsin_φ']
      ring
    have hlhs : Polynomial.aeval (Complex.tanh (z₀ : ℂ) * Complex.tanh (x₀ : ℂ) +
          Complex.cosh (Complex.I * (θ : ℂ)) /
            (Complex.cosh (z₀ : ℂ) * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) =
        (((Polynomial.legendre l).eval (SphericalHarmonic.sphericalCos θ φ 0 φ') : ℝ) : ℂ) := by
      rw [hscos, ← Complex.ofReal_tanh, ← Complex.ofReal_tanh, ← Complex.ofReal_cosh,
        ← Complex.ofReal_cosh, mul_comm Complex.I (θ : ℂ), Complex.cosh_mul_I,
        ← Complex.ofReal_cos]
      have haeval := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ)
        (Real.tanh z₀ * Real.tanh x₀ + Real.cos θ / (Real.cosh z₀ * Real.cosh x₀))
        (Polynomial.legendre l)
      simp only [Complex.coe_algebraMap] at haeval
      rw [← haeval]
      congr 1
      push_cast; ring
    rw [hlhs, hadd, sum_Icc_neg_to_pos]
    have hterm0 : ((4 * Real.pi / (2 * (l : ℝ) + 1) : ℝ) : ℂ) *
        (SphericalHarmonic.sphericalHarmonic l 0 θ φ *
          star (SphericalHarmonic.sphericalHarmonic l 0 0 φ')) =
        poschlTellerQ l 0 (z₀ : ℂ) * poschlTellerQ l 0 (x₀ : ℂ) := by
      rw [SphericalHarmonic.sphericalHarmonic_zero_right,
        SphericalHarmonic.sphericalHarmonic_zero_right,
        hcos_φ, hcos_φ', poschlTellerQ_ofReal, poschlTellerQ_ofReal, Nat.cast_zero,
        Real.assocLegendre_zero_right, Real.assocLegendre_zero_right,
        Complex.star_def, Complex.conj_ofReal]
      have hsq : Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
          Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) =
          (2 * (l : ℝ) + 1) / (4 * Real.pi) :=
        Real.mul_self_sqrt (by positivity)
      have h2l : (2 * (l : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      have hreal_eq : (4 * Real.pi / (2 * (l : ℝ) + 1)) *
          ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
              (Polynomial.legendre l).eval (Real.tanh z₀)) *
            (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
              (Polynomial.legendre l).eval (Real.tanh x₀))) =
          (Polynomial.legendre l).eval (Real.tanh z₀) *
            (Polynomial.legendre l).eval (Real.tanh x₀) := by
        calc
          (4 * Real.pi / (2 * (l : ℝ) + 1)) *
              ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
                  (Polynomial.legendre l).eval (Real.tanh z₀)) *
                (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
                  (Polynomial.legendre l).eval (Real.tanh x₀)))
            = (4 * Real.pi / (2 * (l : ℝ) + 1)) *
                (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
                  Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi))) *
                ((Polynomial.legendre l).eval (Real.tanh z₀) *
                  (Polynomial.legendre l).eval (Real.tanh x₀)) := by ring
          _ = (Polynomial.legendre l).eval (Real.tanh z₀) *
                (Polynomial.legendre l).eval (Real.tanh x₀) := by
              rw [hsq]; field_simp [h2l, h4pi]
      exact_mod_cast hreal_eq
    rw [mul_add, hterm0]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ l := (Finset.mem_Icc.mp hk).2
    have hk_abs : |(k : ℤ)| ≤ (l : ℤ) := by rw [abs_le]; omega
    have hnf_sq : SphericalHarmonic.normFactor l (k : ℤ) ^ 2 =
        (2 * (l : ℝ) + 1) * ((l - k).factorial : ℝ) / (4 * Real.pi * ((l + k).factorial : ℝ)) := by
      rw [SphericalHarmonic.normFactor_of_abs_le hk_abs,
        show ((l : ℤ) - (k : ℤ)).toNat = l - k by omega,
        show ((l : ℤ) + (k : ℤ)).toNat = l + k by omega]
      exact Real.sq_sqrt (by positivity)
    have hneg_prod : SphericalHarmonic.normFactor l (-(k : ℤ)) *
        Real.assocLegendre l (-(k : ℤ)) (Real.tanh z₀) *
        (SphericalHarmonic.normFactor l (-(k : ℤ)) *
          Real.assocLegendre l (-(k : ℤ)) (Real.tanh x₀)) =
        SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) := by
      rw [Real.assocLegendre_neg_order l k (Real.tanh z₀),
        Real.assocLegendre_neg_order l k (Real.tanh x₀)]
      have hnf_neg := SphericalHarmonic.normFactor_neg_mul_factorial_ratio hk_le
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      let ratio : ℝ := ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)
      calc
        SphericalHarmonic.normFactor l (-(k : ℤ)) *
            ((-1 : ℝ) ^ k * ratio * Real.assocLegendre l (k : ℤ) (Real.tanh z₀)) *
            (SphericalHarmonic.normFactor l (-(k : ℤ)) *
              ((-1 : ℝ) ^ k * ratio * Real.assocLegendre l (k : ℤ) (Real.tanh x₀)))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (SphericalHarmonic.normFactor l (-(k : ℤ)) * ratio) *
              (SphericalHarmonic.normFactor l (-(k : ℤ)) * ratio) *
              Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
              Real.assocLegendre l (k : ℤ) (Real.tanh x₀) := by ring
        _ = SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
              Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
              Real.assocLegendre l (k : ℤ) (Real.tanh x₀) := by
            rw [hsign, hnf_neg]; ring
    rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
      SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
      hcos_φ, hcos_φ', poschlTellerQ_ofReal, poschlTellerQ_ofReal]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.star_def, Complex.conj_ofReal, Int.cast_natCast, Int.cast_neg]
    have h2l : (2 * (l : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hfac_ne : (((l + k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcoeff : (4 * Real.pi / (2 * (l : ℝ) + 1)) *
        SphericalHarmonic.normFactor l (k : ℤ) ^ 2 =
        ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ) := by
      rw [hnf_sq]
      field_simp [h2l, h4pi, hfac_ne]
    have hcosh_theta : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
        Complex.exp (Complex.I * -(k : ℂ) * (θ : ℂ)) =
        2 * Complex.cosh ((k : ℂ) * (Complex.I * (θ : ℂ))) := by
      rw [Complex.cosh]
      have h1 : Complex.I * (k : ℂ) * (θ : ℂ) = (k : ℂ) * (Complex.I * (θ : ℂ)) := by ring
      have h2 : Complex.I * -(k : ℂ) * (θ : ℂ) = -((k : ℂ) * (Complex.I * (θ : ℂ))) := by ring
      rw [h1, h2]
      ring
    have hc1 : (((SphericalHarmonic.normFactor l (k : ℤ) *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) : ℝ) : ℂ)) *
        (((SphericalHarmonic.normFactor l (k : ℤ) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) =
        (((SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) := by
      push_cast; ring
    have hc2 : (((SphericalHarmonic.normFactor l (-(k : ℤ)) *
          Real.assocLegendre l (-(k : ℤ)) (Real.tanh z₀) : ℝ) : ℂ)) *
        (((SphericalHarmonic.normFactor l (-(k : ℤ)) *
          Real.assocLegendre l (-(k : ℤ)) (Real.tanh x₀) : ℝ) : ℂ)) =
        (((SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, hneg_prod]
    have hexp_pull1 : (((SphericalHarmonic.normFactor l (k : ℤ) *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
        (((SphericalHarmonic.normFactor l (k : ℤ) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) =
        (((SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      linear_combination Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * hc1
    have hexp_pull2 : (((SphericalHarmonic.normFactor l (-(k : ℤ)) *
          Real.assocLegendre l (-(k : ℤ)) (Real.tanh z₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * -(k : ℂ) * (θ : ℂ))) *
        (((SphericalHarmonic.normFactor l (-(k : ℤ)) *
          Real.assocLegendre l (-(k : ℤ)) (Real.tanh x₀) : ℝ) : ℂ)) =
        (((SphericalHarmonic.normFactor l (k : ℤ) ^ 2 *
          Real.assocLegendre l (k : ℤ) (Real.tanh z₀) *
          Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * -(k : ℂ) * (θ : ℂ)) := by
      linear_combination Complex.exp (Complex.I * -(k : ℂ) * (θ : ℂ)) * hc2
    rw [hexp_pull1, hexp_pull2, ← mul_add, hcosh_theta]
    have hcoeffC := congr_arg (algebraMap ℝ ℂ) hcoeff
    simp only [Complex.coe_algebraMap, Complex.ofReal_mul] at hcoeffC
    push_cast at hcoeffC ⊢
    linear_combination
      2 * (Real.assocLegendre l (k : ℤ) (Real.tanh z₀) : ℂ) *
        (Real.assocLegendre l (k : ℤ) (Real.tanh x₀) : ℂ) *
        Complex.cosh ((k : ℂ) * (Complex.I * (θ : ℂ))) * hcoeffC
  -- Step 1: Extend from w = I * θ to all w ∈ ℂ for real x₀, z₀ by analytic continuation on ℂ!
  have hw_ext : ∀ x₀ z₀ : ℝ, ∀ w' : ℂ,
      Polynomial.aeval (Complex.tanh (z₀ : ℂ) * Complex.tanh (x₀ : ℂ) +
          Complex.cosh w' /
            (Complex.cosh (z₀ : ℂ) * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) -
        (poschlTellerQ l 0 (z₀ : ℂ) * poschlTellerQ l 0 (x₀ : ℂ) +
          2 * ∑ m ∈ Finset.Icc 1 l,
            ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
              poschlTellerQ l m (z₀ : ℂ) * poschlTellerQ l m (x₀ : ℂ) *
                Complex.cosh ((m : ℂ) * w')) = 0 := by
    intro x₀ z₀ w'
    let D_w : ℂ → ℂ := fun ζ =>
      Polynomial.aeval (Complex.tanh (z₀ : ℂ) * Complex.tanh (x₀ : ℂ) +
          Complex.cosh (Complex.I * ζ) /
            (Complex.cosh (z₀ : ℂ) * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) -
        (poschlTellerQ l 0 (z₀ : ℂ) * poschlTellerQ l 0 (x₀ : ℂ) +
          2 * ∑ m ∈ Finset.Icc 1 l,
            ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
              poschlTellerQ l m (z₀ : ℂ) * poschlTellerQ l m (x₀ : ℂ) *
                Complex.cosh ((m : ℂ) * (Complex.I * ζ)))
    have hD_diff : Differentiable ℂ D_w := by
      intro ζ
      have hp' : Differentiable ℂ (fun u : ℂ => Polynomial.aeval u (Polynomial.legendre l)) := by
        intro u
        rw [show (fun ξ : ℂ => Polynomial.aeval ξ (Polynomial.legendre l)) =
            fun ξ : ℂ => ((Polynomial.legendre l).map (algebraMap ℝ ℂ)).eval ξ by
          ext ξ; rw [Polynomial.aeval_def, Polynomial.eval_map]]
        exact Polynomial.differentiable _ u
      have hcosh_I : Differentiable ℂ (fun ξ : ℂ => Complex.cosh (Complex.I * ξ)) :=
        Complex.differentiable_cosh.comp (differentiable_id.const_mul _)
      have harg : DifferentiableAt ℂ
          (fun ξ : ℂ => Complex.tanh (z₀ : ℂ) * Complex.tanh (x₀ : ℂ) +
            Complex.cosh (Complex.I * ξ) /
              (Complex.cosh (z₀ : ℂ) * Complex.cosh (x₀ : ℂ))) ζ :=
        (differentiableAt_const _).add ((hcosh_I ζ).div_const _)
      refine ((hp' _).comp ζ harg).sub ?_
      refine DifferentiableAt.add (differentiableAt_const _) (DifferentiableAt.const_mul ?_ _)
      refine DifferentiableAt.fun_sum fun m _ => DifferentiableAt.const_mul ?_ _
      exact (Complex.differentiable_cosh.comp
        ((differentiable_id.const_mul _).const_mul _)).differentiableAt
    have h0 := eq_zero_of_holomorphic_eq_zero_on_reals isOpen_univ isPreconnected_univ
      (mem_univ 0) hD_diff.differentiableOn
      (fun θ _ => sub_eq_zero.mpr (hreal_case x₀ z₀ θ))
      (mem_univ (-Complex.I * w'))
    have hIw : Complex.I * (-Complex.I * w') = w' := by
      calc
        Complex.I * (-Complex.I * w') = -(Complex.I ^ 2) * w' := by ring
        _ = w' := by rw [Complex.I_sq]; ring
    dsimp only [D_w] at h0
    rwa [hIw] at h0
  -- Step 2: Extend in z ∈ poschlTellerDomain for real x₀ and arbitrary w ∈ ℂ:
  have hdiff_aeval : Differentiable ℂ
      (fun u : ℂ => Polynomial.aeval u (Polynomial.legendre l)) := by
    intro u
    rw [show (fun ξ : ℂ => Polynomial.aeval ξ (Polynomial.legendre l)) =
        fun ξ : ℂ => ((Polynomial.legendre l).map (algebraMap ℝ ℂ)).eval ξ by
      ext ξ; rw [Polynomial.aeval_def, Polynomial.eval_map]]
    exact Polynomial.differentiable _ u
  have hdiff_tanh : DifferentiableOn ℂ Complex.tanh poschlTellerDomain := by
    intro ζ hζ
    have heq : Complex.tanh = fun ξ : ℂ => Complex.sinh ξ / Complex.cosh ξ :=
      funext Complex.tanh_eq_sinh_div_cosh
    rw [heq]
    exact ((Complex.differentiable_sinh ζ).div
      (Complex.differentiable_cosh ζ) hζ).differentiableWithinAt
  have hz_ext : ∀ x₀ : ℝ, ∀ z' ∈ poschlTellerDomain,
      Polynomial.aeval (Complex.tanh z' * Complex.tanh (x₀ : ℂ) +
          Complex.cosh w /
            (Complex.cosh z' * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) -
        (poschlTellerQ l 0 z' * poschlTellerQ l 0 (x₀ : ℂ) +
          2 * ∑ m ∈ Finset.Icc 1 l,
            ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
              poschlTellerQ l m z' * poschlTellerQ l m (x₀ : ℂ) *
                Complex.cosh ((m : ℂ) * w)) = 0 := by
    intro x₀ z' hz'
    let D_z : ℂ → ℂ := fun ζ =>
      Polynomial.aeval (Complex.tanh ζ * Complex.tanh (x₀ : ℂ) +
          Complex.cosh w /
            (Complex.cosh ζ * Complex.cosh (x₀ : ℂ))) (Polynomial.legendre l) -
        (poschlTellerQ l 0 ζ * poschlTellerQ l 0 (x₀ : ℂ) +
          2 * ∑ m ∈ Finset.Icc 1 l,
            ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
              poschlTellerQ l m ζ * poschlTellerQ l m (x₀ : ℂ) *
                Complex.cosh ((m : ℂ) * w))
    have hDz_diff : DifferentiableOn ℂ D_z poschlTellerDomain := by
      have hx₀_ne : Complex.cosh (x₀ : ℂ) ≠ 0 := ofReal_mem_poschlTellerDomain x₀
      have harg : DifferentiableOn ℂ
          (fun ζ => Complex.tanh ζ * Complex.tanh (x₀ : ℂ) +
            Complex.cosh w / (Complex.cosh ζ * Complex.cosh (x₀ : ℂ)))
          poschlTellerDomain := by
        refine (hdiff_tanh.mul_const _).add ?_
        exact (differentiableOn_const _).div
          ((Complex.differentiable_cosh.differentiableOn).mul_const _)
          (fun ζ hζ => mul_ne_zero hζ hx₀_ne)
      refine (hdiff_aeval.comp_differentiableOn harg).sub ?_
      refine ((differentiableOn_poschlTellerQ l 0).mul_const _).add ?_
      refine DifferentiableOn.const_mul ?_ _
      intro ζ hζ
      exact DifferentiableWithinAt.fun_sum fun m _ =>
        ((((differentiableOn_poschlTellerQ l m ζ hζ).const_mul _).mul_const _).mul_const _)
    exact eq_zero_of_holomorphic_eq_zero_on_reals isOpen_poschlTellerDomain
      isPreconnected_poschlTellerDomain (ofReal_mem_poschlTellerDomain 0) hDz_diff
      (fun z₀ _ => hw_ext x₀ z₀ w) hz'
  -- Step 3: Extend in x ∈ poschlTellerDomain for fixed z ∈ poschlTellerDomain and w ∈ ℂ:
  let D_x : ℂ → ℂ := fun ξ =>
    Polynomial.aeval (Complex.tanh z * Complex.tanh ξ +
        Complex.cosh w /
          (Complex.cosh z * Complex.cosh ξ)) (Polynomial.legendre l) -
      (poschlTellerQ l 0 z * poschlTellerQ l 0 ξ +
        2 * ∑ m ∈ Finset.Icc 1 l,
          ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
            poschlTellerQ l m z * poschlTellerQ l m ξ *
              Complex.cosh ((m : ℂ) * w))
  have hDx_diff : DifferentiableOn ℂ D_x poschlTellerDomain := by
    have harg : DifferentiableOn ℂ
        (fun ξ => Complex.tanh z * Complex.tanh ξ +
          Complex.cosh w / (Complex.cosh z * Complex.cosh ξ))
        poschlTellerDomain := by
      refine (hdiff_tanh.const_mul _).add ?_
      exact (differentiableOn_const _).div
        ((Complex.differentiable_cosh.differentiableOn).const_mul _)
        (fun ξ hξ => mul_ne_zero hz hξ)
    refine (hdiff_aeval.comp_differentiableOn harg).sub ?_
    refine ((differentiableOn_poschlTellerQ l 0).const_mul _).add ?_
    refine DifferentiableOn.const_mul ?_ _
    intro ξ hξ
    exact DifferentiableWithinAt.fun_sum fun m _ =>
      (((differentiableOn_poschlTellerQ l m ξ hξ).const_mul _).mul_const _)
  exact sub_eq_zero.mp (eq_zero_of_holomorphic_eq_zero_on_reals isOpen_poschlTellerDomain
    isPreconnected_poschlTellerDomain (ofReal_mem_poschlTellerDomain 0) hDx_diff
    (fun x₀ _ => hz_ext x₀ z hz) hx)

/-- Associated Legendre hyperbolic sum identity (`main.tex:1087`):
$$\sum_{m=1}^l \frac{m(l-m)!}{(l+m)!} Q_l^m(z) \sinh(m(z - x)) Q_l^m(x) =
  \frac{l(l+1)}{4}\big(\tanh(z) - \tanh(x)\big)$$
for all $z, x \in \mathrm{poschlTellerDomain}$. -/
theorem poschlTellerQ_sinh_sum (l : ℕ) {z x : ℂ}
    (hz : z ∈ poschlTellerDomain) (hx : x ∈ poschlTellerDomain) :
    ∑ m ∈ Finset.Icc 1 l,
        (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) *
          poschlTellerQ l m z * Complex.sinh ((m : ℂ) * (z - x)) * poschlTellerQ l m x =
      ((l : ℂ) * (l + 1) / 4) * (Complex.tanh z - Complex.tanh x) := by
  let L : ℂ → ℂ := fun w =>
    Polynomial.aeval (Complex.tanh z * Complex.tanh x +
      Complex.cosh w / (Complex.cosh z * Complex.cosh x)) (Polynomial.legendre l)
  let R : ℂ → ℂ := fun w =>
    poschlTellerQ l 0 z * poschlTellerQ l 0 x +
      2 * ∑ m ∈ Finset.Icc 1 l,
        ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
          poschlTellerQ l m z * poschlTellerQ l m x * Complex.cosh ((m : ℂ) * w)
  have hLR : L = R := funext (poschlTellerQ_cosh_sum l hz hx)
  let w₀ : ℂ := z - x
  have hcosh_z : Complex.cosh z ≠ 0 := hz
  have hcosh_x : Complex.cosh x ≠ 0 := hx
  have harg_w₀ : Complex.tanh z * Complex.tanh x +
      Complex.cosh w₀ / (Complex.cosh z * Complex.cosh x) = 1 := by
    dsimp only [w₀]
    rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh,
      sub_eq_add_neg, Complex.cosh_add, Complex.cosh_neg, Complex.sinh_neg]
    field_simp [hcosh_z, hcosh_x]
    ring
  have hd_aeval : ∀ u : ℂ, HasDerivAt
      (fun ξ : ℂ => Polynomial.aeval ξ (Polynomial.legendre l))
      (Polynomial.aeval u (Polynomial.derivative (Polynomial.legendre l))) u := by
    intro u
    rw [show (fun ξ : ℂ => Polynomial.aeval ξ (Polynomial.legendre l)) =
        fun ξ : ℂ => ((Polynomial.legendre l).map (algebraMap ℝ ℂ)).eval ξ by
      ext ξ; rw [Polynomial.aeval_def, Polynomial.eval_map],
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    exact Polynomial.hasDerivAt _ u
  have hd_L : HasDerivAt L
      (((l : ℂ) * (l + 1) / 2) * (Complex.tanh z - Complex.tanh x)) w₀ := by
    have hinner : HasDerivAt
        (fun w : ℂ => Complex.tanh z * Complex.tanh x +
          Complex.cosh w / (Complex.cosh z * Complex.cosh x))
        (Complex.sinh w₀ / (Complex.cosh z * Complex.cosh x)) w₀ := by
      simpa using ((Complex.hasDerivAt_cosh w₀).div_const
        (Complex.cosh z * Complex.cosh x)).const_add (Complex.tanh z * Complex.tanh x)
    refine ((hd_aeval _).comp w₀ hinner).congr_deriv ?_
    rw [harg_w₀]
    have hp1 : Polynomial.aeval (1 : ℂ) (Polynomial.derivative (Polynomial.legendre l)) =
        ((l : ℂ) * (l + 1)) / 2 := by
      have haeval := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : ℝ)
        (Polynomial.derivative (Polynomial.legendre l))
      simp only [Complex.coe_algebraMap, ofReal_one] at haeval
      rw [haeval, derivative_legendre_eval_one]
      push_cast; ring
    have hsinh_sub : Complex.sinh w₀ / (Complex.cosh z * Complex.cosh x) =
        Complex.tanh z - Complex.tanh x := by
      dsimp only [w₀]
      rw [sub_eq_add_neg, Complex.sinh_add, Complex.cosh_neg, Complex.sinh_neg,
        Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_z, hcosh_x]
      ring
    rw [hp1, hsinh_sub]
  have hd_R : HasDerivAt R
      (2 * ∑ m ∈ Finset.Icc 1 l,
        (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) *
          poschlTellerQ l m z * Complex.sinh ((m : ℂ) * w₀) * poschlTellerQ l m x) w₀ := by
    have hsum_d : HasDerivAt
        (fun w : ℂ => ∑ m ∈ Finset.Icc 1 l,
          ((((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) : ℝ) : ℂ) *
            poschlTellerQ l m z * poschlTellerQ l m x * Complex.cosh ((m : ℂ) * w))
        (∑ m ∈ Finset.Icc 1 l,
          (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) *
            poschlTellerQ l m z * Complex.sinh ((m : ℂ) * w₀) * poschlTellerQ l m x) w₀ := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hc : HasDerivAt (fun w : ℂ => Complex.cosh ((m : ℂ) * w))
          (Complex.sinh ((m : ℂ) * w₀) * (m : ℂ)) w₀ := by
        have hlin : HasDerivAt (fun w : ℂ => (m : ℂ) * w) (m : ℂ) w₀ := by
          simpa using (hasDerivAt_id w₀).const_mul (m : ℂ)
        exact (Complex.hasDerivAt_cosh ((m : ℂ) * w₀)).comp w₀ hlin
      refine (hc.const_mul _).congr_deriv ?_
      have hfac_ne : (((l + m).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hfac_ne]
    simpa [R] using (hsum_d.const_mul 2).const_add (poschlTellerQ l 0 z * poschlTellerQ l 0 x)
  rw [hLR] at hd_L
  have heq := hd_R.unique hd_L
  dsimp only [w₀] at heq
  linear_combination (1 / 2 : ℂ) * heq

/-- $x$-derivative boundary identity for `poschlTellerQ` used in verifying the Pöschl–Teller
Schrödinger PDE:
$$\sum_{m=1}^l \frac{m(l-m)!}{(l+m)!} Q_l^m(z)
  \Big((Q_l^m)'(x) \sinh(m(z-x)) - m Q_l^m(x) \cosh(m(z-x))\Big) =
  -\frac{l(l+1)}{4\cosh^2(x)}.$$ -/
theorem poschlTellerQ_boundary_sum (l : ℕ) {z : ℂ} (hz : z ∈ poschlTellerDomain) (x : ℝ) :
    ∑ m ∈ Finset.Icc 1 l,
        (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) * poschlTellerQ l m z *
          (deriv (fun y : ℝ => poschlTellerQ l m (y : ℂ)) x *
              Complex.sinh ((m : ℂ) * (z - (x : ℂ))) -
            (m : ℂ) * poschlTellerQ l m (x : ℂ) *
              Complex.cosh ((m : ℂ) * (z - (x : ℂ)))) =
      -((l : ℂ) * (l + 1)) / (4 * Complex.cosh (x : ℂ) ^ 2) := by
  let H : ℝ → ℂ := fun y =>
    ∑ m ∈ Finset.Icc 1 l,
      (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) *
        poschlTellerQ l m z * Complex.sinh ((m : ℂ) * (z - (y : ℂ))) * poschlTellerQ l m (y : ℂ)
  have hH_eq : H = fun y : ℝ =>
      ((l : ℂ) * (l + 1) / 4) * (Complex.tanh z - Complex.tanh (y : ℂ)) :=
    funext fun y => poschlTellerQ_sinh_sum l hz (ofReal_mem_poschlTellerDomain y)
  have hd_lhs : HasDerivAt H
      (∑ m ∈ Finset.Icc 1 l,
        (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) * poschlTellerQ l m z *
          (deriv (fun y : ℝ => poschlTellerQ l m (y : ℂ)) x *
              Complex.sinh ((m : ℂ) * (z - (x : ℂ))) -
            (m : ℂ) * poschlTellerQ l m (x : ℂ) *
              Complex.cosh ((m : ℂ) * (z - (x : ℂ))))) x := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have hd_q0 := (hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain x)).comp_ofReal
    have hd_q : HasDerivAt (fun y : ℝ => poschlTellerQ l m (y : ℂ))
        (deriv (fun y : ℝ => poschlTellerQ l m (y : ℂ)) x) x := by
      rwa [hd_q0.deriv]
    have hd_sh : HasDerivAt (fun y : ℝ => Complex.sinh ((m : ℂ) * (z - (y : ℂ))))
        (-(m : ℂ) * Complex.cosh ((m : ℂ) * (z - (x : ℂ)))) x := by
      have hlin : HasDerivAt (fun y : ℝ => (m : ℂ) * (z - (y : ℂ))) (-(m : ℂ)) x := by
        have h1 : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1 : ℂ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
        exact (h1.const_mul (m : ℂ)).congr_deriv (by ring)
      have hcomp := (Complex.hasDerivAt_sinh ((m : ℂ) * (z - (x : ℂ)))).comp x hlin
      exact hcomp.congr_deriv (by ring)
    have hprod := (hd_sh.fun_mul hd_q).const_mul
      ((((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) * poschlTellerQ l m z)
    have hfn_eq : (fun y : ℝ =>
        (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) * poschlTellerQ l m z *
          (Complex.sinh ((m : ℂ) * (z - (y : ℂ))) * poschlTellerQ l m (y : ℂ))) =
        fun y : ℝ =>
          (((m * (l - m).factorial : ℕ) : ℂ) / (((l + m).factorial : ℕ) : ℂ)) *
            poschlTellerQ l m z * Complex.sinh ((m : ℂ) * (z - (y : ℂ))) *
            poschlTellerQ l m (y : ℂ) := by
      ext y; ring
    rw [hfn_eq] at hprod
    exact hprod.congr_deriv (by ring)
  have hd_rhs : HasDerivAt H (-((l : ℂ) * (l + 1)) / (4 * Complex.cosh (x : ℂ) ^ 2)) x := by
    rw [hH_eq]
    have hcosh_ne : Complex.cosh (x : ℂ) ≠ 0 := ofReal_mem_poschlTellerDomain x
    have htanh_d : HasDerivAt Complex.tanh (1 / Complex.cosh (x : ℂ) ^ 2) (x : ℂ) := by
      have heq : Complex.tanh = fun w : ℂ => Complex.sinh w / Complex.cosh w :=
        funext Complex.tanh_eq_sinh_div_cosh
      rw [heq]
      refine ((Complex.hasDerivAt_sinh (x : ℂ)).div (Complex.hasDerivAt_cosh (x : ℂ))
        hcosh_ne).congr_deriv ?_
      field_simp [hcosh_ne]
      linear_combination Complex.cosh_sq_sub_sinh_sq (x : ℂ)
    have htanh_real : HasDerivAt (fun y : ℝ => Complex.tanh (y : ℂ))
        (1 / Complex.cosh (x : ℂ) ^ 2) x := htanh_d.comp_ofReal
    refine ((htanh_real.const_sub (Complex.tanh z)).const_mul
      ((l : ℂ) * (l + 1) / 4)).congr_deriv ?_
    field_simp [hcosh_ne]
  exact hd_lhs.unique hd_rhs

end Papers.arxiv_2102_11795
