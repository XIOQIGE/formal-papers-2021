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

public import Papers.arxiv_2107_09342.AnyonGeometry

/-!
# Infinite-Series Berry Connection, Quantum Metric, and Covariant Dispersions

This module sums the infinite-component Jackiw-Nair mode derivatives to obtain the momentum-space
Berry connection, Berry curvature curl relation, Fubini-Study quantum metric determinant identity,
positivity bounds, and covariant-derivative dispersion decompositions (`arXiv:2107.09342v2`,
`EPL_clean.tex:229-243, 296-307`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real

/-! ## Infinite-Series Berry Connection, Curvature, and Quantum Metric -/

private lemma sqrt2_complex_ne_zero : (√2 : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)

private lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star u * v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma complex_inner_pair (u1 u2 v1 v2 : ℂ) : star u1 * v1 + star u2 * v2 = (1 / 2 : ℂ) *
    (star (u1 + I * u2) * (v1 + I * v2) + star (u1 - I * u2) * (v1 - I * v2)) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

private lemma complex_norm_sq_pair (u1 u2 : ℂ) :
    ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = (1 / 2 : ℝ) * (‖u1 + I * u2‖ ^ 2 + ‖u1 - I * u2‖ ^ 2) := by
  simp [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma spinOneVector_pm {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    spinOneVector m px py 1 + I * spinOneVector m px py 2 = ((px : ℂ) + I * (py : ℂ)) ^ 2 /
      ((√2 : ℂ) * (energy2D m px py : ℂ) * ((energy2D m px py : ℂ) + m)) ∧
    spinOneVector m px py 1 - I * spinOneVector m px py 2 =
      ((energy2D m px py : ℂ) + m) / ((√2 : ℂ) * (energy2D m px py : ℂ)) := by
  obtain ⟨h1, h2⟩ := spinOneVector_one_two_eq hm px py
  rw [h1, h2]; constructor <;> apply Complex.ext <;> simp <;> ring

private lemma dirSpinOne_pm (m px py dpx dpy : ℝ) :
    spinOneVectorDerivDir m px py dpx dpy 1 + I * spinOneVectorDerivDir m px py dpx dpy 2 =
      ((px : ℂ) + I * (py : ℂ)) * (2 * ((dpx : ℂ) + I * (dpy : ℂ)) *
          (energy2D m px py : ℂ) ^ 2 * ((energy2D m px py : ℂ) + m) -
        ((px : ℂ) + I * (py : ℂ)) * (((px * dpx + py * dpy : ℝ) : ℂ)) *
          (2 * (energy2D m px py : ℂ) + m)) /
        ((√2 : ℂ) * (energy2D m px py : ℂ) ^ 3 * ((energy2D m px py : ℂ) + m) ^ 2) ∧
    spinOneVectorDerivDir m px py dpx dpy 1 - I * spinOneVectorDerivDir m px py dpx dpy 2 =
      -((m : ℂ) * (((px * dpx + py * dpy : ℝ) : ℂ))) /
        ((√2 : ℂ) * (energy2D m px py : ℂ) ^ 3) := by
  simp only [spinOneVectorDerivDir_one, spinOneVectorDerivDir_two]
  constructor <;> apply Complex.ext <;> simp <;> ring

private lemma sum_conj_spinOneVector_mul_deriv_along {m : ℝ} (hm : 0 < m)
    (px py dpx dpy : ℝ) :
    ∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVectorDerivDir m px py dpx dpy a =
      I * (((px * dpy - py * dpx) / (energy2D m px py * (energy2D m px py + m)) : ℝ) : ℂ) := by
  obtain ⟨hdp, hdm⟩ := dirSpinOne_pm m px py dpx dpy
  obtain ⟨hsp, hsm⟩ := spinOneVector_pm hm px py
  have h0 : spinOneVectorDerivDir m px py dpx dpy 0 = (((dpx : ℂ) + I * (dpy : ℂ)) *
      (energy2D m px py : ℂ) ^ 2 - ((px : ℂ) + I * (py : ℂ)) *
        (((px * dpx + py * dpy : ℝ) : ℂ))) / ((√2 : ℂ) * (energy2D m px py : ℂ) ^ 3) := by
    rw [spinOneVectorDerivDir_zero]
  rw [Fin.sum_univ_three, add_assoc, complex_inner_pair, spinOneVector_apply_zero hm,
    hsp, hsm, h0, hdp, hdm]
  have hE0 : (energy2D m px py : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hs2 := sqrt2_complex_ne_zero
  have hs2sq : (√2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by positivity)
  have hE2 := energy2D_sq m px py
  have hE3 : energy2D m px py ^ 3 = energy2D m px py * (m ^ 2 + px ^ 2 + py ^ 2) := by
    rw [← hE2]; ring
  have hE4 : energy2D m px py ^ 4 = (m ^ 2 + px ^ 2 + py ^ 2) ^ 2 := by rw [← hE2]; ring
  have hE5 : energy2D m px py ^ 5 = energy2D m px py * (m ^ 2 + px ^ 2 + py ^ 2) ^ 2 := by
    rw [← hE2]; ring
  simp only [Complex.star_def, map_div₀, map_mul, map_add, map_pow, Complex.conj_ofReal,
    Complex.conj_I, neg_mul]
  push_cast; field_simp
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_ofNat]
  rw [Real.sq_sqrt (by positivity)]
  apply Complex.ext <;>
    (simp [pow_succ, pow_zero]; ring_nf; simp_rw [hE5, hE4, hE3, hE2]; ring)

/-- Spin-1 Berry connection sum along `p_x`: `∑_a conj(F^a) ∂_x F^a = i A_x^(0)`. -/
theorem sum_conj_spinOneVector_mul_derivX {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVectorDerivX m px py a =
      I * (berryConnX 0 m px py : ℂ) := by
  simp_rw [spinOneVectorDerivX_apply]
  rw [sum_conj_spinOneVector_mul_deriv_along hm px py 1 0, berryConnX_apply]
  congr 2; field_simp [hm.ne']; ring

/-- Spin-1 Berry connection sum along `p_y`: `∑_a conj(F^a) ∂_y F^a = i A_y^(0)`. -/
theorem sum_conj_spinOneVector_mul_derivY {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVectorDerivY m px py a =
      I * (berryConnY 0 m px py : ℂ) := by
  simp_rw [spinOneVectorDerivY_apply]
  rw [sum_conj_spinOneVector_mul_deriv_along hm px py 0 1, berryConnY_apply]
  congr 2; field_simp [hm.ne']; ring

private lemma sum_norm_sq_spinOneVectorDeriv_along {m : ℝ} (hm : 0 < m)
    (px py dpx dpy : ℝ) (hd : dpx ^ 2 + dpy ^ 2 = 1) :
    ∑ a : Fin 3, ‖spinOneVectorDerivDir m px py dpx dpy a‖ ^ 2 =
      (m ^ 2 + (px * dpy - py * dpx) ^ 2) / (2 * energy2D m px py ^ 4) +
        ((px * dpy - py * dpx) / (energy2D m px py * (energy2D m px py + m))) ^ 2 := by
  obtain ⟨hdp, hdm⟩ := dirSpinOne_pm m px py dpx dpy
  have h0 : spinOneVectorDerivDir m px py dpx dpy 0 = (((dpx : ℂ) + I * (dpy : ℂ)) *
      (energy2D m px py : ℂ) ^ 2 - ((px : ℂ) + I * (py : ℂ)) *
        (((px * dpx + py * dpy : ℝ) : ℂ))) / ((√2 : ℂ) * (energy2D m px py : ℂ) ^ 3) := by
    rw [spinOneVectorDerivDir_zero]
  have hs2n : Complex.normSq (√2 : ℂ) = 2 := by
    rw [show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (by positivity)
  have hEn : Complex.normSq (energy2D m px py : ℂ) = energy2D m px py ^ 2 := by
    rw [Complex.normSq_ofReal, pow_two]
  have hEan : Complex.normSq ((energy2D m px py : ℂ) + m) = (energy2D m px py + m) ^ 2 := by
    rw [← Complex.ofReal_add, Complex.normSq_ofReal, pow_two]
  have hzn : Complex.normSq ((px : ℂ) + I * (py : ℂ)) = px ^ 2 + py ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [Fin.sum_univ_three, add_assoc, complex_norm_sq_pair, h0, hdp, hdm]
  simp only [Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul, map_pow, hzn, hs2n,
    hEn, hEan]
  set E := energy2D m px py; set rdot := px * dpx + py * dpy
  have hE0 : E ≠ 0 := (energy2D_pos hm px py).ne'
  have hEadd : E + m ≠ 0 := (energy2D_add_pos hm px py).ne'
  have hsq : px ^ 2 + py ^ 2 = E ^ 2 - m ^ 2 := by linarith [energy2D_sq m px py]
  have hr2 : rdot ^ 2 = E ^ 2 - m ^ 2 - (px * dpy - py * dpx) ^ 2 := by
    dsimp only [rdot]; linear_combination (px ^ 2 + py ^ 2) * hd + hsq
  have hn0 : Complex.normSq (((dpx : ℂ) + I * (dpy : ℂ)) * (E : ℂ) ^ 2 -
      ((px : ℂ) + I * (py : ℂ)) * (rdot : ℂ)) = E ^ 4 - rdot ^ 2 * (E ^ 2 + m ^ 2) := by
    simp [Complex.normSq_apply, pow_two]
    dsimp only [rdot]; linear_combination E ^ 4 * hd + rdot ^ 2 * hsq
  have hnp : Complex.normSq (2 * ((dpx : ℂ) + I * (dpy : ℂ)) * (E : ℂ) ^ 2 * ((E : ℂ) + m) -
      ((px : ℂ) + I * (py : ℂ)) * (rdot : ℂ) * (2 * (E : ℂ) + m)) =
      4 * E ^ 4 * (E + m) ^ 2 - 4 * E ^ 2 * (E + m) * (2 * E + m) * rdot ^ 2 +
        (2 * E + m) ^ 2 * rdot ^ 2 * (E ^ 2 - m ^ 2) := by
    simp [Complex.normSq_apply, pow_two]; dsimp only [rdot]
    linear_combination (4 * E ^ 4 * (E + m) ^ 2) * hd + ((2 * E + m) ^ 2 * rdot ^ 2) * hsq
  have hnm : Complex.normSq (-((m : ℂ) * (rdot : ℂ))) = m ^ 2 * rdot ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [hn0, hnp, hnm, hsq]; field_simp; rw [hr2]; ring

/-- Spin-1 metric + connection squared along `p_x`: `∑_a ‖∂_x F^a‖² = g_xx^(0) + (A_x^(0))²`. -/
theorem sum_norm_sq_spinOneVectorDerivX {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, ‖spinOneVectorDerivX m px py a‖ ^ 2 =
      quantumMetricXX 0 m px py + berryConnX 0 m px py ^ 2 := by
  simp_rw [spinOneVectorDerivX_apply]
  rw [sum_norm_sq_spinOneVectorDeriv_along hm px py 1 0 (by norm_num),
    quantumMetricXX_apply, berryConnX_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  field_simp; ring

/-- Spin-1 metric + connection squared along `p_y`: `∑_a ‖∂_y F^a‖² = g_yy^(0) + (A_y^(0))²`. -/
theorem sum_norm_sq_spinOneVectorDerivY {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, ‖spinOneVectorDerivY m px py a‖ ^ 2 =
      quantumMetricYY 0 m px py + berryConnY 0 m px py ^ 2 := by
  simp_rw [spinOneVectorDerivY_apply]
  rw [sum_norm_sq_spinOneVectorDeriv_along hm px py 0 1 (by norm_num),
    quantumMetricYY_apply, berryConnY_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  field_simp; ring

private lemma hasSum_scalar_moment0 {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    HasSum (fun n : ℕ ↦ (‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℂ)) 1 := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_pow] using
    Complex.ofRealCLM.hasSum (hasSum_anyonScalarCoeff_normSq hlam hm px py)

private lemma hasSum_scalar_linear {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ)
    (dZ aR : ℂ) : HasSum (fun n : ℕ ↦ ((n : ℂ) * dZ - aR) *
      (‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℂ))
      (dZ * ((lam * (energy2D m px py - m) / m : ℝ) : ℂ) - aR) := by
  have h1c : HasSum (fun n : ℕ ↦ (n : ℂ) * (‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℂ))
      ((lam * (energy2D m px py - m) / m : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] using
      Complex.ofRealCLM.hasSum (hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py)
  convert (h1c.mul_left dZ).sub ((hasSum_scalar_moment0 hlam hm px py).mul_left aR) using 1 <;>
    [funext n; skip] <;> ring

private lemma hasSum_scalar_quad {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ)
    (u v aR : ℝ) :
    HasSum (fun n : ℕ ↦ ‖(n : ℂ) * ((u : ℂ) + I * (v : ℂ)) - (aR : ℂ)‖ ^ 2 *
        ‖anyonScalarCoeff lam m px py n‖ ^ 2)
      ((u ^ 2 + v ^ 2) * (lam * (energy2D m px py - m) *
          (energy2D m px py + m + 2 * lam * (energy2D m px py - m)) / (2 * m ^ 2)) -
        (2 * aR * u) * (lam * (energy2D m px py - m) / m) + aR ^ 2) := by
  have h2 := (hasSum_nat_sq_mul_anyonScalarCoeff_normSq hlam hm px py).mul_left (u ^ 2 + v ^ 2)
  have h1 := (hasSum_nat_mul_anyonScalarCoeff_normSq hlam hm px py).mul_left (2 * aR * u)
  have h0 := (hasSum_anyonScalarCoeff_normSq hlam hm px py).mul_left (aR ^ 2)
  convert ((h2.sub h1).add h0) using 1 <;> [funext n; ring]
  rw [Complex.sq_norm]; simp [Complex.normSq_apply]; ring

private lemma hasSum_conj_anyonScalarCoeff_along {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py dpx dpy : ℝ) :
    HasSum (fun n : ℕ ↦
        star (anyonScalarCoeff lam m px py n) * anyonScalarCoeffDerivDir lam m px py dpx dpy n)
      (I * ((lam * (px * dpy - py * dpx) / (m * (energy2D m px py + m)) : ℝ) : ℂ)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [anyonScalarCoeffDerivDir_apply, lt_irrefl, ite_false, mul_zero, zero_mul,
      zero_div, Complex.ofReal_zero]
    exact hasSum_zero
  · by_cases hp : px = 0 ∧ py = 0
    · obtain ⟨rfl, rfl⟩ := hp
      have hterm : ∀ n, star (anyonScalarCoeff lam m 0 0 n) *
          anyonScalarCoeffDerivDir lam m 0 0 dpx dpy n = 0 := fun n ↦ by
        rcases n with _ | _ | k <;>
          simp [anyonScalarCoeffDerivDir_apply, hlam_pos, anyonScalarCoeff_of_pos]
      simpa only [mul_zero, zero_mul, neg_zero, zero_sub, zero_div, Complex.ofReal_zero] using
        hasSum_zero.congr_fun hterm
    · let E := energy2D m px py
      let dZ : ℂ := ((m * (px * dpx + py * dpy) / (E * (E - m) * (E + m)) : ℝ) : ℂ) +
        I * (((px * dpy - py * dpx) / ((E - m) * (E + m)) : ℝ) : ℂ)
      let aR : ℂ := ((lam * (px * dpx + py * dpy) / (E * (E + m)) : ℝ) : ℂ)
      rw [show (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
            anyonScalarCoeffDerivDir lam m px py dpx dpy n) =
          fun n : ℕ ↦ ((n : ℂ) * dZ - aR) * (‖anyonScalarCoeff lam m px py n‖ ^ 2 : ℂ) from
        funext fun n ↦ by
          simp [anyonScalarCoeffDerivDir_apply, hlam_pos, hp, E, dZ, aR,
            ← complex_star_mul_self]
          ring]
      convert hasSum_scalar_linear hlam hm px py dZ aR using 1
      have hE0 : (energy2D m px py : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
      have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
        exact_mod_cast (energy2D_add_pos hm px py).ne'
      have hEmC : (energy2D m px py : ℂ) - m ≠ 0 := by
        exact_mod_cast (energy2D_sub_m_pos hm hp).ne'
      have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      dsimp only [E, dZ, aR]; push_cast; field_simp; ring

private lemma hasSum_norm_sq_anyonScalarCoeff_along {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py dpx dpy : ℝ) (hd : dpx ^ 2 + dpy ^ 2 = 1) :
    HasSum (fun n : ℕ ↦ ‖anyonScalarCoeffDerivDir lam m px py dpx dpy n‖ ^ 2)
      (lam * (m ^ 2 + (px * dpy - py * dpx) ^ 2) / (2 * m ^ 2 * energy2D m px py ^ 2) +
        (lam * (px * dpy - py * dpx) / (m * (energy2D m px py + m))) ^ 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [anyonScalarCoeffDerivDir_apply, lt_irrefl, ite_false, norm_zero,
      zero_pow two_ne_zero, zero_mul, zero_div, zero_add]
    exact hasSum_zero
  · by_cases hp : px = 0 ∧ py = 0
    · obtain ⟨rfl, rfl⟩ := hp
      have hE0 : energy2D m 0 0 = m := by rw [energy2D_apply]; simp [Real.sqrt_sq hm.le]
      have hnd : ‖(dpx : ℂ) + I * (dpy : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm]; simp [Complex.normSq_apply]; nlinarith
      have hterm : (fun n : ℕ ↦ ‖anyonScalarCoeffDerivDir lam m 0 0 dpx dpy n‖ ^ 2) =
          fun n ↦ if n = 1 then lam / (2 * m ^ 2) else 0 := funext fun n ↦ by
        by_cases hn : n = 1
        · simp [anyonScalarCoeffDerivDir_apply, hlam_pos, hn, mul_pow, hnd, div_pow,
            Real.sq_sqrt hlam_pos.le]
          ring
        · simp [anyonScalarCoeffDerivDir_apply, hlam_pos, hn]
      rw [hterm]; convert hasSum_ite_eq 1 (lam / (2 * m ^ 2)) using 1; rw [hE0]; field_simp; ring
    · let E := energy2D m px py; let A := px * dpx + py * dpy; let B := px * dpy - py * dpx
      let u := m * A / (E * (E - m) * (E + m)); let v := B / ((E - m) * (E + m))
      let aR := lam * A / (E * (E + m))
      rw [show (fun n : ℕ ↦ ‖anyonScalarCoeffDerivDir lam m px py dpx dpy n‖ ^ 2) =
          fun n : ℕ ↦ ‖(n : ℂ) * ((u : ℂ) + I * (v : ℂ)) - (aR : ℂ)‖ ^ 2 *
            ‖anyonScalarCoeff lam m px py n‖ ^ 2 from
        funext fun n ↦ by
          simp [anyonScalarCoeffDerivDir_apply, hlam_pos, hp, mul_pow, E, A, B, u, v, aR]]
      convert hasSum_scalar_quad hlam hm px py u v aR using 1
      have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
      have hEm_ne := (energy2D_sub_m_pos hm hp).ne'
      have hA2 : A ^ 2 = energy2D m px py ^ 2 - m ^ 2 - B ^ 2 := by
        have hsq : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by
          linarith [energy2D_sq m px py]
        dsimp only [A, B]; linear_combination (px ^ 2 + py ^ 2) * hd + hsq
      dsimp only [E, u, v, aR, B]; field_simp; rw [hA2]; ring

/-- Scalar mode inner product sum along `p_x`: `∑_n conj(c_n) ∂_x c_n`. -/
theorem hasSum_conj_anyonScalarCoeff_mul_derivX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
      anyonScalarCoeffDerivX lam m px py n)
      (I * ((-lam * py / (m * (energy2D m px py + m)) : ℝ) : ℂ)) := by
  simp_rw [anyonScalarCoeffDerivX_apply]
  convert hasSum_conj_anyonScalarCoeff_along hlam hm px py 1 0 using 3; ring

/-- Scalar mode inner product sum along `p_y`: `∑_n conj(c_n) ∂_y c_n`. -/
theorem hasSum_conj_anyonScalarCoeff_mul_derivY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) *
      anyonScalarCoeffDerivY lam m px py n)
      (I * ((lam * px / (m * (energy2D m px py + m)) : ℝ) : ℂ)) := by
  simp_rw [anyonScalarCoeffDerivY_apply]
  convert hasSum_conj_anyonScalarCoeff_along hlam hm px py 0 1 using 3; ring

/-- Scalar mode derivative squared-norm sum along `p_x`: `∑_n ‖∂_x c_n‖²`. -/
theorem hasSum_norm_sq_anyonScalarCoeffDerivX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ‖anyonScalarCoeffDerivX lam m px py n‖ ^ 2)
      (lam * (m ^ 2 + py ^ 2) / (2 * m ^ 2 * energy2D m px py ^ 2) +
        (lam * py / (m * (energy2D m px py + m))) ^ 2) := by
  simp_rw [anyonScalarCoeffDerivX_apply]
  convert hasSum_norm_sq_anyonScalarCoeff_along hlam hm px py 1 0 (by norm_num) using 1; ring

/-- Scalar mode derivative squared-norm sum along `p_y`: `∑_n ‖∂_y c_n‖²`. -/
theorem hasSum_norm_sq_anyonScalarCoeffDerivY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ‖anyonScalarCoeffDerivY lam m px py n‖ ^ 2)
      (lam * (m ^ 2 + px ^ 2) / (2 * m ^ 2 * energy2D m px py ^ 2) +
        (lam * px / (m * (energy2D m px py + m))) ^ 2) := by
  simp_rw [anyonScalarCoeffDerivY_apply]
  convert hasSum_norm_sq_anyonScalarCoeff_along hlam hm px py 0 1 (by norm_num) using 1; ring

private lemma hasSum_wavefunction_conj_mul {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) {dc : ℕ → ℂ} {dF : Fin 3 → ℂ} {Ac A0 : ℝ}
    (hc : HasSum (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) * dc n) (I * (Ac : ℂ)))
    (hF : ∑ a : Fin 3, star (spinOneVector m px py a) * dF a = I * (A0 : ℂ)) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        (dc n * spinOneVector m px py a + anyonScalarCoeff lam m px py n * dF a))
      (I * ((Ac + A0 : ℝ) : ℂ)) := by
  have hsum1 : ∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVector m px py a = 1 := by
    simp_rw [complex_star_mul_self]; exact_mod_cast spinOneVector_normSq_sum hm px py
  convert hc.add ((hasSum_scalar_moment0 hlam hm px py).mul_right (I * (A0 : ℂ))) using 1 <;>
    [funext n; (push_cast; ring)]
  have hcalc : ∑ a : Fin 3, star (anyonWavefunction lam m px py n a) *
        (dc n * spinOneVector m px py a + anyonScalarCoeff lam m px py n * dF a) =
      (star (anyonScalarCoeff lam m px py n) * dc n) *
        (∑ a : Fin 3, star (spinOneVector m px py a) * spinOneVector m px py a) +
      (star (anyonScalarCoeff lam m px py n) * anyonScalarCoeff lam m px py n) *
        (∑ a : Fin 3, star (spinOneVector m px py a) * dF a) := by
    simp only [anyonWavefunction_apply, star_mul', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_ <;> ring
  rw [hcalc, hsum1, hF, complex_star_mul_self, mul_one]

private lemma hasSum_wavefunction_normSq_deriv {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) {dc : ℕ → ℂ} {dF : Fin 3 → ℂ} {g1 g0 Ac A0 : ℝ}
    (hdc : HasSum (fun n : ℕ ↦ ‖dc n‖ ^ 2) (g1 + Ac ^ 2))
    (hc : HasSum (fun n : ℕ ↦ star (anyonScalarCoeff lam m px py n) * dc n) (I * (Ac : ℂ)))
    (hFnorm : ∑ a : Fin 3, ‖dF a‖ ^ 2 = g0 + A0 ^ 2)
    (hFcross : ∑ a : Fin 3, star (spinOneVector m px py a) * dF a = I * (A0 : ℂ)) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        ‖dc n * spinOneVector m px py a + anyonScalarCoeff lam m px py n * dF a‖ ^ 2)
      ((g1 + g0) + (Ac + A0) ^ 2) := by
  have h2 := (hasSum_anyonScalarCoeff_normSq hlam hm px py).mul_right (g0 + A0 ^ 2)
  have h3 := (Complex.reCLM.hasSum
    ((Complex.conjCLE.toContinuousLinearMap.hasSum hc).mul_right (I * (A0 : ℂ)))).mul_left (2 : ℝ)
  convert ((hdc.add h2).add h3) using 1 <;>
    [funext n; (simp [Complex.reCLM_apply, Complex.mul_re]; ring)]
  simp_rw [complex_norm_add_sq, norm_mul, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [spinOneVector_normSq_sum hm, hFnorm, mul_one]; congr 1
  simp_rw [Fin.sum_univ_three, ← Complex.add_re]; rw [Fin.sum_univ_three] at hFcross
  rw [show star (dc n * spinOneVector m px py 0) * (anyonScalarCoeff lam m px py n * dF 0) +
      star (dc n * spinOneVector m px py 1) * (anyonScalarCoeff lam m px py n * dF 1) +
      star (dc n * spinOneVector m px py 2) * (anyonScalarCoeff lam m px py n * dF 2) =
      star (star (anyonScalarCoeff lam m px py n) * dc n) * (star (spinOneVector m px py 0) * dF 0 +
        star (spinOneVector m px py 1) * dF 1 + star (spinOneVector m px py 2) * dF 2)
    by simp only [star_mul', star_star]; ring, hFcross]
  simp [Complex.reCLM_apply]

/-- Full anyon Berry connection `p_x`-sum: `∑_{n,a} conj(f_n^a) ∂_x f_n^a = i A_x`. -/
theorem hasSum_conj_anyonWavefunction_mul_derivX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
      star (anyonWavefunction lam m px py n a) * anyonWavefunctionDerivX lam m px py n a)
      (I * (berryConnX lam m px py : ℂ)) := by
  simp_rw [anyonWavefunctionDerivX_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  rw [show berryConnX lam m px py = -lam * py / (m * (energy2D m px py + m)) +
      berryConnX 0 m px py by simp only [berryConnX_apply]; field_simp; ring]
  exact hasSum_wavefunction_conj_mul hlam hm px py
    (hasSum_conj_anyonScalarCoeff_mul_derivX hlam hm px py)
    (sum_conj_spinOneVector_mul_derivX hm px py)

/-- Full anyon Berry connection `p_y`-sum: `∑_{n,a} conj(f_n^a) ∂_y f_n^a = i A_y`. -/
theorem hasSum_conj_anyonWavefunction_mul_derivY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
      star (anyonWavefunction lam m px py n a) * anyonWavefunctionDerivY lam m px py n a)
      (I * (berryConnY lam m px py : ℂ)) := by
  simp_rw [anyonWavefunctionDerivY_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  rw [show berryConnY lam m px py = lam * px / (m * (energy2D m px py + m)) +
      berryConnY 0 m px py by simp only [berryConnY_apply]; field_simp; ring]
  exact hasSum_wavefunction_conj_mul hlam hm px py
    (hasSum_conj_anyonScalarCoeff_mul_derivY hlam hm px py)
    (sum_conj_spinOneVector_mul_derivY hm px py)

/-- Full anyon `p_x`-derivative norm-squared sum: `∑_{n,a} ‖∂_x f_n^a‖² = g_xx + A_x²`. -/
theorem hasSum_norm_sq_derivX_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖anyonWavefunctionDerivX lam m px py n a‖ ^ 2)
      (quantumMetricXX lam m px py + berryConnX lam m px py ^ 2) := by
  simp_rw [anyonWavefunctionDerivX_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  convert hasSum_wavefunction_normSq_deriv hlam hm px py
    (Ac := -lam * py / (m * (energy2D m px py + m)))
    (by convert hasSum_norm_sq_anyonScalarCoeffDerivX hlam hm px py using 2; ring)
    (hasSum_conj_anyonScalarCoeff_mul_derivX hlam hm px py)
    (sum_norm_sq_spinOneVectorDerivX hm px py) (sum_conj_spinOneVector_mul_derivX hm px py) using 1
  simp only [quantumMetricXX_apply, berryConnX_apply]; field_simp; ring

/-- Full anyon `p_y`-derivative norm-squared sum: `∑_{n,a} ‖∂_y f_n^a‖² = g_yy + A_y²`. -/
theorem hasSum_norm_sq_derivY_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖anyonWavefunctionDerivY lam m px py n a‖ ^ 2)
      (quantumMetricYY lam m px py + berryConnY lam m px py ^ 2) := by
  simp_rw [anyonWavefunctionDerivY_apply]
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  convert hasSum_wavefunction_normSq_deriv hlam hm px py
    (Ac := lam * px / (m * (energy2D m px py + m)))
    (hasSum_norm_sq_anyonScalarCoeffDerivY hlam hm px py)
    (hasSum_conj_anyonScalarCoeff_mul_derivY hlam hm px py)
    (sum_norm_sq_spinOneVectorDerivY hm px py) (sum_conj_spinOneVector_mul_derivY hm px py) using 1
  simp only [quantumMetricYY_apply, berryConnY_apply]; field_simp; ring

/-- Radial energy identity `energy2D m √(px² + py²) 0 = energy2D m px py`. -/
theorem energy2D_rad_norm (m px py : ℝ) :
    energy2D m √(px ^ 2 + py ^ 2) 0 = energy2D m px py := by
  simp only [energy2D_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sq_sqrt (by positivity)]; ring_nf

/-- Radial gradient norm-squared sum: `∑_{n,a} (‖∂_x f_n^a‖² + ‖∂_y f_n^a‖²) = truePotentialRP`. -/
theorem hasSum_norm_sq_grad_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) : HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
      (‖anyonWavefunctionDerivX lam m px py n a‖ ^ 2 +
        ‖anyonWavefunctionDerivY lam m px py n a‖ ^ 2))
      (truePotentialRP lam m √(px ^ 2 + py ^ 2)) := by
  have hcomb := (hasSum_norm_sq_derivX_anyonWavefunction hlam hm px py).add
    (hasSum_norm_sq_derivY_anyonWavefunction hlam hm px py)
  simp_rw [Finset.sum_add_distrib]; convert hcomb using 1
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  have hpy : py ^ 2 = energy2D m px py ^ 2 - m ^ 2 - px ^ 2 := by linarith [energy2D_sq m px py]
  simp only [truePotentialRP_apply, energy2D_rad_norm, quantumMetricXX_apply,
    quantumMetricYY_apply, berryConnX_apply, berryConnY_apply]; field_simp; rw [hpy]; ring

private lemma hasDerivAt_berryConnFactor_fn {lam m : ℝ} (hm : 0 < m) {Efn : ℝ → ℝ}
    {dE t : ℝ} (hEf : HasDerivAt Efn dE t) (hE0 : Efn t ≠ 0) (hEadd : Efn t + m ≠ 0) :
    HasDerivAt (fun s ↦ (Efn s * lam + m) / (Efn s * m * (Efn s + m)))
      (dE * (-lam * Efn t ^ 2 - 2 * m * Efn t - m ^ 2) / (m * Efn t ^ 2 * (Efn t + m) ^ 2)) t := by
  convert ((hEf.mul_const lam).add_const m).div ((hEf.mul_const m).mul (hEf.add_const m))
    (mul_ne_zero (mul_ne_zero hE0 hm.ne') hEadd) using 1
  dsimp only [Pi.mul_apply]; field_simp; ring

/-- Partial `p_y`-derivative of `berryConnX` and `p_x`-derivative of `berryConnY` yield
`∂_x A_y - ∂_y A_x = berryCurvatureXY`. -/
theorem berryCurvatureXY_eq_curl {lam m : ℝ} (hm : 0 < m) (px py : ℝ) :
    let E := energy2D m px py
    let dAx_Ay := ((E * lam + m) / (E * m * (E + m))) +
      px ^ 2 * (-lam * E ^ 2 - 2 * m * E - m ^ 2) / (m * E ^ 3 * (E + m) ^ 2)
    let dAy_Ax := -((E * lam + m) / (E * m * (E + m))) -
      py ^ 2 * (-lam * E ^ 2 - 2 * m * E - m ^ 2) / (m * E ^ 3 * (E + m) ^ 2)
    HasDerivAt (fun x ↦ berryConnY lam m x py) dAx_Ay px ∧
      HasDerivAt (fun y ↦ berryConnX lam m px y) dAy_Ax py ∧
      dAx_Ay - dAy_Ax = berryCurvatureXY lam m px py := by
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  have hg_x := hasDerivAt_berryConnFactor_fn (lam := lam) hm
    (hasDerivAt_energy2D_x hm px py) hE0 hEadd
  have hg_y := hasDerivAt_berryConnFactor_fn (lam := lam) hm
    (hasDerivAt_energy2D_y hm px py) hE0 hEadd
  refine ⟨?_, ?_, ?_⟩
  · convert (hg_x.mul (hasDerivAt_id px)) using 1 <;>
      [funext x; (dsimp only [Pi.mul_apply, id_eq]; field_simp; ring)]
    dsimp only [Pi.mul_apply, id_eq]; rw [berryConnY_apply]; ring
  · convert (hg_y.neg.mul (hasDerivAt_id py)) using 1 <;>
      [funext y; (dsimp only [Pi.neg_apply, Pi.mul_apply, id_eq]; field_simp; ring)]
    dsimp only [Pi.neg_apply, Pi.mul_apply, id_eq]; rw [berryConnX_apply]; ring
  · have hpy : py ^ 2 = energy2D m px py ^ 2 - m ^ 2 - px ^ 2 := by linarith [energy2D_sq m px py]
    rw [berryCurvatureXY_apply]; field_simp; rw [hpy]; ring

/-- Exact determinant identity saturating the metric-curvature inequality:
`g_xx g_yy - g_xy² = (F_xy / 2)²`. -/
theorem quantumMetric_det_eq {m : ℝ} (hm : 0 < m) (lam px py : ℝ) :
    quantumMetricXX lam m px py * quantumMetricYY lam m px py -
      quantumMetricXY lam m px py ^ 2 = (berryCurvatureXY lam m px py / 2) ^ 2 := by
  have hE0 := (energy2D_pos hm px py).ne'; have hsq := energy2D_sq m px py
  simp only [quantumMetricXX_apply, quantumMetricYY_apply, quantumMetricXY_apply,
    berryCurvatureXY_apply]; field_simp; rw [hsq]; ring

/-- Strict positivity of `quantumMetricXX` for `0 ≤ λ`, `0 < m`. -/
theorem quantumMetricXX_pos {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    0 < quantumMetricXX lam m px py := by
  rw [quantumMetricXX_apply]
  have hE := energy2D_pos hm px py
  positivity

/-- Strict positivity of `quantumMetricYY` for `0 ≤ λ`, `0 < m`. -/
theorem quantumMetricYY_pos {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    0 < quantumMetricYY lam m px py := by
  rw [quantumMetricYY_apply]
  have hE := energy2D_pos hm px py
  positivity

/-- Strict positivity of `berryCurvatureXY` for `0 ≤ λ`, `0 < m`. -/
theorem berryCurvatureXY_pos {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    0 < berryCurvatureXY lam m px py := by
  rw [berryCurvatureXY_apply]
  have hE := energy2D_pos hm px py
  positivity

/-- Product bound `quantumMetricXX * quantumMetricYY ≥ (berryCurvatureXY / 2) ^ 2`. -/
theorem quantumMetric_prod_ge_berryCurvature_sq {m : ℝ} (hm : 0 < m) (lam px py : ℝ) :
    (berryCurvatureXY lam m px py / 2) ^ 2 ≤
      quantumMetricXX lam m px py * quantumMetricYY lam m px py := by
  rw [← quantumMetric_det_eq hm lam px py]
  linarith [sq_nonneg (quantumMetricXY lam m px py)]

/-! ## Covariant Derivative and Dispersion Decompositions -/

/-- Exact `x`-momentum covariant-derivative dispersion density
`‖∂_x v + i A_x v‖² + g_{xx} ‖v‖²`. -/
def covarDispersionX (lam m px py : ℝ) (v₀ vx : ℂ) : ℝ :=
  ‖vx‖ ^ 2 + (quantumMetricXX lam m px py + berryConnX lam m px py ^ 2) * ‖v₀‖ ^ 2 -
    (I * (berryConnX lam m px py : ℂ) * (star v₀ * vx - v₀ * star vx)).re

theorem covarDispersionX_def : covarDispersionX = fun lam m px py v₀ vx ↦
    ‖vx‖ ^ 2 + (quantumMetricXX lam m px py + berryConnX lam m px py ^ 2) * ‖v₀‖ ^ 2 -
      (I * (berryConnX lam m px py : ℂ) * (star v₀ * vx - v₀ * star vx)).re := by
  funext _ _ _ _ _ _; rw [covarDispersionX]

@[simp] theorem covarDispersionX_apply (lam m px py : ℝ) (v₀ vx : ℂ) :
    covarDispersionX lam m px py v₀ vx = ‖vx‖ ^ 2 + (quantumMetricXX lam m px py +
      berryConnX lam m px py ^ 2) * ‖v₀‖ ^ 2 -
      (I * (berryConnX lam m px py : ℂ) * (star v₀ * vx - v₀ * star vx)).re := by
  rw [covarDispersionX]

/-- Exact `y`-momentum covariant-derivative dispersion density
`‖∂_y v + i A_y v‖² + g_{yy} ‖v‖²`. -/
def covarDispersionY (lam m px py : ℝ) (v₀ vy : ℂ) : ℝ :=
  ‖vy‖ ^ 2 + (quantumMetricYY lam m px py + berryConnY lam m px py ^ 2) * ‖v₀‖ ^ 2 -
    (I * (berryConnY lam m px py : ℂ) * (star v₀ * vy - v₀ * star vy)).re

theorem covarDispersionY_def : covarDispersionY = fun lam m px py v₀ vy ↦
    ‖vy‖ ^ 2 + (quantumMetricYY lam m px py + berryConnY lam m px py ^ 2) * ‖v₀‖ ^ 2 -
      (I * (berryConnY lam m px py : ℂ) * (star v₀ * vy - v₀ * star vy)).re := by
  funext _ _ _ _ _ _; rw [covarDispersionY]

@[simp] theorem covarDispersionY_apply (lam m px py : ℝ) (v₀ vy : ℂ) :
    covarDispersionY lam m px py v₀ vy = ‖vy‖ ^ 2 + (quantumMetricYY lam m px py +
      berryConnY lam m px py ^ 2) * ‖v₀‖ ^ 2 -
      (I * (berryConnY lam m px py : ℂ) * (star v₀ * vy - v₀ * star vy)).re := by
  rw [covarDispersionY]

private lemma covar_sq_identity (g A : ℝ) (v₀ dv : ℂ) :
    ‖dv‖ ^ 2 + (g + A ^ 2) * ‖v₀‖ ^ 2 - (I * (A : ℂ) * (star v₀ * dv - v₀ * star dv)).re =
      ‖dv + I * (A : ℂ) * v₀‖ ^ 2 + g * ‖v₀‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Covariant-derivative / quantum-metric factorization for `covarDispersionX`. -/
theorem covarDispersionX_eq_metric (lam m px py : ℝ) (v₀ vx : ℂ) :
    covarDispersionX lam m px py v₀ vx =
      ‖vx + I * (berryConnX lam m px py : ℂ) * v₀‖ ^ 2 + quantumMetricXX lam m px py * ‖v₀‖ ^ 2 :=
  covar_sq_identity _ _ _ _

/-- Covariant-derivative / quantum-metric factorization for `covarDispersionY`. -/
theorem covarDispersionY_eq_metric (lam m px py : ℝ) (v₀ vy : ℂ) :
    covarDispersionY lam m px py v₀ vy =
      ‖vy + I * (berryConnY lam m px py : ℂ) * v₀‖ ^ 2 + quantumMetricYY lam m px py * ‖v₀‖ ^ 2 :=
  covar_sq_identity _ _ _ _

/-- Sum of `x`- and `y`-covariant dispersion densities with Berry-current cross term. -/
theorem covarDispersionX_add_covarDispersionY_eq {lam m : ℝ} (hm : 0 < m)
    (px py : ℝ) (v₀ vx vy : ℂ) :
    covarDispersionX lam m px py v₀ vx + covarDispersionY lam m px py v₀ vy =
      ‖vx‖ ^ 2 + ‖vy‖ ^ 2 + truePotentialRP lam m √(px ^ 2 + py ^ 2) * ‖v₀‖ ^ 2 -
        (I * (((energy2D m px py * lam + m) /
            (energy2D m px py * m * (energy2D m px py + m)) : ℝ) : ℂ) *
          ((px : ℂ) * (star v₀ * vy - v₀ * star vy) -
            (py : ℂ) * (star v₀ * vx - v₀ * star vx))).re := by
  have hE0 := (energy2D_pos hm px py).ne'; have hEadd := (energy2D_add_pos hm px py).ne'
  have hpy : py ^ 2 = energy2D m px py ^ 2 - m ^ 2 - px ^ 2 := by linarith [energy2D_sq m px py]
  have hpot : quantumMetricXX lam m px py + berryConnX lam m px py ^ 2 +
      (quantumMetricYY lam m px py + berryConnY lam m px py ^ 2) =
      truePotentialRP lam m √(px ^ 2 + py ^ 2) := by
    simp only [truePotentialRP_apply, energy2D_rad_norm, quantumMetricXX_apply,
      quantumMetricYY_apply, berryConnX_apply, berryConnY_apply]; field_simp; rw [hpy]; ring
  set F : ℝ := (energy2D m px py * lam + m) / (energy2D m px py * m * (energy2D m px py + m))
  rw [covarDispersionX_apply, covarDispersionY_apply, ← hpot,
    show berryConnX lam m px py = -F * py by rw [berryConnX_apply]; dsimp [F]; ring,
    show berryConnY lam m px py = F * px by rw [berryConnY_apply]; dsimp [F]; ring]
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma hasSum_norm_sq_covar_aux {f df : ℕ → Fin 3 → ℂ} {g A : ℝ} (v₀ dv : ℂ)
    (hf1 : HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖f n a‖ ^ 2) 1)
    (hdf : HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖df n a‖ ^ 2) (g + A ^ 2))
    (hcross : HasSum (fun n : ℕ ↦ ∑ a : Fin 3, star (f n a) * df n a) (I * (A : ℂ))) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖dv * f n a + v₀ * df n a‖ ^ 2)
      (‖dv‖ ^ 2 + (g + A ^ 2) * ‖v₀‖ ^ 2 - (I * (A : ℂ) * (star v₀ * dv - v₀ * star dv)).re) := by
  have h3 := (Complex.reCLM.hasSum (hcross.mul_left (star dv * v₀))).mul_left (2 : ℝ)
  convert ((hf1.mul_left (‖dv‖ ^ 2)).add (hdf.mul_left (‖v₀‖ ^ 2))).add h3 using 1 <;>
    [funext n;
      (simp [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)]
  simp_rw [complex_norm_add_sq, norm_mul, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; simp_rw [Fin.sum_univ_three, ← Complex.add_re]
  rw [show star (dv * f n 0) * (v₀ * df n 0) + star (dv * f n 1) * (v₀ * df n 1) +
      star (dv * f n 2) * (v₀ * df n 2) = star dv * v₀ * (star (f n 0) * df n 0 +
        star (f n 1) * df n 1 + star (f n 2) * df n 2) by simp only [star_mul']; ring]
  simp [Complex.reCLM_apply]

/-- Algebraic `p_x` dispersion sum for `v₀ f_n^a` with `∂_x v = vx`. -/
theorem hasSum_norm_sq_covarX {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ)
    (v₀ vx : ℂ) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        ‖vx * anyonWavefunction lam m px py n a + v₀ * anyonWavefunctionDerivX lam m px py n a‖ ^ 2)
      (covarDispersionX lam m px py v₀ vx) := by
  rw [covarDispersionX_apply]
  exact hasSum_norm_sq_covar_aux v₀ vx (hasSum_anyonWavefunction_normSq hlam hm px py)
    (hasSum_norm_sq_derivX_anyonWavefunction hlam hm px py)
    (hasSum_conj_anyonWavefunction_mul_derivX hlam hm px py)

/-- Algebraic `p_y` dispersion sum for `v₀ f_n^a` with `∂_y v = vy`. -/
theorem hasSum_norm_sq_covarY {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ)
    (v₀ vy : ℂ) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        ‖vy * anyonWavefunction lam m px py n a + v₀ * anyonWavefunctionDerivY lam m px py n a‖ ^ 2)
      (covarDispersionY lam m px py v₀ vy) := by
  rw [covarDispersionY_apply]
  exact hasSum_norm_sq_covar_aux v₀ vy (hasSum_anyonWavefunction_normSq hlam hm px py)
    (hasSum_norm_sq_derivY_anyonWavefunction hlam hm px py)
    (hasSum_conj_anyonWavefunction_mul_derivY hlam hm px py)

/-- Exact `HasSum` for `∑_{n,a} ‖∂_x (v f_n^a)‖²` when `v` has `p_x`-derivative `vx`. -/
theorem hasSum_norm_sq_derivX_mul_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {px py : ℝ} {vx : ℂ} (hv : HasDerivAt (fun x : ℝ ↦ v (x, py)) vx px) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        ‖deriv (fun x : ℝ ↦ v (x, py) * anyonWavefunction lam m x py n a) px‖ ^ 2)
      (covarDispersionX lam m px py (v (px, py)) vx) :=
  (hasSum_norm_sq_covarX hlam hm px py (v (px, py)) vx).congr_fun fun n ↦ Finset.sum_congr rfl
    fun a _ ↦ congrArg (‖·‖ ^ 2) ((hv.mul (hasDerivAt_anyonWavefunction_x hlam hm px py n a)).deriv)

/-- Exact `HasSum` for `∑_{n,a} ‖∂_y (v f_n^a)‖²` when `v` has `p_y`-derivative `vy`. -/
theorem hasSum_norm_sq_derivY_mul_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {px py : ℝ} {vy : ℂ} (hv : HasDerivAt (fun y : ℝ ↦ v (px, y)) vy py) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        ‖deriv (fun y : ℝ ↦ v (px, y) * anyonWavefunction lam m px y n a) py‖ ^ 2)
      (covarDispersionY lam m px py (v (px, py)) vy) :=
  (hasSum_norm_sq_covarY hlam hm px py (v (px, py)) vy).congr_fun fun n ↦ Finset.sum_congr rfl
    fun a _ ↦ congrArg (‖·‖ ^ 2) ((hv.mul (hasDerivAt_anyonWavefunction_y hlam hm px py n a)).deriv)

/-- Exact `HasSum` for `∑_{n,a} (‖∂_x (v f_n^a)‖² + ‖∂_y (v f_n^a)‖²)`. -/
theorem hasSum_norm_sq_grad_mul_anyonWavefunction {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {px py : ℝ} {vx vy : ℂ}
    (hx : HasDerivAt (fun x : ℝ ↦ v (x, py)) vx px)
    (hy : HasDerivAt (fun y : ℝ ↦ v (px, y)) vy py) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3,
        (‖deriv (fun x : ℝ ↦ v (x, py) * anyonWavefunction lam m x py n a) px‖ ^ 2 +
          ‖deriv (fun y : ℝ ↦ v (px, y) * anyonWavefunction lam m px y n a) py‖ ^ 2))
      (covarDispersionX lam m px py (v (px, py)) vx +
        covarDispersionY lam m px py (v (px, py)) vy) := by
  simpa only [Finset.sum_add_distrib] using
    (hasSum_norm_sq_derivX_mul_anyonWavefunction hlam hm hx).add
      (hasSum_norm_sq_derivY_mul_anyonWavefunction hlam hm hy)

end Papers.arxiv_2107_09342

end

end
