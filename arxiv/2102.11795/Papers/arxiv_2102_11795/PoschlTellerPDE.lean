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

public import Papers.arxiv_2102_11795.PoschlTellerKernel
public import Papers.arxiv_2102_11795.PoschlTellerLegendre
public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Sqrt

/-!
# Pöschl–Teller Potential and Schrödinger PDE for the Green's Function

This module defines the reflectionless Pöschl–Teller potential
$$V(t, x) = -\frac{l(l+1)}{\cosh^2(x)}, \qquad l \in \mathbb{N},$$
and its holomorphically extended Green's function (`Eq_G_Poeschl_Teller`, `main.tex:1060`), and
proves in `poschlTeller_isSchrodingerPDE` that $(t, x) \mapsto G(t, x, z)$ belongs to
$\mathrm{AC}_{1,2}((0, \infty) \times \mathbb{R})$ and satisfies the time-dependent Schrödinger
equation `IsSchrodingerPDE` for every $z \in \mathrm{poschlTellerDomain}$.

## Source correspondence

* `Eq_G_Poeschl_Teller` (`main.tex:1060`): `poschlTellerPotential`, `poschlTellerGtilde`, and
  `poschlTellerGreen`.
* Pöschl–Teller Schrödinger PDE (`main.tex:1086-1091`): `poschlTeller_isSchrodingerPDE`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology

/-! ### Definitions of the Pöschl–Teller potential and Green's function -/

/-- The reflectionless Pöschl–Teller potential
$V(t, x) = -\frac{l(l+1)}{\cosh^2(x)}$ for $l \in \mathbb{N}$ (`main.tex:1056`). -/
@[expose] noncomputable def poschlTellerPotential (l : ℕ) (_t x : ℝ) : ℂ :=
  -(((l * (l + 1) : ℕ) : ℂ)) / Complex.cosh (x : ℂ) ^ 2

/-- Defining equation for `poschlTellerPotential`. -/
theorem poschlTellerPotential_def (l : ℕ) (t x : ℝ) :
    poschlTellerPotential l t x = -(((l * (l + 1) : ℕ) : ℂ)) / Complex.cosh (x : ℂ) ^ 2 :=
  rfl

/-- Reduced Green's kernel $\widetilde{G}(t, x, z)$ (`main.tex:1095`) for the Pöschl–Teller
potential:
$$\widetilde{G}(t, x, z) = \frac{1}{2\sqrt{i\pi t}} +
  \sum_{m=1}^l \frac{m(l-m)!}{2(l+m)!} Q_l^m(x) Q_l^m(z) R\big(m^2 t, m(z - x)\big).$$ -/
@[expose] noncomputable def poschlTellerGtilde (l : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
    ∑ m ∈ Finset.Icc 1 l,
      (((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ))) *
        poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
        poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))

/-- Defining equation for `poschlTellerGtilde`. -/
theorem poschlTellerGtilde_def (l : ℕ) (t x : ℝ) (z : ℂ) :
    poschlTellerGtilde l t x z =
      1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
        ∑ m ∈ Finset.Icc 1 l,
          (((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ))) *
            poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
            poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ))) :=
  rfl

/-- Holomorphically extended Green's function `Eq_G_Poeschl_Teller` (`main.tex:1060`) for the
Pöschl–Teller potential:
$$G(t, x, z) = \widetilde{G}(t, x, z) \exp\!\left(-\frac{(z - x)^2}{4it}\right).$$ -/
@[expose] noncomputable def poschlTellerGreen (l : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
    poschlTellerGtilde l t x z

/-- Defining equation for `poschlTellerGreen`. -/
theorem poschlTellerGreen_def (l : ℕ) (t x : ℝ) (z : ℂ) :
    poschlTellerGreen l t x z =
      Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
        poschlTellerGtilde l t x z :=
  rfl

/-! ### Algebraic and derivative helpers for the Pöschl–Teller Schrödinger PDE -/

lemma sqrt_I_mul_sq_nat {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (Complex.I * (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) =
      (m : ℂ) * Complex.sqrt (Complex.I * (t : ℂ)) := by
  rw [sqrt_I_mul_ofReal_right (mul_nonneg (sq_nonneg _) ht),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m),
    sqrt_I_mul_ofReal_right ht]
  push_cast
  ring

lemma sqrt_I_ne_zero : Complex.sqrt Complex.I ≠ 0 := by
  intro h0
  have hsq : Complex.sqrt Complex.I ^ 2 = Complex.I := Complex.sq_sqrt _
  rw [h0, zero_pow two_ne_zero] at hsq
  exact Complex.I_ne_zero hsq.symm

lemma sqrt_I_mul_pi_eq {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ) =
      Complex.sqrt (Complex.I * Real.pi) * (Real.sqrt t : ℂ) := by
  have hpi_eq : Complex.sqrt (Complex.I * (Real.pi : ℂ)) =
      Complex.sqrt Complex.I * (Real.sqrt Real.pi : ℂ) :=
    sqrt_I_mul_ofReal_right Real.pi_pos.le
  rw [sqrt_I_mul_ofReal_right ht, hpi_eq]
  ring

lemma norm_sqrt_I_eq_one : ‖Complex.sqrt Complex.I‖ = 1 := by
  rw [Complex.sqrt_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← Complex.normSq_eq_norm_sq,
      Real.sq_sqrt zero_le_two]
    simp [Complex.normSq_apply]
    norm_num
  rw [hnorm, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']

lemma hasDerivAt_poschlTellerQ_real_second (l m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => deriv (fun u : ℝ => poschlTellerQ l m (u : ℂ)) y)
      ((-(((l : ℂ) * (l + 1)) / Complex.cosh (x : ℂ) ^ 2 - (m : ℂ) ^ 2)) *
        poschlTellerQ l m (x : ℂ)) x := by
  have heq : (fun y : ℝ => deriv (fun u : ℝ => poschlTellerQ l m (u : ℂ)) y) =
      fun y : ℝ => deriv (poschlTellerQ l m) (y : ℂ) := by
    ext y
    have hd := hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain y)
    rw [hd.comp_ofReal.deriv, hd.deriv]
  rw [heq]
  have hx_mem : (x : ℂ) ∈ poschlTellerDomain := ofReal_mem_poschlTellerDomain x
  have hdiff_d : DifferentiableAt ℂ (deriv (poschlTellerQ l m)) (x : ℂ) := by
    have hana := (differentiableOn_poschlTellerQ l m).analyticOnNhd isOpen_poschlTellerDomain
      (x : ℂ) hx_mem
    exact hana.deriv.differentiableAt
  have hd2 := hdiff_d.hasDerivAt.comp_ofReal
  refine hd2.congr_deriv ?_
  have hode := poschlTellerQ_ode l m hx_mem
  linear_combination hode

private lemma hasDerivAt_quadPhase_t {t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ =>
        Complex.exp (Complex.I * ((1 / (4 * s) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2))
      ((-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2)) t := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd_inv : HasDerivAt (fun s : ℝ => (1 / (4 * s) : ℝ)) (-1 / (4 * t ^ 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 4)
      (mul_ne_zero (by norm_num) ht.ne')
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht.ne']
    ring
  have hd_exp : HasDerivAt
      (fun s : ℝ => Complex.I * ((1 / (4 * s) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2)
      (-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) t := by
    refine ((hd_inv.ofReal_comp.const_mul Complex.I).mul_const ((z - (x : ℂ)) ^ 2)).congr_deriv ?_
    push_cast
    field_simp [ht_ne]
  exact hd_exp.cexp.congr_deriv (by ring)

private lemma hasDerivAt_quadPhase_x (t x : ℝ) (z : ℂ) :
    HasDerivAt (fun y : ℝ =>
        Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (y : ℂ)) ^ 2))
      ((-2 * Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ))) *
        Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2)) x := by
  have hsub : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
  have hsq : HasDerivAt (fun y : ℝ => (z - (y : ℂ)) ^ 2) (-2 * (z - (x : ℂ))) x := by
    have hmul := hsub.fun_mul hsub
    have hfn :
        (fun y : ℝ => (z - (y : ℂ)) * (z - (y : ℂ))) = fun y : ℝ => (z - (y : ℂ)) ^ 2 := by
      ext y; ring
    rw [hfn] at hmul
    exact hmul.congr_deriv (by ring)
  have hexp := (hsq.const_mul (Complex.I * ((1 / (4 * t) : ℝ) : ℂ))).cexp
  exact hexp.congr_deriv (by ring)

lemma continuous_poschlTellerQ_real (l m : ℕ) :
    Continuous (fun y : ℝ => poschlTellerQ l m (y : ℂ)) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain y)).comp_ofReal).continuousAt

lemma continuous_deriv_poschlTellerQ_real (l m : ℕ) :
    Continuous (fun y : ℝ => deriv (fun u : ℝ => poschlTellerQ l m (u : ℂ)) y) :=
  continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_poschlTellerQ_real_second l m y).continuousAt

lemma continuousOn_poschlTellerR_joint (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    ContinuousOn
      (fun p : ℝ × ℝ => poschlTellerR ((m : ℝ) ^ 2 * p.1) ((m : ℂ) * (z - (p.2 : ℂ))))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  intro p hp
  have hp1_pos : 0 < p.1 := hp.1
  let s_fn : ℝ × ℝ → ℂ := fun q =>
    Complex.sqrt Complex.I * (Real.sqrt ((m : ℝ) ^ 2 * q.1) : ℂ)
  let w_fn : ℝ × ℝ → ℂ := fun q => (m : ℂ) * (z - (q.2 : ℂ))
  have hs_cont : Continuous s_fn := by
    dsimp only [s_fn]
    fun_prop
  have hw_cont : Continuous w_fn := by
    dsimp only [w_fn]
    fun_prop
  have hs_ne : s_fn p ≠ 0 := by
    dsimp only [s_fn]
    exact mul_ne_zero sqrt_I_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have htwo_s_ne : 2 * s_fn p ≠ 0 := mul_ne_zero two_ne_zero hs_ne
  let F : ℝ × ℝ → ℂ := fun q =>
    Complex.exp (w_fn q) * erfcModified (w_fn q / (2 * s_fn q) - s_fn q) -
      Complex.exp (-w_fn q) * erfcModified (w_fn q / (2 * s_fn q) + s_fn q)
  have hF_at : ContinuousAt F p := by
    dsimp only [F]
    have hdiv : ContinuousAt (fun q => w_fn q / (2 * s_fn q)) p :=
      hw_cont.continuousAt.div (continuous_const.mul hs_cont).continuousAt htwo_s_ne
    have he1 : ContinuousAt (fun q => erfcModified (w_fn q / (2 * s_fn q) - s_fn q)) p :=
      differentiable_erfcModified.continuous.continuousAt.comp (hdiv.sub hs_cont.continuousAt)
    have he2 : ContinuousAt (fun q => erfcModified (w_fn q / (2 * s_fn q) + s_fn q)) p :=
      differentiable_erfcModified.continuous.continuousAt.comp (hdiv.add hs_cont.continuousAt)
    exact ((Complex.continuous_exp.comp hw_cont).continuousAt.mul he1).sub
      ((Complex.continuous_exp.comp hw_cont.neg).continuousAt.mul he2)
  have heq : EqOn
      (fun q : ℝ × ℝ => poschlTellerR ((m : ℝ) ^ 2 * q.1) ((m : ℂ) * (z - (q.2 : ℂ)))) F
      (Ioi (0 : ℝ) ×ˢ univ) := by
    intro q hq
    have hq_pos : 0 < q.1 := hq.1
    dsimp only [F, s_fn, w_fn]
    rw [poschlTellerR_def, sqrt_I_mul_ofReal_right (by positivity : 0 ≤ (m : ℝ) ^ 2 * q.1)]
  exact (hF_at.continuousWithinAt).congr heq (heq hp)

/-- Explicit derivatives and PDE identity for each $m \ge 1$ mode in `poschlTellerGreen`. -/
private lemma poschlTeller_mode_pde (l m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    let E : ℝ → ℝ → ℂ := fun τ y =>
      Complex.exp (Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * (z - (y : ℂ)) ^ 2)
    let K : ℝ → ℝ → ℂ := fun τ y =>
      poschlTellerQ l m (y : ℂ) * poschlTellerQ l m z *
        poschlTellerR ((m : ℝ) ^ 2 * τ) ((m : ℂ) * (z - (y : ℂ)))
    let G_m : ℝ → ℝ → ℂ := fun τ y => E τ y * K τ y
    ∃ Gt Gx Gxx : ℝ → ℝ → ℂ,
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun τ : ℝ => G_m τ x) (Gt t x) t) ∧
      (∀ x : ℝ, ContinuousOn (fun t : ℝ => Gt t x) (timeInterval ⊤)) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y : ℝ => G_m t y) (Gx t x) x) ∧
      (∀ t ∈ timeInterval ⊤, ContinuousOn (fun x : ℝ => Gx t x) univ) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y : ℝ => Gx t y) (Gxx t x) x) ∧
      (∀ t ∈ timeInterval ⊤, ContinuousOn (fun x : ℝ => Gxx t x) univ) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ,
        Complex.I * Gt t x + Gxx t x - poschlTellerPotential l t x * G_m t x =
          (4 / (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) *
            poschlTellerQ l m z *
            (deriv (fun u : ℝ => poschlTellerQ l m (u : ℂ)) x *
                Complex.sinh ((m : ℂ) * (z - (x : ℂ))) -
              (m : ℂ) * poschlTellerQ l m (x : ℂ) *
                Complex.cosh ((m : ℂ) * (z - (x : ℂ)))) *
            E t x) := by
  intro E K G_m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℝ → ℂ := fun y => (m : ℂ) * (z - (y : ℂ))
  let S : ℝ → ℂ := fun τ => Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)
  let Qfn : ℝ → ℂ := fun y => poschlTellerQ l m (y : ℂ)
  let Q'fn : ℝ → ℂ := fun y => deriv Qfn y
  let Q''fn : ℝ → ℂ := fun y =>
    (-(((l : ℂ) * (l + 1)) / Complex.cosh (y : ℂ) ^ 2 - (m : ℂ) ^ 2)) * Qfn y
  let Rfn : ℝ → ℝ → ℂ := fun τ y => poschlTellerR ((m : ℝ) ^ 2 * τ) (w y)
  let Rt_fn : ℝ → ℝ → ℂ := fun τ y =>
    (m : ℂ) ^ 2 *
      (Complex.I * (1 + (w y) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)) * Rfn τ y +
        (w y) * Complex.sinh (w y) / (((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ)) +
        2 * Complex.I * Complex.cosh (w y) / ((m : ℂ) * S τ))
  let Rx_fn : ℝ → ℝ → ℂ := fun τ y =>
    -(m : ℂ) * ((w y) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y -
      (2 / ((m : ℂ) * S τ)) * Complex.sinh (w y))
  let Rxx_fn : ℝ → ℝ → ℂ := fun τ y =>
    -(m : ℂ) * (((-(m : ℂ)) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y +
        (w y) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rx_fn τ y) -
      (2 / ((m : ℂ) * S τ)) * (-(m : ℂ) * Complex.cosh (w y)))
  let Kt_fn : ℝ → ℝ → ℂ := fun τ y => Qfn y * poschlTellerQ l m z * Rt_fn τ y
  let Kx_fn : ℝ → ℝ → ℂ := fun τ y =>
    poschlTellerQ l m z * (Q'fn y * Rfn τ y + Qfn y * Rx_fn τ y)
  let Kxx_fn : ℝ → ℝ → ℂ := fun τ y =>
    poschlTellerQ l m z *
      (Q''fn y * Rfn τ y + Q'fn y * Rx_fn τ y + (Q'fn y * Rx_fn τ y + Qfn y * Rxx_fn τ y))
  let θ' : ℝ → ℝ → ℂ := fun τ y => -2 * Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * (z - (y : ℂ))
  let Gt : ℝ → ℝ → ℂ := fun τ y =>
    ((-Complex.I * (z - (y : ℂ)) ^ 2 / (4 * (τ : ℂ) ^ 2)) * E τ y) * K τ y + E τ y * Kt_fn τ y
  let Gx : ℝ → ℝ → ℂ := fun τ y =>
    (θ' τ y * E τ y) * K τ y + E τ y * Kx_fn τ y
  let Gxx : ℝ → ℝ → ℂ := fun τ y =>
    ((2 * Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * E τ y + θ' τ y * (θ' τ y * E τ y)) * K τ y +
      (θ' τ y * E τ y) * Kx_fn τ y) +
      ((θ' τ y * E τ y) * Kx_fn τ y + E τ y * Kxx_fn τ y)
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by rwa [timeInterval_eq_Ioi] at ht
  have hS_cont : ContinuousOn S (Ioi 0) := by
    have heq : EqOn (fun τ : ℝ => Complex.sqrt (Complex.I * Real.pi) * (Real.sqrt τ : ℂ)) S
        (Ioi 0) := fun τ hτ => (sqrt_I_mul_pi_eq hτ.le).symm
    exact ((continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_sqrt)).continuousOn).congr
      (fun τ hτ => (heq hτ).symm)
  have hS_ne : ∀ τ : ℝ, 0 < τ → S τ ≠ 0 := by
    intro τ hτ
    dsimp only [S]
    rw [sqrt_I_mul_ofReal_right hτ.le]
    exact mul_ne_zero
      (mul_ne_zero sqrt_I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hE_cont_t : ∀ x : ℝ, ContinuousOn (fun τ => E τ x) (Ioi 0) := by
    intro x
    dsimp only [E]
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).mul continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun τ hτ => mul_ne_zero (by norm_num) (ne_of_gt hτ))
  have hE_cont_x : ∀ t : ℝ, Continuous (fun y => E t y) := by
    intro t; dsimp only [E]; fun_prop
  have hR_cont_t : ∀ x : ℝ, ContinuousOn (fun τ => Rfn τ x) (Ioi 0) := by
    intro x
    exact (continuousOn_poschlTellerR_joint m hm z).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun τ hτ => ⟨hτ, trivial⟩)
  have hR_cont_x : ∀ t : ℝ, 0 < t → Continuous (fun y => Rfn t y) := by
    intro t ht
    rw [← continuousOn_univ]
    exact (continuousOn_poschlTellerR_joint m hm z).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht, trivial⟩)
  refine ⟨Gt, Gx, Gxx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Rt : HasDerivAt (fun τ : ℝ => Rfn τ x) (Rt_fn t x) t := by
      have hlin : HasDerivAt (fun τ : ℝ => (m : ℝ) ^ 2 * τ) ((m : ℝ) ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul ((m : ℝ) ^ 2)
      have hR := HasDerivAt.scomp t (hasDerivAt_poschlTellerR_t hm2t_pos (w x)) hlin
      rw [Complex.real_smul, sqrt_I_mul_sq_nat htp.le] at hR
      refine hR.congr_deriv ?_
      dsimp only [Rt_fn, Rfn, S]
      push_cast; ring
    have hd_Kt : HasDerivAt (fun τ : ℝ => K τ x) (Kt_fn t x) t := by
      simpa only [K, Kt_fn, Qfn, Rfn] using hd_Rt.const_mul (Qfn x * poschlTellerQ l m z)
    exact (hasDerivAt_quadPhase_t htp x z).fun_mul hd_Kt
  · intro x
    rw [timeInterval_eq_Ioi]
    have h1 : ContinuousOn
        (fun τ : ℝ => Complex.I * (1 + (w x) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)) * Rfn τ x)
        (Ioi 0) := by
      refine (continuousOn_const.mul (continuousOn_const.add ?_)).mul (hR_cont_t x)
      refine continuousOn_const.div ?_ fun τ hτ => ?_
      · exact continuousOn_const.mul
          ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).pow 2)
      · exact mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hm_ne)
            (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))))
    have h2 : ContinuousOn
        (fun τ : ℝ => (w x) * Complex.sinh (w x) / (((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ)))
        (Ioi 0) := by
      refine continuousOn_const.div ?_ fun τ hτ => ?_
      · exact (continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          (continuousOn_const.mul hS_cont)
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm_ne)
          (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))) (mul_ne_zero hm_ne (hS_ne τ hτ))
    have h3 : ContinuousOn
        (fun τ : ℝ => 2 * Complex.I * Complex.cosh (w x) / ((m : ℂ) * S τ)) (Ioi 0) :=
      continuousOn_const.div (continuousOn_const.mul hS_cont)
        fun τ hτ => mul_ne_zero hm_ne (hS_ne τ hτ)
    have hRt_cont : ContinuousOn (fun τ => Rt_fn τ x) (Ioi 0) :=
      continuousOn_const.mul ((h1.add h2).add h3)
    have hEt_fac : ContinuousOn
        (fun τ : ℝ => -Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (τ : ℂ) ^ 2)) (Ioi 0) :=
      continuousOn_const.div
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))
        fun τ hτ => mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)))
    dsimp only [Gt, K, Kt_fn]
    exact ((hEt_fac.mul (hE_cont_t x)).mul (continuousOn_const.mul (hR_cont_t x))).add
      ((hE_cont_t x).mul (continuousOn_const.mul hRt_cont))
  · intro t ht x
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Q : HasDerivAt Qfn (Q'fn x) x := by
      have h0 := (hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain x)).comp_ofReal
      dsimp only [Q'fn, Qfn]; rwa [h0.deriv]
    have hd_R : HasDerivAt (fun y => Rfn t y) (Rx_fn t x) x := by
      have hw_d : HasDerivAt w (-(m : ℂ)) x := by
        have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
        exact (h1.const_mul (m : ℂ)).congr_deriv (by ring)
      have hRz := (hasDerivAt_poschlTellerR_z hm2t_pos (w x)).comp x hw_d
      rw [sqrt_I_mul_sq_nat htp.le] at hRz
      refine hRz.congr_deriv ?_
      dsimp only [Rx_fn, Rfn, S]; push_cast; ring
    have hd_K : HasDerivAt (fun y => K t y) (Kx_fn t x) x := by
      have h1 := (hd_Q.fun_mul hd_R).const_mul (poschlTellerQ l m z)
      have hfn : (fun u : ℝ => poschlTellerQ l m z * (Qfn u * Rfn t u)) = fun u : ℝ => K t u := by
        ext u; dsimp only [K, Qfn, Rfn]; ring
      rwa [hfn] at h1
    exact (hasDerivAt_quadPhase_x t x z).fun_mul hd_K
  · intro t ht
    have htp : 0 < t := ht_pos t ht
    apply Continuous.continuousOn
    have hQ : Continuous Qfn := continuous_poschlTellerQ_real l m
    have hQ' : Continuous Q'fn := continuous_deriv_poschlTellerQ_real l m
    have hR : Continuous (fun y => Rfn t y) := hR_cont_x t htp
    have hw_c : Continuous w := by dsimp only [w]; fun_prop
    have hRx : Continuous (fun y => Rx_fn t y) := by
      dsimp only [Rx_fn]
      exact continuous_const.mul
        (((hw_c.div_const _).mul hR).sub (continuous_const.mul (Complex.continuous_sinh.comp hw_c)))
    have hKx : Continuous (fun y => Kx_fn t y) :=
      continuous_const.mul ((hQ'.mul hR).add (hQ.mul hRx))
    have hK : Continuous (fun y => K t y) :=
      (hQ.mul continuous_const).mul hR
    have hθ' : Continuous (fun y => θ' t y) := by dsimp only [θ']; fun_prop
    exact ((hθ'.mul (hE_cont_x t)).mul hK).add ((hE_cont_x t).mul hKx)
  · intro t ht x
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Q : HasDerivAt Qfn (Q'fn x) x := by
      have h0 := (hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain x)).comp_ofReal
      dsimp only [Q'fn, Qfn]; rwa [h0.deriv]
    have hd_Q2 : HasDerivAt Q'fn (Q''fn x) x := hasDerivAt_poschlTellerQ_real_second l m x
    have hw_d : HasDerivAt w (-(m : ℂ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
      exact (h1.const_mul (m : ℂ)).congr_deriv (by ring)
    have hd_R : HasDerivAt (fun y => Rfn t y) (Rx_fn t x) x := by
      have hRz := (hasDerivAt_poschlTellerR_z hm2t_pos (w x)).comp x hw_d
      rw [sqrt_I_mul_sq_nat htp.le] at hRz
      refine hRz.congr_deriv ?_
      dsimp only [Rx_fn, Rfn, S]; push_cast; ring
    have hd_R2 : HasDerivAt (fun y => Rx_fn t y) (Rxx_fn t x) x := by
      have h1 := (hw_d.div_const (2 * Complex.I * ((m : ℂ) ^ 2 * (t : ℂ)))).fun_mul hd_R
      have h2 : HasDerivAt (fun y => Complex.sinh (w y)) (-(m : ℂ) * Complex.cosh (w x)) x :=
        ((Complex.hasDerivAt_sinh (w x)).comp x hw_d).congr_deriv (by ring)
      exact (h1.sub (h2.const_mul (2 / ((m : ℂ) * S t)))).const_mul (-(m : ℂ))
    have hd_K : HasDerivAt (fun y => K t y) (Kx_fn t x) x := by
      have h1 := (hd_Q.fun_mul hd_R).const_mul (poschlTellerQ l m z)
      have hfn : (fun u : ℝ => poschlTellerQ l m z * (Qfn u * Rfn t u)) = fun u : ℝ => K t u := by
        ext u; dsimp only [K, Qfn, Rfn]; ring
      rwa [hfn] at h1
    have hd_K2 : HasDerivAt (fun y => Kx_fn t y) (Kxx_fn t x) x :=
      ((hd_Q2.fun_mul hd_R).add (hd_Q.fun_mul hd_R2)).const_mul (poschlTellerQ l m z)
    have hd_θ' : HasDerivAt (fun y => θ' t y) (2 * Complex.I * ((1 / (4 * t) : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
      exact (h1.const_mul (-2 * Complex.I * ((1 / (4 * t) : ℝ) : ℂ))).congr_deriv (by ring)
    have hd_E : HasDerivAt (fun y => E t y) (θ' t x * E t x) x := hasDerivAt_quadPhase_x t x z
    exact ((hd_θ'.fun_mul hd_E).fun_mul hd_K).add (hd_E.fun_mul hd_K2)
  · intro t ht
    have htp : 0 < t := ht_pos t ht
    apply Continuous.continuousOn
    have hQ : Continuous Qfn := continuous_poschlTellerQ_real l m
    have hQ' : Continuous Q'fn := continuous_deriv_poschlTellerQ_real l m
    have hQ'' : Continuous Q''fn := by
      dsimp only [Q''fn]
      refine (Continuous.neg ?_).mul hQ
      refine (continuous_const.div ?_
        (fun y => pow_ne_zero 2 (ofReal_mem_poschlTellerDomain y))).sub continuous_const
      exact (Complex.continuous_cosh.comp Complex.continuous_ofReal).pow 2
    have hR : Continuous (fun y => Rfn t y) := hR_cont_x t htp
    have hw_c : Continuous w := by dsimp only [w]; fun_prop
    have hRx : Continuous (fun y => Rx_fn t y) := by
      dsimp only [Rx_fn]
      exact continuous_const.mul
        (((hw_c.div_const _).mul hR).sub (continuous_const.mul (Complex.continuous_sinh.comp hw_c)))
    have hRxx : Continuous (fun y => Rxx_fn t y) := by
      dsimp only [Rxx_fn]
      exact continuous_const.mul
        (((continuous_const.mul hR).add ((hw_c.div_const _).mul hRx)).sub
          (continuous_const.mul (continuous_const.mul (Complex.continuous_cosh.comp hw_c))))
    have hKx : Continuous (fun y => Kx_fn t y) :=
      continuous_const.mul ((hQ'.mul hR).add (hQ.mul hRx))
    have hKxx : Continuous (fun y => Kxx_fn t y) :=
      continuous_const.mul (((hQ''.mul hR).add (hQ'.mul hRx)).add ((hQ'.mul hRx).add (hQ.mul hRxx)))
    have hK : Continuous (fun y => K t y) := (hQ.mul continuous_const).mul hR
    have hθ' : Continuous (fun y => θ' t y) := by dsimp only [θ']; fun_prop
    have hE : Continuous (fun y => E t y) := hE_cont_x t
    dsimp only [Gxx]
    exact ((((continuous_const.mul hE).add (hθ'.mul (hθ'.mul hE))).mul hK).add
      ((hθ'.mul hE).mul hKx)).add (((hθ'.mul hE).mul hKx).add (hE.mul hKxx))
  · intro t ht x
    have htp : 0 < t := ht_pos t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
    have hs_ne : Complex.sqrt (Complex.I * (t : ℂ)) ≠ 0 := by
      rw [sqrt_I_mul_ofReal_right htp.le]
      exact mul_ne_zero sqrt_I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htp).ne')
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hcosh_ne : Complex.cosh (x : ℂ) ≠ 0 := ofReal_mem_poschlTellerDomain x
    dsimp only [Gt, Gxx, G_m, E, K, Kt_fn, Kx_fn, Kxx_fn, Rt_fn, Rx_fn, Rxx_fn, S, θ',
      Qfn, Q'fn, Q''fn, Rfn, w, poschlTellerPotential]
    set s : ℂ := Complex.sqrt (Complex.I * (t : ℂ))
    set pi_s : ℂ := (Real.sqrt Real.pi : ℂ)
    set Qx : ℂ := poschlTellerQ l m (x : ℂ)
    set Q'x : ℂ := deriv (fun u : ℝ => poschlTellerQ l m (u : ℂ)) x
    set Qz : ℂ := poschlTellerQ l m z
    set Rm : ℂ := poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))
    set Sh : ℂ := Complex.sinh ((m : ℂ) * (z - (x : ℂ)))
    set Ch : ℂ := Complex.cosh ((m : ℂ) * (z - (x : ℂ)))
    set Ex : ℂ := Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2)
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    have h4I_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [ht_ne, hm_ne, hs_ne, hpi_ne, hcosh_ne, h4I_ne]
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hIsq
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hIsq
    ring_nf
    simp only [show Complex.I ^ 4 = 1 from hI4, show Complex.I ^ 3 = -Complex.I from hI3,
      Complex.I_sq]
    ring

/-- Free-particle base term $G_0(t, x, z) = \frac{1}{2\sqrt{i\pi t}} e^{i(z-x)^2/(4t)}$ satisfies
$(i \partial_t + \partial_x^2) G_0 = 0$. -/
private lemma poschlTeller_zero_mode_pde (z : ℂ) :
    let E : ℝ → ℝ → ℂ := fun τ y =>
      Complex.exp (Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * (z - (y : ℂ)) ^ 2)
    let c₀ : ℝ → ℂ := fun τ =>
      1 / (2 * (Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)))
    let G₀ : ℝ → ℝ → ℂ := fun τ y => E τ y * c₀ τ
    ∃ Gt Gx Gxx : ℝ → ℝ → ℂ,
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun τ : ℝ => G₀ τ x) (Gt t x) t) ∧
      (∀ x : ℝ, ContinuousOn (fun t : ℝ => Gt t x) (timeInterval ⊤)) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y : ℝ => G₀ t y) (Gx t x) x) ∧
      (∀ t ∈ timeInterval ⊤, ContinuousOn (fun x : ℝ => Gx t x) univ) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y : ℝ => Gx t y) (Gxx t x) x) ∧
      (∀ t ∈ timeInterval ⊤, ContinuousOn (fun x : ℝ => Gxx t x) univ) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, Complex.I * Gt t x + Gxx t x = 0) := by
  intro E c₀ G₀
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by rwa [timeInterval_eq_Ioi] at ht
  let c₀' : ℝ → ℂ := fun τ => -c₀ τ / (2 * (τ : ℂ))
  let θ' : ℝ → ℝ → ℂ := fun τ y => -2 * Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * (z - (y : ℂ))
  let Gt : ℝ → ℝ → ℂ := fun τ y =>
    ((-Complex.I * (z - (y : ℂ)) ^ 2 / (4 * (τ : ℂ) ^ 2)) * E τ y) * c₀ τ + E τ y * c₀' τ
  let Gx : ℝ → ℝ → ℂ := fun τ y => (θ' τ y * E τ y) * c₀ τ
  let Gxx : ℝ → ℝ → ℂ := fun τ y =>
    (2 * Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * E τ y + θ' τ y * (θ' τ y * E τ y)) * c₀ τ
  have hc₀_deriv : ∀ t ∈ timeInterval ⊤, HasDerivAt c₀ (c₀' t) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
    have hs_ne : Complex.sqrt (Complex.I * (t : ℂ)) ≠ 0 := by
      rw [sqrt_I_mul_ofReal_right htp.le]
      exact mul_ne_zero sqrt_I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htp).ne')
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hd_den : HasDerivAt
        (fun τ : ℝ => 2 * (Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)))
        (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ) / (t : ℂ)) t := by
      refine (((hasDerivAt_sqrt_I_mul htp).mul_const _).const_mul 2).congr_deriv ?_
      field_simp [ht_ne]
    refine ((hasDerivAt_const t (1 : ℂ)).div hd_den
      (mul_ne_zero two_ne_zero (mul_ne_zero hs_ne hpi_ne))).congr_deriv ?_
    dsimp only [c₀', c₀]
    field_simp [ht_ne, hs_ne, hpi_ne]
    ring
  have hc₀_cont : ContinuousOn c₀ (Ioi 0) := by
    refine continuousOn_const.div (continuousOn_const.mul ?_) fun τ hτ => ?_
    · have heq : EqOn (fun τ : ℝ => Complex.sqrt (Complex.I * Real.pi) * (Real.sqrt τ : ℂ))
          (fun τ : ℝ => Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)) (Ioi 0) :=
        fun τ hτ => (sqrt_I_mul_pi_eq hτ.le).symm
      exact ((continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_sqrt)).continuousOn).congr
        (fun τ hτ => (heq hτ).symm)
    · rw [sqrt_I_mul_ofReal_right hτ.le]
      exact mul_ne_zero two_ne_zero
        (mul_ne_zero
          (mul_ne_zero sqrt_I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'))
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
  refine ⟨Gt, Gx, Gxx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (hasDerivAt_quadPhase_t (ht_pos t ht) x z).fun_mul (hc₀_deriv t ht)
  · intro x
    rw [timeInterval_eq_Ioi]
    have hE_c : ContinuousOn (fun τ => E τ x) (Ioi 0) := by
      dsimp only [E]
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine (continuousOn_const.mul ?_).mul continuousOn_const
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun τ hτ => mul_ne_zero (by norm_num) (ne_of_gt hτ))
    have hc₀'_c : ContinuousOn c₀' (Ioi 0) :=
      hc₀_cont.neg.div (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
        fun τ hτ => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ))
    have h1 : ContinuousOn
        (fun τ : ℝ => -Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (τ : ℂ) ^ 2)) (Ioi 0) :=
      continuousOn_const.div
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2))
        fun τ hτ => mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)))
    dsimp only [Gt]
    exact ((h1.mul hE_c).mul hc₀_cont).add (hE_c.mul hc₀'_c)
  · intro t _ x
    exact (hasDerivAt_quadPhase_x t x z).mul_const (c₀ t)
  · intro t _
    apply Continuous.continuousOn
    dsimp only [Gx, θ', E]
    fun_prop
  · intro t _ x
    have hd_θ' : HasDerivAt (fun y => θ' t y) (2 * Complex.I * ((1 / (4 * t) : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
      exact (h1.const_mul (-2 * Complex.I * ((1 / (4 * t) : ℝ) : ℂ))).congr_deriv (by ring)
    exact ((hd_θ'.fun_mul (hasDerivAt_quadPhase_x t x z)).mul_const (c₀ t))
  · intro t _
    apply Continuous.continuousOn
    dsimp only [Gxx, θ', E]
    fun_prop
  · intro t ht x
    have htp : 0 < t := ht_pos t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
    dsimp only [Gt, Gxx, c₀', θ']
    push_cast
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hIsq
    field_simp [ht_ne]
    ring_nf

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℂ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert b s' hb ih =>
    have hb' := hf b (Finset.mem_insert_self b s')
    have hs' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (hb'.add hs').congr fun a _ => ?_
    simp [Finset.sum_insert hb]

/-- **Pöschl–Teller Schrödinger PDE** (`main.tex:1086-1091`):
For every $l \in \mathbb{N}$ and every $z \in \mathrm{poschlTellerDomain}$, the Green's function
$(t, x) \mapsto \mathrm{poschlTellerGreen}\,l\,t\,x\,z$ belongs to $\mathrm{AC}_{1,2}((0, \infty)
\times \mathbb{R})$ and satisfies
$$i \frac{\partial}{\partial t} G(t, x, z) =
  \Big(-\frac{\partial^2}{\partial x^2} - \frac{l(l+1)}{\cosh^2(x)}\Big) G(t, x, z)$$
for all $t > 0$ and $x \in \mathbb{R}$. -/
theorem poschlTeller_isSchrodingerPDE (l : ℕ) {z : ℂ} (hz : z ∈ poschlTellerDomain) :
    IsSchrodingerPDE ⊤ (poschlTellerPotential l) (fun t x => poschlTellerGreen l t x z) := by
  let E : ℝ → ℝ → ℂ := fun τ y =>
    Complex.exp (Complex.I * ((1 / (4 * τ) : ℝ) : ℂ) * (z - (y : ℂ)) ^ 2)
  let c₀ : ℝ → ℂ := fun τ =>
    1 / (2 * (Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)))
  let G₀ : ℝ → ℝ → ℂ := fun τ y => E τ y * c₀ τ
  let w_coeff : ℕ → ℂ := fun m =>
    (((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ)))
  let G_m : ℕ → ℝ → ℝ → ℂ := fun m τ y =>
    E τ y * (poschlTellerQ l m (y : ℂ) * poschlTellerQ l m z *
      poschlTellerR ((m : ℝ) ^ 2 * τ) ((m : ℂ) * (z - (y : ℂ))))
  obtain ⟨Gt₀, Gx₀, Gxx₀, hdt₀, hdt₀_c, hdx₀, hdx₀_c, hdxx₀, hdxx₀_c, hpde₀⟩ :=
    poschlTeller_zero_mode_pde z
  choose Gt_m Gx_m Gxx_m hdt_m hdt_mc hdx_m hdx_mc hdxx_m hdxx_mc hpde_m using
    fun (m : {k : ℕ // k ∈ Finset.Icc 1 l}) =>
      poschlTeller_mode_pde l m.1 (Finset.mem_Icc.mp m.2).1 z
  let S_idx : Finset {k : ℕ // k ∈ Finset.Icc 1 l} := (Finset.Icc 1 l).attach
  let Gt : ℝ → ℝ → ℂ := fun t x =>
    Gt₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * Gt_m m t x
  let Gx : ℝ → ℝ → ℂ := fun t x =>
    Gx₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * Gx_m m t x
  let Gxx : ℝ → ℝ → ℂ := fun t x =>
    Gxx₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * Gxx_m m t x
  have hGreen_eq : ∀ t x : ℝ,
      poschlTellerGreen l t x z = G₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 t x := by
    intro t x
    rw [poschlTellerGreen_def, poschlTellerGtilde_def, mul_add, Finset.mul_sum]
    dsimp only [G₀, S_idx, w_coeff, G_m, E, c₀]
    congr 1
    rw [← Finset.sum_attach (Finset.Icc 1 l)]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hdt_all : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ,
      HasDerivAt (fun s => poschlTellerGreen l s x z) (Gt t x) t := by
    intro t ht x
    have hfn : (fun s => poschlTellerGreen l s x z) =
        fun s => G₀ s x + ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 s x :=
      funext fun s => hGreen_eq s x
    rw [hfn]
    exact (hdt₀ t ht x).add (HasDerivAt.fun_sum fun m _ => (hdt_m m t ht x).const_mul (w_coeff m.1))
  have hdx_all : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ,
      HasDerivAt (fun y => poschlTellerGreen l t y z) (Gx t x) x := by
    intro t ht x
    have hfn : (fun y => poschlTellerGreen l t y z) =
        fun y => G₀ t y + ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 t y :=
      funext fun y => hGreen_eq t y
    rw [hfn]
    exact (hdx₀ t ht x).add (HasDerivAt.fun_sum fun m _ => (hdx_m m t ht x).const_mul (w_coeff m.1))
  have hdxx_all : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ,
      HasDerivAt (fun y => Gx t y) (Gxx t x) x := by
    intro t ht x
    exact (hdxx₀ t ht x).add
      (HasDerivAt.fun_sum fun m _ => (hdxx_m m t ht x).const_mul (w_coeff m.1))
  have hdt_cont : ∀ x : ℝ, ContinuousOn (fun t => Gt t x) (timeInterval ⊤) := by
    intro x
    exact (hdt₀_c x).add
      (continuousOn_sum_finset fun m _ => continuousOn_const.mul (hdt_mc m x))
  have hdx_cont : ∀ t ∈ timeInterval ⊤, ContinuousOn (fun x => Gx t x) univ := by
    intro t ht
    exact (hdx₀_c t ht).add
      (continuousOn_sum_finset fun m _ => continuousOn_const.mul (hdx_mc m t ht))
  have hdxx_cont : ∀ t ∈ timeInterval ⊤, ContinuousOn (fun x => Gxx t x) univ := by
    intro t ht
    exact (hdxx₀_c t ht).add
      (continuousOn_sum_finset fun m _ => continuousOn_const.mul (hdxx_mc m t ht))
  refine ⟨⟨fun x => IsAbsContOn.of_hasDerivAt_continuousOn
      (isOpen_timeInterval ⊤).measurableSet (convex_timeInterval ⊤)
      (fun t ht => hdt_all t ht x) (hdt_cont x),
    fun t ht => IsAbsContOn.of_hasDerivAt_continuousOn
      MeasurableSet.univ convex_univ (fun x _ => hdx_all t ht x) (hdx_cont t ht),
    fun t ht => ?_⟩, ?_⟩
  · have heq : (fun y => deriv (fun w => poschlTellerGreen l t w z) y) = Gx t :=
      funext fun y => (hdx_all t ht y).deriv
    rw [heq]
    exact IsAbsContOn.of_hasDerivAt_continuousOn
      MeasurableSet.univ convex_univ (fun x _ => hdxx_all t ht x) (hdxx_cont t ht)
  · rw [ae_restrict_iff' ((isOpen_timeInterval ⊤).prod isOpen_univ).measurableSet]
    refine Filter.Eventually.of_forall fun ⟨t, x⟩ ⟨ht, _⟩ => ?_
    have heq : (fun y => deriv (fun w => poschlTellerGreen l t w z) y) = Gx t :=
      funext fun y => (hdx_all t ht y).deriv
    have h2 : deriv (deriv (fun y => poschlTellerGreen l t y z)) x = Gxx t x := by
      change deriv (fun y => deriv (fun w => poschlTellerGreen l t w z) y) x = Gxx t x
      rw [heq]
      exact (hdxx_all t ht x).deriv
    dsimp only
    rw [(hdt_all t ht x).deriv, h2, hGreen_eq t x]
    have hsum_pde :
        Complex.I * Gt t x + Gxx t x -
            poschlTellerPotential l t x * (G₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 t x) =
          (Complex.I * Gt₀ t x + Gxx₀ t x) - poschlTellerPotential l t x * G₀ t x +
            ∑ m ∈ S_idx, w_coeff m.1 *
              (Complex.I * Gt_m m t x + Gxx_m m t x -
                poschlTellerPotential l t x * G_m m.1 t x) := by
      dsimp only [Gt, Gxx]
      have hm1 : Complex.I * ∑ m ∈ S_idx, w_coeff m.1 * Gt_m m t x =
          ∑ m ∈ S_idx, Complex.I * (w_coeff m.1 * Gt_m m t x) := Finset.mul_sum _ _ _
      have hm2 :
          poschlTellerPotential l t x * ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 t x =
          ∑ m ∈ S_idx, poschlTellerPotential l t x * (w_coeff m.1 * G_m m.1 t x) :=
        Finset.mul_sum _ _ _
      have h1 : ∑ m ∈ S_idx, Complex.I * (w_coeff m.1 * Gt_m m t x) +
            ∑ m ∈ S_idx, w_coeff m.1 * Gxx_m m t x -
            ∑ m ∈ S_idx, poschlTellerPotential l t x * (w_coeff m.1 * G_m m.1 t x) =
          ∑ m ∈ S_idx, w_coeff m.1 *
            (Complex.I * Gt_m m t x + Gxx_m m t x - poschlTellerPotential l t x * G_m m.1 t x) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      linear_combination hm1 - hm2 + h1
    have h_zero := hpde₀ t ht x
    have h_modes :
        ∑ m ∈ S_idx, w_coeff m.1 *
            (Complex.I * Gt_m m t x + Gxx_m m t x - poschlTellerPotential l t x * G_m m.1 t x) =
          (2 / (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) * E t x *
            ∑ k ∈ Finset.Icc 1 l,
              (((k * (l - k).factorial : ℕ) : ℂ) / (((l + k).factorial : ℕ) : ℂ)) *
                poschlTellerQ l k z *
                (deriv (fun u : ℝ => poschlTellerQ l k (u : ℂ)) x *
                    Complex.sinh ((k : ℂ) * (z - (x : ℂ))) -
                  (k : ℂ) * poschlTellerQ l k (x : ℂ) *
                    Complex.cosh ((k : ℂ) * (z - (x : ℂ)))) := by
      have hcongr : ∑ m ∈ S_idx, w_coeff m.1 *
            (Complex.I * Gt_m m t x + Gxx_m m t x - poschlTellerPotential l t x * G_m m.1 t x) =
          ∑ m ∈ S_idx,
            (2 / (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) * E t x *
              ((((m.1 * (l - m.1).factorial : ℕ) : ℂ) / (((l + m.1).factorial : ℕ) : ℂ)) *
                poschlTellerQ l m.1 z *
                (deriv (fun u : ℝ => poschlTellerQ l m.1 (u : ℂ)) x *
                    Complex.sinh ((m.1 : ℂ) * (z - (x : ℂ))) -
                  (m.1 : ℂ) * poschlTellerQ l m.1 (x : ℂ) *
                    Complex.cosh ((m.1 : ℂ) * (z - (x : ℂ))))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hpde_m m t ht x]
        dsimp only [w_coeff]
        ring
      rw [hcongr, ← Finset.mul_sum]
      congr 1
      dsimp only [S_idx]
      exact Finset.sum_attach (Finset.Icc 1 l) fun k : ℕ =>
        (((k * (l - k).factorial : ℕ) : ℂ) / (((l + k).factorial : ℕ) : ℂ)) *
          poschlTellerQ l k z *
          (deriv (fun u : ℝ => poschlTellerQ l k (u : ℂ)) x *
              Complex.sinh ((k : ℂ) * (z - (x : ℂ))) -
            (k : ℂ) * poschlTellerQ l k (x : ℂ) *
              Complex.cosh ((k : ℂ) * (z - (x : ℂ))))
    have hbnd := poschlTellerQ_boundary_sum l hz x
    have htotal :
        Complex.I * Gt t x + Gxx t x -
            poschlTellerPotential l t x * (G₀ t x + ∑ m ∈ S_idx, w_coeff m.1 * G_m m.1 t x) =
          0 := by
      rw [hsum_pde, h_zero, zero_sub, h_modes, hbnd]
      dsimp only [G₀, c₀, poschlTellerPotential]
      push_cast
      ring
    linear_combination htotal

end Papers.arxiv_2102_11795
