module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905v1,
   https://arxiv.org/abs/2104.01905. Original paper copyright © Vilnius University, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.ParticularCases
public import Papers.arxiv_2104_01905.TrigAndHyp

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical Applications and Coordinate-Free Forms in 3D Clifford Algebras

Formalizes Subsection 8.1 and Section 9 of Dargys and Acus (`arXiv:2104.01905v1`):
- **Subsection 8.1 (`Eqs. (8.1)–(8.8)`, Sec. 8.1 prose & Fig. 1)**: Rotating-frame solution of the
  time-dependent Pauli–Schrödinger equation in `Cl(3, 0)` for
  `B₀ e₃ + B₁ (e₁ cos ωt + σ e₂ sin ωt)`, repaired `Eqs. (8.5)–(8.7)`, transition probability
  `P_↓(t)` (`Eq. (8.8)`), Rabi resonance (Sec. 8.1 prose), and clockwise vs. anticlockwise resonance
  asymmetry (Fig. 1).
- **Section 9 (`Eqs. (9.1)–(9.3)`)**: Complex scalars `H²`, `(H*)²` with `H² (H*)² = |c|²`,
  coordinate-free `Cl(3, 0)` forms (repaired `Eq. (9.2)`), and repaired coordinate-free `Cl(0, 3)`
  formulas for `a₊²` and `a₋²` (`Eq. (9.3)`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 0. Private Algebraic and Trigonometric Helpers -/

private lemma mkMV_congr {p q : ℕ} {hpq : p + q = 3}
    {a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ : ℝ}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃)
    (h₁₂ : a₁₂ = b₁₂) (h₁₃ : a₁₃ = b₁₃) (h₂₃ : a₂₃ = b₂₃) (h₁₂₃ : a₁₂₃ = b₁₂₃) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      mkMV p q hpq b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ := by
  subst h₀ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ h₁₂₃; rfl

private lemma algebraMap_eq_mkMV (p q : ℕ) (hpq : p + q = 3) (r : ℝ) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r =
      mkMV p q hpq r 0 0 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₁_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq = mkMV p q hpq 0 1 0 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₂_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq = mkMV p q hpq 0 0 1 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₃_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq = mkMV p q hpq 0 0 0 1 0 0 0 0 := by simp [mkMV_def]
private lemma e₁₂_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq = mkMV p q hpq 0 0 0 0 1 0 0 0 := by simp [mkMV_def]
private lemma e₁₃_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq = mkMV p q hpq 0 0 0 0 0 1 0 0 := by simp [mkMV_def]
private lemma e₂₃_eq_mkMV (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq = mkMV p q hpq 0 0 0 0 0 0 1 0 := by simp [mkMV_def]

private lemma sinc_abs (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sinc_neg]

private lemma cos_sigma_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (θ : ℝ) :
    Real.cos (σ * θ) = Real.cos θ := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma sin_sigma_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (θ : ℝ) :
    Real.sin (σ * θ) ^ 2 = Real.sin θ ^ 2 := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma exp_bivector12_cl30 (r : ℝ) :
    NormedSpace.exp (r • e₁₂ 3 0 rfl) = Real.cos r • 1 + Real.sin r • e₁₂ 3 0 rfl := by
  have he : r • e₁₂ 3 0 rfl = mkMV 3 0 rfl 0 0 0 0 r 0 0 0 := by
    rw [e₁₂_eq_mkMV, mkMV_smul]; simp only [mul_zero, mul_one]
  have hexp := exp_bivector_cl30_sinc r 0 0; dsimp only at hexp
  rw [show r ^ 2 + 0 ^ 2 + 0 ^ 2 = r ^ 2 by ring, Real.sqrt_sq_eq_abs, Real.cos_abs, sinc_abs,
    ← he, smul_smul, mul_comm (Real.sinc r) r, mul_real_sinc] at hexp
  exact hexp

private lemma bivector_exp_mul_reversion (a₁₂ a₁₃ a₂₃ : ℝ) :
    let E := NormedSpace.exp (mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)
    E * reversion E = 1 := by
  dsimp only
  have hexp := exp_bivector_cl30_sinc a₁₂ a₁₃ a₂₃
  have hneg := exp_bivector_cl30_sinc (-a₁₂) (-a₁₃) (-a₂₃)
  dsimp only at hexp hneg
  rw [show (-a₁₂) ^ 2 + (-a₁₃) ^ 2 + (-a₂₃) ^ 2 = a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 by ring] at hneg
  have hrev : reversion (NormedSpace.exp (mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)) =
      NormedSpace.exp (-(mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)) := by
    rw [hexp, mkMV_neg, neg_zero, hneg, ← mkMV_one 3 0 rfl]
    simp only [mkMV_smul, mkMV_add, mul_zero, mul_one, mul_neg, add_zero, zero_add]
    rw [reversion_mkMV, neg_zero]
  rw [hrev]; exact exp_mul_exp_neg_clifford _

/-! ### 1. Rotating Magnetic Field, Spin Rotor, and Pauli–Schrödinger Solution (`Sec. 8.1`) -/

/-- Time-dependent magnetic field `B(t) = B₀ e₃ + B₁ (e₁ cos(ω t) + σ e₂ sin(ω t))` (`Eq. (8.1)`),
where `σ = -1` gives clockwise and `σ = 1` anticlockwise rotation in the `e₁₂` plane. -/
noncomputable def magneticField (B0 B1 ω σ t : ℝ) : CliffordAlgebra (realCliffordForm 3 0) :=
  B0 • e₃ 3 0 rfl +
    B1 • (Real.cos (ω * t) • e₁ 3 0 rfl + (σ * Real.sin (ω * t)) • e₂ 3 0 rfl)

theorem magneticField_def (B0 B1 ω σ t : ℝ) :
    magneticField B0 B1 ω σ t =
      B0 • e₃ 3 0 rfl +
        B1 • (Real.cos (ω * t) • e₁ 3 0 rfl + (σ * Real.sin (ω * t)) • e₂ 3 0 rfl) := by
  unfold magneticField; rfl

private lemma magneticField_eq_mkMV (B0 B1 ω σ t : ℝ) :
    magneticField B0 B1 ω σ t =
      mkMV 3 0 rfl 0 (B1 * Real.cos (ω * t)) (B1 * (σ * Real.sin (ω * t))) B0 0 0 0 0 := by
  rw [magneticField_def, e₁_eq_mkMV, e₂_eq_mkMV, e₃_eq_mkMV]; simp only [mkMV_smul, mkMV_add]
  apply mkMV_congr <;> ring

/-- Rotating-frame spin rotor `S(t) = exp((-σ * ω * t / 2) • e₁₂)` in `Cl(3, 0)` (`Sec. 8.1`). -/
noncomputable def spinRotor (ω σ t : ℝ) : CliffordAlgebra (realCliffordForm 3 0) :=
  NormedSpace.exp ((-σ * ω * t / 2) • e₁₂ 3 0 rfl)

theorem spinRotor_def (ω σ t : ℝ) :
    spinRotor ω σ t = NormedSpace.exp ((-σ * ω * t / 2) • e₁₂ 3 0 rfl) := by
  unfold spinRotor; rfl

/-- Trigonometric expansion `S(t) = cos(σ ω t / 2) - sin(σ ω t / 2) e₁₂` (`Sec. 8.1`). -/
theorem spinRotor_eq_cos_sin (ω σ t : ℝ) :
    spinRotor ω σ t =
      Real.cos (σ * ω * t / 2) • 1 - Real.sin (σ * ω * t / 2) • e₁₂ 3 0 rfl := by
  rw [spinRotor_def, show (-σ * ω * t / 2) • e₁₂ 3 0 rfl =
      (-(σ * ω * t / 2)) • e₁₂ 3 0 rfl by congr 1; ring,
    exp_bivector12_cl30, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]

@[simp]
theorem spinRotor_zero (ω σ : ℝ) : spinRotor ω σ 0 = 1 := by simp [spinRotor_eq_cos_sin]

private lemma spinRotor_eq_mkMV (ω σ t : ℝ) :
    spinRotor ω σ t =
      mkMV 3 0 rfl (Real.cos (σ * ω * t / 2)) 0 0 0 (-Real.sin (σ * ω * t / 2)) 0 0 0 := by
  rw [spinRotor_eq_cos_sin, sub_eq_add_neg, ← neg_smul, ← mkMV_one 3 0 rfl, e₁₂_eq_mkMV]
  simp only [mkMV_smul, mkMV_add, mul_zero, mul_one, add_zero, zero_add]

/-- Reversed spin rotor `S̃(t) = cos(σ ω t / 2) + sin(σ ω t / 2) e₁₂` (`Sec. 8.1`). -/
theorem reversion_spinRotor (ω σ t : ℝ) :
    reversion (spinRotor ω σ t) =
      Real.cos (σ * ω * t / 2) • 1 + Real.sin (σ * ω * t / 2) • e₁₂ 3 0 rfl := by
  rw [spinRotor_eq_mkMV, reversion_mkMV, ← mkMV_one 3 0 rfl, e₁₂_eq_mkMV]
  simp only [mkMV_smul, mkMV_add, mul_zero, mul_one, neg_neg, neg_zero, add_zero, zero_add]

private lemma reversion_spinRotor_eq_exp (ω σ t : ℝ) :
    reversion (spinRotor ω σ t) = NormedSpace.exp ((σ * ω * t / 2) • e₁₂ 3 0 rfl) := by
  rw [reversion_spinRotor, exp_bivector12_cl30]

/-- Right-unitarity `S(t) * S̃(t) = 1` of the spin rotor. -/
theorem spinRotor_mul_rev (ω σ t : ℝ) :
    spinRotor ω σ t * reversion (spinRotor ω σ t) = 1 := by
  rw [reversion_spinRotor_eq_exp, spinRotor_def, show (σ * ω * t / 2) • e₁₂ 3 0 rfl =
      -((-σ * ω * t / 2) • e₁₂ 3 0 rfl) by rw [← neg_smul]; congr 1; ring]
  exact exp_mul_exp_neg_clifford _

/-- Left-unitarity `S̃(t) * S(t) = 1` of the spin rotor. -/
theorem rev_mul_spinRotor (ω σ t : ℝ) :
    reversion (spinRotor ω σ t) * spinRotor ω σ t = 1 := by
  rw [reversion_spinRotor_eq_exp, spinRotor_def, show (σ * ω * t / 2) • e₁₂ 3 0 rfl =
      -((-σ * ω * t / 2) • e₁₂ 3 0 rfl) by rw [← neg_smul]; congr 1; ring]
  exact exp_neg_mul_exp_clifford _

/-- Derivative `dS/dt = (-σ ω / 2) • (e₁₂ * S(t))` of the spin rotor (`Sec. 8.1`). -/
theorem hasDerivAt_spinRotor (ω σ t : ℝ) :
    HasDerivAt (spinRotor ω σ) ((-σ * ω / 2) • (e₁₂ 3 0 rfl * spinRotor ω σ t)) t := by
  have hfun : spinRotor ω σ = fun s => NormedSpace.exp (s • ((-σ * ω / 2) • e₁₂ 3 0 rfl)) :=
    funext fun s => by rw [spinRotor_def, smul_smul]; congr 1; ring
  rw [hfun]
  simpa only [smul_mul_assoc] using hasDerivAt_exp_smul_clifford ((-σ * ω / 2) • e₁₂ 3 0 rfl) t

/-- Derivative `dS̃/dt = (σ ω / 2) • (e₁₂ * S̃(t))` of the reversed spin rotor (`Eq. (8.3)`). -/
theorem hasDerivAt_reversion_spinRotor (ω σ t : ℝ) :
    HasDerivAt (fun s => reversion (spinRotor ω σ s))
      ((σ * ω / 2) • (e₁₂ 3 0 rfl * reversion (spinRotor ω σ t))) t := by
  have heq : (fun s => reversion (spinRotor ω σ s)) =
      fun s => NormedSpace.exp (s • ((σ * ω / 2) • e₁₂ 3 0 rfl)) := funext fun s => by
    rw [reversion_spinRotor_eq_exp, smul_smul]; congr 2; ring
  rw [heq]
  convert hasDerivAt_exp_smul_clifford ((σ * ω / 2) • e₁₂ 3 0 rfl) t using 1
  rw [congrFun heq t, smul_mul_assoc]

/-- Rotating-frame magnetic field transformation `S̃(t) B(t) S(t) = B₁ e₁ + B₀ e₃` when
`σ² = 1` (`Sec. 8.1`). -/
theorem rotatingFrame_magneticField (B0 B1 ω σ t : ℝ) (hσ : σ ^ 2 = 1) :
    reversion (spinRotor ω σ t) * magneticField B0 B1 ω σ t * spinRotor ω σ t =
      B1 • e₁ 3 0 rfl + B0 • e₃ 3 0 rfl := by
  rw [reversion_spinRotor, ← mkMV_one 3 0 rfl, e₁₂_eq_mkMV, magneticField_eq_mkMV,
    spinRotor_eq_mkMV, e₁_eq_mkMV, e₃_eq_mkMV]
  simp only [mkMV_smul, mkMV_add, mkMV_mul, sigWeight_30]
  set θ : ℝ := σ * ω * t / 2
  have hc2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (ω * t) := by
    rw [← Real.cos_two_mul', show 2 * θ = σ * (ω * t) by ring, cos_sigma_eq hσ]
  have hs2 : 2 * Real.sin θ * Real.cos θ = σ * Real.sin (ω * t) := by
    rw [show 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) by rw [Real.sin_two_mul],
      show 2 * θ = σ * (ω * t) by ring]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
  apply mkMV_congr
  · ring
  · calc _ = B1 * (Real.cos (ω * t) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
          (σ * Real.sin (ω * t)) * (2 * Real.sin θ * Real.cos θ)) := by ring
      _ = B1 * (Real.cos (ω * t) ^ 2 + σ ^ 2 * Real.sin (ω * t) ^ 2) := by rw [hc2, hs2]; ring
      _ = B1 * 1 + B0 * 0 := by rw [hσ, one_mul, Real.cos_sq_add_sin_sq]; ring
  · calc _ = B1 * ((σ * Real.sin (ω * t)) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
          Real.cos (ω * t) * (2 * Real.sin θ * Real.cos θ)) := by ring
      _ = B1 * 0 + B0 * 0 := by rw [hc2, hs2]; ring
  · calc _ = B0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = B1 * 0 + B0 * 1 := by rw [Real.cos_sq_add_sin_sq]; ring
  all_goals ring

/-- Constant rotating-frame generator `(1 / 2) • ((σ ω + γ B₀) e₁₂ + (γ B₁) e₂₃)`
(`Eq. (8.4)`). -/
noncomputable def rotatingGenerator (B0 B1 γ ω σ : ℝ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  (1 / 2 : ℝ) • ((σ * ω + γ * B0) • e₁₂ 3 0 rfl + (γ * B1) • e₂₃ 3 0 rfl)

theorem rotatingGenerator_def (B0 B1 γ ω σ : ℝ) :
    rotatingGenerator B0 B1 γ ω σ =
      (1 / 2 : ℝ) • ((σ * ω + γ * B0) • e₁₂ 3 0 rfl + (γ * B1) • e₂₃ 3 0 rfl) := by
  unfold rotatingGenerator; rfl

private lemma smul_rotatingGenerator_eq_mkMV (B0 B1 γ ω σ t : ℝ) :
    t • rotatingGenerator B0 B1 γ ω σ =
      mkMV 3 0 rfl 0 0 0 0 ((t / 2) * (σ * ω + γ * B0)) 0 ((t / 2) * (γ * B1)) 0 := by
  rw [rotatingGenerator_def, e₁₂_eq_mkMV, e₂₃_eq_mkMV]; simp only [mkMV_smul, mkMV_add]
  apply mkMV_congr <;> ring

/-- Exact spinor solution `ψ(t) = S(t) exp(t • G) ψ₀` of the Pauli–Schrödinger equation
(repaired `Eq. (8.5)` restoring the time factor `t` inside the exponential). -/
noncomputable def pauliSchrodingerSolution (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  spinRotor ω σ t * NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ) * ψ0

theorem pauliSchrodingerSolution_def (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ) :
    pauliSchrodingerSolution B0 B1 γ ω σ ψ0 t =
      spinRotor ω σ t * NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ) * ψ0 := by
  unfold pauliSchrodingerSolution; rfl

@[simp]
theorem pauliSchrodingerSolution_zero (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) :
    pauliSchrodingerSolution B0 B1 γ ω σ ψ0 0 = ψ0 := by
  rw [pauliSchrodingerSolution_def, spinRotor_zero, zero_smul, NormedSpace.exp_zero, one_mul,
    one_mul]

/-- Rotating-frame Pauli–Schrödinger ODE (`Eq. (8.4)`):
`d(S̃ ψ)/dt = rotatingGenerator B0 B1 γ ω σ * (S̃ ψ)`. -/
theorem hasDerivAt_rotating_pauliSchrodinger (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ) :
    let ψ := pauliSchrodingerSolution B0 B1 γ ω σ ψ0
    HasDerivAt (fun s => reversion (spinRotor ω σ s) * ψ s)
      (rotatingGenerator B0 B1 γ ω σ * (reversion (spinRotor ω σ t) * ψ t)) t := by
  dsimp only
  have hsimp : ∀ s : ℝ, reversion (spinRotor ω σ s) *
      pauliSchrodingerSolution B0 B1 γ ω σ ψ0 s =
      NormedSpace.exp (s • rotatingGenerator B0 B1 γ ω σ) * ψ0 := fun s => by
    rw [pauliSchrodingerSolution_def, mul_assoc, ← mul_assoc (reversion _), rev_mul_spinRotor,
      one_mul]
  simp_rw [hsimp]; rw [← mul_assoc]
  exact (hasDerivAt_exp_smul_clifford (rotatingGenerator B0 B1 γ ω σ) t).mul_const ψ0

private lemma I_mul_e₁_cl30 : pseudoscalarI 3 0 rfl * e₁ 3 0 rfl = e₂₃ 3 0 rfl := by
  rw [show pseudoscalarI 3 0 rfl = mkMV 3 0 rfl 0 0 0 0 0 0 0 1 by simp [mkMV_def],
    e₁_eq_mkMV, e₂₃_eq_mkMV, mkMV_mul]; simp [sigWeight_30]

private lemma I_mul_e₃_cl30 : pseudoscalarI 3 0 rfl * e₃ 3 0 rfl = e₁₂ 3 0 rfl := by
  rw [show pseudoscalarI 3 0 rfl = mkMV 3 0 rfl 0 0 0 0 0 0 0 1 by simp [mkMV_def],
    e₃_eq_mkMV, e₁₂_eq_mkMV, mkMV_mul]; simp [sigWeight_30]

/-- Lab-frame Pauli–Schrödinger ODE (`Eq. (8.2)`): when `σ² = 1`, `pauliSchrodingerSolution`
satisfies `dψ/dt = (1 / 2 * γ) • (I * B(t) * ψ(t))`. -/
theorem hasDerivAt_pauliSchrodingerSolution (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ) (hσ : σ ^ 2 = 1) :
    let ψ := pauliSchrodingerSolution B0 B1 γ ω σ ψ0
    HasDerivAt ψ
      ((1 / 2 * γ) • (pseudoscalarI 3 0 rfl * magneticField B0 B1 ω σ t * ψ t)) t := by
  dsimp only; set G := rotatingGenerator B0 B1 γ ω σ
  have hfun : pauliSchrodingerSolution B0 B1 γ ω σ ψ0 =
      fun s => spinRotor ω σ s * (NormedSpace.exp (s • G) * ψ0) := funext fun s => by
    rw [pauliSchrodingerSolution_def, mul_assoc]
  rw [hfun]
  have hB : magneticField B0 B1 ω σ t * spinRotor ω σ t =
      spinRotor ω σ t * (B1 • e₁ 3 0 rfl + B0 • e₃ 3 0 rfl) := by
    rw [← one_mul (magneticField _ _ _ _ _ * _), ← spinRotor_mul_rev ω σ t]
    simp only [mul_assoc, ← mul_assoc (reversion _), rotatingFrame_magneticField B0 B1 ω σ t hσ]
  have hIB : (1 / 2 * γ) •
      (pseudoscalarI 3 0 rfl * magneticField B0 B1 ω σ t * spinRotor ω σ t) =
      spinRotor ω σ t * ((1 / 2 : ℝ) • ((γ * B0) • e₁₂ 3 0 rfl + (γ * B1) • e₂₃ 3 0 rfl)) := by
    rw [mul_assoc, hB, ← mul_assoc, (pseudoscalarI_commute 3 0 rfl _).eq, mul_assoc, mul_add,
      mul_smul_comm, mul_smul_comm, I_mul_e₁_cl30, I_mul_e₃_cl30, ← mul_smul_comm]
    congr 1; rw [e₁₂_eq_mkMV, e₂₃_eq_mkMV]; simp only [mkMV_smul, mkMV_add]
    apply mkMV_congr <;> ring
  have hcomm12 : spinRotor ω σ t * e₁₂ 3 0 rfl = e₁₂ 3 0 rfl * spinRotor ω σ t := by
    rw [spinRotor_eq_mkMV, e₁₂_eq_mkMV, mkMV_mul, mkMV_mul]; apply mkMV_congr <;> ring
  have hcancel : (-σ * ω / 2) • (e₁₂ 3 0 rfl * spinRotor ω σ t) + spinRotor ω σ t * G =
      (1 / 2 * γ) • (pseudoscalarI 3 0 rfl * magneticField B0 B1 ω σ t * spinRotor ω σ t) := by
    have hG_split : G = (σ * ω / 2) • e₁₂ 3 0 rfl +
        (1 / 2 : ℝ) • ((γ * B0) • e₁₂ 3 0 rfl + (γ * B1) • e₂₃ 3 0 rfl) := by
      dsimp only [G]; rw [rotatingGenerator_def]; simp only [add_smul, smul_add, smul_smul]
      rw [show (1 / 2 : ℝ) * (σ * ω) = σ * ω / 2 by ring, add_assoc]
    rw [hG_split, mul_add, mul_smul_comm, hcomm12, hIB, ← add_assoc, neg_mul, neg_div,
      neg_smul, neg_add_cancel, zero_add]
  convert (hasDerivAt_spinRotor ω σ t).mul
      ((hasDerivAt_exp_smul_clifford G t).mul_const ψ0) using 1
  rw [← mul_assoc (pseudoscalarI 3 0 rfl * magneticField B0 B1 ω σ t) (spinRotor ω σ t),
    ← smul_mul_assoc, ← hcancel, add_mul, mul_assoc (spinRotor ω σ t) G,
    ← mul_assoc G (NormedSpace.exp (t • G)) ψ0]

/-- Uniform `Real.sinc` expansion of `pauliSchrodingerSolution` valid for all parameters including
the degenerate point `α = 0` (`Eq. (8.6)`). -/
theorem pauliSchrodingerSolution_eq_sinc (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ) :
    let α := (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2)
    pauliSchrodingerSolution B0 B1 γ ω σ ψ0 t =
      spinRotor ω σ t *
        (Real.cos (α * t) • 1 +
          Real.sinc (α * t) • (t • rotatingGenerator B0 B1 γ ω σ)) * ψ0 := by
  dsimp only; set α := (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2)
  have hmag : Real.sqrt (((t / 2) * (σ * ω + γ * B0)) ^ 2 + 0 ^ 2 + ((t / 2) * (γ * B1)) ^ 2) =
      |t * α| := by
    rw [show ((t / 2) * (σ * ω + γ * B0)) ^ 2 + 0 ^ 2 + ((t / 2) * (γ * B1)) ^ 2 =
        (t / 2) ^ 2 * ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num,
      abs_mul, abs_of_nonneg (show 0 ≤ α by dsimp only [α]; positivity)]
    dsimp only [α]; ring
  have hexp := exp_bivector_cl30_sinc ((t / 2) * (σ * ω + γ * B0)) 0 ((t / 2) * (γ * B1))
  dsimp only at hexp
  rw [hmag, Real.cos_abs, sinc_abs, mul_comm t α, ← smul_rotatingGenerator_eq_mkMV] at hexp
  rw [pauliSchrodingerSolution_def, hexp]

/-- Expanded trigonometric form of `pauliSchrodingerSolution` when `α ≠ 0` (repaired `Eq. (8.6)`
with argument `α * t` and prefactor `(2 * α)⁻¹` replacing `α t / 2` and `α⁻¹`). -/
theorem pauliSchrodingerSolution_eq_expanded (B0 B1 γ ω σ : ℝ)
    (ψ0 : CliffordAlgebra (realCliffordForm 3 0)) (t : ℝ)
    (hα : (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2) ≠ 0) :
    let α := (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2)
    pauliSchrodingerSolution B0 B1 γ ω σ ψ0 t =
      spinRotor ω σ t *
        (Real.cos (α * t) • 1 +
          (2 * α)⁻¹ • Real.sin (α * t) •
            ((γ * B1) • e₂₃ 3 0 rfl + (γ * B0 + σ * ω) • e₁₂ 3 0 rfl)) * ψ0 := by
  dsimp only; set α := (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2)
  rw [pauliSchrodingerSolution_eq_sinc]; congr 2
  rw [rotatingGenerator_def, smul_smul, smul_smul, smul_smul]
  have hvec : (γ * B1) • e₂₃ 3 0 rfl + (γ * B0 + σ * ω) • e₁₂ 3 0 rfl =
      (σ * ω + γ * B0) • e₁₂ 3 0 rfl + (γ * B1) • e₂₃ 3 0 rfl := by
    rw [e₁₂_eq_mkMV, e₂₃_eq_mkMV]; simp only [mkMV_smul, mkMV_add]; apply mkMV_congr <;> ring
  rw [hvec]; congr 1
  by_cases ht : t = 0
  · subst ht; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hα ht)]; field_simp [hα, ht]

/-- Normalization `ψ(t) * ψ̃(t) = 1` when `ψ(0) = 1` (`Sec. 8.1`). -/
theorem pauliSchrodingerSolution_mul_reversion (B0 B1 γ ω σ t : ℝ) :
    let ψ := pauliSchrodingerSolution B0 B1 γ ω σ 1
    ψ t * reversion (ψ t) = 1 := by
  dsimp only
  have hUU : NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ) *
      reversion (NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ)) = 1 := by
    rw [smul_rotatingGenerator_eq_mkMV]; exact bivector_exp_mul_reversion _ 0 _
  rw [pauliSchrodingerSolution_def, mul_one,
    show reversion (spinRotor ω σ t * NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ)) =
      reversion (NormedSpace.exp (t • rotatingGenerator B0 B1 γ ω σ)) *
        reversion (spinRotor ω σ t) by simp only [reversion_def, CliffordAlgebra.reverse.map_mul],
    mul_assoc, ← mul_assoc (NormedSpace.exp _), hUU, one_mul, spinRotor_mul_rev]

/-! ### 2. Spin-Down Projection, Transition Probability, and Rabi Resonance (`Eqs. (8.7)–(8.8)`
& Sec. 8.1 prose) -/

/-- Spin-down projection `ψ_↓ = -⟨e₁₃ ψ⟩ + ⟨e₁₃ ψ e₁₂⟩ e₁₂` in `Cl(3, 0)` (`Eq. (8.7)`). -/
noncomputable def spinDownComponent (ψ : CliffordAlgebra (realCliffordForm 3 0)) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  -(scalarTrace (realCliffordForm 3 0) (e₁₃ 3 0 rfl * ψ)) • 1 +
    (scalarTrace (realCliffordForm 3 0) (e₁₃ 3 0 rfl * ψ * e₁₂ 3 0 rfl)) • e₁₂ 3 0 rfl

theorem spinDownComponent_def (ψ : CliffordAlgebra (realCliffordForm 3 0)) :
    spinDownComponent ψ =
      -(scalarTrace (realCliffordForm 3 0) (e₁₃ 3 0 rfl * ψ)) • 1 +
        (scalarTrace (realCliffordForm 3 0) (e₁₃ 3 0 rfl * ψ * e₁₂ 3 0 rfl)) •
          e₁₂ 3 0 rfl := by
  unfold spinDownComponent; rfl

/-- Coordinate action of `spinDownComponent` on a multivector `mkMV`. -/
theorem spinDownComponent_mkMV (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    spinDownComponent (mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      a₁₃ • 1 + a₂₃ • e₁₂ 3 0 rfl := by
  rw [spinDownComponent_def, ← coeff₀_eq_scalarTrace, ← coeff₀_eq_scalarTrace, e₁₃_eq_mkMV,
    e₁₂_eq_mkMV]
  simp only [mkMV_mul, sigWeight_30, coeff₀_mkMV]; ring_nf

/-- Explicit spin-down component of the solution starting at `ψ(0) = 1` (repaired `Eq. (8.7)`
restoring `ω₁ / (2 α)` and replacing `α` inside `cos` / `sin` by `ω` and `α t / 2` by `α t`). -/
theorem spinDownComponent_pauliSchrodinger (B0 B1 γ ω σ t : ℝ) (hσ : σ ^ 2 = 1)
    (hα : (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2) ≠ 0) :
    let α := (1 / 2 : ℝ) * Real.sqrt ((σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2)
    let ω1 := γ * B1
    spinDownComponent (pauliSchrodingerSolution B0 B1 γ ω σ 1 t) =
      (ω1 / (2 * α)) •
        (Real.sin (α * t) •
          (Real.cos (ω * t / 2) • e₁₂ 3 0 rfl - Real.sin (σ * ω * t / 2) • 1)) := by
  dsimp only
  rw [pauliSchrodingerSolution_eq_expanded B0 B1 γ ω σ 1 t hα, mul_one,
    spinRotor_eq_mkMV, ← mkMV_one 3 0 rfl, e₁₂_eq_mkMV, e₂₃_eq_mkMV]
  simp only [mkMV_smul, mkMV_add, mkMV_mul, sigWeight_30]
  rw [spinDownComponent_mkMV, ← mkMV_one 3 0 rfl, e₁₂_eq_mkMV]
  simp only [mkMV_smul, mkMV_sub, mkMV_add]
  have hcσ : Real.cos (σ * ω * t / 2) = Real.cos (ω * t / 2) := by
    rw [show σ * ω * t / 2 = σ * (ω * t / 2) by ring, cos_sigma_eq hσ]
  rw [hcσ]; apply mkMV_congr <;> ring

/-- Spin-down detection probability `P_↓(t)` (`Eq. (8.8)`). -/
noncomputable def spinDownProb (ω0 ω1 ω σ t : ℝ) : ℝ :=
  (ω1 * Real.sin ((1 / 2) * t * Real.sqrt ((σ * ω + ω0) ^ 2 + ω1 ^ 2)) /
    Real.sqrt ((σ * ω + ω0) ^ 2 + ω1 ^ 2)) ^ 2

theorem spinDownProb_def (ω0 ω1 ω σ t : ℝ) :
    spinDownProb ω0 ω1 ω σ t =
      (ω1 * Real.sin ((1 / 2) * t * Real.sqrt ((σ * ω + ω0) ^ 2 + ω1 ^ 2)) /
        Real.sqrt ((σ * ω + ω0) ^ 2 + ω1 ^ 2)) ^ 2 := by
  unfold spinDownProb; rfl

/-- Transition probability `ψ_↓ * ψ̃_↓ = P_↓(t)` (`Eq. (8.8)`). -/
theorem spinDownComponent_normSq (B0 B1 γ ω σ t : ℝ) (hσ : σ ^ 2 = 1)
    (hden : (σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2 ≠ 0) :
    let ψ_d := spinDownComponent (pauliSchrodingerSolution B0 B1 γ ω σ 1 t)
    ψ_d * reversion ψ_d = algebraMap ℝ _ (spinDownProb (γ * B0) (γ * B1) ω σ t) ∧
      coeff₀ 3 0 (ψ_d * reversion ψ_d) = spinDownProb (γ * B0) (γ * B1) ω σ t := by
  dsimp only; set r := (σ * ω + γ * B0) ^ 2 + (γ * B1) ^ 2
  have hα : (1 / 2 : ℝ) * Real.sqrt r ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) hden.symm))
  set q := (γ * B1 / (2 * ((1 / 2 : ℝ) * Real.sqrt r))) *
    Real.sin (((1 / 2 : ℝ) * Real.sqrt r) * t)
  set c := Real.cos (ω * t / 2); set s := Real.sin (σ * ω * t / 2)
  have hψd_mk : spinDownComponent (pauliSchrodingerSolution B0 B1 γ ω σ 1 t) =
      mkMV 3 0 rfl (-(q * s)) 0 0 0 (q * c) 0 0 0 := by
    rw [spinDownComponent_pauliSchrodinger B0 B1 γ ω σ t hσ hα, e₁₂_eq_mkMV, ← mkMV_one 3 0 rfl]
    simp only [mkMV_smul, mkMV_sub]
    apply mkMV_congr <;> ring
  have hnorm : spinDownComponent (pauliSchrodingerSolution B0 B1 γ ω σ 1 t) *
      reversion (spinDownComponent (pauliSchrodingerSolution B0 B1 γ ω σ 1 t)) =
      algebraMap ℝ _ (spinDownProb (γ * B0) (γ * B1) ω σ t) := by
    rw [hψd_mk, reversion_mkMV, mkMV_mul, algebraMap_eq_mkMV 3 0 rfl]; simp only [sigWeight_30]
    have hprob : q ^ 2 = spinDownProb (γ * B0) (γ * B1) ω σ t := by
      rw [spinDownProb_def]; simp only [q, r]; ring
    have hs2 : s ^ 2 + c ^ 2 = 1 := by
      simp only [s, c, show σ * ω * t / 2 = σ * (ω * t / 2) by ring, sin_sigma_sq hσ,
        Real.sin_sq_add_cos_sq]
    apply mkMV_congr
    · calc -(q * s) * -(q * s) + 1 * 0 * 0 + 1 * 0 * 0 + 1 * 0 * 0 - 1 * 1 * (q * c) *
            -(q * c) - 1 * 1 * 0 * -0 - 1 * 1 * 0 * -0 - 1 * 1 * 1 * 0 * -0 =
            q ^ 2 * (s ^ 2 + c ^ 2) := by ring
        _ = spinDownProb (γ * B0) (γ * B1) ω σ t := by rw [hs2, mul_one, hprob]
    all_goals ring
  exact ⟨hnorm, by rw [hnorm, algebraMap_eq_mkMV 3 0 rfl, coeff₀_mkMV]⟩

/-- On-resonance Rabi oscillations `P_↓(t) = sin²(ω₁ t / 2)` when `σ ω + ω₀ = 0` and `ω₁ ≠ 0`
(Sec. 8.1 prose). -/
theorem rabi_resonance_prob (ω0 ω1 ω σ t : ℝ) (hres : σ * ω + ω0 = 0) (hω1 : ω1 ≠ 0) :
    spinDownProb ω0 ω1 ω σ t = Real.sin (ω1 * t / 2) ^ 2 := by
  rw [spinDownProb_def, hres, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 ω1 with hpos | hneg
  · rw [abs_of_nonneg hpos, mul_comm ω1 _, mul_div_cancel_right₀ _ hω1,
      show (1 / 2 : ℝ) * t * ω1 = ω1 * t / 2 by ring]
  · rw [abs_of_neg hneg, show (1 / 2 : ℝ) * t * (-ω1) = -(ω1 * t / 2) by ring, Real.sin_neg,
      mul_neg, neg_div_neg_eq, mul_comm ω1 _, mul_div_cancel_right₀ _ hω1]

/-- Clockwise (`σ = -1`) resonance condition `-ω + ω₀ = 0 ↔ ω₀ = ω` (`Sec. 8.1`). -/
theorem resonance_clockwise (ω0 ω : ℝ) : (-1 : ℝ) * ω + ω0 = 0 ↔ ω0 = ω :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- Anticlockwise (`σ = 1`) resonance condition `ω + ω₀ = 0 ↔ ω₀ = -ω`, correcting the
misprinted sign `ω - ω₀ = 0` in `expdim3D.tex` (`Sec. 8.1`). -/
theorem resonance_anticlockwise (ω0 ω : ℝ) : (1 : ℝ) * ω + ω0 = 0 ↔ ω0 = -ω :=
  ⟨fun h => by linarith, fun h => by linarith⟩

/-- Sign asymmetry between clockwise (`σ = -1`) and anticlockwise (`σ = 1`) resonance frequencies
for `ω ≠ 0`, explaining the opposite-side resonance peaks in Fig. 1(a) (`B₀ < 0`) and
Fig. 1(b) (`B₀ > 0`). -/
theorem resonance_sign_asymmetry {ω : ℝ} (hω : ω ≠ 0) (ω0Cw ω0Acw : ℝ)
    (hcw : (-1 : ℝ) * ω + ω0Cw = 0) (hacw : (1 : ℝ) * ω + ω0Acw = 0) :
    ω0Acw = -ω0Cw ∧ ω0Cw ≠ ω0Acw := by
  rw [resonance_clockwise] at hcw; rw [resonance_anticlockwise] at hacw
  refine ⟨by rw [hcw, hacw], fun h => hω (by linarith)⟩

/-- Exact Fig. 1 linear sweep instantiation (`B₀(t) = -2 + 4 t / 500`, `ω = 1`, `γ = -1`):
clockwise resonance (`σ = -1`) occurs at `t = 125` with `B₀ = -1 < 0` (Fig. 1(a)), whereas
anticlockwise resonance (`σ = 1`) occurs at `t = 375` with `B₀ = 1 > 0` (Fig. 1(b)). -/
theorem fig1_resonance_positions :
    let B0 : ℝ → ℝ := fun t => -2 + 4 * t / 500
    ((-1 : ℝ) * 1 + (-1) * B0 125 = 0 ∧ B0 125 = -1 ∧ B0 125 < 0) ∧
      ((1 : ℝ) * 1 + (-1) * B0 375 = 0 ∧ B0 375 = 1 ∧ 0 < B0 375) := by
  norm_num

/-! ### 3. Coordinate-Free `H`, `H*` (`Cl(3, 0)`) and Repaired `Cl(0, 3)` `a_±` (`Sec. 9`) -/

/-- Squared complex scalar `H² = (a₁ - i a₂₃)² + (a₂ + i a₁₃)² + (a₃ - i a₁₂)²` in `Cl(3, 0)`
(`Eq. (9.1)`, using `a₃₁ = -a₁₃`). -/
noncomputable def hSqCoords (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℂ :=
  ((a₁ : ℂ) - Complex.I * a₂₃) ^ 2 + ((a₂ : ℂ) + Complex.I * a₁₃) ^ 2 +
    ((a₃ : ℂ) - Complex.I * a₁₂) ^ 2

theorem hSqCoords_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    hSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      ((a₁ : ℂ) - Complex.I * a₂₃) ^ 2 + ((a₂ : ℂ) + Complex.I * a₁₃) ^ 2 +
        ((a₃ : ℂ) - Complex.I * a₁₂) ^ 2 := by
  unfold hSqCoords; rfl

/-- Squared conjugate complex scalar `(H*)² = (a₁ + i a₂₃)² + (a₂ - i a₁₃)² + (a₃ + i a₁₂)²`
(`Eq. (9.1)`, using `a₃₁ = -a₁₃`). -/
noncomputable def hConjSqCoords (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℂ :=
  ((a₁ : ℂ) + Complex.I * a₂₃) ^ 2 + ((a₂ : ℂ) - Complex.I * a₁₃) ^ 2 +
    ((a₃ : ℂ) + Complex.I * a₁₂) ^ 2

theorem hConjSqCoords_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    hConjSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      ((a₁ : ℂ) + Complex.I * a₂₃) ^ 2 + ((a₂ : ℂ) - Complex.I * a₁₃) ^ 2 +
        ((a₃ : ℂ) + Complex.I * a₁₂) ^ 2 := by
  unfold hConjSqCoords; rfl

/-- Decomposition `H² = a_S - i a_I` in `Cl(3, 0)`. -/
theorem hSqCoords_eq_aS_sub_I_aI (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    hSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      (expCl3012AS 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) -
        Complex.I * (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) := by
  rw [hSqCoords_def, expCl3012AS_def, expCl3012AI_def]; push_cast
  linear_combination (a₂₃ ^ 2 + a₁₃ ^ 2 + a₁₂ ^ 2) * Complex.I_sq

/-- Decomposition `(H*)² = a_S + i a_I` in `Cl(3, 0)`. -/
theorem hConjSqCoords_eq_aS_add_I_aI (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    hConjSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      (expCl3012AS 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) +
        Complex.I * (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) := by
  rw [hConjSqCoords_def, expCl3012AS_def, expCl3012AI_def]; push_cast
  linear_combination (a₂₃ ^ 2 + a₁₃ ^ 2 + a₁₂ ^ 2) * Complex.I_sq

/-- Norm identity `H² (H*)² = a_S² + a_I² = |c|²` (`81`-term identity, `Eq. (9.1)`). -/
theorem hSqCoords_mul_hConjSqCoords (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    hSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ * hConjSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      (expCl3012NormC 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) ^ 2 := by
  rw [hSqCoords_eq_aS_sub_I_aI, hConjSqCoords_eq_aS_add_I_aI]
  have hnc : (expCl3012NormC 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) ^ 2 =
      ((expCl3012AS 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 +
        expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, expCl3012NormC_def, Real.sq_sqrt (by positivity)]
  rw [hnc]; push_cast
  linear_combination -(expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) ^ 2 * Complex.I_sq

/-- Coordinate-free `Cl(3, 0)` identities for `H²` and `(H*)²` in `complexCliffordForm 3 0`
(repaired `Eq. (9.2)` supplying the square on the left-hand side). -/
theorem hSqCoords_coordinateFree (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    let v := realToComplexClifford 3 0 (mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0)
    let B := realToComplexClifford 3 0 (mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0)
    let vWedgeB := (1 / 2 : ℂ) • (v * B + B * v)
    let I3 := pseudoscalarIC 3 0 rfl
    v ^ 2 + B ^ 2 + (2 * Complex.I) • (I3 * vWedgeB) =
        algebraMap ℂ _ (hSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) ∧
      v ^ 2 + B ^ 2 - (2 * Complex.I) • (I3 * vWedgeB) =
        algebraMap ℂ _ (hConjSqCoords a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) := by
  dsimp only
  set vR := mkMV 3 0 rfl 0 a₁ a₂ a₃ 0 0 0 0; set BR := mkMV 3 0 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
  have hvB_sq : vR ^ 2 + BR ^ 2 =
      algebraMap ℝ _ (expCl3012AS 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) := by
    rw [vector_sq_cl30, bivector_sq_cl30, ← map_add, expCl3012AS_def]; congr 1; ring
  have hIR_wedge : pseudoscalarI 3 0 rfl * (vR * BR + BR * vR) =
      algebraMap ℝ _ (-(expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃)) := by
    dsimp only [vR, BR]
    rw [show pseudoscalarI 3 0 rfl = mkMV 3 0 rfl 0 0 0 0 0 0 0 1 by simp [mkMV_def]]
    simp only [mkMV_mul, mkMV_add, sigWeight_30]
    rw [algebraMap_eq_mkMV 3 0 rfl, expCl3012AI_def]; apply mkMV_congr <;> ring
  have map_real : ∀ r : ℝ, realToComplexClifford 3 0 (algebraMap ℝ _ r) =
      algebraMap ℂ (CliffordAlgebra (complexCliffordForm 3 0)) (r : ℂ) := fun r => by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ, Complex.coe_algebraMap]
  have h1 : realToComplexClifford 3 0 vR ^ 2 + realToComplexClifford 3 0 BR ^ 2 =
      algebraMap ℂ _ (expCl3012AS 1 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ) := by
    rw [← map_pow, ← map_pow, ← map_add, hvB_sq, map_real]
  have h2 : (2 * Complex.I) • (pseudoscalarIC 3 0 rfl * ((1 / 2 : ℂ) •
      (realToComplexClifford 3 0 vR * realToComplexClifford 3 0 BR +
        realToComplexClifford 3 0 BR * realToComplexClifford 3 0 vR))) =
      algebraMap ℂ _ (-(Complex.I * (expCl3012AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℂ))) := by
    rw [pseudoscalarIC_def, ← map_mul, ← map_mul, ← map_add, mul_smul_comm, ← map_mul, hIR_wedge,
      map_real, smul_smul, Algebra.smul_def, ← map_mul]; congr 1; push_cast; ring
  rw [h1, h2, hSqCoords_eq_aS_sub_I_aI, hConjSqCoords_eq_aS_add_I_aI]
  exact ⟨by rw [← map_add, sub_eq_add_neg], by rw [← map_sub, sub_neg_eq_add]⟩

private lemma cl03_I_mul_vWedgeB (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    pseudoscalarI 0 3 rfl * ((1 / 2 : ℝ) • (v * B + B * v)) =
      algebraMap ℝ _ (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by
  dsimp only
  rw [mul_smul_comm, show pseudoscalarI 0 3 rfl = mkMV 0 3 rfl 0 0 0 0 0 0 0 1 by simp [mkMV_def]]
  simp only [mkMV_mul, mkMV_add, mkMV_smul, sigWeight_03]
  rw [algebraMap_eq_mkMV 0 3 rfl]; apply mkMV_congr <;> ring

/-- Coordinate-free formula for `a₊²` in `Cl(0, 3)` (repaired `Eq. (9.3)` correcting both
`-v² - B²` for `v² - B²` and the `- 2 I (v ∧ B)` sign). -/
theorem cl03_aPos_sq_coordinateFree (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0;
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0;
    let vWedgeB := (1 / 2 : ℝ) • (v * B + B * v);
    let I03 := pseudoscalarI 0 3 rfl;
    -v ^ 2 - B ^ 2 - (2 : ℝ) • (I03 * vWedgeB) =
      algebraMap ℝ _ (expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2) := by
  dsimp only; rw [vector_sq_cl03, bivector_sq_cl03, cl03_I_mul_vWedgeB, expCl03APos_sq,
    Algebra.smul_def, ← map_neg, ← map_mul, ← map_sub, ← map_sub]; congr 1; ring

/-- Coordinate-free formula for `a₋²` in `Cl(0, 3)` (repaired `Eq. (9.3)` correcting both
`-v² - B²` for `v² - B²` and the `+ 2 I (v ∧ B)` sign). -/
theorem cl03_aNeg_sq_coordinateFree (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0;
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0;
    let vWedgeB := (1 / 2 : ℝ) • (v * B + B * v);
    let I03 := pseudoscalarI 0 3 rfl;
    -v ^ 2 - B ^ 2 + (2 : ℝ) • (I03 * vWedgeB) =
      algebraMap ℝ _ (expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2) := by
  dsimp only; rw [vector_sq_cl03, bivector_sq_cl03, cl03_I_mul_vWedgeB, expCl03ANeg_sq,
    Algebra.smul_def, ← map_neg, ← map_mul, ← map_sub, ← map_add]; congr 1; ring

/-- Square-root coordinate-free recovery of `a₊` and `a₋` in `Cl(0, 3)` via `coeff₀`
(repaired `Eq. (9.3)`). -/
theorem cl03_aPos_aNeg_eq_sqrt_coordinateFree (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    let v := mkMV 0 3 rfl 0 a₁ a₂ a₃ 0 0 0 0
    let B := mkMV 0 3 rfl 0 0 0 0 a₁₂ a₁₃ a₂₃ 0
    let vWedgeB := (1 / 2 : ℝ) • (v * B + B * v)
    let I03 := pseudoscalarI 0 3 rfl
    expCl03APos a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
        Real.sqrt (coeff₀ 0 3 (-v ^ 2 - B ^ 2 - (2 : ℝ) • (I03 * vWedgeB))) ∧
      expCl03ANeg a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
        Real.sqrt (coeff₀ 0 3 (-v ^ 2 - B ^ 2 + (2 : ℝ) • (I03 * vWedgeB))) := by
  dsimp only; rw [cl03_aPos_sq_coordinateFree, cl03_aNeg_sq_coordinateFree,
    algebraMap_eq_mkMV 0 3 rfl, algebraMap_eq_mkMV 0 3 rfl, coeff₀_mkMV, coeff₀_mkMV,
    Real.sqrt_sq (expCl03APos_nonneg _ _ _ _ _ _), Real.sqrt_sq (expCl03ANeg_nonneg _ _ _ _ _ _)]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2104_01905
