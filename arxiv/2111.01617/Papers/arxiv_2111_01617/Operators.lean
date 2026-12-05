module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.SmoothPlane
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Hamiltonian, Ladder Operators, Commutators, and Eigenfunctions

This module formalizes Section 2 (and the `P₂T` invariance of `H` and `Ψ_{n,0}` from Section 3.1)
of I. Marquette and C. Quesne, *Algebraic construction of associated functions of nondiagonalizable
models with anharmonic oscillator complex interaction* (`arXiv:2111.01617v3`).

## Main declarations

- `Papers.arxiv_2111_01617.mulOp`: left multiplication in `Module.End ℂ SmoothPlane`.
- `Papers.arxiv_2111_01617.hamiltonianOp`, `Papers.arxiv_2111_01617.apOp`,
  `Papers.arxiv_2111_01617.amOp`, `Papers.arxiv_2111_01617.bpOp`,
  `Papers.arxiv_2111_01617.bmOp`: the Hamiltonian `H` (Eq. (4)) and ladder operators
  `A⁺, A⁻, B⁺, B⁻` (Eqs. (5), (13)) as `ℂ`-linear endomorphisms of `SmoothPlane`.
- `Papers.arxiv_2111_01617.lie_hamiltonianOp_apOp`,
  `Papers.arxiv_2111_01617.lie_hamiltonianOp_amOp`,
  `Papers.arxiv_2111_01617.lie_amOp_apOp`,
  `Papers.arxiv_2111_01617.lie_hamiltonianOp_bpOp`,
  `Papers.arxiv_2111_01617.lie_hamiltonianOp_bmOp`,
  `Papers.arxiv_2111_01617.lie_bmOp_bpOp`,
  `Papers.arxiv_2111_01617.lie_apOp_bpOp`, `Papers.arxiv_2111_01617.lie_amOp_bmOp`,
  `Papers.arxiv_2111_01617.lie_apOp_bmOp`, `Papers.arxiv_2111_01617.lie_amOp_bpOp`:
  all Section 2 commutation relations (Eqs. (6)–(7), (12), (15)–(17)).
- `Papers.arxiv_2111_01617.hamiltonianOp_eq_ladder_algebra`,
  `Papers.arxiv_2111_01617.erratum_eq2_18_literal_ne`: repaired factorization
  `H = -2(A⁺ B⁻ + B⁺ A⁻) + 4a` and counterexample to the printed `+2` sign in Eq. (18).
- `Papers.arxiv_2111_01617.energyLevel`, `Papers.arxiv_2111_01617.psiZero`,
  `Papers.arxiv_2111_01617.psiEig`, `Papers.arxiv_2111_01617.hamiltonianOp_psiEig`:
  eigenfunctions `Ψ_{n,0}`, spectrum `E_n = 4a(n+1)`, and ladder actions (Eqs. (8)–(11), (14)).
- `Papers.arxiv_2111_01617.p2TOp_hamiltonianOp`,
  `Papers.arxiv_2111_01617.p2TOp_psiEig`: `P₂T` invariance of `H` and `Ψ_{n,0}`.

## Source correspondence

- `main.tex`, Section 2 (`\label{eq:AHO}`, `\label{eq:A}`,
  `\label{eq:H-A}`, `\label{eq:E}`, `\label{eq:wf}`, `\label{eq:B}`, `\label{eq:H-B}`,
  `\label{eq:B-B}`, Eqs. (4)–(18)) and Section 3.1 (`P₂T` symmetry).

## Formalization Notes

- Equation (18) (`main.tex:207-209`) states `H = 2(A^+ B^- + B^+ A^-) + 4a`; the exact identity
  is `H = -2(A^+ B^- + B^+ A^-) + 4a`.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial
open scoped ComplexConjugate ContDiff Nat

/-! ### Multiplication operators and derivation commutators -/

/-- Left multiplication by `g : SmoothPlane` as a `ℂ`-linear operator on `SmoothPlane`. -/
def mulOp (g : SmoothPlane) : Module.End ℂ SmoothPlane :=
  Algebra.lmul ℂ SmoothPlane g

@[simp]
lemma mulOp_apply (g f : SmoothPlane) : mulOp g f = g * f := by rfl

lemma mulOp_def (g : SmoothPlane) : mulOp g = Algebra.lmul ℂ SmoothPlane g := by rfl

@[simp] lemma mulOp_zero : mulOp 0 = 0 := by ext f z; simp
@[simp] lemma mulOp_one : mulOp 1 = 1 := by ext f z; simp
@[simp] lemma mulOp_add (g₁ g₂ : SmoothPlane) : mulOp (g₁ + g₂) = mulOp g₁ + mulOp g₂ := by
  ext f z; simp; ring
@[simp] lemma mulOp_sub (g₁ g₂ : SmoothPlane) : mulOp (g₁ - g₂) = mulOp g₁ - mulOp g₂ := by
  ext f z; simp; ring
@[simp] lemma mulOp_neg (g : SmoothPlane) : mulOp (-g) = -mulOp g := by
  ext f z; simp
@[simp] lemma mulOp_smul (c : ℂ) (g : SmoothPlane) : mulOp (c • g) = c • mulOp g := by
  ext f z; simp
@[simp] lemma mulOp_mul (g₁ g₂ : SmoothPlane) : mulOp (g₁ * g₂) = mulOp g₁ * mulOp g₂ := by
  ext f z; simp [mul_assoc]

lemma commute_mulOp (g₁ g₂ : SmoothPlane) : Commute (mulOp g₁) (mulOp g₂) := by
  ext f z; simp; ring

lemma lie_mulOp (g₁ g₂ : SmoothPlane) : ⁅mulOp g₁, mulOp g₂⁆ = 0 := by
  rw [Ring.lie_def, (commute_mulOp g₁ g₂).eq, sub_self]

lemma lie_dz_mulOp (g : SmoothPlane) : ⁅dz.toLinearMap, mulOp g⁆ = mulOp (dz g) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Derivation.coeFn_coe, mulOp_apply,
    Derivation.leibniz, smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_mul]
  ring

lemma lie_dzBar_mulOp (g : SmoothPlane) : ⁅dzBar.toLinearMap, mulOp g⁆ = mulOp (dzBar g) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Derivation.coeFn_coe, mulOp_apply,
    Derivation.leibniz, smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_mul]
  ring

/-! ### Hamiltonian and ladder operators (Eqs. (4), (5), (13)) -/

/-- General complex anharmonic oscillator Hamiltonian `H`:
`H = -4 ∂_z ∂_{\bar z} + 4 a² z \bar z + 4 a \bar z F'(\bar z)`. -/
noncomputable def hamiltonianOp (a : ℂ) (F : Polynomial ℂ) : Module.End ℂ SmoothPlane :=
  (-4 : ℂ) • (dz.toLinearMap * dzBar.toLinearMap) +
    mulOp ((4 * a ^ 2) • (zCoord * zBarCoord) +
      (4 * a) • (zBarCoord * polyZBar (Polynomial.derivative F)))

@[simp]
lemma hamiltonianOp_apply (a : ℂ) (F : Polynomial ℂ) (f : SmoothPlane) :
    hamiltonianOp a F f =
      (-4 : ℂ) • dz (dzBar f) +
        ((4 * a ^ 2) • (zCoord * zBarCoord) +
          (4 * a) • (zBarCoord * polyZBar (Polynomial.derivative F))) * f := by rfl

lemma hamiltonianOp_def (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F = (-4 : ℂ) • (dz.toLinearMap * dzBar.toLinearMap) +
      mulOp ((4 * a ^ 2) • (zCoord * zBarCoord) +
        (4 * a) • (zBarCoord * polyZBar (Polynomial.derivative F))) := by rfl

/-- In the quadratic case `F(\bar z) = b \bar z²`, `hamiltonianOp` agrees pointwise with
`quadWirtingerOp`. -/
theorem hamiltonianOp_quad_eq_quadWirtingerOp (a b : ℂ) (f : SmoothPlane) (z : ℂ) :
    hamiltonianOp a (Polynomial.C b * Polynomial.X ^ 2) f z = quadWirtingerOp a b f z := by
  have hder : Polynomial.derivative (Polynomial.C b * Polynomial.X ^ 2) =
      Polynomial.C (2 * b) * Polynomial.X := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  have hbar : (dzBar f : ℂ → ℂ) = Complex.planarWirtingerDerivBar f :=
    funext (dzBar_apply f)
  simp only [hamiltonianOp_apply, quadWirtingerOp_apply, hder, SmoothPlane.coe_add,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, dz_apply, zCoord_apply, zBarCoord_apply,
    polyZBar_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hbar]
  ring

/-- Shape-invariant raising operator `A⁺ = ∂_z - a \bar z`. -/
noncomputable def apOp (a : ℂ) : Module.End ℂ SmoothPlane :=
  dz.toLinearMap - a • mulOp zBarCoord

/-- Shape-invariant partner operator `A⁻ = ∂_z + a \bar z`. -/
noncomputable def amOp (a : ℂ) : Module.End ℂ SmoothPlane :=
  dz.toLinearMap + a • mulOp zBarCoord

/-- Additional raising operator `B⁺ = ∂_{\bar z} - a z - F'(\bar z)`. -/
noncomputable def bpOp (a : ℂ) (F : Polynomial ℂ) : Module.End ℂ SmoothPlane :=
  dzBar.toLinearMap - a • mulOp zCoord - mulOp (polyZBar (Polynomial.derivative F))

/-- Additional lowering operator `B⁻ = ∂_{\bar z} + a z + F'(\bar z)`. -/
noncomputable def bmOp (a : ℂ) (F : Polynomial ℂ) : Module.End ℂ SmoothPlane :=
  dzBar.toLinearMap + a • mulOp zCoord + mulOp (polyZBar (Polynomial.derivative F))

@[simp]
lemma apOp_apply (a : ℂ) (f : SmoothPlane) : apOp a f = dz f - a • (zBarCoord * f) := by rfl

@[simp]
lemma amOp_apply (a : ℂ) (f : SmoothPlane) : amOp a f = dz f + a • (zBarCoord * f) := by rfl

@[simp]
lemma bpOp_apply (a : ℂ) (F : Polynomial ℂ) (f : SmoothPlane) :
    bpOp a F f = dzBar f - a • (zCoord * f) - polyZBar (Polynomial.derivative F) * f := by
  change (dzBar.toLinearMap f - (a • mulOp zCoord) f) -
    mulOp (polyZBar (Polynomial.derivative F)) f = _
  simp [LinearMap.smul_apply]

@[simp]
lemma bmOp_apply (a : ℂ) (F : Polynomial ℂ) (f : SmoothPlane) :
    bmOp a F f = dzBar f + a • (zCoord * f) + polyZBar (Polynomial.derivative F) * f := by
  change (dzBar.toLinearMap f + (a • mulOp zCoord) f) +
    mulOp (polyZBar (Polynomial.derivative F)) f = _
  simp [LinearMap.smul_apply]

lemma apOp_def (a : ℂ) : apOp a = dz.toLinearMap - a • mulOp zBarCoord := by rfl
lemma amOp_def (a : ℂ) : amOp a = dz.toLinearMap + a • mulOp zBarCoord := by rfl
lemma bpOp_def (a : ℂ) (F : Polynomial ℂ) :
    bpOp a F = dzBar.toLinearMap - a • mulOp zCoord - mulOp (polyZBar (Polynomial.derivative F)) :=
  by rfl
lemma bmOp_def (a : ℂ) (F : Polynomial ℂ) :
    bmOp a F = dzBar.toLinearMap + a • mulOp zCoord + mulOp (polyZBar (Polynomial.derivative F)) :=
  by rfl

/-- Coordinate identity `A⁻ - A⁺ = 2 a \bar z`. -/
theorem amOp_sub_apOp (a : ℂ) : amOp a - apOp a = (2 * a) • mulOp zBarCoord := by
  ext f z
  simp only [LinearMap.sub_apply, amOp_apply, apOp_apply, LinearMap.smul_apply, mulOp_apply,
    SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul]
  ring

/-- Expression of multiplication by `\bar z` as `(A⁻ - A⁺) / (2a)` for `a ≠ 0`. -/
theorem mulOp_zBarCoord_eq {a : ℂ} (ha : a ≠ 0) :
    mulOp zBarCoord = (1 / (2 * a)) • (amOp a - apOp a) := by
  rw [amOp_sub_apOp, smul_smul]
  have h1 : (1 / (2 * a)) * (2 * a) = 1 := by field_simp [ha]
  rw [h1, one_smul]

/-! ### Commutation relations and ladder factorization (Eqs. (6)–(7), (12), (15)–(18)) -/

/-- Exact commutation `[A⁻, A⁺] = 0`. -/
theorem lie_amOp_apOp (a : ℂ) : ⁅amOp a, apOp a⁆ = 0 := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, amOp_apply, apOp_apply,
    LinearMap.zero_apply, map_add, map_sub, Derivation.map_smul, Derivation.leibniz, dz_zBarCoord,
    mul_zero, add_zero, smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_zero]
  ring

/-- Operator commutation `Commute (amOp a) (apOp a)`. -/
theorem commute_amOp_apOp (a : ℂ) : Commute (amOp a) (apOp a) := by
  rw [commute_iff_lie_eq]
  exact lie_amOp_apOp a

/-- Exact commutation `[A⁺, B⁺] = 0`. -/
theorem lie_apOp_bpOp (a : ℂ) (F : Polynomial ℂ) : ⁅apOp a, bpOp a F⁆ = 0 := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, apOp_apply, bpOp_apply,
    LinearMap.zero_apply, map_sub, Derivation.map_smul, Derivation.leibniz, dz_zCoord,
    dzBar_zBarCoord, dz_polyZBar, mul_zero, add_zero, mul_one, smul_eq_mul, SmoothPlane.coe_sub,
    SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_zero]
  have hcomm := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm f)
  linear_combination hcomm

/-- Operator commutation `Commute (apOp a) (bpOp a F)`. -/
theorem commute_apOp_bpOp (a : ℂ) (F : Polynomial ℂ) : Commute (apOp a) (bpOp a F) := by
  rw [commute_iff_lie_eq]
  exact lie_apOp_bpOp a F

/-- Exact commutation `[A⁻, B⁻] = 0`. -/
theorem lie_amOp_bmOp (a : ℂ) (F : Polynomial ℂ) : ⁅amOp a, bmOp a F⁆ = 0 := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, amOp_apply, bmOp_apply,
    LinearMap.zero_apply, map_add, Derivation.map_smul, Derivation.leibniz, dz_zCoord,
    dzBar_zBarCoord, dz_polyZBar, mul_zero, add_zero, mul_one, smul_eq_mul, SmoothPlane.coe_sub,
    SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_zero]
  have hcomm := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm f)
  linear_combination hcomm

/-- Operator commutation `Commute (amOp a) (bmOp a F)`. -/
theorem commute_amOp_bmOp (a : ℂ) (F : Polynomial ℂ) : Commute (amOp a) (bmOp a F) := by
  rw [commute_iff_lie_eq]
  exact lie_amOp_bmOp a F

/-- Exact canonical commutator `[A⁺, B⁻] = 2a`. -/
theorem lie_apOp_bmOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅apOp a, bmOp a F⁆ = (2 * a) • (1 : Module.End ℂ SmoothPlane) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, apOp_apply, bmOp_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_sub, Derivation.map_smul,
    Derivation.leibniz, dz_zCoord, dzBar_zBarCoord, dz_polyZBar, mul_zero, add_zero, mul_one,
    smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul]
  have hcomm := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm f)
  linear_combination hcomm

/-- Exact canonical commutator `[A⁻, B⁺] = -2a`. -/
theorem lie_amOp_bpOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅amOp a, bpOp a F⁆ = -(2 * a) • (1 : Module.End ℂ SmoothPlane) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, amOp_apply, bpOp_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_sub, Derivation.map_smul,
    Derivation.leibniz, dz_zCoord, dzBar_zBarCoord, dz_polyZBar, mul_zero, add_zero, mul_one,
    smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul]
  have hcomm := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm f)
  linear_combination hcomm

/-- Exact commutator `[B⁻, B⁺] = -2 F''(\bar z)`. -/
theorem lie_bmOp_bpOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅bmOp a F, bpOp a F⁆ = (-2 : ℂ) • mulOp (polyZBar (Polynomial.derivative F).derivative) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, bmOp_apply, bpOp_apply,
    LinearMap.smul_apply, mulOp_apply, map_add, map_sub, Derivation.map_smul, Derivation.leibniz,
    dzBar_zCoord, dzBar_polyZBar, mul_zero, add_zero, smul_eq_mul, SmoothPlane.coe_sub,
    SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul]
  ring

/-- Repaired algebraic ladder factorization `H = -2(A⁺ B⁻ + B⁺ A⁻) + 4a` (Eq. (18)). -/
theorem hamiltonianOp_eq_ladder_algebra (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F =
      (-2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) +
        (4 * a) • (1 : Module.End ℂ SmoothPlane) := by
  ext f z
  simp only [hamiltonianOp_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, apOp_apply, bmOp_apply, bpOp_apply, amOp_apply, map_add,
    Derivation.map_smul, Derivation.leibniz, dz_zCoord, dzBar_zBarCoord, dz_polyZBar, mul_zero,
    add_zero, mul_one, smul_eq_mul, SmoothPlane.coe_add, SmoothPlane.coe_sub,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul]
  have hcomm := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm f)
  linear_combination (-2 : ℂ) * hcomm

/-- Counterexample showing that `H = +2(A⁺ B⁻ + B⁺ A⁻) + 4a` (printed Eq. (18),
`main.tex:207-209`) disagrees with `hamiltonianOp` on `zBarCoord * exp(-(z * conj z))`. -/
theorem erratum_eq2_18_literal_ne :
    let a : ℂ := 1
    let F : Polynomial ℂ := 0
    let f : SmoothPlane := zBarCoord * cexpOf (-(a • (zCoord * zBarCoord)))
    let litH : Module.End ℂ SmoothPlane :=
      (2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) +
        (4 * a) • (1 : Module.End ℂ SmoothPlane)
    litH f (1 : ℂ) ≠ hamiltonianOp a F f (1 : ℂ) := by
  intro a F f litH
  have hf_dz : dz f = -(zBarCoord ^ 2) * cexpOf (-(a • (zCoord * zBarCoord))) := by
    ext z
    simp [f, a, SmoothPlane.coe_mul, SmoothPlane.coe_neg, sq]
    ring
  have hf_dzBar : dzBar f =
      (1 - zCoord * zBarCoord) * cexpOf (-(a • (zCoord * zBarCoord))) := by
    ext z
    simp [f, a, SmoothPlane.coe_mul, SmoothPlane.coe_sub]
    ring
  have h_am : amOp a f = 0 := by
    ext z
    simp only [amOp_apply, hf_dz, SmoothPlane.coe_add, SmoothPlane.coe_mul, SmoothPlane.coe_neg,
      SmoothPlane.coe_pow, SmoothPlane.coe_smul, zBarCoord_apply, cexpOf_apply,
      SmoothPlane.coe_zero, a, f]
    ring
  have h_bm : bmOp a F f = cexpOf (-(a • (zCoord * zBarCoord))) := by
    ext z
    simp only [bmOp_apply, hf_dzBar, SmoothPlane.coe_add, SmoothPlane.coe_mul, SmoothPlane.coe_sub,
      SmoothPlane.coe_one, SmoothPlane.coe_smul, zCoord_apply, zBarCoord_apply, cexpOf_apply,
      Polynomial.derivative_zero, polyZBar_apply, Polynomial.eval_zero, zero_mul, add_zero, a, F,
      f]
    ring
  have h_ap_bm : apOp a (bmOp a F f) = (-2 : ℂ) • f := by
    ext z
    simp only [h_bm, apOp_apply, dz_cexpOf, map_neg, Derivation.map_smul, Derivation.leibniz,
      dz_zCoord, dz_zBarCoord, mul_zero, zero_add, mul_one, smul_eq_mul, SmoothPlane.coe_sub,
      SmoothPlane.coe_mul, SmoothPlane.coe_neg, SmoothPlane.coe_smul, cexpOf_apply,
      zCoord_apply, zBarCoord_apply, a, f]
    ring
  have h_lit : litH f (1 : ℂ) = 0 := by
    have hzero : litH f = 0 := by
      simp only [litH, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        one_apply_eq_self, h_am, map_zero, add_zero, h_ap_bm]
      ext z
      simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_zero, a]
      ring
    simp [hzero]
  have h_true : hamiltonianOp a F f (1 : ℂ) = 8 * Complex.exp (-1) := by
    have hH := congrArg (fun op : Module.End ℂ SmoothPlane ↦ op f 1)
      (hamiltonianOp_eq_ladder_algebra a F)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      h_am, map_zero, add_zero, h_ap_bm, SmoothPlane.coe_add, SmoothPlane.coe_smul,
      SmoothPlane.coe_mul, zBarCoord_apply, cexpOf_apply, zCoord_apply, SmoothPlane.coe_neg,
      a, f] at hH
    rw [hH]
    norm_num
    ring
  rw [h_lit, h_true]
  exact ne_comm.mp (mul_ne_zero (by norm_num) (Complex.exp_ne_zero (-1)))

/-- Shape-invariant commutator `[H, A⁺] = 4a A⁺`. -/
theorem lie_hamiltonianOp_apOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅hamiltonianOp a F, apOp a⁆ = (4 * a) • apOp a := by
  rw [hamiltonianOp_eq_ladder_algebra, Ring.lie_def]
  have h1 : apOp a * bmOp a F * apOp a - apOp a * (apOp a * bmOp a F) =
      (-2 * a) • apOp a := by
    have h := congrArg (fun t ↦ apOp a * t) (lie_apOp_bmOp a F)
    simp only [Ring.lie_def, mul_sub, mul_one, mul_smul_comm] at h
    calc apOp a * bmOp a F * apOp a - apOp a * (apOp a * bmOp a F)
        = -(apOp a * (apOp a * bmOp a F) - apOp a * bmOp a F * apOp a) := by abel
      _ = -(apOp a * (apOp a * bmOp a F) - apOp a * (bmOp a F * apOp a)) := by
          rw [mul_assoc (apOp a) (bmOp a F) (apOp a)]
      _ = -((2 * a) • apOp a) := by rw [h]
      _ = (-2 * a) • apOp a := by ext f z; simp
  have h2 : bpOp a F * amOp a * apOp a - apOp a * (bpOp a F * amOp a) = 0 := by
    have hcb := (commute_apOp_bpOp a F).eq
    have hca := (commute_amOp_apOp a).eq
    calc bpOp a F * amOp a * apOp a - apOp a * (bpOp a F * amOp a)
        = bpOp a F * (amOp a * apOp a) - (apOp a * bpOp a F) * amOp a := by
          simp only [mul_assoc]
      _ = bpOp a F * (apOp a * amOp a) - (bpOp a F * apOp a) * amOp a := by
          rw [hca, ← hcb]
      _ = 0 := by simp [mul_assoc]
  calc ((-2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) + (4 * a) • 1) * apOp a -
        apOp a * ((-2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) + (4 * a) • 1)
      = (-2 : ℂ) • ((apOp a * bmOp a F * apOp a - apOp a * (apOp a * bmOp a F)) +
          (bpOp a F * amOp a * apOp a - apOp a * (bpOp a F * amOp a))) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_add, smul_sub]
        abel
    _ = (-2 : ℂ) • ((-2 * a) • apOp a + 0) := by rw [h1, h2]
    _ = (4 * a) • apOp a := by
        rw [add_zero, smul_smul]
        congr 1; ring

/-- Shape-invariant commutator `[H, A⁻] = -4a A⁻`. -/
theorem lie_hamiltonianOp_amOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅hamiltonianOp a F, amOp a⁆ = -(4 * a) • amOp a := by
  rw [hamiltonianOp_eq_ladder_algebra, Ring.lie_def]
  have h1 : apOp a * bmOp a F * amOp a - amOp a * (apOp a * bmOp a F) = 0 := by
    have hca := (commute_amOp_apOp a).eq
    have hcb := (commute_amOp_bmOp a F).eq
    calc apOp a * bmOp a F * amOp a - amOp a * (apOp a * bmOp a F)
        = apOp a * (bmOp a F * amOp a) - (amOp a * apOp a) * bmOp a F := by
          simp only [mul_assoc]
      _ = apOp a * (amOp a * bmOp a F) - (apOp a * amOp a) * bmOp a F := by
          rw [← hcb, hca]
      _ = 0 := by simp [mul_assoc]
  have h2 : bpOp a F * amOp a * amOp a - amOp a * (bpOp a F * amOp a) =
      (2 * a) • amOp a := by
    have h := congrArg (fun t ↦ t * amOp a) (lie_amOp_bpOp a F)
    simp only [Ring.lie_def, sub_mul, one_mul, smul_mul_assoc] at h
    calc bpOp a F * amOp a * amOp a - amOp a * (bpOp a F * amOp a)
        = -(amOp a * bpOp a F * amOp a - bpOp a F * amOp a * amOp a) := by abel
      _ = -(-(2 * a) • amOp a) := by rw [← h]
      _ = (2 * a) • amOp a := by ext f z; simp
  calc ((-2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) + (4 * a) • 1) * amOp a -
        amOp a * ((-2 : ℂ) • (apOp a * bmOp a F + bpOp a F * amOp a) + (4 * a) • 1)
      = (-2 : ℂ) • ((apOp a * bmOp a F * amOp a - amOp a * (apOp a * bmOp a F)) +
          (bpOp a F * amOp a * amOp a - amOp a * (bpOp a F * amOp a))) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_add, smul_sub]
        abel
    _ = (-2 : ℂ) • (0 + (2 * a) • amOp a) := by rw [h1, h2]
    _ = -(4 * a) • amOp a := by
        rw [zero_add, smul_smul]
        ext f z; simp; ring

/-- Intertwining identity `H A⁺ = A⁺ (H + 4a)`. -/
theorem hamiltonianOp_mul_apOp (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F * apOp a =
      apOp a * (hamiltonianOp a F + (4 * a) • (1 : Module.End ℂ SmoothPlane)) := by
  have h := lie_hamiltonianOp_apOp a F
  rw [Ring.lie_def] at h
  calc hamiltonianOp a F * apOp a
      = (hamiltonianOp a F * apOp a - apOp a * hamiltonianOp a F) +
          apOp a * hamiltonianOp a F := by abel
    _ = (4 * a) • apOp a + apOp a * hamiltonianOp a F := by rw [h]
    _ = apOp a * (hamiltonianOp a F + (4 * a) • 1) := by
        simp [mul_add]; abel

/-- Intertwining identity `A⁻ H = (H + 4a) A⁻`. -/
theorem amOp_mul_hamiltonianOp (a : ℂ) (F : Polynomial ℂ) :
    amOp a * hamiltonianOp a F =
      (hamiltonianOp a F + (4 * a) • (1 : Module.End ℂ SmoothPlane)) * amOp a := by
  have h := lie_hamiltonianOp_amOp a F
  rw [Ring.lie_def] at h
  calc amOp a * hamiltonianOp a F
      = -(hamiltonianOp a F * amOp a - amOp a * hamiltonianOp a F) +
          hamiltonianOp a F * amOp a := by abel
    _ = -(-(4 * a) • amOp a) + hamiltonianOp a F * amOp a := by rw [h]
    _ = (hamiltonianOp a F + (4 * a) • 1) * amOp a := by
        simp [add_mul]; abel

/-- Commutator `[H, B⁺] = 4a B⁺ + 4 F''(\bar z) A⁺`. -/
theorem lie_hamiltonianOp_bpOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅hamiltonianOp a F, bpOp a F⁆ =
      (4 * a) • bpOp a F +
        (4 : ℂ) • (mulOp (polyZBar (Polynomial.derivative F).derivative) * apOp a) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hamiltonianOp_apply, bpOp_apply, mulOp_apply, apOp_apply, map_add, map_sub,
    Derivation.map_smul, Derivation.leibniz, dz_zCoord, dzBar_zCoord, dzBar_zBarCoord,
    dz_polyZBar, dzBar_polyZBar, mul_zero, add_zero, zero_add, mul_one, smul_eq_mul,
    SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul]
  have hcomm2 := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm (dzBar f))
  linear_combination (-4 : ℂ) * hcomm2

/-- Commutator `[H, B⁻] = -4a B⁻ - 4 F''(\bar z) A⁻`. -/
theorem lie_hamiltonianOp_bmOp (a : ℂ) (F : Polynomial ℂ) :
    ⁅hamiltonianOp a F, bmOp a F⁆ =
      -(4 * a) • bmOp a F -
        (4 : ℂ) • (mulOp (polyZBar (Polynomial.derivative F).derivative) * amOp a) := by
  ext f z
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, hamiltonianOp_apply,
    bmOp_apply, mulOp_apply, amOp_apply, map_add, Derivation.map_smul, Derivation.leibniz,
    dz_zCoord, dzBar_zCoord, dzBar_zBarCoord, dz_polyZBar, dzBar_polyZBar, mul_zero, add_zero,
    zero_add, mul_one, smul_eq_mul, SmoothPlane.coe_sub, SmoothPlane.coe_add, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul]
  have hcomm2 := congrArg (fun h : SmoothPlane ↦ h z) (dz_dzBar_comm (dzBar f))
  linear_combination (-4 : ℂ) * hcomm2

/-! ### Eigenvalues, eigenfunctions, and ladder actions (Eqs. (8)–(11), (14)) -/

/-- Harmonic oscillator energy levels `E_n = 4 a (n + 1)`. -/
def energyLevel (a : ℂ) (n : ℕ) : ℂ :=
  4 * a * ((n : ℂ) + 1)

lemma energyLevel_def (a : ℂ) (n : ℕ) : energyLevel a n = 4 * a * ((n : ℂ) + 1) := by rfl

/-- Ground-state wavefunction `Ψ₀(z, \bar z) = exp(-a z \bar z - F(\bar z))`. -/
noncomputable def psiZero (a : ℂ) (F : Polynomial ℂ) : SmoothPlane :=
  cexpOf (-(a • (zCoord * zBarCoord)) - polyZBar F)

@[simp]
lemma psiZero_apply (a : ℂ) (F : Polynomial ℂ) (z : ℂ) :
    psiZero a F z = Complex.exp (-(a * (z * conj z)) - F.eval (conj z)) := by
  simp [psiZero]

/-- Unnormalized or normalized excited eigenfunctions
`Ψ_{n,0}(z, \bar z) = c \bar z^n exp(-a z \bar z - F(\bar z))`. -/
noncomputable def psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) : SmoothPlane :=
  c • (zBarCoord ^ n * psiZero a F)

@[simp]
lemma psiEig_apply (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) (z : ℂ) :
    psiEig a F c n z = c * conj z ^ n * psiZero a F z := by
  simp [psiEig, mul_assoc]

@[simp]
lemma psiEig_zero (a : ℂ) (F : Polynomial ℂ) (c : ℂ) :
    psiEig a F c 0 = c • psiZero a F := by
  ext z; simp

@[simp]
lemma dz_psiZero (a : ℂ) (F : Polynomial ℂ) :
    dz (psiZero a F) = -(a • (zBarCoord * psiZero a F)) := by
  ext z
  simp only [psiZero, dz_cexpOf, map_sub, map_neg, Derivation.map_smul, Derivation.leibniz,
    dz_zCoord, dz_zBarCoord, mul_zero, mul_one, dz_polyZBar, sub_zero, smul_eq_mul,
    SmoothPlane.coe_neg, SmoothPlane.coe_smul, SmoothPlane.coe_mul]
  ring_nf

@[simp]
lemma dzBar_psiZero (a : ℂ) (F : Polynomial ℂ) :
    dzBar (psiZero a F) =
      (-(a • zCoord) - polyZBar (Polynomial.derivative F)) * psiZero a F := by
  ext z
  simp only [psiZero, dzBar_cexpOf, map_sub, map_neg, Derivation.map_smul, Derivation.leibniz,
    dzBar_zCoord, dzBar_zBarCoord, mul_zero, mul_one, dzBar_polyZBar, smul_eq_mul,
    SmoothPlane.coe_mul, SmoothPlane.coe_sub, SmoothPlane.coe_neg, SmoothPlane.coe_smul]
  ring_nf

lemma amOp_psiZero (a : ℂ) (F : Polynomial ℂ) : amOp a (psiZero a F) = 0 := by
  ext z; simp [amOp_apply]

lemma bmOp_psiZero (a : ℂ) (F : Polynomial ℂ) : bmOp a F (psiZero a F) = 0 := by
  ext z; simp [bmOp_apply]; ring

lemma apOp_psiZero (a : ℂ) (F : Polynomial ℂ) :
    apOp a (psiZero a F) = (-2 * a) • (zBarCoord * psiZero a F) := by
  ext z; simp [apOp_apply]; ring

lemma hamiltonianOp_psiZero (a : ℂ) (F : Polynomial ℂ) :
    hamiltonianOp a F (psiZero a F) = (4 * a) • psiZero a F := by
  rw [hamiltonianOp_eq_ladder_algebra]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    amOp_psiZero, bmOp_psiZero, map_zero, add_zero, smul_zero, zero_add]

private lemma dz_zBarCoord_pow (n : ℕ) : dz (zBarCoord ^ n) = 0 := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, dz_zBarCoord, ih, smul_zero, zero_add, smul_zero]

private lemma dzBar_zBarCoord_pow (n : ℕ) :
    dzBar (zBarCoord ^ n) = (n : ℂ) • (zBarCoord ^ (n - 1)) := by
  induction n with
  | zero => simp [Derivation.map_one_eq_zero]
  | succ n ih =>
    simp only [pow_succ, Derivation.leibniz, dzBar_zBarCoord, ih, smul_eq_mul, mul_one]
    ext z
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, SmoothPlane.coe_add, SmoothPlane.coe_mul,
        SmoothPlane.coe_smul, SmoothPlane.coe_pow, zBarCoord_apply, pow_succ]
      push_cast
      ring

/-- Action of `A⁺` on `Ψ_{n,0}`. -/
theorem apOp_psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    apOp a (psiEig a F c n) = -(2 * a * c) • (zBarCoord ^ (n + 1) * psiZero a F) := by
  ext z
  simp only [psiEig, apOp_apply, Derivation.map_smul, Derivation.leibniz, dz_zBarCoord_pow,
    dz_psiZero, smul_eq_mul, mul_zero, add_zero, SmoothPlane.coe_sub, SmoothPlane.coe_smul,
    SmoothPlane.coe_mul, SmoothPlane.coe_neg, SmoothPlane.coe_pow, zBarCoord_apply, pow_succ]
  ring

/-- Normalized raising action `A⁺ Ψ_{n,0} = -2a (c_{n,0} / c_{n+1,0}) Ψ_{n+1,0}`. -/
theorem apOp_psiEig_norm (a : ℂ) (F : Polynomial ℂ) {c cNext : ℂ} (hc : cNext ≠ 0) (n : ℕ) :
    apOp a (psiEig a F c n) = (-(2 * a) * (c / cNext)) • psiEig a F cNext (n + 1) := by
  rw [apOp_psiEig]
  ext z
  simp only [psiEig_apply, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    zBarCoord_apply]
  field_simp [hc]

/-- Power identity `(A⁺)^n Ψ₀ = (-2a)^n \bar z^n Ψ₀`. -/
theorem apOp_pow_psiZero (a : ℂ) (F : Polynomial ℂ) (n : ℕ) :
    (apOp a ^ n) (psiZero a F) = (-2 * a) ^ n • (zBarCoord ^ n * psiZero a F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    have h := apOp_psiEig a F ((-2 * a) ^ n) n
    simpa [psiEig, pow_succ'] using h

/-- Annihilation `A⁻ Ψ_{n,0} = 0` for all `n`. -/
theorem amOp_psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    amOp a (psiEig a F c n) = 0 := by
  ext z
  simp only [psiEig, amOp_apply, Derivation.map_smul, Derivation.leibniz, dz_zBarCoord_pow,
    dz_psiZero, smul_eq_mul, SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_neg,
    SmoothPlane.coe_mul, SmoothPlane.coe_zero]
  ring

/-- Lowering action of `B⁻` on `Ψ_{n,0}`. -/
theorem bmOp_psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    bmOp a F (psiEig a F c n) = ((n : ℂ) * c) • (zBarCoord ^ (n - 1) * psiZero a F) := by
  ext z
  simp only [psiEig, bmOp_apply, Derivation.map_smul, Derivation.leibniz, dzBar_zBarCoord_pow,
    dzBar_psiZero, smul_eq_mul, SmoothPlane.coe_add, SmoothPlane.coe_smul, SmoothPlane.coe_mul,
    SmoothPlane.coe_sub, SmoothPlane.coe_neg]
  ring

/-- Normalized lowering action `B⁻ Ψ_{n,0} = n (c_{n,0} / c_{n-1,0}) Ψ_{n-1,0}`. -/
theorem bmOp_psiEig_norm (a : ℂ) (F : Polynomial ℂ) {c cPrev : ℂ} (hc : cPrev ≠ 0)
    (n : ℕ) :
    bmOp a F (psiEig a F c n) = ((n : ℂ) * (c / cPrev)) • psiEig a F cPrev (n - 1) := by
  rw [bmOp_psiEig]
  ext z
  simp only [psiEig_apply, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
    zBarCoord_apply]
  field_simp [hc]

/-- Eigenvalue equation `H Ψ_{n,0} = E_n Ψ_{n,0}` for all `a`, `F`, `c`, `n`. -/
theorem hamiltonianOp_psiEig (a : ℂ) (F : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    hamiltonianOp a F (psiEig a F c n) = energyLevel a n • psiEig a F c n := by
  rw [hamiltonianOp_eq_ladder_algebra]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    amOp_psiEig, map_zero, add_zero, bmOp_psiEig]
  have h1 : apOp a (((n : ℂ) * c) • (zBarCoord ^ (n - 1) * psiZero a F)) =
      (-2 * a * (n : ℂ)) • psiEig a F c n := by
    cases n with
    | zero => simp
    | succ k =>
      have h := apOp_psiEig a F (((k + 1 : ℕ) : ℂ) * c) k
      rw [Nat.add_sub_cancel]
      change apOp a (psiEig a F (((k + 1 : ℕ) : ℂ) * c) k) = _
      rw [h]
      ext z
      simp only [psiEig_apply, SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow,
        zBarCoord_apply]
      ring
  rw [h1]
  ext z
  simp only [energyLevel, SmoothPlane.coe_add, SmoothPlane.coe_smul]
  ring

/-! ### `P₂T` symmetry of `H` and `Ψ_{n,0}` -/

/-- `P₂T` commutes with `hamiltonianOp a F` when `a` and the coefficients of `F` are real. -/
theorem p2TOp_hamiltonianOp {a : ℂ} {F : Polynomial ℂ} (ha : a.im = 0)
    (hF : ∀ k, (F.coeff k).im = 0) (f : SmoothPlane) :
    p2TOp (hamiltonianOp a F f) = hamiltonianOp a F (p2TOp f) := by
  have ha_conj : conj a = a := Complex.conj_eq_iff_im.mpr ha
  have hF' : ∀ k, ((Polynomial.derivative F).coeff k).im = 0 := by
    intro k
    rw [Polynomial.coeff_derivative]
    simp [hF (k + 1)]
  simp only [hamiltonianOp_apply, p2TOp_add, p2TOp_mul, p2TOp_smul, p2TOp_zCoord, p2TOp_zBarCoord,
    p2TOp_polyZBar hF', dz_p2TOp, dzBar_p2TOp]
  have h4 : conj (4 : ℂ) = 4 := Complex.ext (by simp) (by simp)
  have h1 : conj (-4 : ℂ) = -4 := by simp [h4]
  have h2 : conj (4 * a ^ 2) = 4 * a ^ 2 := by simp [h4, ha_conj]
  have h3 : conj (4 * a) = 4 * a := by simp [h4, ha_conj]
  rw [h1, h2, h3]

/-- `P₂T` invariance of `Ψ_{n,0}` when `a`, `c`, and coefficients of `F` are real
(eigenvalue `+1` under `P₂T`). -/
theorem p2TOp_psiEig {a : ℂ} {F : Polynomial ℂ} {c : ℂ} (ha : a.im = 0)
    (hF : ∀ k, (F.coeff k).im = 0) (hc : c.im = 0) (n : ℕ) :
    p2TOp (psiEig a F c n) = psiEig a F c n := by
  have ha_conj : conj a = a := Complex.conj_eq_iff_im.mpr ha
  have hc_conj : conj c = c := Complex.conj_eq_iff_im.mpr hc
  have hz : p2TOp (psiZero a F) = psiZero a F := by
    rw [psiZero, p2TOp_cexpOf]
    congr 1
    ext z
    simp only [p2TOp_apply, SmoothPlane.coe_sub, SmoothPlane.coe_neg, SmoothPlane.coe_smul,
      SmoothPlane.coe_mul, zCoord_apply, zBarCoord_apply, polyZBar_apply, map_sub, map_neg,
      map_mul, conj_conj, ha_conj]
    congr 2
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hF k)]
  ext z
  simp only [psiEig, p2TOp_smul, p2TOp_mul, hc_conj]
  rw [show p2TOp (zBarCoord ^ n) = zBarCoord ^ n from by
    ext w; simp, hz]

end Papers.arxiv_2111_01617
