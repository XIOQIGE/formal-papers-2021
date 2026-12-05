module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence

import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Composition Minors, Plücker Identity, and Conclusions 1–3 (`arXiv:2103.17036v1`, Section 1.6)

This module formalizes the minor calculus and Gauss's Conclusions 1–3 from Section 1.6 of Celis
and Almeida on composition of integral binary quadratic forms: the six minors `P..U` and Plücker
identity (`compP..compU`, `compMinorGcd_eq_gcd_minors`, `plucker_identity`), minor divisibility
and quadratic proportionality helpers (`dvd_minors_of_compMinorGcd`, `bqf_ext_of_eval`,
`quad_sq_prop`, `two_dvd_sub_add_of_dvd`, `nat_dvd_gcd_of_dvd`, `int_gcd_sq`), specialization
identities (`comp_det_sq_left`, `comp_det_sq_right`), and Conclusions 1–3 (`conclusion1`,
`conclusion1_rat`, `conclusion2_dvd`, `conclusion2_same_sign`,
`not_isTransformableInto_of_gcd_lt_det`, `conclusion3_compMinorGcd`, `conclusion3_gcd_det`).

## Source correspondence & notes

* `main.tex` (`arXiv:2103.17036v1`), lines 890–920.
* Notes: line 909 omits subscript `1` in `α₁ a + 2 β₁ b + γ₁ c = m₁`. Conclusions 1 and 3 require
  `gaussDet F ≠ 0`; Conclusion 2's divisibility (`conclusion2_dvd`) holds unconditionally for all
  `gaussDet F`, while its lower-bound formulation holds in `|D|` and requires
  `d₁ m₂² ≠ 0 ∨ d₂ m₁² ≠ 0`.
-/

public section

namespace Papers.arxiv_2103_17036

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### Six minors, Plücker relation, and helpers (`main.tex:904-915`) -/

/-- Minor `P = p₁ q₂ - q₁ p₂`. -/
def compP (p₁ p₂ _p₃ _p₄ q₁ q₂ _q₃ _q₄ : ℤ) : ℤ := p₁ * q₂ - q₁ * p₂
/-- Definitional formula for `compP`. -/
theorem compP_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₁ * q₂ - q₁ * p₂ := by rfl

/-- Minor `Q = p₁ q₃ - q₁ p₃`. -/
def compQ (p₁ _p₂ p₃ _p₄ q₁ _q₂ q₃ _q₄ : ℤ) : ℤ := p₁ * q₃ - q₁ * p₃
/-- Definitional formula for `compQ`. -/
theorem compQ_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₁ * q₃ - q₁ * p₃ := by rfl

/-- Minor `R = p₁ q₄ - q₁ p₄`. -/
def compR (p₁ _p₂ _p₃ p₄ q₁ _q₂ _q₃ q₄ : ℤ) : ℤ := p₁ * q₄ - q₁ * p₄
/-- Definitional formula for `compR`. -/
theorem compR_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₁ * q₄ - q₁ * p₄ := by rfl

/-- Minor `S = p₂ q₃ - q₂ p₃`. -/
def compS (_p₁ p₂ p₃ _p₄ _q₁ q₂ q₃ _q₄ : ℤ) : ℤ := p₂ * q₃ - q₂ * p₃
/-- Definitional formula for `compS`. -/
theorem compS_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₂ * q₃ - q₂ * p₃ := by rfl

/-- Minor `T = p₂ q₄ - q₂ p₄`. -/
def compT (_p₁ p₂ _p₃ p₄ _q₁ q₂ _q₃ q₄ : ℤ) : ℤ := p₂ * q₄ - q₂ * p₄
/-- Definitional formula for `compT`. -/
theorem compT_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₂ * q₄ - q₂ * p₄ := by rfl

/-- Minor `U = p₃ q₄ - q₃ p₄`. -/
def compU (_p₁ _p₂ p₃ p₄ _q₁ _q₂ q₃ q₄ : ℤ) : ℤ := p₃ * q₄ - q₃ * p₄
/-- Definitional formula for `compU`. -/
theorem compU_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = p₃ * q₄ - q₃ * p₄ := by rfl

/-- Expression of `compMinorGcd` in terms of `compP..compU`. -/
theorem compMinorGcd_eq_gcd_minors (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ =
      Int.gcd (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (Int.gcd (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
        (Int.gcd (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (Int.gcd (compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
          (Int.gcd (compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄))))) := by
  rw [compMinorGcd_def, compP_def, compQ_def, compR_def, compS_def, compT_def, compU_def]

/-- Plücker relation `P U - Q T + R S = 0` among the six minors. -/
theorem plucker_identity (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ -
      compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
      compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
  simp only [compP_def, compQ_def, compR_def, compS_def, compT_def, compU_def]; ring

/-- The minor gcd `compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄` divides each of the six `2 × 2`
minors `compP..compU`. -/
theorem dvd_minors_of_compMinorGcd (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    let k : ℤ := compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
    k ∣ compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧ k ∣ compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
    k ∣ compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧ k ∣ compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
    k ∣ compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧ k ∣ compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
  rw [compMinorGcd_eq_gcd_minors]
  refine ⟨Int.gcd_dvd_left _ _,
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
        (Int.gcd_dvd_left _ _)))),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _)
        (Int.gcd_dvd_right _ _))))⟩

/-- Two integer binary quadratic forms with identical evaluations at all `(x, y)` are equal. -/
theorem bqf_ext_of_eval {f g : BinaryQuadraticForm ℤ}
    (h : ∀ x y : ℤ, f.eval x y = g.eval x y) : f = g := by
  have h10 := h 1 0; have h01 := h 0 1; have h11 := h 1 1
  simp only [eval_def] at h10 h01 h11; ext <;> linarith

/-- Polynomial identity `D (u x² + v x y + w y²)² = d (a x² + b x y + c y²)²` over `ℤ` for
`D ≠ 0` implies coefficient proportionality and the six product identities `D u² = d a²` through
`D w² = d c²`. -/
theorem quad_sq_prop {D d u v w a b c : ℤ} (hD : D ≠ 0)
    (h : ∀ x y : ℤ, D * (u * x ^ 2 + v * x * y + w * y ^ 2) ^ 2 =
      d * (a * x ^ 2 + b * x * y + c * y ^ 2) ^ 2) :
    (u * b = v * a ∧ u * c = w * a ∧ v * c = w * b) ∧
      (D * u ^ 2 = d * a ^ 2 ∧ D * u * v = d * a * b ∧ D * u * w = d * a * c ∧
        D * v ^ 2 = d * b ^ 2 ∧ D * v * w = d * b * c ∧ D * w ^ 2 = d * c ^ 2) := by
  have h10 : D * u ^ 2 = d * a ^ 2 := by simpa using h 1 0
  have h01 : D * w ^ 2 = d * c ^ 2 := by simpa using h 0 1
  have h11 : D * (u + v + w) ^ 2 = d * (a + b + c) ^ 2 := by simpa using h 1 1
  have h1m1 : D * (u - v + w) ^ 2 = d * (a - b + c) ^ 2 := by
    simpa [sub_eq_add_neg] using h 1 (-1)
  have h12 := h 1 2
  have hp2 : D * (v ^ 2 + 2 * u * w) = d * (b ^ 2 + 2 * a * c) := by
    have : 2 * (D * (v ^ 2 + 2 * u * w)) = 2 * (d * (b ^ 2 + 2 * a * c)) := by
      linear_combination h11 + h1m1 - 2 * h10 - 2 * h01
    omega
  have hp1 : D * u * v = d * a * b := by
    have hA : 4 * ((D * u * v - d * a * b) + (D * v * w - d * b * c)) = 0 := by
      linear_combination h11 - h1m1
    have hB : 4 * ((D * u * v - d * a * b) + 4 * (D * v * w - d * b * c)) = 0 := by
      linear_combination h12 - h10 - 16 * h01 - 4 * hp2
    omega
  have hp3 : D * v * w = d * b * c := by
    have : 4 * ((D * u * v - d * a * b) + (D * v * w - d * b * c)) = 0 := by
      linear_combination h11 - h1m1
    omega
  have huw : D * u * w = d * a * c := by
    by_cases hu : u = 0
    · subst hu; rw [zero_pow two_ne_zero, mul_zero] at h10
      rcases mul_eq_zero.mp h10.symm with rfl | ha0
      · simp
      · have : a = 0 := sq_eq_zero_iff.mp ha0; subst this; simp
    · have ha : a ≠ 0 := fun ha0 ↦ hu (by simpa [ha0, hD] using h10)
      have hub : u * b = v * a := by
        have hm : D * u * (u * b - v * a) = 0 := by linear_combination b * h10 - a * hp1
        linarith [(mul_eq_zero.mp hm).resolve_left (mul_ne_zero hD hu)]
      have hm : 2 * u ^ 2 * a ^ 2 * (D * u * w - d * a * c) = 0 := by
        linear_combination u ^ 2 * a ^ 2 * hp2 +
          D * u ^ 2 * (v * a + u * b) * sub_eq_zero.mpr hub - b ^ 2 * u ^ 2 * h10
      linarith [(mul_eq_zero.mp hm).resolve_left (by positivity)]
  have hv2 : D * v ^ 2 = d * b ^ 2 := by linear_combination hp2 - 2 * huw
  have hprop : ∀ {x y p q : ℤ}, D * x ^ 2 = d * p ^ 2 → D * x * y = d * p * q →
      D * y ^ 2 = d * q ^ 2 → x * q = y * p := fun {x y p q} hxx hxy hyy ↦ sub_eq_zero.mp <|
    sq_eq_zero_iff.mp <| by
      have hsq : D * (x * q - y * p) ^ 2 = 0 := by
        linear_combination q ^ 2 * hxx - 2 * p * q * hxy + p ^ 2 * hyy
      simpa [hD] using hsq
  exact ⟨⟨hprop h10 hp1 hv2, hprop h10 huw h01, hprop hv2 hp3 h01⟩,
    ⟨h10, hp1, huw, hv2, hp3, h01⟩⟩

/-- If `2` divides `(x - y) * (x + y)` in `ℤ`, then `2` divides both `x - y` and `x + y`. -/
theorem two_dvd_sub_add_of_dvd {x y : ℤ} (h : (2 : ℤ) ∣ (x - y) * (x + y)) :
    (2 : ℤ) ∣ x - y ∧ (2 : ℤ) ∣ x + y := by
  have hm := Int.emod_eq_zero_of_dvd h; rw [Int.mul_emod] at hm
  rcases Int.emod_two_eq_zero_or_one (x - y) with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one (x + y) with h2 | h2 <;>
    simp only [h1, h2] at hm <;> norm_num at hm <;>
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩

/-- Lift divisibility by `n : ℕ` on two integers to divisibility of `Int.gcd a b`. -/
theorem nat_dvd_gcd_of_dvd {n : ℕ} {a b : ℤ} (ha : (n : ℤ) ∣ a) (hb : (n : ℤ) ∣ b) :
    (n : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr (Int.dvd_gcd ha hb)

private theorem nat_gcd_sq (m n : ℕ) : Nat.gcd (m ^ 2) (n ^ 2) = (Nat.gcd m n) ^ 2 := by
  by_cases hg : Nat.gcd m n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg; simp
  · obtain ⟨m', n', hcop, hm, hn⟩ := Nat.exists_coprime m n
    have hmsq : m ^ 2 = m' ^ 2 * (m.gcd n) ^ 2 := by rw [← mul_pow]; exact congrArg (· ^ 2) hm
    have hnsq : n ^ 2 = n' ^ 2 * (m.gcd n) ^ 2 := by rw [← mul_pow]; exact congrArg (· ^ 2) hn
    rw [hmsq, hnsq, Nat.gcd_mul_right, (hcop.pow 2 2).gcd_eq_one, one_mul]

/-- Squaring commutes with `Int.gcd`: `Int.gcd (a ^ 2) (b ^ 2) = (Int.gcd a b) ^ 2`. -/
theorem int_gcd_sq (a b : ℤ) : Int.gcd (a ^ 2) (b ^ 2) = (Int.gcd a b) ^ 2 := by
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, nat_gcd_sq]

/-! ### Specialization identities and Conclusions 1–3 (`main.tex:915-920`) -/

private theorem gaussDet_smul {M : ℤ} {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    gaussDet (M • f) = M ^ 2 * gaussDet f := by
  have h4 : 4 * gaussDet (M • f) = 4 * (M ^ 2 * gaussDet f) := by
    rw [four_mul_gaussDet_eq_discrim (isGaussForm_smul M hf), discrim_smul',
      ← four_mul_gaussDet_eq_discrim hf]; ring
  omega

private theorem comp_det_sq_of_subst {F f : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf : IsGaussForm f) (M : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ)
    (h : ∀ x y : ℤ, (substForm M F).eval x y = (k • f).eval x y) :
    gaussDet F * M.det ^ 2 = gaussDet f * k ^ 2 := by
  have hdet := congrArg gaussDet (bqf_ext_of_eval h)
  rw [gaussDet_substForm M hfF, gaussDet_smul hf] at hdet; rw [hdet, mul_comm]

/-- Specialization identity for fixed `(x₁, y₁)` (`main.tex:916`). -/
theorem comp_det_sq_left {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₂ : IsGaussForm f₂) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (x₁ y₁ : ℤ) :
    gaussDet F * (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₁ ^ 2 +
      (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₁ * y₁ +
      compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₁ ^ 2) ^ 2 = gaussDet f₂ * (f₁.eval x₁ y₁) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![p₁ * x₁ + p₃ * y₁, p₂ * x₁ + p₄ * y₁; q₁ * x₁ + q₃ * y₁, q₂ * x₁ + q₄ * y₁]
  have hdet : M.det = compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₁ ^ 2 +
      (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₁ * y₁ +
      compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₁ ^ 2 := by
    rw [Matrix.det_fin_two]; simp [M, compP_def, compR_def, compS_def, compU_def]; ring
  rw [← hdet]; exact comp_det_sq_of_subst hfF hf₂ M (f₁.eval x₁ y₁) fun x₂ y₂ ↦ by
    rw [substForm_eval, eval_smul', ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> ring

/-- Specialization identity for fixed `(x₂, y₂)` (`main.tex:916`). -/
theorem comp_det_sq_right {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (x₂ y₂ : ℤ) :
    gaussDet F * (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₂ ^ 2 +
      (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₂ * y₂ +
      compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₂ ^ 2) ^ 2 = gaussDet f₁ * (f₂.eval x₂ y₂) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![p₁ * x₂ + p₂ * y₂, p₃ * x₂ + p₄ * y₂; q₁ * x₂ + q₂ * y₂, q₃ * x₂ + q₄ * y₂]
  have hdet : M.det = compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * x₂ ^ 2 +
      (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * x₂ * y₂ +
      compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ * y₂ ^ 2 := by
    rw [Matrix.det_fin_two]; simp [M, compQ_def, compR_def, compS_def, compT_def]; ring
  rw [← hdet]; exact comp_det_sq_of_subst hfF hf₁ M (f₂.eval x₂ y₂) fun x₁ y₁ ↦ by
    rw [substForm_eval, eval_smul', mul_comm (f₂.eval x₂ y₂),
      ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1 <;> ring

/-- Gauss's Conclusion 1 (`main.tex:916`): for `gaussDet F ≠ 0`, the minors `(P, R - S, U)` and
`(Q, R + S, T)` are proportional to `f₁` and `f₂` via `K₂, K₁`, with `m₁² d₂ = D K₂²` and
`m₂² d₁ = D K₁²`. -/
theorem conclusion1 {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hD : gaussDet F ≠ 0) {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℤ}
    (hbez₁ : α₁ * f₁.a + β₁ * f₁.b + γ₁ * f₁.c = f₁.content)
    (hbez₂ : α₂ * f₂.a + β₂ * f₂.b + γ₂ * f₂.c = f₂.content) :
    let P := compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let Q := compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
    let R := compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let S := compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
    let T := compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let U := compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
    let K₂ := α₁ * P + β₁ * (R - S) + γ₁ * U
    let K₁ := α₂ * Q + β₂ * (R + S) + γ₂ * T
    (f₁.content : ℤ) * P = f₁.a * K₂ ∧ (f₁.content : ℤ) * (R - S) = f₁.b * K₂ ∧
      (f₁.content : ℤ) * U = f₁.c * K₂ ∧ (f₂.content : ℤ) * Q = f₂.a * K₁ ∧
      (f₂.content : ℤ) * (R + S) = f₂.b * K₁ ∧ (f₂.content : ℤ) * T = f₂.c * K₁ ∧
      (f₁.content : ℤ) ^ 2 * gaussDet f₂ = gaussDet F * K₂ ^ 2 ∧
      (f₂.content : ℤ) ^ 2 * gaussDet f₁ = gaussDet F * K₁ ^ 2 := by
  dsimp only
  obtain ⟨⟨hL12, hL13, hL23⟩, ⟨hLp, hLpr, hLpu, hLr, hLru, hLu⟩⟩ := quad_sq_prop hD fun x y ↦ by
    simpa [eval_def] using comp_det_sq_left hfF hf₂ htrans x y
  obtain ⟨⟨hR12, hR13, hR23⟩, ⟨hRp, hRpr, hRpt, hRr, hRrt, hRt⟩⟩ := quad_sq_prop hD fun x y ↦ by
    simpa [eval_def] using comp_det_sq_right hfF hf₁ htrans x y
  have hm₁ : ((f₁.content : ℤ)) ^ 2 = (α₁ * f₁.a + β₁ * f₁.b + γ₁ * f₁.c) ^ 2 := by rw [hbez₁]
  have hm₂ : ((f₂.content : ℤ)) ^ 2 = (α₂ * f₂.a + β₂ * f₂.b + γ₂ * f₂.c) ^ 2 := by rw [hbez₂]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * hbez₁ + β₁ * hL12 + γ₁ * hL13
  · linear_combination -(compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) *
      hbez₁ - α₁ * hL12 + γ₁ * hL23
  · linear_combination -(compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * hbez₁ - α₁ * hL13 - β₁ * hL23
  · linear_combination -(compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * hbez₂ + β₂ * hR12 + γ₂ * hR13
  · linear_combination -(compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) *
      hbez₂ - α₂ * hR12 + γ₂ * hR23
  · linear_combination -(compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) * hbez₂ - α₂ * hR13 - β₂ * hR23
  · linear_combination gaussDet f₂ * hm₁ - α₁ ^ 2 * hLp - 2 * α₁ * β₁ * hLpr -
      2 * α₁ * γ₁ * hLpu - β₁ ^ 2 * hLr - 2 * β₁ * γ₁ * hLru - γ₁ ^ 2 * hLu
  · linear_combination gaussDet f₁ * hm₂ - α₂ ^ 2 * hRp - 2 * α₂ * β₂ * hRpr -
      2 * α₂ * γ₂ * hRpt - β₂ ^ 2 * hRr - 2 * β₂ * γ₂ * hRrt - γ₂ ^ 2 * hRt

/-- Rational form of Conclusion 1 (`main.tex:916`): `d₁ = D n₁²` and `d₂ = D n₂²`. -/
theorem conclusion1_rat {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0)
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hD : gaussDet F ≠ 0) :
    ∃ n₁ n₂ : ℚ, (gaussDet f₁ : ℚ) = gaussDet F * n₁ ^ 2 ∧
      (gaussDet f₂ : ℚ) = gaussDet F * n₂ ^ 2 ∧
      ∃ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℤ,
        α₁ * f₁.a + β₁ * f₁.b + γ₁ * f₁.c = f₁.content ∧
        α₂ * f₂.a + β₂ * f₂.b + γ₂ * f₂.c = f₂.content ∧
        (f₁.content : ℚ) * n₂ =
          α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
            β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
            γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
        (f₂.content : ℚ) * n₁ =
          α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
            β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
            γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
  obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
  obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
  have hc := conclusion1 hfF hf₁ hf₂ htrans hD hbez₁ hbez₂; dsimp only at hc
  have hm₁ : (f₁.content : ℚ) ≠ 0 := by exact_mod_cast ((f₁.content_pos_iff).mpr hf₁0).ne'
  have hm₂ : (f₂.content : ℚ) ≠ 0 := by exact_mod_cast ((f₂.content_pos_iff).mpr hf₂0).ne'
  let K₂ := α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
    β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
    γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  let K₁ := α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
    β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
    γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  refine ⟨(K₁ : ℚ) / f₂.content, (K₂ : ℚ) / f₁.content, ?_, ?_,
    α₁, β₁, γ₁, α₂, β₂, γ₂, hbez₁, hbez₂, ?_, ?_⟩
  · have hq : ((f₂.content : ℚ) ^ 2) * (gaussDet f₁ : ℚ) = (gaussDet F : ℚ) * (K₁ : ℚ) ^ 2 := by
      exact_mod_cast hc.2.2.2.2.2.2.2
    field_simp [hm₂]; linarith
  · have hq : ((f₁.content : ℚ) ^ 2) * (gaussDet f₂ : ℚ) = (gaussDet F : ℚ) * (K₂ : ℚ) ^ 2 := by
      exact_mod_cast hc.2.2.2.2.2.2.1
    field_simp [hm₁]; linarith
  · field_simp [hm₁]; push_cast [K₂]; ring
  · field_simp [hm₂]; push_cast [K₁]; ring

/-- Gauss's Conclusion 2a (`main.tex:917`): `D` divides `d₁ m₂²` and `d₂ m₁²` unconditionally. -/
theorem conclusion2_dvd {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂)
    (htrans : IsTransformableInto F f₁ f₂) :
    gaussDet F ∣ gaussDet f₁ * (f₂.content : ℤ) ^ 2 ∧
      gaussDet F ∣ gaussDet f₂ * (f₁.content : ℤ) ^ 2 := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htw⟩ := isTransformableInto_iff.mp htrans
  by_cases hD : gaussDet F ≠ 0
  · obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
    obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
    have hc := conclusion1 hfF hf₁ hf₂ htw hD hbez₁ hbez₂; dsimp only at hc
    exact ⟨⟨_, by rw [mul_comm, hc.2.2.2.2.2.2.2]⟩, ⟨_, by rw [mul_comm, hc.2.2.2.2.2.2.1]⟩⟩
  · push Not at hD
    have hleft : gaussDet f₁ * (f₂.content : ℤ) ^ 2 = 0 := by
      by_cases hf₂0 : f₂ = 0
      · simp [hf₂0, content_zero]
      · have hex : ∃ x₂ y₂ : ℤ, f₂.eval x₂ y₂ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hf₂0 (bqf_ext_of_eval fun x y ↦ by rw [hall x y, eval_zero])
        obtain ⟨x₂, y₂, hx₂⟩ := hex
        have hsq := comp_det_sq_right hfF hf₁ htw x₂ y₂
        rw [hD, zero_mul] at hsq
        have hd₁ : gaussDet f₁ = 0 :=
          (mul_eq_zero.mp hsq.symm).resolve_right (pow_ne_zero 2 hx₂)
        simp [hd₁]
    have hright : gaussDet f₂ * (f₁.content : ℤ) ^ 2 = 0 := by
      by_cases hf₁0 : f₁ = 0
      · simp [hf₁0, content_zero]
      · have hex : ∃ x₁ y₁ : ℤ, f₁.eval x₁ y₁ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hf₁0 (bqf_ext_of_eval fun x y ↦ by rw [hall x y, eval_zero])
        obtain ⟨x₁, y₁, hx₁⟩ := hex
        have hsq := comp_det_sq_left hfF hf₂ htw x₁ y₁
        rw [hD, zero_mul] at hsq
        have hd₂ : gaussDet f₂ = 0 :=
          (mul_eq_zero.mp hsq.symm).resolve_right (pow_ne_zero 2 hx₁)
        simp [hd₂]
    rw [hD, hleft, hright]
    exact ⟨dvd_zero 0, dvd_zero 0⟩

/-- Gauss's Conclusion 2b (`main.tex:917`): when `D, d₁, d₂ ≠ 0`, all three share the same strict
sign. -/
theorem conclusion2_same_sign {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂)
    (htrans : IsTransformableInto F f₁ f₂) (hD : gaussDet F ≠ 0)
    (hd₁ : gaussDet f₁ ≠ 0) (hd₂ : gaussDet f₂ ≠ 0) :
    (0 < gaussDet F ↔ 0 < gaussDet f₁) ∧ (0 < gaussDet F ↔ 0 < gaussDet f₂) ∧
      (gaussDet F < 0 ↔ gaussDet f₁ < 0) ∧ (gaussDet F < 0 ↔ gaussDet f₂ < 0) := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htw⟩ := isTransformableInto_iff.mp htrans
  obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
  obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
  have hc := conclusion1 hfF hf₁ hf₂ htw hD hbez₁ hbez₂; dsimp only at hc
  have hsign : ∀ {f g : BinaryQuadraticForm ℤ} {K : ℤ}, gaussDet f ≠ 0 → gaussDet g ≠ 0 →
      (g.content : ℤ) ^ 2 * gaussDet f = gaussDet F * K ^ 2 →
      (0 < gaussDet F ↔ 0 < gaussDet f) := by
    intro f g K hdf hdg heq
    have hg0 : g ≠ 0 := fun h ↦ hdg (by subst h; simp [gaussDet_def, gaussB_def])
    have hm : 0 < (g.content : ℤ) ^ 2 := by have := (g.content_pos_iff).mpr hg0; positivity
    have hK : 0 < K ^ 2 := lt_of_le_of_ne (sq_nonneg K) fun h0 ↦
      mul_ne_zero hm.ne' hdf (by rw [heq, ← h0, mul_zero])
    exact ⟨fun hp ↦ by nlinarith only [heq, hm, hK, hp],
      fun hp ↦ by nlinarith only [heq, hm, hK, hp]⟩
  have he1 := hsign hd₁ hd₂ hc.2.2.2.2.2.2.2
  have he2 := hsign hd₂ hd₁ hc.2.2.2.2.2.2.1
  exact ⟨he1, he2, ⟨fun h ↦ by omega, fun h ↦ by omega⟩, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩

/-- Gauss's Conclusion 2c (`main.tex:917`): if `d₁ m₂² ≠ 0 ∨ d₂ m₁² ≠ 0` and
`|D| > gcd(d₁ m₂², d₂ m₁²)`, no transformable form `F` of determinant `D` exists. -/
theorem not_isTransformableInto_of_gcd_lt_det {F f₁ f₂ : BinaryQuadraticForm ℤ}
    (hfF : IsGaussForm F) (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂)
    (hne : gaussDet f₁ * (f₂.content : ℤ) ^ 2 ≠ 0 ∨
      gaussDet f₂ * (f₁.content : ℤ) ^ 2 ≠ 0)
    (hgt : Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
      (gaussDet f₂ * (f₁.content : ℤ) ^ 2) < (gaussDet F).natAbs) :
    ¬ IsTransformableInto F f₁ f₂ := by
  intro htrans
  obtain ⟨hd1, hd2⟩ := conclusion2_dvd hfF hf₁ hf₂ htrans
  have hdv := Int.dvd_gcd (Int.natAbs_dvd.mpr hd1) (Int.natAbs_dvd.mpr hd2)
  have hgpos : 0 < Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
      (gaussDet f₂ * (f₁.content : ℤ) ^ 2) := by
    rcases hne with h1 | h2
    · exact Int.gcd_pos_of_ne_zero_left _ h1
    · exact Int.gcd_pos_of_ne_zero_right _ h2
  have := Nat.le_of_dvd hgpos hdv; omega

private theorem comp_left_zero_minors {F f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₂ : IsGaussForm f₂) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F 0 f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (hD : gaussDet F ≠ 0) :
    compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
  obtain ⟨-, h⟩ := quad_sq_prop (d := gaussDet f₂) (a := 0) (b := 0) (c := 0) hD fun x y ↦ by
    simpa [eval_zero] using comp_det_sq_left hfF hf₂ htrans x y
  exact ⟨sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.1)),
    sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.1)),
    sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.2.2))⟩

private theorem comp_right_zero_minors {F f₁ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ 0 p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (hD : gaussDet F ≠ 0) :
    compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
  obtain ⟨-, h⟩ := quad_sq_prop (d := gaussDet f₁) (a := 0) (b := 0) (c := 0) hD fun x y ↦ by
    simpa [eval_zero] using comp_det_sq_right hfF hf₁ htrans x y
  exact ⟨sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.1)),
    sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.1)),
    sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.2.2))⟩

/-- Gauss's Conclusion 3a (`main.tex:919`): when `D ≠ 0`, `compMinorGcd = gcd(K₂, K₁)`. -/
theorem conclusion3_compMinorGcd {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hD : gaussDet F ≠ 0) {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℤ}
    (hbez₁ : α₁ * f₁.a + β₁ * f₁.b + γ₁ * f₁.c = f₁.content)
    (hbez₂ : α₂ * f₂.a + β₂ * f₂.b + γ₂ * f₂.c = f₂.content) :
    compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ =
      Int.gcd
        (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
        (α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) := by
  let P := compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let Q := compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  let R := compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let S := compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  let T := compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; let U := compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  let K₂ := α₁ * P + β₁ * (R - S) + γ₁ * U; let K₁ := α₂ * Q + β₂ * (R + S) + γ₂ * T
  obtain ⟨hP, hRS1, hU, hQ, hRS2, hT, hdet2, hdet1⟩ := by
    have hc := conclusion1 hfF hf₁ hf₂ htrans hD hbez₁ hbez₂; dsimp only at hc; exact hc
  set k := compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set g := Int.gcd K₂ K₁
  obtain ⟨hkP, hkQ, hkR, hkS, hkT, hkU⟩ := dvd_minors_of_compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  have hk_dvd_g : k ∣ g := Int.dvd_gcd
    (dvd_add (dvd_add (hkP.mul_left α₁) ((dvd_sub hkR hkS).mul_left β₁)) (hkU.mul_left γ₁))
    (dvd_add (dvd_add (hkQ.mul_left α₂) ((dvd_add hkR hkS).mul_left β₂)) (hkT.mul_left γ₂))
  have hg_dvd_k : g ∣ k := by
    have hm_zero : ∀ {f : BinaryQuadraticForm ℤ} {x y z K : ℤ},
        (f.content : ℤ) * x = f.a * K → (f.content : ℤ) * y = f.b * K →
        (f.content : ℤ) * z = f.c * K → f ≠ 0 → K = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
      intro f x y z K hx hy hz hf0 hK0
      have hm : (f.content : ℤ) ≠ 0 := by exact_mod_cast ((f.content_pos_iff).mpr hf0).ne'
      rw [hK0, mul_zero] at hx hy hz
      exact ⟨(mul_eq_zero.mp hx).resolve_left hm, (mul_eq_zero.mp hy).resolve_left hm,
        (mul_eq_zero.mp hz).resolve_left hm⟩
    by_cases hg0 : g = 0
    · obtain ⟨hK₂0, hK₁0⟩ := Int.gcd_eq_zero_iff.mp hg0
      have hL0 : P = 0 ∧ R - S = 0 ∧ U = 0 := by
        by_cases hf₁0 : f₁ = 0
        · subst hf₁0; exact comp_left_zero_minors hfF hf₂ htrans hD
        · exact hm_zero hP hRS1 hU hf₁0 (by dsimp only [K₂, P, R, S, U] at hK₂0; exact hK₂0)
      have hR0 : Q = 0 ∧ R + S = 0 ∧ T = 0 := by
        by_cases hf₂0 : f₂ = 0
        · subst hf₂0; exact comp_right_zero_minors hfF hf₁ htrans hD
        · exact hm_zero hQ hRS2 hT hf₂0 (by dsimp only [K₁, Q, R, S, T] at hK₁0; exact hK₁0)
      have hk0 : k = 0 := by
        rw [show k = _ from compMinorGcd_eq_gcd_minors p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄]
        change Int.gcd P (Int.gcd Q (Int.gcd R (Int.gcd S (Int.gcd T U)))) = 0
        rw [hL0.1, hL0.2.2, hR0.1, hR0.2.2, show R = 0 by linarith [hL0.2.1, hR0.2.1],
          show S = 0 by linarith [hL0.2.1, hR0.2.1]]; rfl
      rw [hg0, hk0]
    · have hd0 : gaussDet (0 : BinaryQuadraticForm ℤ) = 0 := by simp [gaussDet_def, gaussB_def]
      have hf₁0 : f₁ ≠ 0 := by
        rintro rfl; obtain ⟨h0P, h0RS, h0U⟩ := comp_left_zero_minors hfF hf₂ htrans hD
        rw [hd0, mul_zero] at hdet1
        exact hg0 (Int.gcd_eq_zero_iff.mpr ⟨by simp only [K₂, P, R, S, U, h0P, h0RS, h0U]; ring,
          sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using hdet1.symm))⟩)
      have hf₂0 : f₂ ≠ 0 := by
        rintro rfl; obtain ⟨h0Q, h0RS, h0T⟩ := comp_right_zero_minors hfF hf₁ htrans hD
        rw [hd0, mul_zero] at hdet2
        exact hg0 (Int.gcd_eq_zero_iff.mpr
          ⟨sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using hdet2.symm)),
            by simp only [K₁, Q, R, S, T, h0Q, h0RS, h0T]; ring⟩)
      have hm₁ : (f₁.content : ℤ) ≠ 0 := by exact_mod_cast ((f₁.content_pos_iff).mpr hf₁0).ne'
      have hm₂ : (f₂.content : ℤ) ≠ 0 := by exact_mod_cast ((f₂.content_pos_iff).mpr hf₂0).ne'
      obtain ⟨a₁', ha₁'⟩ := f₁.content_dvd_a; obtain ⟨b₁', hb₁'⟩ := f₁.content_dvd_b
      obtain ⟨c₁', hc₁'⟩ := f₁.content_dvd_c; obtain ⟨a₂', ha₂'⟩ := f₂.content_dvd_a
      obtain ⟨b₂', hb₂'⟩ := f₂.content_dvd_b; obtain ⟨c₂', hc₂'⟩ := f₂.content_dvd_c
      obtain ⟨K₂', hK₂e⟩ := (Int.gcd_dvd_left K₂ K₁ : (g : ℤ) ∣ K₂)
      obtain ⟨K₁', hK₁e⟩ := (Int.gcd_dvd_right K₂ K₁ : (g : ℤ) ∣ K₁)
      have hscaleK : ∀ {X c' m' K K' : ℤ}, m' ≠ 0 → m' * X = m' * c' * K → K = (g : ℤ) * K' →
          X = (g : ℤ) * (c' * K') := fun {X c' m' K K'} hm hX hK ↦ by
        have hXc : X = c' * K := mul_left_cancel₀ hm (by linear_combination hX)
        rw [hXc, hK]; ring
      have hP' : P = (g : ℤ) * (a₁' * K₂') := hscaleK hm₁ (by rw [← ha₁']; exact hP) hK₂e
      have hRS1' : R - S = (g : ℤ) * (b₁' * K₂') := hscaleK hm₁ (by rw [← hb₁']; exact hRS1) hK₂e
      have hU' : U = (g : ℤ) * (c₁' * K₂') := hscaleK hm₁ (by rw [← hc₁']; exact hU) hK₂e
      have hQ' : Q = (g : ℤ) * (a₂' * K₁') := hscaleK hm₂ (by rw [← ha₂']; exact hQ) hK₁e
      have hRS2' : R + S = (g : ℤ) * (b₂' * K₁') := hscaleK hm₂ (by rw [← hb₂']; exact hRS2) hK₁e
      have hT' : T = (g : ℤ) * (c₂' * K₁') := hscaleK hm₂ (by rw [← hc₂']; exact hT) hK₁e
      have hsqdiff : (b₂' * K₁' - b₁' * K₂') * (b₂' * K₁' + b₁' * K₂') =
          4 * (a₂' * c₂' * K₁' ^ 2 - a₁' * c₁' * K₂' ^ 2) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg0))
        have h4pl : P * U - Q * T + R * S = 0 := plucker_identity p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
        have hRSsq : (R + S) ^ 2 - (R - S) ^ 2 = 4 * R * S := by ring
        rw [hP', hU', hQ', hT'] at h4pl; rw [hRS1', hRS2'] at hRSsq
        linear_combination hRSsq + 4 * h4pl
      obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := two_dvd_sub_add_of_dvd (x := b₂' * K₁') (y := b₁' * K₂')
        ⟨2 * (a₂' * c₂' * K₁' ^ 2 - a₁' * c₁' * K₂' ^ 2), by linear_combination hsqdiff⟩
      have hgdR : (g : ℤ) ∣ R := ⟨r, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
        have h2 : 2 * R = (R + S) + (R - S) := by ring
        rw [hRS2', hRS1'] at h2; linear_combination h2 + g * hr⟩
      have hgdS : (g : ℤ) ∣ S := ⟨s, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
        have h2 : 2 * S = (R + S) - (R - S) := by ring
        rw [hRS2', hRS1'] at h2; linear_combination h2 + g * hs⟩
      rw [show k = _ from compMinorGcd_eq_gcd_minors p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄]
      exact Int.dvd_gcd ⟨a₁' * K₂', hP'⟩ (nat_dvd_gcd_of_dvd ⟨a₂' * K₁', hQ'⟩
        (nat_dvd_gcd_of_dvd hgdR (nat_dvd_gcd_of_dvd hgdS
          (nat_dvd_gcd_of_dvd ⟨c₂' * K₁', hT'⟩ ⟨c₁' * K₂', hU'⟩))))
  exact Nat.dvd_antisymm hk_dvd_g hg_dvd_k

/-- Gauss's Conclusion 3b (`main.tex:919`): when `D ≠ 0`, `gcd(d₁ m₂², d₂ m₁²) = |D| k²`. -/
theorem conclusion3_gcd_det {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hD : gaussDet F ≠ 0) :
    Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2) (gaussDet f₂ * (f₁.content : ℤ) ^ 2) =
      (gaussDet F).natAbs * (compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ^ 2 := by
  obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
  obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
  have hc := conclusion1 hfF hf₁ hf₂ htrans hD hbez₁ hbez₂; dsimp only at hc
  rw [show gaussDet f₁ * (f₂.content : ℤ) ^ 2 = gaussDet F * _ ^ 2 from by
      rw [mul_comm, hc.2.2.2.2.2.2.2],
    show gaussDet f₂ * (f₁.content : ℤ) ^ 2 = gaussDet F * _ ^ 2 from by
      rw [mul_comm, hc.2.2.2.2.2.2.1],
    Int.gcd_mul_left, int_gcd_sq, conclusion3_compMinorGcd hfF hf₁ hf₂ htrans hD hbez₁ hbez₂,
    Int.gcd_comm]

end Papers.arxiv_2103_17036
