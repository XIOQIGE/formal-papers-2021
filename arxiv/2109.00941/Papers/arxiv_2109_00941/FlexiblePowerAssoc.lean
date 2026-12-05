/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Rowen, Yoav Segev, "Axes in
   non-associative algebras", arXiv:2109.00941, https://arxiv.org/abs/2109.00941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import Papers.arxiv_2109_00941.Defs
public import Mathlib.Algebra.DirectSum.Module

/-!
# Flexible Idempotents and Albert's Power-Associative Decomposition and Fusion Laws

Formalization of Sections 2.1 and 2.2 of Rowen and Segev (`arXiv:2109.00941`), establishing the
operator identities for flexible idempotents and Albert's three-part Peirce decomposition and
fusion rules in power-associative algebras over fields of characteristic different from `2` and `3`.

## Main declarations

- `mul_self_add_mul_mul_right_eq`, `leftMul_sq_sub_eq_rightMul_sq_sub`: Lemma 2.3,
  proving $L_a^2 - L_a = R_a^2 - R_a$ for any idempotent $a$ satisfying $(xa)x = x(ax)$.
- `eigenspace₂_ne_bot_imp`, `eigenspace₂_directSum_isInternal`: Lemma 2.4,
  proving that nonzero $A_{\mu,\nu}(a)$ implies $\nu \in \{\mu, 1 - \mu\}$ and giving the
  internal direct-sum decomposition when $A$ is spanned by simultaneous $(\mu, \nu)$-eigenspaces.
- `rightMul_mul_add_sub_one_eq`: Lemma 2.5, proving
  $R_a(R_a + L_a - 1) = L_a(R_a + L_a - 1)$ for a flexible idempotent $a$.
- `albert_eq_twelve`, `sub_one_mul_mul_add_sub_one_eq_zero`: Albert's Equation (12) and Lemma
  2.7, deriving $(X_a - 1) Y_a (L_a + R_a - 1) = 0$ for $X, Y \in \{L, R\}$
  in a flexible power-associative algebra with $\mathrm{char}(F) \ne 2, 3$.
- `symmEigenspace_one_eq_eigenspace₂`, `symmEigenspace_zero_eq_eigenspace₂`: Remark 2.8, proving
  $\mathring{A}_1(a) = A_{1,1}(a)$ and $\mathring{A}_0(a) = A_{0,0}(a)$.
- `albertDecompSubmodules`, `albertDecompSubmodules_directSum_isInternal`,
  `eigenspace₂_one_one_eq_range`, `eigenspace₂_zero_zero_eq_range`, `symmEigenspace_half_eq_range`:
  Theorem 2.9, proving $A = A_{1,1} \oplus A_{0,0} \oplus \mathring{A}_{1/2}$ via
  the commutative Jordan symmetrization $A^+$ and identifying the three operator ranges.
- `albert_fusion_theorem`: Albert's Fusion Theorem, establishing the subalgebra
  closure of $A_{0,0}$ and $A_{1,1}$ and the fusion rules with $\mathring{A}_{1/2}$ under
  flexibility.

## Source correspondence

- `main.tex` (`arXiv:2109.00941`):
  - Theorem (`\label{thmAl}`, `ll. 567–587`): `albert_fusion_theorem`
  - Lemma 2.3 (`\label{deg7}`, `ll. 765–776`): `mul_self_add_mul_mul_right_eq`,
    `leftMul_sq_sub_eq_rightMul_sq_sub`
  - Lemma 2.4 (`\label{acationscom20}`, `ll. 782–809`): `eigenspace₂_ne_bot_imp`,
    `eigenspace₂_directSum_isInternal`
  - Lemma 2.5 (`\label{acationscom}`, `ll. 813–826`): `rightMul_mul_add_sub_one_eq`
  - Lemma 2.7 (`\label{acationscomii}`, `ll. 841–865`): `albert_eq_twelve`,
    `sub_one_mul_mul_add_sub_one_eq_zero`
  - Remark 2.8 (`\label{not06}`, `ll. 869–877`): `symmEigenspace_one_eq_eigenspace₂`,
    `symmEigenspace_zero_eq_eigenspace₂`
  - Theorem 2.9 (`\label{axi}`, `ll. 881–954`): `albertDecompSubmodules_directSum_isInternal`,
    `eigenspace₂_one_one_eq_range`, `eigenspace₂_zero_zero_eq_range`, `symmEigenspace_half_eq_range`

## Formalization Notes

- In Lemma 2.4(2) (`\label{acationscom20}`, `main.tex` l. 794), the source omits the spanning /
  diagonalizability assumption on $L_a, R_a$ and writes
  $\bigoplus_\lambda A_{\lambda,\lambda} \oplus A_{\lambda,1-\lambda}$ without deduplicating
  $\lambda = 1/2$; `eigenspace₂_directSum_isInternal` explicitly assumes
  $\bigsqcup_{\mu,\nu} A_{\mu,\nu}(a) = \top$ and indexes over distinct pairs $(\mu, \nu)$ with
  $\nu \in \{\mu, 1 - \mu\}$.
- In Theorem 2.9(ii) (`\label{axi}`, `main.tex` ll. 893–894 and l. 953), the source writes $A_1$ and
  $A_0$ for $A_{1,1}(a)$ and $A_{0,0}(a)$ and has a typographical slip $(X_a + L_a)(R_a + L_a - 2)$
  for $(R_a + L_a)(R_a + L_a - 2)$; `eigenspace₂_one_one_eq_range`,
  `eigenspace₂_zero_zero_eq_range`, and `symmEigenspace_half_eq_range` state the corrected range
  identities.
-/

public section

namespace Papers.arxiv_2109_00941

section CharacteristicAndPolynomialHelpers

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F]
    (hchar2 : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := by
    rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]; exact_mod_cast h2
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact hchar2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [h0] at hdvd; omega
private lemma three_ne_zero_of_ringChar_ne_three {F : Type*} [Field F]
    (hchar3 : ringChar F ≠ 3) : (3 : F) ≠ 0 := by
  intro h3
  have hdvd : ringChar F ∣ 3 := by
    rw [← CharP.cast_eq_zero_iff F (ringChar F) 3]; exact_mod_cast h3
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact hchar3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  · rw [h0] at hdvd; omega
private lemma quadratic_coeff_one_eq_zero {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {c₀ c₁ c₂ : A} (h2 : (2 : F) ≠ 0)
    (hP : ∀ t : F, c₀ + t • c₁ + t ^ 2 • c₂ = 0) : c₁ = 0 := by
  have hdiff : (2 : F) • c₁ = 0 := by
    calc (2 : F) • c₁ = (c₀ + (1 : F) • c₁ + (1 : F) ^ 2 • c₂) -
          (c₀ + (-1 : F) • c₁ + (-1 : F) ^ 2 • c₂) := by module
      _ = 0 := by rw [hP 1, hP (-1), sub_self]
  exact (smul_eq_zero.mp hdiff).resolve_left h2
private lemma quartic_coeff_one_eq_zero {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {c₀ c₁ c₂ c₃ c₄ : A} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hP : ∀ t : F, c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ + t ^ 4 • c₄ = 0) : c₁ = 0 := by
  have hd1 : (2 : F) • (c₁ + c₃) = 0 := by
    have hp : (1 : F) ^ 2 = 1 ∧ (1 : F) ^ 3 = 1 ∧ (1 : F) ^ 4 = 1 ∧
        (-1 : F) ^ 2 = 1 ∧ (-1 : F) ^ 3 = -1 ∧ (-1 : F) ^ 4 = 1 :=
      ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    calc (2 : F) • (c₁ + c₃) =
          (c₀ + (1 : F) • c₁ + (1 : F) ^ 2 • c₂ + (1 : F) ^ 3 • c₃ + (1 : F) ^ 4 • c₄) -
          (c₀ + (-1 : F) • c₁ + (-1 : F) ^ 2 • c₂ + (-1 : F) ^ 3 • c₃ + (-1 : F) ^ 4 • c₄) := by
            rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]; module
      _ = 0 := by rw [hP 1, hP (-1), sub_self]
  have hd2 : (4 : F) • c₁ + (16 : F) • c₃ = 0 := by
    have hp : (2 : F) ^ 2 = 4 ∧ (2 : F) ^ 3 = 8 ∧ (2 : F) ^ 4 = 16 ∧
        (-2 : F) ^ 2 = 4 ∧ (-2 : F) ^ 3 = -8 ∧ (-2 : F) ^ 4 = 16 :=
      ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    calc (4 : F) • c₁ + (16 : F) • c₃ =
          (c₀ + (2 : F) • c₁ + (2 : F) ^ 2 • c₂ + (2 : F) ^ 3 • c₃ + (2 : F) ^ 4 • c₄) -
          (c₀ + (-2 : F) • c₁ + (-2 : F) ^ 2 • c₂ + (-2 : F) ^ 3 • c₃ + (-2 : F) ^ 4 • c₄) := by
            rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]; module
      _ = 0 := by rw [hP 2, hP (-2), sub_self]
  have h12 : (-12 : F) • c₁ = 0 := by
    calc (-12 : F) • c₁ = ((4 : F) • c₁ + (16 : F) • c₃) - (8 : F) • ((2 : F) • (c₁ + c₃)) := by
          module
      _ = 0 := by rw [hd2, hd1, smul_zero, sub_self]
  have h12_ne : (-12 : F) ≠ 0 := by
    have hfac : (-12 : F) = -(2 * 2 * 3) := by ring
    rw [hfac, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  exact (smul_eq_zero.mp h12).resolve_left h12_ne

private lemma quartic_coeff_two_eq_zero {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    {c₀ c₁ c₂ c₃ c₄ : A} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hP : ∀ t : F, c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ + t ^ 4 • c₄ = 0) : c₂ = 0 := by
  have hc0 : c₀ = 0 := by
    simpa only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      using hP 0
  have he1 : (2 : F) • c₂ + (2 : F) • c₄ = 0 := by
    have hp : (1 : F) ^ 2 = 1 ∧ (1 : F) ^ 4 = 1 ∧ (-1 : F) ^ 2 = 1 ∧ (-1 : F) ^ 4 = 1 :=
      ⟨by ring, by ring, by ring, by ring⟩
    calc (2 : F) • c₂ + (2 : F) • c₄ =
          (c₀ + (1 : F) • c₁ + (1 : F) ^ 2 • c₂ + (1 : F) ^ 3 • c₃ + (1 : F) ^ 4 • c₄) +
          (c₀ + (-1 : F) • c₁ + (-1 : F) ^ 2 • c₂ + (-1 : F) ^ 3 • c₃ + (-1 : F) ^ 4 • c₄) -
          (2 : F) • c₀ := by rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]; module
      _ = 0 := by rw [hP 1, hP (-1), hc0]; module
  have he2 : (8 : F) • c₂ + (32 : F) • c₄ = 0 := by
    have hp : (2 : F) ^ 2 = 4 ∧ (2 : F) ^ 4 = 16 ∧ (-2 : F) ^ 2 = 4 ∧ (-2 : F) ^ 4 = 16 :=
      ⟨by ring, by ring, by ring, by ring⟩
    calc (8 : F) • c₂ + (32 : F) • c₄ =
          (c₀ + (2 : F) • c₁ + (2 : F) ^ 2 • c₂ + (2 : F) ^ 3 • c₃ + (2 : F) ^ 4 • c₄) +
          (c₀ + (-2 : F) • c₁ + (-2 : F) ^ 2 • c₂ + (-2 : F) ^ 3 • c₃ + (-2 : F) ^ 4 • c₄) -
          (2 : F) • c₀ := by rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]; module
      _ = 0 := by rw [hP 2, hP (-2), hc0]; module
  have h24 : (-24 : F) • c₂ = 0 := by
    calc (-24 : F) • c₂ =
          ((8 : F) • c₂ + (32 : F) • c₄) - (16 : F) • ((2 : F) • c₂ + (2 : F) • c₄) := by module
      _ = 0 := by rw [he2, he1, smul_zero, sub_self]
  have h24_ne : (-24 : F) ≠ 0 := by
    have hfac : (-24 : F) = -(2 * 2 * 2 * 3) := by ring
    rw [hfac, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3
  exact (smul_eq_zero.mp h24).resolve_left h24_ne
private lemma idempotent_add_smul_sq {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {a : A} (ha : IsIdempotentElem a) (t : F) (x : A) :
    (a + t • x) * (a + t • x) = a + t • (a * x + x * a) + t ^ 2 • (x * x) := by
  have hae : a * a = a := ha
  simp only [add_mul, mul_add, hae, mul_smul_comm, smul_mul_assoc]; module
private lemma fourthPower_quartic_idempotent {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] [IsFourthPowerAssociative A]
    {a : A} (ha : IsIdempotentElem a) (z : A) (t : F) :
    (0 : A) +
      t • ((a * (a * z + z * a) + (a * z + z * a) * a) -
        (a * (a * (a * z + z * a) + z * a) + z * a)) +
      t ^ 2 • ((a * (z * z) + (z * z) * a + (a * z + z * a) * (a * z + z * a)) -
        (a * (a * (z * z) + z * (a * z + z * a)) + z * (a * (a * z + z * a) + z * a))) +
      t ^ 3 • (((a * z + z * a) * (z * z) + (z * z) * (a * z + z * a)) -
        (a * (z * (z * z)) + z * (a * (z * z) + z * (a * z + z * a)))) +
      t ^ 4 • ((z * z) * (z * z) - z * (z * (z * z))) = 0 := by
  have hae : a * a = a := ha
  let u₁ : A := a * z + z * a; let u₂ : A := z * z
  let w₁ : A := a * u₁ + z * a; let w₂ : A := a * u₂ + z * u₁
  have hsq : (a + t • z) * (a + t • z) = a + t • u₁ + t ^ 2 • u₂ := idempotent_add_smul_sq ha t z
  have hlhs : ((a + t • z) * (a + t • z)) * ((a + t • z) * (a + t • z)) =
      a + t • (a * u₁ + u₁ * a) + t ^ 2 • (a * u₂ + u₂ * a + u₁ * u₁) +
        t ^ 3 • (u₁ * u₂ + u₂ * u₁) + t ^ 4 • (u₂ * u₂) := by
    rw [hsq]; simp only [add_mul, mul_add, hae, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
      ← sq, ← pow_succ']; module
  have h3rhs : (a + t • z) * ((a + t • z) * (a + t • z)) =
      a + t • w₁ + t ^ 2 • w₂ + t ^ 3 • (z * u₂) := by
    rw [hsq]; dsimp only [w₁, w₂]
    simp only [add_mul, mul_add, hae, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, ← sq]
    module
  have hrhs : (a + t • z) * ((a + t • z) * ((a + t • z) * (a + t • z))) =
      a + t • (a * w₁ + z * a) + t ^ 2 • (a * w₂ + z * w₁) +
        t ^ 3 • (a * (z * u₂) + z * w₂) + t ^ 4 • (z * (z * u₂)) := by
    rw [h3rhs]; simp only [add_mul, mul_add, hae, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, ← sq]; module
  have hdiff : ((a + t • z) * (a + t • z)) * ((a + t • z) * (a + t • z)) -
      (a + t • z) * ((a + t • z) * ((a + t • z) * (a + t • z))) = 0 :=
    sub_eq_zero.mpr (IsFourthPowerAssociative.sq_mul_sq (a + t • z))
  rw [hlhs, hrhs] at hdiff
  calc (0 : A) + t • ((a * u₁ + u₁ * a) - (a * w₁ + z * a)) +
        t ^ 2 • ((a * u₂ + u₂ * a + u₁ * u₁) - (a * w₂ + z * w₁)) +
        t ^ 3 • ((u₁ * u₂ + u₂ * u₁) - (a * (z * u₂) + z * w₂)) +
        t ^ 4 • (u₂ * u₂ - z * (z * u₂))
      = (a + t • (a * u₁ + u₁ * a) + t ^ 2 • (a * u₂ + u₂ * a + u₁ * u₁) +
          t ^ 3 • (u₁ * u₂ + u₂ * u₁) + t ^ 4 • (u₂ * u₂)) -
        (a + t • (a * w₁ + z * a) + t ^ 2 • (a * w₂ + z * w₁) +
          t ^ 3 • (a * (z * u₂) + z * w₂) + t ^ 4 • (z * (z * u₂))) := by module
    _ = 0 := hdiff
end CharacteristicAndPolynomialHelpers
/-! ### Section 2.1: Basic properties of flexible idempotents -/
section Section21

/-- **Lemma 2.3** (elementwise form): if `a` is an idempotent in a nonassociative ring satisfying
`(x * a) * x = x * (a * x)` for all `x`, then `a * x + (x * a) * a = a * (a * x) + x * a`. -/
theorem mul_self_add_mul_mul_right_eq {A : Type*} [NonUnitalNonAssocRing A] {a : A}
    (ha : IsIdempotentElem a) (hflex : ∀ x : A, (x * a) * x = x * (a * x)) (x : A) :
    a * x + (x * a) * a = a * (a * x) + x * a := by
  have hae : a * a = a := ha
  have h1 : (a + x * a) * (a + x) = ((a + x) * a) * (a + x) := by congr 1; rw [add_mul, hae]
  have h2 : ((a + x) * a) * (a + x) = (a + x) * (a * (a + x)) := hflex (a + x)
  have h3 : (a + x) * (a * (a + x)) = (a + x) * (a + a * x) := by congr 1; rw [mul_add, hae]
  have hexp : a + a * x + (x * a) * a + (x * a) * x = a + a * (a * x) + x * a + x * (a * x) := by
    calc a + a * x + (x * a) * a + (x * a) * x
          = (a + x * a) * (a + x) := by rw [add_mul, mul_add, mul_add, hae]; abel
      _ = (a + x) * (a + a * x) := h1.trans (h2.trans h3)
      _ = a + a * (a * x) + x * a + x * (a * x) := by rw [add_mul, mul_add, mul_add, hae]; abel
  rw [hflex x] at hexp
  calc a * x + (x * a) * a
        = (a + a * x + (x * a) * a + x * (a * x)) - a - x * (a * x) := by abel
    _ = (a + a * (a * x) + x * a + x * (a * x)) - a - x * (a * x) := by rw [hexp]
    _ = a * (a * x) + x * a := by abel

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- **Lemma 2.3**: if `a` is an idempotent satisfying `(x * a) * x = x * (a * x)` for all `x`,
then $L_a^2 - L_a = R_a^2 - R_a$. -/
theorem leftMul_sq_sub_eq_rightMul_sq_sub {a : A} (ha : IsIdempotentElem a)
    (hflex : ∀ x : A, (x * a) * x = x * (a * x)) :
    leftMul F a ^ 2 - leftMul F a = rightMul F a ^ 2 - rightMul F a := by
  ext x
  simp only [sq, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have h := mul_self_add_mul_mul_right_eq ha hflex x
  calc a * (a * x) - a * x = (a * (a * x) + x * a) - a * x - x * a := by abel
    _ = (a * x + (x * a) * a) - a * x - x * a := by rw [h]
    _ = (x * a) * a - x * a := by abel

variable {F}

/-- **Lemma 2.4(1)**: when $L_a^2 - L_a = R_a^2 - R_a$, any nonzero simultaneous
$(\mu, \nu)$-eigenspace $A_{\mu,\nu}(a)$ satisfies $\nu = \mu$ or $\nu = 1 - \mu$. -/
theorem eigenspace₂_ne_bot_imp {a : A} {μ ν : F}
    (hrel : leftMul F a ^ 2 - leftMul F a = rightMul F a ^ 2 - rightMul F a)
    (hne : eigenspace₂ F a μ ν ≠ ⊥) : ν = μ ∨ ν = 1 - μ := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hzl, hzr⟩ := mem_eigenspace₂_iff.mp hz
  have happ := LinearMap.congr_fun hrel z
  simp only [sq, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at happ
  rw [hzl, mul_smul_comm, hzl, hzr, smul_mul_assoc, hzr, smul_smul, smul_smul] at happ
  have hdiff : (μ * μ - μ - (ν * ν - ν)) • z = 0 := by
    calc (μ * μ - μ - (ν * ν - ν)) • z = (μ * μ) • z - μ • z - ((ν * ν) • z - ν • z) := by
          module
      _ = 0 := sub_eq_zero.mpr happ
  have hscal : μ * μ - μ - (ν * ν - ν) = 0 := (smul_eq_zero.mp hdiff).resolve_right hz0
  have hfac : (μ - ν) * (μ + ν - 1) = 0 := by
    calc (μ - ν) * (μ + ν - 1) = μ * μ - μ - (ν * ν - ν) := by ring
      _ = 0 := hscal
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1).symm
  · exact Or.inr (eq_sub_of_add_eq' (sub_eq_zero.mp h2))

/-- Corollary of **Lemma 2.4(1)** for an idempotent satisfying `(x * a) * x = x * (a * x)`. -/
theorem eigenspace₂_ne_bot_imp_of_flexible {a : A} {μ ν : F} (ha : IsIdempotentElem a)
    (hflex : ∀ x : A, (x * a) * x = x * (a * x)) (hne : eigenspace₂ F a μ ν ≠ ⊥) :
    ν = μ ∨ ν = 1 - μ :=
  eigenspace₂_ne_bot_imp (leftMul_sq_sub_eq_rightMul_sq_sub F ha hflex) hne

/-- The simultaneous $(\mu, \nu)$-eigenspaces $A_{\mu,\nu}(a)$ indexed by distinct pairs
$(\mu, \nu)$ with $\nu \in \{\mu, 1 - \mu\}$ are independent. -/
theorem eigenspace₂_restricted_iSupIndep (a : A) :
    iSupIndep (fun p : {p : F × F // p.2 = p.1 ∨ p.2 = 1 - p.1} ↦
      eigenspace₂ F a p.1.1 p.1.2) := by
  classical
  rw [iSupIndep_def]; intro p; rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxp, hxrest⟩
  obtain ⟨⟨μ, ν⟩, hp⟩ := p
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hxp
  have hxl' : x ∈ leftEigenspace F a μ := (Module.End.mem_eigenspace_iff).mpr hxl
  have hxr' : x ∈ rightEigenspace F a ν := (Module.End.mem_eigenspace_iff).mpr hxr
  let W₁ : Submodule F A := ⨆ (μ' : F) (_ : μ' ≠ μ), leftEigenspace F a μ'
  let W₂ : Submodule F A := ⨆ (ν' : F) (_ : ν' ≠ ν), rightEigenspace F a ν'
  have hle : (⨆ (q : {p : F × F // p.2 = p.1 ∨ p.2 = 1 - p.1}) (_ : q ≠ ⟨(μ, ν), hp⟩),
      eigenspace₂ F a q.1.1 q.1.2) ≤ (leftEigenspace F a μ ⊓ W₂) ⊔ W₁ := by
    refine iSup₂_le fun q hqp ↦ ?_
    by_cases hμ : q.1.1 = μ
    · have hν : q.1.2 ≠ ν := fun hνeq ↦ hqp (by ext <;> assumption)
      refine le_sup_of_le_left (le_inf ?_ ?_)
      · intro y hy; rw [← hμ]
        exact (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hy).1
      · intro y hy; exact le_iSup₂ (f := fun ν' _ ↦ rightEigenspace F a ν') q.1.2 hν
          ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hy).2)
    · refine le_sup_of_le_right fun y hy ↦ ?_
      exact le_iSup₂ (f := fun μ' _ ↦ leftEigenspace F a μ') q.1.1 hμ
        ((Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hy).1)
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp (hle hxrest)
  obtain ⟨hzl, hzw₂⟩ := Submodule.mem_inf.mp hz
  have hy_in_μ : y ∈ leftEigenspace F a μ := by
    simpa only [add_sub_cancel_left] using Submodule.sub_mem _ hxl' hzl
  have hy0 : y = 0 := by
    have hdisj := iSupIndep_def.mp (leftMul F a).eigenspaces_iSupIndep μ
    rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj; exact hdisj y ⟨hy_in_μ, hy⟩
  subst hy0; rw [add_zero] at hxr' ⊢
  have hdisj2 := iSupIndep_def.mp (rightMul F a).eigenspaces_iSupIndep ν
  rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj2; exact hdisj2 z ⟨hxr', hzw₂⟩

/-- **Lemma 2.4(2)** (repaired internal direct-sum decomposition): if $L_a^2 - L_a = R_a^2 - R_a$
and $A$ is spanned by its simultaneous $(\mu, \nu)$-eigenspaces, then $A$ is the internal direct
sum of $A_{\mu,\nu}(a)$ over distinct pairs $(\mu, \nu)$ with $\nu \in \{\mu, 1 - \mu\}$. -/
theorem eigenspace₂_directSum_isInternal [DecidableEq F] {a : A}
    (hrel : leftMul F a ^ 2 - leftMul F a = rightMul F a ^ 2 - rightMul F a)
    (hspan : (⨆ (μ : F) (ν : F), eigenspace₂ F a μ ν) = ⊤) :
    DirectSum.IsInternal (fun p : {p : F × F // p.2 = p.1 ∨ p.2 = 1 - p.1} ↦
      eigenspace₂ F a p.1.1 p.1.2) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (eigenspace₂_restricted_iSupIndep a) ?_
  rw [eq_top_iff, ← hspan]; refine iSup₂_le fun μ ν ↦ ?_
  by_cases hbot : eigenspace₂ F a μ ν = ⊥
  · rw [hbot]; exact bot_le
  · exact le_iSup (fun p : {p : F × F // p.2 = p.1 ∨ p.2 = 1 - p.1} ↦
      eigenspace₂ F a p.1.1 p.1.2) ⟨(μ, ν), eigenspace₂_ne_bot_imp hrel hbot⟩

/-- Corollary of **Lemma 2.4(2)** for an idempotent satisfying `(x * a) * x = x * (a * x)`. -/
theorem eigenspace₂_directSum_isInternal_of_flexible [DecidableEq F] {a : A}
    (ha : IsIdempotentElem a) (hflex : ∀ x : A, (x * a) * x = x * (a * x))
    (hspan : (⨆ (μ : F) (ν : F), eigenspace₂ F a μ ν) = ⊤) :
    DirectSum.IsInternal (fun p : {p : F × F // p.2 = p.1 ∨ p.2 = 1 - p.1} ↦
      eigenspace₂ F a p.1.1 p.1.2) :=
  eigenspace₂_directSum_isInternal (leftMul_sq_sub_eq_rightMul_sq_sub F ha hflex) hspan

/-- **Lemma 2.5**: for a flexible idempotent `a`, $R_a(R_a + L_a - 1) = L_a(R_a + L_a - 1)$. -/
theorem rightMul_mul_add_sub_one_eq {a : A} (ha : IsIdempotentElem a)
    (hcomm_elem : ∀ x : A, (a * x) * a = a * (x * a))
    (hflex : ∀ x : A, (x * a) * x = x * (a * x)) :
    rightMul F a * (rightMul F a + leftMul F a - 1) =
      leftMul F a * (rightMul F a + leftMul F a - 1) := by
  have hsq : leftMul F a ^ 2 - leftMul F a = rightMul F a ^ 2 - rightMul F a :=
    leftMul_sq_sub_eq_rightMul_sq_sub F ha hflex
  have hcomm : leftMul F a * rightMul F a = rightMul F a * leftMul F a := by
    ext x; simp only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; exact (hcomm_elem x).symm
  calc rightMul F a * (rightMul F a + leftMul F a - 1)
        = (rightMul F a ^ 2 - rightMul F a) + rightMul F a * leftMul F a := by
            rw [mul_sub, mul_add, mul_one, sq]; abel
    _ = (leftMul F a ^ 2 - leftMul F a) + leftMul F a * rightMul F a := by rw [hsq, hcomm]
    _ = leftMul F a * (rightMul F a + leftMul F a - 1) := by
            rw [mul_sub, mul_add, mul_one, sq]; abel

end Section21

/-! ### Section 2.2: Albert's Equation (12) and Lemma 2.7 -/

section Section22Identities

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- Linearization of third-power associativity `(y * y) * y = y * (y * y)` at an idempotent `a`
over a field of characteristic `≠ 2`: $L_a^2 + L_a R_a + R_a = R_a^2 + R_a L_a + L_a$. -/
theorem thirdPower_linearized_idempotent [IsThirdPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) :
    leftMul F a ^ 2 + leftMul F a * rightMul F a + rightMul F a =
      rightMul F a ^ 2 + rightMul F a * leftMul F a + leftMul F a := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hae : a * a = a := ha
  ext x
  let u₁ : A := a * x + x * a
  let u₂ : A := x * x
  have hP : ∀ t : F, (0 : A) +
      t • (u₁ * a + a * x - (a * u₁ + x * a)) +
      t ^ 2 • (u₂ * a + u₁ * x - (a * u₂ + x * u₁)) = 0 := by
    intro t
    have hdiff : ((a + t • x) * (a + t • x)) * (a + t • x) -
        (a + t • x) * ((a + t • x) * (a + t • x)) = 0 :=
      sub_eq_zero.mpr (IsThirdPowerAssociative.mul_self_assoc (a + t • x))
    rw [idempotent_add_smul_sq ha t x] at hdiff
    change ((a + t • u₁ + t ^ 2 • u₂) * (a + t • x)) -
      ((a + t • x) * (a + t • u₁ + t ^ 2 • u₂)) = 0 at hdiff
    have ht3 : t ^ 2 * t = t ^ 3 ∧ t * t ^ 2 = t ^ 3 := ⟨by ring, by ring⟩
    simp only [add_mul, mul_add, hae, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
      ← sq, ht3.1, ht3.2] at hdiff
    have h3x : u₂ * x = x * u₂ := IsThirdPowerAssociative.mul_self_assoc x
    rw [h3x] at hdiff
    calc (0 : A) + t • (u₁ * a + a * x - (a * u₁ + x * a)) +
          t ^ 2 • (u₂ * a + u₁ * x - (a * u₂ + x * u₁))
        = a + t • (u₁ * a) + t ^ 2 • (u₂ * a) +
            (t • (a * x) + t ^ 2 • (u₁ * x) + t ^ 3 • (x * u₂)) -
            (a + t • (x * a) + (t • (a * u₁) + t ^ 2 • (x * u₁)) +
              (t ^ 2 • (a * u₂) + t ^ 3 • (x * u₂))) := by module
      _ = 0 := hdiff
  have hc1 := quadratic_coeff_one_eq_zero h2 hP
  simp only [LinearMap.add_apply, sq, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have heq : u₁ * a + a * x = a * u₁ + x * a := sub_eq_zero.mp hc1
  dsimp only [u₁] at heq
  rw [add_mul, mul_add] at heq
  calc
    a * (a * x) + a * (x * a) + x * a = (a * x) * a + (x * a) * a + a * x := by rw [← heq]
    _ = (x * a) * a + (a * x) * a + a * x := by abel

/-- Left linearization of fourth-power associativity `(y * y) * (y * y) = y * (y * (y * y))` at
an idempotent `a` over a field of characteristic `≠ 2, 3`:
$L_a^2 + R_a L_a + R_a^2 - L_a^3 - L_a^2 R_a - R_a = 0$. -/
theorem fourthPower_linearized_left [IsFourthPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    leftMul F a ^ 2 + rightMul F a * leftMul F a + rightMul F a ^ 2 -
      leftMul F a ^ 3 - leftMul F a ^ 2 * rightMul F a - rightMul F a = 0 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have h3 := three_ne_zero_of_ringChar_ne_three hchar3
  ext x
  have hc1 := quartic_coeff_one_eq_zero h2 h3 (fourthPower_quartic_idempotent ha x)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply,
    pow_two, pow_three, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have heq : a * (a * x + x * a) + (a * x + x * a) * a =
      a * (a * (a * x + x * a) + x * a) + x * a := sub_eq_zero.mp hc1
  simp only [mul_add, add_mul] at heq
  calc a * (a * x) + (a * x) * a + (x * a) * a - a * (a * (a * x)) - a * (a * (x * a)) - x * a
        = (a * (a * x) + a * (x * a) + ((a * x) * a + (x * a) * a)) -
            (a * (a * (a * x)) + a * (a * (x * a)) + a * (x * a) + x * a) := by abel
    _ = 0 := sub_eq_zero.mpr heq

/-- Right linearization of fourth-power associativity at an idempotent `a` over a field of
characteristic `≠ 2, 3` (obtained by applying `fourthPower_linearized_left` in `Aᵐᵒᵖ`):
$R_a^2 + L_a R_a + L_a^2 - R_a^3 - R_a^2 L_a - L_a = 0$. -/
theorem fourthPower_linearized_right [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    rightMul F a ^ 2 + leftMul F a * rightMul F a + leftMul F a ^ 2 -
      rightMul F a ^ 3 - rightMul F a ^ 2 * leftMul F a - leftMul F a = 0 := by
  have ha_op : IsIdempotentElem (MulOpposite.op a) := by
    rw [IsIdempotentElem, ← MulOpposite.op_mul, ha]
  have hop := LinearMap.ext_iff.mp (fourthPower_linearized_left F ha_op hchar2 hchar3)
  ext x
  have hx := congrArg MulOpposite.unop (hop (MulOpposite.op x))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply,
    pow_two, pow_three, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← MulOpposite.op_mul, MulOpposite.unop_sub, MulOpposite.unop_add,
    MulOpposite.unop_zero, MulOpposite.unop_op] at hx ⊢
  exact hx

/-- **Albert's Equation (12)**: in a flexible power-associative algebra over a field of
characteristic `≠ 2, 3`, any idempotent `a` satisfies
$R_a^2 + L_a R_a + L_a^2 - R_a^3 - L_a R_a^2 - L_a = 0$. -/
theorem albert_eq_twelve [IsFlexible A] [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    rightMul F a ^ 2 + leftMul F a * rightMul F a + leftMul F a ^ 2 -
      rightMul F a ^ 3 - leftMul F a * rightMul F a ^ 2 - leftMul F a = 0 := by
  have hright := fourthPower_linearized_right F ha hchar2 hchar3
  have hcomm : leftMul F a * rightMul F a = rightMul F a * leftMul F a := by
    ext x; simp only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; exact (IsFlexible.flexible a x).symm
  have hcomm2 : rightMul F a ^ 2 * leftMul F a = leftMul F a * rightMul F a ^ 2 := by
    rw [sq, mul_assoc, ← hcomm, ← mul_assoc, ← hcomm, mul_assoc]
  rw [← hcomm2]; exact hright

/-- **Lemma 2.7** (right-right specialization): $(R_a - 1) R_a (L_a + R_a - 1) = 0$. -/
theorem rightMul_sub_one_mul_rightMul_mul_add_sub_one_eq_zero [IsFlexible A] [IsPowerAssociative A]
    {a : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    (rightMul F a - 1) * rightMul F a * (leftMul F a + rightMul F a - 1) = 0 := by
  have h12 := albert_eq_twelve F ha hchar2 hchar3
  have hLsq := leftMul_sq_sub_eq_rightMul_sq_sub F ha (fun x ↦ IsFlexible.flexible x a)
  have hcomm : leftMul F a * rightMul F a = rightMul F a * leftMul F a := by
    ext x; simp only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; exact (IsFlexible.flexible a x).symm
  have hmulL : (rightMul F a ^ 2 - rightMul F a) * leftMul F a =
      leftMul F a * rightMul F a ^ 2 - leftMul F a * rightMul F a := by
    rw [sub_mul, sq, mul_assoc, ← hcomm, ← mul_assoc, ← hcomm, mul_assoc]
  have hmulR : (rightMul F a ^ 2 - rightMul F a) * (rightMul F a - 1) =
      rightMul F a ^ 3 - rightMul F a ^ 2 - rightMul F a ^ 2 + rightMul F a := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, ← pow_succ, sq]; abel
  calc (rightMul F a - 1) * rightMul F a * (leftMul F a + rightMul F a - 1)
        = (rightMul F a ^ 2 - rightMul F a) * (leftMul F a + (rightMul F a - 1)) := by
            rw [sub_mul, one_mul, sq]; congr 1; abel
    _ = (leftMul F a * rightMul F a ^ 2 - leftMul F a * rightMul F a) +
          (rightMul F a ^ 3 - rightMul F a ^ 2 - rightMul F a ^ 2 + rightMul F a) := by
            rw [mul_add, hmulL, hmulR]
    _ = -(rightMul F a ^ 2 + leftMul F a * rightMul F a + (rightMul F a ^ 2 - rightMul F a) -
          rightMul F a ^ 3 - leftMul F a * rightMul F a ^ 2) := by abel
    _ = -(rightMul F a ^ 2 + leftMul F a * rightMul F a + (leftMul F a ^ 2 - leftMul F a) -
          rightMul F a ^ 3 - leftMul F a * rightMul F a ^ 2) := by rw [hLsq]
    _ = -(rightMul F a ^ 2 + leftMul F a * rightMul F a + leftMul F a ^ 2 -
          rightMul F a ^ 3 - leftMul F a * rightMul F a ^ 2 - leftMul F a) := by congr 1; abel
    _ = 0 := by rw [h12, neg_zero]

/-- **Lemma 2.7** (left-left specialization): $(L_a - 1) L_a (L_a + R_a - 1) = 0$. -/
theorem leftMul_sub_one_mul_leftMul_mul_add_sub_one_eq_zero [IsFlexible A] [IsPowerAssociative A]
    {a : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    (leftMul F a - 1) * leftMul F a * (leftMul F a + rightMul F a - 1) = 0 := by
  have ha_op : IsIdempotentElem (MulOpposite.op a) := by
    rw [IsIdempotentElem, ← MulOpposite.op_mul, ha]
  have hop := LinearMap.ext_iff.mp
    (rightMul_sub_one_mul_rightMul_mul_add_sub_one_eq_zero F ha_op hchar2 hchar3)
  ext x
  have hx := congrArg MulOpposite.unop (hop (MulOpposite.op x))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply,
    one_apply_eq_self, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_mul,
    MulOpposite.unop_zero, MulOpposite.unop_op] at hx ⊢
  rwa [add_comm (x * a) (a * x)] at hx

/-- **Lemma 2.7**: in a flexible power-associative algebra over a field of characteristic
`≠ 2, 3`, $(X_a - 1) Y_a (L_a + R_a - 1) = 0$ for all $X, Y \in \{L, R\}$. -/
theorem sub_one_mul_mul_add_sub_one_eq_zero [IsFlexible A] [IsPowerAssociative A]
    {a : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {X Y : Module.End F A} (hX : X = leftMul F a ∨ X = rightMul F a)
    (hY : Y = leftMul F a ∨ Y = rightMul F a) :
    (X - 1) * Y * (leftMul F a + rightMul F a - 1) = 0 := by
  have h25 : rightMul F a * (leftMul F a + rightMul F a - 1) =
      leftMul F a * (leftMul F a + rightMul F a - 1) := by
    have h := rightMul_mul_add_sub_one_eq (F := F) ha
      (fun x ↦ IsFlexible.flexible a x) (fun x ↦ IsFlexible.flexible x a)
    rwa [add_comm (rightMul F a) (leftMul F a)] at h
  have hY_eq : Y * (leftMul F a + rightMul F a - 1) =
      leftMul F a * (leftMul F a + rightMul F a - 1) := by
    rcases hY with rfl | rfl
    · rfl
    · exact h25
  rw [mul_assoc, hY_eq]
  rcases hX with rfl | rfl
  · rw [← mul_assoc]; exact leftMul_sub_one_mul_leftMul_mul_add_sub_one_eq_zero F ha hchar2 hchar3
  · rw [← h25, ← mul_assoc]
    exact rightMul_sub_one_mul_rightMul_mul_add_sub_one_eq_zero F ha hchar2 hchar3

end Section22Identities

/-! ### Remark 2.8 and Theorem 2.9: Albert's three-part decomposition -/

section Remark28AndTheorem29

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- **Remark 2.8** (case $\lambda = 1$): in any power-associative algebra over a field of
characteristic `≠ 2`, $\mathring{A}_1(a) = A_{1,1}(a)$. -/
theorem symmEigenspace_one_eq_eigenspace₂ [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) :
    symmEigenspace F a 1 = eigenspace₂ F a 1 1 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  apply le_antisymm _ (eigenspace₂_le_symmEigenspace a 1)
  intro x hx; rw [mem_symmEigenspace_iff, mul_one] at hx
  have h3 := LinearMap.congr_fun (thirdPower_linearized_idempotent F ha hchar2) x
  simp only [LinearMap.add_apply, sq, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h3
  set u := a * x; set v := x * a
  have hau_hav : a * u + a * v = (2 : F) • u := by rw [← mul_add, hx, mul_smul_comm]
  have hua_hva : u * a + v * a = (2 : F) • v := by rw [← add_mul, hx, smul_mul_assoc]
  have huv_eq : u = v := by
    have hdiff : (2 : F) • u + v = (2 : F) • v + u := by
      calc (2 : F) • u + v = (a * u + a * v) + v := by rw [hau_hav]
        _ = (v * a + u * a) + u := h3
        _ = (2 : F) • v + u := by rw [add_comm (v * a), hua_hva]
    calc u = (2 : F) • u + v - (u + v) := by module
      _ = (2 : F) • v + u - (u + v) := by rw [hdiff]
      _ = v := by module
  have hx1 : u = x := by
    have hsub : (2 : F) • (u - x) = 0 := by
      calc (2 : F) • (u - x) = (u + v) - (2 : F) • x := by rw [huv_eq]; module
        _ = 0 := sub_eq_zero.mpr hx
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h2)
  exact mem_eigenspace₂_iff.mpr ⟨by rw [one_smul]; exact hx1,
    by rw [one_smul]; exact huv_eq.symm.trans hx1⟩

/-- **Remark 2.8** (case $\lambda = 0$): in any power-associative algebra over a field of
characteristic `≠ 2`, $\mathring{A}_0(a) = A_{0,0}(a)$. -/
theorem symmEigenspace_zero_eq_eigenspace₂ [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) :
    symmEigenspace F a 0 = eigenspace₂ F a 0 0 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  apply le_antisymm _ (eigenspace₂_le_symmEigenspace a 0)
  intro x hx; rw [mem_symmEigenspace_iff, mul_zero, zero_smul] at hx
  have h3 := LinearMap.congr_fun (thirdPower_linearized_idempotent F ha hchar2) x
  simp only [LinearMap.add_apply, sq, mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h3
  set u := a * x; set v := x * a
  have hau_hav : a * u + a * v = 0 := by rw [← mul_add, hx, mul_zero]
  have hua_hva : u * a + v * a = 0 := by rw [← add_mul, hx, zero_mul]
  have huv_eq : v = u := by
    have h0 : 0 + v = 0 + u := by
      calc 0 + v = (a * u + a * v) + v := by rw [hau_hav]
        _ = (v * a + u * a) + u := h3
        _ = 0 + u := by rw [add_comm (v * a), hua_hva]
    simpa only [zero_add] using h0
  have hu0 : u = 0 := by
    have h2u : (2 : F) • u = 0 := by
      calc (2 : F) • u = u + v := by rw [huv_eq]; module
        _ = 0 := hx
    exact (smul_eq_zero.mp h2u).resolve_left h2
  exact mem_eigenspace₂_iff.mpr ⟨by rw [zero_smul]; exact hu0,
    by rw [zero_smul]; change v = 0; rw [huv_eq, hu0]⟩

/-- Commutative case of **Theorem 2.9(i)**: in a commutative power-associative algebra over a
field of characteristic `≠ 2, 3`, every element decomposes into $A_{1,1}(a) + A_{0,0}(a) +
\mathring{A}_{1/2}(a)$. -/
theorem exists_albert_decomp_of_comm {C : Type*} [NonUnitalNonAssocCommRing C] [Module F C]
    [SMulCommClass F C C] [IsScalarTower F C C] [IsPowerAssociative C] {a : C}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) (x : C) :
    ∃ x₁ ∈ eigenspace₂ F a 1 1, ∃ x₀ ∈ eigenspace₂ F a 0 0,
      ∃ xₕ ∈ symmEigenspace F a (1 / 2), x = x₁ + x₀ + xₕ := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  let L := leftMul F a; let R := rightMul F a
  have hLR_eq : L = R := by ext y; exact mul_comm a y
  let u := (L + R - 1) x; let x₁ := R x; let x₂ := x - R x
  let x₁' := R u; let x₁'' := (R + L - (2 : F) • 1) x₁
  let x₂' := u - R u; let x₂'' := (R + L) x₂
  have hx₁'_alt : x₁' = (R + L - 1) x₁ := by
    dsimp only [x₁', u, x₁]; rw [← hLR_eq]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self, map_sub, map_add]
  have hx₂'_alt : x₂' = (R + L - 1) x₂ := by
    dsimp only [x₂', u, x₂]; rw [← hLR_eq]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self, map_sub, map_add]
  have hRR : (R - 1) * R * (L + R - 1) = 0 :=
    rightMul_sub_one_mul_rightMul_mul_add_sub_one_eq_zero F ha hchar2 hchar3
  have hRx₁' : R x₁' = x₁' := by
    have h0 := LinearMap.congr_fun hRR x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.zero_apply] at h0
    exact sub_eq_zero.mp h0
  have hLx₁' : L x₁' = x₁' := by rw [hLR_eq]; exact hRx₁'
  have hRx₂' : R x₂' = 0 := by
    have hx₂'_eq : R x₂' = -(R x₁' - x₁') := by dsimp only [x₂', x₁']; rw [map_sub]; abel
    rw [hx₂'_eq, hRx₁', sub_self, neg_zero]
  have hLx₂' : L x₂' = 0 := by rw [hLR_eq]; exact hRx₂'
  have hhalf_eq : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  have hx₁'_mem : x₁' ∈ eigenspace₂ F a 1 1 :=
    mem_eigenspace₂_iff.mpr ⟨by rw [one_smul]; exact hLx₁', by rw [one_smul]; exact hRx₁'⟩
  have hnx₂'_mem : -x₂' ∈ eigenspace₂ F a 0 0 :=
    mem_eigenspace₂_iff.mpr ⟨by rw [zero_smul]; change L (-x₂') = 0; rw [map_neg, hLx₂', neg_zero],
      by rw [zero_smul]; change R (-x₂') = 0; rw [map_neg, hRx₂', neg_zero]⟩
  have hx''_mem : -x₁'' + x₂'' ∈ symmEigenspace F a (1 / 2) := by
    rw [mem_symmEigenspace_iff, hhalf_eq, one_smul]
    have hx₁''_eq : x₁'' = x₁' - x₁ := by
      rw [hx₁'_alt]; dsimp only [x₁'']
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
      module
    have hx₂''_eq : x₂'' = x₂' + x₂ := by
      rw [hx₂'_alt]; dsimp only [x₂'']
      simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self]; abel
    have hLRs1 : (L + R) x₁' = (2 : F) • x₁' := by
      simp only [LinearMap.add_apply, hLx₁', hRx₁', two_smul]
    have hLRs2 : (L + R) x₂' = 0 := by
      simp only [LinearMap.add_apply, hLx₂', hRx₂', add_zero]
    have hx₁_def : (L + R) x₁ = x₁' + x₁ := by
      rw [hx₁'_alt]; simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self]; abel
    have hx₂_def : (L + R) x₂ = x₂' + x₂ := by
      rw [hx₂'_alt]; simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self]; abel
    change (L + R) (-x₁'' + x₂'') = -x₁'' + x₂''
    rw [map_add, map_neg, hx₁''_eq, map_sub, hLRs1, hx₁_def, hx₂''_eq, map_add, hLRs2, hx₂_def]
    module
  refine ⟨x₁', hx₁'_mem, -x₂', hnx₂'_mem, -x₁'' + x₂'', hx''_mem, ?_⟩
  have hx₁_eq : x₁' - x₁'' = x₁ := by
    rw [hx₁'_alt]; dsimp only [x₁'']
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    module
  have hx₂_eq : x₂'' - x₂' = x₂ := by
    rw [hx₂'_alt]; dsimp only [x₂'']
    simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self]; abel
  calc
    x = x₁ + x₂ := by dsimp only [x₁, x₂]; abel
    _ = (x₁' - x₁'') + (x₂'' - x₂') := by rw [hx₁_eq, hx₂_eq]
    _ = x₁' + -x₂' + (-x₁'' + x₂'') := by abel
end Remark28AndTheorem29
section JordanSymmHelpers
private structure JordanSymm (F : Type*) (A : Type*) where
  val : A
private instance {F A : Type*} [AddCommGroup A] : AddCommGroup (JordanSymm F A) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg JordanSymm.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg JordanSymm.mk (zero_add x.val)
  add_zero x := congrArg JordanSymm.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg JordanSymm.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg JordanSymm.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg JordanSymm.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg JordanSymm.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg JordanSymm.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg JordanSymm.mk (neg_add_cancel x.val)
  add_comm x y := congrArg JordanSymm.mk (add_comm x.val y.val)

private instance {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A] :
    NonUnitalNonAssocCommRing (JordanSymm F A) where
  mul x y := ⟨(2 : F)⁻¹ • (x.val * y.val + y.val * x.val)⟩
  left_distrib x y z := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • (x.val * (y.val + z.val) + (y.val + z.val) * x.val) =
      (2 : F)⁻¹ • (x.val * y.val + y.val * x.val) + (2 : F)⁻¹ • (x.val * z.val + z.val * x.val)
    rw [mul_add, add_mul, ← smul_add]; congr 1; abel
  right_distrib x y z := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • ((x.val + y.val) * z.val + z.val * (x.val + y.val)) =
      (2 : F)⁻¹ • (x.val * z.val + z.val * x.val) + (2 : F)⁻¹ • (y.val * z.val + z.val * y.val)
    rw [add_mul, mul_add, ← smul_add]; congr 1; abel
  zero_mul x := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • ((0 : A) * x.val + x.val * 0) = 0
    rw [zero_mul, mul_zero, add_zero, smul_zero]
  mul_zero x := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • (x.val * (0 : A) + 0 * x.val) = 0
    rw [mul_zero, zero_mul, add_zero, smul_zero]
  mul_comm x y := congrArg JordanSymm.mk <| by rw [add_comm]
private instance {F A : Type*} [Field F] [AddCommGroup A] [Module F A] :
    Module F (JordanSymm F A) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg JordanSymm.mk (one_smul F x.val)
  mul_smul c d x := congrArg JordanSymm.mk (mul_smul c d x.val)
  smul_zero c := congrArg JordanSymm.mk (smul_zero c)
  smul_add c x y := congrArg JordanSymm.mk (smul_add c x.val y.val)
  add_smul c d x := congrArg JordanSymm.mk (add_smul c d x.val)
  zero_smul x := congrArg JordanSymm.mk (zero_smul F x.val)
private instance {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] :
    SMulCommClass F (JordanSymm F A) (JordanSymm F A) where
  smul_comm c u v := congrArg JordanSymm.mk <| by
    change c • ((2 : F)⁻¹ • (u.val * v.val + v.val * u.val)) =
      (2 : F)⁻¹ • (u.val * (c • v.val) + (c • v.val) * u.val)
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
private instance {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] :
    IsScalarTower F (JordanSymm F A) (JordanSymm F A) where
  smul_assoc c u v := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • ((c • u.val) * v.val + v.val * (c • u.val)) =
      c • ((2 : F)⁻¹ • (u.val * v.val + v.val * u.val))
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]

private lemma jordanSymm_isPowerAssociative (F A : Type*) [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsPowerAssociative A]
    (h2 : (2 : F) ≠ 0) : IsPowerAssociative (JordanSymm F A) where
  rightMulPow_mul x a b := by
    have hpow : ∀ n : ℕ, rightMulPow x n = ⟨rightMulPow x.val n⟩ := by
      intro n
      induction n with
      | zero => rw [rightMulPow_zero, rightMulPow_zero]
      | succ n ih =>
        rw [rightMulPow_succ, ih]; apply congrArg JordanSymm.mk
        have hcomm := rightMulPow_mul_comm x.val n 0
        rw [rightMulPow_zero] at hcomm
        change (2 : F)⁻¹ • (x.val * rightMulPow x.val n + rightMulPow x.val n * x.val) =
          rightMulPow x.val (n + 1)
        rw [hcomm, ← two_smul F, smul_smul, inv_mul_cancel₀ h2, one_smul, rightMulPow_succ]
    rw [hpow a, hpow b, hpow (a + b + 1)]; apply congrArg JordanSymm.mk
    have hcomm := rightMulPow_mul_comm x.val a b
    change (2 : F)⁻¹ • (rightMulPow x.val a * rightMulPow x.val b +
      rightMulPow x.val b * rightMulPow x.val a) = rightMulPow x.val (a + b + 1)
    rw [← hcomm, ← two_smul F, smul_smul, inv_mul_cancel₀ h2, one_smul,
      IsPowerAssociative.rightMulPow_mul]

private lemma jordanSymm_symmEigenspace_iff {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (h2 : (2 : F) ≠ 0)
    (a y : JordanSymm F A) (μ : F) :
    y ∈ symmEigenspace F a μ ↔ y.val ∈ symmEigenspace F a.val μ := by
  rw [mem_symmEigenspace_iff, mem_symmEigenspace_iff]
  constructor
  · intro hy
    have hval := congrArg JordanSymm.val hy
    change (2 : F)⁻¹ • (a.val * y.val + y.val * a.val) +
      (2 : F)⁻¹ • (y.val * a.val + a.val * y.val) = (2 * μ) • y.val at hval
    rwa [add_comm (y.val * a.val) (a.val * y.val), ← two_smul F, smul_smul,
      mul_inv_cancel₀ h2, one_smul] at hval
  · intro hy
    apply congrArg JordanSymm.mk
    change (2 : F)⁻¹ • (a.val * y.val + y.val * a.val) +
      (2 : F)⁻¹ • (y.val * a.val + a.val * y.val) = (2 * μ) • y.val
    rwa [add_comm (y.val * a.val) (a.val * y.val), ← two_smul F, smul_smul,
      mul_inv_cancel₀ h2, one_smul]
end JordanSymmHelpers
section Remark28AndTheorem29
variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]
/-- Existence of Albert's three-part decomposition $x = x_{1,1} + x_{0,0} + x_{1/2}$ in any
power-associative algebra over a field of characteristic `≠ 2, 3` (**Theorem 2.9(i)**). -/
theorem exists_albert_decomp [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) (x : A) :
    ∃ x₁ ∈ eigenspace₂ F a 1 1, ∃ x₀ ∈ eigenspace₂ F a 0 0,
      ∃ xₕ ∈ symmEigenspace F a (1 / 2), x = x₁ + x₀ + xₕ := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have instPA : IsPowerAssociative (JordanSymm F A) := jordanSymm_isPowerAssociative F A h2
  have haJ : IsIdempotentElem (⟨a⟩ : JordanSymm F A) := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • (a * a + a * a) = a
    rw [ha.eq, ← two_smul F a, smul_smul, inv_mul_cancel₀ h2, one_smul]
  obtain ⟨y₁, hy₁, y₀, hy₀, yₕ, hyₕ, hdecomp⟩ :=
    exists_albert_decomp_of_comm (F := F) haJ hchar2 hchar3 ⟨x⟩
  have hx₁ : y₁.val ∈ eigenspace₂ F a 1 1 := by
    rw [← symmEigenspace_one_eq_eigenspace₂ F ha hchar2, ← jordanSymm_symmEigenspace_iff h2]
    exact eigenspace₂_le_symmEigenspace (⟨a⟩ : JordanSymm F A) 1 hy₁
  have hx₀ : y₀.val ∈ eigenspace₂ F a 0 0 := by
    rw [← symmEigenspace_zero_eq_eigenspace₂ F ha hchar2, ← jordanSymm_symmEigenspace_iff h2]
    exact eigenspace₂_le_symmEigenspace (⟨a⟩ : JordanSymm F A) 0 hy₀
  exact ⟨y₁.val, hx₁, y₀.val, hx₀, yₕ.val,
    (jordanSymm_symmEigenspace_iff h2 ⟨a⟩ yₕ (1 / 2)).mp hyₕ,
    congrArg JordanSymm.val hdecomp⟩

/-- Uniqueness of Albert's three-part decomposition $x = x_{1,1} + x_{0,0} + x_{1/2}$ over a
field of characteristic `≠ 2`. -/
theorem albert_decomp_unique {a x : A} (hchar2 : ringChar F ≠ 2)
    {u₁ u₀ uₕ v₁ v₀ vₕ : A}
    (hu₁ : u₁ ∈ eigenspace₂ F a 1 1) (hu₀ : u₀ ∈ eigenspace₂ F a 0 0)
    (huₕ : uₕ ∈ symmEigenspace F a (1 / 2))
    (hv₁ : v₁ ∈ eigenspace₂ F a 1 1) (hv₀ : v₀ ∈ eigenspace₂ F a 0 0)
    (hvₕ : vₕ ∈ symmEigenspace F a (1 / 2))
    (hx : x = u₁ + u₀ + uₕ) (hy : x = v₁ + v₀ + vₕ) :
    u₁ = v₁ ∧ u₀ = v₀ ∧ uₕ = vₕ := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  set d₁ := u₁ - v₁; set d₀ := u₀ - v₀; set dₕ := uₕ - vₕ
  have hd₁ : d₁ ∈ eigenspace₂ F a 1 1 := Submodule.sub_mem _ hu₁ hv₁
  have hd₀ : d₀ ∈ eigenspace₂ F a 0 0 := Submodule.sub_mem _ hu₀ hv₀
  have hdₕ : dₕ ∈ symmEigenspace F a (1 / 2) := Submodule.sub_mem _ huₕ hvₕ
  have hsum : d₁ + d₀ + dₕ = 0 := by
    calc d₁ + d₀ + dₕ = (u₁ + u₀ + uₕ) - (v₁ + v₀ + vₕ) := by dsimp only [d₁, d₀, dₕ]; abel
      _ = 0 := by rw [← hx, ← hy, sub_self]
  obtain ⟨hd₁l, hd₁r⟩ := mem_eigenspace₂_iff.mp hd₁
  obtain ⟨hd₀l, hd₀r⟩ := mem_eigenspace₂_iff.mp hd₀
  have hdₕs : a * dₕ + dₕ * a = dₕ := by
    have h := mem_symmEigenspace_iff.mp hdₕ; rwa [hhalf, one_smul] at h
  have hJ1 : (2 : F) • d₁ + dₕ = 0 := by
    have h0 : a * (d₁ + d₀ + dₕ) + (d₁ + d₀ + dₕ) * a = 0 := by
      rw [hsum, mul_zero, zero_mul, add_zero]
    simp only [mul_add, add_mul, hd₁l, hd₁r, hd₀l, hd₀r, one_smul, zero_smul] at h0
    calc (2 : F) • d₁ + dₕ = d₁ + 0 + a * dₕ + (d₁ + 0 + dₕ * a) - (a * dₕ + dₕ * a - dₕ) := by
          module
      _ = 0 := by rw [h0, hdₕs, sub_self, sub_zero]
  have hJ2 : (4 : F) • d₁ + dₕ = 0 := by
    have h0 : a * ((2 : F) • d₁ + dₕ) + ((2 : F) • d₁ + dₕ) * a = 0 := by
      rw [hJ1, mul_zero, zero_mul, add_zero]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hd₁l, hd₁r, one_smul] at h0
    calc (4 : F) • d₁ + dₕ = ((2 : F) • d₁ + a * dₕ + ((2 : F) • d₁ + dₕ * a)) -
          (a * dₕ + dₕ * a - dₕ) := by module
      _ = 0 := by rw [h0, hdₕs, sub_self, sub_zero]
  have hd₁_zero : d₁ = 0 := by
    have h2d₁ : (2 : F) • d₁ = 0 := by
      calc (2 : F) • d₁ = ((4 : F) • d₁ + dₕ) - ((2 : F) • d₁ + dₕ) := by module
        _ = 0 := by rw [hJ2, hJ1, sub_self]
    exact (smul_eq_zero.mp h2d₁).resolve_left h2
  have hdₕ_zero : dₕ = 0 := by
    calc dₕ = ((2 : F) • d₁ + dₕ) - (2 : F) • d₁ := by module
      _ = 0 := by rw [hJ1, hd₁_zero, smul_zero, sub_self]
  have hd₀_zero : d₀ = 0 := by
    calc d₀ = (d₁ + d₀ + dₕ) - d₁ - dₕ := by abel
      _ = 0 := by rw [hsum, hd₁_zero, hdₕ_zero, sub_zero, sub_zero]
  exact ⟨sub_eq_zero.mp hd₁_zero, sub_eq_zero.mp hd₀_zero, sub_eq_zero.mp hdₕ_zero⟩

/-- The three-component family of submodules $A_{1,1}(a)$, $A_{0,0}(a)$, and
$\mathring{A}_{1/2}(a)$ indexed by `Fin 3` in Albert's decomposition. -/
def albertDecompSubmodules (a : A) : Fin 3 → Submodule F A
  | 0 => eigenspace₂ F a 1 1
  | 1 => eigenspace₂ F a 0 0
  | 2 => symmEigenspace F a (1 / 2)

/-- **Theorem 2.9(i)**: in any power-associative algebra over a field of characteristic `≠ 2, 3`,
$A$ decomposes as the internal direct sum
$A_{1,1}(a) \oplus A_{0,0}(a) \oplus \mathring{A}_{1/2}(a)$. -/
theorem albertDecompSubmodules_directSum_isInternal [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    DirectSum.IsInternal (albertDecompSubmodules F a) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff, Submodule.eq_bot_iff]
    fin_cases i
    · rintro x ⟨hxi, hxrest⟩; dsimp at hxi hxrest
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 0), albertDecompSubmodules F a j) ≤
          eigenspace₂ F a 0 0 ⊔ symmEigenspace F a (1 / 2) :=
        iSup₂_le fun j hji ↦ by fin_cases j <;> simp_all [albertDecompSubmodules]
      obtain ⟨u₀, hu₀, uₕ, huₕ, rfl⟩ := Submodule.mem_sup.mp (hle hxrest)
      exact (albert_decomp_unique F (x := u₀ + uₕ) hchar2 hxi (zero_mem _) (zero_mem _)
        (zero_mem _) hu₀ huₕ (by abel) (by abel)).1
    · rintro x ⟨hxi, hxrest⟩; dsimp at hxi hxrest
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 1), albertDecompSubmodules F a j) ≤
          eigenspace₂ F a 1 1 ⊔ symmEigenspace F a (1 / 2) :=
        iSup₂_le fun j hji ↦ by fin_cases j <;> simp_all [albertDecompSubmodules]
      obtain ⟨u₁, hu₁, uₕ, huₕ, rfl⟩ := Submodule.mem_sup.mp (hle hxrest)
      exact (albert_decomp_unique F (x := u₁ + uₕ) hchar2 (zero_mem _) hxi (zero_mem _)
        hu₁ (zero_mem _) huₕ (by abel) (by abel)).2.1
    · rintro x ⟨hxi, hxrest⟩; dsimp at hxi hxrest
      have hle : (⨆ (j : Fin 3) (_ : j ≠ 2), albertDecompSubmodules F a j) ≤
          eigenspace₂ F a 1 1 ⊔ eigenspace₂ F a 0 0 :=
        iSup₂_le fun j hji ↦ by fin_cases j <;> simp_all [albertDecompSubmodules]
      obtain ⟨u₁, hu₁, u₀, hu₀, rfl⟩ := Submodule.mem_sup.mp (hle hxrest)
      exact (albert_decomp_unique F (x := u₁ + u₀) hchar2 (zero_mem _) (zero_mem _) hxi
        hu₁ hu₀ (zero_mem _) (by abel) (by abel)).2.2
  · rw [eq_top_iff]
    intro x _
    obtain ⟨x₁, hx₁, x₀, hx₀, xₕ, hxₕ, rfl⟩ := exists_albert_decomp F ha hchar2 hchar3 x
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hx₁) (Submodule.mem_iSup_of_mem 1 hx₀))
      (Submodule.mem_iSup_of_mem 2 hxₕ)

private lemma add_sub_one_on_albert_decomp {a y₁ y₀ yₕ : A} (h2 : (2 : F) ≠ 0)
    (hy₁ : y₁ ∈ eigenspace₂ F a 1 1) (hy₀ : y₀ ∈ eigenspace₂ F a 0 0)
    (hyₕ : yₕ ∈ symmEigenspace F a (1 / 2)) :
    (leftMul F a + rightMul F a - 1) (y₁ + y₀ + yₕ) = y₁ - y₀ := by
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  obtain ⟨hy₁l, hy₁r⟩ := mem_eigenspace₂_iff.mp hy₁
  obtain ⟨hy₀l, hy₀r⟩ := mem_eigenspace₂_iff.mp hy₀
  have hyₕs : a * yₕ + yₕ * a = yₕ := by
    have h := mem_symmEigenspace_iff.mp hyₕ; rwa [hhalf, one_smul] at h
  simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_add, add_mul,
    hy₁l, hy₁r, hy₀l, hy₀r, one_smul, zero_smul]
  calc y₁ + 0 + a * yₕ + (y₁ + 0 + yₕ * a) - (y₁ + y₀ + yₕ)
        = (y₁ - y₀) + (a * yₕ + yₕ * a - yₕ) := by abel
    _ = y₁ - y₀ := by rw [hyₕs, sub_self, add_zero]

/-- **Theorem 2.9(ii)** (first projector range): $A_{1,1}(a) = X_a(L_a + R_a - 1)A$ for
$X \in \{L, R\}$. -/
theorem eigenspace₂_one_one_eq_range [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {X : Module.End F A} (hX : X = leftMul F a ∨ X = rightMul F a) :
    eigenspace₂ F a 1 1 = LinearMap.range (X * (leftMul F a + rightMul F a - 1)) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hX_on : ∀ y ∈ eigenspace₂ F a 1 1, X y = y := fun y hy ↦ by
    obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy; rcases hX with rfl | rfl <;> simp [hyl, hyr]
  have hX_zero : ∀ y ∈ eigenspace₂ F a 0 0, X y = 0 := fun y hy ↦ by
    obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy; rcases hX with rfl | rfl <;> simp [hyl, hyr]
  apply le_antisymm
  · intro x hx; refine ⟨x, ?_⟩
    obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
    have hLR : (leftMul F a + rightMul F a - 1) x = x := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hxl, hxr, one_smul]; abel
    rw [mul_apply_eq_comp, hLR, hX_on x hx]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y₁, hy₁, y₀, hy₀, yₕ, hyₕ, rfl⟩ := exists_albert_decomp F ha hchar2 hchar3 y
    rw [mul_apply_eq_comp, add_sub_one_on_albert_decomp F h2 hy₁ hy₀ hyₕ,
      map_sub, hX_on y₁ hy₁, hX_zero y₀ hy₀, sub_zero]
    exact hy₁

/-- **Theorem 2.9(ii)** (second projector range): $A_{0,0}(a) = (X_a - 1)(L_a + R_a - 1)A$ for
$X \in \{L, R\}$. -/
theorem eigenspace₂_zero_zero_eq_range [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {X : Module.End F A} (hX : X = leftMul F a ∨ X = rightMul F a) :
    eigenspace₂ F a 0 0 = LinearMap.range ((X - 1) * (leftMul F a + rightMul F a - 1)) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hX_on : ∀ y ∈ eigenspace₂ F a 1 1, X y = y := fun y hy ↦ by
    obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy; rcases hX with rfl | rfl <;> simp [hyl, hyr]
  have hX_zero : ∀ y ∈ eigenspace₂ F a 0 0, X y = 0 := fun y hy ↦ by
    obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy; rcases hX with rfl | rfl <;> simp [hyl, hyr]
  apply le_antisymm
  · intro x hx; refine ⟨x, ?_⟩
    obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
    have hLR : (leftMul F a + rightMul F a - 1) x = -x := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hxl, hxr, zero_smul]; abel
    rw [mul_apply_eq_comp, hLR, LinearMap.sub_apply, one_apply_eq_self, map_neg,
      hX_zero x hx, neg_zero, zero_sub, neg_neg]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y₁, hy₁, y₀, hy₀, yₕ, hyₕ, rfl⟩ := exists_albert_decomp F ha hchar2 hchar3 y
    rw [mul_apply_eq_comp, add_sub_one_on_albert_decomp F h2 hy₁ hy₀ hyₕ,
      LinearMap.sub_apply, one_apply_eq_self, map_sub, hX_on y₁ hy₁, hX_zero y₀ hy₀]
    have heq : y₁ - 0 - (y₁ - y₀) = y₀ := by abel
    rw [heq]; exact hy₀

/-- **Theorem 2.9(ii)** (third projector range):
$\mathring{A}_{1/2}(a) = (R_a + L_a)(R_a + L_a - 2)A$. -/
theorem symmEigenspace_half_eq_range [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    symmEigenspace F a (1 / 2) =
      LinearMap.range
        ((rightMul F a + leftMul F a) * (rightMul F a + leftMul F a - (2 : F) • 1)) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  apply le_antisymm
  · intro x hx; refine ⟨-x, ?_⟩
    have hxs : a * x + x * a = x := by
      have h := mem_symmEigenspace_iff.mp hx; rwa [hhalf, one_smul] at h
    have h1 : (rightMul F a + leftMul F a - (2 : F) • 1) (-x) = x := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self,  LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        neg_mul, mul_neg]
      calc -(x * a) + -(a * x) - (2 : F) • -x = (2 : F) • x - (a * x + x * a) := by module
        _ = x := by rw [hxs]; module
    rw [mul_apply_eq_comp, h1]
    simp only [LinearMap.add_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, add_comm (x * a) (a * x), hxs]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y₁, hy₁, y₀, hy₀, yₕ, hyₕ, rfl⟩ := exists_albert_decomp F ha hchar2 hchar3 y
    obtain ⟨hy₁l, hy₁r⟩ := mem_eigenspace₂_iff.mp hy₁
    obtain ⟨hy₀l, hy₀r⟩ := mem_eigenspace₂_iff.mp hy₀
    have hyₕs : a * yₕ + yₕ * a = yₕ := by
      have h := mem_symmEigenspace_iff.mp hyₕ; rwa [hhalf, one_smul] at h
    have h1 : (rightMul F a + leftMul F a - (2 : F) • 1) (y₁ + y₀ + yₕ) =
        -((2 : F) • y₀ + yₕ) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self,  LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        add_mul, mul_add, hy₁l, hy₁r, hy₀l, hy₀r, one_smul, zero_smul]
      calc (y₁ + 0 + yₕ * a + (y₁ + 0 + a * yₕ)) - (2 : F) • (y₁ + y₀ + yₕ)
            = -((2 : F) • y₀ + yₕ) + (a * yₕ + yₕ * a - yₕ) := by module
        _ = -((2 : F) • y₀ + yₕ) := by rw [hyₕs, sub_self, add_zero]
    rw [mul_apply_eq_comp, h1, map_neg, map_add, map_smul]
    have hRL0 : (rightMul F a + leftMul F a) y₀ = 0 := by
      simp only [LinearMap.add_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hy₀r, hy₀l, zero_smul, add_zero]
    have hRLh : (rightMul F a + leftMul F a) yₕ = yₕ := by
      simp only [LinearMap.add_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, add_comm (yₕ * a) (a * yₕ), hyₕs]
    rw [hRL0, smul_zero, zero_add, hRLh]
    exact Submodule.neg_mem _ hyₕ

end Remark28AndTheorem29

/-! ### Albert's Fusion Theorem -/

section AlbertFusionTheorem

variable (F : Type*) {A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
variable [SMulCommClass F A A] [IsScalarTower F A A]

/-- **Albert's Fusion Theorem (iv)** (left action): if `A` is flexible and `char F ≠ 2`, then
$a \mathring{A}_{1/2}(a) \subseteq \mathring{A}_{1/2}(a)$. -/
theorem mul_mem_symmEigenspace_half_left [IsFlexible A] (hchar2 : ringChar F ≠ 2)
    {a x : A} (hx : x ∈ symmEigenspace F a (1 / 2)) :
    a * x ∈ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  rw [mem_symmEigenspace_iff, hhalf, one_smul] at hx ⊢
  have hxa : x * a = x - a * x := eq_sub_of_add_eq' hx
  have hflex : (a * x) * a = a * (x * a) := IsFlexible.flexible a x
  rw [hxa, mul_sub] at hflex
  calc a * (a * x) + (a * x) * a = a * (a * x) + (a * x - a * (a * x)) := by rw [hflex]
    _ = a * x := by abel

/-- **Albert's Fusion Theorem (iv)** (right action): if `A` is flexible and `char F ≠ 2`, then
$\mathring{A}_{1/2}(a) a \subseteq \mathring{A}_{1/2}(a)$. -/
theorem mul_mem_symmEigenspace_half_right [IsFlexible A] (hchar2 : ringChar F ≠ 2)
    {a x : A} (hx : x ∈ symmEigenspace F a (1 / 2)) :
    x * a ∈ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  have hx_eq : x * a = x - a * x := by
    have h := mem_symmEigenspace_iff.mp hx; rw [hhalf, one_smul] at h; exact eq_sub_of_add_eq' h
  rw [hx_eq]
  exact Submodule.sub_mem _ hx (mul_mem_symmEigenspace_half_left F hchar2 hx)

private lemma fourthPower_quad_idempotent [IsFourthPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) (z : A) :
    a * (z * z) + (z * z) * a + (a * z + z * a) * (a * z + z * a) =
      a * (a * (z * z) + z * (a * z + z * a)) + z * (a * (a * z + z * a) + z * a) :=
  sub_eq_zero.mp (quartic_coeff_two_eq_zero (two_ne_zero_of_ringChar_ne_two hchar2)
    (three_ne_zero_of_ringChar_ne_three hchar3) (fourthPower_quartic_idempotent ha z))

private lemma fourthPower_bivariate_idempotent [IsFourthPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) (x y : A) :
    (a * (x * y + y * x) + (x * y + y * x) * a +
      (a * x + x * a) * (a * y + y * a) + (a * y + y * a) * (a * x + x * a)) =
      a * (a * (x * y + y * x) + x * (a * y + y * a) + y * (a * x + x * a)) +
        x * (a * (a * y + y * a) + y * a) + y * (a * (a * x + x * a) + x * a) := by
  have hqxy := fourthPower_quad_idempotent F ha hchar2 hchar3 (x + y)
  have hqx := fourthPower_quad_idempotent F ha hchar2 hchar3 x
  have hqy := fourthPower_quad_idempotent F ha hchar2 hchar3 y
  simp only [add_mul, mul_add] at hqxy hqx hqy
  calc (a * (x * y + y * x) + (x * y + y * x) * a +
        (a * x + x * a) * (a * y + y * a) + (a * y + y * a) * (a * x + x * a))
      = ((a * (x * x) + a * (y * x) + (a * (x * y) + a * (y * y)) +
          (x * x * a + y * x * a + (x * y * a + y * y * a)) +
          (a * x * (a * x) + a * y * (a * x) + (x * a * (a * x) + y * a * (a * x)) +
            (a * x * (a * y) + a * y * (a * y) + (x * a * (a * y) + y * a * (a * y))) +
            (a * x * (x * a) + a * y * (x * a) + (x * a * (x * a) + y * a * (x * a)) +
              (a * x * (y * a) + a * y * (y * a) + (x * a * (y * a) + y * a * (y * a)))))) -
          (a * (x * x) + x * x * a +
            (a * x * (a * x) + x * a * (a * x) + (a * x * (x * a) + x * a * (x * a)))) -
          (a * (y * y) + y * y * a +
            (a * y * (a * y) + y * a * (a * y) + (a * y * (y * a) + y * a * (y * a))))) := by
        simp only [add_mul, mul_add]; abel
    _ = ((a * (a * (x * x)) + a * (a * (y * x)) + (a * (a * (x * y)) + a * (a * (y * y))) +
          (a * (x * (a * x)) + a * (y * (a * x)) + (a * (x * (a * y)) + a * (y * (a * y))) +
            (a * (x * (x * a)) + a * (y * (x * a)) + (a * (x * (y * a)) + a * (y * (y * a))))) +
          (x * (a * (a * x)) + y * (a * (a * x)) + (x * (a * (a * y)) + y * (a * (a * y))) +
            (x * (a * (x * a)) + y * (a * (x * a)) + (x * (a * (y * a)) + y * (a * (y * a)))) +
            (x * (x * a) + y * (x * a) + (x * (y * a) + y * (y * a))))) -
          (a * (a * (x * x)) + (a * (x * (a * x)) + a * (x * (x * a))) +
            (x * (a * (a * x)) + x * (a * (x * a)) + x * (x * a))) -
          (a * (a * (y * y)) + (a * (y * (a * y)) + a * (y * (y * a))) +
            (y * (a * (a * y)) + y * (a * (y * a)) + y * (y * a)))) := by rw [hqxy, hqx, hqy]
    _ = a * (a * (x * y + y * x) + x * (a * y + y * a) + y * (a * x + x * a)) +
          x * (a * (a * y + y * a) + y * a) + y * (a * (a * x + x * a) + x * a) := by
        simp only [mul_add]; abel

private lemma albert_component_formula [IsPowerAssociative A] {a p : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    (hp_comm : a * p = p * a) :
    ∃ p₁ ∈ eigenspace₂ F a 1 1, ∃ p₀ ∈ eigenspace₂ F a 0 0,
      ∃ pₕ ∈ symmEigenspace F a (1 / 2),
      p = p₁ + p₀ + pₕ ∧
      a * p = p₁ + (2 : F)⁻¹ • pₕ ∧
      a * (a * p) = p₁ + (4 : F)⁻¹ • pₕ := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  obtain ⟨p₁, hp₁, p₀, hp₀, pₕ, hpₕ, hp_decomp⟩ := exists_albert_decomp F ha hchar2 hchar3 p
  obtain ⟨hp₁l, hp₁r⟩ := mem_eigenspace₂_iff.mp hp₁
  obtain ⟨hp₀l, hp₀r⟩ := mem_eigenspace₂_iff.mp hp₀
  rw [one_smul] at hp₁l hp₁r; rw [zero_smul] at hp₀l hp₀r
  have hpₕs : a * pₕ + pₕ * a = pₕ := by
    have h := mem_symmEigenspace_iff.mp hpₕ; rwa [hhalf, one_smul] at h
  have hpₕ_comm : a * pₕ = pₕ * a := by
    calc a * pₕ = (a * p - p * a) - (a * p₁ - p₁ * a) - (a * p₀ - p₀ * a) + pₕ * a := by
          rw [hp_decomp]; simp only [mul_add, add_mul]; abel
      _ = pₕ * a := by rw [hp_comm, hp₁l, hp₁r, hp₀l, hp₀r]; abel
  have hapₕ : a * pₕ = (2 : F)⁻¹ • pₕ := by
    have h2u : (2 : F) • (a * pₕ) = pₕ := by
      calc (2 : F) • (a * pₕ) = a * pₕ + a * pₕ := two_smul F (a * pₕ)
        _ = a * pₕ + pₕ * a := by rw [hpₕ_comm]
        _ = pₕ := hpₕs
    calc a * pₕ = (2 : F)⁻¹ • ((2 : F) • (a * pₕ)) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (2 : F)⁻¹ • pₕ := by rw [h2u]
  have h4 : (4 : F) = 2 * 2 := by ring
  have haapₕ : a * (a * pₕ) = (4 : F)⁻¹ • pₕ := by
    rw [hapₕ, mul_smul_comm, hapₕ, smul_smul, h4, mul_inv]
  have hap : a * p = p₁ + (2 : F)⁻¹ • pₕ := by
    rw [hp_decomp, mul_add, mul_add, hp₁l, hp₀l, hapₕ, add_zero]
  have haap : a * (a * p) = p₁ + (4 : F)⁻¹ • pₕ := by
    rw [hap, mul_add, hp₁l, mul_smul_comm, hapₕ, smul_smul, h4, mul_inv]
  exact ⟨p₁, hp₁, p₀, hp₀, pₕ, hpₕ, hp_decomp, hap, haap⟩

private lemma eigenspace₂_jordan_commute [IsFlexible A] {a x y : A} {μ : F}
    (hx : x ∈ eigenspace₂ F a μ μ) (hy : y ∈ eigenspace₂ F a μ μ) :
    a * (x * y + y * x) = (x * y + y * x) * a := by
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy
  have hflex1 : (a * x) * y - a * (x * y) + ((y * x) * a - y * (x * a)) = 0 := by
    simpa only [associator_apply] using associator_add_swap_outer a x y
  have hflex2 : (a * y) * x - a * (y * x) + ((x * y) * a - x * (y * a)) = 0 := by
    simpa only [associator_apply] using associator_add_swap_outer a y x
  rw [hxl, hxr, smul_mul_assoc, mul_smul_comm] at hflex1
  rw [hyl, hyr, smul_mul_assoc, mul_smul_comm] at hflex2
  calc
    a * (x * y + y * x) = (x * y + y * x) * a -
        (μ • (x * y) - a * (x * y) + ((y * x) * a - μ • (y * x))) -
        (μ • (y * x) - a * (y * x) + ((x * y) * a - μ • (x * y))) := by
      rw [mul_add, add_mul]; module
    _ = (x * y + y * x) * a := by rw [hflex1, hflex2, sub_zero, sub_zero]

/-- **Albert's Fusion Theorem (ii)** (case $\lambda = 1$): if `A` is flexible and
power-associative with `char F ≠ 2, 3`, then $A_{1,1}(a)$ is closed under multiplication. -/
theorem mul_mem_eigenspace₂_one_one [IsFlexible A] [IsPowerAssociative A] {a x y : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    (hx : x ∈ eigenspace₂ F a 1 1) (hy : y ∈ eigenspace₂ F a 1 1) :
    x * y ∈ eigenspace₂ F a 1 1 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have h3 := three_ne_zero_of_ringChar_ne_three hchar3
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy
  rw [one_smul] at hxl hxr hyl hyr
  have hskew : x * y - y * x ∈ eigenspace₂ F a 1 1 := by
    rw [← symmEigenspace_one_eq_eigenspace₂ F ha hchar2, mem_symmEigenspace_iff, mul_one]
    have hflex1 : (a * x) * y - a * (x * y) + ((y * x) * a - y * (x * a)) = 0 := by
      simpa only [associator_apply] using associator_add_swap_outer a x y
    have hflex2 : (a * y) * x - a * (y * x) + ((x * y) * a - x * (y * a)) = 0 := by
      simpa only [associator_apply] using associator_add_swap_outer a y x
    rw [hxl, hxr] at hflex1; rw [hyl, hyr] at hflex2
    calc a * (x * y - y * x) + (x * y - y * x) * a
          = (2 : F) • (x * y - y * x) - (x * y - a * (x * y) + ((y * x) * a - y * x)) +
              (y * x - a * (y * x) + ((x * y) * a - x * y)) := by
            rw [mul_sub, sub_mul]; module
      _ = (2 : F) • (x * y - y * x) := by rw [hflex1, hflex2, sub_zero, add_zero]
  set z := x * y + y * x
  have hz_comm : a * z = z * a := eigenspace₂_jordan_commute F hx hy
  have h4 := fourthPower_bivariate_idempotent F ha hchar2 hchar3 x y
  have hjx : a * x + x * a = (2 : F) • x := by rw [hxl, hxr, two_smul]
  have hjy : a * y + y * a = (2 : F) • y := by rw [hyl, hyr, two_smul]
  rw [hjx, hjy] at h4
  simp only [mul_smul_comm, smul_mul_assoc, hxl, hxr, hyl, hyr] at h4
  have hzeq : a * (a * z) - z = 0 := by
    have hraw : a * (a * z) + a * z - z * a - z = 0 := by
      dsimp only [z]
      calc a * (a * (x * y + y * x)) + a * (x * y + y * x) - (x * y + y * x) * a - (x * y + y * x)
            = (a * (a * (x * y + y * x) + (2 : F) • (x * y) + (2 : F) • (y * x)) +
                x * ((2 : F) • y + y) + y * ((2 : F) • x + x)) -
              (a * (x * y + y * x) + (x * y + y * x) * a +
                (2 : F) • ((2 : F) • (x * y)) + (2 : F) • ((2 : F) • (y * x))) := by
              simp only [mul_add, mul_smul_comm]; module
        _ = 0 := sub_eq_zero.mpr h4.symm
    calc a * (a * z) - z = (a * (a * z) + a * z - z * a - z) - (a * z - z * a) := by abel
      _ = 0 := by rw [hraw, hz_comm, sub_self, sub_zero]
  obtain ⟨z₁, hz₁, z₀, hz₀, zₕ, hzₕ, hz_decomp, _, haaz⟩ :=
    albert_component_formula F ha hchar2 hchar3 hz_comm
  have hcomp : (-1 : F) • z₀ + (-3 / 4 : F) • zₕ = 0 := by
    have h4h : (-3 / 4 : F) = -1 + (4 : F)⁻¹ := by
      have h4' : (4 : F) = 2 * 2 := by ring
      rw [h4']; field_simp [h2]; ring
    calc (-1 : F) • z₀ + (-3 / 4 : F) • zₕ
          = (z₁ + (4 : F)⁻¹ • zₕ) - (z₁ + z₀ + zₕ) := by rw [h4h]; module
      _ = a * (a * z) - z := by rw [← haaz, ← hz_decomp]
      _ = 0 := hzeq
  have hu := albert_decomp_unique F (x := (0 : A)) hchar2
    (zero_mem _) (Submodule.smul_mem _ (-1 : F) hz₀) (Submodule.smul_mem _ (-3 / 4 : F) hzₕ)
    (zero_mem _) (zero_mem _) (zero_mem _)
    (by calc (0 : A) = (-1 : F) • z₀ + (-3 / 4 : F) • zₕ := hcomp.symm
          _ = 0 + (-1 : F) • z₀ + (-3 / 4 : F) • zₕ := by abel) (by abel)
  have hz₀0 : z₀ = 0 := (smul_eq_zero.mp hu.2.1).resolve_left (by norm_num)
  have hzₕ0 : zₕ = 0 := by
    refine (smul_eq_zero.mp hu.2.2).resolve_left fun h0 ↦ ?_
    have hfac : (-3 / 4 : F) = -(3 * (2 * 2)⁻¹) := by ring
    rw [hfac, neg_eq_zero] at h0
    exact mul_ne_zero h3 (inv_ne_zero (mul_ne_zero h2 h2)) h0
  have hz_mem : z ∈ eigenspace₂ F a 1 1 := by
    rw [hz_decomp, hz₀0, hzₕ0, add_zero, add_zero]; exact hz₁
  have hxy : x * y = (2 : F)⁻¹ • (z + (x * y - y * x)) := by
    dsimp only [z]
    calc x * y = (2 : F)⁻¹ • ((2 : F) • (x * y)) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (2 : F)⁻¹ • ((x * y + y * x) + (x * y - y * x)) := by module
  rw [hxy]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hz_mem hskew)

/-- **Albert's Fusion Theorem (ii)** (case $\lambda = 0$): if `A` is flexible and
power-associative with `char F ≠ 2, 3`, then $A_{0,0}(a)$ is closed under multiplication. -/
theorem mul_mem_eigenspace₂_zero_zero [IsFlexible A] [IsPowerAssociative A] {a x y : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    (hx : x ∈ eigenspace₂ F a 0 0) (hy : y ∈ eigenspace₂ F a 0 0) :
    x * y ∈ eigenspace₂ F a 0 0 := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have h3 := three_ne_zero_of_ringChar_ne_three hchar3
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  obtain ⟨hyl, hyr⟩ := mem_eigenspace₂_iff.mp hy
  rw [zero_smul] at hxl hxr hyl hyr
  have hskew : x * y - y * x ∈ eigenspace₂ F a 0 0 := by
    rw [← symmEigenspace_zero_eq_eigenspace₂ F ha hchar2,
      mem_symmEigenspace_iff, mul_zero, zero_smul]
    have hflex1 : (a * x) * y - a * (x * y) + ((y * x) * a - y * (x * a)) = 0 := by
      simpa only [associator_apply] using associator_add_swap_outer a x y
    have hflex2 : (a * y) * x - a * (y * x) + ((x * y) * a - x * (y * a)) = 0 := by
      simpa only [associator_apply] using associator_add_swap_outer a y x
    rw [hxl, hxr, zero_mul, mul_zero, zero_sub, sub_zero] at hflex1
    rw [hyl, hyr, zero_mul, mul_zero, zero_sub, sub_zero] at hflex2
    calc a * (x * y - y * x) + (x * y - y * x) * a
          = -( -a * (x * y) + (y * x) * a ) + (-a * (y * x) + (x * y) * a) := by
            rw [mul_sub, sub_mul, neg_mul, neg_mul]; abel
      _ = 0 := by
            have h1 : -a * (x * y) + (y * x) * a = 0 := by rw [neg_mul]; exact hflex1
            have h2' : -a * (y * x) + (x * y) * a = 0 := by rw [neg_mul]; exact hflex2
            rw [h1, h2', neg_zero, add_zero]
  set z := x * y + y * x
  have hz_comm : a * z = z * a := eigenspace₂_jordan_commute F hx hy
  have h4 := fourthPower_bivariate_idempotent F ha hchar2 hchar3 x y
  have hjx : a * x + x * a = 0 := by rw [hxl, hxr, add_zero]
  have hjy : a * y + y * a = 0 := by rw [hyl, hyr, add_zero]
  rw [hjx, hjy] at h4
  simp only [mul_zero, add_zero, hxr, hyr] at h4
  have hzeq : a * (a * z) - (2 : F) • (a * z) = 0 := by
    have hraw : a * (a * z) - a * z - z * a = 0 := by
      dsimp only [z]
      calc a * (a * (x * y + y * x)) - a * (x * y + y * x) - (x * y + y * x) * a
            = a * (a * (x * y + y * x)) - (a * (x * y + y * x) + (x * y + y * x) * a) := by abel
        _ = 0 := sub_eq_zero.mpr h4.symm
    calc a * (a * z) - (2 : F) • (a * z)
          = (a * (a * z) - a * z - z * a) - (a * z - z * a) := by module
      _ = 0 := by rw [hraw, hz_comm, sub_self, sub_zero]
  obtain ⟨z₁, hz₁, z₀, hz₀, zₕ, hzₕ, hz_decomp, haz, haaz⟩ :=
    albert_component_formula F ha hchar2 hchar3 hz_comm
  have hcomp : (-1 : F) • z₁ + (-3 / 4 : F) • zₕ = 0 := by
    have h4h : (-3 / 4 : F) = (4 : F)⁻¹ - 2 * (2 : F)⁻¹ := by
      have h4' : (4 : F) = 2 * 2 := by ring
      rw [h4']; field_simp [h2]; ring
    calc (-1 : F) • z₁ + (-3 / 4 : F) • zₕ
          = (z₁ + (4 : F)⁻¹ • zₕ) - (2 : F) • (z₁ + (2 : F)⁻¹ • zₕ) := by rw [h4h]; module
      _ = a * (a * z) - (2 : F) • (a * z) := by rw [← haaz, ← haz]
      _ = 0 := hzeq
  have hu := albert_decomp_unique F (x := (0 : A)) hchar2
    (Submodule.smul_mem _ (-1 : F) hz₁) (zero_mem _) (Submodule.smul_mem _ (-3 / 4 : F) hzₕ)
    (zero_mem _) (zero_mem _) (zero_mem _)
    (by calc (0 : A) = (-1 : F) • z₁ + (-3 / 4 : F) • zₕ := hcomp.symm
          _ = (-1 : F) • z₁ + 0 + (-3 / 4 : F) • zₕ := by abel) (by abel)
  have hz₁0 : z₁ = 0 := (smul_eq_zero.mp hu.1).resolve_left (by norm_num)
  have hzₕ0 : zₕ = 0 := by
    refine (smul_eq_zero.mp hu.2.2).resolve_left fun h0 ↦ ?_
    have hfac : (-3 / 4 : F) = -(3 * (2 * 2)⁻¹) := by ring
    rw [hfac, neg_eq_zero] at h0
    exact mul_ne_zero h3 (inv_ne_zero (mul_ne_zero h2 h2)) h0
  have hz_mem : z ∈ eigenspace₂ F a 0 0 := by
    rw [hz_decomp, hz₁0, hzₕ0, zero_add, add_zero]; exact hz₀
  have hxy : x * y = (2 : F)⁻¹ • (z + (x * y - y * x)) := by
    dsimp only [z]
    calc x * y = (2 : F)⁻¹ • ((2 : F) • (x * y)) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (2 : F)⁻¹ • ((x * y + y * x) + (x * y - y * x)) := by module
  rw [hxy]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hz_mem hskew)

private lemma sub_mul_mem_symmEigenspace_half [IsFlexible A] (hchar2 : ringChar F ≠ 2)
    {a x y : A} {lam : F}
    (hx : x ∈ eigenspace₂ F a lam lam) (hy : y ∈ symmEigenspace F a (1 / 2)) :
    x * y - y * x ∈ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  have hy_eq : a * y + y * a = y := by
    have h := mem_symmEigenspace_iff.mp hy; rwa [hhalf, one_smul] at h
  have hya : y * a = y - a * y := eq_sub_of_add_eq' hy_eq
  have hf1 : lam • (x * y) - a * (x * y) + ((y * x) * a - lam • (y * x)) = 0 := by
    have h := associator_add_swap_outer a x y
    simpa only [associator_apply, hxl, hxr, smul_mul_assoc, mul_smul_comm] using h
  have hf2 : (a * y) * x - a * (y * x) + ((x * y) * a - x * (y - a * y)) = 0 := by
    have h := associator_add_swap_outer a y x
    simpa only [associator_apply, hxl, hxr, hya] using h
  have hf3 : lam • (x * y) - x * (a * y) + ((y - a * y) * x - lam • (y * x)) = 0 := by
    have h := associator_add_swap_outer x a y
    simpa only [associator_apply, hxl, hxr, hya, smul_mul_assoc, mul_smul_comm] using h
  rw [mem_symmEigenspace_iff, hhalf, one_smul]
  calc a * (x * y - y * x) + (x * y - y * x) * a
        = (x * y - y * x) -
            (lam • (x * y) - a * (x * y) + ((y * x) * a - lam • (y * x))) +
            ((a * y) * x - a * (y * x) + ((x * y) * a - x * (y - a * y))) +
            (lam • (x * y) - x * (a * y) + ((y - a * y) * x - lam • (y * x))) := by
          rw [mul_sub, sub_mul, sub_mul, mul_sub]; abel
    _ = x * y - y * x := by rw [hf1, hf2, hf3, sub_zero, add_zero, add_zero]
private lemma mul_mem_eigenspace₂_sup_symmEigenspace_half_of_comm {C : Type*}
    [NonUnitalNonAssocCommRing C] [Module F C] [SMulCommClass F C C] [IsScalarTower F C C]
    [IsPowerAssociative C] {a x y : C} (ha : IsIdempotentElem a)
    (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {lam : F} (hlam : lam = 0 ∨ lam = 1)
    (hx : x ∈ eigenspace₂ F a lam lam) (hy : y ∈ symmEigenspace F a (1 / 2)) :
    x * y ∈ eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hhalf : (2 : F) * (1 / 2 : F) = 1 := mul_one_div_cancel h2
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  have hy_eq : a * y + y * a = y := by
    have h := mem_symmEigenspace_iff.mp hy; rwa [hhalf, one_smul] at h
  have hcomm : a * (x * y) = (x * y) * a := mul_comm a (x * y)
  have hyx : y * x = x * y := mul_comm y x
  have hy_sym : y * a + a * y = y := by rwa [add_comm]
  have h4 := fourthPower_bivariate_idempotent F ha hchar2 hchar3 x y
  obtain ⟨p₁, hp₁, p₀, hp₀, pₕ, hpₕ, hp_decomp, hap, haap⟩ :=
    albert_component_formula F ha hchar2 hchar3 hcomm
  rcases hlam with rfl | rfl
  · rw [sub_zero]; rw [zero_smul] at hxl hxr
    simp only [hyx, hy_eq, hxl, hxr, mul_zero, zero_mul, add_zero] at h4
    simp only [mul_add, add_mul, hcomm] at h4
    rw [← hcomm] at h4
    have hpeq : (2 : F) • (a * (a * (x * y))) - (3 : F) • (a * (x * y)) + x * y = 0 := by
      calc (2 : F) • (a * (a * (x * y))) - (3 : F) • (a * (x * y)) + x * y
            = (a * (a * (x * y)) + a * (a * (x * y)) + a * (x * y) + x * y) -
                (a * (x * y) + a * (x * y) + (a * (x * y) + a * (x * y))) := by module
        _ = 0 := sub_eq_zero.mpr h4.symm
    have hp₀_zero : p₀ = 0 := by
      have h4h : (2 : F) * (4 : F)⁻¹ - 3 * (2 : F)⁻¹ + 1 = 0 := by
        have h4' : (4 : F) = 2 * 2 := by ring
        rw [h4']; field_simp [h2]; ring
      calc p₀ = p₀ + ((2 : F) * (4 : F)⁻¹ - 3 * (2 : F)⁻¹ + 1) • pₕ := by
              rw [h4h, zero_smul, add_zero]
        _ = (2 : F) • (p₁ + (4 : F)⁻¹ • pₕ) - (3 : F) • (p₁ + (2 : F)⁻¹ • pₕ) +
              (p₁ + p₀ + pₕ) := by module
        _ = (2 : F) • (a * (a * (x * y))) - (3 : F) • (a * (x * y)) + x * y := by
              rw [← haap, ← hap, ← hp_decomp]
        _ = 0 := hpeq
    rw [hp_decomp, hp₀_zero, add_zero]; exact Submodule.add_mem_sup hp₁ hpₕ
  · rw [sub_self]; rw [one_smul] at hxl hxr
    simp only [hyx, hy_eq, hxl, hxr] at h4
    simp only [mul_add, add_mul, hcomm] at h4
    rw [hyx, hxl, ← hcomm, hyx] at h4
    have hpeq : (2 : F) • (a * (a * (x * y))) - a * (x * y) = 0 := by
      calc (2 : F) • (a * (a * (x * y))) - a * (x * y)
            = (a * (a * (x * y)) + a * (a * (x * y)) + a * (x * y) +
                (a * (x * y) + a * (x * y)) + x * y + (x * y + x * y + x * y)) -
              (a * (x * y) + a * (x * y) + (a * (x * y) + a * (x * y)) +
                (x * y + x * y) + (x * y + x * y)) := by module
        _ = 0 := sub_eq_zero.mpr h4.symm
    have hp₁_zero : p₁ = 0 := by
      have h4h : (2 : F) * (4 : F)⁻¹ - (2 : F)⁻¹ = 0 := by
        have h4' : (4 : F) = 2 * 2 := by ring
        rw [h4']; field_simp [h2]; ring
      calc p₁ = p₁ + ((2 : F) * (4 : F)⁻¹ - (2 : F)⁻¹) • pₕ := by
              rw [h4h, zero_smul, add_zero]
        _ = (2 : F) • (p₁ + (4 : F)⁻¹ • pₕ) - (p₁ + (2 : F)⁻¹ • pₕ) := by module
        _ = (2 : F) • (a * (a * (x * y))) - a * (x * y) := by rw [← haap, ← hap]
        _ = 0 := hpeq
    rw [hp_decomp, hp₁_zero, zero_add]; exact Submodule.add_mem_sup hp₀ hpₕ
private lemma jordan_mul_mem_eigenspace₂_sup_symmEigenspace_half [IsPowerAssociative A]
    {a x y : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {lam : F} (hlam : lam = 0 ∨ lam = 1)
    (hx : x ∈ eigenspace₂ F a lam lam) (hy : y ∈ symmEigenspace F a (1 / 2)) :
    (2 : F)⁻¹ • (x * y + y * x) ∈
      eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have instPA : IsPowerAssociative (JordanSymm F A) := jordanSymm_isPowerAssociative F A h2
  have haJ : IsIdempotentElem (⟨a⟩ : JordanSymm F A) := congrArg JordanSymm.mk <| by
    change (2 : F)⁻¹ • (a * a + a * a) = a
    rw [ha.eq, ← two_smul F a, smul_smul, inv_mul_cancel₀ h2, one_smul]
  obtain ⟨hxl, hxr⟩ := mem_eigenspace₂_iff.mp hx
  have hxJ : (⟨x⟩ : JordanSymm F A) ∈ eigenspace₂ F (⟨a⟩ : JordanSymm F A) lam lam := by
    have heq : (2 : F)⁻¹ • (a * x + x * a) = lam • x := by
      rw [hxl, hxr, ← two_smul F, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact mem_eigenspace₂_iff.mpr
      ⟨congrArg JordanSymm.mk heq, congrArg JordanSymm.mk (by rwa [add_comm (x * a)])⟩
  have hyJ : (⟨y⟩ : JordanSymm F A) ∈ symmEigenspace F (⟨a⟩ : JordanSymm F A) (1 / 2) :=
    (jordanSymm_symmEigenspace_iff h2 ⟨a⟩ ⟨y⟩ (1 / 2)).mpr hy
  have hmem := mul_mem_eigenspace₂_sup_symmEigenspace_half_of_comm F haJ hchar2 hchar3 hlam hxJ hyJ
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  have hv_mem : v.val ∈ symmEigenspace F a (1 / 2) :=
    (jordanSymm_symmEigenspace_iff h2 ⟨a⟩ v (1 / 2)).mp hv
  have hu_mem : u.val ∈ eigenspace₂ F a (1 - lam) (1 - lam) := by
    have hus := (jordanSymm_symmEigenspace_iff h2 ⟨a⟩ u (1 - lam)).mp
      (eigenspace₂_le_symmEigenspace (⟨a⟩ : JordanSymm F A) (1 - lam) hu)
    rcases hlam with rfl | rfl
    · rw [sub_zero] at hus ⊢; rwa [← symmEigenspace_one_eq_eigenspace₂ F ha hchar2]
    · rw [sub_self] at hus ⊢; rwa [← symmEigenspace_zero_eq_eigenspace₂ F ha hchar2]
  have hval_eq : (2 : F)⁻¹ • (x * y + y * x) = u.val + v.val := congrArg JordanSymm.val huv.symm
  rw [hval_eq]; exact Submodule.add_mem_sup hu_mem hv_mem

/-- **Albert's Fusion Theorem (iii)** (left product): if `A` is flexible and power-associative
with `char F ≠ 2, 3`, then for $\lambda \in \{0, 1\}$,
$A_{\lambda,\lambda}(a) \mathring{A}_{1/2}(a) \subseteq A_{1-\lambda,1-\lambda}(a) \sqcup
\mathring{A}_{1/2}(a)$. -/
theorem mul_mem_eigenspace₂_sup_symmEigenspace_half_left [IsFlexible A] [IsPowerAssociative A]
    {a x y : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {lam : F} (hlam : lam = 0 ∨ lam = 1)
    (hx : x ∈ eigenspace₂ F a lam lam) (hy : y ∈ symmEigenspace F a (1 / 2)) :
    x * y ∈ eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hplus := jordan_mul_mem_eigenspace₂_sup_symmEigenspace_half F ha hchar2 hchar3 hlam hx hy
  have hminus : (2 : F)⁻¹ • (x * y - y * x) ∈
      eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) :=
    Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (sub_mul_mem_symmEigenspace_half F hchar2 hx hy))
  have hdecomp : x * y = (2 : F)⁻¹ • (x * y + y * x) + (2 : F)⁻¹ • (x * y - y * x) := by
    calc x * y = (2 : F)⁻¹ • ((2 : F) • (x * y)) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (2 : F)⁻¹ • (x * y + y * x) + (2 : F)⁻¹ • (x * y - y * x) := by module
  rw [hdecomp]; exact Submodule.add_mem _ hplus hminus

/-- **Albert's Fusion Theorem (iii)** (right product): if `A` is flexible and power-associative
with `char F ≠ 2, 3`, then for $\lambda \in \{0, 1\}$,
$\mathring{A}_{1/2}(a) A_{\lambda,\lambda}(a) \subseteq A_{1-\lambda,1-\lambda}(a) \sqcup
\mathring{A}_{1/2}(a)$. -/
theorem mul_mem_eigenspace₂_sup_symmEigenspace_half_right [IsFlexible A] [IsPowerAssociative A]
    {a y x : A} (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3)
    {lam : F} (hlam : lam = 0 ∨ lam = 1)
    (hy : y ∈ symmEigenspace F a (1 / 2)) (hx : x ∈ eigenspace₂ F a lam lam) :
    y * x ∈ eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) := by
  have h2 := two_ne_zero_of_ringChar_ne_two hchar2
  have hplus := jordan_mul_mem_eigenspace₂_sup_symmEigenspace_half F ha hchar2 hchar3 hlam hx hy
  have hminus : (2 : F)⁻¹ • (x * y - y * x) ∈
      eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2) :=
    Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (sub_mul_mem_symmEigenspace_half F hchar2 hx hy))
  have hdecomp : y * x = (2 : F)⁻¹ • (x * y + y * x) - (2 : F)⁻¹ • (x * y - y * x) := by
    calc y * x = (2 : F)⁻¹ • ((2 : F) • (y * x)) := by
          rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (2 : F)⁻¹ • (x * y + y * x) - (2 : F)⁻¹ • (x * y - y * x) := by module
  rw [hdecomp]; exact Submodule.sub_mem _ hplus hminus

/-- **Albert's Fusion Theorem**: for an idempotent `a` in a flexible
power-associative algebra over a field of characteristic `≠ 2, 3`:
(i) $A = A_{1,1}(a) \oplus A_{0,0}(a) \oplus \mathring{A}_{1/2}(a)$;
(ii) $A_{0,0}(a)$ and $A_{1,1}(a)$ are closed under multiplication;
(iii) $A_{\lambda,\lambda}(a) \mathring{A}_{1/2}(a) \subseteq A_{1-\lambda,1-\lambda}(a) \sqcup
\mathring{A}_{1/2}(a)$ and $\mathring{A}_{1/2}(a) A_{\lambda,\lambda}(a) \subseteq
A_{1-\lambda,1-\lambda}(a) \sqcup \mathring{A}_{1/2}(a)$ for $\lambda \in \{0, 1\}$;
(iv) $a \mathring{A}_{1/2}(a) \subseteq \mathring{A}_{1/2}(a)$ and
$\mathring{A}_{1/2}(a) a \subseteq \mathring{A}_{1/2}(a)$. -/
theorem albert_fusion_theorem [IsFlexible A] [IsPowerAssociative A] {a : A}
    (ha : IsIdempotentElem a) (hchar2 : ringChar F ≠ 2) (hchar3 : ringChar F ≠ 3) :
    DirectSum.IsInternal (albertDecompSubmodules F a) ∧
    ((∀ ⦃x y : A⦄, x ∈ eigenspace₂ F a 0 0 → y ∈ eigenspace₂ F a 0 0 →
        x * y ∈ eigenspace₂ F a 0 0) ∧
      (∀ ⦃x y : A⦄, x ∈ eigenspace₂ F a 1 1 → y ∈ eigenspace₂ F a 1 1 →
        x * y ∈ eigenspace₂ F a 1 1)) ∧
    (∀ lam : F, lam = 0 ∨ lam = 1 →
      (∀ ⦃x y : A⦄, x ∈ eigenspace₂ F a lam lam → y ∈ symmEigenspace F a (1 / 2) →
        x * y ∈ eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2)) ∧
      (∀ ⦃y x : A⦄, y ∈ symmEigenspace F a (1 / 2) → x ∈ eigenspace₂ F a lam lam →
        y * x ∈ eigenspace₂ F a (1 - lam) (1 - lam) ⊔ symmEigenspace F a (1 / 2))) ∧
    ((∀ x ∈ symmEigenspace F a (1 / 2), a * x ∈ symmEigenspace F a (1 / 2)) ∧
      (∀ x ∈ symmEigenspace F a (1 / 2), x * a ∈ symmEigenspace F a (1 / 2))) :=
  ⟨albertDecompSubmodules_directSum_isInternal F ha hchar2 hchar3,
    ⟨fun _ _ hx hy ↦ mul_mem_eigenspace₂_zero_zero F ha hchar2 hchar3 hx hy,
      fun _ _ hx hy ↦ mul_mem_eigenspace₂_one_one F ha hchar2 hchar3 hx hy⟩,
    fun _ hlam ↦
      ⟨fun _ _ hx hy ↦
        mul_mem_eigenspace₂_sup_symmEigenspace_half_left F ha hchar2 hchar3 hlam hx hy,
      fun _ _ hy hx ↦
        mul_mem_eigenspace₂_sup_symmEigenspace_half_right F ha hchar2 hchar3 hlam hy hx⟩,
    ⟨fun _ hx ↦ mul_mem_symmEigenspace_half_left F hchar2 hx,
      fun _ hx ↦ mul_mem_symmEigenspace_half_right F hchar2 hx⟩⟩
end AlbertFusionTheorem
end Papers.arxiv_2109_00941
end
