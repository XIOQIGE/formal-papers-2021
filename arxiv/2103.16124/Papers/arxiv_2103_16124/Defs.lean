module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Takao Komatsu,
   "Generalized hypergeometric Bernoulli numbers", arXiv:2103.16124,
   https://arxiv.org/abs/2103.16124, DOI: https://doi.org/10.1007/s13398-021-01042-2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HypergeometricBernoulli
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

/-!
# Formal Generating Series, Generalized Hypergeometric Bernoulli Numbers, and Power Sums

This module establishes the foundational algebraic definitions for Chakraborty and Komatsu,
*Generalized hypergeometric Bernoulli numbers* (`main.tex`,
`arXiv:2103.16124`):

1. **Formal exponential generating series and coefficients**: `hypergeomBernoulliSeries`,
   `hypergeomBernoulli` ($B_{N, n, \chi}$), and `hypergeomBernoulliPoly` ($B_{N, n, \chi}(X)$),
   together with scalar-extension preservation, truncated-exponential and formal-inverse
   identities, degree-zero evaluations, and the bridge to `Polynomial.bernoulliHypergeom`
   evaluated at $(x + a) / f$.
2. **Character power sums**: `powerSum` ($S_n$) and `powerSumPoly` ($S_n(X)$), with evaluation,
   ring-homomorphism functoriality, nonprincipal degree-zero vanishing, and modulus-one values.

## Main declarations

- `Papers.arxiv_2103_16124.invOfUnit_rescale_hypergeomExpTail`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliSeries`,
  `Papers.arxiv_2103_16124.rescale_hypergeomExpTail_mul_hypergeomBernoulliSeries`,
  `Papers.arxiv_2103_16124.exp_sub_sum_mul_hypergeomBernoulliSeries`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliSeries_eq_mul_rescale_hypergeomBernoulli`
- `Papers.arxiv_2103_16124.hypergeomBernoulli`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_zero_right`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_zero_right_of_ne_one`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom`
- `Papers.arxiv_2103_16124.powerSum`, `Papers.arxiv_2103_16124.powerSumPoly`,
  `Papers.arxiv_2103_16124.powerSum_zero_of_ne_one`,
  `Papers.arxiv_2103_16124.powerSumPoly_zero_of_ne_one`,
  `Papers.arxiv_2103_16124.powerSum_modOne`, `Papers.arxiv_2103_16124.powerSumPoly_modOne`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`):
  - Section 1, Eq. (1.2): `hypergeomBernoulliSeries`, `hypergeomBernoulli`
  - Section 3, Eq. (3.1): `hypergeomBernoulliPoly`, `eval_hypergeomBernoulliPoly`
  - Section 4, definitions of $S_n$ and $S_n(x)$ (`main.tex:360–362`):
    `powerSum`, `powerSumPoly`
  - Appendix, value of $B_{N, 0, \chi}$ (`main.tex:743`) and $B_{1, 0, \chi} = 0$ for
    $\chi \ne \mathbf{1}$ (`main.tex:767`):
    `hypergeomBernoulli_zero_right`, `hypergeomBernoulli_zero_right_of_ne_one`

## Formalization notes

None in this module (formal generating series hold for every modulus $f \ge 1$ and every
$N \in \mathbb{N}$; see `README.md#formalization-notes` for modulus-one remark discrepancies
in Sections 3–6).
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section Helpers

/-- Bijection rewriting a sum over `a ∈ Finset.Icc 1 f` as a sum over `ZMod f` using
representatives `1, …, f`. -/
theorem sum_Icc_eq_sum_zmod {f : ℕ} [NeZero f] {M : Type*} [AddCommMonoid M]
    (g : ℕ → ZMod f → M) :
    ∑ a ∈ Finset.Icc 1 f, g a (a : ZMod f) =
      ∑ a : ZMod f, g (if a = 0 then f else a.val) a := by
  refine Finset.sum_nbij' (fun a : ℕ ↦ (a : ZMod f))
    (fun b : ZMod f ↦ if b = 0 then f else b.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ ?_) (fun a ha ↦ ?_)
    (fun b _ ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_Icc]
    by_cases hb : b = 0
    · simp [hb, NeZero.one_le]
    · simp only [hb, ↓reduceIte]
      exact ⟨ZMod.val_pos.mpr hb, b.val_lt.le⟩
  · rw [Finset.mem_Icc] at ha
    rcases ha.2.eq_or_lt with rfl | haf
    · simp
    · have hne : (a : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt ha.1 haf
      simp [hne, ZMod.val_natCast_of_lt haf]
  · by_cases hb : b = 0 <;> simp [hb]
  · rw [Finset.mem_Icc] at ha
    rcases ha.2.eq_or_lt with rfl | haf
    · simp
    · have hne : (a : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt ha.1 haf
      simp [hne, ZMod.val_natCast_of_lt haf]

private lemma algebraMap_factorial_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]

private lemma algebraMap_inv_mul_factorial (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
  rw [mul_comm, algebraMap_factorial_mul_inv]

private lemma constantCoeff_rescale {R : Type*} [CommSemiring R] (r : R) (p : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale r p) = PowerSeries.constantCoeff p := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma rescale_C {R : Type*} [CommSemiring R] (r c : R) :
    PowerSeries.rescale r (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

private lemma constantCoeff_rescale_hypergeomExpTail (R : Type*) [CommRing R] [Algebra ℚ R]
    (f N : ℕ) :
    PowerSeries.constantCoeff
        (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) = 1 := by
  rw [constantCoeff_rescale, PowerSeries.constantCoeff_hypergeomExpTail]

private lemma powerSeries_map_invOfUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {p : PowerSeries R} (hp : PowerSeries.constantCoeff p = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit p 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ p) 1 := by
  have h1 : PowerSeries.map φ p * PowerSeries.map φ (PowerSeries.invOfUnit p 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit p 1 hp, map_one]
  have hcp : PowerSeries.constantCoeff (PowerSeries.map φ p) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hp, map_one]
  have hunit : IsUnit (PowerSeries.map φ p) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hcp]; exact isUnit_one)
  exact hunit.mul_left_cancel (h1.trans (PowerSeries.mul_invOfUnit _ 1 hcp).symm)

end Helpers

section RescaleInverse

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Inverting the rescaled exponential-tail series yields the rescaled hypergeometric Bernoulli
generating series. -/
theorem invOfUnit_rescale_hypergeomExpTail (f N : ℕ) :
    PowerSeries.invOfUnit
        (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) 1 =
      PowerSeries.rescale (f : R) (PowerSeries.hypergeomBernoulli R N) := by
  have hmul :
      PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N) *
          PowerSeries.rescale (f : R) (PowerSeries.hypergeomBernoulli R N) = 1 := by
    rw [← map_mul, PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli, map_one]
  have hcp :
      PowerSeries.constantCoeff
          (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) = 1 :=
    constantCoeff_rescale_hypergeomExpTail R f N
  have hunit :
      IsUnit (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hcp]; exact isUnit_one)
  exact hunit.mul_left_cancel
    ((PowerSeries.mul_invOfUnit _ 1 hcp).trans hmul.symm)

end RescaleInverse

section SeriesAndNumbers

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating power series of the generalized hypergeometric Bernoulli
polynomials attached to `χ` at `x`:
`f⁻¹ ^ N • ((∑ a ∈ Icc 1 f, χ a • exp((x + a) X)) * (F_N(f X))⁻¹)`. -/
@[nolint unusedArguments]
noncomputable def hypergeomBernoulliSeries [NeZero f] (χ : DirichletCharacter R f) (N : ℕ)
    (x : R) : PowerSeries R :=
  algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) •
    ((∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R)) *
      PowerSeries.invOfUnit
        (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) 1)

/-- Definitional formula for `hypergeomBernoulliSeries`. -/
theorem hypergeomBernoulliSeries_def [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) (x : R) :
    hypergeomBernoulliSeries χ N x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) •
        ((∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R)) *
          PowerSeries.invOfUnit
            (PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N)) 1) := by
  rfl

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomBernoulliSeries`. -/
@[simp, grind =]
theorem map_hypergeomBernoulliSeries [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N : ℕ) (x : R) :
    PowerSeries.map φ (hypergeomBernoulliSeries χ N x) =
      hypergeomBernoulliSeries (χ.ringHomComp φ) N (φ x) := by
  rw [hypergeomBernoulliSeries_def, hypergeomBernoulliSeries_def,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C,
    RingHom.map_rat_algebraMap, map_mul, map_sum]
  congr 1
  refine congr_arg₂ (· * ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C,
      MulChar.ringHomComp_apply, ← PowerSeries.rescale_map, PowerSeries.map_exp, map_add,
      map_natCast φ a]
  · rw [powerSeries_map_invOfUnit φ (constantCoeff_rescale_hypergeomExpTail R f N),
      ← PowerSeries.rescale_map, map_natCast φ f, PowerSeries.map_hypergeomExpTail]

/-- Multiplying `hypergeomBernoulliSeries χ N x` by the rescaled exponential-tail series
`F_N(f X)` clears the denominator. -/
theorem rescale_hypergeomExpTail_mul_hypergeomBernoulliSeries [NeZero f]
    (χ : DirichletCharacter R f) (N : ℕ) (x : R) :
    PowerSeries.rescale (f : R) (PowerSeries.hypergeomExpTail R N) *
        hypergeomBernoulliSeries χ N x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) •
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R) := by
  rw [hypergeomBernoulliSeries_def, mul_smul_comm, mul_left_comm,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rescale_hypergeomExpTail R f N), mul_one]

/-- Cleared-denominator truncated-exponential identity for `hypergeomBernoulliSeries`. -/
theorem exp_sub_sum_mul_hypergeomBernoulliSeries [NeZero f]
    (χ : DirichletCharacter R f) (N : ℕ) (x : R) :
    (PowerSeries.rescale (f : R) (PowerSeries.exp R) -
        ∑ k ∈ Finset.range N,
          PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
            PowerSeries.X ^ k) *
        hypergeomBernoulliSeries χ N x =
      (algebraMap ℚ R ((N.factorial : ℚ)⁻¹) • (PowerSeries.X : PowerSeries R) ^ N) *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R) := by
  have htail := congr_arg (PowerSeries.rescale (f : R))
    (PowerSeries.factorial_inv_smul_X_pow_mul_hypergeomExpTail R N)
  rw [map_mul, map_sub, map_sum, PowerSeries.smul_eq_C_mul, map_mul, rescale_C,
    map_pow, PowerSeries.rescale_X] at htail
  have hsum_eq :
      ∑ k ∈ Finset.range N,
          PowerSeries.rescale (f : R)
            (PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * PowerSeries.X ^ k) =
        ∑ k ∈ Finset.range N,
          PowerSeries.C (algebraMap ℚ R ((f : ℚ) ^ k / (k.factorial : ℚ))) *
            PowerSeries.X ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, rescale_C, map_pow, PowerSeries.rescale_X, mul_pow,
      ← map_pow PowerSeries.C, ← mul_assoc, ← map_mul PowerSeries.C,
      ← map_natCast (algebraMap ℚ R), ← map_pow (algebraMap ℚ R), ← map_mul (algebraMap ℚ R)]
    congr 2
    rw [div_eq_mul_inv, mul_comm]
  rw [hsum_eq] at htail
  rw [← htail, mul_assoc, rescale_hypergeomExpTail_mul_hypergeomBernoulliSeries,
    PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow PowerSeries.C,
    PowerSeries.smul_eq_C_mul]
  have hf :
      PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
          (PowerSeries.C ((f : R) ^ N) * (PowerSeries.X : PowerSeries R) ^ N) *
          PowerSeries.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N)) =
        PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
          (PowerSeries.X : PowerSeries R) ^ N := by
    have hf_inv : (f : R) ^ N * algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_pow, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne f)), one_pow, map_one]
    calc
      PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
            (PowerSeries.C ((f : R) ^ N) * (PowerSeries.X : PowerSeries R) ^ N) *
            PowerSeries.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N))
          = PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
              PowerSeries.C ((f : R) ^ N * algebraMap ℚ R ((f : ℚ)⁻¹ ^ N)) *
              (PowerSeries.X : PowerSeries R) ^ N := by
            rw [map_mul]; ring
      _ = PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
            (PowerSeries.X : PowerSeries R) ^ N := by
          rw [hf_inv, map_one, mul_one]
  set S : PowerSeries R :=
    ∑ a ∈ Finset.Icc 1 f,
      χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R)
  calc
    PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
          (PowerSeries.C ((f : R) ^ N) * (PowerSeries.X : PowerSeries R) ^ N) *
          (PowerSeries.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N)) * S)
        = (PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
              (PowerSeries.C ((f : R) ^ N) * (PowerSeries.X : PowerSeries R) ^ N) *
              PowerSeries.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N))) * S := by ring
    _ = PowerSeries.C (algebraMap ℚ R (N.factorial : ℚ)⁻¹) *
          (PowerSeries.X : PowerSeries R) ^ N * S := by rw [hf]

/-- Factorization of `hypergeomBernoulliSeries χ N x` via `PowerSeries.hypergeomBernoulli`. -/
theorem hypergeomBernoulliSeries_eq_mul_rescale_hypergeomBernoulli [NeZero f]
    (χ : DirichletCharacter R f) (N : ℕ) (x : R) :
    hypergeomBernoulliSeries χ N x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) •
        ((∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) • PowerSeries.rescale (x + (a : R)) (PowerSeries.exp R)) *
          PowerSeries.rescale (f : R) (PowerSeries.hypergeomBernoulli R N)) := by
  rw [hypergeomBernoulliSeries_def, invOfUnit_rescale_hypergeomExpTail]

/-- The generalized hypergeometric Bernoulli number $B_{N, n, \chi} \in R$ attached to `χ`. -/
noncomputable def hypergeomBernoulli [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (hypergeomBernoulliSeries χ N 0)

/-- Definitional formula for `hypergeomBernoulli`. -/
theorem hypergeomBernoulli_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      (n.factorial : R) * PowerSeries.coeff n (hypergeomBernoulliSeries χ N 0) := by
  rfl

/-- Extracting the `n`-th coefficient of `hypergeomBernoulliSeries χ N 0`. -/
theorem coeff_hypergeomBernoulliSeries_zero [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    PowerSeries.coeff n (hypergeomBernoulliSeries χ N 0) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * hypergeomBernoulli χ N n := by
  rw [hypergeomBernoulli_def, ← mul_assoc, algebraMap_inv_mul_factorial, one_mul]

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomBernoulli`. -/
@[simp, grind =]
theorem map_hypergeomBernoulli [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    φ (hypergeomBernoulli χ N n) = hypergeomBernoulli (χ.ringHomComp φ) N n := by
  rw [hypergeomBernoulli_def, hypergeomBernoulli_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_hypergeomBernoulliSeries, map_zero]

/-- Degree-zero evaluation: $B_{N, 0, \chi} = f^{-N} \sum_{a=1}^f \chi(a)$. -/
theorem hypergeomBernoulli_zero_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulli χ N 0 =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) := by
  rw [hypergeomBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, hypergeomBernoulliSeries_def,
    PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_mul, map_sum,
    PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_rescale, PowerSeries.constantCoeff_exp, mul_one]

/-- For a nontrivial character `χ ≠ 1` over an integral domain, $B_{N, 0, \chi} = 0$. -/
theorem hypergeomBernoulli_zero_right_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) (N : ℕ) :
    hypergeomBernoulli χ N 0 = 0 := by
  rw [hypergeomBernoulli_zero_right, sum_Icc_eq_sum_zmod (fun _ b ↦ χ b),
    MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- The generalized hypergeometric Bernoulli polynomial $B_{N, n, \chi}(X) \in R[X]$. -/
noncomputable def hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    Polynomial R :=
  Polynomial.C (n.factorial : R) *
    PowerSeries.coeff n
      (hypergeomBernoulliSeries (χ.ringHomComp Polynomial.C) N Polynomial.X)

/-- Definitional formula for `hypergeomBernoulliPoly`. -/
theorem hypergeomBernoulliPoly_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      Polynomial.C (n.factorial : R) *
        PowerSeries.coeff n
          (hypergeomBernoulliSeries (χ.ringHomComp Polynomial.C) N Polynomial.X) := by
  rfl

/-- Evaluating `hypergeomBernoulliPoly χ N n` at `x` recovers the scaled `n`-th coefficient of
`hypergeomBernoulliSeries χ N x`. -/
theorem eval_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      (n.factorial : R) * PowerSeries.coeff n (hypergeomBernoulliSeries χ N x) := by
  have hcomp :
      (χ.ringHomComp Polynomial.C).ringHomComp (Polynomial.evalRingHom x) = χ := by
    ext a
    simp
  rw [hypergeomBernoulliPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map, map_hypergeomBernoulliSeries,
    hcomp, Polynomial.coe_evalRingHom, Polynomial.eval_X]

/-- Extracting the `n`-th coefficient of `hypergeomBernoulliSeries χ N x`. -/
@[simp, grind =]
theorem coeff_hypergeomBernoulliSeries [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (hypergeomBernoulliSeries χ N x) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N n).eval x := by
  rw [eval_hypergeomBernoulliPoly, ← mul_assoc, algebraMap_inv_mul_factorial, one_mul]

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomBernoulliPoly`. -/
@[simp, grind =]
theorem map_hypergeomBernoulliPoly [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    (hypergeomBernoulliPoly χ N n).map φ = hypergeomBernoulliPoly (χ.ringHomComp φ) N n := by
  have hcomp :
      (χ.ringHomComp Polynomial.C).ringHomComp (Polynomial.mapRingHom φ) =
        (χ.ringHomComp φ).ringHomComp Polynomial.C := by
    ext a
    simp
  rw [hypergeomBernoulliPoly_def, hypergeomBernoulliPoly_def, Polynomial.map_mul,
    Polynomial.map_C, map_natCast, ← Polynomial.coe_mapRingHom, ← PowerSeries.coeff_map,
    map_hypergeomBernoulliSeries, hcomp, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Evaluating `hypergeomBernoulliPoly χ N n` at `0` recovers `hypergeomBernoulli χ N n`. -/
@[simp, grind =]
theorem eval_zero_hypergeomBernoulliPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    (hypergeomBernoulliPoly χ N n).eval 0 = hypergeomBernoulli χ N n := by
  rw [eval_hypergeomBernoulliPoly, hypergeomBernoulli_def]

/-- Degree-zero polynomial evaluation: `B_{N, 0, χ}(X)` is the constant polynomial
`C (f⁻¹ ^ N * ∑ a ∈ Icc 1 f, χ a)`. -/
theorem hypergeomBernoulliPoly_zero_right [NeZero f] (χ : DirichletCharacter R f) (N : ℕ) :
    hypergeomBernoulliPoly χ N 0 =
      Polynomial.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f)) := by
  have hzero := hypergeomBernoulli_zero_right (χ.ringHomComp Polynomial.C) N
  rw [hypergeomBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul] at hzero
  have heq :
      PowerSeries.coeff 0
          (hypergeomBernoulliSeries (χ.ringHomComp Polynomial.C) N Polynomial.X) =
        PowerSeries.coeff 0
          (hypergeomBernoulliSeries (χ.ringHomComp Polynomial.C) N 0) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hypergeomBernoulliSeries_def,
      hypergeomBernoulliSeries_def]
    simp only [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_sum,
      PowerSeries.constantCoeff_invOfUnit, constantCoeff_rescale, PowerSeries.constantCoeff_exp]
  rw [hypergeomBernoulliPoly_def, Nat.factorial_zero, Nat.cast_one, map_one, one_mul, heq,
    hzero, map_mul, map_sum, ← RingHom.map_rat_algebraMap Polynomial.C]
  congr 1

/-- Evaluation of `hypergeomBernoulliPoly χ N n` at `x` in terms of `Polynomial.bernoulliHypergeom`
evaluated at `f⁻¹ * (x + a)`. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) *
            Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
              (Polynomial.bernoulliHypergeom N n) := by
  have hseries :
      hypergeomBernoulliSeries χ N x =
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) •
          ∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) •
              PowerSeries.rescale (f : R)
                (PowerSeries.hypergeomBernoulliPoly N
                  (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))) := by
    rw [hypergeomBernoulliSeries_eq_mul_rescale_hypergeomBernoulli, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, mul_assoc]
    congr 1
    have hmul :
        (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R))) * (f : R) = x + (a : R) := by
      rw [mul_comm _ (f : R), ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne f)), map_one, one_mul]
    rw [PowerSeries.hypergeomBernoulliPoly_eq_mul_rescale_exp, map_mul, mul_comm,
      PowerSeries.rescale_rescale, hmul]
  rw [eval_hypergeomBernoulliPoly, hseries, PowerSeries.coeff_smul, smul_eq_mul, map_sum]
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_hypergeomBernoulliPoly, Algebra.smul_def]
  have hpow :
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * (f : R) ^ n =
        algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) := by
    have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    rw [← map_natCast (algebraMap ℚ R), ← map_pow, ← map_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hf0]
    congr 1
    omega
  calc
    (n.factorial : R) *
          (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
            ∑ a ∈ Finset.Icc 1 f,
              χ (a : ZMod f) *
                ((f : R) ^ n *
                  (algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
                    Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
                      (Polynomial.bernoulliHypergeom N n))))
        = (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * (f : R) ^ n) *
            ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            ∑ a ∈ Finset.Icc 1 f,
              χ (a : ZMod f) *
                Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
                  (Polynomial.bernoulliHypergeom N n) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    _ = _ := by rw [hpow, algebraMap_factorial_mul_inv, mul_one]

end SeriesAndNumbers

section PowerSums

variable {f : ℕ} {R : Type*} [CommRing R]

/-- Character power sum $S_n = \sum_{a=1}^f \chi(a) a^n$. -/
def powerSum (χ : DirichletCharacter R f) (n : ℕ) : R :=
  ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) * (a : R) ^ n

/-- Definitional formula for `powerSum`. -/
theorem powerSum_def (χ : DirichletCharacter R f) (n : ℕ) :
    powerSum χ n = ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) * (a : R) ^ n := by
  rfl

/-- Character polynomial power sum $S_n(X) = \sum_{a=1}^f \chi(a) (X + a)^n \in R[X]$. -/
noncomputable def powerSumPoly (χ : DirichletCharacter R f) (n : ℕ) : Polynomial R :=
  ∑ a ∈ Finset.Icc 1 f, Polynomial.C (χ (a : ZMod f)) * (Polynomial.X + Polynomial.C (a : R)) ^ n

/-- Definitional formula for `powerSumPoly`. -/
theorem powerSumPoly_def (χ : DirichletCharacter R f) (n : ℕ) :
    powerSumPoly χ n =
      ∑ a ∈ Finset.Icc 1 f,
        Polynomial.C (χ (a : ZMod f)) * (Polynomial.X + Polynomial.C (a : R)) ^ n := by
  rfl

/-- Evaluating `powerSumPoly χ n` at `x` gives `∑ a ∈ Icc 1 f, χ a * (x + a) ^ n`. -/
@[simp, grind =]
theorem eval_powerSumPoly (χ : DirichletCharacter R f) (n : ℕ) (x : R) :
    (powerSumPoly χ n).eval x =
      ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) * (x + (a : R)) ^ n := by
  rw [powerSumPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Evaluating `powerSumPoly χ n` at `0` recovers `powerSum χ n`. -/
@[grind =]
theorem eval_zero_powerSumPoly (χ : DirichletCharacter R f) (n : ℕ) :
    (powerSumPoly χ n).eval 0 = powerSum χ n := by
  simp [powerSum_def]

/-- Ring homomorphisms preserve `powerSum`. -/
@[simp, grind =]
theorem map_powerSum {S : Type*} [CommRing S] (χ : DirichletCharacter R f)
    (φ : R →+* S) (n : ℕ) :
    φ (powerSum χ n) = powerSum (χ.ringHomComp φ) n := by
  simp [powerSum_def]

/-- Ring homomorphisms preserve `powerSumPoly`. -/
@[simp, grind =]
theorem map_powerSumPoly {S : Type*} [CommRing S] (χ : DirichletCharacter R f)
    (φ : R →+* S) (n : ℕ) :
    (powerSumPoly χ n).map φ = powerSumPoly (χ.ringHomComp φ) n := by
  simp [powerSumPoly_def, Polynomial.map_sum]

/-- For a nontrivial character `χ ≠ 1` over an integral domain, $S_0 = 0$. -/
theorem powerSum_zero_of_ne_one [NeZero f] [IsDomain R] {χ : DirichletCharacter R f}
    (hχ : χ ≠ 1) : powerSum χ 0 = 0 := by
  rw [powerSum_def]
  simp_rw [pow_zero, mul_one]
  rw [sum_Icc_eq_sum_zmod (fun _ b ↦ χ b), MulChar.sum_eq_zero_of_ne_one hχ]

/-- For a nontrivial character `χ ≠ 1` over an integral domain, $S_0(X) = 0$. -/
theorem powerSumPoly_zero_of_ne_one [NeZero f] [IsDomain R] {χ : DirichletCharacter R f}
    (hχ : χ ≠ 1) : powerSumPoly χ 0 = 0 := by
  rw [powerSumPoly_def]
  simp_rw [pow_zero, mul_one]
  rw [← map_sum, sum_Icc_eq_sum_zmod (fun _ b ↦ χ b), MulChar.sum_eq_zero_of_ne_one hχ, map_zero]

end PowerSums

section PowerSumsModOne

variable {R : Type*} [CommRing R]

/-- At modulus `f = 1`, $S_n = 1$ for every $n \in \mathbb{N}$. -/
theorem powerSum_modOne (χ : DirichletCharacter R 1) (n : ℕ) :
    powerSum χ n = 1 := by
  have h1 : (1 : DirichletCharacter R 1) (0 : ZMod 1) = 1 := by
    rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
  simp [powerSum_def, χ.level_one, h1]

/-- At modulus `f = 1`, $S_n(X) = (X + 1)^n$ for every $n \in \mathbb{N}$. -/
theorem powerSumPoly_modOne (χ : DirichletCharacter R 1) (n : ℕ) :
    powerSumPoly χ n = (Polynomial.X + 1) ^ n := by
  have h1 : (1 : DirichletCharacter R 1) (0 : ZMod 1) = 1 := by
    rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
  simp [powerSumPoly_def, χ.level_one, h1]

end PowerSumsModOne

end Papers.arxiv_2103_16124
