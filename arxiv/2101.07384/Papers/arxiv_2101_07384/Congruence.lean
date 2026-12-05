module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On a polynomial congruence
for Eulerian polynomials", arXiv:2101.07384 (v1), https://arxiv.org/abs/2101.07384. Original
paper copyright (c) 2021 Ira M. Gessel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import Papers.arxiv_2101_07384.EulerianGenerating
public import Papers.arxiv_2101_07384.ExponentialQuotient

/-!
# Yoshinaga's Polynomial Congruence for Eulerian Polynomials

This module completes the generating-function proof of Yoshinaga's polynomial congruence for
Eulerian polynomials from Ira M. Gessel, *On a polynomial congruence for Eulerian polynomials*
(`arXiv:2101.07384v1`):
$$
  A_n(t^m) \equiv \left(\frac{1 + t + \cdots + t^{m - 1}}{m}\right)^{n + 1} A_n(t)
    \pmod{(t - 1)^{n + 1}}.
$$

First, over any field $K$, we define the Eulerian rational difference function (Equation (3))
$$
  m^{n + 1} \frac{A_n(X^m)}{(1 - X^m)^{n + 1}} - \frac{A_n(X)}{(1 - X)^{n + 1}} \in K(X),
$$
express it over the common denominator $(1 - X)^{n + 1} (1 + X + \cdots + X^{m - 1})^{n + 1}$ for
$m \ge 1$, and establish Gessel's exact equivalence: whenever $(m : K) \ne 0$, divisibility of
$A_n(X^m) - \bigl(m^{-1}(1 + X + \cdots + X^{m - 1})\bigr)^{n + 1} A_n(X)$ by $(X - 1)^{n + 1}$ is
equivalent to $X - 1$ not dividing the monic reduced denominator of the rational difference.

Second, over any characteristic-zero field $K$ and $m \ge 1$, we combine the exponential generating
function extractions from `Papers.«arxiv-2101.07384».EulerianGenerating` with the exponential
difference quotient analysis from `Papers.«arxiv-2101.07384».ExponentialQuotient` to show that the
monic reduced denominator of `Papers.«arxiv-2101.07384».eulerianRationalDiff K n m` divides
$(1 + X + \cdots + X^{m - 1})^{n + 1}$ and is therefore not divisible by $X - 1$.

Finally, we deduce Yoshinaga's congruence (Equation (1)) both in divisibility (inverse and
exact division forms) and `SModEq` forms over any characteristic-zero field, pull the
cleared-denominator congruence back to $\mathbb{Z}[X]$ via monicity of $(X - 1)^{n + 1}$ to extend
it to arbitrary commutative rings $R$ (including the unit-$m$ division form over any commutative
ring), and prove sharpness of the modulus exponent $n + 1$ at $(n, m) = (3, 2)$ over $\mathbb{Q}$.

## Main declarations

* `Papers.«arxiv-2101.07384».eulerianRationalDiff`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_def`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_one_right`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_div_one_sub_X_pow_mul_geomSum_pow`:
  the Eulerian rational difference function in $K(X)$ and its common-denominator representation for
  $m \ge 1$.
* `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_of_charZero`:
  equivalence between Yoshinaga's polynomial congruence modulo $(X - 1)^{n + 1}$ and
  non-divisibility of the reduced denominator of
  `Papers.«arxiv-2101.07384».eulerianRationalDiff` by $X - 1$.
* `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_factorial_mul_coeff`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_sum_expDiffQuotient`,
  `Papers.«arxiv-2101.07384».denom_eulerianRationalDiff_dvd_geomSum_pow`,
  `Papers.«arxiv-2101.07384».not_X_sub_one_dvd_denom_eulerianRationalDiff`:
  generating-function coefficient extraction, decomposition into
  `Papers.«arxiv-2101.07384».expDiffQuotient` summands, reduced-denominator divisibility into
  $(1 + X + \cdots + X^{m - 1})^{n + 1}$, and non-divisibility by $X - 1$.
* `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_div`,
  `Papers.«arxiv-2101.07384».eulerianPoly_comp_X_pow_smodEq`:
  Yoshinaga's congruence over any characteristic-zero field $K$ for $m \ge 1$.
* `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub`,
  `Papers.«arxiv-2101.07384».mul_eulerianPoly_comp_X_pow_smodEq`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub_of_isUnit`,
  `Papers.«arxiv-2101.07384».eulerianPoly_comp_X_pow_smodEq_of_isUnit`:
  cleared-denominator and unit-$m$ forms of Yoshinaga's congruence over arbitrary commutative rings.
* `Papers.«arxiv-2101.07384».eulerianPoly_three_comp_X_sq_sub`,
  `Papers.«arxiv-2101.07384».not_X_sub_one_pow_five_dvd_eulerianPoly_three_comp_X_sq_sub`:
  explicit factorization and exponent-sharpness witness at $(n, m) = (3, 2)$ over $\mathbb{Q}$.

## Source correspondence

* `Eulerian_congruence.tex`, Equation (1) (lines 44–48,
  `arXiv:2101.07384v1`):
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_div`,
  `Papers.«arxiv-2101.07384».eulerianPoly_comp_X_pow_smodEq`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub`,
  `Papers.«arxiv-2101.07384».mul_eulerianPoly_comp_X_pow_smodEq`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub_of_isUnit`,
  `Papers.«arxiv-2101.07384».eulerianPoly_comp_X_pow_smodEq_of_isUnit`,
  `Papers.«arxiv-2101.07384».eulerianPoly_three_comp_X_sq_sub`, and
  `Papers.«arxiv-2101.07384».not_X_sub_one_pow_five_dvd_eulerianPoly_three_comp_X_sq_sub`.
* `Eulerian_congruence.tex`, Equation (3) and surrounding
  equivalence and generating-function argument (lines 57–68, `arXiv:2101.07384v1`):
  `Papers.«arxiv-2101.07384».eulerianRationalDiff`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_div_one_sub_X_pow_mul_geomSum_pow`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom`,
  `Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_of_charZero`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_factorial_mul_coeff`,
  `Papers.«arxiv-2101.07384».eulerianRationalDiff_eq_sum_expDiffQuotient`,
  `Papers.«arxiv-2101.07384».denom_eulerianRationalDiff_dvd_geomSum_pow`, and
  `Papers.«arxiv-2101.07384».not_X_sub_one_dvd_denom_eulerianRationalDiff`.
-/

public section

namespace Papers.arxiv_2101_07384

open scoped Polynomial PowerSeries RatFunc

/-! ### Eulerian rational difference function and denominator equivalence -/

private lemma eval_one_geomSum_X (R : Type*) [CommSemiring R] (m : ℕ) :
    Polynomial.eval 1 (∑ i ∈ Finset.range m, (Polynomial.X : R[X]) ^ i) = (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.eval_add, ih]
    simp

private lemma geomSum_X_ne_zero_of_one_le (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) ≠ 0 := by
  intro h
  have hmul : (1 - (Polynomial.X : K[X]) ^ m) = 0 := by
    rw [← mul_neg_geom_sum (Polynomial.X : K[X]) m, h, mul_zero]
  have heval := congrArg (Polynomial.eval 0) hmul
  have hm0 : m ≠ 0 := by omega
  simp [zero_pow hm0] at heval

private lemma one_sub_poly_X_ne_zero (K : Type*) [Field K] :
    (1 - Polynomial.X : K[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

private lemma isCoprime_X_sub_one_of_eval_one_ne_zero {K : Type*} [Field K] {q : K[X]}
    (hq : q.eval 1 ≠ 0) : IsCoprime (Polynomial.X - 1 : K[X]) q := by
  let c : K := q.eval 1
  have hc : c ≠ 0 := hq
  have hdvd : (Polynomial.X - 1 : K[X]) ∣ q - Polynomial.C c := by
    have hsub : (Polynomial.X - 1 : K[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [hsub, Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot, c]
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨-Polynomial.C c⁻¹ * r, Polynomial.C c⁻¹, ?_⟩
  have hq_eq : q = Polynomial.C c + (Polynomial.X - 1) * r := eq_add_of_sub_eq' hr
  calc
    -Polynomial.C c⁻¹ * r * (Polynomial.X - 1) + Polynomial.C c⁻¹ * q
      = Polynomial.C c⁻¹ * Polynomial.C c := by
        rw [hq_eq]
        ring
    _ = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

private lemma X_sub_one_pow_dvd_iff_one_sub_X_pow_dvd {R : Type*} [CommRing R] (k : ℕ)
    (p : R[X]) :
    (Polynomial.X - 1 : R[X]) ^ k ∣ p ↔ (1 - Polynomial.X : R[X]) ^ k ∣ p := by
  have hneg : (1 - Polynomial.X : R[X]) = -(Polynomial.X - 1) := by ring
  constructor
  · intro h
    rw [hneg, neg_pow]
    exact (IsUnit.neg isUnit_one).pow k |>.mul_left_dvd.mpr h
  · intro h
    rw [hneg, neg_pow] at h
    exact (IsUnit.neg isUnit_one).pow k |>.mul_left_dvd.mp h

private lemma denom_sum_dvd {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0) {ι : Type*}
    (s : Finset ι) (f : ι → K⟮X⟯) (hf : ∀ i ∈ s, (f i).denom ∣ q) :
    (∑ i ∈ s, f i).denom ∣ q := by
  rw [RatFunc.denom_dvd hq]
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨p₁, hp₁⟩ := (RatFunc.denom_dvd hq).mp (hf a (Finset.mem_insert_self a s))
    obtain ⟨p₂, hp₂⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    exact ⟨p₁ + p₂, by rw [hp₁, hp₂, ← add_div, ← map_add]⟩

/-- The Eulerian rational difference function
$$
  m^{n + 1} \frac{A_n(X^m)}{(1 - X^m)^{n + 1}} - \frac{A_n(X)}{(1 - X)^{n + 1}} \in K(X)
$$
over a field $K$. -/
noncomputable def eulerianRationalDiff (K : Type*) [Field K] (n m : ℕ) : K⟮X⟯ :=
  (m : K⟮X⟯) ^ (n + 1) *
      (algebraMap K[X] K⟮X⟯ ((eulerianPoly K n).comp (Polynomial.X ^ m)) /
        (1 - RatFunc.X ^ m) ^ (n + 1)) -
    algebraMap K[X] K⟮X⟯ (eulerianPoly K n) / (1 - RatFunc.X) ^ (n + 1)

/-- Definitional unfolding of `Papers.«arxiv-2101.07384».eulerianRationalDiff`. -/
theorem eulerianRationalDiff_def (K : Type*) [Field K] (n m : ℕ) :
    eulerianRationalDiff K n m =
      (m : K⟮X⟯) ^ (n + 1) *
          (algebraMap K[X] K⟮X⟯ ((eulerianPoly K n).comp (Polynomial.X ^ m)) /
            (1 - RatFunc.X ^ m) ^ (n + 1)) -
        algebraMap K[X] K⟮X⟯ (eulerianPoly K n) / (1 - RatFunc.X) ^ (n + 1) := by
  rfl

@[simp, grind =]
theorem eulerianRationalDiff_one_right (K : Type*) [Field K] (n : ℕ) :
    eulerianRationalDiff K n 1 = 0 := by
  simp [eulerianRationalDiff_def]

/-- Over any field $K$ and for every $m \ge 1$,
`Papers.«arxiv-2101.07384».eulerianRationalDiff K n m` admits a common denominator representation
with numerator $m^{n + 1} A_n(X^m) - (1 + X + \cdots + X^{m - 1})^{n + 1} A_n(X)$ and
denominator $(1 - X)^{n + 1} (1 + X + \cdots + X^{m - 1})^{n + 1}$. -/
theorem eulerianRationalDiff_eq_div_one_sub_X_pow_mul_geomSum_pow
    (K : Type*) [Field K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    eulerianRationalDiff K n m =
      algebraMap K[X] K⟮X⟯
          (Polynomial.C ((m : K) ^ (n + 1)) *
              (eulerianPoly K n).comp (Polynomial.X ^ m) -
            (∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1) *
              eulerianPoly K n) /
        algebraMap K[X] K⟮X⟯
          ((1 - Polynomial.X) ^ (n + 1) *
            (∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1)) := by
  set S : K[X] := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  have hS_ne : algebraMap K[X] K⟮X⟯ (S ^ (n + 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero (n + 1) (geomSum_X_ne_zero_of_one_le K hm))
  have h1X : (1 - RatFunc.X : K⟮X⟯) ^ (n + 1) =
      algebraMap K[X] K⟮X⟯ ((1 - Polynomial.X) ^ (n + 1)) := by
    simp
  have h1Xm : (1 - RatFunc.X ^ m : K⟮X⟯) ^ (n + 1) =
      algebraMap K[X] K⟮X⟯ ((1 - Polynomial.X) ^ (n + 1) * S ^ (n + 1)) := by
    have hgeom : (1 - Polynomial.X : K[X]) * S = 1 - Polynomial.X ^ m :=
      mul_neg_geom_sum (Polynomial.X : K[X]) m
    rw [← mul_pow, hgeom]
    simp
  have hm_cast : ((m : K⟮X⟯) ^ (n + 1)) =
      algebraMap K[X] K⟮X⟯ (Polynomial.C ((m : K) ^ (n + 1))) := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_pow, map_natCast]
  rw [eulerianRationalDiff_def, hm_cast, h1Xm, h1X, ← mul_div_assoc, ← map_mul, map_sub,
    sub_div, map_mul]
  congr 1
  rw [map_mul, map_mul, mul_comm (algebraMap K[X] K⟮X⟯ (S ^ (n + 1))),
    mul_div_mul_right _ _ hS_ne]

/-- Over any field $K$ in which $(m : K) \ne 0$, Yoshinaga's divisibility
$$
  (X - 1)^{n + 1} \mid
    A_n(X^m) - \left(m^{-1}(1 + X + \cdots + X^{m - 1})\right)^{n + 1} A_n(X)
$$
is equivalent to $X - 1$ not dividing the monic reduced denominator of
`Papers.«arxiv-2101.07384».eulerianRationalDiff K n m`. -/
theorem X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom
    (K : Type*) [Field K] (n : ℕ) {m : ℕ} (hm : (m : K) ≠ 0) :
    (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣
        (eulerianPoly K n).comp (Polynomial.X ^ m) -
          (Polynomial.C (m : K)⁻¹ * ∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1) *
            eulerianPoly K n ↔
      ¬ (Polynomial.X - 1 : K[X]) ∣ (eulerianRationalDiff K n m).denom := by
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd Nat.cast_zero hm
    · omega
  set S : K[X] := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  set P₀ : K[X] :=
    (eulerianPoly K n).comp (Polynomial.X ^ m) -
      (Polynomial.C (m : K)⁻¹ * S) ^ (n + 1) * eulerianPoly K n
  set P : K[X] :=
    Polynomial.C ((m : K) ^ (n + 1)) *
        (eulerianPoly K n).comp (Polynomial.X ^ m) -
      S ^ (n + 1) * eulerianPoly K n
  have hP_eq : P = Polynomial.C ((m : K) ^ (n + 1)) * P₀ := by
    have hcancel :
        Polynomial.C ((m : K) ^ (n + 1)) * Polynomial.C (m : K)⁻¹ ^ (n + 1) = 1 := by
      rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← mul_pow, mul_inv_cancel₀ hm, one_pow,
        Polynomial.C_1]
    calc
      P = Polynomial.C ((m : K) ^ (n + 1)) *
            (eulerianPoly K n).comp (Polynomial.X ^ m) -
          (Polynomial.C ((m : K) ^ (n + 1)) * Polynomial.C (m : K)⁻¹ ^ (n + 1)) *
            (S ^ (n + 1) * eulerianPoly K n) := by
          rw [hcancel, one_mul]
      _ = Polynomial.C ((m : K) ^ (n + 1)) * P₀ := by
          simp only [P₀, mul_pow]
          ring
  have hunit : IsUnit (Polynomial.C ((m : K) ^ (n + 1))) :=
    (pow_ne_zero (n + 1) hm).isUnit.map Polynomial.C
  have hdvd_P₀_iff :
      (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣ P₀ ↔
        (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣ P := by
    rw [hP_eq]
    exact ⟨fun h ↦ dvd_mul_of_dvd_right h _,
      fun h ↦ (hunit.dvd_mul_left).mp h⟩
  rw [hdvd_P₀_iff]
  have h1X_ne : (1 - Polynomial.X : K[X]) ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (one_sub_poly_X_ne_zero K)
  have hS_ne : S ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (geomSum_X_ne_zero_of_one_le K hm_pos)
  have hdiff :
      eulerianRationalDiff K n m =
        algebraMap K[X] K⟮X⟯ P /
          algebraMap K[X] K⟮X⟯ ((1 - Polynomial.X) ^ (n + 1) * S ^ (n + 1)) :=
    eulerianRationalDiff_eq_div_one_sub_X_pow_mul_geomSum_pow K n hm_pos
  constructor
  · intro hP hdvd_denom
    obtain ⟨Q, hQ⟩ := (X_sub_one_pow_dvd_iff_one_sub_X_pow_dvd (n + 1) P).mp hP
    have h1X_alg_ne : algebraMap K[X] K⟮X⟯ ((1 - Polynomial.X) ^ (n + 1)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero h1X_ne
    have hsimp :
        eulerianRationalDiff K n m =
          algebraMap K[X] K⟮X⟯ Q / algebraMap K[X] K⟮X⟯ (S ^ (n + 1)) := by
      rw [hdiff, hQ, map_mul, map_mul, mul_div_mul_left _ _ h1X_alg_ne]
    have hdenom_dvd : (eulerianRationalDiff K n m).denom ∣ S ^ (n + 1) := by
      rw [hsimp]
      exact RatFunc.denom_div_dvd Q (S ^ (n + 1))
    obtain ⟨R, hR⟩ := dvd_trans hdvd_denom hdenom_dvd
    have heval := congrArg (Polynomial.eval 1) hR
    rw [Polynomial.eval_pow, eval_one_geomSum_X, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul] at heval
    exact pow_ne_zero (n + 1) hm heval
  · intro hndvd
    have heval_denom : (eulerianRationalDiff K n m).denom.eval 1 ≠ 0 := by
      intro hroot
      apply hndvd
      have hsub : (Polynomial.X - 1 : K[X]) = Polynomial.X - Polynomial.C 1 := by simp
      rw [hsub, Polynomial.dvd_iff_isRoot]
      exact hroot
    have hcop :
        IsCoprime ((Polynomial.X - 1 : K[X]) ^ (n + 1))
          (eulerianRationalDiff K n m).denom :=
      (isCoprime_X_sub_one_of_eval_one_ne_zero heval_denom).pow_left
    have hcross :
        (eulerianRationalDiff K n m).num * ((1 - Polynomial.X) ^ (n + 1) * S ^ (n + 1)) =
          P * (eulerianRationalDiff K n m).denom :=
      (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero h1X_ne hS_ne)).mpr hdiff
    have hdvd_prod :
        (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣ P * (eulerianRationalDiff K n m).denom := by
      rw [← hcross]
      have hdvd_1X :
          (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣ (1 - Polynomial.X : K[X]) ^ (n + 1) :=
        (X_sub_one_pow_dvd_iff_one_sub_X_pow_dvd (n + 1) _).mpr dvd_rfl
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_1X _) _
    exact hcop.dvd_of_dvd_mul_right hdvd_prod

/-- Characteristic-zero specialization of
`Papers.«arxiv-2101.07384».X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom`: over any
characteristic-zero field $K$ and for every $m \ge 1$, Yoshinaga's divisibility holds if and
only if $X - 1$ does not divide `(Papers.«arxiv-2101.07384».eulerianRationalDiff K n m).denom`.
-/
theorem X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_of_charZero
    (K : Type*) [Field K] [CharZero K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣
        (eulerianPoly K n).comp (Polynomial.X ^ m) -
          (Polynomial.C (m : K)⁻¹ * ∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1) *
            eulerianPoly K n ↔
      ¬ (Polynomial.X - 1 : K[X]) ∣ (eulerianRationalDiff K n m).denom :=
  X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom K n
    (Nat.cast_ne_zero.mpr (by omega))

/-! ### Generating-function extraction of `Papers.«arxiv-2101.07384».eulerianRationalDiff` -/

/-- Over any characteristic-zero field $K$ and for every $m \ge 1$,
`Papers.«arxiv-2101.07384».eulerianRationalDiff K n m` is the coefficient of $y^n / n!$ in the
power-series difference
$m (1 - X^m e^{m y})^{-1} - (1 - X e^y)^{-1} \in K(X)\llbracket y \rrbracket$. -/
theorem eulerianRationalDiff_eq_factorial_mul_coeff
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    eulerianRationalDiff K n m =
      (n.factorial : K⟮X⟯) *
        PowerSeries.coeff n
          (PowerSeries.C (m : K⟮X⟯) *
              (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
                PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ -
            (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹) := by
  rw [map_sub, mul_sub, PowerSeries.coeff_C_mul,
    ← mul_assoc, mul_comm (n.factorial : K⟮X⟯) (m : K⟮X⟯), mul_assoc,
    factorial_mul_coeff_inv_one_sub_X_pow_mul_rescale_exp K hm n,
    factorial_mul_coeff_inv_one_sub_X_mul_exp K n,
    ← mul_assoc, ← pow_succ', eulerianRationalDiff_def]

/-- Over any characteristic-zero field $K$ and for every $m \ge 1$,
`Papers.«arxiv-2101.07384».eulerianRationalDiff K n m` decomposes as the sum over $0 \le j < m$
of the $y^n / n!$ coefficients of `Papers.«arxiv-2101.07384».expDiffQuotient K m j`. -/
theorem eulerianRationalDiff_eq_sum_expDiffQuotient
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    eulerianRationalDiff K n m =
      ∑ j ∈ Finset.range m,
        (n.factorial : K⟮X⟯) * PowerSeries.coeff n (expDiffQuotient K m j) := by
  rw [eulerianRationalDiff_eq_factorial_mul_coeff K hm n,
    C_mul_inv_sub_inv_eq_sum_expDiffQuotient K hm, map_sum, Finset.mul_sum]

/-- Over any characteristic-zero field $K$ and for every $m \ge 1$, the monic reduced denominator of
`Papers.«arxiv-2101.07384».eulerianRationalDiff K n m` divides
$(1 + X + \cdots + X^{m - 1})^{n + 1}$ in $K[X]$. -/
theorem denom_eulerianRationalDiff_dvd_geomSum_pow
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (eulerianRationalDiff K n m).denom ∣
      (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) ^ (n + 1) := by
  rw [eulerianRationalDiff_eq_sum_expDiffQuotient K hm n]
  exact denom_sum_dvd (pow_ne_zero (n + 1) (geomSum_X_ne_zero_of_one_le K hm)) (Finset.range m) _
    fun j _ ↦ denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow K hm j n

/-- Over any characteristic-zero field $K$ and for every $m \ge 1$, $X - 1$ does not divide the
monic reduced denominator of `Papers.«arxiv-2101.07384».eulerianRationalDiff K n m`. -/
theorem not_X_sub_one_dvd_denom_eulerianRationalDiff
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ¬ (Polynomial.X - 1 : K[X]) ∣ (eulerianRationalDiff K n m).denom := by
  intro hdvd
  obtain ⟨q, hq⟩ := dvd_trans hdvd (denom_eulerianRationalDiff_dvd_geomSum_pow K hm n)
  have heval := congrArg (Polynomial.eval 1) hq
  rw [Polynomial.eval_pow, eval_one_geomSum_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, pow_eq_zero_iff',
    Nat.cast_eq_zero] at heval
  exact absurd heval.1 (by omega)

/-! ### Yoshinaga's congruence for Eulerian polynomials -/

section

open Polynomial

/-- **Yoshinaga's polynomial congruence for Eulerian polynomials** (divisibility form): over any
characteristic-zero field $K$ and for all $n \in \mathbb{N}$ and $m \ge 1$,
$$
  (X - 1)^{n + 1} \mid
    A_n(X^m) - \left(\frac{1 + X + \cdots + X^{m - 1}}{m}\right)^{n + 1} A_n(X).
$$ -/
theorem X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub
    (K : Type*) [Field K] [CharZero K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (X - 1 : K[X]) ^ (n + 1) ∣
      (eulerianPoly K n).comp (X ^ m) -
        (C (m : K)⁻¹ * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly K n :=
  (X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_of_charZero K n hm).mpr
    (not_X_sub_one_dvd_denom_eulerianRationalDiff K hm n)

/-- **Yoshinaga's polynomial congruence for Eulerian polynomials** (exact division form matching
Equation (1)): over any characteristic-zero field $K$ and for all $n \in \mathbb{N}$ and
$m \ge 1$,
$$
  (X - 1)^{n + 1} \mid
    A_n(X^m) - \left(\frac{1 + X + \cdots + X^{m - 1}}{m}\right)^{n + 1} A_n(X).
$$ -/
theorem X_sub_one_pow_dvd_eulerianPoly_comp_sub_div
    (K : Type*) [Field K] [CharZero K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X - 1 : K[X]) ^ (n + 1) ∣
      (eulerianPoly K n).comp (Polynomial.X ^ m) -
        ((∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) / Polynomial.C (m : K)) ^ (n + 1) *
          eulerianPoly K n := by
  rw [Polynomial.div_C, mul_comm _ (Polynomial.C (m : K)⁻¹)]
  exact X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub K n hm

/-- **Yoshinaga's polynomial congruence for Eulerian polynomials** (`SModEq` form): over any
characteristic-zero field $K$ and for all $n \in \mathbb{N}$ and $m \ge 1$,
$$
  A_n(X^m) \equiv \left(\frac{1 + X + \cdots + X^{m - 1}}{m}\right)^{n + 1} A_n(X)
    \pmod{(X - 1)^{n + 1}}.
$$ -/
theorem eulerianPoly_comp_X_pow_smodEq
    (K : Type*) [Field K] [CharZero K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (eulerianPoly K n).comp (X ^ m) ≡
      (C (m : K)⁻¹ * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly K n
      [SMOD Ideal.span {(X - 1 : K[X]) ^ (n + 1)}] := by
  rw [SModEq.sub_mem, Ideal.mem_span_singleton]
  exact X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub K n hm

private lemma map_intCast_clearedEulerianDiff (S : Type*) [CommRing S] (n m : ℕ) :
    (C ((m : ℤ) ^ (n + 1)) * (eulerianPoly ℤ n).comp (X ^ m) -
        (∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i) ^ (n + 1) * eulerianPoly ℤ n).map
      (Int.castRingHom S) =
      C ((m : S) ^ (n + 1)) * (eulerianPoly S n).comp (X ^ m) -
        (∑ i ∈ Finset.range m, (X : S[X]) ^ i) ^ (n + 1) * eulerianPoly S n := by
  simp only [C_pow, C_eq_natCast, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_natCast, Polynomial.map_comp, Polynomial.map_X, Polynomial.map_sum,
    map_eulerianPoly]

private lemma map_intCast_X_sub_one_pow (S : Type*) [CommRing S] (n : ℕ) :
    ((X - 1 : ℤ[X]) ^ (n + 1)).map (Int.castRingHom S) = (X - 1 : S[X]) ^ (n + 1) := by
  simp

/-- Cleared-denominator form of Yoshinaga's divisibility over an arbitrary commutative ring $R$:
for all $n \in \mathbb{N}$ and $m \ge 1$,
$$
  (X - 1)^{n + 1} \mid
    m^{n + 1} A_n(X^m) - (1 + X + \cdots + X^{m - 1})^{n + 1} A_n(X).
$$ -/
theorem X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub
    (R : Type*) [CommRing R] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (X - 1 : R[X]) ^ (n + 1) ∣
      C ((m : R) ^ (n + 1)) * (eulerianPoly R n).comp (X ^ m) -
        (∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly R n := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd_rat :
      (X - 1 : ℚ[X]) ^ (n + 1) ∣
        C ((m : ℚ) ^ (n + 1)) * (eulerianPoly ℚ n).comp (X ^ m) -
          (∑ i ∈ Finset.range m, (X : ℚ[X]) ^ i) ^ (n + 1) * eulerianPoly ℚ n := by
    have hmul :=
      dvd_mul_of_dvd_right (X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub ℚ n hm)
        (C ((m : ℚ) ^ (n + 1)))
    have hcancel :
        C ((m : ℚ) ^ (n + 1)) * (C (m : ℚ)⁻¹ * ∑ i ∈ Finset.range m, (X : ℚ[X]) ^ i) ^ (n + 1) =
          (∑ i ∈ Finset.range m, (X : ℚ[X]) ^ i) ^ (n + 1) := by
      rw [mul_pow, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hm_ne, one_pow,
        C_1, one_mul]
    rwa [mul_sub, ← mul_assoc, hcancel] at hmul
  have hmonic : ((X - 1 : ℤ[X]) ^ (n + 1)).Monic := by
    have hsub : (X - 1 : ℤ[X]) = X - C 1 := by simp
    rw [hsub]
    exact (monic_X_sub_C (1 : ℤ)).pow (n + 1)
  have hdvd_int :
      (X - 1 : ℤ[X]) ^ (n + 1) ∣
        C ((m : ℤ) ^ (n + 1)) * (eulerianPoly ℤ n).comp (X ^ m) -
          (∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i) ^ (n + 1) * eulerianPoly ℤ n := by
    rw [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hmonic,
      map_intCast_X_sub_one_pow ℚ n, map_intCast_clearedEulerianDiff ℚ n m]
    exact hdvd_rat
  have hdvd_R := Polynomial.map_dvd (Int.castRingHom R) hdvd_int
  rwa [map_intCast_X_sub_one_pow R n, map_intCast_clearedEulerianDiff R n m] at hdvd_R

/-- Cleared-denominator `SModEq` form of Yoshinaga's polynomial congruence over an arbitrary
commutative ring $R$: for all $n \in \mathbb{N}$ and $m \ge 1$,
$$
  m^{n + 1} A_n(X^m) \equiv (1 + X + \cdots + X^{m - 1})^{n + 1} A_n(X)
    \pmod{(X - 1)^{n + 1}}.
$$ -/
theorem mul_eulerianPoly_comp_X_pow_smodEq
    (R : Type*) [CommRing R] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    C ((m : R) ^ (n + 1)) * (eulerianPoly R n).comp (X ^ m) ≡
      (∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly R n
      [SMOD Ideal.span {(X - 1 : R[X]) ^ (n + 1)}] := by
  rw [SModEq.sub_mem, Ideal.mem_span_singleton]
  exact X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub R n hm

/-- Unit-$m$ divisibility form of Yoshinaga's congruence over an arbitrary commutative ring $R$:
whenever $(m : R)$ is a unit in $R$,
$$
  (X - 1)^{n + 1} \mid
    A_n(X^m) - \left(m^{-1}(1 + X + \cdots + X^{m - 1})\right)^{n + 1} A_n(X).
$$ -/
theorem X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub_of_isUnit
    (R : Type*) [CommRing R] (n : ℕ) {m : ℕ} (hm : IsUnit (m : R)) :
    (X - 1 : R[X]) ^ (n + 1) ∣
      (eulerianPoly R n).comp (X ^ m) -
        (C (↑(hm.unit⁻¹) : R) * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly R n := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have hzero :
        (eulerianPoly R n).comp (X ^ m) -
          (C (↑(hm.unit⁻¹) : R) * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly R n =
          0 := Subsingleton.elim _ _
    rw [hzero]
    exact dvd_zero _
  · have hm_pos : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero] at hm
        exact absurd hm not_isUnit_zero
      · omega
    have hmul :=
      dvd_mul_of_dvd_right (X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub R n hm_pos)
        (C ((↑(hm.unit⁻¹) : R) ^ (n + 1)))
    have hinv : (↑(hm.unit⁻¹) : R) * (m : R) = 1 := by
      calc
        (↑(hm.unit⁻¹) : R) * (m : R)
          = (↑(hm.unit⁻¹) : R) * (↑hm.unit : R) := by rw [hm.unit_spec]
        _ = ↑(hm.unit⁻¹ * hm.unit) := (Units.val_mul _ _).symm
        _ = 1 := by rw [inv_mul_cancel, Units.val_one]
    have hcancel :
        C ((↑(hm.unit⁻¹) : R) ^ (n + 1)) * C ((m : R) ^ (n + 1)) = 1 := by
      rw [← C_mul, ← mul_pow, hinv, one_pow, C_1]
    have hrhs :
        C ((↑(hm.unit⁻¹) : R) ^ (n + 1)) *
            ((∑ i ∈ Finset.range m, (X : R[X]) ^ i) ^ (n + 1) * eulerianPoly R n) =
          (C (↑(hm.unit⁻¹) : R) * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) *
            eulerianPoly R n := by
      rw [mul_pow, ← C_pow, mul_assoc]
    rwa [mul_sub, ← mul_assoc, hcancel, one_mul, hrhs] at hmul

/-- Unit-$m$ `SModEq` form of Yoshinaga's congruence over an arbitrary commutative ring $R$:
whenever $(m : R)$ is a unit in $R$,
$$
  A_n(X^m) \equiv \left(m^{-1}(1 + X + \cdots + X^{m - 1})\right)^{n + 1} A_n(X)
    \pmod{(X - 1)^{n + 1}}.
$$ -/
theorem eulerianPoly_comp_X_pow_smodEq_of_isUnit
    (R : Type*) [CommRing R] (n : ℕ) {m : ℕ} (hm : IsUnit (m : R)) :
    (eulerianPoly R n).comp (X ^ m) ≡
      (C (↑(hm.unit⁻¹) : R) * ∑ i ∈ Finset.range m, X ^ i) ^ (n + 1) * eulerianPoly R n
      [SMOD Ideal.span {(X - 1 : R[X]) ^ (n + 1)}] := by
  rw [SModEq.sub_mem, Ideal.mem_span_singleton]
  exact X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub_of_isUnit R n hm

/-! ### Explicit evaluation and exponent sharpness at `(n, m) = (3, 2)` -/

/-- Explicit evaluation of the Yoshinaga congruence difference on $A_3(X) = X^3 + 4 X^2 + X$ at
$m = 2$ over $\mathbb{Q}$:
$$
  A_3(X^2) - \left(\frac{1 + X}{2}\right)^4 A_3(X)
    = (X - 1)^4 \left(\frac{1}{8} + \frac{1}{4}(X - 1) + \frac{1}{16}(X - 1)^2 -
        \frac{1}{16}(X - 1)^3\right).
$$ -/
theorem eulerianPoly_three_comp_X_sq_sub :
    (eulerianPoly ℚ 3).comp (X ^ 2) -
        (C (2 : ℚ)⁻¹ * ∑ i ∈ Finset.range 2, X ^ i) ^ 4 * eulerianPoly ℚ 3 =
      (X - 1 : ℚ[X]) ^ 4 *
        (C (1 / 8 : ℚ) + C (1 / 4 : ℚ) * (X - 1) + C (1 / 16 : ℚ) * (X - 1) ^ 2 -
          C (1 / 16 : ℚ) * (X - 1) ^ 3) := by
  have h16_ne : (C (16 : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  refine mul_left_cancel₀ h16_ne ?_
  rw [eulerianPoly_three]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]
  have h16_inv : (C (16 : ℚ) : ℚ[X]) * C (2 : ℚ)⁻¹ ^ 4 = 1 := by
    rw [← C_pow, ← C_mul]
    norm_num
  have h16_lhs :
      (C (16 : ℚ) : ℚ[X]) * ((C (2 : ℚ)⁻¹ * (1 + X)) ^ 4 * (X ^ 3 + 4 * X ^ 2 + X)) =
        (1 + X) ^ 4 * (X ^ 3 + 4 * X ^ 2 + X) := by
    calc
      (C (16 : ℚ) : ℚ[X]) * ((C (2 : ℚ)⁻¹ * (1 + X)) ^ 4 * (X ^ 3 + 4 * X ^ 2 + X))
        = (C (16 : ℚ) * C (2 : ℚ)⁻¹ ^ 4) * ((1 + X) ^ 4 * (X ^ 3 + 4 * X ^ 2 + X)) := by
          rw [mul_pow]
          ring
      _ = (1 + X) ^ 4 * (X ^ 3 + 4 * X ^ 2 + X) := by rw [h16_inv, one_mul]
  have h16_rhs :
      (C (16 : ℚ) : ℚ[X]) *
          ((X - 1) ^ 4 *
            (C (1 / 8 : ℚ) + C (1 / 4 : ℚ) * (X - 1) + C (1 / 16 : ℚ) * (X - 1) ^ 2 -
              C (1 / 16 : ℚ) * (X - 1) ^ 3)) =
        (X - 1) ^ 4 * (2 + 4 * (X - 1) + (X - 1) ^ 2 - (X - 1) ^ 3) := by
    have h8 : (C (16 : ℚ) : ℚ[X]) * C (1 / 8 : ℚ) = 2 := by
      rw [← C_mul, show (16 : ℚ) * (1 / 8) = 2 by norm_num, map_ofNat]
    have h4 : (C (16 : ℚ) : ℚ[X]) * C (1 / 4 : ℚ) = 4 := by
      rw [← C_mul, show (16 : ℚ) * (1 / 4) = 4 by norm_num, map_ofNat]
    have h1 : (C (16 : ℚ) : ℚ[X]) * C (1 / 16 : ℚ) = 1 := by
      rw [← C_mul, show (16 : ℚ) * (1 / 16) = 1 by norm_num, C_1]
    calc
      (C (16 : ℚ) : ℚ[X]) *
          ((X - 1) ^ 4 *
            (C (1 / 8 : ℚ) + C (1 / 4 : ℚ) * (X - 1) + C (1 / 16 : ℚ) * (X - 1) ^ 2 -
              C (1 / 16 : ℚ) * (X - 1) ^ 3))
        = (X - 1) ^ 4 *
            ((C (16 : ℚ) * C (1 / 8 : ℚ)) + (C (16 : ℚ) * C (1 / 4 : ℚ)) * (X - 1) +
              (C (16 : ℚ) * C (1 / 16 : ℚ)) * (X - 1) ^ 2 -
              (C (16 : ℚ) * C (1 / 16 : ℚ)) * (X - 1) ^ 3) := by ring
      _ = (X - 1) ^ 4 * (2 + 4 * (X - 1) + (X - 1) ^ 2 - (X - 1) ^ 3) := by
        rw [h8, h4, h1, one_mul, one_mul]
  rw [mul_sub, h16_lhs, h16_rhs, map_ofNat]
  ring

/-- Sharpness of the modulus exponent $n + 1$ in Yoshinaga's congruence: at $(n, m) = (3, 2)$ over
$\mathbb{Q}$, $(X - 1)^4$ divides $A_3(X^2) - \bigl(\frac{1 + X}{2}\bigr)^4 A_3(X)$, whereas
$(X - 1)^5$ does not. -/
theorem not_X_sub_one_pow_five_dvd_eulerianPoly_three_comp_X_sq_sub :
    ¬ (X - 1 : ℚ[X]) ^ 5 ∣
      (eulerianPoly ℚ 3).comp (X ^ 2) -
        (C (2 : ℚ)⁻¹ * ∑ i ∈ Finset.range 2, X ^ i) ^ 4 * eulerianPoly ℚ 3 := by
  rw [eulerianPoly_three_comp_X_sq_sub]
  rintro ⟨R, hR⟩
  have hX1_ne : (X - 1 : ℚ[X]) ^ 4 ≠ 0 := by
    refine pow_ne_zero 4 fun h ↦ ?_
    have h0 := congrArg (eval 0) h
    norm_num at h0
  have hpow5 : (X - 1 : ℚ[X]) ^ 5 * R = (X - 1) ^ 4 * ((X - 1) * R) := by ring
  rw [hpow5] at hR
  have hquot := mul_left_cancel₀ hX1_ne hR
  have heval := congrArg (eval 1) hquot
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, sub_self] at heval
  norm_num at heval

end

end Papers.arxiv_2101_07384

end
