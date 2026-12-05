module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.AlphaBetaDefs

/-!
# Twisted Divisor Sum Identities and Factored Dyadic Evaluations

This module formalizes the twisted divisor sum identities from Section 5 of Akbary and Aygin
(`arXiv:2107.00787`), including multiplicativity, prime-power evaluations, the counterexample and
sharp repair for Lemma 5.1 (`lemma3_2`), the character-flip identities of Lemma 5.2 (`chi-4`),
and factored `2`-adic evaluations of `αₙ` and `βₙ` used in Theorem 5.3, Lemma 5.4, and divisor
sum bounds.

## Main declarations

* `Papers.arxiv_2107_00787.sigmaTwisted_mul_of_coprime`,
  `Papers.arxiv_2107_00787.sigmaTwistedRat_mul_of_coprime`,
  `Papers.arxiv_2107_00787.sigmaTwisted_prime_pow`,
  `Papers.arxiv_2107_00787.sigmaTwistedRat_prime_pow`: multiplicativity and prime-power formulas.
* `Papers.arxiv_2107_00787.lemma3_2_counterexample`,
  `Papers.arxiv_2107_00787.sigmaTwisted_two_pow_sub`,
  `Papers.arxiv_2107_00787.sigmaTwistedRat_two_pow_sub`: counterexample to the printed Section 5
  lemma (`lemma3_2`) and its corrected two-power difference identity.
* `Papers.arxiv_2107_00787.sigmaTwisted_chiNeg4_*`,
  `Papers.arxiv_2107_00787.sigmaTwisted_chiNeg3_*`,
  `Papers.arxiv_2107_00787.sigmaTwistedRat_chiNeg4_*`,
  `Papers.arxiv_2107_00787.sigmaTwistedRat_chiNeg3_*`: character-flip identities (`chi-4`).
* `Papers.arxiv_2107_00787.eight_mul_add_ne_zero`,
  `Papers.arxiv_2107_00787.alpha_case1_factored`,
  `Papers.arxiv_2107_00787.beta_case1_factored`,
  `Papers.arxiv_2107_00787.alpha_case3_factored`,
  `Papers.arxiv_2107_00787.beta_case3_factored`: arithmetic nonzeroness and factored dyadic
  evaluations of `α` and `β`.

## Source correspondence

* Section 5 (`lemma3_2`, `chi-4`, and dyadic factorizations preceding `alp_rels_2` and `lem_b`).

## Formalization notes

* `lemma3_2` (`main.tex:1315`): the printed right-hand side includes a duplicated factor
  `(\psi(2) 2^k)^e` (disproved in `lemma3_2_counterexample` and repaired in
  `sigmaTwisted_two_pow_sub` and `sigmaTwistedRat_two_pow_sub`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_00787

/-! ### Multiplicativity, character evaluations, and prime-power formulas -/

private lemma sigmaTwisted_eq_twistedDivisorSum {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaTwisted k ε ψ n = DirichletCharacter.twistedDivisorSum k ε ψ n :=
  (sigmaTwisted_def k ε ψ n).trans (DirichletCharacter.twistedDivisorSum_apply k ε ψ n).symm

private lemma sigmaTwistedRat_eq_twistedDivisorSum {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (n : ℕ) :
    sigmaTwistedRat k ε ψ n = DirichletCharacter.twistedDivisorSum k ε ψ n :=
  (sigmaTwistedRat_def k ε ψ n).trans (DirichletCharacter.twistedDivisorSum_apply k ε ψ n).symm

/-- Pointwise evaluation of `chi1` on `ZMod 1`. -/
theorem chi1_apply (x : ZMod 1) : chi1 x = 1 := by
  rw [chi1_eq_one, MulChar.one_apply (isUnit_of_subsingleton x)]

/-- Pointwise evaluation of `chi1Rat` on `ZMod 1`. -/
theorem chi1Rat_apply (x : ZMod 1) : chi1Rat x = 1 := by
  rw [chi1Rat_eq_one, MulChar.one_apply (isUnit_of_subsingleton x)]

/-- Evaluation `χ₋₃(2) = -1` over `ℚ`. -/
@[simp]
theorem chiNeg3Rat_two : chiNeg3Rat 2 = -1 := by
  refine Rat.cast_injective (α := ℂ) ?_
  have h := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ 2) chiNeg3Rat_ringHomComp
  rw [MulChar.ringHomComp_apply, chiNeg3_two] at h
  simpa using h

/-- Evaluation `χ₋₄(3) = -1` over `ℚ`. -/
@[simp]
theorem chiNeg4Rat_three : chiNeg4Rat 3 = -1 := by
  refine Rat.cast_injective (α := ℂ) ?_
  have h := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ 3) chiNeg4Rat_ringHomComp
  rw [MulChar.ringHomComp_apply, chiNeg4_three] at h
  simpa using h

/-- Evaluation `χ₋₃(3) = 0` over `ℚ`. -/
@[simp]
theorem chiNeg3Rat_three : chiNeg3Rat 3 = 0 :=
  MulChar.map_nonunit _ (by decide)

/-- Evaluation `χ₋₄(2) = 0` over `ℚ`. -/
@[simp]
theorem chiNeg4Rat_two : chiNeg4Rat 2 = 0 :=
  MulChar.map_nonunit _ (by decide)

/-- Evaluation `χ₁₂(2) = 0` over `ℚ`. -/
@[simp]
theorem chi12Rat_two : chi12Rat 2 = 0 :=
  MulChar.map_nonunit _ (by decide)

/-- Evaluation `χ₁₂(3) = 0` over `ℚ`. -/
@[simp]
theorem chi12Rat_three : chi12Rat 3 = 0 :=
  MulChar.map_nonunit _ (by decide)

private lemma chiNeg4Rat_mul_chiNeg3Rat_apply (d : ℕ) :
    chiNeg4Rat d * chiNeg3Rat d = chi12Rat d := by
  by_cases hd : d.Coprime 12
  · have h12 : IsUnit (d : ZMod 12) := (ZMod.isUnit_iff_coprime d 12).mpr hd
    have h4 : (chiNeg4Rat.changeLevel (by decide : 4 ∣ 12)) (d : ZMod 12) =
        chiNeg4Rat (d : ZMod 4) := by
      rw [← h12.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      simp
    have h3 : (chiNeg3Rat.changeLevel (by decide : 3 ∣ 12)) (d : ZMod 12) =
        chiNeg3Rat (d : ZMod 3) := by
      rw [← h12.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      simp
    have hmul := congrArg (fun χ : DirichletCharacter ℚ 12 ↦ χ (d : ZMod 12))
      chiNeg4Rat_mul_chiNeg3Rat
    simpa only [MulChar.mul_apply, h4, h3] using hmul
  · have h12 : chi12Rat d = 0 :=
      MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
    have h23 : 2 ∣ d ∨ 3 ∣ d := by
      by_contra h
      push Not at h
      exact hd (((Nat.prime_two.coprime_iff_not_dvd.mpr h.1).symm.pow_right 2).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr h.2).symm)
    rcases h23 with h2 | h3
    · have h4 : chiNeg4Rat d = 0 := MulChar.map_nonunit _ (by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc ↦ absurd (hc.coprime_dvd_left h2) (by decide))
      rw [h4, zero_mul, h12]
    · have h3' : chiNeg3Rat d = 0 := MulChar.map_nonunit _ (by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc ↦ absurd (hc.coprime_dvd_left h3) (by decide))
      rw [h3', mul_zero, h12]

private lemma chiNeg4Rat_sq_of_not_dvd {d : ℕ} (hd : ¬ 2 ∣ d) :
    chiNeg4Rat d * chiNeg4Rat d = 1 := by
  have hu : IsUnit (d : ZMod 4) :=
    (ZMod.isUnit_iff_coprime d 4).mpr
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right 2)
  have hsq : (chiNeg4Rat ^ 2) (d : ZMod 4) = 1 := by
    rw [chiNeg4Rat_isQuadratic.sq_eq_one, MulChar.one_apply hu]
  rw [MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), sq] at hsq
  exact hsq

private lemma chiNeg3Rat_sq_of_not_dvd {d : ℕ} (hd : ¬ 3 ∣ d) :
    chiNeg3Rat d * chiNeg3Rat d = 1 := by
  have hu : IsUnit (d : ZMod 3) :=
    (ZMod.isUnit_iff_coprime d 3).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm
  have hsq : (chiNeg3Rat ^ 2) (d : ZMod 3) = 1 := by
    rw [chiNeg3Rat_isQuadratic.sq_eq_one, MulChar.one_apply hu]
  rw [MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), sq] at hsq
  exact hsq

private lemma chiNeg4Rat_div_of_not_dvd {n d : ℕ} (hn : ¬ 2 ∣ n) (hdn : d ∣ n) :
    chiNeg4Rat ((n / d : ℕ) : ZMod 4) = chiNeg4Rat n * chiNeg4Rat d := by
  have hd : ¬ 2 ∣ d := fun h ↦ hn (h.trans hdn)
  have hmul : chiNeg4Rat n = chiNeg4Rat ((n / d : ℕ) : ZMod 4) * chiNeg4Rat d := by
    conv_lhs => rw [← Nat.div_mul_cancel hdn, Nat.cast_mul, map_mul]
  calc
    chiNeg4Rat ((n / d : ℕ) : ZMod 4)
        = chiNeg4Rat ((n / d : ℕ) : ZMod 4) * (chiNeg4Rat d * chiNeg4Rat d) := by
          rw [chiNeg4Rat_sq_of_not_dvd hd, mul_one]
    _ = (chiNeg4Rat ((n / d : ℕ) : ZMod 4) * chiNeg4Rat d) * chiNeg4Rat d := by ring
    _ = chiNeg4Rat n * chiNeg4Rat d := by rw [← hmul]

private lemma chiNeg3Rat_div_of_not_dvd {n d : ℕ} (hn : ¬ 3 ∣ n) (hdn : d ∣ n) :
    chiNeg3Rat ((n / d : ℕ) : ZMod 3) = chiNeg3Rat n * chiNeg3Rat d := by
  have hd : ¬ 3 ∣ d := fun h ↦ hn (h.trans hdn)
  have hmul : chiNeg3Rat n = chiNeg3Rat ((n / d : ℕ) : ZMod 3) * chiNeg3Rat d := by
    conv_lhs => rw [← Nat.div_mul_cancel hdn, Nat.cast_mul, map_mul]
  calc
    chiNeg3Rat ((n / d : ℕ) : ZMod 3)
        = chiNeg3Rat ((n / d : ℕ) : ZMod 3) * (chiNeg3Rat d * chiNeg3Rat d) := by
          rw [chiNeg3Rat_sq_of_not_dvd hd, mul_one]
    _ = (chiNeg3Rat ((n / d : ℕ) : ZMod 3) * chiNeg3Rat d) * chiNeg3Rat d := by ring
    _ = chiNeg3Rat n * chiNeg3Rat d := by rw [← hmul]

/-- Multiplicativity of `sigmaTwisted` at coprime arguments. -/
theorem sigmaTwisted_mul_of_coprime {u v k m n : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (hmn : m.Coprime n) :
    sigmaTwisted k ε ψ (m * n) = sigmaTwisted k ε ψ m * sigmaTwisted k ε ψ n := by
  simp only [sigmaTwisted_eq_twistedDivisorSum]
  exact (DirichletCharacter.isMultiplicative_twistedDivisorSum k ε ψ).map_mul_of_coprime hmn

/-- Multiplicativity of `sigmaTwistedRat` at coprime arguments. -/
theorem sigmaTwistedRat_mul_of_coprime {u v k m n : ℕ}
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (hmn : m.Coprime n) :
    sigmaTwistedRat k ε ψ (m * n) = sigmaTwistedRat k ε ψ m * sigmaTwistedRat k ε ψ n := by
  simp only [sigmaTwistedRat_eq_twistedDivisorSum]
  exact (DirichletCharacter.isMultiplicative_twistedDivisorSum k ε ψ).map_mul_of_coprime hmn

/-- Prime-power evaluation of `sigmaTwisted`. -/
theorem sigmaTwisted_prime_pow {u v k r p : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (hp : p.Prime) :
    sigmaTwisted k ε ψ (p ^ r) =
      ∑ j ∈ Finset.range (r + 1), ε p ^ (r - j) * ψ p ^ j * (p : ℂ) ^ (j * k) := by
  rw [sigmaTwisted_eq_twistedDivisorSum]
  exact DirichletCharacter.twistedDivisorSum_apply_prime_pow k ε ψ r hp

/-- Prime-power evaluation of `sigmaTwistedRat`. -/
theorem sigmaTwistedRat_prime_pow {u v k r p : ℕ}
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (hp : p.Prime) :
    sigmaTwistedRat k ε ψ (p ^ r) =
      ∑ j ∈ Finset.range (r + 1), ε p ^ (r - j) * ψ p ^ j * (p : ℚ) ^ (j * k) := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum]
  exact DirichletCharacter.twistedDivisorSum_apply_prime_pow k ε ψ r hp

/-- Evaluation of `σ_k(χ₁, χ₁; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chi1_chi1_two_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chi1Rat (2 ^ e) =
      ∑ j ∈ Finset.range (e + 1), ((2 : ℚ) ^ k) ^ j := by
  rw [sigmaTwistedRat_prime_pow _ _ Nat.prime_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← pow_mul, mul_comm]

/-- Evaluation of `σ_k(χ₁, χ₋₃; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chi1_chiNeg3_two_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chiNeg3Rat (2 ^ e) =
      ∑ j ∈ Finset.range (e + 1), (-((2 : ℚ) ^ k)) ^ j := by
  rw [sigmaTwistedRat_prime_pow _ _ Nat.prime_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 0, chi1Rat_apply, one_pow, one_mul,
    Nat.cast_ofNat, chiNeg3Rat_two,
    ← neg_one_mul ((2 : ℚ) ^ k), mul_pow, mul_comm j k, pow_mul]
  ring

/-- Evaluation of `σ_k(χ₋₃, χ₁; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chiNeg3_chi1_two_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg3Rat chi1Rat (2 ^ e) =
      (-1 : ℚ) ^ e * ∑ j ∈ Finset.range (e + 1), (-((2 : ℚ) ^ k)) ^ j := by
  rw [sigmaTwistedRat_prime_pow _ _ Nat.prime_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 0, chi1Rat_apply, one_pow, mul_one,
    Nat.cast_ofNat, chiNeg3Rat_two, mul_comm j k, pow_mul]
  have hneg : (-1 : ℚ) ^ (e - j) = (-1 : ℚ) ^ e * (-1 : ℚ) ^ j := by
    have h := congrArg (fun m : ℕ ↦ (-1 : ℚ) ^ m) (Nat.sub_add_cancel hje)
    rw [pow_add] at h
    calc
      (-1 : ℚ) ^ (e - j) = (-1 : ℚ) ^ (e - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by
        rw [← mul_pow]; norm_num
      _ = ((-1 : ℚ) ^ (e - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by ring
      _ = (-1 : ℚ) ^ e * (-1 : ℚ) ^ j := by rw [h]
  rw [hneg, neg_pow ((2 : ℚ) ^ k) j]
  ring

/-- Evaluation of `σ_k(χ₁, χ₋₄; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chi1_chiNeg4_two_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chiNeg4Rat (2 ^ e) = 1 := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_right_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 4)]
  simp

/-- Evaluation of `σ_k(χ₋₄, χ₁; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chiNeg4_chi1_two_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg4Rat chi1Rat (2 ^ e) = (2 : ℚ) ^ (e * k) := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 4)]
  simp

/-- Evaluation of `σ_k(χ₁, χ₁₂; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chi1_chi12_two_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chi12Rat (2 ^ e) = 1 := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_right_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 12)]
  simp

/-- Evaluation of `σ_k(χ₁₂, χ₁; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chi12_chi1_two_pow (k e : ℕ) :
    sigmaTwistedRat k chi12Rat chi1Rat (2 ^ e) = (2 : ℚ) ^ (e * k) := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 12)]
  simp

/-- Evaluation of `σ_k(χ₋₃, χ₋₄; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chiNeg3_chiNeg4_two_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg3Rat chiNeg4Rat (2 ^ e) = (-1 : ℚ) ^ e := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_right_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 4)]
  simp

/-- Evaluation of `σ_k(χ₋₄, χ₋₃; 2^e)` over `ℚ`. -/
theorem sigmaTwistedRat_chiNeg4_chiNeg3_two_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg4Rat chiNeg3Rat (2 ^ e) = (-((2 : ℚ) ^ k)) ^ e := by
  rw [sigmaTwistedRat_eq_twistedDivisorSum,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level _ _ _ _
      Nat.prime_two (by decide : 2 ∣ 4)]
  rw [Nat.cast_ofNat, chiNeg3Rat_two, mul_comm e k, pow_mul, ← mul_pow]
  ring

/-! ### Lemma 5.1 (`lemma3_2`) counterexample and sharp repair -/

private lemma twistedDivisorSum_two_pow_sub {R : Type*} [CommRing R] {u v : ℕ}
    (k e r : ℕ) (ε : DirichletCharacter R u) (ψ : DirichletCharacter R v) (her : r ≤ e) :
    DirichletCharacter.twistedDivisorSum k ε ψ (2 ^ e) -
        ε 2 ^ r * DirichletCharacter.twistedDivisorSum k ε ψ (2 ^ (e - r)) =
      ∑ i ∈ Finset.range r, ε 2 ^ i * (ψ 2 * (2 : R) ^ k) ^ (e - i) := by
  rw [DirichletCharacter.twistedDivisorSum_apply_prime_pow k ε ψ e Nat.prime_two,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow k ε ψ (e - r) Nat.prime_two]
  simp only [Nat.cast_ofNat]
  have hflip (m : ℕ) :
      ∑ j ∈ Finset.range (m + 1), ε 2 ^ (m - j) * ψ 2 ^ j * (2 : R) ^ (j * k) =
        ∑ i ∈ Finset.range (m + 1), ε 2 ^ i * (ψ 2 * (2 : R) ^ k) ^ (m - i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ ε 2 ^ i * (ψ 2 * (2 : R) ^ k) ^ (m - i)) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - 1 - j = m - j := by omega
    have hsub2 : m - (m - j) = j := by omega
    rw [hsub, hsub2, mul_pow, mul_comm j k, pow_mul, mul_assoc]
  rw [hflip e, hflip (e - r), Finset.mul_sum]
  have hshift :
      ∑ x ∈ Finset.range (e - r + 1),
          ε 2 ^ r * (ε 2 ^ x * (ψ 2 * (2 : R) ^ k) ^ (e - r - x)) =
        ∑ i ∈ Finset.Ico r (e + 1), ε 2 ^ i * (ψ 2 * (2 : R) ^ k) ^ (e - i) := by
    refine Finset.sum_bij (fun x _ ↦ x + r) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x₁ _ x₂ _ h
      omega
    · intro i hi
      obtain ⟨hri, hie⟩ := Finset.mem_Ico.mp hi
      exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      rw [← mul_assoc, ← pow_add, add_comm r x, show e - r - x = e - (x + r) by omega]
  rw [hshift]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i ↦ ε 2 ^ i * (ψ 2 * (2 : R) ^ k) ^ (e - i)) (show r ≤ e + 1 by omega)
  rw [← hsplit, add_sub_cancel_right]

/-- Counterexample at `k = 1`, `e = 1`, `r = 1`, `ε = χ₁`, `ψ = χ₁` showing that multiplying the
two-power twisted divisor difference sum by `(ψ(2) 2^k)^e` is false (`2 ≠ 4`). -/
theorem lemma3_2_counterexample :
    sigmaTwisted 1 chi1 chi1 (2 ^ 1) -
        chi1 2 ^ 1 * sigmaTwisted 1 chi1 chi1 (2 ^ (1 - 1)) ≠
      ∑ i ∈ Finset.range 1,
        chi1 2 ^ i * (chi1 2 * (2 : ℂ) ^ 1) ^ (1 - i) *
          (chi1 2 * (2 : ℂ) ^ 1) ^ 1 := by
  rw [sigmaTwisted_prime_pow _ _ Nat.prime_two, Nat.sub_self, pow_zero, sigmaTwisted_one]
  norm_num [Finset.sum_range_succ, Subsingleton.elim ((2 : ℕ) : ZMod 1) 0]

/-- Exact two-power difference identity for complex twisted divisor sums when `r ≤ e`. -/
theorem sigmaTwisted_two_pow_sub {u v k e r : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (her : r ≤ e) :
    sigmaTwisted k ε ψ (2 ^ e) -
        ε 2 ^ r * sigmaTwisted k ε ψ (2 ^ (e - r)) =
      ∑ i ∈ Finset.range r, ε 2 ^ i * (ψ 2 * (2 : ℂ) ^ k) ^ (e - i) := by
  simp only [sigmaTwisted_eq_twistedDivisorSum]
  exact twistedDivisorSum_two_pow_sub k e r ε ψ her

/-- Exact two-power difference identity for rational twisted divisor sums when `r ≤ e`. -/
theorem sigmaTwistedRat_two_pow_sub {u v k e r : ℕ}
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (her : r ≤ e) :
    sigmaTwistedRat k ε ψ (2 ^ e) -
        ε 2 ^ r * sigmaTwistedRat k ε ψ (2 ^ (e - r)) =
      ∑ i ∈ Finset.range r, ε 2 ^ i * (ψ 2 * (2 : ℚ) ^ k) ^ (e - i) := by
  simp only [sigmaTwistedRat_eq_twistedDivisorSum]
  exact twistedDivisorSum_two_pow_sub k e r ε ψ her

/-! ### Lemma 5.2 (`chi-4`): character-flip identities -/

/-- Character-flip identity `σ_k(χ₋₄, χ₁; n) = χ₋₄(n) σ_k(χ₁, χ₋₄; n)` over `ℚ` for odd `n`. -/
theorem sigmaTwistedRat_chiNeg4_chi1 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwistedRat k chiNeg4Rat chi1Rat n =
      chiNeg4Rat n * sigmaTwistedRat k chi1Rat chiNeg4Rat n := by
  rw [sigmaTwistedRat_def, sigmaTwistedRat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [Subsingleton.elim ((n / d : ℕ) : ZMod 1) 0, Subsingleton.elim (d : ZMod 1) 0,
    chi1Rat_apply, chiNeg4Rat_div_of_not_dvd hn hdn]
  ring

/-- Character-flip identity `σ_k(χ₋₄, χ₋₃; n) = χ₋₄(n) σ_k(χ₁, χ₁₂; n)` over `ℚ` for odd `n`. -/
theorem sigmaTwistedRat_chiNeg4_chiNeg3 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwistedRat k chiNeg4Rat chiNeg3Rat n =
      chiNeg4Rat n * sigmaTwistedRat k chi1Rat chi12Rat n := by
  rw [sigmaTwistedRat_def, sigmaTwistedRat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [Subsingleton.elim ((n / d : ℕ) : ZMod 1) 0, chi1Rat_apply,
    chiNeg4Rat_div_of_not_dvd hn hdn, ← chiNeg4Rat_mul_chiNeg3Rat_apply d]
  ring

/-- Character-flip identity `σ_k(χ₁₂, χ₁; n) = χ₋₄(n) σ_k(χ₋₃, χ₋₄; n)` over `ℚ` for odd `n`. -/
theorem sigmaTwistedRat_chi12_chi1 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwistedRat k chi12Rat chi1Rat n =
      chiNeg4Rat n * sigmaTwistedRat k chiNeg3Rat chiNeg4Rat n := by
  rw [sigmaTwistedRat_def, sigmaTwistedRat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [Subsingleton.elim (d : ZMod 1) 0, chi1Rat_apply,
    ← chiNeg4Rat_mul_chiNeg3Rat_apply (n / d), chiNeg4Rat_div_of_not_dvd hn hdn]
  ring

/-- Character-flip identity `σ_k(χ₋₃, χ₁; n) = χ₋₃(n) σ_k(χ₁, χ₋₃; n)` over `ℚ` when `¬ 3 ∣ n`. -/
theorem sigmaTwistedRat_chiNeg3_chi1 {k n : ℕ} (hn : ¬ 3 ∣ n) :
    sigmaTwistedRat k chiNeg3Rat chi1Rat n =
      chiNeg3Rat n * sigmaTwistedRat k chi1Rat chiNeg3Rat n := by
  rw [sigmaTwistedRat_def, sigmaTwistedRat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [Subsingleton.elim ((n / d : ℕ) : ZMod 1) 0, Subsingleton.elim (d : ZMod 1) 0,
    chi1Rat_apply, chiNeg3Rat_div_of_not_dvd hn hdn]
  ring

/-- Character-flip identity `σ_k(χ₋₃, χ₋₄; n) = χ₋₃(n) σ_k(χ₁, χ₁₂; n)` over `ℚ` when `¬ 3 ∣ n`. -/
theorem sigmaTwistedRat_chiNeg3_chiNeg4 {k n : ℕ} (hn : ¬ 3 ∣ n) :
    sigmaTwistedRat k chiNeg3Rat chiNeg4Rat n =
      chiNeg3Rat n * sigmaTwistedRat k chi1Rat chi12Rat n := by
  rw [sigmaTwistedRat_def, sigmaTwistedRat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [Subsingleton.elim ((n / d : ℕ) : ZMod 1) 0, chi1Rat_apply,
    chiNeg3Rat_div_of_not_dvd hn hdn, ← chiNeg4Rat_mul_chiNeg3Rat_apply d]
  ring

private lemma coe_sigmaTwistedRat_chi {u v : ℕ} {εR : DirichletCharacter ℚ u}
    {ψR : DirichletCharacter ℚ v} {εC : DirichletCharacter ℂ u} {ψC : DirichletCharacter ℂ v}
    (hε : εR.ringHomComp (algebraMap ℚ ℂ) = εC) (hψ : ψR.ringHomComp (algebraMap ℚ ℂ) = ψC)
    (k n : ℕ) :
    (sigmaTwistedRat k εR ψR n : ℂ) = sigmaTwisted k εC ψC n := by
  rw [coe_sigmaTwistedRat, hε, hψ]

private lemma coe_chiNeg4Rat (n : ℕ) : (chiNeg4Rat (n : ZMod 4) : ℂ) = chiNeg4 (n : ZMod 4) := by
  have h := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (n : ZMod 4)) chiNeg4Rat_ringHomComp
  rw [MulChar.ringHomComp_apply] at h
  exact_mod_cast h

private lemma coe_chiNeg3Rat (n : ℕ) : (chiNeg3Rat (n : ZMod 3) : ℂ) = chiNeg3 (n : ZMod 3) := by
  have h := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ (n : ZMod 3)) chiNeg3Rat_ringHomComp
  rw [MulChar.ringHomComp_apply] at h
  exact_mod_cast h

/-- Character-flip identity `σ_k(χ₋₄, χ₁; n) = χ₋₄(n) σ_k(χ₁, χ₋₄; n)` over `ℂ` for odd `n`. -/
theorem sigmaTwisted_chiNeg4_chi1 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwisted k chiNeg4 chi1 n = chiNeg4 n * sigmaTwisted k chi1 chiNeg4 n := by
  have h := congrArg ((↑) : ℚ → ℂ) (sigmaTwistedRat_chiNeg4_chi1 (k := k) hn)
  rw [Rat.cast_mul, coe_chiNeg4Rat,
    coe_sigmaTwistedRat_chi chiNeg4Rat_ringHomComp chi1Rat_ringHomComp,
    coe_sigmaTwistedRat_chi chi1Rat_ringHomComp chiNeg4Rat_ringHomComp] at h
  exact h

/-- Character-flip identity `σ_k(χ₋₄, χ₋₃; n) = χ₋₄(n) σ_k(χ₁, χ₁₂; n)` over `ℂ` for odd `n`. -/
theorem sigmaTwisted_chiNeg4_chiNeg3 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwisted k chiNeg4 chiNeg3 n = chiNeg4 n * sigmaTwisted k chi1 chi12 n := by
  have h := congrArg ((↑) : ℚ → ℂ) (sigmaTwistedRat_chiNeg4_chiNeg3 (k := k) hn)
  rw [Rat.cast_mul, coe_chiNeg4Rat,
    coe_sigmaTwistedRat_chi chiNeg4Rat_ringHomComp chiNeg3Rat_ringHomComp,
    coe_sigmaTwistedRat_chi chi1Rat_ringHomComp chi12Rat_ringHomComp] at h
  exact h

/-- Character-flip identity `σ_k(χ₁₂, χ₁; n) = χ₋₄(n) σ_k(χ₋₃, χ₋₄; n)` over `ℂ` for odd `n`. -/
theorem sigmaTwisted_chi12_chi1 {k n : ℕ} (hn : ¬ 2 ∣ n) :
    sigmaTwisted k chi12 chi1 n = chiNeg4 n * sigmaTwisted k chiNeg3 chiNeg4 n := by
  have h := congrArg ((↑) : ℚ → ℂ) (sigmaTwistedRat_chi12_chi1 (k := k) hn)
  rw [Rat.cast_mul, coe_chiNeg4Rat,
    coe_sigmaTwistedRat_chi chi12Rat_ringHomComp chi1Rat_ringHomComp,
    coe_sigmaTwistedRat_chi chiNeg3Rat_ringHomComp chiNeg4Rat_ringHomComp] at h
  exact h

/-- Character-flip identity `σ_k(χ₋₃, χ₁; n) = χ₋₃(n) σ_k(χ₁, χ₋₃; n)` over `ℂ` when `¬ 3 ∣ n`. -/
theorem sigmaTwisted_chiNeg3_chi1 {k n : ℕ} (hn : ¬ 3 ∣ n) :
    sigmaTwisted k chiNeg3 chi1 n = chiNeg3 n * sigmaTwisted k chi1 chiNeg3 n := by
  have h := congrArg ((↑) : ℚ → ℂ) (sigmaTwistedRat_chiNeg3_chi1 (k := k) hn)
  rw [Rat.cast_mul, coe_chiNeg3Rat,
    coe_sigmaTwistedRat_chi chiNeg3Rat_ringHomComp chi1Rat_ringHomComp,
    coe_sigmaTwistedRat_chi chi1Rat_ringHomComp chiNeg3Rat_ringHomComp] at h
  exact h

/-- Character-flip identity `σ_k(χ₋₃, χ₋₄; n) = χ₋₃(n) σ_k(χ₁, χ₁₂; n)` over `ℂ` when `¬ 3 ∣ n`. -/
theorem sigmaTwisted_chiNeg3_chiNeg4 {k n : ℕ} (hn : ¬ 3 ∣ n) :
    sigmaTwisted k chiNeg3 chiNeg4 n = chiNeg3 n * sigmaTwisted k chi1 chi12 n := by
  have h := congrArg ((↑) : ℚ → ℂ) (sigmaTwistedRat_chiNeg3_chiNeg4 (k := k) hn)
  rw [Rat.cast_mul, coe_chiNeg3Rat,
    coe_sigmaTwistedRat_chi chiNeg3Rat_ringHomComp chiNeg4Rat_ringHomComp,
    coe_sigmaTwistedRat_chi chi1Rat_ringHomComp chi12Rat_ringHomComp] at h
  exact h

/-! ### Factored `2`-adic evaluations for Theorem 5.3 and Lemma 5.4 -/

/-- Dyadic-odd factorization of `sigmaTwistedRat` at `((2^e * n₂) / (2^j * c))` for odd `c, n₂`. -/
theorem sigmaTwistedRat_two_pow_mul_const_dvd {u v : ℕ} (k e j c : ℕ)
    (hc : 0 < c) (hc2 : ¬ 2 ∣ c) {n₂ : ℕ} (hn₂ : ¬ 2 ∣ n₂)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    (if 2 ^ j * c ∣ 2 ^ e * n₂ then
        sigmaTwistedRat k ε ψ ((2 ^ e * n₂) / (2 ^ j * c)) else 0) =
      (if j ≤ e then sigmaTwistedRat k ε ψ (2 ^ (e - j)) else 0) *
        (if c ∣ n₂ then sigmaTwistedRat k ε ψ (n₂ / c) else 0) := by
  have hcop (m : ℕ) : (2 ^ m).Coprime n₂ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn₂).pow_left m
  have hcopc (m : ℕ) : (2 ^ m).Coprime c :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hc2).pow_left m
  have hdvd : 2 ^ j * c ∣ 2 ^ e * n₂ ↔ j ≤ e ∧ c ∣ n₂ := by
    constructor
    · intro h
      have hj : j ≤ e := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        ((hcop j).dvd_of_dvd_mul_right ((dvd_mul_right (2 ^ j) c).trans h))
      have hcn : c ∣ n₂ := (hcopc e).symm.dvd_of_dvd_mul_left ((dvd_mul_left c (2 ^ j)).trans h)
      exact ⟨hj, hcn⟩
    · rintro ⟨hj, hcn⟩
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 hj) hcn
  by_cases hj : j ≤ e <;> by_cases hcn : c ∣ n₂
  · have h1 : 2 ^ j * c ∣ 2 ^ e * n₂ := hdvd.mpr ⟨hj, hcn⟩
    have hcopdiv : (2 ^ (e - j)).Coprime (n₂ / c) :=
      (hcop (e - j)).coprime_dvd_right (Nat.div_dvd_of_dvd hcn)
    have hmul : 2 ^ e * n₂ = (2 ^ j * c) * (2 ^ (e - j) * (n₂ / c)) := by
      calc
        2 ^ e * n₂ = (2 ^ j * 2 ^ (e - j)) * (c * (n₂ / c)) := by
          rw [← pow_add, Nat.add_sub_of_le hj, Nat.mul_div_cancel' hcn]
        _ = (2 ^ j * c) * (2 ^ (e - j) * (n₂ / c)) := by ring
    simp only [h1, hj, hcn, ↓reduceIte]
    rw [hmul, Nat.mul_div_right _ (mul_pos (by positivity) hc),
      sigmaTwistedRat_mul_of_coprime _ _ hcopdiv]
  · have h1 : ¬ 2 ^ j * c ∣ 2 ^ e * n₂ := fun h ↦ hcn (hdvd.mp h).2
    simp [h1, hcn]
  · have h1 : ¬ 2 ^ j * c ∣ 2 ^ e * n₂ := fun h ↦ hj (hdvd.mp h).1
    simp [h1, hj]
  · have h1 : ¬ 2 ^ j * c ∣ 2 ^ e * n₂ := fun h ↦ hj (hdvd.mp h).1
    simp [h1, hj]

/-- Dyadic-odd factorization of `sigmaTwistedRat` for pure two-power divisors `d = 2^j`. -/
theorem sigmaDivRat_two_pow_one {u v : ℕ} (k e j d : ℕ) (hd : d = 2 ^ j)
    {n₂ : ℕ} (hn₂ : ¬ 2 ∣ n₂) (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    (if d ∣ 2 ^ e * n₂ then sigmaTwistedRat k ε ψ ((2 ^ e * n₂) / d) else 0) =
      (if j ≤ e then sigmaTwistedRat k ε ψ (2 ^ (e - j)) else 0) *
        sigmaTwistedRat k ε ψ n₂ := by
  subst hd
  simpa only [mul_one, one_dvd, ↓reduceIte, Nat.div_one] using
    sigmaTwistedRat_two_pow_mul_const_dvd k e j 1 (by decide) (by decide) hn₂ ε ψ

/-- Dyadic-odd factorization of `sigmaTwistedRat` for divisors of the form `d = 2^j * 3`. -/
theorem sigmaDivRat_two_pow_three {u v : ℕ} (k e j d : ℕ) (hd : d = 2 ^ j * 3)
    {n₂ : ℕ} (hn₂ : ¬ 2 ∣ n₂) (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    (if d ∣ 2 ^ e * n₂ then sigmaTwistedRat k ε ψ ((2 ^ e * n₂) / d) else 0) =
      (if j ≤ e then sigmaTwistedRat k ε ψ (2 ^ (e - j)) else 0) *
        (if 3 ∣ n₂ then sigmaTwistedRat k ε ψ (n₂ / 3) else 0) := by
  subst hd
  exact sigmaTwistedRat_two_pow_mul_const_dvd k e j 3 (by decide) (by decide) hn₂ ε ψ

/-- Nonzeroness of `8 * n + a + 3 * b` whenever `4 ≤ a + b`. -/
theorem eight_mul_add_ne_zero {a b : ℕ} (hab4 : 4 ≤ a + b) (n : ℕ) :
    8 * n + a + 3 * b ≠ 0 := by omega

/-- Lower bound `3 ≤ (8 * n + a + 3 * b).factorization 2` when `4 ≤ a + b` and `8 ∣ a + 3 * b`. -/
theorem three_le_factorization_two_of_eight_dvd {a b : ℕ} (hab4 : 4 ≤ a + b)
    (h8 : 8 ∣ a + 3 * b) (n : ℕ) :
    3 ≤ (8 * n + a + 3 * b).factorization 2 := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  refine (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp ?_
  rw [show 8 * n + a + 3 * b = 2 ^ 3 * n + (a + 3 * b) by ring]
  exact dvd_add (dvd_mul_right _ _) h8

/-- Lower bound `2 ≤ (8 * n + a + 3 * b).factorization 2` when `4 ≤ a + b` and `4 ∣ a + 3 * b`. -/
theorem two_le_factorization_two_of_four_dvd {a b : ℕ} (hab4 : 4 ≤ a + b)
    (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    2 ≤ (8 * n + a + 3 * b).factorization 2 := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  refine (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp ?_
  rw [show 8 * n + a + 3 * b = 2 ^ 2 * (2 * n) + (a + 3 * b) by ring]
  exact dvd_add (dvd_mul_right _ _) h4

/-- Characterization `(-1)^((a + 3b)/4) = 1 ↔ 3 ≤ (8n + a + 3b).factorization 2`
for `4 ∣ a + 3b`. -/
theorem neg_one_pow_div_four_eq_one_iff {a b : ℕ} (hab4 : 4 ≤ a + b)
    (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    (-1 : ℚ) ^ ((a + 3 * b) / 4) = 1 ↔ 3 ≤ (8 * n + a + 3 * b).factorization 2 := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have hdvd : 8 ∣ 8 * n + a + 3 * b ↔ 3 ≤ (8 * n + a + 3 * b).factorization 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0
  have h8 : 8 ∣ 8 * n + a + 3 * b ↔ 2 ∣ (a + 3 * b) / 4 := by
    obtain ⟨q, hq⟩ := h4
    rw [show 8 * n + a + 3 * b = 8 * n + (a + 3 * b) by ring, hq,
      Nat.mul_div_right _ (by decide), show 8 * n + 4 * q = 4 * (2 * n + q) by ring]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t - n, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨n + t, by omega⟩⟩
  rw [← hdvd, h8, neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1), even_iff_two_dvd]

/-- Characterization `(-1)^((a + 3b)/4) = -1 ↔ ¬ 8 ∣ a + 3b` when `4 ∣ a + 3b`. -/
theorem neg_one_pow_div_four_eq_neg_one_iff {a b : ℕ} (h4 : 4 ∣ a + 3 * b) :
    (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 ↔ ¬ 8 ∣ a + 3 * b := by
  obtain ⟨q, hq⟩ := h4
  rw [hq, Nat.mul_div_right _ (by decide), show 8 ∣ 4 * q ↔ 2 ∣ q by
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩⟩,
    ← even_iff_two_dvd, Nat.not_even_iff_odd]
  constructor
  · intro h
    by_contra h'
    rw [Nat.not_odd_iff_even] at h'
    rw [h'.neg_one_pow] at h
    norm_num at h
  · intro h
    exact h.neg_one_pow

/-- Exact dyadic valuation `(8 * n + a + 3 * b).factorization 2 = 1` when `Even (a + b)` and
`¬ 4 ∣ a + 3 * b`. -/
theorem factorization_two_eq_one_of_not_four_dvd {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : ¬ 4 ∣ a + 3 * b) (n : ℕ) :
    (8 * n + a + 3 * b).factorization 2 = 1 := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have h2ab : 2 ∣ a + 3 * b := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
    rw [show a + 3 * b = a + b + 2 * b by ring, ht]
    exact ⟨t + b, by ring⟩
  have hge : 1 ≤ (8 * n + a + 3 * b).factorization 2 := by
    refine (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp ?_
    rw [pow_one, show 8 * n + a + 3 * b = 2 * (4 * n) + (a + 3 * b) by ring]
    exact dvd_add (dvd_mul_right _ _) h2ab
  have hnot2 : ¬ 2 ≤ (8 * n + a + 3 * b).factorization 2 := by
    intro hle
    have h4m := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mpr hle
    have h4' : 4 ∣ a + 3 * b := by
      rw [show a + 3 * b = (8 * n + a + 3 * b) - 4 * (2 * n) by omega]
      exact Nat.dvd_sub h4m (dvd_mul_right _ _)
    exact h4 h4'
  omega

/-- Division by `4` of `m = 2^e * n₂` when `2 ≤ e`. -/
theorem div_four_eq_two_pow_sub_two_mul {m e n₂ : ℕ} (hm : m = 2 ^ e * n₂) (he : 2 ≤ e) :
    m / 4 = 2 ^ (e - 2) * n₂ := by
  rw [hm, show 2 ^ e * n₂ = 4 * (2 ^ (e - 2) * n₂) by
    rw [← mul_assoc, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le he],
    Nat.mul_div_right _ (by decide)]

/-- Odd-part linear combination of divisor sums appearing in Case 1 (`a, b` even, `4 ∣ a + b`). -/
noncomputable def oddFactor1 (k : ℕ) (t : ℚ) (n₂ : ℕ) : ℚ :=
  (t - 1) * sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂ +
    (3 ^ (2 * k) - t) *
      (if 3 ∣ n₂ then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n₂ / 3) else 0)

/-- Unfolding lemma for `oddFactor1`. -/
theorem oddFactor1_def (k : ℕ) (t : ℚ) (n₂ : ℕ) :
    oddFactor1 k t n₂ =
      (t - 1) * sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂ +
        (3 ^ (2 * k) - t) *
          (if 3 ∣ n₂ then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n₂ / 3) else 0) := by
  rw [oddFactor1]

private lemma geom_sum_step {R : Type*} [CommRing R] (r : R) (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1 + 1), r ^ j = 1 + r * ∑ j ∈ Finset.range (e + 1), r ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']

/-- Factored evaluation of `alpha a b (2^e * n₂)` for `a, b` even, `4 ∣ a + b`, `2 ≤ e`,
and odd `n₂`. -/
theorem alpha_case1_factored {a b e n₂ : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a)
    (h4 : 4 ∣ a + b) (he : 2 ≤ e) (hn₂ : ¬ 2 ∣ n₂)
    (hs : (-1 : ℚ) ^ ((a + 3 * b) / 4) = if e = 2 then -1 else 1) :
    let k := (a + b) / 4
    let r : ℚ := (2 : ℚ) ^ (2 * k - 1)
    let den : ℚ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
    let c : ℚ := (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k)
    let t : ℚ := (-3 : ℚ) ^ (a / 2)
    alpha a b (2 ^ e * n₂) =
      c * ((if e = 2 then -2 / (2 ^ (4 * k) * den)
        else 2 ^ (2 * k) * r ^ (e - 3) / (2 ^ (4 * k) * den)) * oddFactor1 k t n₂) := by
  have hn20 : n₂ ≠ 0 := fun h ↦ hn₂ (h ▸ dvd_zero 2)
  have hm0 : 2 ^ e * n₂ ≠ 0 := mul_ne_zero (by positivity) hn20
  rw [alpha_of_even_four_dvd hab4 ha h4 hm0]
  dsimp only
  set k := (a + b) / 4
  set t : ℚ := (-3 : ℚ) ^ (a / 2)
  set r : ℚ := (2 : ℚ) ^ (2 * k - 1)
  have h1_4 := sigmaDivRat_two_pow_one (2 * k - 1) e 2 4 (by decide) hn₂ chi1Rat chi1Rat
  have h1_8 := sigmaDivRat_two_pow_one (2 * k - 1) e 3 8 (by decide) hn₂ chi1Rat chi1Rat
  have h1_16 := sigmaDivRat_two_pow_one (2 * k - 1) e 4 16 (by decide) hn₂ chi1Rat chi1Rat
  have h3_12 := sigmaDivRat_two_pow_three (2 * k - 1) e 2 12 (by decide) hn₂ chi1Rat chi1Rat
  have h3_24 := sigmaDivRat_two_pow_three (2 * k - 1) e 3 24 (by decide) hn₂ chi1Rat chi1Rat
  have h3_48 := sigmaDivRat_two_pow_three (2 * k - 1) e 4 48 (by decide) hn₂ chi1Rat chi1Rat
  rw [h1_4, h1_8, h1_16, h3_12, h3_24, h3_48, hs]
  rcases eq_or_lt_of_le he with rfl | he3
  · rw [oddFactor1_def]; norm_num
  · have h3e : 3 ≤ e := he3
    have he2ne : e ≠ 2 := by omega
    by_cases he4 : 4 ≤ e
    · have hsub : sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ (e - 3)) -
          sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ (e - 4)) = r ^ (e - 3) := by
        have h := sigmaTwistedRat_two_pow_sub (k := 2 * k - 1) (e := e - 3) (r := 1)
          chi1Rat chi1Rat (by omega)
        simp only [chi1Rat_apply, pow_one, one_mul, Finset.sum_range_one, pow_zero,
          Nat.sub_zero, show e - 3 - 1 = e - 4 by omega] at h
        exact h
      have hsplit : sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ (e - 4)) =
          sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ (e - 3)) - r ^ (e - 3) := by linarith
      simp only [he2ne, ↓reduceIte, he, h3e, he4, hsplit, oddFactor1_def]
      ring
    · have heq : e = 3 := by omega
      subst heq
      rw [oddFactor1_def]; norm_num

/-- Factored evaluation of `beta a b (2^e * n₂)` for `a, b` even, `4 ∣ a + b`, and odd `n₂`. -/
theorem beta_case1_factored {a b e n₂ : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a)
    (h4 : 4 ∣ a + b) (hn₂ : ¬ 2 ∣ n₂) :
    let k := (a + b) / 4
    let r : ℚ := (2 : ℚ) ^ (2 * k - 1)
    let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4)
    let den : ℚ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)
    let c : ℚ := (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k)
    let t : ℚ := (-3 : ℚ) ^ (a / 2)
    (e = 0 → s = -1 → beta a b (2 ^ e * n₂) = c * ((-1 / den) * oddFactor1 k t n₂)) ∧
    (e = 2 → s = -1 →
      beta a b (2 ^ e * n₂) = c * ((-(r ^ 2 - r + 1) / den) * oddFactor1 k t n₂)) ∧
    (1 ≤ e → s = 1 →
      beta a b (2 ^ e * n₂) =
        c * (((-2 + ∑ j ∈ Finset.range (e + 1), r ^ j) / den) * oddFactor1 k t n₂)) := by
  have hn20 : n₂ ≠ 0 := fun h ↦ hn₂ (h ▸ dvd_zero 2)
  have hm0 : 2 ^ e * n₂ ≠ 0 := mul_ne_zero (by positivity) hn20
  have hcop : (2 ^ e).Coprime n₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr hn₂).pow_left e
  dsimp only
  set k := (a + b) / 4 with hk_def
  set t : ℚ := (-3 : ℚ) ^ (a / 2) with ht_def
  set r : ℚ := (2 : ℚ) ^ (2 * k - 1) with hr_def
  have h1_1 : sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ e * n₂) =
      sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (2 ^ e) *
        sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂ :=
    sigmaTwistedRat_mul_of_coprime _ _ hcop
  have h1_2 := sigmaDivRat_two_pow_one (2 * k - 1) e 1 2 (by decide) hn₂ chi1Rat chi1Rat
  have h1_4 := sigmaDivRat_two_pow_one (2 * k - 1) e 2 4 (by decide) hn₂ chi1Rat chi1Rat
  have h3_3 := sigmaDivRat_two_pow_three (2 * k - 1) e 0 3 (by decide) hn₂ chi1Rat chi1Rat
  have h3_6 := sigmaDivRat_two_pow_three (2 * k - 1) e 1 6 (by decide) hn₂ chi1Rat chi1Rat
  have h3_12 := sigmaDivRat_two_pow_three (2 * k - 1) e 2 12 (by decide) hn₂ chi1Rat chi1Rat
  have h2k : (2 : ℚ) ^ (2 * k) = 2 * r := by
    have hk : 1 ≤ k := by omega
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ', ← hr_def]
  refine ⟨?_, ?_, ?_⟩
  · intro he0 hs
    rw [beta_of_even_four_dvd hab4 ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1_1, h1_2, h1_4, h3_3, h3_6, h3_12, he0, oddFactor1_def]
    norm_num
  · intro he2 hs
    rw [beta_of_even_four_dvd hab4 ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1_1, h1_2, h1_4, h3_3, h3_6, h3_12, he2, oddFactor1_def]
    simp only [show (0 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide, le_refl, ↓reduceIte,
      Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by decide,
      sigmaTwistedRat_chi1_chi1_two_pow, ← hr_def, h2k,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      sigmaTwistedRat_one]
    ring
  · intro he1 hs
    rw [beta_of_even_four_dvd hab4 ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1_1, h1_2, h1_4, h3_3, h3_6, h3_12, oddFactor1_def]
    simp only [Nat.zero_le, ↓reduceIte, he1, Nat.sub_zero, sigmaTwistedRat_chi1_chi1_two_pow,
      ← hr_def, h2k]
    by_cases he2 : 2 ≤ e
    · have hrec : ∑ j ∈ Finset.range (e - 1 + 1), r ^ j =
          1 + r * ∑ j ∈ Finset.range (e - 2 + 1), r ^ j := by
        rw [show e - 1 = (e - 2) + 1 by omega]; exact geom_sum_step r (e - 2)
      simp only [he2, ↓reduceIte]
      have hmul : r * ∑ j ∈ Finset.range (e - 2 + 1), r ^ j =
          ∑ j ∈ Finset.range (e - 1 + 1), r ^ j - 1 := by linarith
      linear_combination (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
        (2 / ((2 * r - 1) * (3 ^ (2 * k) - 1))) *
        ((t - 1) * sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂ +
          (3 ^ (2 * k) - t) *
            (if 3 ∣ n₂ then sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat (n₂ / 3) else 0)) * hmul
    · have heq : e = 1 := by omega
      subst heq
      simp only [show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, Nat.sub_self,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring

/-- Factored evaluation of `alpha a b (2^e * n₂)` for `a, b` odd, `¬ 4 ∣ a + b`, `2 ≤ e`,
and odd `n₂`. -/
theorem alpha_case3_factored {a b e n₂ : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Odd a) (h4 : ¬ 4 ∣ a + b) (he : 2 ≤ e) (hn₂ : ¬ 2 ∣ n₂)
    (hs : (-1 : ℚ) ^ ((a + 3 * b) / 4) = if e = 2 then -1 else 1) :
    let k := (a + b - 2) / 4
    let p : ℚ := (2 : ℚ) ^ (2 * k)
    let den : ℚ := 2 ^ (2 * k + 1) + 1
    let c : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1)
    let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
    let S₁ := sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂
    let T₁ := t * sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂
    alpha a b (2 ^ e * n₂) =
      c * (if e = 2 then (2 / (2 ^ (4 * k + 2) * den)) * (S₁ + T₁)
        else (2 ^ (2 * k + 1) / (2 ^ (4 * k + 2) * den)) *
          ((-p) ^ (e - 3) * S₁ - p ^ (e - 3) * T₁)) := by
  have hn20 : n₂ ≠ 0 := fun h ↦ hn₂ (h ▸ dvd_zero 2)
  have hm0 : 2 ^ e * n₂ ≠ 0 := mul_ne_zero (by positivity) hn20
  rw [alpha_of_odd_not_four_dvd hab4 hab ha h4 hm0]
  dsimp only
  set k := (a + b - 2) / 4
  set p : ℚ := (2 : ℚ) ^ (2 * k)
  set t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
  have h4a := sigmaDivRat_two_pow_one (2 * k) e 2 4 (by decide) hn₂ chi1Rat chiNeg3Rat
  have h8a := sigmaDivRat_two_pow_one (2 * k) e 3 8 (by decide) hn₂ chi1Rat chiNeg3Rat
  have h16a := sigmaDivRat_two_pow_one (2 * k) e 4 16 (by decide) hn₂ chi1Rat chiNeg3Rat
  have h4b := sigmaDivRat_two_pow_one (2 * k) e 2 4 (by decide) hn₂ chiNeg3Rat chi1Rat
  have h8b := sigmaDivRat_two_pow_one (2 * k) e 3 8 (by decide) hn₂ chiNeg3Rat chi1Rat
  have h16b := sigmaDivRat_two_pow_one (2 * k) e 4 16 (by decide) hn₂ chiNeg3Rat chi1Rat
  rw [h4a, h8a, h16a, h4b, h8b, h16b, hs]
  rcases eq_or_lt_of_le he with rfl | he3
  · norm_num
  · have h3e : 3 ≤ e := he3
    have he2ne : e ≠ 2 := by omega
    by_cases he4 : 4 ≤ e
    · have hsub1 : sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ (e - 3)) -
          sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ (e - 4)) = (-p) ^ (e - 3) := by
        have h := sigmaTwistedRat_two_pow_sub (k := 2 * k) (e := e - 3) (r := 1)
          chi1Rat chiNeg3Rat (by omega)
        simp only [chi1Rat_apply, chiNeg3Rat_two, pow_one, one_mul, Finset.sum_range_one,
          pow_zero, Nat.sub_zero, show e - 3 - 1 = e - 4 by omega, neg_one_mul] at h
        exact h
      have hsub2 : sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ (e - 3)) +
          sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ (e - 4)) = p ^ (e - 3) := by
        have h := sigmaTwistedRat_two_pow_sub (k := 2 * k) (e := e - 3) (r := 1)
          chiNeg3Rat chi1Rat (by omega)
        simp only [chi1Rat_apply, chiNeg3Rat_two, pow_one, one_mul, Finset.sum_range_one,
          pow_zero, Nat.sub_zero, show e - 3 - 1 = e - 4 by omega, neg_one_mul,
          sub_neg_eq_add] at h
        exact h
      have hs1 : sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ (e - 4)) =
          sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ (e - 3)) - (-p) ^ (e - 3) := by
        linarith
      have hs2 : sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ (e - 4)) =
          p ^ (e - 3) - sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ (e - 3)) := by
        linarith
      simp only [he2ne, ↓reduceIte, he, h3e, he4, hs1, hs2]
      have h4k2 : (2 : ℚ) ^ (4 * k + 2) = (2 : ℚ) ^ (2 * k + 1) * (2 : ℚ) ^ (2 * k + 1) := by
        rw [show (4 * k + 2 : ℕ) = (2 * k + 1) + (2 * k + 1) by omega, pow_add]
      have hden_ne : (2 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
      have hpow_ne : (2 : ℚ) ^ (2 * k + 1) ≠ 0 := by positivity
      rw [h4k2]
      field_simp
      ring
    · have heq : e = 3 := by omega
      subst heq
      norm_num

/-- Factored evaluation of `beta a b (2^e * n₂)` for `a, b` odd, `¬ 4 ∣ a + b`, and odd `n₂`. -/
theorem beta_case3_factored {a b e n₂ : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ha : Odd a) (h4 : ¬ 4 ∣ a + b) (hn₂ : ¬ 2 ∣ n₂) :
    let k := (a + b - 2) / 4
    let p : ℚ := (2 : ℚ) ^ (2 * k)
    let s : ℚ := (-1 : ℚ) ^ ((a + 3 * b) / 4)
    let den : ℚ := 2 ^ (2 * k + 1) + 1
    let c : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1)
    let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
    let S₁ := sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂
    let T₁ := t * sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂
    (e = 0 → s = -1 → beta a b (2 ^ e * n₂) = c * ((1 / den) * (S₁ + T₁))) ∧
    (e = 2 → s = -1 →
      beta a b (2 ^ e * n₂) = c * (((p ^ 2 + p + 1) / den) * (S₁ + T₁))) ∧
    (1 ≤ e → s = 1 →
      beta a b (2 ^ e * n₂) =
        c * ((-(-2 + ∑ j ∈ Finset.range (e + 1), (-p) ^ j) / den) *
          (S₁ + (-1 : ℚ) ^ e * T₁))) := by
  have hn20 : n₂ ≠ 0 := fun h ↦ hn₂ (h ▸ dvd_zero 2)
  have hm0 : 2 ^ e * n₂ ≠ 0 := mul_ne_zero (by positivity) hn20
  have hcop : (2 ^ e).Coprime n₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr hn₂).pow_left e
  dsimp only
  set k := (a + b - 2) / 4 with hk_def
  set p : ℚ := (2 : ℚ) ^ (2 * k) with hp_def
  set t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2) with ht_def
  have h1a : sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ e * n₂) =
      sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat (2 ^ e) *
        sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ :=
    sigmaTwistedRat_mul_of_coprime _ _ hcop
  have h1b : sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ e * n₂) =
      sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat (2 ^ e) *
        sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂ :=
    sigmaTwistedRat_mul_of_coprime _ _ hcop
  have h2a := sigmaDivRat_two_pow_one (2 * k) e 1 2 (by decide) hn₂ chi1Rat chiNeg3Rat
  have h4a := sigmaDivRat_two_pow_one (2 * k) e 2 4 (by decide) hn₂ chi1Rat chiNeg3Rat
  have h2b := sigmaDivRat_two_pow_one (2 * k) e 1 2 (by decide) hn₂ chiNeg3Rat chi1Rat
  have h4b := sigmaDivRat_two_pow_one (2 * k) e 2 4 (by decide) hn₂ chiNeg3Rat chi1Rat
  have h2k1 : (2 : ℚ) ^ (2 * k + 1) = 2 * p := by rw [pow_succ', ← hp_def]
  refine ⟨?_, ?_, ?_⟩
  · intro he0 hs
    rw [beta_of_odd_not_four_dvd hab4 hab ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1a, h1b, h2a, h4a, h2b, h4b, he0]
    norm_num
  · intro he2 hs
    rw [beta_of_odd_not_four_dvd hab4 hab ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1a, h1b, h2a, h4a, h2b, h4b, he2]
    simp only [show (1 : ℕ) ≤ 2 by decide, le_refl, ↓reduceIte, Nat.sub_self,
      show 2 - 1 = 1 by decide, sigmaTwistedRat_chi1_chiNeg3_two_pow,
      sigmaTwistedRat_chiNeg3_chi1_two_pow, ← hp_def, h2k1,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      sigmaTwistedRat_one]
    ring
  · intro he1 hs
    rw [beta_of_odd_not_four_dvd hab4 hab ha h4 hm0]; dsimp only
    simp only [← hk_def, ← ht_def]
    rw [hs, h1a, h1b, h2a, h4a, h2b, h4b]
    simp only [he1, ↓reduceIte, sigmaTwistedRat_chi1_chiNeg3_two_pow,
      sigmaTwistedRat_chiNeg3_chi1_two_pow, ← hp_def, h2k1]
    by_cases he2 : 2 ≤ e
    · have hrec : ∑ j ∈ Finset.range (e - 1 + 1), (-p) ^ j =
          1 + (-p) * ∑ j ∈ Finset.range (e - 2 + 1), (-p) ^ j := by
        rw [show e - 1 = (e - 2) + 1 by omega]; exact geom_sum_step (-p) (e - 2)
      have hsign1 : (-1 : ℚ) ^ (e - 1) = -(-1 : ℚ) ^ e := by
        conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
        ring
      have hsign2 : (-1 : ℚ) ^ (e - 2) = (-1 : ℚ) ^ e := by
        conv_rhs => rw [show e = (e - 2) + 2 by omega, pow_add]
        norm_num
      simp only [he2, ↓reduceIte, hsign1, hsign2]
      have hp' : p * ∑ j ∈ Finset.range (e - 2 + 1), (-p) ^ j =
          1 - ∑ j ∈ Finset.range (e - 1 + 1), (-p) ^ j := by linarith
      linear_combination (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
        (2 / (2 * p + 1) * (sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ +
          (-1) ^ e * t * sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂)) * hp'
    · have heq : e = 1 := by omega
      subst heq
      simp only [show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, Nat.sub_self,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring

end Papers.arxiv_2107_00787
