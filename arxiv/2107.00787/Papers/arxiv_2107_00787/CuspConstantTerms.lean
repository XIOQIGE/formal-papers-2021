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

public import Papers.arxiv_2107_00787.CuspTerms

/-!
# Cusp Constant Terms of `φ(z)^a φ(3z)^b` and `Ψ₈(z)^a Ψ₈(3z)^b`

This module evaluates the finite quadratic Gauss sums `quadGaussSum k c` for all
`c ∈ {6, 12, 24, 48}` appearing in the cusps `R(12)` and `R(48)`, computes the constant terms of
the weight-1 building blocks `P1Form, P3Form, P13Form` (on `R(12)`) and `B1Form, B3Form, B13Form`
(on `R(48)`), and proves all 18 general-`(a, b)` cusp constant-term formulas (`main.tex:1257-1274`)
uniformly via multiplicative square-root cusp factors.

## Main declarations

* `Papers.arxiv_2107_00787.quadGaussSum_six_*`, `quadGaussSum_twelve_*`,
  `quadGaussSum_twentyFour_*`, `quadGaussSum_fortyEight_*`: Gauss sums for `c ∈ {6, 12, 24, 48}`.
* `Papers.arxiv_2107_00787.constantTermAt_P*`: constant terms of `P1Form, P3Form, P13Form` on
  `cuspsR12`.
* `Papers.arxiv_2107_00787.constantTermAt_B*`: constant terms of `B1Form, B3Form, B13Form` on
  `cuspsR48`.
* `Papers.arxiv_2107_00787.constantTermAt_phiModForm_*`: the 6 formulas `main.tex:1257-1262`.
* `Papers.arxiv_2107_00787.constantTermAt_psi8ModForm_*`: the 12 formulas `main.tex:1263-1274`.
-/

public section

open Complex Real Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Quadratic Gauss sums for `c ∈ {2, 3, 4, 6, 8, 12, 16, 24, 48}` -/

private lemma quadGaussSum_two_even {k : ℤ} (hk : Even k) : quadGaussSum k 2 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  simpa using quadGaussSum_modEq (by decide : 2 ≠ 0)
    (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩ : m + m ≡ 0 [ZMOD 2])

private lemma quadGaussSum_two_odd {k : ℤ} (hk : Odd k) : quadGaussSum k 2 = 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hmod : 2 * m + 1 ≡ 1 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩
  simpa using (quadGaussSum_modEq (by decide : 2 ≠ 0) hmod).trans quadGaussSum_two_one

private lemma quadGaussSum_three_mod_zero {k : ℤ} (hk : (3 : ℤ) ∣ k) :
    quadGaussSum k 3 = 3 := by
  obtain ⟨m, rfl⟩ := hk
  simpa using quadGaussSum_modEq (by decide : 3 ≠ 0)
    (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩ : 3 * m ≡ 0 [ZMOD 3])

private lemma quadGaussSum_three_mod_one {k : ℤ} (hk : k ≡ 1 [ZMOD 3]) :
    quadGaussSum k 3 = I * Real.sqrt 3 :=
  (quadGaussSum_modEq (by decide : 3 ≠ 0) hk).trans quadGaussSum_three_one

private lemma quadGaussSum_three_mod_two {k : ℤ} (hk : k ≡ 2 [ZMOD 3]) :
    quadGaussSum k 3 = -I * Real.sqrt 3 :=
  (quadGaussSum_modEq (by decide : 3 ≠ 0) hk).trans quadGaussSum_three_two

private lemma quadGaussSum_four_mod_zero {k : ℤ} (hk : (4 : ℤ) ∣ k) :
    quadGaussSum k 4 = 4 := by
  obtain ⟨m, rfl⟩ := hk
  simpa using quadGaussSum_modEq (by decide : 4 ≠ 0)
    (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩ : 4 * m ≡ 0 [ZMOD 4])

private lemma quadGaussSum_four_mod_one {k : ℤ} (hk : k ≡ 1 [ZMOD 4]) :
    quadGaussSum k 4 = 2 * (1 + I) :=
  (quadGaussSum_modEq (by decide : 4 ≠ 0) hk).trans quadGaussSum_four_one

private lemma quadGaussSum_four_mod_two {k : ℤ} (hk : k ≡ 2 [ZMOD 4]) :
    quadGaussSum k 4 = 0 :=
  (quadGaussSum_modEq (by decide : 4 ≠ 0) hk).trans quadGaussSum_four_two

private lemma quadGaussSum_four_mod_three {k : ℤ} (hk : k ≡ 3 [ZMOD 4]) :
    quadGaussSum k 4 = 2 * (1 - I) :=
  (quadGaussSum_modEq (by decide : 4 ≠ 0) hk).trans quadGaussSum_four_three

private lemma quadGaussSum_eight_mod_one {k : ℤ} (hk : k ≡ 1 [ZMOD 8]) :
    quadGaussSum k 8 = 2 * Real.sqrt 2 * (1 + I) :=
  (quadGaussSum_modEq (by decide : 8 ≠ 0) hk).trans quadGaussSum_eight_one

private lemma quadGaussSum_eight_mod_three {k : ℤ} (hk : k ≡ 3 [ZMOD 8]) :
    quadGaussSum k 8 = 2 * Real.sqrt 2 * (-1 + I) :=
  (quadGaussSum_modEq (by decide : 8 ≠ 0) hk).trans quadGaussSum_eight_three

private lemma quadGaussSum_eight_mod_four {k : ℤ} (hk : k ≡ 4 [ZMOD 8]) :
    quadGaussSum k 8 = 0 := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk.symm
  have hk4 : k = 4 * (2 * q + 1) := by linarith
  rw [hk4, show (4 : ℤ) = (4 : ℕ) by rfl,
    quadGaussSum_mul_dvd 4 (by decide) (2 * q + 1) 2 (by decide),
    quadGaussSum_two_odd ⟨q, rfl⟩, mul_zero]

private lemma quadGaussSum_six_of_odd {k : ℤ} (hk : Odd k) :
    quadGaussSum k 6 = 0 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, quadGaussSum_coprime_mul k 2 3 (by decide)]
  have hodd3 : Odd (k * (3 : ℕ)) := hk.mul (by decide)
  rw [quadGaussSum_two_odd hodd3, zero_mul]

/-- Evaluation `quadGaussSum 1 6 = 0`. -/
@[simp] theorem quadGaussSum_six_one : quadGaussSum 1 6 = 0 :=
  quadGaussSum_six_of_odd odd_one

/-- Evaluation `quadGaussSum 3 6 = 0`. -/
@[simp] theorem quadGaussSum_six_three : quadGaussSum 3 6 = 0 :=
  quadGaussSum_six_of_odd (by decide)

/-- Evaluation `quadGaussSum 4 6 = -2 * I * √3`. -/
theorem quadGaussSum_six_four : quadGaussSum 4 6 = -2 * I * Real.sqrt 3 := by
  rw [show (4 : ℤ) = (2 : ℕ) * 2 by rfl, show (6 : ℕ) = 2 * 3 by rfl,
    quadGaussSum_mul_dvd 2 (by decide) 2 3 (by decide), quadGaussSum_three_two]
  ring

/-- Evaluation `quadGaussSum 12 6 = 6`. -/
@[simp] theorem quadGaussSum_six_twelve : quadGaussSum 12 6 = 6 := by
  rw [quadGaussSum_modEq (by decide : 6 ≠ 0) (by decide : (12 : ℤ) ≡ 0 [ZMOD 6]),
    quadGaussSum_zero]
  norm_num

/-- Evaluation `quadGaussSum 1 12 = 2 * √3 * (1 + I)`. -/
theorem quadGaussSum_twelve_one : quadGaussSum 1 12 = 2 * Real.sqrt 3 * (1 + I) := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, quadGaussSum_coprime_mul 1 4 3 (by decide),
    quadGaussSum_four_mod_three (by decide), quadGaussSum_three_mod_one (by decide)]
  calc 2 * (1 - I) * (I * (Real.sqrt 3 : ℂ))
      = 2 * (Real.sqrt 3 : ℂ) * (I - I * I) := by ring
    _ = 2 * (Real.sqrt 3 : ℂ) * (1 + I) := by rw [Complex.I_mul_I]; ring

/-- Evaluation `quadGaussSum 3 12 = 6 * (1 + I)`. -/
theorem quadGaussSum_twelve_three : quadGaussSum 3 12 = 6 * (1 + I) := by
  rw [show (3 : ℤ) = (3 : ℕ) * 1 by rfl, show (12 : ℕ) = 3 * 4 by rfl,
    quadGaussSum_mul_dvd 3 (by decide) 1 4 (by decide), quadGaussSum_four_one]
  ring

/-- Evaluation `quadGaussSum 4 12 = 4 * I * √3`. -/
theorem quadGaussSum_twelve_four : quadGaussSum 4 12 = 4 * I * Real.sqrt 3 := by
  rw [show (4 : ℤ) = (4 : ℕ) * 1 by rfl, show (12 : ℕ) = 4 * 3 by rfl,
    quadGaussSum_mul_dvd 4 (by decide) 1 3 (by decide), quadGaussSum_three_one]
  ring

/-- Evaluation `quadGaussSum 7 12 = 2 * √3 * (-1 + I)`. -/
theorem quadGaussSum_twelve_seven : quadGaussSum 7 12 = 2 * Real.sqrt 3 * (-1 + I) := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, quadGaussSum_coprime_mul 7 4 3 (by decide),
    quadGaussSum_four_mod_one (by decide), quadGaussSum_three_mod_one (by decide)]
  calc 2 * (1 + I) * (I * (Real.sqrt 3 : ℂ))
      = 2 * (Real.sqrt 3 : ℂ) * (I + I * I) := by ring
    _ = 2 * (Real.sqrt 3 : ℂ) * (-1 + I) := by rw [Complex.I_mul_I]; ring

/-- Evaluation `quadGaussSum 21 12 = 6 * (1 - I)`. -/
theorem quadGaussSum_twelve_twentyOne : quadGaussSum 21 12 = 6 * (1 - I) := by
  rw [quadGaussSum_modEq (by decide : 12 ≠ 0) (by decide : (21 : ℤ) ≡ 9 [ZMOD 12]),
    show (9 : ℤ) = (3 : ℕ) * 3 by rfl, show (12 : ℕ) = 3 * 4 by rfl,
    quadGaussSum_mul_dvd 3 (by decide) 3 4 (by decide), quadGaussSum_four_three]
  ring

/-- Evaluation `quadGaussSum 28 12 = 4 * I * √3`. -/
theorem quadGaussSum_twelve_twentyEight : quadGaussSum 28 12 = 4 * I * Real.sqrt 3 := by
  rw [quadGaussSum_modEq (by decide : 12 ≠ 0) (by decide : (28 : ℤ) ≡ 4 [ZMOD 12])]
  exact quadGaussSum_twelve_four

/-- Evaluation `quadGaussSum 84 12 = 12`. -/
@[simp] theorem quadGaussSum_twelve_eightyFour : quadGaussSum 84 12 = 12 := by
  rw [quadGaussSum_modEq (by decide : 12 ≠ 0) (by decide : (84 : ℤ) ≡ 0 [ZMOD 12]),
    quadGaussSum_zero]
  norm_num

/-- Evaluation `quadGaussSum 1 24 = 2 * √6 * (1 + I)`. -/
theorem quadGaussSum_twentyFour_one : quadGaussSum 1 24 = 2 * Real.sqrt 6 * (1 + I) := by
  rw [show (24 : ℕ) = 8 * 3 by rfl, quadGaussSum_coprime_mul 1 8 3 (by decide),
    quadGaussSum_eight_mod_three (by decide), quadGaussSum_three_mod_two (by decide)]
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  calc 2 * (Real.sqrt 2 : ℂ) * (-1 + I) * (-I * Real.sqrt 3)
      = 2 * ((Real.sqrt 2 : ℂ) * Real.sqrt 3) * (-I * (-1 + I)) := by ring
    _ = 2 * (Real.sqrt 6 : ℂ) * (I - I * I) := by rw [hsq]; ring
    _ = 2 * (Real.sqrt 6 : ℂ) * (1 + I) := by rw [Complex.I_mul_I]; ring

/-- Evaluation `quadGaussSum 3 24 = 6 * √2 * (1 + I)`. -/
theorem quadGaussSum_twentyFour_three : quadGaussSum 3 24 = 6 * Real.sqrt 2 * (1 + I) := by
  rw [show (3 : ℤ) = (3 : ℕ) * 1 by rfl, show (24 : ℕ) = 3 * 8 by rfl,
    quadGaussSum_mul_dvd 3 (by decide) 1 8 (by decide), quadGaussSum_eight_one]
  ring

/-- Evaluation `quadGaussSum 4 24 = 0`. -/
@[simp] theorem quadGaussSum_twentyFour_four : quadGaussSum 4 24 = 0 := by
  rw [show (4 : ℤ) = (4 : ℕ) * 1 by rfl, show (24 : ℕ) = 4 * 6 by rfl,
    quadGaussSum_mul_dvd 4 (by decide) 1 6 (by decide), quadGaussSum_six_one, mul_zero]

/-- Evaluation `quadGaussSum 12 24 = 0`. -/
@[simp] theorem quadGaussSum_twentyFour_twelve : quadGaussSum 12 24 = 0 := by
  rw [show (12 : ℤ) = (12 : ℕ) * 1 by rfl, show (24 : ℕ) = 12 * 2 by rfl,
    quadGaussSum_mul_dvd 12 (by decide) 1 2 (by decide), quadGaussSum_two_one, mul_zero]

/-- Evaluation `quadGaussSum 1 48 = 4 * √3 * (1 + I)`. -/
theorem quadGaussSum_fortyEight_one : quadGaussSum 1 48 = 4 * Real.sqrt 3 * (1 + I) := by
  rw [show (48 : ℕ) = 16 * 3 by rfl, quadGaussSum_coprime_mul 1 16 3 (by decide),
    quadGaussSum_sixteen_of_odd (by decide), quadGaussSum_four_mod_three (by decide),
    quadGaussSum_three_mod_one (by decide)]
  calc 2 * (2 * (1 - I)) * (I * (Real.sqrt 3 : ℂ))
      = 4 * (Real.sqrt 3 : ℂ) * (I - I * I) := by ring
    _ = 4 * (Real.sqrt 3 : ℂ) * (1 + I) := by rw [Complex.I_mul_I]; ring

/-- Evaluation `quadGaussSum 3 48 = 12 * (1 + I)`. -/
theorem quadGaussSum_fortyEight_three : quadGaussSum 3 48 = 12 * (1 + I) := by
  rw [show (3 : ℤ) = (3 : ℕ) * 1 by rfl, show (48 : ℕ) = 3 * 16 by rfl,
    quadGaussSum_mul_dvd 3 (by decide) 1 16 (by decide),
    quadGaussSum_sixteen_of_odd odd_one, quadGaussSum_four_one]
  ring

/-- Evaluation `quadGaussSum 4 48 = 8 * √3 * (1 + I)`. -/
theorem quadGaussSum_fortyEight_four : quadGaussSum 4 48 = 8 * Real.sqrt 3 * (1 + I) := by
  rw [show (4 : ℤ) = (4 : ℕ) * 1 by rfl, show (48 : ℕ) = 4 * 12 by rfl,
    quadGaussSum_mul_dvd 4 (by decide) 1 12 (by decide), quadGaussSum_twelve_one]
  ring

/-- Evaluation `quadGaussSum 12 48 = 24 * (1 + I)`. -/
theorem quadGaussSum_fortyEight_twelve : quadGaussSum 12 48 = 24 * (1 + I) := by
  rw [show (12 : ℤ) = (12 : ℕ) * 1 by rfl, show (48 : ℕ) = 12 * 4 by rfl,
    quadGaussSum_mul_dvd 12 (by decide) 1 4 (by decide), quadGaussSum_four_one]
  ring

private lemma quadGaussSum_sixteen_one : quadGaussSum 1 16 = 4 * (1 + I) := by
  rw [quadGaussSum_sixteen_of_odd odd_one, quadGaussSum_four_one]; ring

private lemma quadGaussSum_sixteen_three : quadGaussSum 3 16 = 4 * (1 - I) := by
  rw [quadGaussSum_sixteen_of_odd (by decide), quadGaussSum_four_three]; ring

private lemma quadGaussSum_sixteen_four : quadGaussSum 4 16 = 8 * (1 + I) := by
  rw [show (4 : ℤ) = (4 : ℕ) * 1 by rfl, show (16 : ℕ) = 4 * 4 by rfl,
    quadGaussSum_mul_dvd 4 (by decide) 1 4 (by decide), quadGaussSum_four_one]
  ring

private lemma quadGaussSum_sixteen_twelve : quadGaussSum 12 16 = 8 * (1 - I) := by
  rw [show (12 : ℤ) = (4 : ℕ) * 3 by rfl, show (16 : ℕ) = 4 * 4 by rfl,
    quadGaussSum_mul_dvd 4 (by decide) 3 4 (by decide), quadGaussSum_four_three]
  ring

/-! ### Constant-term algebra for building blocks `P` and `B` -/

private lemma constantTermAt_mcast {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {k₁ k₂ : ℤ} (h : k₁ = k₂) (γ : SL(2, ℤ)) (f : ModularForm Γ k₁) :
    ModularForm.constantTermAt γ (ModularForm.mcast h f) = ModularForm.constantTermAt γ f := by
  subst h
  rfl

private lemma constantTermAt_one {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    (γ : SL(2, ℤ)) : ModularForm.constantTermAt γ (1 : ModularForm Γ 0) = 1 := by
  rw [ModularForm.constantTermAt_eq_valueAtInfty, ModularForm.coe_translate]
  have h1 : (⇑(1 : ModularForm Γ 0) ∣[(0 : ℤ)] mapGL ℝ γ) = fun _ ↦ (1 : ℂ) := by
    ext τ
    simp [ModularForm.slash_def]
  rw [h1]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

private lemma constantTermAt_pow {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {k : ℤ} (γ : SL(2, ℤ)) (f : ModularForm Γ k) (n : ℕ) :
    ModularForm.constantTermAt γ (f.pow n) = ModularForm.constantTermAt γ f ^ n := by
  induction n with
  | zero =>
    change ModularForm.constantTermAt γ (ModularForm.mcast (by simp) 1) = 1
    rw [constantTermAt_mcast, constantTermAt_one]
  | succ n ih =>
    change ModularForm.constantTermAt γ
      (ModularForm.mcast (by push_cast; ring) ((f.pow n).mul f)) = _
    rw [constantTermAt_mcast, ModularForm.constantTermAt_mul, ih, pow_succ]

private lemma even_add_weight_proof {a b : ℕ} (ha : Even a) (hab : Even (a + b)) :
    (a / 2 : ℤ) * 1 + (b / 2 : ℤ) * 1 = (a + b : ℤ) / 2 := by
  have hb : Even b := (Nat.even_add.mp hab).mp ha
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  omega

private lemma odd_add_weight_proof {a b : ℕ} (ha : ¬ Even a) (hab : Even (a + b)) :
    1 + ((↑((a - 1) / 2) : ℤ) * 1 + (↑((b - 1) / 2) : ℤ) * 1) = (a + b : ℤ) / 2 := by
  have hao : Odd a := Nat.not_even_iff_odd.mp ha
  have hbo : Odd b := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
  obtain ⟨u, rfl⟩ := hao
  obtain ⟨v, rfl⟩ := hbo
  omega

private lemma constantTermAt_general {N : ℕ} [NeZero N]
    {F1 F3 F13 : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1}
    (γ : SL(2, ℤ)) {s1 s3 : ℂ}
    (h1 : ModularForm.constantTermAt γ F1 = s1 ^ 2)
    (h3 : ModularForm.constantTermAt γ F3 = s3 ^ 2)
    (h13 : ModularForm.constantTermAt γ F13 = s1 * s3)
    (a b : ℕ) (hab : Even (a + b)) :
    ModularForm.constantTermAt γ
      (if ha : Even a then
        ((F1.pow (a / 2)).mul (F3.pow (b / 2))).mcast (even_add_weight_proof ha hab)
      else
        (F13.mul ((F1.pow ((a - 1) / 2)).mul (F3.pow ((b - 1) / 2)))).mcast
          (odd_add_weight_proof ha hab)) =
      s1 ^ a * s3 ^ b := by
  split_ifs with ha
  · have hb := (Nat.even_add.mp hab).mp ha
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
    rw [constantTermAt_mcast, ModularForm.constantTermAt_mul, constantTermAt_pow,
      constantTermAt_pow, h1, h3, show (u + u) / 2 = u by omega, show (v + v) / 2 = v by omega,
      ← pow_mul, ← pow_mul, ← two_mul u, ← two_mul v]
  · have hao := Nat.not_even_iff_odd.mp ha
    have hbo := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
    obtain ⟨u, rfl⟩ := hao; obtain ⟨v, rfl⟩ := hbo
    rw [constantTermAt_mcast, ModularForm.constantTermAt_mul, ModularForm.constantTermAt_mul,
      constantTermAt_pow, constantTermAt_pow, h1, h3, h13,
      show (2 * u + 1 - 1) / 2 = u by omega, show (2 * v + 1 - 1) / 2 = v by omega,
      ← pow_mul, ← pow_mul, pow_succ', pow_succ']
    ring

private noncomputable def eta8Inv : ℂ := (1 - I) / Real.sqrt 2

private lemma eta8Inv_sq : eta8Inv ^ 2 = -I := by
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [eta8Inv, div_pow, hs2, sub_sq, Complex.I_sq]
  ring

private noncomputable def s1D (m : ℕ) (a : ℤ) (c : ℕ) : ℂ :=
  eta8Inv * quadGaussSum (a * m) c / (Real.sqrt (c : ℝ) * Real.sqrt (2 * m : ℝ))

private lemma constantTermAt_thetaForm2D_eq_s1D (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂]
    {N : ℕ} [NeZero N] (hL : ZLattice.level (L2D m₁ m₂) ∣ N) (γ : SL(2, ℤ))
    {c : ℕ} [NeZero c] (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ (thetaForm2D m₁ m₂ hL) =
      s1D m₁ (γ 0 0) c * s1D m₂ (γ 0 0) c := by
  rw [constantTermAt_thetaForm2D m₁ m₂ hL γ hc, gaussSum_L1D_eq_quadGaussSum,
    gaussSum_L1D_eq_quadGaussSum, s1D, s1D]
  have hs : (Real.sqrt (c : ℝ) : ℂ) * (Real.sqrt (c : ℝ) : ℂ) = (c : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg c)
  have hm₁ : (Real.sqrt (2 * m₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m₁))))
  have hm₂ : (Real.sqrt (2 * m₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m₂))))
  have hsc : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos c)))
  calc (-I) * (quadGaussSum (γ 0 0 * ↑m₁) c * quadGaussSum (γ 0 0 * ↑m₂) c) /
        ((c : ℂ) * (Real.sqrt (2 * m₁ : ℝ) * Real.sqrt (2 * m₂ : ℝ)))
      = (eta8Inv ^ 2) * (quadGaussSum (γ 0 0 * ↑m₁) c * quadGaussSum (γ 0 0 * ↑m₂) c) /
          (((Real.sqrt (c : ℝ) : ℂ) * Real.sqrt (c : ℝ)) *
            (Real.sqrt (2 * m₁ : ℝ) * Real.sqrt (2 * m₂ : ℝ))) := by
        rw [eta8Inv_sq, hs]
    _ = (eta8Inv * quadGaussSum (γ 0 0 * ↑m₁) c / (Real.sqrt (c : ℝ) * Real.sqrt (2 * m₁ : ℝ))) *
          (eta8Inv * quadGaussSum (γ 0 0 * ↑m₂) c /
            (Real.sqrt (c : ℝ) * Real.sqrt (2 * m₂ : ℝ))) := by
        field_simp [hm₁, hm₂, hsc]

private lemma constantTermAt_P1Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ P1Form = s1D 1 (γ 0 0) c ^ 2 := by
  have hP : P1Form = thetaForm2D 1 1 (by rw [level_L2D]; decide) := by
    ext z
    rw [P1Form_def, thetaForm2D_def]
  rw [hP, constantTermAt_thetaForm2D_eq_s1D 1 1 _ γ hc, sq]

private lemma constantTermAt_P3Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ P3Form = s1D 3 (γ 0 0) c ^ 2 := by
  have hP : P3Form = thetaForm2D 3 3 (by rw [level_L2D]; decide) := by
    ext z
    rw [P3Form_def, thetaForm2D_def]
  rw [hP, constantTermAt_thetaForm2D_eq_s1D 3 3 _ γ hc, sq]

private lemma constantTermAt_P13Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ P13Form = s1D 1 (γ 0 0) c * s1D 3 (γ 0 0) c := by
  have hP : P13Form = thetaForm2D 1 3 (by rw [level_L2D]; decide) := by
    ext z
    rw [P13Form_def, thetaForm2D_def]
  rw [hP, constantTermAt_thetaForm2D_eq_s1D 1 3 _ γ hc]

private lemma constantTermAt_B1Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ B1Form =
      ((s1D 1 (γ 0 0) c - s1D 4 (γ 0 0) c) / 2) ^ 2 := by
  have hB : B1Form = (1 / 4 : ℂ) • (thetaForm2D 1 1 (by rw [level_L2D]; decide) -
      (2 : ℂ) • thetaForm2D 1 4 (by rw [level_L2D]; decide) +
      thetaForm2D 4 4 (by rw [level_L2D]; decide)) := by
    ext z; rw [B1Form_def]; simp only [FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, thetaForm2D_def]
  rw [hB, map_smul, map_add, map_sub, map_smul,
    constantTermAt_thetaForm2D_eq_s1D 1 1 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 1 4 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 4 4 _ γ hc, smul_eq_mul, smul_eq_mul]
  ring

private lemma constantTermAt_B3Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ B3Form =
      ((s1D 3 (γ 0 0) c - s1D 12 (γ 0 0) c) / 2) ^ 2 := by
  have hB : B3Form = (1 / 4 : ℂ) • (thetaForm2D 3 3 (by rw [level_L2D]; decide) -
      (2 : ℂ) • thetaForm2D 3 12 (by rw [level_L2D]; decide) +
      thetaForm2D 12 12 (by rw [level_L2D]; decide)) := by
    ext z; rw [B3Form_def]; simp only [FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, thetaForm2D_def]
  rw [hB, map_smul, map_add, map_sub, map_smul,
    constantTermAt_thetaForm2D_eq_s1D 3 3 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 3 12 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 12 12 _ γ hc, smul_eq_mul, smul_eq_mul]
  ring

private lemma constantTermAt_B13Form_eq_s1D (γ : SL(2, ℤ)) {c : ℕ} [NeZero c]
    (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ B13Form =
      ((s1D 1 (γ 0 0) c - s1D 4 (γ 0 0) c) / 2) *
        ((s1D 3 (γ 0 0) c - s1D 12 (γ 0 0) c) / 2) := by
  have hB : B13Form = (1 / 4 : ℂ) • (thetaForm2D 1 3 (by rw [level_L2D]; decide) -
      thetaForm2D 1 12 (by rw [level_L2D]; decide) -
      thetaForm2D 4 3 (by rw [level_L2D]; decide) +
      thetaForm2D 4 12 (by rw [level_L2D]; decide)) := by
    ext z; rw [B13Form_def]; simp only [FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, thetaForm2D_def]
  rw [hB, map_smul, map_add, map_sub, map_sub,
    constantTermAt_thetaForm2D_eq_s1D 1 3 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 1 12 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 4 3 _ γ hc,
    constantTermAt_thetaForm2D_eq_s1D 4 12 _ γ hc, smul_eq_mul]
  ring

/-! ### Square-root identities and explicit evaluation of `s1D` -/

private lemma sqrt_div_cancel (x : ℝ) (hx : 0 < x) :
    (Real.sqrt x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)

private lemma sqrt_two_sqC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt_three_sqC : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt_six_eqC : (Real.sqrt 6 : ℂ) = Real.sqrt 2 * Real.sqrt 3 := by
  norm_cast; rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_eight_eqC : (Real.sqrt 8 : ℂ) = 2 * Real.sqrt 2 := by
  norm_cast; rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_twelve_eqC : (Real.sqrt 12 : ℂ) = 2 * Real.sqrt 3 := by
  norm_cast; rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_sixteen_eqC : (Real.sqrt 16 : ℂ) = 4 := by
  norm_cast; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_twentyFour_eqC : (Real.sqrt 24 : ℂ) = 2 * Real.sqrt 2 * Real.sqrt 3 := by
  norm_cast; rw [show (24 : ℝ) = 2 ^ 2 * 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma sqrt_fortyEight_eqC : (Real.sqrt 48 : ℂ) = 4 * Real.sqrt 3 := by
  norm_cast; rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_mul_selfC (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  norm_cast; exact Real.mul_self_sqrt hx

private lemma s1D_1_1 : s1D 1 1 1 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_one]
  simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one]
  rw [div_div, sqrt_mul_selfC 2 (by norm_num)]
  norm_num

private lemma s1D_3_1 : s1D 3 1 1 = (1 - I) / (2 * Real.sqrt 3) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_one,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one, div_div]
  rw [← mul_assoc (Real.sqrt 2 : ℂ), sqrt_mul_selfC 2 (by norm_num)]
  norm_num

private lemma sqrt_four_eqC : (Real.sqrt 4 : ℂ) = 2 := by
  norm_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma s1D_4_1 : s1D 4 1 1 = (1 - I) / 4 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_one,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  rw [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one]
  field_simp [hr2]
  rw [sqrt_two_sqC]; ring

private lemma s1D_12_1 : s1D 12 1 1 = (1 - I) / (4 * Real.sqrt 3) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_one,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  rw [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one]
  field_simp [hr2, hr3]
  rw [sqrt_two_sqC]; ring

private lemma s1D_1_2 : s1D 1 1 2 = 0 := by
  rw [s1D, one_mul, Nat.cast_one, quadGaussSum_two_one]; simp

private lemma s1D_3_2 : s1D 3 1 2 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_two_odd (by decide : Odd (3 : ℤ))]; simp

private lemma s1D_4_2 : s1D 4 1 2 = (1 - I) / (2 * Real.sqrt 2) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_two_even (by decide),
    show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  field_simp [hr2]
  rw [sqrt_two_sqC]

private lemma s1D_12_2 : s1D 12 1 2 = (1 - I) / (2 * Real.sqrt 6) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_two_even (by decide),
    show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC, sqrt_six_eqC]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  field_simp [hr2, hr3]
  rw [sqrt_two_sqC]

private lemma sqrt2_ne_zeroC : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
private lemma sqrt3_ne_zeroC : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)

private lemma s1D_1_3 : s1D 1 1 3 = (1 + I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_three_one,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_3_3 : s1D 3 1 3 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_three_mod_zero (by decide),
    show ((3 : ℕ) : ℝ) = 3 by norm_num, show (2 * (3 : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring

private lemma s1D_4_3 : s1D 4 1 3 = (1 + I) / 4 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_three_mod_one (by decide),
    show ((3 : ℕ) : ℝ) = 3 by norm_num, show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_12_3 : s1D 12 1 3 = (1 - I) / 4 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_three_mod_zero (by decide),
    show ((3 : ℕ) : ℝ) = 3 by norm_num,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring

private lemma s1D_1_4 : s1D 1 1 4 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_four_one,
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC, show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_4 : s1D 3 1 4 = -I / Real.sqrt 3 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_four_mod_three (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_4_4 : s1D 4 1 4 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_four_mod_zero (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC, show (2 * (4 : ℝ)) = 8 by norm_num,
    sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC]; rw [sqrt_two_sqC]; ring

private lemma s1D_12_4 : s1D 12 1 4 = (1 - I) / (2 * Real.sqrt 3) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_four_mod_zero (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]; rw [sqrt_two_sqC]; ring

private lemma s1D_1_3_4 : s1D 1 3 4 = -I := by
  rw [s1D, eta8Inv, Nat.cast_one, mul_one, quadGaussSum_four_three,
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC, show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_3_3_4 : s1D 3 3 4 = 1 / Real.sqrt 3 := by
  rw [s1D, eta8Inv, Nat.cast_ofNat, quadGaussSum_four_mod_one (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_4_3_4 : s1D 4 3 4 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, Nat.cast_ofNat, quadGaussSum_four_mod_zero (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC, show (2 * (4 : ℝ)) = 8 by norm_num,
    sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC]; rw [sqrt_two_sqC]; ring

private lemma s1D_12_3_4 : s1D 12 3 4 = (1 - I) / (2 * Real.sqrt 3) := by
  rw [s1D, eta8Inv, Nat.cast_ofNat, quadGaussSum_four_mod_zero (by decide),
    show ((4 : ℕ) : ℝ) = 4 by norm_num, sqrt_four_eqC,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]; rw [sqrt_two_sqC]; ring

private lemma s1D_1_6 : s1D 1 1 6 = 0 := by
  rw [s1D, one_mul, Nat.cast_one, quadGaussSum_six_one]; simp

private lemma s1D_3_6 : s1D 3 1 6 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_six_three]; simp

private lemma s1D_4_6 : s1D 4 1 6 = -(1 + I) / (2 * Real.sqrt 2) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_six_four,
    show ((6 : ℕ) : ℝ) = 6 by norm_num, sqrt_six_eqC,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_12_6 : s1D 12 1 6 = (1 - I) / (2 * Real.sqrt 2) := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_six_twelve,
    show ((6 : ℕ) : ℝ) = 6 by norm_num, sqrt_six_eqC,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]; rw [sqrt_two_sqC, sqrt_three_sqC]; ring

private lemma s1D_1_8 : s1D 1 1 8 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_eight_one,
    show ((8 : ℕ) : ℝ) = 8 by norm_num, sqrt_eight_eqC, show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_8 : s1D 3 1 8 = I / Real.sqrt 3 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_eight_mod_three (by decide),
    show ((8 : ℕ) : ℝ) = 8 by norm_num, sqrt_eight_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_4_8 : s1D 4 1 8 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_eight_mod_four (by decide)]; simp

private lemma s1D_12_8 : s1D 12 1 8 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_eight_mod_four (by decide)]; simp

private lemma s1D_1_12 : s1D 1 1 12 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_twelve_one,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_12 : s1D 3 1 12 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_twelve_three,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_4_12 : s1D 4 1 12 = (1 + I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_twelve_four,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_12_12 : s1D 12 1 12 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat,
    quadGaussSum_modEq (by decide : 12 ≠ 0) (by decide : (12 : ℤ) ≡ 0 [ZMOD 12]),
    quadGaussSum_zero, show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * (12 : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]; rw [sqrt_two_sqC, sqrt_three_sqC]; ring

private lemma s1D_1_7_12 : s1D 1 7 12 = I := by
  rw [s1D, eta8Inv, Nat.cast_one, mul_one, quadGaussSum_twelve_seven,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_3_7_12 : s1D 3 7 12 = -I := by
  rw [s1D, eta8Inv, Nat.cast_ofNat,
    show ((7 : ℤ) * 3) = 21 by norm_num, quadGaussSum_twelve_twentyOne,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_4_7_12 : s1D 4 7 12 = (1 + I) / 2 := by
  rw [s1D, eta8Inv, Nat.cast_ofNat,
    show ((7 : ℤ) * 4) = 28 by norm_num, quadGaussSum_twelve_twentyEight,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_12_7_12 : s1D 12 7 12 = (1 - I) / 2 := by
  rw [s1D, eta8Inv, Nat.cast_ofNat,
    show ((7 : ℤ) * 12) = 84 by norm_num, quadGaussSum_twelve_eightyFour,
    show ((12 : ℕ) : ℝ) = 12 by norm_num, sqrt_twelve_eqC,
    show (2 * (12 : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]; rw [sqrt_two_sqC, sqrt_three_sqC]; ring

private lemma s1D_1_16 : s1D 1 1 16 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_sixteen_one,
    show ((16 : ℕ) : ℝ) = 16 by norm_num, sqrt_sixteen_eqC,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_16 : s1D 3 1 16 = -I / Real.sqrt 3 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_sixteen_three,
    show ((16 : ℕ) : ℝ) = 16 by norm_num, sqrt_sixteen_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_4_16 : s1D 4 1 16 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_sixteen_four,
    show ((16 : ℕ) : ℝ) = 16 by norm_num, sqrt_sixteen_eqC,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_12_16 : s1D 12 1 16 = -I / Real.sqrt 3 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_sixteen_twelve,
    show ((16 : ℕ) : ℝ) = 16 by norm_num, sqrt_sixteen_eqC,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; ring

private lemma s1D_1_24 : s1D 1 1 24 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_twentyFour_one,
    show ((24 : ℕ) : ℝ) = 24 by norm_num, sqrt_twentyFour_eqC, sqrt_six_eqC,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_24 : s1D 3 1 24 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_twentyFour_three,
    show ((24 : ℕ) : ℝ) = 24 by norm_num, sqrt_twentyFour_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_4_24 : s1D 4 1 24 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_twentyFour_four]; simp

private lemma s1D_12_24 : s1D 12 1 24 = 0 := by
  rw [s1D, one_mul, Nat.cast_ofNat, quadGaussSum_twentyFour_twelve]; simp

private lemma s1D_1_48 : s1D 1 1 48 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_one, quadGaussSum_fortyEight_one,
    show ((48 : ℕ) : ℝ) = 48 by norm_num, sqrt_fortyEight_eqC,
    show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_3_48 : s1D 3 1 48 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_fortyEight_three,
    show ((48 : ℕ) : ℝ) = 48 by norm_num, sqrt_fortyEight_eqC,
    show (2 * ((3 : ℕ) : ℝ)) = 6 by norm_num, sqrt_six_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_4_48 : s1D 4 1 48 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_fortyEight_four,
    show ((48 : ℕ) : ℝ) = 48 by norm_num, sqrt_fortyEight_eqC,
    show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num, sqrt_eight_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

private lemma s1D_12_48 : s1D 12 1 48 = 1 := by
  rw [s1D, eta8Inv, one_mul, Nat.cast_ofNat, quadGaussSum_fortyEight_twelve,
    show ((48 : ℕ) : ℝ) = 48 by norm_num, sqrt_fortyEight_eqC,
    show (2 * ((12 : ℕ) : ℝ)) = 24 by norm_num, sqrt_twentyFour_eqC]
  field_simp [sqrt2_ne_zeroC, sqrt3_ne_zeroC]
  rw [sqrt_two_sqC, sqrt_three_sqC]; ring_nf; rw [Complex.I_sq]; norm_num

/-! ### All 18 cusp constant terms (`main.tex:1257-1274`) -/

private lemma phiModForm_eq_ite (a b : ℕ) (hab : Even (a + b)) :
    phiModForm a b hab =
      if ha : Even a then
        ((P1Form.pow (a / 2)).mul (P3Form.pow (b / 2))).mcast (even_add_weight_proof ha hab)
      else
        (P13Form.mul ((P1Form.pow ((a - 1) / 2)).mul (P3Form.pow ((b - 1) / 2)))).mcast
          (odd_add_weight_proof ha hab) := by
  ext z
  rw [phiModForm_apply]
  split_ifs with ha
  · have hb : Even b := (Nat.even_add.mp hab).mp ha
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_pow,
      ModularForm.coe_pow]
    simp only [Pi.pow_apply, P1Form_apply, P3Form_apply,
      show (u + u) / 2 = u by omega, show (v + v) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, ← two_mul u, ← two_mul v]
  · have hao : Odd a := Nat.not_even_iff_odd.mp ha
    have hbo : Odd b := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
    obtain ⟨u, rfl⟩ := hao; obtain ⟨v, rfl⟩ := hbo
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply,
      Pi.mul_apply, ModularForm.coe_pow, ModularForm.coe_pow]
    simp only [Pi.pow_apply, P1Form_apply, P3Form_apply, P13Form_apply,
      show (2 * u + 1 - 1) / 2 = u by omega, show (2 * v + 1 - 1) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, pow_succ', pow_succ']
    ring

private lemma constantTermAt_phiModForm_eq_s1D (a b : ℕ) (hab : Even (a + b)) (γ : SL(2, ℤ))
    {c : ℕ} [NeZero c] (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ (phiModForm a b hab) =
      s1D 1 (γ 0 0) c ^ a * s1D 3 (γ 0 0) c ^ b := by
  rw [phiModForm_eq_ite a b hab]
  exact constantTermAt_general γ (constantTermAt_P1Form_eq_s1D γ hc)
    (constantTermAt_P3Form_eq_s1D γ hc) (constantTermAt_P13Form_eq_s1D γ hc) a b hab

private lemma psi8ModForm_eq_ite (a b : ℕ) (hab : Even (a + b)) :
    psi8ModForm a b hab =
      if ha : Even a then
        ((B1Form.pow (a / 2)).mul (B3Form.pow (b / 2))).mcast (even_add_weight_proof ha hab)
      else
        (B13Form.mul ((B1Form.pow ((a - 1) / 2)).mul (B3Form.pow ((b - 1) / 2)))).mcast
          (odd_add_weight_proof ha hab) := by
  ext z
  rw [psi8ModForm_apply]
  split_ifs with ha
  · have hb : Even b := (Nat.even_add.mp hab).mp ha
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_pow,
      ModularForm.coe_pow]
    simp only [Pi.pow_apply, B1Form_apply, B3Form_apply,
      show (u + u) / 2 = u by omega, show (v + v) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, ← two_mul u, ← two_mul v]
  · have hao : Odd a := Nat.not_even_iff_odd.mp ha
    have hbo : Odd b := Nat.not_even_iff_odd.mp (fun hb ↦ ha ((Nat.even_add.mp hab).mpr hb))
    obtain ⟨u, rfl⟩ := hao; obtain ⟨v, rfl⟩ := hbo
    rw [ModularForm.mcast_apply, ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply,
      Pi.mul_apply, ModularForm.coe_pow, ModularForm.coe_pow]
    simp only [Pi.pow_apply, B1Form_apply, B3Form_apply, B13Form_apply,
      show (2 * u + 1 - 1) / 2 = u by omega, show (2 * v + 1 - 1) / 2 = v by omega]
    rw [← pow_mul, ← pow_mul, pow_succ', pow_succ']
    ring

private lemma constantTermAt_psi8ModForm_eq_s1D (a b : ℕ) (hab : Even (a + b)) (γ : SL(2, ℤ))
    {c : ℕ} [NeZero c] (hc : γ 1 0 = (c : ℤ)) :
    ModularForm.constantTermAt γ (psi8ModForm a b hab) =
      ((s1D 1 (γ 0 0) c - s1D 4 (γ 0 0) c) / 2) ^ a *
        ((s1D 3 (γ 0 0) c - s1D 12 (γ 0 0) c) / 2) ^ b := by
  rw [psi8ModForm_eq_ite a b hab]
  exact constantTermAt_general γ (constantTermAt_B1Form_eq_s1D γ hc)
    (constantTermAt_B3Form_eq_s1D γ hc) (constantTermAt_B13Form_eq_s1D γ hc) a b hab

private lemma zero_pow_add_pos {a b : ℕ} (hab_pos : 0 < a + b) :
    (0 : ℂ) ^ a * (0 : ℂ) ^ b = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 0 < b := by omega
    rw [zero_pow hb.ne', mul_zero]
  · rw [zero_pow ha.ne', zero_mul]

private lemma one_sub_I_sq : ((1 - I : ℂ) / 2) ^ 2 = -I / 2 := by
  rw [div_pow, sub_sq, Complex.I_sq]; ring

private lemma cpow_neg_one_half_pow {a b : ℕ} (hab : Even (a + b)) :
    (I : ℂ) ^ (a + b) = (-1 : ℂ) ^ ((a + b) / 2) := by
  obtain ⟨m, hm⟩ := hab
  have h1 : (a + b) / 2 = m := by omega
  have h2 : a + b = 2 * m := by omega
  rw [h1, h2, pow_mul, Complex.I_sq]

private lemma neg_I_pow_even {a b : ℕ} (hab : Even (a + b)) :
    (-I : ℂ) ^ (a + b) = (-1 : ℂ) ^ ((a + b) / 2) := by
  obtain ⟨m, hm⟩ := hab
  have h1 : (a + b) / 2 = m := by omega
  have h2 : a + b = 2 * m := by omega
  rw [h1, h2, pow_mul, neg_sq, Complex.I_sq]

private lemma neg_I_div_two_pow_even {a b : ℕ} (hab : Even (a + b)) :
    ((1 - I : ℂ) / 2) ^ (a + b) = (-I / 2) ^ ((a + b) / 2) := by
  obtain ⟨m, hm⟩ := hab
  have h1 : (a + b) / 2 = m := by omega
  have h2 : a + b = 2 * m := by omega
  rw [h1, h2, pow_mul, one_sub_I_sq]

private lemma neg_one_pow_add_three_mul {a b : ℕ} (hab : Even (a + b)) :
    (-1 : ℂ) ^ ((a + 3 * b) / 2) = (-1 : ℂ) ^ ((a + b) / 2) * (-1 : ℂ) ^ b := by
  obtain ⟨m, hm⟩ := hab
  rw [show (a + 3 * b) / 2 = m + b by omega, show (a + b) / 2 = m by omega, pow_add]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (hab : Even (a + b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  obtain ⟨m, hm⟩ := hab
  have hsq : (-1 : ℂ) ^ (a + b) = 1 := by
    rw [show a + b = 2 * m by omega, pow_mul, show (-1 : ℂ) ^ 2 = 1 by ring, one_pow]
  have hbb : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b = 1 := by
    rw [← pow_two, ← pow_mul, show b * 2 = 2 * b by ring, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by ring, one_pow]
  calc (-1 : ℂ) ^ a = (-1 : ℂ) ^ a * ((-1 : ℂ) ^ b * (-1 : ℂ) ^ b) := by
        rw [hbb, mul_one]
    _ = (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ b := by rw [pow_add]; ring
    _ = (-1 : ℂ) ^ b := by rw [hsq, one_mul]

/-- Cusp constant term of `phiModForm` at `1/1` (`main.tex:1257`). -/
theorem constantTermAt_phiModForm_one_one {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 1) (phiModForm a b hab) =
      (-I / 2) ^ ((a + b) / 2) * (1 / (Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 1) (cuspMat1_one_zero 1),
    cuspMat1_zero_zero, s1D_1_1, s1D_3_1,
    show (1 - I : ℂ) / (2 * Real.sqrt 3) = ((1 - I) / 2) * (1 / Real.sqrt 3) by ring,
    mul_pow, ← mul_assoc, ← pow_add, neg_I_div_two_pow_even hab]

/-- Cusp constant term of `phiModForm` at `1/2` (`main.tex:1258`). -/
theorem constantTermAt_phiModForm_one_two {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 2) (phiModForm a b hab) = 0 := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 2) (cuspMat1_one_zero 2),
    cuspMat1_zero_zero, s1D_1_2, s1D_3_2]
  exact zero_pow_add_pos hab_pos

/-- Cusp constant term of `phiModForm` at `1/3` (`main.tex:1259`). -/
theorem constantTermAt_phiModForm_one_three {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 3) (phiModForm a b hab) =
      I ^ a * (-I / 2) ^ ((a + b) / 2) := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 3) (cuspMat1_one_zero 3),
    cuspMat1_zero_zero, s1D_1_3, s1D_3_3]
  have h13 : (1 + I : ℂ) / 2 = I * ((1 - I) / 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h13, mul_pow, mul_assoc, ← pow_add, neg_I_div_two_pow_even hab]

/-- Cusp constant term of `phiModForm` at `1/4` (`main.tex:1260`). -/
theorem constantTermAt_phiModForm_one_four {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 4) (phiModForm a b hab) =
      (1 / (I * Real.sqrt 3)) ^ b := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 4) (cuspMat1_one_zero 4),
    cuspMat1_zero_zero, s1D_1_4, s1D_3_4, one_pow, one_mul]
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  congr 1
  field_simp [hr3, hI]
  rw [Complex.I_sq]; ring

/-- Cusp constant term of `phiModForm` at `1/6` (`main.tex:1261`). -/
theorem constantTermAt_phiModForm_one_six {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 6) (phiModForm a b hab) = 0 := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 6) (cuspMat1_one_zero 6),
    cuspMat1_zero_zero, s1D_1_6, s1D_3_6]
  exact zero_pow_add_pos hab_pos

/-- Cusp constant term of `phiModForm` at `1/12` (`main.tex:1262`). -/
theorem constantTermAt_phiModForm_one_twelve {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 12) (phiModForm a b hab) = 1 := by
  rw [constantTermAt_phiModForm_eq_s1D a b hab (cuspMat1 12) (cuspMat1_one_zero 12),
    cuspMat1_zero_zero, s1D_1_12, s1D_3_12, one_pow, one_pow, one_mul]

/-- Cusp constant term of `psi8ModForm` at `1/1` (`main.tex:1263`). -/
theorem constantTermAt_psi8ModForm_one_one {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 1) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * ((1 + I) / 8) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 1) (cuspMat1_one_zero 1),
    cuspMat1_zero_zero, s1D_1_1, s1D_4_1, s1D_3_1, s1D_12_1]
  have hL : ((1 - I : ℂ) / 2 - (1 - I) / 4) / 2 = (-I) * ((1 + I) / 8) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : ((1 - I : ℂ) / (2 * Real.sqrt 3) - (1 - I) / (4 * Real.sqrt 3)) / 2 =
      (-I) * ((1 + I) / 8) * (1 / Real.sqrt 3) := by
    have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
    field_simp [hr3]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow ((-I) * ((1 + I) / 8)), mul_pow (-I), mul_pow (-I),
    show ((-I) ^ a * ((1 + I) / 8) ^ a) * (((-I) ^ b * ((1 + I) / 8) ^ b) *
      (1 / (Real.sqrt 3 : ℂ)) ^ b) =
      (-I) ^ (a + b) * ((1 + I) / 8) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b by
    rw [pow_add, pow_add]; ring, neg_I_pow_even hab]

/-- Cusp constant term of `psi8ModForm` at `1/2` (`main.tex:1264`). -/
theorem constantTermAt_psi8ModForm_one_two {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 2) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * ((1 + I) / (4 * Real.sqrt 2)) ^ (a + b) *
        (1 / (Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 2) (cuspMat1_one_zero 2),
    cuspMat1_zero_zero, s1D_1_2, s1D_4_2, s1D_3_2, s1D_12_2, sqrt_six_eqC]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  have hL : (0 - (1 - I : ℂ) / (2 * Real.sqrt 2)) / 2 = I * ((1 + I) / (4 * Real.sqrt 2)) := by
    field_simp [hr2]
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (0 - (1 - I : ℂ) / (2 * (Real.sqrt 2 * Real.sqrt 3))) / 2 =
      I * ((1 + I) / (4 * Real.sqrt 2)) * (1 / Real.sqrt 3) := by
    field_simp [hr2, hr3]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow (I * ((1 + I) / (4 * Real.sqrt 2))), mul_pow I, mul_pow I,
    show (I ^ a * ((1 + I) / (4 * Real.sqrt 2)) ^ a) *
      ((I ^ b * ((1 + I) / (4 * Real.sqrt 2)) ^ b) * (1 / (Real.sqrt 3 : ℂ)) ^ b) =
      I ^ (a + b) * ((1 + I) / (4 * Real.sqrt 2)) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b by
    rw [pow_add, pow_add]; ring, cpow_neg_one_half_pow hab]

/-- Cusp constant term of `psi8ModForm` at `1/3` (`main.tex:1265`). -/
theorem constantTermAt_psi8ModForm_one_three {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 3) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * ((I - 1) / 8) ^ a * ((I + 1) / 8) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 3) (cuspMat1_one_zero 3),
    cuspMat1_zero_zero, s1D_1_3, s1D_4_3, s1D_3_3, s1D_12_3]
  have hL : ((1 + I : ℂ) / 2 - (1 + I) / 4) / 2 = (-I) * ((I - 1) / 8) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : ((1 - I : ℂ) / 2 - (1 - I) / 4) / 2 = (-I) * ((I + 1) / 8) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow, mul_pow,
    show ((-I) ^ a * ((I - 1) / 8) ^ a) * ((-I) ^ b * ((I + 1) / 8) ^ b) =
      (-I) ^ (a + b) * ((I - 1) / 8) ^ a * ((I + 1) / 8) ^ b by rw [pow_add]; ring,
    neg_I_pow_even hab]

/-- Cusp constant term of `psi8ModForm` at `1/4` (`main.tex:1266`). -/
theorem constantTermAt_psi8ModForm_one_four {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 4) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + 3 * b) / 2) * ((I - 1) / 4) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 4) (cuspMat1_one_zero 4),
    cuspMat1_zero_zero, s1D_1_4, s1D_4_4, s1D_3_4, s1D_12_4]
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  have hL : (1 - (1 - I : ℂ) / 2) / 2 = (-I) * ((I - 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (-I / Real.sqrt 3 - (1 - I) / (2 * Real.sqrt 3)) / 2 =
      I * ((I - 1) / 4) * (1 / Real.sqrt 3) := by
    field_simp [hr3]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow (-I), mul_pow (I * ((I - 1) / 4)), mul_pow I,
    show ((-I) ^ a * ((I - 1) / 4) ^ a) *
      ((I ^ b * ((I - 1) / 4) ^ b) * (1 / (Real.sqrt 3 : ℂ)) ^ b) =
      (-1 : ℂ) ^ a * (I ^ (a + b)) * ((I - 1) / 4) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b by
    rw [pow_add, pow_add, show (-I : ℂ) ^ a = (-1 : ℂ) ^ a * I ^ a by
      rw [neg_eq_neg_one_mul, mul_pow]]; ring,
    cpow_neg_one_half_pow hab, neg_one_pow_add_three_mul hab, neg_one_pow_eq_of_even_add hab,
    mul_comm ((-1 : ℂ) ^ b)]

/-- Cusp constant term of `psi8ModForm` at `3/4` (`main.tex:1267`). -/
theorem constantTermAt_psi8ModForm_three_four {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt cuspMat_3_4 (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + 3 * b) / 2) * ((I - 1) / 4) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab cuspMat_3_4 cuspMat_3_4_one_zero,
    cuspMat_3_4_zero_zero, s1D_1_3_4, s1D_4_3_4, s1D_3_3_4, s1D_12_3_4]
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  have hL : (-I - (1 - I) / 2) / 2 = I * ((I - 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (1 / Real.sqrt 3 - (1 - I) / (2 * Real.sqrt 3)) / 2 =
      (-I) * ((I - 1) / 4) * (1 / Real.sqrt 3) := by
    field_simp [hr3]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow I, mul_pow ((-I) * ((I - 1) / 4)), mul_pow (-I),
    show (I ^ a * ((I - 1) / 4) ^ a) *
      (((-I) ^ b * ((I - 1) / 4) ^ b) * (1 / (Real.sqrt 3 : ℂ)) ^ b) =
      (-1 : ℂ) ^ b * (I ^ (a + b)) * ((I - 1) / 4) ^ (a + b) * (1 / (Real.sqrt 3 : ℂ)) ^ b by
    rw [pow_add, pow_add, show (-I : ℂ) ^ b = (-1 : ℂ) ^ b * I ^ b by
      rw [neg_eq_neg_one_mul, mul_pow]]; ring,
    cpow_neg_one_half_pow hab, neg_one_pow_add_three_mul hab, mul_comm ((-1 : ℂ) ^ b)]

/-- Cusp constant term of `psi8ModForm` at `1/6` (`main.tex:1268`). -/
theorem constantTermAt_psi8ModForm_one_six {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 6) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + 3 * b) / 2) * (Real.sqrt 2 : ℂ) ^ (a + b) *
        ((I - 1) / 8) ^ a * ((I + 1) / 8) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 6) (cuspMat1_one_zero 6),
    cuspMat1_zero_zero, s1D_1_6, s1D_4_6, s1D_3_6, s1D_12_6]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_div_cancel 2 (by norm_num)
  have hL : (0 - -(1 + I) / (2 * Real.sqrt 2)) / 2 =
      (-I) * ((Real.sqrt 2 : ℂ) * ((I - 1) / 8)) := by
    field_simp [hr2]
    rw [sqrt_two_sqC]
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (0 - (1 - I) / (2 * Real.sqrt 2)) / 2 =
      I * ((Real.sqrt 2 : ℂ) * ((I + 1) / 8)) := by
    field_simp [hr2]
    rw [sqrt_two_sqC]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow (-I), mul_pow I, mul_pow (Real.sqrt 2 : ℂ), mul_pow (Real.sqrt 2 : ℂ),
    show ((-I) ^ a * ((Real.sqrt 2 : ℂ) ^ a * ((I - 1) / 8) ^ a)) *
      (I ^ b * ((Real.sqrt 2 : ℂ) ^ b * ((I + 1) / 8) ^ b)) =
      (-1 : ℂ) ^ a * (I ^ (a + b)) * (Real.sqrt 2 : ℂ) ^ (a + b) *
        ((I - 1) / 8) ^ a * ((I + 1) / 8) ^ b by
    rw [pow_add, pow_add, show (-I : ℂ) ^ a = (-1 : ℂ) ^ a * I ^ a by
      rw [neg_eq_neg_one_mul, mul_pow]]; ring,
    cpow_neg_one_half_pow hab, neg_one_pow_add_three_mul hab, neg_one_pow_eq_of_even_add hab,
    mul_comm ((-1 : ℂ) ^ b)]

/-- Cusp constant term of `psi8ModForm` at `1/8` (`main.tex:1269`). -/
theorem constantTermAt_psi8ModForm_one_eight {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 8) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + 3 * b) / 2) * (I / 2) ^ a * (1 / (2 * Real.sqrt 3 : ℂ)) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 8) (cuspMat1_one_zero 8),
    cuspMat1_zero_zero, s1D_1_8, s1D_4_8, s1D_3_8, s1D_12_8, sub_zero, sub_zero]
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_div_cancel 3 (by norm_num)
  have hL : (1 / 2 : ℂ) = (-I) * (I / 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (I / Real.sqrt 3) / 2 = I * (1 / (2 * Real.sqrt 3 : ℂ)) := by field_simp [hr3]
  rw [show ((1 : ℂ) / 2) ^ a = ((-I) * (I / 2)) ^ a by rw [hL], hR, mul_pow (-I), mul_pow I,
    show ((-I) ^ a * (I / 2) ^ a) * (I ^ b * (1 / (2 * Real.sqrt 3 : ℂ)) ^ b) =
      (-1 : ℂ) ^ a * (I ^ (a + b)) * (I / 2) ^ a * (1 / (2 * Real.sqrt 3 : ℂ)) ^ b by
    rw [pow_add, show (-I : ℂ) ^ a = (-1 : ℂ) ^ a * I ^ a by
      rw [neg_eq_neg_one_mul, mul_pow]]; ring,
    cpow_neg_one_half_pow hab, neg_one_pow_add_three_mul hab, neg_one_pow_eq_of_even_add hab,
    mul_comm ((-1 : ℂ) ^ b)]

/-- Cusp constant term of `psi8ModForm` at `1/12` (`main.tex:1270`). -/
theorem constantTermAt_psi8ModForm_one_twelve {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 12) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * ((I + 1) / 4) ^ a * ((I - 1) / 4) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 12) (cuspMat1_one_zero 12),
    cuspMat1_zero_zero, s1D_1_12, s1D_4_12, s1D_3_12, s1D_12_12]
  have hL : (1 - (1 + I : ℂ) / 2) / 2 = (-I) * ((I + 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (1 - (1 - I : ℂ) / 2) / 2 = (-I) * ((I - 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow, mul_pow,
    show ((-I) ^ a * ((I + 1) / 4) ^ a) * ((-I) ^ b * ((I - 1) / 4) ^ b) =
      (-I) ^ (a + b) * ((I + 1) / 4) ^ a * ((I - 1) / 4) ^ b by rw [pow_add]; ring,
    neg_I_pow_even hab]

/-- Cusp constant term of `psi8ModForm` at `7/12` (`main.tex:1271`). -/
theorem constantTermAt_psi8ModForm_seven_twelve {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt cuspMat_7_12 (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * ((I + 1) / 4) ^ a * ((I - 1) / 4) ^ b := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab cuspMat_7_12 cuspMat_7_12_one_zero,
    cuspMat_7_12_zero_zero, s1D_1_7_12, s1D_4_7_12, s1D_3_7_12, s1D_12_7_12]
  have hL : (I - (1 + I : ℂ) / 2) / 2 = I * ((I + 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hR : (-I - (1 - I : ℂ) / 2) / 2 = I * ((I - 1) / 4) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hL, hR, mul_pow, mul_pow,
    show (I ^ a * ((I + 1) / 4) ^ a) * (I ^ b * ((I - 1) / 4) ^ b) =
      I ^ (a + b) * ((I + 1) / 4) ^ a * ((I - 1) / 4) ^ b by rw [pow_add]; ring,
    cpow_neg_one_half_pow hab]

/-- Cusp constant term of `psi8ModForm` at `1/16` (`main.tex:1272`). -/
theorem constantTermAt_psi8ModForm_one_sixteen {a b : ℕ} (hab_pos : 0 < a + b)
    (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 16) (psi8ModForm a b hab) = 0 := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 16) (cuspMat1_one_zero 16),
    cuspMat1_zero_zero, s1D_1_16, s1D_4_16, s1D_3_16, s1D_12_16, sub_self, sub_self,
    show (0 : ℂ) / 2 = 0 by ring]
  exact zero_pow_add_pos hab_pos

/-- Cusp constant term of `psi8ModForm` at `1/24` (`main.tex:1273`). -/
theorem constantTermAt_psi8ModForm_one_twentyFour {a b : ℕ} (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 24) (psi8ModForm a b hab) =
      (-1 : ℂ) ^ ((a + b) / 2) * (I / 2) ^ (a + b) := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 24) (cuspMat1_one_zero 24),
    cuspMat1_zero_zero, s1D_1_24, s1D_4_24, s1D_3_24, s1D_12_24, sub_zero]
  have h1 : (1 / 2 : ℂ) = (-I) * (I / 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [show (1 / 2 : ℂ) ^ a = ((-I) * (I / 2)) ^ a by rw [h1],
    show (1 / 2 : ℂ) ^ b = ((-I) * (I / 2)) ^ b by rw [h1],
    mul_pow, mul_pow,
    show ((-I) ^ a * (I / 2) ^ a) * ((-I) ^ b * (I / 2) ^ b) =
      (-I) ^ (a + b) * (I / 2) ^ (a + b) by rw [pow_add, pow_add]; ring,
    neg_I_pow_even hab]

/-- Cusp constant term of `psi8ModForm` at `1/48` (`main.tex:1274`). -/
theorem constantTermAt_psi8ModForm_one_fortyEight {a b : ℕ} (hab_pos : 0 < a + b)
    (hab : Even (a + b)) :
    ModularForm.constantTermAt (cuspMat1 48) (psi8ModForm a b hab) = 0 := by
  rw [constantTermAt_psi8ModForm_eq_s1D a b hab (cuspMat1 48) (cuspMat1_one_zero 48),
    cuspMat1_zero_zero, s1D_1_48, s1D_4_48, s1D_3_48, s1D_12_48, sub_self,
    show (0 : ℂ) / 2 = 0 by ring]
  exact zero_pow_add_pos hab_pos

end Papers.arxiv_2107_00787
