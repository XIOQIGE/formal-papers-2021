module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Matos, Bruno Mera, José M. Mourão,
   Paulo D. Mourão, João P. Nunes, "Laughlin States Change Under Large Geometry Deformations and
   Imaginary Time Hamiltonian Dynamics", arXiv:2107.11360, https://arxiv.org/abs/2107.11360,
   DOI: https://doi.org/10.1007/s00220-022-04590-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11360.LaughlinCoeffs

/-!
# Asymptotic Peak Ratios and Large-$N_e$ Dominance for Laughlin States

Exact few-particle asymptotic density peak ratios, certified rational enclosures, extremal uniform
and bunched states, sphere–plane squaring law, and large-$N_e$ super-exponential dominance for
fractional quantum Hall Laughlin states under imaginary-time geometric evolution on the sphere and
the plane, formalizing Matos–Mera–Mourão–Mourão–Nunes (`arXiv:2107.11360`).

## Main declarations

- `asymptoticPeakRatio_sphere_two_zero_one`, `asymptoticPeakRatio_sphere_two_zero_one_bounds`,
  `asymptoticPeakRatio_plane_two_zero_one`, `asymptoticPeakRatio_plane_two_zero_one_bounds`,
  `asymptoticPeakRatio_sphere_three_zero_one`, `asymptoticPeakRatio_sphere_three_zero_one_bounds`,
  `asymptoticPeakRatio_sphere_three_one_two`, `asymptoticPeakRatio_sphere_three_one_two_bounds`,
  `asymptoticPeakRatio_plane_three_zero_one`, `asymptoticPeakRatio_plane_three_zero_one_bounds`,
  `asymptoticPeakRatio_plane_three_one_two`, `asymptoticPeakRatio_plane_three_one_two_bounds`:
  exact closed-form peak-height ratios and certified rational enclosures for $N_e = 2, 3$ at
  $\nu = 1/3$ on the sphere and the plane.
- `uniformLaughlinTuple`, `laughlinCoeff_bunchedExp_cube_sq`,
  `sum_sq_lt_uniformLaughlinTuple_of_laughlinCoeff_ne_zero`,
  `potentialStateFactor_bunchedExp_lt_iff_sphere`, `potentialStateFactor_bunchedExp_lt_iff_plane`,
  `potentialStateFactor_lt_uniformLaughlinTuple_iff_sphere`,
  `potentialStateFactor_lt_uniformLaughlinTuple_iff_plane`,
  `potentialStateFactor_sphere_ratio_eq_plane_sq`, `log_potentialStateFactor_plane_ratio_ge`,
  `log_potentialStateFactor_sphere_ratio_ge`,
  `tendsto_asymptoticStateWeight_plane_ratio_atTop`,
  `tendsto_asymptoticStateWeight_sphere_ratio_atTop`: extremal uniform ($\lambda^m$) and bunched
  ($\lambda^M$) states, strict ordering, sphere–plane squaring law, quadratic log-ratio lower
  bounds, and large-$N_e$ dominance.

## Source correspondence

From `M4N.tex`:
- ``:
  `asymptoticPeakRatio_sphere_two_zero_one`, `asymptoticPeakRatio_sphere_two_zero_one_bounds`,
  `asymptoticPeakRatio_plane_two_zero_one`, `asymptoticPeakRatio_plane_two_zero_one_bounds`,
  `asymptoticPeakRatio_sphere_three_zero_one`, `asymptoticPeakRatio_sphere_three_zero_one_bounds`,
  `asymptoticPeakRatio_sphere_three_one_two`, `asymptoticPeakRatio_sphere_three_one_two_bounds`,
  `asymptoticPeakRatio_plane_three_zero_one`, `asymptoticPeakRatio_plane_three_zero_one_bounds`,
  `asymptoticPeakRatio_plane_three_one_two`, `asymptoticPeakRatio_plane_three_one_two_bounds`,
  `uniformLaughlinTuple`, `laughlinCoeff_bunchedExp_cube_sq`,
  `sum_sq_lt_uniformLaughlinTuple_of_laughlinCoeff_ne_zero`,
  `potentialStateFactor_bunchedExp_lt_iff_sphere`, `potentialStateFactor_bunchedExp_lt_iff_plane`,
  `potentialStateFactor_lt_uniformLaughlinTuple_iff_sphere`,
  `potentialStateFactor_lt_uniformLaughlinTuple_iff_plane`,
  `potentialStateFactor_sphere_ratio_eq_plane_sq`, `log_potentialStateFactor_plane_ratio_ge`,
  `log_potentialStateFactor_sphere_ratio_ge`,
  `tendsto_asymptoticStateWeight_plane_ratio_atTop`,
  `tendsto_asymptoticStateWeight_sphere_ratio_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter
open scoped Nat

namespace Papers.arxiv_2107_11360

/-! ### Exact Few-Particle Peak Ratios and Certified Rational Bounds ($\nu = 1/3$) -/

section FewParticlePeakRatios

private lemma sqrt_bounds_of_sq_lt {x a b : ℝ} (hb : 0 ≤ b)
    (h₁ : a ^ 2 < x) (h₂ : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b :=
  ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg x) (by rwa [Real.sq_sqrt (by nlinarith)]),
   lt_of_pow_lt_pow_left₀ 2 hb (by rwa [Real.sq_sqrt (by nlinarith)])⟩

private lemma sqrt_mul_sqrt_eq {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a * b = c ^ 2 * d) :
    Real.sqrt a * Real.sqrt b = c * Real.sqrt d := by
  rw [← Real.sqrt_mul ha, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma div_bounds_of_bounds {num den n₁ n₂ d₁ d₂ l u : ℝ}
    (hn₁ : n₁ < num) (hn₂ : num < n₂) (hd₁ : d₁ < den) (hd₂ : den < d₂)
    (hd₁_pos : 0 < d₁) (hl_nonneg : 0 ≤ l) (hu_pos : 0 < u)
    (hlow : l * d₂ ≤ n₁) (hhigh : n₂ ≤ u * d₁) :
    l < num / den ∧ num / den < u := by
  have hden_pos : 0 < den := hd₁_pos.trans hd₁
  refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left hd₂.le hl_nonneg).trans_lt (hlow.trans_lt hn₁)
  · exact hn₂.trans_le (hhigh.trans (mul_le_mul_of_nonneg_left hd₁.le hu_pos.le))

private lemma asymptoticPeakHeight_two_three_eq (g : ℝ → ℝ) {N : ℕ} (hN : 4 ≤ N) (k : ℕ) :
    asymptoticPeakHeight g N 2 3 k =
      (if (∃ i, (![0, 3] : Fin 2 → ℕ) i = k) then asymptoticStateWeight g 2 3 ![0, 3] else 0) +
      (if (∃ i, (![1, 2] : Fin 2 → ℕ) i = k) then asymptoticStateWeight g 2 3 ![1, 2] else 0) := by
  rw [asymptoticPeakHeight_eq_of_gt g (N₂ := 4) (fun _ ↦ by omega) (fun _ ↦ by decide) k,
    asymptoticPeakHeight_def, sum_filter,
    sum_strictMonoTuples_two_four _ (fun μ _ h0 ↦ by
      rw [asymptoticStateWeight_eq_zero_of_laughlinCoeff_eq_zero g h0, ite_self])]

private lemma exists_fin_two_iff (μ : Fin 2 → ℕ) (k : ℕ) :
    (∃ i : Fin 2, μ i = k) ↔ μ 0 = k ∨ μ 1 = k :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩

private lemma exists_fin_three_iff (μ : Fin 3 → ℕ) (k : ℕ) :
    (∃ i : Fin 3, μ i = k) ↔ μ 0 = k ∨ μ 1 = k ∨ μ 2 = k :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all,
   fun h ↦ h.elim (⟨0, ·⟩) fun h' ↦ h'.elim (⟨1, ·⟩) (⟨2, ·⟩)⟩

/-- **Exact sphere peak ratio for $N_e = 2, N = 4, \nu = 1/3$**:
$R_{0, 1} = 7^7 / (9 \cdot 3^3 \cdot 5^5) = 823543 / 759375$. -/
theorem asymptoticPeakRatio_sphere_two_zero_one :
    asymptoticPeakRatio (spherePotential 4) 4 2 3 0 1 = 823543 / 759375 := by
  have he0 : Real.exp (2 * spherePotential 4 0) = (343 / 16) * Real.sqrt 7 := by
    simpa only [Nat.cast_zero] using
      exp_two_mul_spherePotential_nat_odd (by decide : 0 < 4) |>.trans (by norm_num; ring)
  have he1 : Real.exp (2 * spherePotential 4 1) = (75 / 16) * (Real.sqrt 3 * Real.sqrt 5) := by
    simpa only [Nat.cast_one] using
      exp_two_mul_spherePotential_nat_odd (by decide : 1 < 4) |>.trans (by norm_num; ring)
  have he2 : Real.exp (2 * spherePotential 4 2) = (75 / 16) * (Real.sqrt 5 * Real.sqrt 3) := by
    simpa only [Nat.cast_ofNat] using
      exp_two_mul_spherePotential_nat_odd (by decide : 2 < 4) |>.trans (by norm_num; ring)
  have he3 : Real.exp (2 * spherePotential 4 3) = (343 / 16) * Real.sqrt 7 := by
    simpa only [Nat.cast_ofNat] using
      exp_two_mul_spherePotential_nat_odd (by decide : 3 < 4) |>.trans (by norm_num; ring)
  have hp0 : asymptoticPeakHeight (spherePotential 4) 4 2 3 0 = 823543 / 256 := by
    rw [asymptoticPeakHeight_two_three_eq _ le_rfl 0]
    simp only [exists_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      asymptoticStateWeight_def, potentialStateFactor_eq_prod, Fin.prod_univ_two,
      laughlinCoeff_two_three_zero_three]
    norm_num [he0, he3]
    trans (343 / 16) ^ 2 * (Real.sqrt 7 * Real.sqrt 7)
    · ring
    · rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hp1 : asymptoticPeakHeight (spherePotential 4) 4 2 3 1 = 759375 / 256 := by
    rw [asymptoticPeakHeight_two_three_eq _ le_rfl 1]
    simp only [exists_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      asymptoticStateWeight_def, potentialStateFactor_eq_prod, Fin.prod_univ_two,
      laughlinCoeff_two_three_one_two]
    norm_num [he1, he2]
    trans 9 * (75 / 16) ^ 2 * (Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt 5 * Real.sqrt 5)
    · ring
    · rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [asymptoticPeakRatio_def, hp0, hp1]
  norm_num

/-- Certified rational enclosure $1.08 < R_{0, 1} < 1.09$ for $N_e = 2$ on the sphere. -/
theorem asymptoticPeakRatio_sphere_two_zero_one_bounds :
    108 / 100 < asymptoticPeakRatio (spherePotential 4) 4 2 3 0 1 ∧
      asymptoticPeakRatio (spherePotential 4) 4 2 3 0 1 < 109 / 100 := by
  rw [asymptoticPeakRatio_sphere_two_zero_one]
  norm_num

/-- **Exact plane peak ratio for $N_e = 2, N \ge 4, \nu = 1/3$**:
$R_{0, 1} = \frac{343}{675}\sqrt{\frac{7}{15}}$. -/
theorem asymptoticPeakRatio_plane_two_zero_one {N : ℕ} (hN : 4 ≤ N) :
    asymptoticPeakRatio planePotential N 2 3 0 1 = (343 / 675) * Real.sqrt (7 / 15) := by
  have hp0 : asymptoticPeakHeight planePotential N 2 3 0 =
      343 * Real.sqrt 7 * Real.exp (-3) := by
    rw [asymptoticPeakHeight_two_three_eq _ hN 0]
    simp only [exists_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      asymptoticStateWeight_def, potentialStateFactor_eq_prod, Fin.prod_univ_two,
      laughlinCoeff_two_three_zero_three, exp_two_mul_planePotential_nat]
    norm_num
  have hp1 : asymptoticPeakHeight planePotential N 2 3 1 =
      675 * Real.sqrt 15 * Real.exp (-3) := by
    rw [asymptoticPeakHeight_two_three_eq _ hN 1]
    simp only [exists_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      asymptoticStateWeight_def, potentialStateFactor_eq_prod, Fin.prod_univ_two,
      laughlinCoeff_two_three_one_two, exp_two_mul_planePotential_nat]
    norm_num
    have hrad := sqrt_mul_sqrt_eq (b := 5) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 1) (show (3 : ℝ) * 5 = 1 ^ 2 * 15 by norm_num)
    have hexp : Real.exp (-1) * Real.exp (-2) = Real.exp (-3) := by
      rw [← Real.exp_add]; norm_num
    trans 675 * (Real.sqrt 3 * Real.sqrt 5) * (Real.exp (-1) * Real.exp (-2))
    · ring
    · rw [hrad, one_mul, hexp]
  rw [asymptoticPeakRatio_def, hp0, hp1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7)]
  have hexp_ne : Real.exp (-3) ≠ 0 := (Real.exp_pos _).ne'
  have h15_ne : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hexp_ne, h15_ne]

/-- Certified rational enclosure $0.34 < R_{0, 1} < 0.35$ for $N_e = 2$ on the plane ($N \ge 4$). -/
theorem asymptoticPeakRatio_plane_two_zero_one_bounds {N : ℕ} (hN : 4 ≤ N) :
    34 / 100 < asymptoticPeakRatio planePotential N 2 3 0 1 ∧
      asymptoticPeakRatio planePotential N 2 3 0 1 < 35 / 100 := by
  rw [asymptoticPeakRatio_plane_two_zero_one hN]
  obtain ⟨h₁, h₂⟩ := sqrt_bounds_of_sq_lt (x := 7 / 15) (a := 683 / 1000) (b := 684 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma asymptoticPeakHeight_three_three_eq (g : ℝ → ℝ) {N : ℕ} (hN : 7 ≤ N) (k : ℕ) :
    asymptoticPeakHeight g N 3 3 k =
      (if (∃ i : Fin 3, ![0, 3, 6] i = k) then asymptoticStateWeight g 3 3 ![0, 3, 6] else 0) +
      (if (∃ i : Fin 3, ![1, 2, 6] i = k) then asymptoticStateWeight g 3 3 ![1, 2, 6] else 0) +
      (if (∃ i : Fin 3, ![0, 4, 5] i = k) then asymptoticStateWeight g 3 3 ![0, 4, 5] else 0) +
      (if (∃ i : Fin 3, ![1, 3, 5] i = k) then asymptoticStateWeight g 3 3 ![1, 3, 5] else 0) +
      (if (∃ i : Fin 3, ![2, 3, 4] i = k) then asymptoticStateWeight g 3 3 ![2, 3, 4] else 0) := by
  rw [asymptoticPeakHeight_eq_of_gt g (N₂ := 7) (fun _ ↦ by omega) (fun _ ↦ by decide) k,
    asymptoticPeakHeight_def, sum_filter,
    sum_strictMonoTuples_three_seven _ (fun μ _ h0 ↦ by
      rw [asymptoticStateWeight_eq_zero_of_laughlinCoeff_eq_zero g h0, ite_self])]

private lemma exp_sphere_seven_evals :
    Real.exp (2 * spherePotential 7 ((0 : ℕ) : ℝ)) = (13 ^ 6 / 128) * Real.sqrt 13 ∧
    Real.exp (2 * spherePotential 7 ((1 : ℕ) : ℝ)) = (3 * 11 ^ 5 / 128) * Real.sqrt 33 ∧
    Real.exp (2 * spherePotential 7 ((2 : ℕ) : ℝ)) = (3 ^ 9 * 5 ^ 2 / 128) * Real.sqrt 5 ∧
    Real.exp (2 * spherePotential 7 ((3 : ℕ) : ℝ)) = 7 ^ 7 / 128 ∧
    Real.exp (2 * spherePotential 7 ((4 : ℕ) : ℝ)) = (3 ^ 9 * 5 ^ 2 / 128) * Real.sqrt 5 ∧
    Real.exp (2 * spherePotential 7 ((5 : ℕ) : ℝ)) = (3 * 11 ^ 5 / 128) * Real.sqrt 33 ∧
    Real.exp (2 * spherePotential 7 ((6 : ℕ) : ℝ)) = (13 ^ 6 / 128) * Real.sqrt 13 := by
  have hs33 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 0 < 7)]; norm_num; ring
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 1 < 7)]; norm_num
    trans (3 * 11 ^ 5 / 128) * (Real.sqrt 3 * Real.sqrt 11); · ring
    rw [hs33]; norm_num
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 2 < 7)]; norm_num [hs9]; ring
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 3 < 7)]; norm_num
    trans (343 * 343) * (Real.sqrt 7 * Real.sqrt 7); · ring
    rw [hs7]; norm_num
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 4 < 7)]; norm_num [hs9]; ring
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 5 < 7)]; norm_num
    trans (3 * 11 ^ 5 / 128) * (Real.sqrt 3 * Real.sqrt 11); · ring
    rw [hs33]; norm_num
  · rw [exp_two_mul_spherePotential_nat_odd (by decide : 6 < 7)]; norm_num; ring

private lemma asymptoticStateWeight_three_eq (g : ℝ → ℝ) (a b c : ℕ) :
    asymptoticStateWeight g 3 3 ![a, b, c] =
      (laughlinCoeff 3 3 ![a, b, c] : ℝ) ^ 2 *
        (Real.exp (2 * g (a : ℝ)) * Real.exp (2 * g (b : ℝ)) * Real.exp (2 * g (c : ℝ))) := by
  rw [asymptoticStateWeight_def, potentialStateFactor_eq_prod, Fin.prod_univ_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma asymptoticPeakHeight_sphere_seven_three :
    asymptoticPeakHeight (spherePotential 7) 7 3 3 0 =
      (7 ^ 7 * 13 ^ 13 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) / 2 ^ 21 ∧
    asymptoticPeakHeight (spherePotential 7) 7 3 3 1 =
      (4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) /
        2 ^ 21 ∧
    asymptoticPeakHeight (spherePotential 7) 7 3 3 2 =
      (3 ^ 20 * 5 ^ 7 * 7 ^ 7 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) / 2 ^ 21 := by
  obtain ⟨he0, he1, he2, he3, he4, he5, he6⟩ := exp_sphere_seven_evals
  have hw036 : asymptoticStateWeight (spherePotential 7) 3 3 ![0, 3, 6] =
      7 ^ 7 * 13 ^ 13 / 2 ^ 21 := by
    rw [asymptoticStateWeight_three_eq, laughlinCoeff_three_three_zero_three_six, he0, he3, he6,
      Int.cast_one]
    trans (7 ^ 7 * 13 ^ 12 / 2 ^ 21) * (Real.sqrt 13 * Real.sqrt 13); · ring
    rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hw126 : asymptoticStateWeight (spherePotential 7) 3 3 ![1, 2, 6] =
      3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145 / 2 ^ 21 := by
    rw [asymptoticStateWeight_three_eq, laughlinCoeff_three_three_one_two_six, he1, he2, he6,
      Int.cast_neg, Int.cast_ofNat]
    trans (3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 / 2 ^ 21) *
        ((Real.sqrt 33 * Real.sqrt 5) * Real.sqrt 13); · ring
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num; ring
  have hw045 : asymptoticStateWeight (spherePotential 7) 3 3 ![0, 4, 5] =
      3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145 / 2 ^ 21 := by
    rw [asymptoticStateWeight_three_eq, laughlinCoeff_three_three_zero_four_five, he0, he4, he5,
      Int.cast_neg, Int.cast_ofNat]
    trans (3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 / 2 ^ 21) *
        ((Real.sqrt 13 * Real.sqrt 5) * Real.sqrt 33); · ring
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num; ring
  have hw135 : asymptoticStateWeight (spherePotential 7) 3 3 ![1, 3, 5] =
      4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 / 2 ^ 21 := by
    rw [asymptoticStateWeight_three_eq, laughlinCoeff_three_three_one_three_five, he1, he3, he5,
      Int.cast_ofNat]
    trans (4 * 3 ^ 4 * 7 ^ 7 * 11 ^ 10 / 2 ^ 21) * (Real.sqrt 33 * Real.sqrt 33)
    · ring
    · rw [Real.mul_self_sqrt (by norm_num)]; ring
  have hw234 : asymptoticStateWeight (spherePotential 7) 3 3 ![2, 3, 4] =
      3 ^ 20 * 5 ^ 7 * 7 ^ 7 / 2 ^ 21 := by
    rw [asymptoticStateWeight_three_eq, laughlinCoeff_three_three_two_three_four, he2, he3, he4,
      Int.cast_neg, Int.cast_ofNat]
    trans (3 ^ 20 * 5 ^ 6 * 7 ^ 7 / 2 ^ 21) * (Real.sqrt 5 * Real.sqrt 5)
    · ring
    · rw [Real.mul_self_sqrt (by norm_num)]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [asymptoticPeakHeight_three_three_eq _ le_rfl] <;>
    simp only [exists_fin_three_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hw036, hw045, hw126, hw135, hw234] <;> norm_num <;> ring

/-- **Exact sphere peak ratio $R_{0, 1}$ for $N_e = 3, N = 7, \nu = 1/3$**. -/
theorem asymptoticPeakRatio_sphere_three_zero_one :
    asymptoticPeakRatio (spherePotential 7) 7 3 3 0 1 =
      (7 ^ 7 * 13 ^ 13 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) /
        (4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) := by
  obtain ⟨hp0, hp1, _⟩ := asymptoticPeakHeight_sphere_seven_three
  rw [asymptoticPeakRatio_def, hp0, hp1, div_div_div_cancel_right₀ (by positivity)]

/-- Certified rational enclosure $1.025 < R_{0, 1} < 1.035$ for $N_e = 3$ on the sphere. -/
theorem asymptoticPeakRatio_sphere_three_zero_one_bounds :
    1025 / 1000 < asymptoticPeakRatio (spherePotential 7) 7 3 3 0 1 ∧
      asymptoticPeakRatio (spherePotential 7) 7 3 3 0 1 < 1035 / 1000 := by
  rw [asymptoticPeakRatio_sphere_three_zero_one]
  obtain ⟨h₁, h₂⟩ := sqrt_bounds_of_sq_lt (x := 2145) (a := 4631 / 100) (b := 4632 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact div_bounds_of_bounds
    (n₁ := 7 ^ 7 * 13 ^ 13 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4631 / 100))
    (n₂ := 7 ^ 7 * 13 ^ 13 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4632 / 100))
    (d₁ := 4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4631 / 100))
    (d₂ := 4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4632 / 100))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Exact sphere peak ratio $R_{1, 2}$ for $N_e = 3, N = 7, \nu = 1/3$**. -/
theorem asymptoticPeakRatio_sphere_three_one_two :
    asymptoticPeakRatio (spherePotential 7) 7 3 3 1 2 =
      (4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) /
        (3 ^ 20 * 5 ^ 7 * 7 ^ 7 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * Real.sqrt 2145) := by
  obtain ⟨_, hp1, hp2⟩ := asymptoticPeakHeight_sphere_seven_three
  rw [asymptoticPeakRatio_def, hp1, hp2, div_div_div_cancel_right₀ (by positivity)]

/-- Certified rational enclosure $1.005 < R_{1, 2} < 1.015$ for $N_e = 3$ on the sphere. -/
theorem asymptoticPeakRatio_sphere_three_one_two_bounds :
    1005 / 1000 < asymptoticPeakRatio (spherePotential 7) 7 3 3 1 2 ∧
      asymptoticPeakRatio (spherePotential 7) 7 3 3 1 2 < 1015 / 1000 := by
  rw [asymptoticPeakRatio_sphere_three_one_two]
  obtain ⟨h₁, h₂⟩ := sqrt_bounds_of_sq_lt (x := 2145) (a := 4631 / 100) (b := 4632 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact div_bounds_of_bounds
    (n₁ := 4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4631 / 100))
    (n₂ := 4 * 3 ^ 5 * 7 ^ 7 * 11 ^ 11 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4632 / 100))
    (d₁ := 3 ^ 20 * 5 ^ 7 * 7 ^ 7 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4631 / 100))
    (d₂ := 3 ^ 20 * 5 ^ 7 * 7 ^ 7 + 3 ^ 12 * 5 ^ 2 * 11 ^ 5 * 13 ^ 6 * (4632 / 100))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma asymptoticStateWeight_plane_three_eq (a b c : ℕ)
    (hsum : -(a : ℝ) + -(b : ℝ) + -(c : ℝ) = -9) :
    asymptoticStateWeight planePotential 3 3 ![a, b, c] =
      (laughlinCoeff 3 3 ![a, b, c] : ℝ) ^ 2 *
        ((2 * (a : ℝ) + 1) ^ a * (2 * (b : ℝ) + 1) ^ b * (2 * (c : ℝ) + 1) ^ c) *
        ((Real.sqrt (2 * (a : ℝ) + 1) * Real.sqrt (2 * (b : ℝ) + 1)) *
          Real.sqrt (2 * (c : ℝ) + 1)) * Real.exp (-9) := by
  rw [asymptoticStateWeight_three_eq, exp_two_mul_planePotential_nat,
    exp_two_mul_planePotential_nat, exp_two_mul_planePotential_nat]
  trans (laughlinCoeff 3 3 ![a, b, c] : ℝ) ^ 2 *
      ((2 * (a : ℝ) + 1) ^ a * (2 * (b : ℝ) + 1) ^ b * (2 * (c : ℝ) + 1) ^ c) *
      ((Real.sqrt (2 * (a : ℝ) + 1) * Real.sqrt (2 * (b : ℝ) + 1)) *
        Real.sqrt (2 * (c : ℝ) + 1)) *
      (Real.exp (-(a : ℝ)) * Real.exp (-(b : ℝ)) * Real.exp (-(c : ℝ)))
  · ring
  · rw [← Real.exp_add, ← Real.exp_add, hsum]

private lemma asymptoticPeakHeight_plane_three {N : ℕ} (hN : 7 ≤ N) :
    asymptoticPeakHeight planePotential N 3 3 0 =
      (7 ^ 3 * 13 ^ 6 * Real.sqrt 91 + 3 ^ 11 * 11 ^ 5 * Real.sqrt 11) * Real.exp (-9) ∧
    asymptoticPeakHeight planePotential N 3 3 1 =
      (3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * Real.sqrt 231) *
        Real.exp (-9) ∧
    asymptoticPeakHeight planePotential N 3 3 2 =
      (3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 + 3 ^ 11 * 5 ^ 4 * 7 ^ 3 * Real.sqrt 35) *
        Real.exp (-9) := by
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw036 : asymptoticStateWeight planePotential 3 3 ![0, 3, 6] =
      7 ^ 3 * 13 ^ 6 * Real.sqrt 91 * Real.exp (-9) := by
    rw [asymptoticStateWeight_plane_three_eq 0 3 6 (by norm_num),
      laughlinCoeff_three_three_zero_three_six, ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by norm_num)]; norm_num
  have hw045 : asymptoticStateWeight planePotential 3 3 ![0, 4, 5] =
      3 ^ 11 * 11 ^ 5 * Real.sqrt 11 * Real.exp (-9) := by
    rw [asymptoticStateWeight_plane_three_eq 0 4 5 (by norm_num),
      laughlinCoeff_three_three_zero_four_five]; norm_num [hs9]; ring
  have hw126 : asymptoticStateWeight planePotential 3 3 ![1, 2, 6] =
      3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 * Real.exp (-9) := by
    rw [asymptoticStateWeight_plane_three_eq 1 2 6 (by norm_num),
      laughlinCoeff_three_three_one_two_six, ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by norm_num)]; norm_num
  have hw135 : asymptoticStateWeight planePotential 3 3 ![1, 3, 5] =
      4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * Real.sqrt 231 * Real.exp (-9) := by
    rw [asymptoticStateWeight_plane_three_eq 1 3 5 (by norm_num),
      laughlinCoeff_three_three_one_three_five, ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by norm_num)]; norm_num
  have hw234 : asymptoticStateWeight planePotential 3 3 ![2, 3, 4] =
      3 ^ 11 * 5 ^ 4 * 7 ^ 3 * Real.sqrt 35 * Real.exp (-9) := by
    rw [asymptoticStateWeight_plane_three_eq 2 3 4 (by norm_num),
      laughlinCoeff_three_three_two_three_four, ← Real.sqrt_mul (by norm_num)]; norm_num [hs9]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [asymptoticPeakHeight_three_three_eq _ hN] <;>
    simp only [exists_fin_three_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hw036, hw045, hw126, hw135, hw234] <;> norm_num <;> ring

/-- **Exact plane peak ratio $R_{0, 1}$ for $N_e = 3, N \ge 7, \nu = 1/3$**. -/
theorem asymptoticPeakRatio_plane_three_zero_one {N : ℕ} (hN : 7 ≤ N) :
    asymptoticPeakRatio planePotential N 3 3 0 1 =
      (7 ^ 3 * 13 ^ 6 * Real.sqrt 91 + 3 ^ 11 * 11 ^ 5 * Real.sqrt 11) /
        (3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * Real.sqrt 231) := by
  obtain ⟨hp0, hp1, _⟩ := asymptoticPeakHeight_plane_three hN
  rw [asymptoticPeakRatio_def, hp0, hp1, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Certified rational enclosure $0.805 < R_{0, 1} < 0.815$ for $N_e = 3$ on the plane
($N \ge 7$). -/
theorem asymptoticPeakRatio_plane_three_zero_one_bounds {N : ℕ} (hN : 7 ≤ N) :
    805 / 1000 < asymptoticPeakRatio planePotential N 3 3 0 1 ∧
      asymptoticPeakRatio planePotential N 3 3 0 1 < 815 / 1000 := by
  rw [asymptoticPeakRatio_plane_three_zero_one hN]
  obtain ⟨h91₁, h91₂⟩ := sqrt_bounds_of_sq_lt (x := 91) (a := 953 / 100) (b := 954 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h11₁, h11₂⟩ := sqrt_bounds_of_sq_lt (x := 11) (a := 331 / 100) (b := 332 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h195₁, h195₂⟩ := sqrt_bounds_of_sq_lt (x := 195) (a := 1396 / 100) (b := 1397 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h231₁, h231₂⟩ := sqrt_bounds_of_sq_lt (x := 231) (a := 1519 / 100) (b := 1520 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact div_bounds_of_bounds
    (n₁ := 7 ^ 3 * 13 ^ 6 * (953 / 100) + 3 ^ 11 * 11 ^ 5 * (331 / 100))
    (n₂ := 7 ^ 3 * 13 ^ 6 * (954 / 100) + 3 ^ 11 * 11 ^ 5 * (332 / 100))
    (d₁ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1396 / 100) + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * (1519 / 100))
    (d₂ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1397 / 100) + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * (1520 / 100))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Exact plane peak ratio $R_{1, 2}$ for $N_e = 3, N \ge 7, \nu = 1/3$**. -/
theorem asymptoticPeakRatio_plane_three_one_two {N : ℕ} (hN : 7 ≤ N) :
    asymptoticPeakRatio planePotential N 3 3 1 2 =
      (3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * Real.sqrt 231) /
        (3 ^ 3 * 5 ^ 2 * 13 ^ 6 * Real.sqrt 195 + 3 ^ 11 * 5 ^ 4 * 7 ^ 3 * Real.sqrt 35) := by
  obtain ⟨_, hp1, hp2⟩ := asymptoticPeakHeight_plane_three hN
  rw [asymptoticPeakRatio_def, hp1, hp2, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Certified rational enclosure $0.495 < R_{1, 2} < 0.505$ for $N_e = 3$ on the plane
($N \ge 7$). -/
theorem asymptoticPeakRatio_plane_three_one_two_bounds {N : ℕ} (hN : 7 ≤ N) :
    495 / 1000 < asymptoticPeakRatio planePotential N 3 3 1 2 ∧
      asymptoticPeakRatio planePotential N 3 3 1 2 < 505 / 1000 := by
  rw [asymptoticPeakRatio_plane_three_one_two hN]
  obtain ⟨h195₁, h195₂⟩ := sqrt_bounds_of_sq_lt (x := 195) (a := 1396 / 100) (b := 1397 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h231₁, h231₂⟩ := sqrt_bounds_of_sq_lt (x := 231) (a := 1519 / 100) (b := 1520 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h35₁, h35₂⟩ := sqrt_bounds_of_sq_lt (x := 35) (a := 591 / 100) (b := 592 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact div_bounds_of_bounds
    (n₁ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1396 / 100) + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * (1519 / 100))
    (n₂ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1397 / 100) + 4 * 3 ^ 3 * 7 ^ 3 * 11 ^ 5 * (1520 / 100))
    (d₁ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1396 / 100) + 3 ^ 11 * 5 ^ 4 * 7 ^ 3 * (591 / 100))
    (d₂ := 3 ^ 3 * 5 ^ 2 * 13 ^ 6 * (1397 / 100) + 3 ^ 11 * 5 ^ 4 * 7 ^ 3 * (592 / 100))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end FewParticlePeakRatios

/-! ### Extremal Exponents, Potential Ordering, Squaring Law, and Large-$N_e$ Dominance -/

section LargeParticleDominance

/-- The uniform Laughlin exponent tuple $\lambda^m = (0, m, 2 m, \dots, m (N_e - 1))$. -/
def uniformLaughlinTuple (m N_e : ℕ) (i : Fin N_e) : ℕ := m * (i : ℕ)

theorem uniformLaughlinTuple_def (m N_e : ℕ) (i : Fin N_e) :
    uniformLaughlinTuple m N_e i = m * (i : ℕ) := (rfl)

@[simp, grind =]
theorem uniformLaughlinTuple_apply (m N_e : ℕ) (i : Fin N_e) :
    uniformLaughlinTuple m N_e i = m * (i : ℕ) := (rfl)

/-- For `0 < m`, `uniformLaughlinTuple m N_e` is strictly increasing. -/
theorem strictMono_uniformLaughlinTuple {m : ℕ} (hm : 0 < m) (N_e : ℕ) :
    StrictMono (uniformLaughlinTuple m N_e) :=
  fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_left hij hm

/-- Unit Slater coefficient `laughlinCoeff N_e m (uniformLaughlinTuple m N_e) = 1`. -/
@[simp, grind =]
theorem laughlinCoeff_uniformLaughlinTuple (N_e m : ℕ) :
    laughlinCoeff N_e m (uniformLaughlinTuple m N_e) = 1 := by
  rw [laughlinCoeff_def]
  exact MvPolynomial.coeff_vandermondePoly_pow_uniform N_e m ℤ

private lemma doubleFactorial_pos_all (n : ℕ) : 0 < n‼ := by
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · simp
    · simp
    · rw [Nat.doubleFactorial_add_two]
      exact mul_pos (Nat.succ_pos _) (ih m (by omega))

/-- Squared Slater coefficient of the maximally bunched $\nu = 1/3$ state `bunchedExp 2 N_e`:
$|a_{\lambda^M}|^2 = ((2 N_e - 1)‼)^2$. -/
theorem laughlinCoeff_bunchedExp_cube_sq (N_e : ℕ) :
    (laughlinCoeff N_e 3 (MvPolynomial.bunchedExp 2 N_e) : ℝ) ^ 2 = ((2 * N_e - 1)‼ : ℝ) ^ 2 := by
  rw [laughlinCoeff_def, MvPolynomial.coeff_vandermondePoly_cube_bunched_int]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Unique quadratic maximization at `uniformLaughlinTuple m N_e`**: for any monotone tuple `μ`
with `laughlinCoeff N_e m μ ≠ 0` and `μ ≠ uniformLaughlinTuple m N_e`,
`∑ i, (μ i : ℝ) ^ 2 < ∑ i, (uniformLaughlinTuple m N_e i : ℝ) ^ 2`. -/
theorem sum_sq_lt_uniformLaughlinTuple_of_laughlinCoeff_ne_zero {N_e m : ℕ} {μ : Fin N_e → ℕ}
    (hmono : Monotone μ) (hcoeff : laughlinCoeff N_e m μ ≠ 0)
    (hne : μ ≠ uniformLaughlinTuple m N_e) :
    ∑ i : Fin N_e, (μ i : ℝ) ^ 2 < ∑ i : Fin N_e, (uniformLaughlinTuple m N_e i : ℝ) ^ 2 := by
  have hsupp : Finsupp.equivFunOnFinite.symm μ ∈
      (MvPolynomial.vandermondePoly N_e ℤ ^ m).support :=
    MvPolynomial.mem_support_iff.mpr (by rwa [← laughlinCoeff_def])
  have hle := MvPolynomial.sum_sq_le_uniform_of_mem_support_vandermondePoly_pow hmono hsupp
  have hne_sq : ∑ i : Fin N_e, (μ i) ^ 2 ≠ ∑ i : Fin N_e, (m * (i : ℕ)) ^ 2 := fun heq ↦
    hne ((MvPolynomial.sum_sq_eq_uniform_iff_of_mem_support_vandermondePoly_pow hmono hsupp).mp heq)
  have hlt_nat : ∑ i : Fin N_e, (μ i) ^ 2 < ∑ i : Fin N_e, (uniformLaughlinTuple m N_e i) ^ 2 :=
    lt_of_le_of_ne hle hne_sq
  exact_mod_cast hlt_nat

private lemma sum_bunchedExp_two_eq (N_e : ℕ) :
    ∑ i : Fin N_e, ((N_e - 1) + (i : ℕ)) = 3 * N_e.choose 2 := by
  rcases N_e with _ | n
  · simp
  · have hdvd : 2 ∣ (n + 1) * n := by simpa using (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hchoose : 2 * (n + 1).choose 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]
    have hid : ∑ i : Fin (n + 1), (i : ℕ) = (n + 1).choose 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (n + 1)]
      simpa [Nat.choose_two_right] using sum_range_id (n + 1)
    simp only [Nat.add_sub_cancel, sum_add_distrib, sum_const, card_fin, smul_eq_mul, hid]
    omega

/-- **Strict minimization of $S(\mu)$ on the sphere at `bunchedExp 2 N_e`** among strictly
increasing tuples of degree `3 * N_e.choose 2` bounded by `N`. -/
theorem potentialStateFactor_bunchedExp_lt_iff_sphere {N N_e : ℕ} {μ : Fin N_e → ℕ}
    (hmono : StrictMono μ) (hsum : ∑ i : Fin N_e, μ i = 3 * N_e.choose 2)
    (hN : ∀ i : Fin N_e, μ i < N) :
    potentialStateFactor (spherePotential N) (MvPolynomial.bunchedExp 2 N_e) <
        potentialStateFactor (spherePotential N) μ ↔
      μ ≠ MvPolynomial.bunchedExp 2 N_e := by
  have hsum' : ∑ i : Fin N_e, μ i = ∑ i : Fin N_e, ((N_e - 1) + (i : ℕ)) :=
    hsum.trans (sum_bunchedExp_two_eq N_e).symm
  have hmem : ∀ i : Fin N_e, (μ i : ℝ) ∈ sphereInterior N := fun i ↦ by
    have hi := intCast_mem_sphereInterior_iff (N := N) (m := (μ i : ℤ)).mpr
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (hN i)⟩
    simpa using hi
  have hkar := Majorization.sum_strictConvexOn_add_val_lt_iff_of_strictMono hmono hsum'
    (strictConvexOn_spherePotential N) hmem
  have hb : (fun i : Fin N_e ↦ (N_e - 1) + (i : ℕ)) = MvPolynomial.bunchedExp 2 N_e := by
    ext i; simp [MvPolynomial.bunchedExp_apply]
  rw [potentialStateFactor_def, potentialStateFactor_def, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ two_pos]
  simpa [hb, MvPolynomial.bunchedExp_apply, Nat.cast_add] using hkar

/-- **Strict minimization of $\tilde{S}(\mu)$ on the plane at `bunchedExp 2 N_e`** among strictly
increasing tuples of degree `3 * N_e.choose 2`. -/
theorem potentialStateFactor_bunchedExp_lt_iff_plane {N_e : ℕ} {μ : Fin N_e → ℕ}
    (hmono : StrictMono μ) (hsum : ∑ i : Fin N_e, μ i = 3 * N_e.choose 2) :
    potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e) <
        potentialStateFactor planePotential μ ↔
      μ ≠ MvPolynomial.bunchedExp 2 N_e := by
  have hsum' : ∑ i : Fin N_e, μ i = ∑ i : Fin N_e, ((N_e - 1) + (i : ℕ)) :=
    hsum.trans (sum_bunchedExp_two_eq N_e).symm
  have hmem : ∀ i : Fin N_e, (μ i : ℝ) ∈ planeInterior := fun i ↦ by
    rw [mem_planeInterior_iff]; linarith [Nat.cast_nonneg (α := ℝ) (μ i)]
  have hkar := Majorization.sum_strictConvexOn_add_val_lt_iff_of_strictMono hmono hsum'
    strictConvexOn_planePotential hmem
  have hb : (fun i : Fin N_e ↦ (N_e - 1) + (i : ℕ)) = MvPolynomial.bunchedExp 2 N_e := by
    ext i; simp [MvPolynomial.bunchedExp_apply]
  rw [potentialStateFactor_def, potentialStateFactor_def, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ two_pos]
  simpa [hb, MvPolynomial.bunchedExp_apply, Nat.cast_add] using hkar

/-- **Strict maximization of $S(\mu)$ on the sphere at `uniformLaughlinTuple m N_e`** among
monotone tuples with `laughlinCoeff N_e m μ ≠ 0` when `0 < N_e → m * (N_e - 1) < N`. -/
theorem potentialStateFactor_lt_uniformLaughlinTuple_iff_sphere {N N_e m : ℕ} {μ : Fin N_e → ℕ}
    (hmono : Monotone μ) (hcoeff : laughlinCoeff N_e m μ ≠ 0)
    (hN : 0 < N_e → m * (N_e - 1) < N) :
    potentialStateFactor (spherePotential N) μ <
        potentialStateFactor (spherePotential N) (uniformLaughlinTuple m N_e) ↔
      μ ≠ uniformLaughlinTuple m N_e := by
  have hsupp : Finsupp.equivFunOnFinite.symm μ ∈
      (MvPolynomial.vandermondePoly N_e ℤ ^ m).support :=
    MvPolynomial.mem_support_iff.mpr (by rwa [← laughlinCoeff_def])
  have hs : ∀ i : Fin N_e, ((m : ℝ) * (i : ℝ)) ∈ sphereInterior N := fun i ↦ by
    have hlt : m * (i : ℕ) < N :=
      (Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt i.isLt)).trans_lt (hN i.pos)
    have hi := intCast_mem_sphereInterior_iff (N := N) (m := ((m * (i : ℕ) : ℕ) : ℤ)).mpr
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hlt⟩
    simpa [Nat.cast_mul] using hi
  have hkar := MvPolynomial.sum_strictConvexOn_lt_uniform_iff_of_mem_support_vandermondePoly_pow
    hmono hsupp (strictConvexOn_spherePotential N) hs
  have hu : (fun i : Fin N_e ↦ m * (i : ℕ)) = uniformLaughlinTuple m N_e := rfl
  rw [potentialStateFactor_def, potentialStateFactor_def, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ two_pos]
  simpa [hu, uniformLaughlinTuple_apply, Nat.cast_mul] using hkar

/-- **Strict maximization of $\tilde{S}(\mu)$ on the plane at `uniformLaughlinTuple m N_e`** among
monotone tuples with `laughlinCoeff N_e m μ ≠ 0`. -/
theorem potentialStateFactor_lt_uniformLaughlinTuple_iff_plane {N_e m : ℕ} {μ : Fin N_e → ℕ}
    (hmono : Monotone μ) (hcoeff : laughlinCoeff N_e m μ ≠ 0) :
    potentialStateFactor planePotential μ <
        potentialStateFactor planePotential (uniformLaughlinTuple m N_e) ↔
      μ ≠ uniformLaughlinTuple m N_e := by
  have hsupp : Finsupp.equivFunOnFinite.symm μ ∈
      (MvPolynomial.vandermondePoly N_e ℤ ^ m).support :=
    MvPolynomial.mem_support_iff.mpr (by rwa [← laughlinCoeff_def])
  have hs : ∀ i : Fin N_e, ((m : ℝ) * (i : ℝ)) ∈ planeInterior := fun i ↦ by
    rw [mem_planeInterior_iff]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) (i : ℕ))]
  have hkar := MvPolynomial.sum_strictConvexOn_lt_uniform_iff_of_mem_support_vandermondePoly_pow
    hmono hsupp strictConvexOn_planePotential hs
  have hu : (fun i : Fin N_e ↦ m * (i : ℕ)) = uniformLaughlinTuple m N_e := rfl
  rw [potentialStateFactor_def, potentialStateFactor_def, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ two_pos]
  simpa [hu, uniformLaughlinTuple_apply, Nat.cast_mul] using hkar

private lemma two_mul_sum_spherePotential_of_rev {N N_e : ℕ} {μ : Fin N_e → ℕ}
    (hrev : ∀ i : Fin N_e, (N : ℝ) - 1 - (μ i : ℝ) = (μ (Fin.rev i) : ℝ)) :
    2 * ∑ i : Fin N_e, spherePotential N (μ i : ℝ) =
      2 * ∑ i : Fin N_e, ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2) := by
  have hterm : ∀ i : Fin N_e, 2 * spherePotential N (μ i : ℝ) =
      ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2) +
        ((μ (Fin.rev i) : ℝ) + 1 / 2) * Real.log ((μ (Fin.rev i) : ℝ) + 1 / 2) := fun i ↦ by
    have hsub : (N : ℝ) - 1 / 2 - (μ i : ℝ) = (μ (Fin.rev i) : ℝ) + 1 / 2 := by
      linarith [hrev i]
    rw [spherePotential_apply, hsub]; ring
  rw [mul_sum, sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib]
  have hcomp : (∑ i : Fin N_e, ((μ (Fin.rev i) : ℝ) + 1 / 2) *
      Real.log ((μ (Fin.rev i) : ℝ) + 1 / 2)) =
      ∑ i : Fin N_e, ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2) :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2))
  rw [hcomp, two_mul]

private lemma two_mul_sum_planePotential_eq {N_e : ℕ} (μ : Fin N_e → ℕ) :
    2 * ∑ i : Fin N_e, planePotential (μ i : ℝ) =
      (∑ i : Fin N_e, ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2)) +
        (Real.log 2 - 1) * (∑ i : Fin N_e, (μ i : ℝ)) + (Real.log 2 / 2) * (N_e : ℝ) := by
  have hterm : ∀ i : Fin N_e, 2 * planePotential (μ i : ℝ) =
      ((μ i : ℝ) + 1 / 2) * Real.log ((μ i : ℝ) + 1 / 2) +
        (Real.log 2 - 1) * (μ i : ℝ) + Real.log 2 / 2 := fun i ↦ by
    have hpos : 0 < (μ i : ℝ) + 1 / 2 := by positivity
    rw [planePotential_def, Real.log_mul two_ne_zero hpos.ne']; ring
  rw [mul_sum, sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_fin, nsmul_eq_mul]
  ring

/-- **Exact sphere–plane squaring identity**: for $N = 3(N_e - 1) + 1$,
$S_{\mathrm{sph}}(\lambda^m) / S_{\mathrm{sph}}(\lambda^M) =
(\tilde{S}_{\mathrm{plane}}(\lambda^m) / \tilde{S}_{\mathrm{plane}}(\lambda^M))^2$. -/
theorem potentialStateFactor_sphere_ratio_eq_plane_sq (N_e : ℕ) :
    potentialStateFactor (spherePotential (3 * (N_e - 1) + 1)) (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor (spherePotential (3 * (N_e - 1) + 1))
          (MvPolynomial.bunchedExp 2 N_e) =
      (potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e)) ^ 2 := by
  set N := 3 * (N_e - 1) + 1
  set u := uniformLaughlinTuple 3 N_e
  set b := MvPolynomial.bunchedExp 2 N_e
  have hrev_cast {μ : Fin N_e → ℕ} (hnat : ∀ i, N - 1 - μ i = μ (Fin.rev i))
      (hle : ∀ i, μ i ≤ N - 1) (i : Fin N_e) : (N : ℝ) - 1 - (μ i : ℝ) = (μ (Fin.rev i) : ℝ) := by
    have hc : ((N - 1 - μ i : ℕ) : ℝ) = (N : ℝ) - 1 - (μ i : ℝ) := by
      rw [Nat.cast_sub (hle i), Nat.cast_sub (by dsimp only [N]; omega), Nat.cast_one]
    linarith [show ((N - 1 - μ i : ℕ) : ℝ) = (μ (Fin.rev i) : ℝ) by exact_mod_cast hnat i]
  have hrev_u := hrev_cast (μ := u)
    (fun i ↦ by
      dsimp only [N, u]; simp only [uniformLaughlinTuple_apply, Fin.val_rev]; have := i.isLt; omega)
    (fun i ↦ by dsimp only [N, u]; simp only [uniformLaughlinTuple_apply]; have := i.isLt; omega)
  have hrev_b := hrev_cast (μ := b)
    (fun i ↦ by
      dsimp only [N, b]; simp only [MvPolynomial.bunchedExp_apply, Fin.val_rev]
      have := i.isLt; omega)
    (fun i ↦ by dsimp only [N, b]; simp only [MvPolynomial.bunchedExp_apply]; have := i.isLt; omega)
  have hsum_eq : (∑ i : Fin N_e, (u i : ℝ)) = ∑ i : Fin N_e, (b i : ℝ) := by
    have hu : ∑ i : Fin N_e, u i = 3 * N_e.choose 2 :=
      sum_eq_of_laughlinCoeff_ne_zero (by rw [laughlinCoeff_uniformLaughlinTuple]; decide)
    have hb : ∑ i : Fin N_e, b i = 3 * N_e.choose 2 := by
      simpa [b, MvPolynomial.bunchedExp_apply] using sum_bunchedExp_two_eq N_e
    exact_mod_cast hu.trans hb.symm
  rw [potentialStateFactor_def, potentialStateFactor_def, potentialStateFactor_def,
    potentialStateFactor_def, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_nat_mul,
    two_mul_sum_spherePotential_of_rev hrev_u, two_mul_sum_spherePotential_of_rev hrev_b,
    two_mul_sum_planePotential_eq u, two_mul_sum_planePotential_eq b, hsum_eq]
  congr 1
  ring

private lemma sum_fin_real_powers (n : ℕ) :
    (∑ i : Fin n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 ∧
      (∑ i : Fin n, (i : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih.1, ih.2, Nat.cast_add, Nat.cast_one]
    exact ⟨by ring, by ring⟩

private lemma sum_sq_uniform_sub_bunched (N_e : ℕ) :
    (∑ i : Fin N_e, ((uniformLaughlinTuple 3 N_e i : ℝ) ^ 2 -
      (MvPolynomial.bunchedExp 2 N_e i : ℝ) ^ 2)) =
      (2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1) := by
  rcases N_e with _ | m
  · simp
  · obtain ⟨hs1, hs2⟩ := sum_fin_real_powers (m + 1)
    have hterm : ∀ i : Fin (m + 1),
        (uniformLaughlinTuple 3 (m + 1) i : ℝ) ^ 2 -
          (MvPolynomial.bunchedExp 2 (m + 1) i : ℝ) ^ 2 =
          8 * (i : ℝ) ^ 2 - 2 * (m : ℝ) * (i : ℝ) - (m : ℝ) ^ 2 := fun i ↦ by
      simp only [uniformLaughlinTuple_apply, MvPolynomial.bunchedExp_apply, Nat.add_sub_cancel,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
      ring
    rw [sum_congr rfl fun i _ ↦ hterm i, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hs1, hs2, sum_const, card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma mem_support_bunchedExp_cube (N_e : ℕ) :
    Finsupp.equivFunOnFinite.symm (MvPolynomial.bunchedExp 2 N_e) ∈
      (MvPolynomial.vandermondePoly N_e ℤ ^ 3).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_vandermondePoly_cube_bunched_int]
  refine mul_ne_zero (pow_ne_zero _ (by decide)) ?_
  exact Nat.cast_ne_zero.mpr (doubleFactorial_pos_all _).ne'

/-- **Quadratic log-ratio lower bound on the plane**: for `1 ≤ N_e`,
$\log(\tilde{S}(\lambda^m) / \tilde{S}(\lambda^M)) \ge \frac{1}{9}(N_e^2 - 1)$. -/
theorem log_potentialStateFactor_plane_ratio_ge {N_e : ℕ} (hNe : 1 ≤ N_e) :
    (1 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1) ≤
      Real.log (potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e)) := by
  set B : ℝ := ((3 * (N_e - 1) : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hs : ∀ i : Fin N_e, ((3 : ℝ) * (i : ℝ)) ∈ Set.Icc 0 B := fun i ↦ by
    refine ⟨by positivity, ?_⟩
    have hle : 3 * (i : ℕ) ≤ 3 * (N_e - 1) := Nat.mul_le_mul_left 3 (Nat.le_sub_one_of_lt i.isLt)
    dsimp only [B]; exact_mod_cast hle
  have hconv := MvPolynomial.sum_convexOn_le_uniform_of_mem_support_vandermondePoly_pow
    (MvPolynomial.strictMono_bunchedExp 2 N_e).monotone (mem_support_bunchedExp_cube N_e)
    (convexOn_two_mul_planePotential_sub_quad hB) hs
  simp only [sum_sub_distrib, ← mul_sum] at hconv
  have hdiff : (1 / (2 * B + 1)) *
      (∑ i : Fin N_e, ((uniformLaughlinTuple 3 N_e i : ℝ) ^ 2 -
        (MvPolynomial.bunchedExp 2 N_e i : ℝ) ^ 2)) ≤
      2 * ∑ i : Fin N_e, planePotential (uniformLaughlinTuple 3 N_e i : ℝ) -
        2 * ∑ i : Fin N_e, planePotential (MvPolynomial.bunchedExp 2 N_e i : ℝ) := by
    have hconv' : 2 * ∑ i : Fin N_e, planePotential (MvPolynomial.bunchedExp 2 N_e i : ℝ) -
        1 / (2 * B + 1) * ∑ i : Fin N_e, (MvPolynomial.bunchedExp 2 N_e i : ℝ) ^ 2 ≤
        2 * ∑ i : Fin N_e, planePotential (uniformLaughlinTuple 3 N_e i : ℝ) -
        1 / (2 * B + 1) * ∑ i : Fin N_e, (uniformLaughlinTuple 3 N_e i : ℝ) ^ 2 := by
      simpa only [uniformLaughlinTuple_apply, Nat.cast_mul, Nat.cast_ofNat] using hconv
    rw [sum_sub_distrib]; linarith
  rw [potentialStateFactor_def, potentialStateFactor_def, ← Real.exp_sub, Real.log_exp]
  refine le_trans ?_ hdiff
  rw [sum_sq_uniform_sub_bunched]
  have hNe_real : (1 : ℝ) ≤ (N_e : ℝ) := Nat.one_le_cast.mpr hNe
  have hB_le : 2 * B + 1 ≤ 6 * (N_e : ℝ) := by
    have hcast : B = 3 * ((N_e : ℝ) - 1) := by
      dsimp only [B]; rw [Nat.cast_mul, Nat.cast_sub hNe, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hB_pos : 0 < 2 * B + 1 := by linarith
  have hsq_nn : 0 ≤ (2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1) :=
    mul_nonneg (by positivity) (by nlinarith)
  calc (1 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1)
      = (1 / (6 * (N_e : ℝ))) * ((2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1)) := by
          field_simp; ring
    _ ≤ (1 / (2 * B + 1)) * ((2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hB_pos hB_le) hsq_nn

/-- **Quadratic log-ratio lower bound on the sphere**: for `1 ≤ N_e` and
`N = 3 * (N_e - 1) + 1`,
$\log(S(\lambda^m) / S(\lambda^M)) \ge \frac{4}{9}(N_e^2 - 1)$. -/
theorem log_potentialStateFactor_sphere_ratio_ge {N_e : ℕ} (hNe : 1 ≤ N_e) :
    (4 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1) ≤
      Real.log (potentialStateFactor (spherePotential (3 * (N_e - 1) + 1))
          (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor (spherePotential (3 * (N_e - 1) + 1))
          (MvPolynomial.bunchedExp 2 N_e)) := by
  set N := 3 * (N_e - 1) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hs : ∀ i : Fin N_e, ((3 : ℝ) * (i : ℝ)) ∈ sphereInterior N := fun i ↦ by
    have hlt : 3 * (i : ℕ) < N := by dsimp only [N]; have := i.isLt; omega
    have hi := intCast_mem_sphereInterior_iff (N := N) (m := ((3 * (i : ℕ) : ℕ) : ℤ)).mpr
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hlt⟩
    simpa [Nat.cast_mul] using hi
  have hconv := MvPolynomial.sum_convexOn_le_uniform_of_mem_support_vandermondePoly_pow
    (MvPolynomial.strictMono_bunchedExp 2 N_e).monotone (mem_support_bunchedExp_cube N_e)
    (convexOn_two_mul_spherePotential_sub_quad hN_pos) hs
  simp only [sum_sub_distrib, ← mul_sum] at hconv
  have hdiff : (2 / (N : ℝ)) *
      (∑ i : Fin N_e, ((uniformLaughlinTuple 3 N_e i : ℝ) ^ 2 -
        (MvPolynomial.bunchedExp 2 N_e i : ℝ) ^ 2)) ≤
      2 * ∑ i : Fin N_e, spherePotential N (uniformLaughlinTuple 3 N_e i : ℝ) -
        2 * ∑ i : Fin N_e, spherePotential N (MvPolynomial.bunchedExp 2 N_e i : ℝ) := by
    have hconv' : 2 * ∑ i : Fin N_e, spherePotential N (MvPolynomial.bunchedExp 2 N_e i : ℝ) -
        2 / (N : ℝ) * ∑ i : Fin N_e, (MvPolynomial.bunchedExp 2 N_e i : ℝ) ^ 2 ≤
        2 * ∑ i : Fin N_e, spherePotential N (uniformLaughlinTuple 3 N_e i : ℝ) -
        2 / (N : ℝ) * ∑ i : Fin N_e, (uniformLaughlinTuple 3 N_e i : ℝ) ^ 2 := by
      simpa only [uniformLaughlinTuple_apply, Nat.cast_mul, Nat.cast_ofNat] using hconv
    rw [sum_sub_distrib]; linarith
  rw [potentialStateFactor_def, potentialStateFactor_def, ← Real.exp_sub, Real.log_exp]
  refine le_trans ?_ hdiff
  rw [sum_sq_uniform_sub_bunched]
  have hNe_real : (1 : ℝ) ≤ (N_e : ℝ) := Nat.one_le_cast.mpr hNe
  have hN_le : (N : ℝ) ≤ 3 * (N_e : ℝ) := by
    have hnat : N ≤ 3 * N_e := by dsimp only [N]; omega
    exact_mod_cast hnat
  have hN_real_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsq_nn : 0 ≤ (2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1) :=
    mul_nonneg (by positivity) (by nlinarith)
  calc (4 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1)
      = (2 / (3 * (N_e : ℝ))) * ((2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1)) := by
          field_simp; ring
    _ ≤ (2 / (N : ℝ)) * ((2 / 3 : ℝ) * (N_e : ℝ) * ((N_e : ℝ) ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_two hN_real_pos hN_le) hsq_nn

private lemma doubleFactorial_odd_le_pow (n : ℕ) : (2 * n - 1)‼ ≤ (2 * n) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have h2m : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [h2m, Nat.doubleFactorial_add_two, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) _))

/-- **Large-$N_e$ super-exponential dominance on the plane**: as $N_e \to \infty$, the full
asymptotic state-weight ratio $|a_{\lambda^m}|^2 \tilde{S}(\lambda^m) /
(|a_{\lambda^M}|^2 \tilde{S}(\lambda^M))$ tends to $+\infty$. -/
theorem tendsto_asymptoticStateWeight_plane_ratio_atTop :
    Tendsto (fun N_e : ℕ ↦
        asymptoticStateWeight planePotential N_e 3 (uniformLaughlinTuple 3 N_e) /
          asymptoticStateWeight planePotential N_e 3 (MvPolynomial.bunchedExp 2 N_e))
      atTop atTop := by
  set C : ℝ := 2 * Real.log 72
  have hlin : Tendsto (fun N_e : ℕ ↦ (1 / 9 : ℝ) * (N_e : ℝ) + (-1 / 9)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 9)).atTop_add
      tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (18 * C + 2))
  refine (eventually_ge_atTop M).mono fun N_e hN_e ↦ ?_
  dsimp only
  have hNe1 : 1 ≤ N_e := by
    have hM1 : 1 < M := by exact_mod_cast (le_max_left 1 (18 * C + 2)).trans_lt hM
    omega
  have hx_gt : 18 * C + 2 < (N_e : ℝ) :=
    ((le_max_right _ _).trans_lt hM).trans_le (Nat.cast_le.mpr hN_e)
  have hdfac_pos : (0 : ℝ) < ((2 * N_e - 1)‼ : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (doubleFactorial_pos_all _)) 2
  have hdfac_le : ((2 * N_e - 1)‼ : ℝ) ^ 2 ≤
      Real.exp ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 + C * (N_e : ℝ)) := by
    have hnat : ((2 * N_e - 1)‼ : ℝ) ≤ (2 * (N_e : ℝ)) ^ N_e := by
      exact_mod_cast doubleFactorial_odd_le_pow N_e
    have hbase : 2 * (N_e : ℝ) ≤ Real.exp (Real.log 72 + (N_e : ℝ) / 36) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 72)]
      linarith [Real.add_one_le_exp ((N_e : ℝ) / 36)]
    calc ((2 * N_e - 1)‼ : ℝ) ^ 2
        ≤ ((2 * (N_e : ℝ)) ^ N_e) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat 2
      _ = (2 * (N_e : ℝ)) ^ (2 * N_e) := by rw [← pow_mul, mul_comm N_e 2]
      _ ≤ (Real.exp (Real.log 72 + (N_e : ℝ) / 36)) ^ (2 * N_e) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 + C * (N_e : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [C]; push_cast; ring
  have hpos : 0 < potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
      potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e) :=
    div_pos (potentialStateFactor_pos _ _) (potentialStateFactor_pos _ _)
  have hS_ge : Real.exp ((1 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1)) ≤
      potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e) := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (log_potentialStateFactor_plane_ratio_ge hNe1)
  rw [asymptoticStateWeight_def, asymptoticStateWeight_def, laughlinCoeff_uniformLaughlinTuple,
    laughlinCoeff_bunchedExp_cube_sq, Int.cast_one, one_pow, one_mul,
    mul_comm (((2 * N_e - 1)‼ : ℝ) ^ 2), ← div_div]
  have hexp_ge : Real.exp ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 - C * (N_e : ℝ) - 1 / 9) ≤
      (potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
        potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e)) /
          ((2 * N_e - 1)‼ : ℝ) ^ 2 := by
    have hsub : (1 / 18 : ℝ) * (N_e : ℝ) ^ 2 - C * (N_e : ℝ) - 1 / 9 =
        (1 / 9 : ℝ) * ((N_e : ℝ) ^ 2 - 1) -
          ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 + C * (N_e : ℝ)) := by ring
    rw [hsub, Real.exp_sub]
    exact div_le_div₀ hpos.le hS_ge hdfac_pos hdfac_le
  have hquad : (1 / 9 : ℝ) * (N_e : ℝ) + (-1 / 9) ≤
      Real.exp ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 - C * (N_e : ℝ) - 1 / 9) := by
    have h1 : (1 / 9 : ℝ) * (N_e : ℝ) + (-1 / 9) ≤
        (1 / 18 : ℝ) * (N_e : ℝ) ^ 2 - C * (N_e : ℝ) - 1 / 9 := by
      have hfactor : (1 / 18 : ℝ) * (N_e : ℝ) - C > 1 / 9 := by linarith
      have hx_pos : (0 : ℝ) < (N_e : ℝ) := Nat.cast_pos.mpr hNe1
      nlinarith
    linarith [Real.add_one_le_exp ((1 / 18 : ℝ) * (N_e : ℝ) ^ 2 - C * (N_e : ℝ) - 1 / 9)]
  exact hquad.trans hexp_ge

/-- **Large-$N_e$ super-exponential dominance on the sphere**: as $N_e \to \infty$ with
$N = 3(N_e - 1) + 1$, the full asymptotic state-weight ratio $|a_{\lambda^m}|^2 S(\lambda^m) /
(|a_{\lambda^M}|^2 S(\lambda^M))$ tends to $+\infty$. -/
theorem tendsto_asymptoticStateWeight_sphere_ratio_atTop :
    Tendsto (fun N_e : ℕ ↦
        asymptoticStateWeight (spherePotential (3 * (N_e - 1) + 1)) N_e 3
            (uniformLaughlinTuple 3 N_e) /
          asymptoticStateWeight (spherePotential (3 * (N_e - 1) + 1)) N_e 3
            (MvPolynomial.bunchedExp 2 N_e))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_asymptoticStateWeight_plane_ratio_atTop
  refine (eventually_ge_atTop 1).mono fun N_e hNe1 ↦ ?_
  dsimp only
  set R_pl := potentialStateFactor planePotential (uniformLaughlinTuple 3 N_e) /
    potentialStateFactor planePotential (MvPolynomial.bunchedExp 2 N_e)
  have hR_pos : 0 < R_pl := div_pos (potentialStateFactor_pos _ _) (potentialStateFactor_pos _ _)
  have hR_ge1 : 1 ≤ R_pl := by
    rw [← Real.exp_log hR_pos]
    refine Real.one_le_exp ?_
    have hNe_real : (1 : ℝ) ≤ (N_e : ℝ) := Nat.one_le_cast.mpr hNe1
    exact le_trans (by nlinarith) (log_potentialStateFactor_plane_ratio_ge hNe1)
  have hdfac_nn : 0 ≤ ((2 * N_e - 1)‼ : ℝ) ^ 2 := sq_nonneg _
  rw [asymptoticStateWeight_def, asymptoticStateWeight_def, asymptoticStateWeight_def,
    asymptoticStateWeight_def, laughlinCoeff_uniformLaughlinTuple,
    laughlinCoeff_bunchedExp_cube_sq, Int.cast_one, one_pow, one_mul, one_mul,
    mul_comm (((2 * N_e - 1)‼ : ℝ) ^ 2), ← div_div,
    mul_comm (((2 * N_e - 1)‼ : ℝ) ^ 2), ← div_div,
    potentialStateFactor_sphere_ratio_eq_plane_sq]
  exact div_le_div_of_nonneg_right (by nlinarith) hdfac_nn

end LargeParticleDominance

end Papers.arxiv_2107_11360
