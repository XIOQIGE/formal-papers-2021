module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nart Shalqini, "N-sociable Heronian
   Triangles", arXiv:2112.05517 (v1), https://arxiv.org/abs/2112.05517. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05517.Defs

/-!
# Classification of Heronian Triangles by Small Area and Perimeter

This module formalizes the exhaustive area and perimeter divisor classifications used in the proof
of **Theorem 3 (`\label{thm3}`, `thepaper.tex:142-149`)** of Nart Shalqini, *$N$-sociable Heronian
Triangles* (`arXiv:2112.05517v1`, Pi Mu Epsilon Journal, Vol. 15, No. 5, pp. 303–309, 2021):

* `no_heronian_perimeter_six`: no Heronian triangle has perimeter $6$.
* `heronian_perimeter_twelve_iff`: $(3, 4, 5)$ is the unique Heronian triangle with perimeter $12$.
* `no_heronian_area_sixteen`, `no_heronian_area_eighteen`, `no_heronian_area_sixtyeight`:
  no Heronian triangle has area $16$, $18$, or $68$.
* `heronian_area_thirtySix_iff`: $(3, 25, 26)$ and $(9, 10, 17)$ are the only Heronian triangles
  with area $36$.
* `heronian_area_fiftyFour_iff`: $(9, 12, 15)$ is the unique Heronian triangle with area $54$.
* `heronian_area_twoHundredFour_iff`: $(17, 25, 26)$ is the unique Heronian triangle with area
  $204$.
* `heronian_area_oneThousandSevenHundredThirtyFour_iff`: $(51, 68, 85)$ is the unique Heronian
  triangle with area $1734$ (while $(3, 865, 866)$ has perimeter $1734$ and area $1224$).
-/

@[expose] public section

namespace Papers.arxiv_2112_05517

open EuclideanGeometry

/-! ### Quadratic-monotone and divisor helpers -/

private theorem not_isSquare_of_lt {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2)
    (A : ℕ) : n ≠ A ^ 2 := by
  rintro rfl
  have hkA : k < A := by
    by_contra h
    have : A ≤ k := by omega
    nlinarith
  have hAk : A < k + 1 := by
    by_contra h
    have : k + 1 ≤ A := by omega
    nlinarith
  omega

private theorem mul_le_mul_of_z_le {x y z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    (x + y + z₁) * x * y * z₁ ≤ (x + y + z₂) * x * y * z₂ := by
  have h1 : (x + y + z₁) * x * y ≤ (x + y + z₂) * x * y := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact Nat.mul_le_mul h1 h

private theorem mul_lt_mul_of_z_lt {x y z₁ z₂ : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : z₁ < z₂) :
    (x + y + z₁) * x * y * z₁ < (x + y + z₂) * x * y * z₂ := by
  have hpos : 0 < (x + y + z₁) * x * y := by positivity
  have h1 : (x + y + z₁) * x * y ≤ (x + y + z₂) * x * y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.mul_lt_mul_of_pos_left h hpos).trans_le (Nat.mul_le_mul_right _ h1)

private theorem eq_of_mul_eq {x y z N : ℕ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (z₀ : ℕ)
    (hsq : (x + y + z) * x * y * z = N)
    (h₀ : (x + y + z₀) * x * y * z₀ = N) : z = z₀ := by
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have : (x + y + z) * x * y * z < (x + y + z₀) * x * y * z₀ := mul_lt_mul_of_z_lt hx1 hy1 hlt
    omega
  · rfl
  · have : (x + y + z₀) * x * y * z₀ < (x + y + z) * x * y * z := mul_lt_mul_of_z_lt hx1 hy1 hgt
    omega

private theorem false_of_mul_between {x y z N : ℕ} (z₀ : ℕ)
    (hsq : (x + y + z) * x * y * z = N)
    (hlt1 : (x + y + z₀) * x * y * z₀ < N)
    (hlt2 : N < (x + y + (z₀ + 1)) * x * y * (z₀ + 1)) : False := by
  by_cases hle : z ≤ z₀
  · have : (x + y + z) * x * y * z ≤ (x + y + z₀) * x * y * z₀ := mul_le_mul_of_z_le hle
    omega
  · have : (x + y + (z₀ + 1)) * x * y * (z₀ + 1) ≤ (x + y + z) * x * y * z :=
      mul_le_mul_of_z_le (by omega)
    omega

private theorem false_of_y_gt {x y z N : ℕ} (hyz : y ≤ z)
    (hsq : (x + y + z) * x * y * z = N)
    (hlt : N < (x + y + y) * x * y * y) : False := by
  have : (x + y + y) * x * y * y ≤ (x + y + z) * x * y * z := mul_le_mul_of_z_le hyz
  omega

private theorem sortedSubs_eq_of_area {H : HeronianTriangle} {A₀ : ℕ} (hA : H.area = A₀) :
    (H.sortedSubA + H.sortedSubB + H.sortedSubC) *
      H.sortedSubA * H.sortedSubB * H.sortedSubC = A₀ ^ 2 := by
  rw [H.sortedSubA_add_sortedSubB_add_sortedSubC, ← hA]
  exact H.semiperimeter_mul_sortedSubs_eq_area_sq

private theorem sortedSubA_four_pow_le {x y z N : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hsq : (x + y + z) * x * y * z = N) : 3 * x ^ 4 ≤ N := by
  have h1 : 3 * x ≤ x + y + z := by omega
  have h2 : 3 * x ^ 4 ≤ (x + y + z) * x * y * z := by
    calc
      3 * x ^ 4 = ((3 * x) * x) * x * x := by ring
      _ ≤ ((x + y + z) * x) * y * z :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hxy)
          (le_trans hxy hyz)
  omega

private theorem sortedSubB_three_pow_le {x y z N : ℕ} (hx : 1 ≤ x) (hyz : y ≤ z)
    (hsq : (x + y + z) * x * y * z = N) : 2 * y ^ 3 ≤ N := by
  have h1 : 2 * y ≤ x + y + z := by omega
  have h1' : 2 * y ≤ (x + y + z) * x := by
    calc
      2 * y = (2 * y) * 1 := by ring
      _ ≤ (x + y + z) * x := Nat.mul_le_mul h1 hx
  have h2 : 2 * y ^ 3 ≤ (x + y + z) * x * y * z := by
    calc
      2 * y ^ 3 = (2 * y) * y * y := by ring
      _ ≤ ((x + y + z) * x) * y * z :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1') hyz
  omega

private theorem le_of_four_pow_le {x K N : ℕ} (h : 3 * x ^ 4 ≤ N) (hK : N < 3 * (K + 1) ^ 4) :
    x ≤ K := by
  by_contra hlt
  have h2 : (K + 1) ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega

private theorem le_of_three_pow_le {y K N : ℕ} (h : 2 * y ^ 3 ≤ N) (hK : N < 2 * (K + 1) ^ 3) :
    y ≤ K := by
  by_contra hlt
  have h2 : (K + 1) ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

private theorem mod_eq_zero_of_mul_dvd {a b N : ℕ} (h : a * b = N) : N % a = 0 :=
  Nat.mod_eq_zero_of_dvd ⟨b, h.symm⟩

/-! ### Perimeter classifications (`p = 6` and `p = 12`) -/

/-- No Heronian triangle has perimeter $6$. -/
theorem no_heronian_perimeter_six (H : HeronianTriangle) : H.perimeter ≠ 6 := by
  intro hp
  have hs : H.semiperimeter = 3 := by
    have := H.two_mul_semiperimeter
    omega
  have hsum := H.sortedSubA_add_sortedSubB_add_sortedSubC
  rw [hs] at hsum
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  have hsq := H.semiperimeter_mul_sortedSubs_eq_area_sq
  rw [hs] at hsq
  have hxyz : H.sortedSubA = 1 ∧ H.sortedSubB = 1 ∧ H.sortedSubC = 1 := by omega
  rw [hxyz.1, hxyz.2.1, hxyz.2.2] at hsq
  exact not_isSquare_of_lt (n := 3 * 1 * 1 * 1) (k := 1) (by decide) (by decide) H.area hsq

/-- $(3, 4, 5)$ is the unique Heronian triangle with perimeter $12$. -/
theorem heronian_perimeter_twelve_iff (H : HeronianTriangle) :
    H.perimeter = 12 ↔ H.AreCongruent triThreeFourFive := by
  constructor
  · intro hp
    have hs : H.semiperimeter = 6 := by
      have := H.two_mul_semiperimeter
      omega
    have hsum := H.sortedSubA_add_sortedSubB_add_sortedSubC
    rw [hs] at hsum
    have hx1 := H.sortedSubA_pos
    have hxy := H.sortedSubA_le_sortedSubB
    have hyz := H.sortedSubB_le_sortedSubC
    have hsq := H.semiperimeter_mul_sortedSubs_eq_area_sq
    rw [hs] at hsq
    rw [H.areCongruent_iff_sortedSubs_eq]
    generalize hx_eq : H.sortedSubA = x at hx1 hxy hsum hsq ⊢
    generalize hy_eq : H.sortedSubB = y at hxy hyz hsum hsq ⊢
    generalize hz_eq : H.sortedSubC = z at hyz hsum hsq ⊢
    have hx2 : x ≤ 2 := by omega
    interval_cases x
    · have hy2 : y ≤ 2 := by omega
      interval_cases y
      · have hz4 : z = 4 := by omega
        subst hz4
        exfalso
        exact not_isSquare_of_lt (n := 6 * 1 * 1 * 4) (k := 4) (by decide) (by decide)
          H.area hsq
      · have hz3 : z = 3 := by omega
        exact ⟨rfl, rfl, hz3⟩
    · have hyz2 : y = 2 ∧ z = 2 := by omega
      rcases hyz2 with ⟨rfl, rfl⟩
      exfalso
      exact not_isSquare_of_lt (n := 6 * 2 * 2 * 2) (k := 6) (by decide) (by decide)
        H.area hsq
  · intro hcong
    rw [hcong.perimeter_eq]
    decide

/-! ### Area classifications (`A = 16, 18, 68, 36, 54, 204, 1734`) -/

private theorem no_heronian_area_of_bounds (H : HeronianTriangle) (A xMax yMax : ℕ)
    (hA : H.area = A)
    (hxMax : 3 * H.sortedSubA ^ 4 ≤ A ^ 2 → H.sortedSubA ≤ xMax)
    (hyMax : 2 * H.sortedSubB ^ 3 ≤ A ^ 2 → H.sortedSubB ≤ yMax)
    (hcontra : ∀ x y z : ℕ, 0 < x → x ≤ y → y ≤ z → x ≤ xMax → y ≤ yMax →
      (x + y + z) * x * y * z = A ^ 2 → A ^ 2 % x = 0 → A ^ 2 % (x * y) = 0 → False) :
    False := by
  have hsq := sortedSubs_eq_of_area hA
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  have hxb := hxMax (sortedSubA_four_pow_le hxy hyz hsq)
  have hyb := hyMax (sortedSubB_three_pow_le hx1 hyz hsq)
  have hmodx : A ^ 2 % H.sortedSubA = 0 := mod_eq_zero_of_mul_dvd
    (show H.sortedSubA * ((H.sortedSubA + H.sortedSubB + H.sortedSubC) * H.sortedSubB *
      H.sortedSubC) = A ^ 2 by linarith)
  have hmody : A ^ 2 % (H.sortedSubA * H.sortedSubB) = 0 := mod_eq_zero_of_mul_dvd
    (show (H.sortedSubA * H.sortedSubB) * ((H.sortedSubA + H.sortedSubB + H.sortedSubC) *
      H.sortedSubC) = A ^ 2 by linarith)
  exact hcontra H.sortedSubA H.sortedSubB H.sortedSubC hx1 hxy hyz hxb hyb hsq hmodx hmody

/-- No Heronian triangle has area $16$. -/
theorem no_heronian_area_sixteen (H : HeronianTriangle) : H.area ≠ 16 := by
  intro hA
  refine no_heronian_area_of_bounds H 16 3 5 hA
    (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
  intro x y z _ _ _ hx3 hy5 hsq hmodx hmody
  interval_cases x <;> norm_num at hmodx
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 15 hsq (by decide) (by decide)
    · exact false_of_mul_between 9 hsq (by decide) (by decide)
    · exact false_of_mul_between 5 hsq (by decide) (by decide)
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 6 hsq (by decide) (by decide)
    · exact false_of_mul_between 3 hsq (by decide) (by decide)

/-- No Heronian triangle has area $18$. -/
theorem no_heronian_area_eighteen (H : HeronianTriangle) : H.area ≠ 18 := by
  intro hA
  refine no_heronian_area_of_bounds H 18 3 5 hA
    (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
  intro x y z _ _ hyz hx3 hy5 hsq hmodx hmody
  interval_cases x <;> norm_num at hmodx
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 17 hsq (by decide) (by decide)
    · exact false_of_mul_between 11 hsq (by decide) (by decide)
    · exact false_of_mul_between 8 hsq (by decide) (by decide)
    · exact false_of_mul_between 6 hsq (by decide) (by decide)
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 7 hsq (by decide) (by decide)
    · exact false_of_mul_between 5 hsq (by decide) (by decide)
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 3 hsq (by decide) (by decide)
    · exact false_of_y_gt hyz hsq (by decide)

/-- No Heronian triangle has area $68$. -/
theorem no_heronian_area_sixtyeight (H : HeronianTriangle) : H.area ≠ 68 := by
  intro hA
  refine no_heronian_area_of_bounds H 68 6 13 hA
    (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
  intro x y z _ _ _ hx6 hy13 hsq hmodx hmody
  interval_cases x <;> norm_num at hmodx
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 67 hsq (by decide) (by decide)
    · exact false_of_mul_between 46 hsq (by decide) (by decide)
    · exact false_of_mul_between 31 hsq (by decide) (by decide)
    · exact false_of_mul_between 19 hsq (by decide) (by decide)
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 32 hsq (by decide) (by decide)
    · exact false_of_mul_between 21 hsq (by decide) (by decide)
    · exact false_of_mul_between 12 hsq (by decide) (by decide)
  · interval_cases y <;> norm_num at hmody
    · exact false_of_mul_between 13 hsq (by decide) (by decide)

/-- $(3, 25, 26)$ and $(9, 10, 17)$ are the only Heronian triangles with area $36$. -/
private theorem heronian_area_thirtySix_imp (H : HeronianTriangle) (hA : H.area = 36) :
    H.AreCongruent triThreeTwentyFiveTwentySix ∨
    H.AreCongruent triNineTenSeventeen := by
  have hsq := sortedSubs_eq_of_area hA
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  rw [H.areCongruent_iff_sortedSubs_eq, H.areCongruent_iff_sortedSubs_eq]
  generalize hx_eq : H.sortedSubA = x at hx1 hxy hsq ⊢
  generalize hy_eq : H.sortedSubB = y at hxy hyz hsq ⊢
  generalize hz_eq : H.sortedSubC = z at hyz hsq ⊢
  have hx4 : x ≤ 4 := le_of_four_pow_le (sortedSubA_four_pow_le hxy hyz hsq) (by decide)
  have hy8 : y ≤ 8 := le_of_three_pow_le (sortedSubB_three_pow_le hx1 hyz hsq) (by decide)
  have hmodx : 1296 % x = 0 := mod_eq_zero_of_mul_dvd
    (show x * ((x + y + z) * y * z) = 1296 by linarith)
  have hmody : 1296 % (x * y) = 0 := mod_eq_zero_of_mul_dvd
    (show (x * y) * ((x + y + z) * z) = 1296 by linarith)
  interval_cases x <;> norm_num at hmodx
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 35 hsq (by decide) (by decide)
    · have hz24 : z = 24 := eq_of_mul_eq (by omega) (by omega) 24 hsq (by decide)
      left; exact ⟨rfl, rfl, hz24⟩
    · exfalso; exact false_of_mul_between 18 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 15 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 11 hsq (by decide) (by decide)
    · have hz9 : z = 9 := eq_of_mul_eq (by omega) (by omega) 9 hsq (by decide)
      right; exact ⟨rfl, rfl, hz9⟩
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 16 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 12 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 10 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 7 hsq (by decide) (by decide)
    · exfalso; exact false_of_y_gt hyz hsq (by decide)
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 9 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 7 hsq (by decide) (by decide)
    · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · exfalso; exact false_of_y_gt hyz hsq (by decide)
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 5 hsq (by decide) (by decide)
    · exfalso; exact false_of_y_gt hyz hsq (by decide)

/-- $(3, 25, 26)$ and $(9, 10, 17)$ are the only Heronian triangles with area $36$. -/
theorem heronian_area_thirtySix_iff (H : HeronianTriangle) :
    H.area = 36 ↔
      H.AreCongruent triThreeTwentyFiveTwentySix ∨ H.AreCongruent triNineTenSeventeen := by
  refine ⟨heronian_area_thirtySix_imp H, ?_⟩
  rintro (h | h) <;> rw [h.area_eq] <;> decide

private theorem areCongruent_of_area_bounds (H T : HeronianTriangle) (A xMax yMax : ℕ)
    (hA : H.area = A)
    (hxMax : 3 * H.sortedSubA ^ 4 ≤ A ^ 2 → H.sortedSubA ≤ xMax)
    (hyMax : 2 * H.sortedSubB ^ 3 ≤ A ^ 2 → H.sortedSubB ≤ yMax)
    (hsolve : ∀ x y z : ℕ, 0 < x → x ≤ y → y ≤ z → x ≤ xMax → y ≤ yMax →
      (x + y + z) * x * y * z = A ^ 2 → A ^ 2 % x = 0 → A ^ 2 % (x * y) = 0 →
      x = T.sortedSubA ∧ y = T.sortedSubB ∧ z = T.sortedSubC) :
    H.AreCongruent T := by
  have hsq := sortedSubs_eq_of_area hA
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  have hxb := hxMax (sortedSubA_four_pow_le hxy hyz hsq)
  have hyb := hyMax (sortedSubB_three_pow_le hx1 hyz hsq)
  have hmodx : A ^ 2 % H.sortedSubA = 0 := mod_eq_zero_of_mul_dvd
    (show H.sortedSubA * ((H.sortedSubA + H.sortedSubB + H.sortedSubC) * H.sortedSubB *
      H.sortedSubC) = A ^ 2 by linarith)
  have hmody : A ^ 2 % (H.sortedSubA * H.sortedSubB) = 0 := mod_eq_zero_of_mul_dvd
    (show (H.sortedSubA * H.sortedSubB) * ((H.sortedSubA + H.sortedSubB + H.sortedSubC) *
      H.sortedSubC) = A ^ 2 by linarith)
  rw [H.areCongruent_iff_sortedSubs_eq]
  exact hsolve H.sortedSubA H.sortedSubB H.sortedSubC hx1 hxy hyz hxb hyb hsq hmodx hmody

/-- $(9, 12, 15)$ is the unique Heronian triangle with area $54$. -/
theorem heronian_area_fiftyFour_iff (H : HeronianTriangle) :
    H.area = 54 ↔ H.AreCongruent triNineTwelveFifteen := by
  constructor
  · intro hA
    refine areCongruent_of_area_bounds H triNineTwelveFifteen 54 5 11 hA
      (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
    intro x y z _ _ hyz hx5 hy11 hsq hmodx hmody
    interval_cases x <;> norm_num at hmodx
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 53 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 36 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 29 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 24 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 18 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 13 hsq (by decide) (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 25 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 19 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 12 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 15 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 12 hsq (by decide) (by decide)
      · have hz9 : z = 9 := eq_of_mul_eq (by omega) (by omega) 9 hsq (by decide)
        exact ⟨by decide, by decide, by rw [hz9]; decide⟩
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
  · intro hcong
    rw [hcong.area_eq]
    decide

/-- $(17, 25, 26)$ is the unique Heronian triangle with area $204$. -/
theorem heronian_area_twoHundredFour_iff (H : HeronianTriangle) :
    H.area = 204 ↔ H.AreCongruent triSeventeenTwentyFiveTwentySix := by
  constructor
  · intro hA
    refine areCongruent_of_area_bounds H triSeventeenTwentyFiveTwentySix 204 10 27 hA
      (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
    intro x y z _ _ hyz hx10 hy27 hsq hmodx hmody
    interval_cases x <;> norm_num at hmodx
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 203 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 142 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 115 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 99 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 79 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 67 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 63 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 52 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 43 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 41 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 39 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 30 hsq (by decide) (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 100 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 80 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 69 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 55 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 46 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 42 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 35 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 26 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 25 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 65 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 55 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 43 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 36 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 27 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 21 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 20 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 47 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 36 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 28 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 22 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 28 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 23 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 16 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · have hz17 : z = 17 := eq_of_mul_eq (by omega) (by omega) 17 hsq (by decide)
        exact ⟨by decide, by decide, by rw [hz17]; decide⟩
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
  · intro hcong
    rw [hcong.area_eq]
    decide

/-- $(51, 68, 85)$ is the unique Heronian triangle with area $1734$. -/
theorem heronian_area_oneThousandSevenHundredThirtyFour_iff (H : HeronianTriangle) :
    H.area = 1734 ↔ H.AreCongruent triFiftyOneSixtyEightEightyFive := by
  constructor
  · intro hA
    refine areCongruent_of_area_bounds H triFiftyOneSixtyEightEightyFive 1734 31 114 hA
      (fun h ↦ le_of_four_pow_le h (by decide)) (fun h ↦ le_of_three_pow_le h (by decide)) ?_
    intro x y z _ _ hyz hx31 hy114 hsq hmodx hmody
    interval_cases x <;> norm_num at hmodx
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 1733 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 1224 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 999 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 864 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 704 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 573 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 494 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 411 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 399 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 280 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 271 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 218 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 178 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 127 hsq (by decide) (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 865 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 705 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 496 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 403 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 288 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 279 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 193 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 147 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 575 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 497 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 404 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 281 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 233 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 154 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 115 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 90 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 282 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 200 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 96 hsq (by decide) (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 283 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 160 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 103 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 74 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 127 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 79 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 107 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 86 hsq (by decide) (by decide)
      · exfalso; exact false_of_mul_between 83 hsq (by decide) (by decide)
      · have hz51 : z = 51 := eq_of_mul_eq (by omega) (by omega) 51 hsq (by decide)
        exact ⟨by decide, by decide, by rw [hz51]; decide⟩
      · exfalso; exact false_of_mul_between 48 hsq (by decide) (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
      · exfalso; exact false_of_y_gt hyz hsq (by decide)
    · interval_cases y <;> norm_num at hmody
      · exfalso; exact false_of_mul_between 48 hsq (by decide) (by decide)
  · intro hcong
    rw [hcong.area_eq]
    decide

/-- Any Heronian triangle with area $12$ has perimeter $18$ or $16$ (namely $(5, 5, 8)$ or
$(5, 5, 6)$). -/
theorem heronian_area_twelve_imp_perimeter (H : HeronianTriangle) (hA : H.area = 12) :
    H.perimeter = 18 ∨ H.perimeter = 16 := by
  have hsq := sortedSubs_eq_of_area hA
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  have hp_eq : H.perimeter = 2 * (H.sortedSubA + H.sortedSubB + H.sortedSubC) := by
    rw [H.sortedSubA_add_sortedSubB_add_sortedSubC, H.two_mul_semiperimeter]
  rw [hp_eq]
  generalize hx_eq : H.sortedSubA = x at hx1 hxy hsq ⊢
  generalize hy_eq : H.sortedSubB = y at hxy hyz hsq ⊢
  generalize hz_eq : H.sortedSubC = z at hyz hsq ⊢
  have hx2 : x ≤ 2 := le_of_four_pow_le (sortedSubA_four_pow_le hxy hyz hsq) (by decide)
  have hy4 : y ≤ 4 := le_of_three_pow_le (sortedSubB_three_pow_le hx1 hyz hsq) (by decide)
  have hmodx : 144 % x = 0 := mod_eq_zero_of_mul_dvd
    (show x * ((x + y + z) * y * z) = 144 by linarith)
  have hmody : 144 % (x * y) = 0 := mod_eq_zero_of_mul_dvd
    (show (x * y) * ((x + y + z) * z) = 144 by linarith)
  interval_cases x <;> norm_num at hmodx
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 11 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 7 hsq (by decide) (by decide)
    · exfalso; exact false_of_mul_between 5 hsq (by decide) (by decide)
    · have hz4 : z = 4 := eq_of_mul_eq (by omega) (by omega) 4 hsq (by decide)
      left; omega
  · interval_cases y <;> norm_num at hmody
    · exfalso; exact false_of_mul_between 4 hsq (by decide) (by decide)
    · have hz3 : z = 3 := eq_of_mul_eq (by omega) (by omega) 3 hsq (by decide)
      right; omega
    · exfalso; exact false_of_y_gt hyz hsq (by decide)

/-- The Heronian triangle $(3, 865, 866)$ has perimeter $1734$ and area $1224$. -/
theorem triThreeEightSixFiveEightSixSix_perimeter_and_area :
    triThreeEightSixFiveEightSixSix.perimeter = 1734 ∧
    triThreeEightSixFiveEightSixSix.area = 1224 := by
  decide

end Papers.arxiv_2112_05517
