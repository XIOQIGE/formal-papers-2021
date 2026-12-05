module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Creedon, Bernard Deconinck, Olga
   Trichtchenko, "High-Frequency Instabilities of the Kawahara Equation: A Perturbative
   Approach", arXiv:2101.06601, https://arxiv.org/abs/2101.06601. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06601.CollisionTheorem

/-!
# Wavenumber Branch Uniqueness, Boundary Witnesses, and Non-Secular Non-Vanishing

This module complements `CollisionTheorem` with sharp branch-selection and nondegeneracy results
for Sections 3.2, 4, 5, and the Section 7 Appendix of Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Sharp Half-Interval Wavenumber Branch Uniqueness (Theorem 1 repair across all $\Delta n \ge
1$)**:
   Uniqueness of $(m, n)$ on $(-\Delta n / 2, 0)$ and $(-\Delta n, -\Delta n / 2)$ for all
   $\mu_0 \in \mathbb{R}$, including $\mu_0 = 0$ and $\mu_0 = 1/2$, plus existence and uniqueness
   on $\mu_0 \in [0, 1)$ per branch.
2. **Additional Theorem 1 Boundary Multiplicity Witnesses**:
   Boundary multiplicity witnesses at $\Delta n = 5, \beta = 1/9$ ($\mu_0 = 0$) and
   $\Delta n = 3, \beta = 68/505$ ($\mu_0 = 1/2$).
3. **Non-Secular Denominator Non-Vanishing ($\Delta n = 1, 2$)**:
   Automatic $c_0(\beta) \neq 0$, automatic nonresonance for $\Delta n = 1, 2$, non-vanishing
   of all non-secular denominators for $\Delta n = 1$, and exact characterization of the unique
   three-mode resonance $\beta = 27/95$ ($k_3 = -2/3$, $\mu_0 = 1/3$) for $\Delta n = 2$.
4. **Ellipse Vertical-Axis Degeneracy Points**:
   Exact witnesses where $c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$ at $\beta = 5/7$ ($\Delta n = 1$)
   and $\beta = 5/18$ ($\Delta n = 2$).
-/

public section

namespace Papers.arxiv_2101_06601

open Real

/-! ## Section 1: Sharp Half-Interval Wavenumber Branch Uniqueness -/

/-- The lower collision root equals $-(k_+(\beta, \Delta n) + \Delta n)$ under
`IsNonresonantBeta β` and `IsCollisionBeta Δn β`. -/
theorem lowerCollisionRoot_eq_neg_add {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    lowerCollisionRoot β Δn = -(upperCollisionRoot β Δn + (Δn : ℝ)) := by
  set k_plus : ℝ := upperCollisionRoot β Δn
  obtain ⟨hgt, _⟩ := upperCollisionRoot_mem_Ioo h1 hβ_col
  obtain ⟨hΩ_eq, hΩ_ne⟩ :=
    (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col k_plus).mpr (Or.inl rfl)
  set k_neg : ℝ := -(k_plus + (Δn : ℝ))
  have hadd : k_neg + (Δn : ℝ) = -k_plus := by dsimp [k_neg]; ring
  have hΩ_neg_eq : kawaharaOmega β (k_neg + (Δn : ℝ)) = kawaharaOmega β k_neg := by
    rw [hadd, kawaharaOmega_neg]; dsimp [k_neg]; rw [kawaharaOmega_neg, hΩ_eq]
  have hΩ_neg_ne : kawaharaOmega β k_neg ≠ 0 := by
    dsimp [k_neg]; rw [kawaharaOmega_neg, hΩ_eq]; exact neg_ne_zero.mpr hΩ_ne
  rcases (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col k_neg).mp ⟨hΩ_neg_eq, hΩ_neg_ne⟩ with
    hup | hlow
  · exfalso
    have : k_neg < k_plus := by dsimp [k_neg]; linarith
    exact ne_of_lt this hup
  · exact hlow.symm

/-- Location of the unified lower collision root:
`lowerCollisionRoot β Δn ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2)`. -/
theorem lowerCollisionRoot_mem_Ioo {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    lowerCollisionRoot β Δn ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2) := by
  obtain ⟨hgt, hlt⟩ := upperCollisionRoot_mem_Ioo h1 hβ_col
  rw [lowerCollisionRoot_eq_neg_add h1 hβ_nr hβ_col, Set.mem_Ioo]
  constructor <;> linarith

/-- Every nonzero collision with $m - n = \Delta n \ge 1$ places $\mu_0 + n$ at either
`upperCollisionRoot β Δn` or `lowerCollisionRoot β Δn`. -/
theorem collision_root_eq_of_isNonzeroCollision {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) {m n : ℤ}
    (hmn : m - n = (Δn : ℤ)) (hcol : IsNonzeroCollision β μ₀ m n) :
    μ₀ + (n : ℝ) = upperCollisionRoot β Δn ∨
      μ₀ + (n : ℝ) = lowerCollisionRoot β Δn := by
  rw [isNonzeroCollision_iff_omega] at hcol
  have hm_real : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
    have : (m : ℝ) - (n : ℝ) = (Δn : ℝ) := by exact_mod_cast hmn
    linarith
  rw [hm_real] at hcol
  exact (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col _).mp ⟨hcol.1.symm, hcol.2⟩

private theorem collision_integers_unique_of_same_root {Δn : ℕ} {μ₀ k_root : ℝ}
    {m₁ n₁ m₂ n₂ : ℤ} (hmn1 : m₁ - n₁ = (Δn : ℤ)) (hmn2 : m₂ - n₂ = (Δn : ℤ))
    (hk1 : μ₀ + (n₁ : ℝ) = k_root) (hk2 : μ₀ + (n₂ : ℝ) = k_root) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hn : n₁ = n₂ := by exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
  exact ⟨by linarith, hn⟩

/-- **Sharp Theorem 1 Repair (Upper Branch)**: Restricting $k = \mu_0 + n$ to $(-\Delta n / 2, 0)$
uniquely determines $(m, n)$ for every $\Delta n \ge 1$ and $\mu_0 \in \mathbb{R}$ (including
$\mu_0 = 0$ and $\mu_0 = 1/2$). -/
theorem collision_integers_unique_of_upperBranch {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) {m₁ n₁ m₂ n₂ : ℤ}
    (hcol1 : m₁ - n₁ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₁ n₁)
    (hcol2 : m₂ - n₂ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₂ n₂)
    (hb1 : μ₀ + (n₁ : ℝ) ∈ Set.Ioo (-(Δn : ℝ) / 2) 0)
    (hb2 : μ₀ + (n₂ : ℝ) ∈ Set.Ioo (-(Δn : ℝ) / 2) 0) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨_, hlow_lt⟩ := lowerCollisionRoot_mem_Ioo h1 hβ_nr hβ_col
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol1.1 hcol1.2 with h1' | h1' <;>
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol2.1 hcol2.2 with h2' | h2'
  · exact collision_integers_unique_of_same_root hcol1.1 hcol2.1 h1' h2'
  · exfalso; linarith [hb2.1]
  · exfalso; linarith [hb1.1]
  · exfalso; linarith [hb1.1]

/-- **Sharp Theorem 1 Repair (Lower Branch)**: Restricting $k = \mu_0 + n$ to
$(-\Delta n, -\Delta n / 2)$ uniquely determines $(m, n)$ for every $\Delta n \ge 1$ and
$\mu_0 \in \mathbb{R}$ (including $\mu_0 = 0$ and $\mu_0 = 1/2$). -/
theorem collision_integers_unique_of_lowerBranch {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) {m₁ n₁ m₂ n₂ : ℤ}
    (hcol1 : m₁ - n₁ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₁ n₁)
    (hcol2 : m₂ - n₂ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₂ n₂)
    (hb1 : μ₀ + (n₁ : ℝ) ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2))
    (hb2 : μ₀ + (n₂ : ℝ) ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2)) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨hup_gt, _⟩ := upperCollisionRoot_mem_Ioo h1 hβ_col
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol1.1 hcol1.2 with h1' | h1' <;>
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol2.1 hcol2.2 with h2' | h2'
  · exfalso; linarith [hb1.2]
  · exfalso; linarith [hb1.2]
  · exfalso; linarith [hb2.2]
  · exact collision_integers_unique_of_same_root hcol1.1 hcol2.1 h1' h2'

/-- **Branch-Unified Integer Uniqueness**: For any fixed half-interval choice `b : Bool`
(`true` for $k < -\Delta n / 2$, `false` for $k > -\Delta n / 2$), the colliding integer pair
$(m, n)$ with $m - n = \Delta n$ on that branch is unique for every $\mu_0 \in \mathbb{R}$. -/
theorem collision_integers_unique_of_branch {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) (b : Bool)
    {m₁ n₁ m₂ n₂ : ℤ}
    (hcol1 : m₁ - n₁ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₁ n₁)
    (hcol2 : m₂ - n₂ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₂ n₂)
    (hb1 : if b then μ₀ + (n₁ : ℝ) < -(Δn : ℝ) / 2 else -(Δn : ℝ) / 2 < μ₀ + (n₁ : ℝ))
    (hb2 : if b then μ₀ + (n₂ : ℝ) < -(Δn : ℝ) / 2 else -(Δn : ℝ) / 2 < μ₀ + (n₂ : ℝ)) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨hup_gt, _⟩ := upperCollisionRoot_mem_Ioo h1 hβ_col
  obtain ⟨_, hlow_lt⟩ := lowerCollisionRoot_mem_Ioo h1 hβ_nr hβ_col
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol1.1 hcol1.2 with h1' | h1' <;>
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hcol2.1 hcol2.2 with h2' | h2'
  · exact collision_integers_unique_of_same_root hcol1.1 hcol2.1 h1' h2'
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 <;> exfalso <;> linarith
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 <;> exfalso <;> linarith
  · exact collision_integers_unique_of_same_root hcol1.1 hcol2.1 h1' h2'

/-- Existence and uniqueness of $(m, n)$ on any fixed branch `b : Bool` whenever a collision
occurs at $\mu_0$ on that branch. -/
theorem existsUnique_collision_branch {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) (b : Bool)
    (hex : ∃ m n : ℤ, m - n = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m n ∧
      (if b then μ₀ + (n : ℝ) < -(Δn : ℝ) / 2 else -(Δn : ℝ) / 2 < μ₀ + (n : ℝ))) :
    ∃! p : ℤ × ℤ, p.1 - p.2 = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ p.1 p.2 ∧
      (if b then μ₀ + (p.2 : ℝ) < -(Δn : ℝ) / 2 else -(Δn : ℝ) / 2 < μ₀ + (p.2 : ℝ)) := by
  rcases hex with ⟨m, n, hmn, hcol, hb⟩
  refine ⟨(m, n), ⟨hmn, hcol, hb⟩, ?_⟩
  rintro ⟨m', n'⟩ ⟨hmn', hcol', hb'⟩
  obtain ⟨hm_eq, hn_eq⟩ :=
    collision_integers_unique_of_branch h1 hβ_nr hβ_col b ⟨hmn', hcol'⟩ ⟨hmn, hcol⟩ hb' hb
  exact Prod.ext hm_eq hn_eq

private theorem existsUnique_collision_of_root {Δn : ℕ} {β a b k_root : ℝ}
    (hk_mem : k_root ∈ Set.Ioo a b)
    (hcol_root : kawaharaOmega β (k_root + (Δn : ℝ)) = kawaharaOmega β k_root ∧
      kawaharaOmega β k_root ≠ 0)
    (huniq : ∀ {μ₀ : ℝ} {m n : ℤ}, m - n = (Δn : ℤ) → IsNonzeroCollision β μ₀ m n →
      μ₀ + (n : ℝ) ∈ Set.Ioo a b → μ₀ + (n : ℝ) = k_root) :
    ∃! t : ℝ × ℤ × ℤ, t.1 ∈ Set.Ico (0 : ℝ) 1 ∧ t.2.1 - t.2.2 = (Δn : ℤ) ∧
      IsNonzeroCollision β t.1 t.2.1 t.2.2 ∧ t.1 + (t.2.2 : ℝ) ∈ Set.Ioo a b := by
  refine ⟨(Int.fract k_root, ⌊k_root⌋ + (Δn : ℤ), ⌊k_root⌋), ?_, ?_⟩
  · have hsum : Int.fract k_root + (⌊k_root⌋ : ℝ) = k_root := by rw [Int.fract]; ring
    have hm_sum : Int.fract k_root + ((⌊k_root⌋ + (Δn : ℤ) : ℤ) : ℝ) = k_root + (Δn : ℝ) := by
      push_cast; linarith
    refine ⟨⟨Int.fract_nonneg k_root, Int.fract_lt_one k_root⟩, ?_, ?_, ?_⟩
    · simp only; ring
    · rw [isNonzeroCollision_iff_omega, hsum, hm_sum]; exact ⟨hcol_root.1.symm, hcol_root.2⟩
    · simpa [hsum] using hk_mem
  · rintro ⟨μ₀, m, n⟩ ⟨⟨h0, h1⟩, hmn, hcol, hmem⟩
    have hk : μ₀ + (n : ℝ) = k_root := huniq hmn hcol hmem
    have hfl : ⌊k_root⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract k_root = μ₀ := by rw [Int.fract, hfl]; linarith
    have hm_eq : m = ⌊k_root⌋ + (Δn : ℤ) := by have : m - n = (Δn : ℤ) := hmn; omega
    simp only [Prod.mk.injEq]
    exact ⟨hfr.symm, hm_eq, hfl.symm⟩

/-- On $\mu_0 \in [0, 1)$, there exists a unique triple $(\mu_0, m, n)$ realizing the upper
collision root $k_+ \in (-\Delta n / 2, 0)$. -/
theorem existsUnique_collision_of_upperBranch {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    ∃! t : ℝ × ℤ × ℤ, t.1 ∈ Set.Ico (0 : ℝ) 1 ∧ t.2.1 - t.2.2 = (Δn : ℤ) ∧
      IsNonzeroCollision β t.1 t.2.1 t.2.2 ∧
      t.1 + (t.2.2 : ℝ) ∈ Set.Ioo (-(Δn : ℝ) / 2) 0 := by
  refine existsUnique_collision_of_root (upperCollisionRoot_mem_Ioo h1 hβ_col)
    ((nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col _).mpr (Or.inl rfl)) ?_
  intro μ₀ m n hmn hcol hmem
  obtain ⟨_, hlow_lt⟩ := lowerCollisionRoot_mem_Ioo h1 hβ_nr hβ_col
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hmn hcol with h | h
  · exact h
  · exfalso; linarith [hmem.1]

/-- On $\mu_0 \in [0, 1)$, there exists a unique triple $(\mu_0, m, n)$ realizing the lower
collision root $k_- \in (-\Delta n, -\Delta n / 2)$. -/
theorem existsUnique_collision_of_lowerBranch {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    ∃! t : ℝ × ℤ × ℤ, t.1 ∈ Set.Ico (0 : ℝ) 1 ∧ t.2.1 - t.2.2 = (Δn : ℤ) ∧
      IsNonzeroCollision β t.1 t.2.1 t.2.2 ∧
      t.1 + (t.2.2 : ℝ) ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2) := by
  refine existsUnique_collision_of_root (lowerCollisionRoot_mem_Ioo h1 hβ_nr hβ_col)
    ((nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col _).mpr (Or.inr rfl)) ?_
  intro μ₀ m n hmn hcol hmem
  obtain ⟨hup_gt, _⟩ := upperCollisionRoot_mem_Ioo h1 hβ_col
  rcases collision_root_eq_of_isNonzeroCollision h1 hβ_nr hβ_col hmn hcol with h | h
  · exfalso; linarith [hmem.2]
  · exact h

/-! ## Section 2: Additional Theorem 1 Boundary Multiplicity Witnesses -/

private theorem isNonresonantBeta_of_mul_ne {β : ℝ}
    (h : ∀ N : ℤ, 1 < N → β * (1 + (N : ℝ) ^ 2) ≠ 1) : IsNonresonantBeta β := by
  rw [isNonresonantBeta_iff]
  intro N hN hEq
  exact h N hN ((eq_div_iff (ne_of_gt (by positivity : (0 : ℝ) < 1 + (N : ℝ) ^ 2))).mp hEq)

/-- $\beta = 1/9$ satisfies the nonresonance condition (2.12). -/
theorem isNonresonantBeta_one_ninth : IsNonresonantBeta (1 / 9) := by
  refine isNonresonantBeta_of_mul_ne fun N hN hmul => ?_
  by_cases hN2 : N ≤ 2
  · rw [show N = 2 by omega] at hmul; norm_num at hmul
  · have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    nlinarith

/-- $\beta = 1/9$ satisfies the $\Delta n = 5$ collision condition (3.10b). -/
theorem isCollisionBeta_five_one_ninth : IsCollisionBeta 5 (1 / 9) := by
  rw [isCollisionBeta_of_three_le (by decide)]; norm_num

/-- Boundary witness at $\mu_0 = 0$ ($\Delta n = 5, \beta = 1/9$): both $(m, n) = (3, -2)$ and
$(m, n) = (2, -3)$ satisfy $m - n = 5$ and `IsNonzeroCollision (1 / 9) 0 m n` on $[0, 1/2]$. -/
theorem not_unique_collision_integers_at_five_one_ninth :
    IsNonresonantBeta (1 / 9) ∧ IsCollisionBeta 5 (1 / 9) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ((3 : ℤ) - (-2 : ℤ) = 5 ∧ IsNonzeroCollision (1 / 9) 0 3 (-2)) ∧
      ((2 : ℤ) - (-3 : ℤ) = 5 ∧ IsNonzeroCollision (1 / 9) 0 2 (-3)) ∧
      ((3 : ℤ), (-2 : ℤ)) ≠ ((2 : ℤ), (-3 : ℤ)) := by
  refine ⟨isNonresonantBeta_one_ninth, isCollisionBeta_five_one_ninth, by norm_num, ?_, ?_,
    by decide⟩ <;>
  · refine ⟨by decide, ?_⟩
    rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
    constructor <;> norm_num

/-- $\beta = 68/505$ satisfies the nonresonance condition (2.12). -/
theorem isNonresonantBeta_68_505 : IsNonresonantBeta (68 / 505) := by
  refine isNonresonantBeta_of_mul_ne fun N hN hmul => ?_
  by_cases hN2 : N ≤ 2
  · rw [show N = 2 by omega] at hmul; norm_num at hmul
  · have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    nlinarith

/-- $\beta = 68/505$ satisfies the $\Delta n = 3$ collision condition (3.10b). -/
theorem isCollisionBeta_three_68_505 : IsCollisionBeta 3 (68 / 505) := by
  rw [isCollisionBeta_of_three_le (by decide)]; norm_num

/-- Boundary witness at $\mu_0 = 1/2$ ($\Delta n = 3, \beta = 68/505$): both $(m, n) = (2, -1)$
and $(m, n) = (0, -3)$ satisfy $m - n = 3$ and `IsNonzeroCollision (68 / 505) (1 / 2) m n`
on $[0, 1/2]$. -/
theorem not_unique_collision_integers_at_three_68_505 :
    IsNonresonantBeta (68 / 505) ∧ IsCollisionBeta 3 (68 / 505) ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ((2 : ℤ) - (-1 : ℤ) = 3 ∧ IsNonzeroCollision (68 / 505) (1 / 2) 2 (-1)) ∧
      ((0 : ℤ) - (-3 : ℤ) = 3 ∧ IsNonzeroCollision (68 / 505) (1 / 2) 0 (-3)) ∧
      ((2 : ℤ), (-1 : ℤ)) ≠ ((0 : ℤ), (-3 : ℤ)) := by
  refine ⟨isNonresonantBeta_68_505, isCollisionBeta_three_68_505, by norm_num, ?_, ?_,
    by decide⟩ <;>
  · refine ⟨by decide, ?_⟩
    rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
    constructor <;> norm_num

/-! ## Section 3: Non-Secular Denominator Non-Vanishing for $\Delta n = 1$ and $\Delta n = 2$ -/

/-- For every $\Delta n \ge 1$ and `IsCollisionBeta Δn β`, $c_0(\beta) = 1 - \beta \neq 0$. -/
theorem stokesC0_ne_zero_of_isCollisionBeta {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) : stokesC0 β ≠ 0 := by
  obtain ⟨_, hhigh, _, _⟩ := isCollisionBeta_bounds h1 hβ
  have hΔ_pos : (0 : ℝ) < ((Δn : ℝ) / 2) ^ 2 := by
    have : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
    positivity
  have hlt1 : 1 / (1 + ((Δn : ℝ) / 2) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [stokesC0_def]; linarith

private theorem isNonresonantBeta_of_one_fifth_lt {β : ℝ} (hlow : 1 / 5 < β) :
    IsNonresonantBeta β := by
  rw [isNonresonantBeta_iff]
  intro N hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hpos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
  have hle : 1 / (1 + (N : ℝ) ^ 2) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith
  linarith

/-- For $\Delta n = 1$, `IsCollisionBeta 1 β` ($3/5 < \beta < 4/5$) implies
`IsNonresonantBeta β`. -/
theorem isNonresonantBeta_of_isCollisionBeta_one {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    IsNonresonantBeta β :=
  isNonresonantBeta_of_one_fifth_lt (by linarith [(isCollisionBeta_one_iff β).mp hβ])

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β` ($1/5 < \beta < 3/10$) implies
`IsNonresonantBeta β`. -/
theorem isNonresonantBeta_of_isCollisionBeta_two {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    IsNonresonantBeta β :=
  isNonresonantBeta_of_one_fifth_lt ((isCollisionBeta_two_iff β).mp hβ).1

/-- For $\Delta n = 1$ and `IsCollisionBeta 1 β`, $\Omega(\mu_0 - 2) \neq \Omega(\mu_0 - 1)$. -/
theorem kawaharaOmega_deltaN1_sub1_ne {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    kawaharaOmega β (floquetExponent1 β + ((-2 : ℤ) : ℝ)) ≠
      kawaharaOmega β (floquetExponent1 β + ((-1 : ℤ) : ℝ)) := by
  let k : ℝ := floquetExponent1 β + ((-1 : ℤ) : ℝ)
  have hk_mem : k ∈ Set.Ioo (-1 : ℝ) (-1 / 2) := by
    dsimp [k]; rw [floquetExponent1_add_neg_one]; exact collisionRoot1Minus_mem_Ioo hβ
  have hsub1 : floquetExponent1 β + ((-2 : ℤ) : ℝ) = k - 1 := by dsimp [k]; push_cast; ring
  have hadd1 : (k - 1) + 1 = k := by ring
  rw [hsub1]
  intro hEq
  have hF : collisionPoly β 1 (k - 1) = 0 := by
    rw [collisionPoly_eq_zero_iff β one_ne_zero, hadd1]; exact hEq.symm
  rw [collisionPoly_one_eq_zero_iff hβ] at hF
  obtain ⟨hup_gt, _⟩ := collisionRoot1Plus_mem_Ioo hβ
  obtain ⟨hlow_gt, _⟩ := collisionRoot1Minus_mem_Ioo hβ
  rcases hF with h0 | h1 | h3 | h4 <;> linarith [hk_mem.2]

/-- For $\Delta n = 1$ and `IsCollisionBeta 1 β`, $\Omega(\mu_0 + 1) \neq \Omega(\mu_0 - 1)$. -/
theorem kawaharaOmega_deltaN1_add1_ne {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    kawaharaOmega β (floquetExponent1 β + ((1 : ℤ) : ℝ)) ≠
      kawaharaOmega β (floquetExponent1 β + ((-1 : ℤ) : ℝ)) := by
  let k : ℝ := floquetExponent1 β + ((-1 : ℤ) : ℝ)
  have hk_mem : k ∈ Set.Ioo (-1 : ℝ) (-1 / 2) := by
    dsimp [k]; rw [floquetExponent1_add_neg_one]; exact collisionRoot1Minus_mem_Ioo hβ
  have hcol := (isNonzeroCollision_iff_omega β (floquetExponent1 β) 0 (-1)).mp
    (isNonzeroCollision_one hβ)
  have hΩ_eq : kawaharaOmega β (k + 1) = kawaharaOmega β k := by
    have h0 : floquetExponent1 β + ((0 : ℤ) : ℝ) = k + 1 := by dsimp [k]; push_cast; ring
    rw [← h0]; exact hcol.1.symm
  have hm1 : floquetExponent1 β + ((1 : ℤ) : ℝ) = (k + 1) + 1 := by dsimp [k]; push_cast; ring
  rw [hm1, ← hΩ_eq]
  intro hEq
  have hF : collisionPoly β 1 (k + 1) = 0 :=
    (collisionPoly_eq_zero_iff β one_ne_zero (k + 1)).mpr hEq
  rw [collisionPoly_one_eq_zero_iff hβ] at hF
  obtain ⟨_, hup_lt⟩ := collisionRoot1Plus_mem_Ioo hβ
  obtain ⟨_, hlow_lt⟩ := collisionRoot1Minus_mem_Ioo hβ
  rcases hF with h0 | h1 | h3 | h4 <;> linarith [hk_mem.1]

private theorem deltaN2_root_quad_eq_zero {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) :
    k + 1 ≠ 0 ∧ 5 * β * k ^ 2 + 10 * β * k + 15 * β - 3 = 0 := by
  have hk_ne : k + 1 ≠ 0 := by
    rcases hk with rfl | rfl
    · linarith [(collisionRoot2Plus_mem_Ioo hβ).1]
    · linarith [(collisionRoot2Minus_mem_Ioo hβ).2]
  have hF : collisionPoly β 2 k = 0 := by
    rw [collisionPoly_two_eq_zero_iff hβ]
    rcases hk with rfl | rfl <;> simp
  rw [collisionPoly_two_factor] at hF
  rcases mul_eq_zero.mp hF with hsq | hq
  · exact False.elim (hk_ne (sq_eq_zero_iff.mp hsq))
  · exact ⟨hk_ne, hq⟩

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β`, and $k \in \{k_3, k_4\}$,
$\Omega(k + 1) \neq \Omega(k)$. -/
theorem kawaharaOmega_deltaN2_add1_ne {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) :
    kawaharaOmega β (k + 1) ≠ kawaharaOmega β k := by
  obtain ⟨hk_ne, hquad⟩ := deltaN2_root_quad_eq_zero hβ hk
  have hid := kawaharaOmega_add_one_sub_identity β k
  rw [hquad] at hid
  have h15β : 1 - 5 * β ≠ 0 := by linarith [((isCollisionBeta_two_iff β).mp hβ).1]
  intro hEq
  have hmul : 3 * (k + 1) * (1 - 5 * β) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h3k | hβ0
  · exact hk_ne ((mul_eq_zero.mp h3k).resolve_left (by norm_num))
  · exact h15β hβ0

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β`, and $k \in \{k_3, k_4\}$,
$\Omega(k - 1) = \Omega(k)$ iff $k = k_3 = -2/3$ and $\beta = 27/95$. -/
theorem kawaharaOmega_deltaN2_sub1_eq_iff {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) :
    kawaharaOmega β (k - 1) = kawaharaOmega β k ↔
      k = collisionRoot2Plus β ∧ β = 27 / 95 := by
  obtain ⟨_, hquad⟩ := deltaN2_root_quad_eq_zero hβ hk
  obtain ⟨hlow, _⟩ := (isCollisionBeta_two_iff β).mp hβ
  have hk_neg : k < 0 := by
    rcases hk with rfl | rfl
    · exact (collisionRoot2Plus_mem_Ioo hβ).2
    · exact lt_trans (collisionRoot2Minus_mem_Ioo hβ).2 (by norm_num)
  have hkm1_ne : k - 1 ≠ 0 := by linarith
  have hk_ne0 : k ≠ 0 := ne_of_lt hk_neg
  have hadd1 : (k - 1) + 1 = k := by ring
  have hiff_k : kawaharaOmega β (k - 1) = kawaharaOmega β k ↔ k = -2 / 3 := by
    rw [eq_comm]
    nth_rw 1 [← hadd1]
    rw [← collisionPoly_eq_zero_iff β one_ne_zero (k - 1), collisionPoly_one_factor, hadd1]
    simp only [mul_eq_zero, hkm1_ne, hk_ne0, false_or]
    rw [show 5 * β * (k - 1) ^ 2 + 5 * β * (k - 1) + 5 * β - 3 =
        (5 * β * k ^ 2 + 10 * β * k + 15 * β - 3) - 5 * β * (3 * k + 2) by ring,
      hquad, zero_sub, neg_eq_zero, mul_eq_zero]
    simp only [show 5 * β ≠ 0 by linarith, false_or]
    constructor <;> intro h <;> linarith
  rw [hiff_k]
  constructor
  · intro hk_val
    refine ⟨hk.resolve_right (by intro h; linarith [(collisionRoot2Minus_mem_Ioo hβ).2]), ?_⟩
    rw [hk_val] at hquad; linarith
  · rintro ⟨rfl, rfl⟩
    rw [collisionRoot2Plus_def, show (3 : ℝ) / (5 * (27 / 95)) - 2 = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β` with $\beta \neq 27/95$, and $k \in \{k_3, k_4\}$,
$\Omega(k - 1) \neq \Omega(k)$. -/
theorem kawaharaOmega_deltaN2_sub1_ne {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) (hβ_ne : β ≠ 27 / 95) :
    kawaharaOmega β (k - 1) ≠ kawaharaOmega β k :=
  fun hEq => hβ_ne ((kawaharaOmega_deltaN2_sub1_eq_iff hβ hk).mp hEq).2

/-- Witness of the $\Delta n = 2$ non-secular three-mode collision at $\beta = 27/95$:
$\beta = 27/95$ satisfies `IsCollisionBeta 2`, `IsNonresonantBeta`, `IsCollisionBeta 3`,
$k_3 = -2/3$, and at $\mu_0 = 1/3$ has $\Omega(\mu_0 - 2) = \Omega(\mu_0 - 1) =
  \Omega(\mu_0 + 1)$. -/
theorem deltaN2_three_mode_collision_at_27_95 :
    IsCollisionBeta 2 (27 / 95) ∧ IsNonresonantBeta (27 / 95) ∧
      IsCollisionBeta 3 (27 / 95) ∧ collisionRoot2Plus (27 / 95) = -2 / 3 ∧
      IsNonzeroCollision (27 / 95) (1 / 3) 1 (-1) ∧
      kawaharaOmega (27 / 95) ((1 / 3 : ℝ) + ((-2 : ℤ) : ℝ)) =
        kawaharaOmega (27 / 95) ((1 / 3 : ℝ) + ((-1 : ℤ) : ℝ)) := by
  have hcol2 : IsCollisionBeta 2 (27 / 95) := by rw [isCollisionBeta_two_iff]; norm_num
  have hcol3 : IsCollisionBeta 3 (27 / 95) := by
    rw [isCollisionBeta_of_three_le (by decide)]; norm_num
  have hroot : collisionRoot2Plus (27 / 95) = -2 / 3 := by
    rw [collisionRoot2Plus_def]
    have hrad : (3 : ℝ) / (5 * (27 / 95)) - 2 = (1 / 3) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hcol2, isNonresonantBeta_of_isCollisionBeta_two hcol2, hcol3, hroot, ?_, ?_⟩
  · rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
    constructor <;> norm_num
  · rw [kawaharaOmega_def, kawaharaOmega_def]; norm_num

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β`, and $k \in \{k_3, k_4\}$,
$\Omega(k + 3) = \Omega(k)$ iff $k = k_4 = -4/3$ and $\beta = 27/95$. -/
theorem kawaharaOmega_deltaN2_madd1_eq_iff {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) :
    kawaharaOmega β (k + 3) = kawaharaOmega β k ↔
      k = collisionRoot2Minus β ∧ β = 27 / 95 := by
  have hF : collisionPoly β 2 k = 0 := by
    rw [collisionPoly_two_eq_zero_iff hβ]
    rcases hk with rfl | rfl <;> simp
  have hΩ_eq : kawaharaOmega β (k + 2) = kawaharaOmega β k :=
    (collisionPoly_eq_zero_iff β two_ne_zero k).mp hF
  set k_tilde : ℝ := -(k + 2)
  have hk_tilde : k_tilde = collisionRoot2Plus β ∨ k_tilde = collisionRoot2Minus β := by
    rcases hk with rfl | rfl
    · exact Or.inr (collisionRoot2_symm β).symm
    · exact Or.inl (by dsimp [k_tilde]; rw [collisionRoot2_symm]; ring)
  have hiff : kawaharaOmega β (k + 3) = kawaharaOmega β k ↔
      kawaharaOmega β (k_tilde - 1) = kawaharaOmega β k_tilde := by
    rw [← hΩ_eq, show k + 3 = -(k_tilde - 1) by dsimp [k_tilde]; ring,
      show k + 2 = -k_tilde by dsimp [k_tilde]; ring,
      kawaharaOmega_neg, kawaharaOmega_neg, neg_inj]
  rw [hiff, kawaharaOmega_deltaN2_sub1_eq_iff hβ hk_tilde,
    show (k_tilde = collisionRoot2Plus β ↔ k = collisionRoot2Minus β) by
      dsimp [k_tilde]; rw [collisionRoot2_symm]; constructor <;> intro h <;> linarith]

/-- For $\Delta n = 2$, `IsCollisionBeta 2 β` with $\beta \neq 27/95$, and $k \in \{k_3, k_4\}$,
$\Omega(k + 3) \neq \Omega(k)$. -/
theorem kawaharaOmega_deltaN2_madd1_ne {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) (hβ_ne : β ≠ 27 / 95) :
    kawaharaOmega β (k + 3) ≠ kawaharaOmega β k :=
  fun hEq => hβ_ne ((kawaharaOmega_deltaN2_madd1_eq_iff hβ hk).mp hEq).2

/-- On $\mu_0 \in [0, 1/2]$, the $\Delta n = 2$ non-secular denominator
$\Omega(\mu_0 + m + 1) - \Omega(\mu_0 + n)$ is unconditionally nonzero for all
$\beta \in (1/5, 3/10)$. -/
theorem kawaharaOmega_deltaN2_madd1_ne_of_mem_Icc {β μ₀ : ℝ} {m n : ℤ}
    (hβ : IsCollisionBeta 2 β) (hμ : μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hmn : m - n = 2) (hcol : IsNonzeroCollision β μ₀ m n) :
    kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)) := by
  rcases (collision_two_iff hβ μ₀ m n).mp ⟨hμ, hmn, hcol⟩ with
    ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, hge, rfl, rfl⟩
  · rw [show Real.sqrt (3 / (5 * β) - 2) + (((1 + 1 : ℤ) : ℤ) : ℝ) =
        collisionRoot2Plus β + 3 by rw [collisionRoot2Plus_def]; push_cast; ring,
      show Real.sqrt (3 / (5 * β) - 2) + ((-1 : ℤ) : ℝ) =
        collisionRoot2Plus β by rw [collisionRoot2Plus_def]; push_cast; ring]
    intro hEq
    have h := ((kawaharaOmega_deltaN2_madd1_eq_iff hβ (Or.inl rfl)).mp hEq).1
    linarith [(collisionRoot2Plus_mem_Ioo hβ).1, (collisionRoot2Minus_mem_Ioo hβ).2]
  · rw [show 1 - Real.sqrt (3 / (5 * β) - 2) + (((0 + 1 : ℤ) : ℤ) : ℝ) =
        collisionRoot2Minus β + 3 by rw [collisionRoot2Minus_def]; push_cast; ring,
      show 1 - Real.sqrt (3 / (5 * β) - 2) + ((-2 : ℤ) : ℝ) =
        collisionRoot2Minus β by rw [collisionRoot2Minus_def]; push_cast; ring]
    intro hEq
    have hβ_eq := ((kawaharaOmega_deltaN2_madd1_eq_iff hβ (Or.inr rfl)).mp hEq).2
    rw [hβ_eq, show (3 : ℝ) / (5 * (27 / 95)) - 2 = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hge
    norm_num at hge

/-! ## Section 4: Ellipse Vertical-Axis Degeneracy Points -/

/-- At $\Delta n = 1$ and $\beta = 5/7$, $\beta$ is admissible and nonresonant, and
$c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$. -/
theorem deltaN1_cgSum_eq_zero_at_five_sevenths :
    IsCollisionBeta 1 (5 / 7) ∧ IsNonresonantBeta (5 / 7) ∧
      kawaharaGroupVelocity (5 / 7) (floquetExponent1 (5 / 7) + ((0 : ℤ) : ℝ)) +
        kawaharaGroupVelocity (5 / 7) (floquetExponent1 (5 / 7) + ((-1 : ℤ) : ℝ)) = 0 := by
  have hcol : IsCollisionBeta 1 (5 / 7) := by rw [isCollisionBeta_one_iff]; norm_num
  have hμ : floquetExponent1 (5 / 7) = 1 / 5 := by
    rw [floquetExponent1_def, show (12 : ℝ) / (5 * (5 / 7)) - 3 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hcol, isNonresonantBeta_of_isCollisionBeta_one hcol, ?_⟩
  rw [hμ, kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]; norm_num

/-- At $\Delta n = 2$ and $\beta = 5/18$, $\beta$ is admissible and nonresonant, the collision
occurs at $\mu_0 = 2/5, n = -1, m = 1$ with $k_3 = -3/5$, and
$c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$. -/
theorem deltaN2_cgSum_eq_zero_at_five_eighteenths :
    IsCollisionBeta 2 (5 / 18) ∧ IsNonresonantBeta (5 / 18) ∧
      collisionRoot2Plus (5 / 18) = -3 / 5 ∧
      IsNonzeroCollision (5 / 18) (2 / 5) 1 (-1) ∧
      kawaharaGroupVelocity (5 / 18) ((2 / 5 : ℝ) + ((1 : ℤ) : ℝ)) +
        kawaharaGroupVelocity (5 / 18) ((2 / 5 : ℝ) + ((-1 : ℤ) : ℝ)) = 0 := by
  have hcol : IsCollisionBeta 2 (5 / 18) := by rw [isCollisionBeta_two_iff]; norm_num
  have hroot : collisionRoot2Plus (5 / 18) = -3 / 5 := by
    rw [collisionRoot2Plus_def, show (3 : ℝ) / (5 * (5 / 18)) - 2 = (2 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hcol, isNonresonantBeta_of_isCollisionBeta_two hcol, hroot, ?_, ?_⟩
  · rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
    constructor <;> norm_num
  · rw [kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]; norm_num

end Papers.arxiv_2101_06601
