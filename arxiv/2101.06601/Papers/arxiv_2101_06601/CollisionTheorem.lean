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

public import Papers.arxiv_2101_06601.Defs
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Nonzero Eigenvalue Collisions, Krein Signatures, and Group-Velocity Nondegeneracy

This module formalizes Section 3.2 and the Section 7 Appendix of Creedon, Deconinck, and
Trichtchenko, *High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **The Collision Polynomial $F(k; \Delta n)$ (Appendix, (7.1)–(7.3))**: The quartic collision
   polynomial $F(k; \Delta n) = (\Omega(k) - \Omega(k + \Delta n)) / \Delta n$, its reflection
   symmetry $F(-(k + \Delta n); \Delta n) = F(k; \Delta n)$ about $k = -\Delta n / 2$, its
   centered biquadratic form in $y = k + \Delta n / 2$, and its quadratic representation in the
   Krein product $p = k(k + \Delta n)$.
2. **Case 1 ($\Delta n = 1$, (7.4)–(7.6))**: Exact factorization, root locations in $(-1, -1/2)$
   and $(-1/2, 0)$, non-vanishing of $\Omega$ at the roots, and existence and uniqueness of the
   Floquet exponent $\mu_0 \in [0, 1/2]$ and mode pair $(m, n) = (0, -1)$.
3. **Case 2 ($\Delta n = 2$, (7.7)) and Boundary Analysis at $\beta = 4/15$**: Double root at
   $k = -1$, simple roots $k_{3,4} = -1 \pm \sqrt{3/(5\beta) - 2}$, explicit verification of the
   paper's remark that $\mu_0 = 1/2$ is attained at $\beta = 4/15$ (where both $(m, n) = (1, -1)$
   and $(m, n) = (0, -2)$ collide at $\mu_0 = 1/2$), and uniqueness of $\mu_0 \in [0, 1/2]$ for
   all $\beta \in (1/5, 3/10)$ together with uniqueness of $(m, n)$ for $\beta \neq 4/15$.
4. **Case 3 ($\Delta n \ge 3$, (7.8)), Full Theorem 1, and Automatic Opposite Krein Signatures
   ((3.12))**: Negativity of the quartic discriminant $\Delta_k[F] < 0$, existence of a unique pair
   of symmetric real roots $k_2 < -\Delta n / 2 < k_1 < 0$, the origin-collision remark at the
   upper boundary $\beta = 1/((\Delta n / 2)^2 + 1)$, non-vanishing $\Omega(k) \neq 0$ under the
   nonresonance condition, full Theorem 1 for all $\Delta n \ge 1$, and the automatic opposite
   Krein signature inequality $(\mu_0 + n)(\mu_0 + m) < 0$.
5. **Corollaries 1 and 2 (Appendix, (7.9)–(7.11))**: Group-velocity mismatch
   $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$ at every nonzero collision, and the closed-form identity
   $\mathcal{S}_2 = \sigma^2 / (2(1 - 5\beta)) \neq 0$ for $\Delta n = 2$.
-/

public section

namespace Papers.arxiv_2101_06601

open Real

/-! ## Part 1: The Collision Polynomial $F(k; \Delta n)$ -/

/-- The quartic collision polynomial $F(k; \Delta n)$ from Appendix (7.2):
$F(k; \Delta n) = 5\beta k^4 + 10\beta \Delta n k^3 + (10\beta (\Delta n)^2 - 3) k^2
  + (5\beta (\Delta n)^3 - 3\Delta n) k + \beta (\Delta n)^4 - (\Delta n)^2 + 1 - \beta$. -/
def collisionPoly (β Δn k : ℝ) : ℝ :=
  5 * β * k ^ 4 + 10 * β * Δn * k ^ 3 + (10 * β * Δn ^ 2 - 3) * k ^ 2 +
    (5 * β * Δn ^ 3 - 3 * Δn) * k + β * Δn ^ 4 - Δn ^ 2 + 1 - β

theorem collisionPoly_def (β Δn k : ℝ) :
    collisionPoly β Δn k =
      5 * β * k ^ 4 + 10 * β * Δn * k ^ 3 + (10 * β * Δn ^ 2 - 3) * k ^ 2 +
        (5 * β * Δn ^ 3 - 3 * Δn) * k + β * Δn ^ 4 - Δn ^ 2 + 1 - β := by rfl

/-- Difference relation (7.1)–(7.2):
$\Delta n \cdot F(k; \Delta n) = \Omega(k) - \Omega(k + \Delta n)$. -/
theorem mul_collisionPoly (β Δn k : ℝ) :
    Δn * collisionPoly β Δn k = kawaharaOmega β k - kawaharaOmega β (k + Δn) := by
  rw [collisionPoly_def, kawaharaOmega_def, kawaharaOmega_def]
  ring

/-- Difference-quotient form of $F(k; \Delta n)$ for $\Delta n \neq 0$. -/
theorem collisionPoly_eq_div (β : ℝ) {Δn : ℝ} (hΔ : Δn ≠ 0) (k : ℝ) :
    collisionPoly β Δn k = (kawaharaOmega β k - kawaharaOmega β (k + Δn)) / Δn := by
  rw [eq_div_iff hΔ, mul_comm, mul_collisionPoly]

/-- For $\Delta n \neq 0$, $F(k; \Delta n) = 0$ if and only if
$\Omega(k + \Delta n) = \Omega(k)$. -/
theorem collisionPoly_eq_zero_iff (β : ℝ) {Δn : ℝ} (hΔ : Δn ≠ 0) (k : ℝ) :
    collisionPoly β Δn k = 0 ↔ kawaharaOmega β (k + Δn) = kawaharaOmega β k := by
  rw [← mul_eq_zero_iff_left hΔ, mul_collisionPoly, sub_eq_zero, eq_comm]

/-- Reflection symmetry (7.3) of $F(k; \Delta n)$ about $k = -\Delta n / 2$:
$F(-(k + \Delta n); \Delta n) = F(k; \Delta n)$. -/
theorem collisionPoly_symm (β Δn k : ℝ) :
    collisionPoly β Δn (-(k + Δn)) = collisionPoly β Δn k := by
  rw [collisionPoly_def, collisionPoly_def]
  ring

/-- Centered biquadratic form of $F(k; \Delta n)$ in $y = k + \Delta n / 2$
(i.e. $k = y - \Delta n / 2$). -/
theorem collisionPoly_centered (β Δn y : ℝ) :
    collisionPoly β Δn (y - Δn / 2) =
      5 * β * y ^ 4 + (5 / 2 * β * Δn ^ 2 - 3) * y ^ 2 +
        (Δn ^ 2 / 4 - 1) * (β * (Δn ^ 2 / 4 + 1) - 1) := by
  rw [collisionPoly_def]
  ring

/-- Representation of $F(k; \Delta n)$ as a quadratic polynomial in the Krein signature product
$k(k + \Delta n)$. -/
theorem collisionPoly_quad_product (β Δn k : ℝ) :
    collisionPoly β Δn k =
      5 * β * (k * (k + Δn)) ^ 2 + (5 * β * Δn ^ 2 - 3) * (k * (k + Δn)) +
        (Δn ^ 2 - 1) * (β * (Δn ^ 2 + 1) - 1) := by
  rw [collisionPoly_def]
  ring

/-- Value of $F(k; \Delta n)$ at $k = 0$:
$F(0; \Delta n) = ((\Delta n)^2 - 1)(\beta((\Delta n)^2 + 1) - 1)$. -/
theorem collisionPoly_zero (β Δn : ℝ) :
    collisionPoly β Δn 0 = (Δn ^ 2 - 1) * (β * (Δn ^ 2 + 1) - 1) := by
  rw [collisionPoly_def]
  ring

/-- Value of $F(k; \Delta n)$ at $k = -1$:
$F(-1; \Delta n) = (\Delta n - 1)(\Delta n - 2)(\beta(1 + (\Delta n - 1)^2) - 1)$. -/
theorem collisionPoly_neg_one (β Δn : ℝ) :
    collisionPoly β Δn (-1) =
      (Δn - 1) * (Δn - 2) * (β * (1 + (Δn - 1) ^ 2) - 1) := by
  rw [collisionPoly_def]
  ring

/-- Centered difference of group velocities at $k = y - \Delta n / 2$ and
$k + \Delta n = y + \Delta n / 2$. -/
theorem kawaharaGroupVelocity_sub_centered (β Δn y : ℝ) :
    kawaharaGroupVelocity β (y - Δn / 2) - kawaharaGroupVelocity β (y + Δn / 2) =
      Δn * y * (20 * β * y ^ 2 + 5 * β * Δn ^ 2 - 6) := by
  rw [kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]
  ring

/-! ## Helper Lemmas on `IsCollisionBeta` and Non-Origin Verification -/

/-- For $\Delta n \ge 1$ and `IsCollisionBeta Δn β`, we have
$\beta > \frac{1}{1 + (\Delta n)^2} > 0$, $\beta < \frac{1}{1 + (\Delta n / 2)^2}$, and
$5\beta (\Delta n)^2 - 3 > 0$. -/
theorem isCollisionBeta_bounds {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ} (hβ : IsCollisionBeta Δn β) :
    1 / (1 + (Δn : ℝ) ^ 2) < β ∧
      β < 1 / (1 + ((Δn : ℝ) / 2) ^ 2) ∧ 0 < 5 * β * (Δn : ℝ) ^ 2 - 3 ∧ 0 < β := by
  by_cases hΔ1 : Δn = 1
  · subst hΔ1
    obtain ⟨hlow, hhigh⟩ := (isCollisionBeta_one_iff β).mp hβ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  · by_cases hΔ2 : Δn = 2
    · subst hΔ2
      obtain ⟨hlow, hhigh⟩ := (isCollisionBeta_two_iff β).mp hβ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
    · have h3 : 3 ≤ Δn := by omega
      obtain ⟨hlow, hhigh⟩ := (isCollisionBeta_of_three_le h3 β).mp hβ
      have hΔ3 : (3 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h3
      have hpos_denom : (0 : ℝ) < 1 + (Δn : ℝ) ^ 2 := by positivity
      have hβ_pos : 0 < β := lt_trans (by positivity) hlow
      have hmul : 1 < β * (1 + (Δn : ℝ) ^ 2) := (div_lt_iff₀ hpos_denom).mp hlow
      have h5 : 0 < 5 * β * (Δn : ℝ) ^ 2 - 3 := by
        have : (9 : ℝ) ≤ (Δn : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact ⟨hlow, hhigh, h5, hβ_pos⟩

/-- Automatic opposite-sign Krein signature theorem (Section 3.2, (3.12), line 248):
For any $\Delta n \ge 1$ and $\beta$ satisfying `IsCollisionBeta Δn β`, every root $k$ of
$F(k; \Delta n) = 0$ with $\Omega(k) \neq 0$ satisfies $k(k + \Delta n) < 0$. -/
theorem mul_add_neg_of_collisionPoly_eq_zero {Δn : ℕ} (h1 : 1 ≤ Δn) {β k : ℝ}
    (hβ : IsCollisionBeta Δn β) (hF : collisionPoly β (Δn : ℝ) k = 0)
    (hΩ : kawaharaOmega β k ≠ 0) :
    k * (k + (Δn : ℝ)) < 0 := by
  obtain ⟨hlow, _, h5, hβ_pos⟩ := isCollisionBeta_bounds h1 hβ
  have hΔ_real : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
  have hΔ_sq : (0 : ℝ) ≤ (Δn : ℝ) ^ 2 - 1 := by nlinarith
  have hpos_denom : (0 : ℝ) < 1 + (Δn : ℝ) ^ 2 := by positivity
  have hβ_low : 0 < β * ((Δn : ℝ) ^ 2 + 1) - 1 := by
    have h := (div_lt_iff₀ hpos_denom).mp hlow
    linarith
  by_contra hnot
  push Not at hnot
  have hquad := collisionPoly_quad_product β (Δn : ℝ) k
  rw [hF] at hquad
  rcases eq_or_lt_of_le hnot with hp0 | hp_pos
  · rw [← hp0] at hquad
    have hconst : ((Δn : ℝ) ^ 2 - 1) * (β * ((Δn : ℝ) ^ 2 + 1) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hconst with hΔ1 | hβ1
    · have hΔ_eq1 : (Δn : ℝ) = 1 := by nlinarith
      rw [hΔ_eq1] at hp0
      rcases mul_eq_zero.mp hp0.symm with hk0 | hk1
      · exact hΩ (by rw [hk0, kawaharaOmega_zero])
      · exact hΩ (by rw [show k = -1 by linarith, kawaharaOmega_neg_one])
    · linarith
  · have hterm1 : 0 < 5 * β * (k * (k + (Δn : ℝ))) ^ 2 := by positivity
    have hterm2 : 0 < (5 * β * (Δn : ℝ) ^ 2 - 3) * (k * (k + (Δn : ℝ))) := mul_pos h5 hp_pos
    have hterm3 : 0 ≤ ((Δn : ℝ) ^ 2 - 1) * (β * ((Δn : ℝ) ^ 2 + 1) - 1) :=
      mul_nonneg hΔ_sq (le_of_lt hβ_low)
    linarith

/-- Equation (3.12) in Section 3.2 (line 248): for any $\beta$ satisfying (3.10a)–(3.10b) and any
$\mu_0, m, n$ with $m - n = \Delta n \ge 1$ satisfying the nonzero collision condition (3.9),
the opposite-sign Krein signature condition $(\mu_0 + n)(\mu_0 + m) < 0$ holds automatically. -/
theorem hasOppositeKreinSignatures_of_isNonzeroCollision {Δn : ℕ} (h1 : 1 ≤ Δn)
    {β μ₀ : ℝ} {m n : ℤ} (hβ : IsCollisionBeta Δn β) (hmn : m - n = (Δn : ℤ))
    (hcol : IsNonzeroCollision β μ₀ m n) :
    HasOppositeKreinSignatures μ₀ m n := by
  have hΔ_ne : (Δn : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
    linarith
  rw [isNonzeroCollision_iff_omega] at hcol
  rcases hcol with ⟨hΩ_eq, hΩ_ne⟩
  have hm_eq : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
    have : (m : ℝ) - (n : ℝ) = (Δn : ℝ) := by exact_mod_cast hmn
    linarith
  have hF : collisionPoly β (Δn : ℝ) (μ₀ + (n : ℝ)) = 0 := by
    rw [collisionPoly_eq_zero_iff β hΔ_ne, ← hm_eq, hΩ_eq]
  rw [hasOppositeKreinSignatures_iff, hm_eq]
  exact mul_add_neg_of_collisionPoly_eq_zero h1 hβ hF hΩ_ne

/-- Appendix non-origin verification (lines 668–669): if $\beta$ satisfies `IsNonresonantBeta β`
and `IsCollisionBeta Δn β` ($\Delta n \ge 1$), then any root $k \in (-\Delta n, 0) \setminus \{-1\}$
of $F(k; \Delta n) = 0$ satisfies $\Omega(k) \neq 0$. -/
theorem kawaharaOmega_ne_zero_of_collisionPoly_eq_zero {Δn : ℕ} (h1 : 1 ≤ Δn) {β k : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β)
    (hk_mem : k ∈ Set.Ioo (-(Δn : ℝ)) 0) (hk_ne : k ≠ -1)
    (hF : collisionPoly β (Δn : ℝ) k = 0) :
    kawaharaOmega β k ≠ 0 := by
  obtain ⟨_, hhigh, _, hβ_pos⟩ := isCollisionBeta_bounds h1 hβ_col
  have hΔ_pos : (0 : ℝ) < (Δn : ℝ) := by
    have : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
    linarith
  intro hΩk
  have hΩk_add : kawaharaOmega β (k + (Δn : ℝ)) = 0 := by
    have h := (collisionPoly_eq_zero_iff β (ne_of_gt hΔ_pos) k).mp hF
    rw [h, hΩk]
  rcases hk_mem with ⟨hk_gt, hk_lt⟩
  have hk_factor := (kawaharaOmega_eq_zero_iff β k).mp hΩk
  have hk_res : β * (1 + k ^ 2) = 1 := by
    rcases hk_factor with rfl | rfl | hkm1 | hres
    · linarith
    · linarith
    · exact False.elim (hk_ne hkm1)
    · exact hres
  rcases (kawaharaOmega_eq_zero_iff β (k + (Δn : ℝ))).mp hΩk_add with
    hkadd0 | hkadd1 | hkadd_neg1 | hkadd_res
  · linarith
  · have hk_eq : k = 1 - (Δn : ℝ) := by linarith
    by_cases hΔ2 : Δn ≤ 2
    · have hcases : Δn = 1 ∨ Δn = 2 := by omega
      rcases hcases with rfl | rfl
      · push_cast at hk_eq; linarith
      · push_cast at hk_eq; exact hk_ne (by linarith)
    · have hN : (1 : ℤ) < (Δn : ℤ) - 1 := by omega
      rw [isNonresonantBeta_iff] at hβ_nr
      apply hβ_nr ((Δn : ℤ) - 1) hN
      have hcast : (((Δn : ℤ) - 1 : ℤ) : ℝ) ^ 2 = k ^ 2 := by
        push_cast; rw [hk_eq]; ring
      have hpos : (0 : ℝ) < 1 + (((Δn : ℤ) - 1 : ℤ) : ℝ) ^ 2 := by positivity
      rw [eq_div_iff (ne_of_gt hpos), hcast]
      linarith
  · linarith
  · have hsub : β * (k ^ 2 - (k + (Δn : ℝ)) ^ 2) = 0 := by linarith
    have hsq : k ^ 2 = (k + (Δn : ℝ)) ^ 2 := by
      rcases mul_eq_zero.mp hsub with hβ0 | h0 <;> linarith
    have hdiff : (2 * k + (Δn : ℝ)) * (Δn : ℝ) = 0 := by linarith
    have hk_mid : k = -(Δn : ℝ) / 2 := by
      rcases mul_eq_zero.mp hdiff with h2k | hΔ0 <;> linarith
    rw [hk_mid] at hk_res
    have hpos : (0 : ℝ) < 1 + ((Δn : ℝ) / 2) ^ 2 := by positivity
    have hβ_eq : β = 1 / (1 + ((Δn : ℝ) / 2) ^ 2) := by
      rw [eq_div_iff (ne_of_gt hpos)]; linarith
    linarith

/-! ## Part 2: Case 1 ($\Delta n = 1$) -/

/-- Exact factorization of $F(k; 1)$:
$F(k; 1) = k(k + 1)(5\beta k^2 + 5\beta k + 5\beta - 3)$. -/
theorem collisionPoly_one_factor (β k : ℝ) :
    collisionPoly β 1 k = k * (k + 1) * (5 * β * k ^ 2 + 5 * β * k + 5 * β - 3) := by
  rw [collisionPoly_def]
  ring

/-- The upper non-integer root $k_3 = \frac{-1 + \sqrt{\frac{12}{5\beta} - 3}}{2}$ of $F(k; 1)$
from (7.4). -/
noncomputable def collisionRoot1Plus (β : ℝ) : ℝ :=
  (-1 + Real.sqrt (12 / (5 * β) - 3)) / 2

/-- The lower non-integer root $k_4 = \frac{-1 - \sqrt{\frac{12}{5\beta} - 3}}{2}$ of $F(k; 1)$
from (7.4). -/
noncomputable def collisionRoot1Minus (β : ℝ) : ℝ :=
  (-1 - Real.sqrt (12 / (5 * β) - 3)) / 2

theorem collisionRoot1Plus_def (β : ℝ) :
    collisionRoot1Plus β = (-1 + Real.sqrt (12 / (5 * β) - 3)) / 2 := by rfl

theorem collisionRoot1Minus_def (β : ℝ) :
    collisionRoot1Minus β = (-1 - Real.sqrt (12 / (5 * β) - 3)) / 2 := by rfl

/-- Symmetry relation $k_4 = -(k_3 + 1)$ between the two non-integer roots of $F(k; 1)$. -/
theorem collisionRoot1_symm (β : ℝ) :
    collisionRoot1Minus β = -(collisionRoot1Plus β + 1) := by
  rw [collisionRoot1Minus_def, collisionRoot1Plus_def]
  ring

/-- Under `IsCollisionBeta 1 β` ($3/5 < \beta < 4/5$), the radicand satisfies
$0 < \frac{12}{5\beta} - 3 < 1$ (7.5). -/
theorem collisionRoot1_radicand_bounds {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    0 < 12 / (5 * β) - 3 ∧ 12 / (5 * β) - 3 < 1 := by
  rw [isCollisionBeta_one_iff] at hβ
  have h5β : 0 < 5 * β := by linarith
  exact ⟨by rw [sub_pos, lt_div_iff₀ h5β]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ h5β]; linarith⟩

/-- Under `IsCollisionBeta 1 β`, $k_3 \in (-1/2, 0)$. -/
theorem collisionRoot1Plus_mem_Ioo {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    collisionRoot1Plus β ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
  obtain ⟨hpos, hlt1⟩ := collisionRoot1_radicand_bounds hβ
  have hsqrt_pos : 0 < Real.sqrt (12 / (5 * β) - 3) := Real.sqrt_pos.mpr hpos
  have hsqrt_lt1 : Real.sqrt (12 / (5 * β) - 3) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hpos) hlt1
  rw [Set.mem_Ioo, collisionRoot1Plus_def]
  constructor <;> linarith

/-- Under `IsCollisionBeta 1 β`, $k_4 \in (-1, -1/2)$. -/
theorem collisionRoot1Minus_mem_Ioo {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    collisionRoot1Minus β ∈ Set.Ioo (-1 : ℝ) (-1 / 2) := by
  obtain ⟨hgt, hlt⟩ := collisionRoot1Plus_mem_Ioo hβ
  rw [Set.mem_Ioo, collisionRoot1_symm]
  constructor <;> linarith

/-- Complete root characterization of $F(k; 1) = 0$ under `IsCollisionBeta 1 β`. -/
theorem collisionPoly_one_eq_zero_iff {β : ℝ} (hβ : IsCollisionBeta 1 β) (k : ℝ) :
    collisionPoly β 1 k = 0 ↔
      k = 0 ∨ k = -1 ∨ k = collisionRoot1Plus β ∨ k = collisionRoot1Minus β := by
  obtain ⟨hpos, _⟩ := collisionRoot1_radicand_bounds hβ
  rw [isCollisionBeta_one_iff] at hβ
  have hβ_ne : β ≠ 0 := by linarith
  have h5β : 5 * β ≠ 0 := by linarith
  have hsq : Real.sqrt (12 / (5 * β) - 3) ^ 2 = 12 / (5 * β) - 3 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hquad : 5 * β * k ^ 2 + 5 * β * k + 5 * β - 3 =
      5 * β * ((k - collisionRoot1Plus β) * (k - collisionRoot1Minus β)) := by
    rw [collisionRoot1Plus_def, collisionRoot1Minus_def]
    calc 5 * β * k ^ 2 + 5 * β * k + 5 * β - 3
        = 5 * β * ((k + 1 / 2) ^ 2 - (12 / (5 * β) - 3) / 4) := by
            field_simp [hβ_ne]; ring
      _ = 5 * β * ((k + 1 / 2) ^ 2 - (Real.sqrt (12 / (5 * β) - 3)) ^ 2 / 4) := by rw [hsq]
      _ = 5 * β * ((k - (-1 + Real.sqrt (12 / (5 * β) - 3)) / 2) *
            (k - (-1 - Real.sqrt (12 / (5 * β) - 3)) / 2)) := by ring
  rw [collisionPoly_one_factor, hquad]
  simp only [mul_eq_zero, sub_eq_zero, h5β, false_or]
  constructor
  · rintro ((hk0 | hk1) | (hk3 | hk4))
    · exact Or.inl hk0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl hk3))
    · exact Or.inr (Or.inr (Or.inr hk4))
  · rintro (hk0 | hk1 | hk3 | hk4)
    · exact Or.inl (Or.inl hk0)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (Or.inl hk3)
    · exact Or.inr (Or.inr hk4)

/-- For $\Delta n = 1$, $\Omega(k_3) \neq 0$ and $\Omega(k_4) \neq 0$ under
`IsCollisionBeta 1 β`. -/
theorem kawaharaOmega_collisionRoot1Plus_ne_zero {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    kawaharaOmega β (collisionRoot1Plus β) ≠ 0 := by
  obtain ⟨hgt, hlt⟩ := collisionRoot1Plus_mem_Ioo hβ
  have hβ' := (isCollisionBeta_one_iff β).mp hβ
  have hF : collisionPoly β 1 (collisionRoot1Plus β) = 0 := by
    rw [collisionPoly_one_eq_zero_iff hβ]; exact Or.inr (Or.inr (Or.inl rfl))
  intro hΩ
  have hΩ_add : kawaharaOmega β (collisionRoot1Plus β + 1) = 0 := by
    have h := (collisionPoly_eq_zero_iff β one_ne_zero (collisionRoot1Plus β)).mp hF
    rw [h, hΩ]
  rcases (kawaharaOmega_eq_zero_iff β (collisionRoot1Plus β)).mp hΩ with h0 | h1 | hm1 | hres1
  · linarith
  · linarith
  · linarith
  · rcases (kawaharaOmega_eq_zero_iff β (collisionRoot1Plus β + 1)).mp hΩ_add with
      ha0 | ha1 | ham1 | hres2
    · linarith
    · linarith
    · linarith
    · have hsub : β * ((collisionRoot1Plus β + 1) ^ 2 - (collisionRoot1Plus β) ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.mp hsub with hβ0 | hsq <;> linarith

theorem kawaharaOmega_collisionRoot1Minus_ne_zero {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    kawaharaOmega β (collisionRoot1Minus β) ≠ 0 := by
  have hF : collisionPoly β 1 (collisionRoot1Plus β) = 0 := by
    rw [collisionPoly_one_eq_zero_iff hβ]; exact Or.inr (Or.inr (Or.inl rfl))
  have hΩ_eq := (collisionPoly_eq_zero_iff β one_ne_zero (collisionRoot1Plus β)).mp hF
  rw [collisionRoot1_symm, kawaharaOmega_neg, hΩ_eq]
  exact neg_ne_zero.mpr (kawaharaOmega_collisionRoot1Plus_ne_zero hβ)

/-- The unique Floquet exponent $\mu_0 = \frac{1 - \sqrt{\frac{12}{5\beta} - 3}}{2} \in (0, 1/2)$
for the $\Delta n = 1$ collision. -/
noncomputable def floquetExponent1 (β : ℝ) : ℝ :=
  (1 - Real.sqrt (12 / (5 * β) - 3)) / 2

theorem floquetExponent1_def (β : ℝ) :
    floquetExponent1 β = (1 - Real.sqrt (12 / (5 * β) - 3)) / 2 := by rfl

theorem floquetExponent1_add_neg_one (β : ℝ) :
    floquetExponent1 β + ((-1 : ℤ) : ℝ) = collisionRoot1Minus β := by
  rw [floquetExponent1_def, collisionRoot1Minus_def]
  push_cast
  ring

theorem floquetExponent1_mem_Ioo {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    floquetExponent1 β ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨hgt, hlt⟩ := collisionRoot1Minus_mem_Ioo hβ
  have heq : floquetExponent1 β = collisionRoot1Minus β + 1 := by
    rw [floquetExponent1_def, collisionRoot1Minus_def]; ring
  rw [Set.mem_Ioo, heq]
  constructor <;> linarith

/-- At $\Delta n = 1$, $\mu_0 = \text{floquetExponent1 } \beta$, $m = 0$, $n = -1$ satisfy the
nonzero eigenvalue collision condition (3.9) and opposite-sign Krein signature condition (3.12). -/
theorem isNonzeroCollision_one {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    IsNonzeroCollision β (floquetExponent1 β) 0 (-1) := by
  rw [isNonzeroCollision_iff_omega]
  have hn : floquetExponent1 β + ((-1 : ℤ) : ℝ) = collisionRoot1Minus β :=
    floquetExponent1_add_neg_one β
  have hm : floquetExponent1 β + ((0 : ℤ) : ℝ) = collisionRoot1Minus β + 1 := by
    rw [← hn]; push_cast; ring
  rw [hn, hm]
  have hF : collisionPoly β 1 (collisionRoot1Minus β) = 0 := by
    rw [collisionPoly_one_eq_zero_iff hβ]; exact Or.inr (Or.inr (Or.inr rfl))
  exact ⟨((collisionPoly_eq_zero_iff β one_ne_zero (collisionRoot1Minus β)).mp hF).symm,
    kawaharaOmega_collisionRoot1Minus_ne_zero hβ⟩

theorem hasOppositeKreinSignatures_one {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    HasOppositeKreinSignatures (floquetExponent1 β) 0 (-1) :=
  hasOppositeKreinSignatures_of_isNonzeroCollision (by decide) hβ rfl (isNonzeroCollision_one hβ)

/-- **Theorem 1 for $\Delta n = 1$**: Under `IsCollisionBeta 1 β`, there exist a unique
$\mu_0 \in [0, 1/2]$ and unique integers $m, n \in \mathbb{Z}$ with $m - n = 1$ and
`IsNonzeroCollision β μ₀ m n`, namely $\mu_0 = \text{floquetExponent1 } \beta$, $m = 0$, and
$n = -1$. -/
theorem collision_one_eq_iff {β : ℝ} (hβ : IsCollisionBeta 1 β)
    (μ₀ : ℝ) (m n : ℤ) :
    (μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ m - n = 1 ∧ IsNonzeroCollision β μ₀ m n) ↔
      μ₀ = floquetExponent1 β ∧ m = 0 ∧ n = -1 := by
  constructor
  · rintro ⟨⟨hμ0, hμ12⟩, hmn, hcol⟩
    rw [isNonzeroCollision_iff_omega] at hcol
    rcases hcol with ⟨hΩ_eq, hΩ_ne⟩
    have hm_eq : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + 1 := by
      have : (m : ℝ) - (n : ℝ) = 1 := by exact_mod_cast hmn
      linarith
    have hF : collisionPoly β 1 (μ₀ + (n : ℝ)) = 0 := by
      rw [collisionPoly_eq_zero_iff β one_ne_zero, ← hm_eq, hΩ_eq]
    rw [collisionPoly_one_eq_zero_iff hβ] at hF
    rcases hF with hk0 | hk1 | hk3 | hk4
    · exfalso; exact hΩ_ne (by rw [hk0, kawaharaOmega_zero])
    · exfalso; exact hΩ_ne (by rw [hk1, kawaharaOmega_neg_one])
    · obtain ⟨hgt, hlt⟩ := collisionRoot1Plus_mem_Ioo hβ
      have hn_lt0 : (n : ℝ) < 0 := by linarith
      have hn_gt1 : (-1 : ℝ) < (n : ℝ) := by linarith
      have hn1 : n < 0 := by exact_mod_cast hn_lt0
      have hn2 : -1 < n := by exact_mod_cast hn_gt1
      omega
    · obtain ⟨hgt, hlt⟩ := collisionRoot1Minus_mem_Ioo hβ
      have hn_lt0 : (n : ℝ) < 0 := by linarith
      have hn_gt2 : (-2 : ℝ) < (n : ℝ) := by linarith
      have hn1 : n < 0 := by exact_mod_cast hn_lt0
      have hn2 : -2 < n := by exact_mod_cast hn_gt2
      have hn_eq : n = -1 := by omega
      have hm_eq0 : m = 0 := by omega
      have hμ_eq : μ₀ = floquetExponent1 β := by
        have h1 := floquetExponent1_add_neg_one β
        rw [hn_eq] at hk4
        linarith
      exact ⟨hμ_eq, hm_eq0, hn_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨hgt, hlt⟩ := floquetExponent1_mem_Ioo hβ
    exact ⟨⟨le_of_lt hgt, le_of_lt hlt⟩, rfl, isNonzeroCollision_one hβ⟩

/-! ## Part 3: Case 2 ($\Delta n = 2$) and Boundary Analysis at $\beta = 4/15$ -/

/-- Exact factorization of $F(k; 2)$:
$F(k; 2) = (k + 1)^2 (5\beta k^2 + 10\beta k + 15\beta - 3)$. -/
theorem collisionPoly_two_factor (β k : ℝ) :
    collisionPoly β 2 k = (k + 1) ^ 2 * (5 * β * k ^ 2 + 10 * β * k + 15 * β - 3) := by
  rw [collisionPoly_def]
  ring

/-- The upper non-trivial root $k_3 = -1 + \sqrt{\frac{3}{5\beta} - 2}$ of $F(k; 2)$ from (7.7). -/
noncomputable def collisionRoot2Plus (β : ℝ) : ℝ :=
  -1 + Real.sqrt (3 / (5 * β) - 2)

/-- The lower non-trivial root $k_4 = -1 - \sqrt{\frac{3}{5\beta} - 2}$ of $F(k; 2)$ from (7.7). -/
noncomputable def collisionRoot2Minus (β : ℝ) : ℝ :=
  -1 - Real.sqrt (3 / (5 * β) - 2)

theorem collisionRoot2Plus_def (β : ℝ) :
    collisionRoot2Plus β = -1 + Real.sqrt (3 / (5 * β) - 2) := by rfl

theorem collisionRoot2Minus_def (β : ℝ) :
    collisionRoot2Minus β = -1 - Real.sqrt (3 / (5 * β) - 2) := by rfl

/-- Symmetry relation $k_4 = -(k_3 + 2)$ between the two simple roots of $F(k; 2)$. -/
theorem collisionRoot2_symm (β : ℝ) :
    collisionRoot2Minus β = -(collisionRoot2Plus β + 2) := by
  rw [collisionRoot2Minus_def, collisionRoot2Plus_def]
  ring

/-- Under `IsCollisionBeta 2 β` ($1/5 < \beta < 3/10$), the radicand satisfies
$0 < \frac{3}{5\beta} - 2 < 1$. -/
theorem collisionRoot2_radicand_bounds {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    0 < 3 / (5 * β) - 2 ∧ 3 / (5 * β) - 2 < 1 := by
  rw [isCollisionBeta_two_iff] at hβ
  have h5β : 0 < 5 * β := by linarith
  exact ⟨by rw [sub_pos, lt_div_iff₀ h5β]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ h5β]; linarith⟩

/-- Under `IsCollisionBeta 2 β`, $k_3 \in (-1, 0)$ and $k_4 \in (-2, -1)$. -/
theorem collisionRoot2Plus_mem_Ioo {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    collisionRoot2Plus β ∈ Set.Ioo (-1 : ℝ) 0 := by
  obtain ⟨hpos, hlt1⟩ := collisionRoot2_radicand_bounds hβ
  have hsqrt_pos : 0 < Real.sqrt (3 / (5 * β) - 2) := Real.sqrt_pos.mpr hpos
  have hsqrt_lt1 : Real.sqrt (3 / (5 * β) - 2) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hpos) hlt1
  rw [Set.mem_Ioo, collisionRoot2Plus_def]
  constructor <;> linarith

theorem collisionRoot2Minus_mem_Ioo {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    collisionRoot2Minus β ∈ Set.Ioo (-2 : ℝ) (-1) := by
  obtain ⟨hgt, hlt⟩ := collisionRoot2Plus_mem_Ioo hβ
  rw [Set.mem_Ioo, collisionRoot2_symm]
  constructor <;> linarith

/-- Complete root characterization of $F(k; 2) = 0$ under `IsCollisionBeta 2 β`. -/
theorem collisionPoly_two_eq_zero_iff {β : ℝ} (hβ : IsCollisionBeta 2 β) (k : ℝ) :
    collisionPoly β 2 k = 0 ↔
      k = -1 ∨ k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β := by
  obtain ⟨hpos, _⟩ := collisionRoot2_radicand_bounds hβ
  rw [isCollisionBeta_two_iff] at hβ
  have hβ_ne : β ≠ 0 := by linarith
  have h5β : 5 * β ≠ 0 := by linarith
  have hsq : Real.sqrt (3 / (5 * β) - 2) ^ 2 = 3 / (5 * β) - 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hquad : 5 * β * k ^ 2 + 10 * β * k + 15 * β - 3 =
      5 * β * ((k - collisionRoot2Plus β) * (k - collisionRoot2Minus β)) := by
    rw [collisionRoot2Plus_def, collisionRoot2Minus_def]
    calc 5 * β * k ^ 2 + 10 * β * k + 15 * β - 3
        = 5 * β * ((k + 1) ^ 2 - (3 / (5 * β) - 2)) := by field_simp [hβ_ne]; ring
      _ = 5 * β * ((k + 1) ^ 2 - (Real.sqrt (3 / (5 * β) - 2)) ^ 2) := by rw [hsq]
      _ = 5 * β * ((k - (-1 + Real.sqrt (3 / (5 * β) - 2))) *
            (k - (-1 - Real.sqrt (3 / (5 * β) - 2)))) := by ring
  rw [collisionPoly_two_factor, hquad]
  simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, h5β, false_or]
  constructor
  · rintro (hk1 | (hk3 | hk4))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hk3)
    · exact Or.inr (Or.inr hk4)
  · rintro (hk1 | hk3 | hk4)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hk3)
    · exact Or.inr (Or.inr hk4)

/-- For $\Delta n = 2$, $\Omega(k_3) \neq 0$ and $\Omega(k_4) \neq 0$ under
`IsCollisionBeta 2 β`. -/
theorem kawaharaOmega_collisionRoot2Plus_ne_zero {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    kawaharaOmega β (collisionRoot2Plus β) ≠ 0 := by
  obtain ⟨hgt, hlt⟩ := collisionRoot2Plus_mem_Ioo hβ
  have hβ' := (isCollisionBeta_two_iff β).mp hβ
  have hF : collisionPoly β 2 (collisionRoot2Plus β) = 0 := by
    rw [collisionPoly_two_eq_zero_iff hβ]; exact Or.inr (Or.inl rfl)
  intro hΩ
  have hΩ_add : kawaharaOmega β (collisionRoot2Plus β + 2) = 0 := by
    have h := (collisionPoly_eq_zero_iff β two_ne_zero (collisionRoot2Plus β)).mp hF
    rw [h, hΩ]
  rcases (kawaharaOmega_eq_zero_iff β (collisionRoot2Plus β)).mp hΩ with h0 | h1 | hm1 | hres1
  · linarith
  · linarith
  · linarith
  · rcases (kawaharaOmega_eq_zero_iff β (collisionRoot2Plus β + 2)).mp hΩ_add with
      ha0 | ha1 | ham1 | hres2
    · linarith
    · linarith
    · linarith
    · have hsub : β * ((collisionRoot2Plus β + 2) ^ 2 - (collisionRoot2Plus β) ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.mp hsub with hβ0 | hsq <;> linarith

theorem kawaharaOmega_collisionRoot2Minus_ne_zero {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    kawaharaOmega β (collisionRoot2Minus β) ≠ 0 := by
  have hF : collisionPoly β 2 (collisionRoot2Plus β) = 0 := by
    rw [collisionPoly_two_eq_zero_iff hβ]; exact Or.inr (Or.inl rfl)
  have hΩ_eq := (collisionPoly_eq_zero_iff β two_ne_zero (collisionRoot2Plus β)).mp hF
  rw [collisionRoot2_symm, kawaharaOmega_neg, hΩ_eq]
  exact neg_ne_zero.mpr (kawaharaOmega_collisionRoot2Plus_ne_zero hβ)

/-- Appendix Remark (line 660): $\beta = 4/15$ satisfies both the nonresonance condition (2.12)
and the $\Delta n = 2$ collision condition (3.10a), and achieves $\mu_0 = 1/2$ with
$k_3 = -1/2$ and $k_4 = -3/2$. -/
theorem isNonresonantBeta_four_fifteenths : IsNonresonantBeta (4 / 15) := by
  rw [isNonresonantBeta_iff]
  intro N hN hEq
  have hpos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
  have hmul : (4 : ℝ) * (1 + (N : ℝ) ^ 2) = 15 := by
    have := (eq_div_iff (ne_of_gt hpos)).mp hEq; linarith
  have hN_sq : (N : ℝ) ^ 2 = 11 / 4 := by linarith
  by_cases hN3 : N ≤ 2
  · have hN_eq : N = 2 := by omega
    rw [hN_eq] at hN_sq; norm_num at hN_sq
  · have hN3_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    nlinarith

theorem isCollisionBeta_two_four_fifteenths : IsCollisionBeta 2 (4 / 15) := by
  rw [isCollisionBeta_two_iff]; norm_num

theorem collisionRoot2Plus_four_fifteenths : collisionRoot2Plus (4 / 15) = -1 / 2 := by
  rw [collisionRoot2Plus_def]
  have hrad : (3 : ℝ) / (5 * (4 / 15)) - 2 = (1 / 2) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num

theorem collisionRoot2Minus_four_fifteenths : collisionRoot2Minus (4 / 15) = -3 / 2 := by
  rw [collisionRoot2_symm, collisionRoot2Plus_four_fifteenths]; norm_num

/-- At $\beta = 4/15$ and $\mu_0 = 1/2 \in [0, 1/2]$, both $(m, n) = (1, -1)$ (from $k_3 = -1/2$)
and $(m, n) = (0, -2)$ (from $k_4 = -3/2$) satisfy $m - n = 2$ and `IsNonzeroCollision`. -/
theorem isNonzeroCollision_two_four_fifteenths_pair1 :
    IsNonzeroCollision (4 / 15) (1 / 2) 1 (-1) := by
  rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
  constructor <;> norm_num

theorem isNonzeroCollision_two_four_fifteenths_pair2 :
    IsNonzeroCollision (4 / 15) (1 / 2) 0 (-2) := by
  rw [isNonzeroCollision_iff_omega, kawaharaOmega_def, kawaharaOmega_def]
  constructor <;> norm_num

/-- Counterexample at the boundary $\mu_0 = 1/2$ ($\beta = 4/15$, $\Delta n = 2$, line 660):
the Floquet exponent $\mu_0 = 1/2 \in [0, 1/2]$ is unique, but the integer pair $(m, n)$ is not
unique on $[0, 1/2]$ without either excluding $\mu_0 = 1/2$ ($\beta \neq 4/15$) or selecting a
root branch. -/
theorem not_unique_collision_integers_at_four_fifteenths :
    IsNonresonantBeta (4 / 15) ∧ IsCollisionBeta 2 (4 / 15) ∧
      (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ((1 : ℤ) - (-1 : ℤ) = 2 ∧ IsNonzeroCollision (4 / 15) (1 / 2) 1 (-1)) ∧
      ((0 : ℤ) - (-2 : ℤ) = 2 ∧ IsNonzeroCollision (4 / 15) (1 / 2) 0 (-2)) ∧
      ((1 : ℤ), (-1 : ℤ)) ≠ ((0 : ℤ), (-2 : ℤ)) :=
  ⟨isNonresonantBeta_four_fifteenths, isCollisionBeta_two_four_fifteenths,
    by norm_num, ⟨by decide, isNonzeroCollision_two_four_fifteenths_pair1⟩,
    ⟨by decide, isNonzeroCollision_two_four_fifteenths_pair2⟩, by decide⟩

/-- The unique Floquet exponent $\mu_0 \in (0, 1/2]$ for the $\Delta n = 2$ collision:
$\mu_0 = \min\left(\sqrt{\frac{3}{5\beta} - 2}, 1 - \sqrt{\frac{3}{5\beta} - 2}\right)$. -/
noncomputable def floquetExponent2 (β : ℝ) : ℝ :=
  min (Real.sqrt (3 / (5 * β) - 2)) (1 - Real.sqrt (3 / (5 * β) - 2))

theorem floquetExponent2_mem_Ioc {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    floquetExponent2 β ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  obtain ⟨hgt, hlt⟩ := collisionRoot2Plus_mem_Ioo hβ
  rw [collisionRoot2Plus_def] at hgt hlt
  rw [Set.mem_Ioc, floquetExponent2]
  refine ⟨lt_min (by linarith) (by linarith), ?_⟩
  by_cases h : Real.sqrt (3 / (5 * β) - 2) ≤ 1 - Real.sqrt (3 / (5 * β) - 2)
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

/-- Characterization of all $\Delta n = 2$ nonzero collisions on $\mu_0 \in [0, 1/2]$:
either $(\mu_0, m, n) = (\sqrt{3/(5\beta) - 2}, 1, -1)$ (from $k_3$, when
$\sqrt{3/(5\beta) - 2} \le 1/2$) or $(\mu_0, m, n) = (1 - \sqrt{3/(5\beta) - 2}, 0, -2)$
(from $k_4$, when $\sqrt{3/(5\beta) - 2} \ge 1/2$). -/
theorem collision_two_iff {β : ℝ} (hβ : IsCollisionBeta 2 β) (μ₀ : ℝ) (m n : ℤ) :
    (μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ m - n = 2 ∧ IsNonzeroCollision β μ₀ m n) ↔
      (μ₀ = Real.sqrt (3 / (5 * β) - 2) ∧
        Real.sqrt (3 / (5 * β) - 2) ≤ 1 / 2 ∧ m = 1 ∧ n = -1) ∨
      (μ₀ = 1 - Real.sqrt (3 / (5 * β) - 2) ∧
        1 / 2 ≤ Real.sqrt (3 / (5 * β) - 2) ∧ m = 0 ∧ n = -2) := by
  obtain ⟨hgt3, hlt3⟩ := collisionRoot2Plus_mem_Ioo hβ
  obtain ⟨hgt4, hlt4⟩ := collisionRoot2Minus_mem_Ioo hβ
  constructor
  · rintro ⟨⟨hμ0, hμ12⟩, hmn, hcol⟩
    rw [isNonzeroCollision_iff_omega] at hcol
    rcases hcol with ⟨hΩ_eq, hΩ_ne⟩
    have hm_eq : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + 2 := by
      have : (m : ℝ) - (n : ℝ) = 2 := by exact_mod_cast hmn
      linarith
    have hF : collisionPoly β 2 (μ₀ + (n : ℝ)) = 0 := by
      rw [collisionPoly_eq_zero_iff β two_ne_zero, ← hm_eq, hΩ_eq]
    rw [collisionPoly_two_eq_zero_iff hβ] at hF
    rcases hF with hk1 | hk3 | hk4
    · exfalso; exact hΩ_ne (by rw [hk1, kawaharaOmega_neg_one])
    · have hn_lt0 : (n : ℝ) < 0 := by linarith
      have hn_gt2 : (-2 : ℝ) < (n : ℝ) := by linarith
      have hn_int : n < 0 ∧ -2 < n := ⟨by exact_mod_cast hn_lt0, by exact_mod_cast hn_gt2⟩
      have hn_eq : n = -1 := by omega
      have hm_eq1 : m = 1 := by omega
      rw [hn_eq, collisionRoot2Plus_def] at hk3
      push_cast at hk3
      exact Or.inl ⟨by linarith, by linarith, hm_eq1, hn_eq⟩
    · have hn_lt1 : (n : ℝ) < -1 := by linarith
      have hn_gt3 : (-3 : ℝ) < (n : ℝ) := by linarith
      have hn_int : n < -1 ∧ -3 < n := ⟨by exact_mod_cast hn_lt1, by exact_mod_cast hn_gt3⟩
      have hn_eq : n = -2 := by omega
      have hm_eq0 : m = 0 := by omega
      rw [hn_eq, collisionRoot2Minus_def] at hk4
      push_cast at hk4
      exact Or.inr ⟨by linarith, by linarith, hm_eq0, hn_eq⟩
  · rintro (⟨rfl, hle, rfl, rfl⟩ | ⟨rfl, hge, rfl, rfl⟩)
    · rw [collisionRoot2Plus_def] at hgt3 hlt3
      refine ⟨⟨by linarith, hle⟩, by decide, ?_⟩
      rw [isNonzeroCollision_iff_omega]
      have hk : Real.sqrt (3 / (5 * β) - 2) + ((-1 : ℤ) : ℝ) = collisionRoot2Plus β := by
        rw [collisionRoot2Plus_def]; push_cast; ring
      have hkp2 : Real.sqrt (3 / (5 * β) - 2) + ((1 : ℤ) : ℝ) = collisionRoot2Plus β + 2 := by
        rw [collisionRoot2Plus_def]; push_cast; ring
      rw [hk, hkp2]
      have hF : collisionPoly β 2 (collisionRoot2Plus β) = 0 := by
        rw [collisionPoly_two_eq_zero_iff hβ]; exact Or.inr (Or.inl rfl)
      exact ⟨((collisionPoly_eq_zero_iff β two_ne_zero _).mp hF).symm,
        kawaharaOmega_collisionRoot2Plus_ne_zero hβ⟩
    · rw [collisionRoot2Plus_def] at hgt3 hlt3
      refine ⟨⟨by linarith, by linarith⟩, by decide, ?_⟩
      rw [isNonzeroCollision_iff_omega]
      have hk : 1 - Real.sqrt (3 / (5 * β) - 2) + ((-2 : ℤ) : ℝ) = collisionRoot2Minus β := by
        rw [collisionRoot2Minus_def]; push_cast; ring
      have hkp2 : 1 - Real.sqrt (3 / (5 * β) - 2) + ((0 : ℤ) : ℝ) =
          collisionRoot2Minus β + 2 := by
        rw [collisionRoot2Minus_def]; push_cast; ring
      rw [hk, hkp2]
      have hF : collisionPoly β 2 (collisionRoot2Minus β) = 0 := by
        rw [collisionPoly_two_eq_zero_iff hβ]; exact Or.inr (Or.inr rfl)
      exact ⟨((collisionPoly_eq_zero_iff β two_ne_zero _).mp hF).symm,
        kawaharaOmega_collisionRoot2Minus_ne_zero hβ⟩

/-- **Theorem 1 for $\Delta n = 2$ (Floquet exponent uniqueness)**: Under `IsCollisionBeta 2 β`,
there exists a unique $\mu_0 \in [0, 1/2]$ for which there exist $m, n \in \mathbb{Z}$ with
$m - n = 2$ and `IsNonzeroCollision β μ₀ m n`, namely $\mu_0 = \text{floquetExponent2 } \beta$. -/
theorem existsUnique_floquetExponent_collision_two {β : ℝ} (hβ : IsCollisionBeta 2 β) :
    ∃! μ₀ : ℝ, μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∃ m n : ℤ, m - n = 2 ∧ IsNonzeroCollision β μ₀ m n := by
  refine ⟨floquetExponent2 β, ?_, ?_⟩
  · obtain ⟨hgt, hle⟩ := floquetExponent2_mem_Ioc hβ
    refine ⟨⟨le_of_lt hgt, hle⟩, ?_⟩
    by_cases h : Real.sqrt (3 / (5 * β) - 2) ≤ 1 / 2
    · refine ⟨1, -1, ?_⟩
      have hμ : floquetExponent2 β = Real.sqrt (3 / (5 * β) - 2) := min_eq_left (by linarith)
      have hiff := (collision_two_iff hβ (floquetExponent2 β) 1 (-1)).mpr
        (Or.inl ⟨hμ, h, rfl, rfl⟩)
      exact ⟨hiff.2.1, hiff.2.2⟩
    · refine ⟨0, -2, ?_⟩
      push Not at h
      have hμ : floquetExponent2 β = 1 - Real.sqrt (3 / (5 * β) - 2) :=
        min_eq_right (by linarith)
      have hiff := (collision_two_iff hβ (floquetExponent2 β) 0 (-2)).mpr
        (Or.inr ⟨hμ, le_of_lt h, rfl, rfl⟩)
      exact ⟨hiff.2.1, hiff.2.2⟩
  · rintro μ₀ ⟨hμ, m, n, hmn, hcol⟩
    rcases (collision_two_iff hβ μ₀ m n).mp ⟨hμ, hmn, hcol⟩ with
      ⟨rfl, hle, _, _⟩ | ⟨rfl, hge, _, _⟩
    · exact (min_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith)).symm

/-- **Repaired Theorem 1 for $\Delta n = 2$ (Integer uniqueness for $\beta \neq 4/15$)**:
When $\beta \neq 4/15$ (equivalently $\mu_0 < 1/2$), the integer pair $(m, n)$ is also unique. -/
theorem collision_two_integers_unique_of_ne_four_fifteenths {β : ℝ}
    (hβ : IsCollisionBeta 2 β) (hβ_ne : β ≠ 4 / 15)
    {μ₀ : ℝ} {m₁ n₁ m₂ n₂ : ℤ}
    (h1 : μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ m₁ - n₁ = 2 ∧ IsNonzeroCollision β μ₀ m₁ n₁)
    (h2 : μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ m₂ - n₂ = 2 ∧ IsNonzeroCollision β μ₀ m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨hpos, _⟩ := collisionRoot2_radicand_bounds hβ
  have hsqrt_ne : Real.sqrt (3 / (5 * β) - 2) ≠ 1 / 2 := by
    intro hEq
    have hsq : Real.sqrt (3 / (5 * β) - 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hEq]
    rw [Real.sq_sqrt (le_of_lt hpos)] at hsq
    rw [isCollisionBeta_two_iff] at hβ
    have h5β : 5 * β ≠ 0 := by linarith
    apply hβ_ne
    have : 3 = (9 / 4 : ℝ) * (5 * β) := by
      have := (div_eq_iff h5β).mp (show 3 / (5 * β) = 9 / 4 by linarith)
      linarith
    linarith
  rcases (collision_two_iff hβ μ₀ m₁ n₁).mp h1 with
    ⟨_, hle1, rfl, rfl⟩ | ⟨_, hge1, rfl, rfl⟩ <;>
  rcases (collision_two_iff hβ μ₀ m₂ n₂).mp h2 with
    ⟨_, hle2, rfl, rfl⟩ | ⟨_, hge2, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso; exact hsqrt_ne (le_antisymm hle1 hge2)
  · exfalso; exact hsqrt_ne (le_antisymm hle2 hge1)
  · exact ⟨rfl, rfl⟩

/-! ## Part 4: Case 3 ($\Delta n \ge 3$) and Full Theorem 1 -/

/-- The quartic discriminant formula $\Delta_k[F]$ from Appendix (7.8), line 663:
$\Delta_k[F] = 5\beta ((\Delta n)^2 - 4)(\beta((\Delta n)^2 + 4) - 4)
  \left(5\beta(\beta((\Delta n)^4 + 4) - 2((\Delta n)^2 + 2)) + 9\right)^2$. -/
def collisionDiscriminant (β Δn : ℝ) : ℝ :=
  5 * β * (Δn ^ 2 - 4) * (β * (Δn ^ 2 + 4) - 4) *
    (5 * β * (β * (Δn ^ 4 + 4) - 2 * (Δn ^ 2 + 2)) + 9) ^ 2

theorem collisionDiscriminant_def (β Δn : ℝ) :
    collisionDiscriminant β Δn =
      5 * β * (Δn ^ 2 - 4) * (β * (Δn ^ 2 + 4) - 4) *
        (5 * β * (β * (Δn ^ 4 + 4) - 2 * (Δn ^ 2 + 2)) + 9) ^ 2 := by rfl

private theorem collisionDiscriminant_inner_factor_identity (β Δn : ℝ) :
    4 * (5 * β * (β * (Δn ^ 4 + 4) - 2 * (Δn ^ 2 + 2)) + 9) =
      (5 * β * Δn ^ 2 - 6) ^ 2 - 5 * β * (Δn ^ 2 - 4) * (β * (Δn ^ 2 + 4) - 4) := by
  ring

/-- For $\Delta n \ge 3$ and `IsCollisionBeta Δn β`, the quartic discriminant (7.8) is strictly
negative: $\Delta_k[F] < 0$ (Appendix, line 665). -/
theorem collisionDiscriminant_neg {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) :
    collisionDiscriminant β (Δn : ℝ) < 0 := by
  obtain ⟨_, hhigh, _, hβ_pos⟩ := isCollisionBeta_bounds (by omega) hβ
  have hΔ_real : (3 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔ
  have hΔ_sq4 : (0 : ℝ) < (Δn : ℝ) ^ 2 - 4 := by nlinarith
  have hβ_high : β * ((Δn : ℝ) ^ 2 + 4) - 4 < 0 := by
    have hpos : (0 : ℝ) < 1 + ((Δn : ℝ) / 2) ^ 2 := by positivity
    have h := (lt_div_iff₀ hpos).mp hhigh
    linarith
  have hfirst_neg : 5 * β * ((Δn : ℝ) ^ 2 - 4) * (β * ((Δn : ℝ) ^ 2 + 4) - 4) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hβ_high
  have hinner_pos :
      0 < 5 * β * (β * ((Δn : ℝ) ^ 4 + 4) - 2 * ((Δn : ℝ) ^ 2 + 2)) + 9 := by
    have hid := collisionDiscriminant_inner_factor_identity β (Δn : ℝ)
    have hsq_nonneg : 0 ≤ (5 * β * (Δn : ℝ) ^ 2 - 6) ^ 2 := sq_nonneg _
    linarith
  rw [collisionDiscriminant_def]
  exact mul_neg_of_neg_of_pos hfirst_neg (sq_pos_of_pos hinner_pos)

/-- Appendix Remark (line 667): at the upper boundary $\beta = 1 / ((\Delta n / 2)^2 + 1)$,
$k_* = -\Delta n / 2$ is a root of $F(k; \Delta n) = 0$, but $\Omega(-\Delta n / 2) = 0$
(an eigenvalue collision at the origin in the complex spectral plane). -/
theorem collisionPoly_origin_collision_boundary (Δn : ℝ) :
    collisionPoly (1 / ((Δn / 2) ^ 2 + 1)) Δn (-Δn / 2) = 0 ∧
      kawaharaOmega (1 / ((Δn / 2) ^ 2 + 1)) (-Δn / 2) = 0 := by
  have hpos : (0 : ℝ) < (Δn / 2) ^ 2 + 1 := by positivity
  constructor
  · have h := collisionPoly_centered (1 / ((Δn / 2) ^ 2 + 1)) Δn 0
    have h0 : (0 : ℝ) - Δn / 2 = -Δn / 2 := by ring
    rw [h0] at h; rw [h]; field_simp [ne_of_gt hpos]; ring
  · rw [kawaharaOmega_factor]; field_simp [ne_of_gt hpos]; ring

/-- The positive biquadratic root $u_+ = y^2$ of the centered collision polynomial
$5\beta y^4 + B y^2 + C = 0$ for $\Delta n \ge 3$. -/
noncomputable def collisionBiquadRootSq (β Δn : ℝ) : ℝ :=
  (-(5 / 2 * β * Δn ^ 2 - 3) +
    Real.sqrt ((5 / 2 * β * Δn ^ 2 - 3) ^ 2 -
      20 * β * (Δn ^ 2 / 4 - 1) * (β * (Δn ^ 2 / 4 + 1) - 1))) / (10 * β)

/-- The upper real root $k_1 = -\Delta n / 2 + \sqrt{u_+}$ of $F(k; \Delta n)$ for
$\Delta n \ge 3$. -/
noncomputable def collisionRootPlus (β Δn : ℝ) : ℝ :=
  -Δn / 2 + Real.sqrt (collisionBiquadRootSq β Δn)

/-- The lower real root $k_2 = -\Delta n / 2 - \sqrt{u_+}$ of $F(k; \Delta n)$ for
$\Delta n \ge 3$. -/
noncomputable def collisionRootMinus (β Δn : ℝ) : ℝ :=
  -Δn / 2 - Real.sqrt (collisionBiquadRootSq β Δn)

theorem collisionRootPlus_def (β Δn : ℝ) :
    collisionRootPlus β Δn = -Δn / 2 + Real.sqrt (collisionBiquadRootSq β Δn) := by rfl

theorem collisionRootMinus_def (β Δn : ℝ) :
    collisionRootMinus β Δn = -Δn / 2 - Real.sqrt (collisionBiquadRootSq β Δn) := by rfl

theorem collisionRoot_symm (β Δn : ℝ) :
    collisionRootMinus β Δn = -(collisionRootPlus β Δn + Δn) := by
  rw [collisionRootMinus_def, collisionRootPlus_def]
  ring

/-- For $\Delta n \ge 3$ and `IsCollisionBeta Δn β`, `collisionBiquadRootSq β (Δn : ℝ)` satisfies
$0 < u_+ < (\Delta n / 2)^2$ and is the unique nonnegative root of the centered quadratic
$5\beta u^2 + (5/2 \beta \Delta n^2 - 3) u + C = 0$. -/
theorem collisionBiquadRootSq_properties {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) :
    0 < collisionBiquadRootSq β (Δn : ℝ) ∧
      collisionBiquadRootSq β (Δn : ℝ) < ((Δn : ℝ) / 2) ^ 2 ∧
      (∀ u : ℝ, 0 ≤ u →
        (5 * β * u ^ 2 + (5 / 2 * β * (Δn : ℝ) ^ 2 - 3) * u +
          ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1) = 0 ↔
            u = collisionBiquadRootSq β (Δn : ℝ))) := by
  obtain ⟨hlow, hhigh, _, hβ_pos⟩ := isCollisionBeta_bounds (by omega) hβ
  have hΔ_real : (3 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔ
  set B : ℝ := 5 / 2 * β * (Δn : ℝ) ^ 2 - 3
  set C : ℝ := ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1)
  set D : ℝ := B ^ 2 - 20 * β * ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1)
  have hC_neg : C < 0 := by
    have h1 : (0 : ℝ) < (Δn : ℝ) ^ 2 / 4 - 1 := by nlinarith
    have hpos : (0 : ℝ) < 1 + ((Δn : ℝ) / 2) ^ 2 := by positivity
    have h2 : β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1 < 0 := by
      have := (lt_div_iff₀ hpos).mp hhigh; linarith
    exact mul_neg_of_pos_of_neg h1 h2
  have hD_gt : B ^ 2 < D := by
    have : 20 * β * C < 0 := mul_neg_of_pos_of_neg (by positivity) hC_neg
    have hD_eq : D = B ^ 2 - 20 * β * C := by dsimp [D, C]; ring
    linarith
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg B) hD_gt
  have hsqrt_gt : |B| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg B) hD_gt
  have hB_lt : B < Real.sqrt D := lt_of_le_of_lt (le_abs_self B) hsqrt_gt
  have hnegB_lt : -B < Real.sqrt D := lt_of_le_of_lt (neg_le_abs B) hsqrt_gt
  have hnum_pos : 0 < -B + Real.sqrt D := by linarith
  have hu_pos : 0 < collisionBiquadRootSq β (Δn : ℝ) := by
    change 0 < (-B + Real.sqrt D) / (10 * β)
    exact div_pos hnum_pos (by positivity)
  set u_minus : ℝ := (-B - Real.sqrt D) / (10 * β)
  have hu_minus_neg : u_minus < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have h5β : 5 * β ≠ 0 := by positivity
  have hfac : ∀ u : ℝ, 5 * β * u ^ 2 + B * u + C =
      5 * β * (u - collisionBiquadRootSq β (Δn : ℝ)) * (u - u_minus) := by
    intro u
    change 5 * β * u ^ 2 + B * u + C =
      5 * β * (u - (-B + Real.sqrt D) / (10 * β)) * (u - (-B - Real.sqrt D) / (10 * β))
    calc 5 * β * u ^ 2 + B * u + C
        = 5 * β * ((u + B / (10 * β)) ^ 2 - D / (100 * β ^ 2)) := by
            dsimp [D, C]; field_simp [hβ_ne]; ring
      _ = 5 * β * ((u + B / (10 * β)) ^ 2 - (Real.sqrt D) ^ 2 / (100 * β ^ 2)) := by rw [hsqD]
      _ = 5 * β * (u - (-B + Real.sqrt D) / (10 * β)) *
            (u - (-B - Real.sqrt D) / (10 * β)) := by
            field_simp [hβ_ne]; ring
  have hF0_pos : 0 < 5 * β * (((Δn : ℝ) / 2) ^ 2) ^ 2 + B * ((Δn : ℝ) / 2) ^ 2 + C := by
    have heq : 5 * β * (((Δn : ℝ) / 2) ^ 2) ^ 2 + B * ((Δn : ℝ) / 2) ^ 2 + C =
        collisionPoly β (Δn : ℝ) 0 := by
      have h := collisionPoly_centered β (Δn : ℝ) ((Δn : ℝ) / 2)
      rw [sub_self] at h
      dsimp [B, C]
      linarith
    rw [heq, collisionPoly_zero]
    have hpos_denom : (0 : ℝ) < 1 + (Δn : ℝ) ^ 2 := by positivity
    have hβ_low : 0 < β * ((Δn : ℝ) ^ 2 + 1) - 1 := by
      have := (div_lt_iff₀ hpos_denom).mp hlow; linarith
    exact mul_pos (by nlinarith) hβ_low
  have hu_lt : collisionBiquadRootSq β (Δn : ℝ) < ((Δn : ℝ) / 2) ^ 2 := by
    rw [hfac (((Δn : ℝ) / 2) ^ 2)] at hF0_pos
    have h2_pos : 0 < ((Δn : ℝ) / 2) ^ 2 - u_minus := by
      have : (0 : ℝ) ≤ ((Δn : ℝ) / 2) ^ 2 := sq_nonneg _; linarith
    have h1_pos : 0 < 5 * β * (((Δn : ℝ) / 2) ^ 2 - collisionBiquadRootSq β (Δn : ℝ)) :=
      pos_of_mul_pos_left hF0_pos (le_of_lt h2_pos)
    have : 0 < ((Δn : ℝ) / 2) ^ 2 - collisionBiquadRootSq β (Δn : ℝ) :=
      pos_of_mul_pos_right h1_pos (by positivity)
    linarith
  refine ⟨hu_pos, hu_lt, ?_⟩
  intro u hu
  rw [hfac u]
  have hum_ne : u - u_minus ≠ 0 := by linarith
  simp [h5β, hum_ne, sub_eq_zero]

/-- For $\Delta n \ge 3$ and `IsCollisionBeta Δn β`, the two real roots of $F(k; \Delta n) = 0$
satisfy $k_1 \in (-\Delta n / 2, 0)$ and $k_2 \in (-\Delta n, -\Delta n / 2)$. -/
theorem collisionRootPlus_mem_Ioo {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) :
    collisionRootPlus β (Δn : ℝ) ∈ Set.Ioo (-(Δn : ℝ) / 2) 0 := by
  obtain ⟨hu_pos, hu_lt, _⟩ := collisionBiquadRootSq_properties hΔ hβ
  have hΔ_pos : (0 : ℝ) ≤ (Δn : ℝ) / 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (collisionBiquadRootSq β (Δn : ℝ)) := Real.sqrt_pos.mpr hu_pos
  have hsqrt_lt : Real.sqrt (collisionBiquadRootSq β (Δn : ℝ)) < (Δn : ℝ) / 2 := by
    rw [← Real.sqrt_sq hΔ_pos]; exact Real.sqrt_lt_sqrt (le_of_lt hu_pos) hu_lt
  rw [Set.mem_Ioo, collisionRootPlus_def]
  constructor <;> linarith

theorem collisionRootMinus_mem_Ioo {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) :
    collisionRootMinus β (Δn : ℝ) ∈ Set.Ioo (-(Δn : ℝ)) (-(Δn : ℝ) / 2) := by
  obtain ⟨hgt, hlt⟩ := collisionRootPlus_mem_Ioo hΔ hβ
  rw [Set.mem_Ioo, collisionRoot_symm]
  constructor <;> linarith

/-- Complete characterization of real roots of $F(k; \Delta n) = 0$ for $\Delta n \ge 3$:
$F(k; \Delta n) = 0 \iff k = k_1 \vee k = k_2$. -/
theorem collisionPoly_of_three_le_eq_zero_iff {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ : IsCollisionBeta Δn β) (k : ℝ) :
    collisionPoly β (Δn : ℝ) k = 0 ↔
      k = collisionRootPlus β (Δn : ℝ) ∨ k = collisionRootMinus β (Δn : ℝ) := by
  obtain ⟨hu_pos, _, hquad_iff⟩ := collisionBiquadRootSq_properties hΔ hβ
  have hshift : collisionPoly β (Δn : ℝ) k =
      collisionPoly β (Δn : ℝ) ((k + (Δn : ℝ) / 2) - (Δn : ℝ) / 2) := by ring_nf
  rw [hshift, collisionPoly_centered]
  have hy4 : (k + (Δn : ℝ) / 2) ^ 4 = ((k + (Δn : ℝ) / 2) ^ 2) ^ 2 := by ring
  rw [hy4, hquad_iff ((k + (Δn : ℝ) / 2) ^ 2) (sq_nonneg _)]
  rw [← Real.sq_sqrt (le_of_lt hu_pos), sq_eq_sq_iff_eq_or_eq_neg]
  rw [collisionRootPlus_def, collisionRootMinus_def]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- For $\Delta n \ge 3$, under `IsNonresonantBeta β` and `IsCollisionBeta Δn β`, neither $k_1$
nor $k_2$ equals $-1$, and both satisfy $\Omega(k_i) \neq 0$. -/
theorem kawaharaOmega_collisionRootPlus_ne_zero {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    kawaharaOmega β (collisionRootPlus β (Δn : ℝ)) ≠ 0 := by
  obtain ⟨hgt, hlt⟩ := collisionRootPlus_mem_Ioo hΔ hβ_col
  have hΔ_real : (3 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔ
  have hF : collisionPoly β (Δn : ℝ) (collisionRootPlus β (Δn : ℝ)) = 0 := by
    rw [collisionPoly_of_three_le_eq_zero_iff hΔ hβ_col]; exact Or.inl rfl
  have hne_neg1 : collisionRootPlus β (Δn : ℝ) ≠ -1 := by
    intro hEq
    rw [hEq, collisionPoly_neg_one] at hF
    rcases mul_eq_zero.mp hF with h12 | hres
    · rcases mul_eq_zero.mp h12 with h1 | h2 <;> linarith
    · have hN : (1 : ℤ) < (Δn : ℤ) - 1 := by omega
      have hβ_nr' := (isNonresonantBeta_iff β).mp hβ_nr
      apply hβ_nr' ((Δn : ℤ) - 1) hN
      have hcast : (((Δn : ℤ) - 1 : ℤ) : ℝ) = (Δn : ℝ) - 1 := by push_cast; ring
      have hpos : (0 : ℝ) < 1 + (((Δn : ℤ) - 1 : ℤ) : ℝ) ^ 2 := by positivity
      rw [eq_div_iff (ne_of_gt hpos), hcast]
      linarith
  exact kawaharaOmega_ne_zero_of_collisionPoly_eq_zero (by omega) hβ_nr hβ_col
    ⟨by linarith, hlt⟩ hne_neg1 hF

theorem kawaharaOmega_collisionRootMinus_ne_zero {Δn : ℕ} (hΔ : 3 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    kawaharaOmega β (collisionRootMinus β (Δn : ℝ)) ≠ 0 := by
  have hΔ_ne : (Δn : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔ
    linarith
  have hF : collisionPoly β (Δn : ℝ) (collisionRootPlus β (Δn : ℝ)) = 0 := by
    rw [collisionPoly_of_three_le_eq_zero_iff hΔ hβ_col]; exact Or.inl rfl
  have hΩ_eq := (collisionPoly_eq_zero_iff β hΔ_ne (collisionRootPlus β (Δn : ℝ))).mp hF
  rw [collisionRoot_symm, kawaharaOmega_neg, hΩ_eq]
  exact neg_ne_zero.mpr (kawaharaOmega_collisionRootPlus_ne_zero hΔ hβ_nr hβ_col)

/-- Unified upper collision root $k_+(\beta, \Delta n) \in (-\Delta n / 2, 0)$ for all
$\Delta n \ge 1$. -/
noncomputable def upperCollisionRoot (β : ℝ) (Δn : ℕ) : ℝ :=
  if Δn = 1 then collisionRoot1Plus β
  else if Δn = 2 then collisionRoot2Plus β
  else collisionRootPlus β (Δn : ℝ)

/-- Unified lower collision root $k_-(\beta, \Delta n) = -(k_+(\beta, \Delta n) + \Delta n) \in
(-\Delta n, -\Delta n / 2)$ for all $\Delta n \ge 1$. -/
noncomputable def lowerCollisionRoot (β : ℝ) (Δn : ℕ) : ℝ :=
  -(upperCollisionRoot β Δn + (Δn : ℝ))

/-- Unified characterization of nonzero collision wavenumbers across all $\Delta n \ge 1$:
under `IsNonresonantBeta β` and `IsCollisionBeta Δn β`, we have
$\Omega(k + \Delta n) = \Omega(k)$ and $\Omega(k) \neq 0$ if and only if
$k = \text{upperCollisionRoot } \beta\ \Delta n$ or
$k = \text{lowerCollisionRoot } \beta\ \Delta n$. -/
theorem nonzeroCollision_wavenumber_iff {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) (k : ℝ) :
    (kawaharaOmega β (k + (Δn : ℝ)) = kawaharaOmega β k ∧ kawaharaOmega β k ≠ 0) ↔
      k = upperCollisionRoot β Δn ∨ k = lowerCollisionRoot β Δn := by
  have hΔ_ne : (Δn : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
    linarith
  rw [← collisionPoly_eq_zero_iff β hΔ_ne k]
  by_cases hΔ1 : Δn = 1
  · subst hΔ1
    simp only [upperCollisionRoot, lowerCollisionRoot, ↓reduceIte, Nat.cast_one]
    rw [← collisionRoot1_symm, collisionPoly_one_eq_zero_iff hβ_col]
    constructor
    · rintro ⟨rfl | rfl | hk3 | hk4, hΩ⟩
      · exfalso; exact hΩ (kawaharaOmega_zero β)
      · exfalso; exact hΩ (kawaharaOmega_neg_one β)
      · exact Or.inl hk3
      · exact Or.inr hk4
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), kawaharaOmega_collisionRoot1Plus_ne_zero hβ_col⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), kawaharaOmega_collisionRoot1Minus_ne_zero hβ_col⟩
  · by_cases hΔ2 : Δn = 2
    · subst hΔ2
      simp only [upperCollisionRoot, lowerCollisionRoot, hΔ1, ↓reduceIte, Nat.cast_ofNat]
      rw [← collisionRoot2_symm, collisionPoly_two_eq_zero_iff hβ_col]
      constructor
      · rintro ⟨rfl | hk3 | hk4, hΩ⟩
        · exfalso; exact hΩ (kawaharaOmega_neg_one β)
        · exact Or.inl hk3
        · exact Or.inr hk4
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), kawaharaOmega_collisionRoot2Plus_ne_zero hβ_col⟩
        · exact ⟨Or.inr (Or.inr rfl), kawaharaOmega_collisionRoot2Minus_ne_zero hβ_col⟩
    · have hΔ3 : 3 ≤ Δn := by omega
      simp only [upperCollisionRoot, lowerCollisionRoot, hΔ1, hΔ2, ↓reduceIte]
      rw [← collisionRoot_symm, collisionPoly_of_three_le_eq_zero_iff hΔ3 hβ_col]
      constructor
      · exact And.left
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, kawaharaOmega_collisionRootPlus_ne_zero hΔ3 hβ_nr hβ_col⟩
        · exact ⟨Or.inr rfl, kawaharaOmega_collisionRootMinus_ne_zero hΔ3 hβ_nr hβ_col⟩

/-- Location of the unified upper collision root:
`upperCollisionRoot β Δn ∈ Set.Ioo (-(Δn : ℝ) / 2) 0`. -/
theorem upperCollisionRoot_mem_Ioo {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_col : IsCollisionBeta Δn β) :
    upperCollisionRoot β Δn ∈ Set.Ioo (-(Δn : ℝ) / 2) 0 := by
  by_cases hΔ1 : Δn = 1
  · subst hΔ1; simpa [upperCollisionRoot] using collisionRoot1Plus_mem_Ioo hβ_col
  · by_cases hΔ2 : Δn = 2
    · subst hΔ2; simpa [upperCollisionRoot] using collisionRoot2Plus_mem_Ioo hβ_col
    · have hΔ3 : 3 ≤ Δn := by omega
      simpa [upperCollisionRoot, hΔ1, hΔ2] using collisionRootPlus_mem_Ioo hΔ3 hβ_col

private theorem floor_and_fract_of_mem_Icc {μ₀ : ℝ} {n : ℤ} {k : ℝ}
    (hμ : μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hk : μ₀ + (n : ℝ) = k) :
    ⌊k⌋ = n ∧ Int.fract k = μ₀ := by
  rcases hμ with ⟨h0, h12⟩
  have hfl : ⌊k⌋ = n := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  exact ⟨hfl, by rw [Int.fract, hfl]; linarith⟩

/-- **Full Theorem 1 (Appendix, line 636 & Section 3.2, line 229 — Unique Floquet Exponent)**:
For every $\Delta n \ge 1$ and $\beta$ satisfying `IsNonresonantBeta β` and
`IsCollisionBeta Δn β`, there exists a unique Floquet exponent $\mu_0 \in [0, 1/2]$ for which
there exist integers $m, n \in \mathbb{Z}$ with $m - n = \Delta n$ and
`IsNonzeroCollision β μ₀ m n`. -/
theorem existsUnique_floquetExponent_collision {Δn : ℕ} (h1 : 1 ≤ Δn) {β : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β) :
    ∃! μ₀ : ℝ, μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∃ m n : ℤ, m - n = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m n := by
  let k_plus := upperCollisionRoot β Δn
  let α := Int.fract k_plus
  let μ_star := min α (1 - α)
  have hα0 : 0 ≤ α := Int.fract_nonneg k_plus
  have hα1 : α < 1 := Int.fract_lt_one k_plus
  have hα_def : α = k_plus - (⌊k_plus⌋ : ℝ) := by
    change Int.fract k_plus = k_plus - (⌊k_plus⌋ : ℝ)
    rw [Int.fract]
  have hiff_root : ∀ (μ₀ : ℝ) (m n : ℤ),
      (m - n = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m n) ↔
        m = n + (Δn : ℤ) ∧
          (μ₀ + (n : ℝ) = k_plus ∨ μ₀ + (n : ℝ) = -(k_plus + (Δn : ℝ))) := by
    intro μ₀ m n
    rw [isNonzeroCollision_iff_omega]
    constructor
    · rintro ⟨hmn, hΩ_eq, hΩ_ne⟩
      have hm : m = n + (Δn : ℤ) := by omega
      have hm_real : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
        rw [hm]; push_cast; ring
      rw [hm_real] at hΩ_eq
      exact ⟨hm, (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col (μ₀ + (n : ℝ))).mp
        ⟨hΩ_eq.symm, hΩ_ne⟩⟩
    · rintro ⟨hm, hk⟩
      have hm_real : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
        rw [hm]; push_cast; ring
      obtain ⟨hΩ_eq, hΩ_ne⟩ :=
        (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col (μ₀ + (n : ℝ))).mpr hk
      exact ⟨by omega, by rw [hm_real, hΩ_eq], hΩ_ne⟩
  refine ⟨μ_star, ?_, ?_⟩
  · refine ⟨⟨le_min hα0 (by linarith), ?_⟩, ?_⟩
    · by_cases h : α ≤ 1 / 2
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    · by_cases h : α ≤ 1 / 2
      · have hμ_eq : μ_star = α := min_eq_left (by linarith)
        refine ⟨⌊k_plus⌋ + (Δn : ℤ), ⌊k_plus⌋, ?_⟩
        rw [hiff_root]
        exact ⟨rfl, Or.inl (by rw [hμ_eq, hα_def]; ring)⟩
      · push Not at h
        have hμ_eq : μ_star = 1 - α := min_eq_right (by linarith)
        let n₀ : ℤ := -(Δn : ℤ) - ⌊k_plus⌋ - 1
        refine ⟨n₀ + (Δn : ℤ), n₀, ?_⟩
        rw [hiff_root]
        refine ⟨rfl, Or.inr ?_⟩
        have hn₀_cast : (n₀ : ℝ) = -(Δn : ℝ) - (⌊k_plus⌋ : ℝ) - 1 := by
          dsimp [n₀]; push_cast; ring
        rw [hμ_eq, hn₀_cast, hα_def]
        ring
  · rintro μ₀ ⟨hμ, m, n, hcol⟩
    rw [hiff_root] at hcol
    rcases hcol with ⟨_, hk | hk⟩
    · obtain ⟨_, hfr⟩ := floor_and_fract_of_mem_Icc hμ hk
      have hα_eq : α = μ₀ := hfr
      rcases hμ with ⟨_, hμ12⟩
      change μ₀ = min α (1 - α)
      rw [hα_eq]
      exact (min_eq_left (by linarith)).symm
    · have hk_plus_eq : k_plus = -(Δn : ℝ) - (n : ℝ) - μ₀ := by linarith
      by_cases hμ0 : μ₀ = 0
      · have hk_int : k_plus = ((-(Δn : ℤ) - n : ℤ) : ℝ) := by
          push_cast; linarith
        have hα0' : α = 0 := by
          change Int.fract k_plus = 0
          rw [hk_int, Int.fract_intCast]
        change μ₀ = min α (1 - α)
        rw [hα0', hμ0]
        norm_num
      · rcases hμ with ⟨hμ_ge, hμ12⟩
        have hμ_pos : 0 < μ₀ := lt_of_le_of_ne hμ_ge (Ne.symm hμ0)
        have hfl_plus : ⌊k_plus⌋ = -(Δn : ℤ) - n - 1 := by
          rw [Int.floor_eq_iff]
          have hcast : ((-(Δn : ℤ) - n - 1 : ℤ) : ℝ) = -(Δn : ℝ) - (n : ℝ) - 1 := by
            push_cast; ring
          rw [hcast]
          constructor <;> linarith
        have hα_eq : α = 1 - μ₀ := by
          rw [hα_def, hfl_plus]
          push_cast
          linarith
        change μ₀ = min α (1 - α)
        rw [hα_eq, min_eq_right (by linarith)]
        ring

/-- **Full Theorem 1 (Integer uniqueness for $\mu_0 \in (0, 1/2)$)**:
For any $\Delta n \ge 1$, under `IsNonresonantBeta β` and `IsCollisionBeta Δn β`, if
$\mu_0 \in (0, 1/2)$ is the collision Floquet exponent, the integer pair $(m, n)$ with
$m - n = \Delta n$ and `IsNonzeroCollision β μ₀ m n` is unique. -/
theorem collision_integers_unique_of_mem_Ioo {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β)
    (hμ : μ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m₁ n₁ m₂ n₂ : ℤ}
    (hcol1 : m₁ - n₁ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₁ n₁)
    (hcol2 : m₂ - n₂ = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  rcases hμ with ⟨hμ0, hμ12⟩
  have hroot : ∀ {m n : ℤ}, m - n = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m n →
      m = n + (Δn : ℤ) ∧
        (μ₀ + (n : ℝ) = upperCollisionRoot β Δn ∨
          μ₀ + (n : ℝ) = -(upperCollisionRoot β Δn + (Δn : ℝ))) := by
    intro m n ⟨hmn, hcol⟩
    rw [isNonzeroCollision_iff_omega] at hcol
    have hm : m = n + (Δn : ℤ) := by omega
    have hm_real : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
      rw [hm]; push_cast; ring
    rw [hm_real] at hcol
    exact ⟨hm, (nonzeroCollision_wavenumber_iff h1 hβ_nr hβ_col _).mp ⟨hcol.1.symm, hcol.2⟩⟩
  obtain ⟨hm1, hr1⟩ := hroot hcol1
  obtain ⟨hm2, hr2⟩ := hroot hcol2
  have hnot_both : ∀ (n_p n_m : ℤ),
      μ₀ + (n_p : ℝ) = upperCollisionRoot β Δn →
      μ₀ + (n_m : ℝ) = -(upperCollisionRoot β Δn + (Δn : ℝ)) → False := by
    intro n_p n_m hp hm
    have hint : ((n_p + n_m + (Δn : ℤ) : ℤ) : ℝ) = -(2 * μ₀) := by push_cast; linarith
    have hlt0 : ((n_p + n_m + (Δn : ℤ) : ℤ) : ℝ) < 0 := by linarith
    have hgt1 : (-1 : ℝ) < ((n_p + n_m + (Δn : ℤ) : ℤ) : ℝ) := by linarith
    have hint1 : n_p + n_m + (Δn : ℤ) < 0 := by exact_mod_cast hlt0
    have hint2 : -1 < n_p + n_m + (Δn : ℤ) := by exact_mod_cast hgt1
    omega
  rcases hr1 with hp1 | hm1' <;> rcases hr2 with hp2 | hm2'
  · have hn : n₁ = n₂ := by exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
    exact ⟨by omega, hn⟩
  · exact False.elim (hnot_both n₁ n₂ hp1 hm2')
  · exact False.elim (hnot_both n₂ n₁ hp2 hm1')
  · have hn : n₁ = n₂ := by exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
    exact ⟨by omega, hn⟩

/-- Existence and uniqueness of the integer pair $(m, n)$ when $\mu_0 \in (0, 1/2)$. -/
theorem existsUnique_collision_of_lt_half {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ}
    (hβ_nr : IsNonresonantBeta β) (hβ_col : IsCollisionBeta Δn β)
    (hμ : μ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hex : ∃ m n : ℤ, m - n = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ m n) :
    ∃! p : ℤ × ℤ, p.1 - p.2 = (Δn : ℤ) ∧ IsNonzeroCollision β μ₀ p.1 p.2 := by
  rcases hex with ⟨m, n, hmn, hcol⟩
  refine ⟨(m, n), ⟨hmn, hcol⟩, ?_⟩
  rintro ⟨m', n'⟩ ⟨hmn', hcol'⟩
  obtain ⟨hm_eq, hn_eq⟩ :=
    collision_integers_unique_of_mem_Ioo h1 hβ_nr hβ_col hμ ⟨hmn', hcol'⟩ ⟨hmn, hcol⟩
  exact Prod.ext hm_eq hn_eq

/-! ## Part 5: Corollaries 1 and 2 (Group-Velocity Nondegeneracy and $\mathcal{S}_2 \neq 0$) -/

/-- Double-root lemma for Corollary 1: if $\Delta n \ge 1$, `IsCollisionBeta Δn β`,
$\Omega(k + \Delta n) = \Omega(k)$, and $c_g(k + \Delta n) = c_g(k)$, then $\Delta n = 2$ and
$k = -1$. -/
theorem double_root_of_omega_eq_and_groupVelocity_eq {Δn : ℕ} (h1 : 1 ≤ Δn) {β k : ℝ}
    (hβ_col : IsCollisionBeta Δn β)
    (hΩ : kawaharaOmega β (k + (Δn : ℝ)) = kawaharaOmega β k)
    (hcg : kawaharaGroupVelocity β (k + (Δn : ℝ)) = kawaharaGroupVelocity β k) :
    Δn = 2 ∧ k = -1 := by
  obtain ⟨_, hhigh, _, hβ_pos⟩ := isCollisionBeta_bounds h1 hβ_col
  have hΔ_pos : (0 : ℝ) < (Δn : ℝ) := by
    have : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast h1
    linarith
  set y : ℝ := k + (Δn : ℝ) / 2
  have hk_eq : k = y - (Δn : ℝ) / 2 := by dsimp [y]; ring
  have hkm_eq : k + (Δn : ℝ) = y + (Δn : ℝ) / 2 := by dsimp [y]; ring
  have hF0 : collisionPoly β (Δn : ℝ) (y - (Δn : ℝ) / 2) = 0 := by
    rw [collisionPoly_eq_zero_iff β (ne_of_gt hΔ_pos), ← hk_eq, hΩ]
  have hcg0 : kawaharaGroupVelocity β (y - (Δn : ℝ) / 2) -
      kawaharaGroupVelocity β (y + (Δn : ℝ) / 2) = 0 := by
    rw [← hk_eq, ← hkm_eq, hcg, sub_self]
  rw [collisionPoly_centered] at hF0
  rw [kawaharaGroupVelocity_sub_centered] at hcg0
  have hβ_factor_neg : β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1 < 0 := by
    have hpos : (0 : ℝ) < 1 + ((Δn : ℝ) / 2) ^ 2 := by positivity
    have := (lt_div_iff₀ hpos).mp hhigh; linarith
  have hy0 : y = 0 := by
    rcases mul_eq_zero.mp hcg0 with hΔy | hcrit
    · rcases mul_eq_zero.mp hΔy with hΔ0 | hy0
      · linarith
      · exact hy0
    · have hB : 5 / 2 * β * (Δn : ℝ) ^ 2 - 3 = -10 * β * y ^ 2 := by linarith
      rw [hB] at hF0
      have hC_eq : ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1) =
          5 * β * y ^ 4 := by linarith
      by_cases hΔ2 : 2 ≤ Δn
      · have hΔ_ge : (0 : ℝ) ≤ (Δn : ℝ) ^ 2 / 4 - 1 := by
          have : (2 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔ2
          nlinarith
        have hC_nonpos :
            ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hΔ_ge (le_of_lt hβ_factor_neg)
        have hy4_zero : 5 * β * y ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
        rcases mul_eq_zero.mp hy4_zero with h5β0 | hy4
        · linarith
        · have hy2 : y ^ 2 = 0 := by nlinarith
          nlinarith
      · have hΔ1 : Δn = 1 := by omega
        subst hΔ1
        push_cast at hB hC_eq
        have hβ1 := (isCollisionBeta_one_iff β).mp hβ_col
        have hzero : (5 * β - 3) ^ 2 = 0 := by
          calc (5 * β - 3) ^ 2
              = (5 / 2 * β * 1 ^ 2 - 3) ^ 2 -
                  20 * β * ((1 ^ 2 / 4 - 1) * (β * (1 ^ 2 / 4 + 1) - 1)) := by ring
            _ = (-10 * β * y ^ 2) ^ 2 - 20 * β * (5 * β * y ^ 4) := by rw [hB, hC_eq]
            _ = 0 := by ring
        have : 0 < (5 * β - 3) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
  rw [hy0] at hF0
  have hC0 : ((Δn : ℝ) ^ 2 / 4 - 1) * (β * ((Δn : ℝ) ^ 2 / 4 + 1) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hC0 with hΔ4 | hβ0
  · have hΔ_real2 : (Δn : ℝ) = 2 := by nlinarith
    have hΔ_eq2 : Δn = 2 := by exact_mod_cast hΔ_real2
    rw [hy0, hΔ_real2] at hk_eq
    exact ⟨hΔ_eq2, by linarith⟩
  · linarith

/-- **Corollary 1 (Appendix, lines 671–673)**: If $\Delta n \ge 1$, $\beta$ satisfies
`IsCollisionBeta Δn β`, $\mu_0 \in [0, 1/2]$, $m - n = \Delta n$,
$\Omega(\mu_0 + m) = \Omega(\mu_0 + n)$, and $c_g(\mu_0 + m) = c_g(\mu_0 + n)$, then
$\Delta n = 2$, $\mu_0 = 0$, $n = -1$, and $m = 1$. -/
theorem corollary1_double_root {Δn : ℕ} (h1 : 1 ≤ Δn) {β μ₀ : ℝ} {m n : ℤ}
    (hβ_col : IsCollisionBeta Δn β) (hμ : μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hmn : m - n = (Δn : ℤ))
    (hΩ : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) = kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    Δn = 2 ∧ μ₀ = 0 ∧ n = -1 ∧ m = 1 := by
  have hm_eq : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
    have : (m : ℝ) - (n : ℝ) = (Δn : ℝ) := by exact_mod_cast hmn
    linarith
  rw [hm_eq] at hΩ hcg
  obtain ⟨hΔ2, hkn⟩ := double_root_of_omega_eq_and_groupVelocity_eq h1 hβ_col hΩ hcg
  rcases hμ with ⟨hμ0, hμ12⟩
  have hn1 : n ≤ -1 := by exact_mod_cast (show (n : ℝ) ≤ -1 by linarith)
  have hn2 : -2 < n := by exact_mod_cast (show (-2 : ℝ) < (n : ℝ) by linarith)
  have hn_eq : n = -1 := by omega
  rw [hn_eq] at hkn
  push_cast at hkn
  exact ⟨hΔ2, by linarith, hn_eq, by omega⟩

/-- **Corollary 1 (Group-Velocity Nondegeneracy, Appendix line 674)**: For every nonzero collision
`IsNonzeroCollision β μ₀ m n` with $m - n = \Delta n \ge 1$ and `IsCollisionBeta Δn β`, the
group velocities of the colliding modes are distinct:
$c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$. -/
theorem kawaharaGroupVelocity_ne_of_isNonzeroCollision {Δn : ℕ} (h1 : 1 ≤ Δn)
    {β μ₀ : ℝ} {m n : ℤ} (hβ_col : IsCollisionBeta Δn β) (hmn : m - n = (Δn : ℤ))
    (hcol : IsNonzeroCollision β μ₀ m n) :
    kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)) := by
  rw [isNonzeroCollision_iff_omega] at hcol
  rcases hcol with ⟨hΩ_eq, hΩ_ne⟩
  intro hcg
  have hm_eq : μ₀ + (m : ℝ) = (μ₀ + (n : ℝ)) + (Δn : ℝ) := by
    have : (m : ℝ) - (n : ℝ) = (Δn : ℝ) := by exact_mod_cast hmn
    linarith
  rw [hm_eq] at hΩ_eq hcg
  obtain ⟨_, hkn⟩ := double_root_of_omega_eq_and_groupVelocity_eq h1 hβ_col hΩ_eq.symm hcg
  exact hΩ_ne (by rw [hkn, kawaharaOmega_neg_one])

/-- Algebraic identity behind Corollary 2 (7.10)–(7.11):
$\Omega(k + 1) - \Omega(k) - 3(k + 1)(1 - 5\beta) =
  -(k + 1)(k - 1)(5\beta k^2 + 10\beta k + 15\beta - 3)$. -/
theorem kawaharaOmega_add_one_sub_identity (β k : ℝ) :
    kawaharaOmega β (k + 1) - kawaharaOmega β k - 3 * (k + 1) * (1 - 5 * β) =
      -(k + 1) * (k - 1) * (5 * β * k ^ 2 + 10 * β * k + 15 * β - 3) := by
  rw [kawaharaOmega_def, kawaharaOmega_def]
  ring

/-- **Corollary 2 (Appendix, (7.9)–(7.11), lines 676–690)**: For $\Delta n = 2$,
`IsCollisionBeta 2 β`, and $k = \mu_0 + n \in \{k_3, k_4\}$, the second-order coupling
coefficient $\mathcal{S}_2$ simplifies to
$\mathcal{S}_2 = \frac{\sigma^2}{2(1 - 5\beta)}$. -/
theorem secondOrderCouplingS2_eq_of_collisionRoot2 {β : ℝ} (hβ : IsCollisionBeta 2 β)
    (σ μ₀ : ℝ) (n : ℤ)
    (hk : μ₀ + (n : ℝ) = collisionRoot2Plus β ∨ μ₀ + (n : ℝ) = collisionRoot2Minus β) :
    secondOrderCouplingS2 β σ μ₀ n = σ ^ 2 / (2 * (1 - 5 * β)) := by
  set k : ℝ := μ₀ + (n : ℝ)
  have hk_add1 : μ₀ + ((n + 1 : ℤ) : ℝ) = k + 1 := by dsimp [k]; push_cast; ring
  have hk_ne_neg1 : k + 1 ≠ 0 := by
    rcases hk with hplus | hminus
    · obtain ⟨hgt, _⟩ := collisionRoot2Plus_mem_Ioo hβ; linarith
    · obtain ⟨_, hlt⟩ := collisionRoot2Minus_mem_Ioo hβ; linarith
  have hquad0 : 5 * β * k ^ 2 + 10 * β * k + 15 * β - 3 = 0 := by
    have hF : collisionPoly β 2 k = 0 := by
      rw [collisionPoly_two_eq_zero_iff hβ]
      rcases hk with hplus | hminus
      · exact Or.inr (Or.inl hplus)
      · exact Or.inr (Or.inr hminus)
    rw [collisionPoly_two_factor] at hF
    rcases mul_eq_zero.mp hF with hsq0 | hq0
    · exact False.elim (hk_ne_neg1 (sq_eq_zero_iff.mp hsq0))
    · exact hq0
  have hdiff : kawaharaOmega β (k + 1) - kawaharaOmega β k = 3 * (k + 1) * (1 - 5 * β) := by
    have hid := kawaharaOmega_add_one_sub_identity β k
    rw [hquad0] at hid; linarith
  have hΩ2 : kawaharaOmega β 2 = 6 * (1 - 5 * β) := by
    rw [kawaharaOmega_def]; ring
  have h15β : 1 - 5 * β ≠ 0 := by
    rw [isCollisionBeta_two_iff] at hβ; linarith
  rw [secondOrderCouplingS2_def, modeCouplingQ_def, stokesU2Mode2_def, hk_add1]
  change σ * (σ * (k + 1) / (kawaharaOmega β (k + 1) - kawaharaOmega β k) +
    2 * (σ / (2 * kawaharaOmega β 2))) = σ ^ 2 / (2 * (1 - 5 * β))
  rw [hdiff, hΩ2]
  field_simp [hk_ne_neg1, h15β]
  ring

/-- **Corollary 2 (Non-vanishing of $\mathcal{S}_2$, Appendix line 676)**: For $\Delta n = 2$,
`IsCollisionBeta 2 β`, $\sigma \neq 0$, and $k = \mu_0 + n \in \{k_3, k_4\}$, we have
$\mathcal{S}_2 \neq 0$. -/
theorem secondOrderCouplingS2_ne_zero_of_collisionRoot2 {β : ℝ} (hβ : IsCollisionBeta 2 β)
    {σ : ℝ} (hσ : σ ≠ 0) (μ₀ : ℝ) (n : ℤ)
    (hk : μ₀ + (n : ℝ) = collisionRoot2Plus β ∨ μ₀ + (n : ℝ) = collisionRoot2Minus β) :
    secondOrderCouplingS2 β σ μ₀ n ≠ 0 := by
  rw [secondOrderCouplingS2_eq_of_collisionRoot2 hβ σ μ₀ n hk]
  rw [isCollisionBeta_two_iff] at hβ
  exact div_ne_zero (pow_ne_zero 2 hσ) (by linarith)

end Papers.arxiv_2101_06601
