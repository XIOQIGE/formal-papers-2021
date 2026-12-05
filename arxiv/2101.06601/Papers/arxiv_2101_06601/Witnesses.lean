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

public import Papers.arxiv_2101_06601.CollisionBranches
public import Papers.arxiv_2101_06601.FirstOrderIsola
public import Papers.arxiv_2101_06601.HigherDifferenceIsola
public import Papers.arxiv_2101_06601.HigherOrderIsola

/-!
# Cleared-Denominator Ellipses, Source Discrepancy, and Non-Vacuity Witnesses

This module supplements `CollisionBranches`, `FirstOrderIsola`, `HigherDifferenceIsola`, and
`HigherOrderIsola` for Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`), verified under standard Lean axioms:

1. **Cleared-Denominator Asymptotic Ellipse Identities**: Polynomial forms valid for all
   admissible $\beta$, including the vertical-axis degeneracy points $\beta = 5/7$ ($\Delta n = 1$)
   and $\beta = 5/18$ ($\Delta n = 2$) where $c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$.
2. **Explicit Witness of the Regular-Curve Combination**: Verification at both $\beta = 48/65$
   ($\mu_0 = 1/4$) and the figure parameter $\beta = 7/10$ that
   $\mathcal{B}_0 - \mathcal{A}_0 \neq
   \mathcal{B}_0 - \frac{c_g(\mu_0 + m) + c_g(\mu_0 + n)}{2}\mathcal{A}_0$.
3. **Unconditional Joint-Hypothesis Non-Vacuity Witnesses**: Simultaneous satisfaction of all
   hypotheses for $\Delta n = 1$ ($\beta = 7/10$), $\Delta n = 2$ ($\beta = 1/4$), and
   $\Delta n = 3$ ($\beta = 68/505$).
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

/-! ## Section 1: Cleared-Denominator Asymptotic Ellipse Identities -/

/-- Cleared-denominator $O(\varepsilon)$ asymptotic ellipse identity (4.16) for $\Delta n = 1$,
valid across all $\beta$ including the vertical-axis degeneracy $\beta = 5/7$ where
$c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$. -/
theorem firstOrderAsymptoticEllipse_cleared {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        firstOrderLambda1Re β σ μ₀ μ₁ m n ^ 2 +
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        firstOrderLambda1Im β μ₀ μ₁ m n ^ 2 =
      -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  rw [firstOrderLambda1Re_def, Real.sq_sqrt hrad, firstOrderRadicand_def, firstOrderLambda1Im_def]
  ring

/-- Scaled cleared-denominator $O(\varepsilon)$ asymptotic ellipse identity (4.16), requiring
neither $c_g(\mu_0+m) + c_g(\mu_0+n) \neq 0$ nor $\varepsilon \neq 0$. -/
theorem firstOrderAsymptoticEllipse_cleared_scaled {β σ μ₀ μ₁ ε : ℝ} {m n : ℤ}
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    let lam_r := ε * firstOrderLambda1Re β σ μ₀ μ₁ m n
    let lam_i := -kawaharaOmega β (μ₀ + (n : ℝ)) + ε * firstOrderLambda1Im β μ₀ μ₁ m n
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        lam_r ^ 2 +
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (lam_i + kawaharaOmega β (μ₀ + (n : ℝ))) ^ 2 =
      -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        ε ^ 2 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  dsimp only
  have h := firstOrderAsymptoticEllipse_cleared hrad
  linear_combination ε ^ 2 * h

/-- Vertical-axis degeneracy at $\Delta n = 1, \beta = 5/7$: $\lambda_{1,i} = 0$ identically
and the cleared-denominator ellipse identity holds unconditionally. -/
theorem firstOrderAsymptoticEllipse_vertical_degeneracy_at_five_sevenths (σ μ₁ : ℝ)
    (hrad : 0 ≤ firstOrderRadicand (5 / 7) σ (floquetExponent1 (5 / 7)) μ₁ 0 (-1)) :
    let β : ℝ := 5 / 7
    let μ₀ : ℝ := floquetExponent1 β
    firstOrderLambda1Im β μ₀ μ₁ 0 (-1) = 0 ∧
      (kawaharaGroupVelocity β (μ₀ + ((0 : ℤ) : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + ((-1 : ℤ) : ℝ))) ^ 2 *
          firstOrderLambda1Re β σ μ₀ μ₁ 0 (-1) ^ 2 +
        (kawaharaGroupVelocity β (μ₀ + ((0 : ℤ) : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + ((-1 : ℤ) : ℝ))) ^ 2 *
          firstOrderLambda1Im β μ₀ μ₁ 0 (-1) ^ 2 =
        -(kawaharaGroupVelocity β (μ₀ + ((0 : ℤ) : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + ((-1 : ℤ) : ℝ))) ^ 2 *
          σ ^ 2 * (μ₀ + ((0 : ℤ) : ℝ)) * (μ₀ + ((-1 : ℤ) : ℝ)) := by
  obtain ⟨_, _, hsum⟩ := deltaN1_cgSum_eq_zero_at_five_sevenths
  refine ⟨?_, firstOrderAsymptoticEllipse_cleared hrad⟩
  rw [firstOrderLambda1Im_def, hsum]; ring

/-- Cleared-denominator $\Delta n = 2$ asymptotic ellipse identity (4.33), requiring only
$c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$ and $0 \le \text{secondOrderDiscriminant}$, valid at the
vertical-axis degeneracy $\beta = 5/18$ where $c_g(\mu_0 + m) + c_g(\mu_0 + n) = 0$. -/
theorem deltaN2_asymptotic_ellipse_cleared {β σ μ₀ μ₂ : ℝ} {m n : ℤ}
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hD : 0 ≤ secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        secondOrderLambda2Re β σ μ₀ μ₂ m n ^ 2 +
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (secondOrderLambda2Im β σ μ₀ μ₂ m n + secondOrderImagDrift β σ μ₀ m n) ^ 2 =
      -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  have hdiff_ne := sub_ne_zero.mpr hcg_sub
  rw [secondOrderLambda2Re_def, Real.sq_sqrt hD, secondOrderDiscriminant_def,
    secondOrderLambda2Im_add_imagDrift μ₂ hcg_sub]
  field_simp [hdiff_ne]; ring

/-- Scaled cleared-denominator $\Delta n = 2$ drifted asymptotic ellipse identity (4.33) in terms
of `deltaN2IsolaRe` and `deltaN2IsolaIm - deltaN2MostUnstableIm`. -/
theorem deltaN2Isola_asymptotic_ellipse_cleared {β σ μ₀ μ₂ ε : ℝ} {m n : ℤ}
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hD : 0 ≤ secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (deltaN2IsolaRe β σ μ₀ μ₂ ε m n) ^ 2 +
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (deltaN2IsolaIm β σ μ₀ μ₂ ε m n - deltaN2MostUnstableIm β σ μ₀ ε m n) ^ 2 =
      -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        ε ^ 4 * (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  rw [deltaN2IsolaRe_def, deltaN2IsolaIm_def, deltaN2MostUnstableIm_def]
  have him : -kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderLambda2Im β σ μ₀ μ₂ m n -
      (-kawaharaOmega β (μ₀ + (n : ℝ)) - secondOrderImagDrift β σ μ₀ m n * ε ^ 2) =
      ε ^ 2 * (secondOrderLambda2Im β σ μ₀ μ₂ m n + secondOrderImagDrift β σ μ₀ m n) := by ring
  rw [him]; linear_combination ε ^ 4 * deltaN2_asymptotic_ellipse_cleared hcg_sub hD

/-- Vertical-axis degeneracy at $\Delta n = 2, \beta = 5/18, \mu_0 = 2/5$: the drifted imaginary
part vanishes identically and `deltaN2_asymptotic_ellipse_cleared` applies unconditionally. -/
theorem deltaN2_vertical_degeneracy_at_five_eighteenths (σ μ₂ : ℝ)
    (hD : 0 ≤ secondOrderDiscriminant (5 / 18) σ (2 / 5) μ₂ 1 (-1)) :
    let β : ℝ := 5 / 18
    let μ₀ : ℝ := 2 / 5
    secondOrderLambda2Im β σ μ₀ μ₂ 1 (-1) + secondOrderImagDrift β σ μ₀ 1 (-1) = 0 ∧
      (kawaharaGroupVelocity β (μ₀ + ((1 : ℤ) : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + ((-1 : ℤ) : ℝ))) ^ 2 *
          secondOrderLambda2Re β σ μ₀ μ₂ 1 (-1) ^ 2 =
        -(kawaharaGroupVelocity β (μ₀ + ((1 : ℤ) : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + ((-1 : ℤ) : ℝ))) ^ 2 *
          (secondOrderCouplingS2 β σ μ₀ (-1)) ^ 2 *
          (μ₀ + ((1 : ℤ) : ℝ)) * (μ₀ + ((-1 : ℤ) : ℝ)) := by
  obtain ⟨hcol, _, _, hnz, hsum⟩ := deltaN2_cgSum_eq_zero_at_five_eighteenths
  have hcg_sub := kawaharaGroupVelocity_ne_of_isNonzeroCollision (by decide) hcol rfl hnz
  have him : secondOrderLambda2Im (5 / 18) σ (2 / 5) μ₂ 1 (-1) +
      secondOrderImagDrift (5 / 18) σ (2 / 5) 1 (-1) = 0 := by
    rw [secondOrderLambda2Im_add_imagDrift μ₂ hcg_sub, hsum]; ring
  have hell := deltaN2_asymptotic_ellipse_cleared hcg_sub hD
  rw [him, zero_pow two_ne_zero, mul_zero, add_zero] at hell
  exact ⟨him, hell⟩

/-- Cleared-denominator $\Delta n = 3$ drifted asymptotic ellipse identity (4.35). -/
theorem deltaN3_asymptotic_ellipse_cleared {β σ μ₀ δ ε : ℝ} {m n : ℤ}
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hD : 0 ≤ thirdOrderDiscriminant β σ μ₀ δ m n) :
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (deltaN3IsolaRe β σ μ₀ δ ε m n) ^ 2 +
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        (deltaN3IsolaIm β σ μ₀ δ ε m n - deltaN2MostUnstableIm β σ μ₀ ε m n) ^ 2 =
      -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 *
        ε ^ 6 * (thirdOrderCouplingS3 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  have hdiff_ne :
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr hcg_sub
  rw [deltaN3IsolaRe_def, deltaN3IsolaIm_def, deltaN2MostUnstableIm_def, mul_pow,
    Real.sq_sqrt hD, thirdOrderDiscriminant_def]
  have him : -kawaharaOmega β (μ₀ + (n : ℝ)) - ε ^ 2 * secondOrderImagDrift β σ μ₀ m n -
      ε ^ 3 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) * δ -
      (-kawaharaOmega β (μ₀ + (n : ℝ)) - secondOrderImagDrift β σ μ₀ m n * ε ^ 2) =
      -ε ^ 3 * δ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) := by ring
  rw [him]; field_simp [hdiff_ne]; ring

/-! ## Section 2: Group-Velocity Sum Identities and Regular-Curve Combination Witness -/

/-- Closed-form sum of colliding group velocities for $\Delta n = 1$:
for all `IsCollisionBeta 1 β`, $c_g(\mu_0 + 0) + c_g(\mu_0 - 1) = 7\beta - 5$. -/
theorem deltaN1_cgSum_eq {β : ℝ} (hβ : IsCollisionBeta 1 β) :
    kawaharaGroupVelocity β (floquetExponent1 β + ((0 : ℤ) : ℝ)) +
      kawaharaGroupVelocity β (floquetExponent1 β + ((-1 : ℤ) : ℝ)) = 7 * β - 5 := by
  obtain ⟨hpos, _⟩ := collisionRoot1_radicand_bounds hβ
  have hβ0 : β ≠ 0 := by linarith [(isCollisionBeta_one_iff β).mp hβ]
  let s : ℝ := Real.sqrt (12 / (5 * β) - 3)
  have hs2 : s ^ 2 = 12 / (5 * β) - 3 := Real.sq_sqrt (le_of_lt hpos)
  have hs4 : s ^ 4 = (12 / (5 * β) - 3) ^ 2 := by
    linear_combination (s ^ 2 + (12 / (5 * β) - 3)) * hs2
  rw [floquetExponent1_def, kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]
  push_cast
  change -(1 - β) + 3 * ((1 - s) / 2 + 0) ^ 2 - 5 * β * ((1 - s) / 2 + 0) ^ 4 +
      (-(1 - β) + 3 * ((1 - s) / 2 + -1) ^ 2 - 5 * β * ((1 - s) / 2 + -1) ^ 4) = 7 * β - 5
  ring_nf; rw [hs4, hs2]; field_simp [hβ0]; ring

/-- Closed-form sum of colliding group velocities for $\Delta n = 2$:
for all `IsCollisionBeta 2 β` and $k \in \{k_3, k_4\}$, $c_g(k + 2) + c_g(k) = 72\beta - 20$. -/
theorem deltaN2_cgSum_eq {β k : ℝ} (hβ : IsCollisionBeta 2 β)
    (hk : k = collisionRoot2Plus β ∨ k = collisionRoot2Minus β) :
    kawaharaGroupVelocity β (k + 2) + kawaharaGroupVelocity β k = 72 * β - 20 := by
  obtain ⟨hpos, _⟩ := collisionRoot2_radicand_bounds hβ
  have hβ0 : β ≠ 0 := by linarith [(isCollisionBeta_two_iff β).mp hβ]
  let r : ℝ := Real.sqrt (3 / (5 * β) - 2)
  have hr2 : r ^ 2 = 3 / (5 * β) - 2 := Real.sq_sqrt (le_of_lt hpos)
  let y : ℝ := k + 1
  have hy2 : y ^ 2 = 3 / (5 * β) - 2 := by
    dsimp only [y]; rw [← hr2]
    rcases hk with rfl | rfl
    · rw [collisionRoot2Plus_def]; dsimp only [r]; ring
    · rw [collisionRoot2Minus_def]; dsimp only [r]; ring
  have hy4 : y ^ 4 = (3 / (5 * β) - 2) ^ 2 := by
    linear_combination (y ^ 2 + (3 / (5 * β) - 2)) * hy2
  have hsum_k : k + 2 = y + 1 ∧ k = y - 1 := ⟨by dsimp only [y]; ring, by dsimp only [y]; ring⟩
  rw [hsum_k.1, hsum_k.2, kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]
  ring_nf; rw [hy4, hy2]; field_simp [hβ0]; ring

private theorem misprint_ne_of_coeffA_ne_zero {B A S : ℝ} (hA : A ≠ 0) (hS : S ≠ 2) :
    B - A ≠ B - (S / 2) * A := by
  intro hEq
  have hmul : (1 - S / 2) * A = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | hA0
  · exact hS (by linarith)
  · exact hA hA0

/-- Exact rational witness at $\beta = 48/65$ ($\mu_0 = 1/4$) showing that
$\mathcal{B}_0 - \mathcal{A}_0 \neq
\mathcal{B}_0 - \frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}\mathcal{A}_0$. -/
theorem tex_line602_misprint_differs_at_48_65 :
    let β : ℝ := 48 / 65
    let σ : ℝ := 1
    let μ₀ : ℝ := floquetExponent1 β
    let m : ℤ := 0
    let n : ℤ := -1
    let μ₂ : ℝ := regularCurveMu2 β σ μ₀ m n
    IsCollisionBeta 1 β ∧ μ₀ = 1 / 4 ∧
      higherOrderCoeffA β σ μ₀ 0 μ₂ m n = 13429 / 9450 ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) = 11 / 65 ∧
      higherOrderCoeffB β σ μ₀ 0 μ₂ m n - higherOrderCoeffA β σ μ₀ 0 μ₂ m n ≠
        higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
          ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
            higherOrderCoeffA β σ μ₀ 0 μ₂ m n := by
  dsimp only
  have hcol : IsCollisionBeta 1 (48 / 65) := by rw [isCollisionBeta_one_iff]; norm_num
  have hμ₀ : floquetExponent1 (48 / 65) = 1 / 4 := by
    rw [floquetExponent1_def, show (12 : ℝ) / (5 * (48 / 65)) - 3 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hcg_sum : kawaharaGroupVelocity (48 / 65) (floquetExponent1 (48 / 65) + ((0 : ℤ) : ℝ)) +
      kawaharaGroupVelocity (48 / 65) (floquetExponent1 (48 / 65) + ((-1 : ℤ) : ℝ)) = 11 / 65 := by
    rw [deltaN1_cgSum_eq hcol]; norm_num
  have hA : higherOrderCoeffA (48 / 65) 1 (floquetExponent1 (48 / 65)) 0
      (regularCurveMu2 (48 / 65) 1 (floquetExponent1 (48 / 65)) 0 (-1)) 0 (-1) = 13429 / 9450 := by
    rw [hμ₀, higherOrderCoeffA_def, higherOrderCoeffC_def, higherOrderCoeffC_def,
      regularCurveMu2_def, regularCurveShiftP_def, regularCurveShiftP_def,
      higherOrderShiftP_def, higherOrderShiftP_def, higherOrderDispersionD_def,
      higherOrderDispersionD_def, modeCouplingQ_def, modeCouplingQ_def,
      stokesU2Mode0_def, stokesC2_def, kawaharaGroupVelocity_def, kawaharaGroupVelocity_def,
      kawaharaOmega_def, kawaharaOmega_def, kawaharaOmega_def, kawaharaOmega_def]
    norm_num
  refine ⟨hcol, hμ₀, hA, hcg_sum, misprint_ne_of_coeffA_ne_zero ?_ ?_⟩
  · rw [hA]; norm_num
  · rw [hcg_sum]; norm_num

/-- Explicit witness at the Figure 1–3, 6–7 parameter $\beta = 7/10$ that
$\mathcal{B}_0 - \mathcal{A}_0 \neq
\mathcal{B}_0 - \frac{c_g(\mu_0 + m) + c_g(\mu_0 + n)}{2}\mathcal{A}_0$. -/
theorem tex_line602_misprint_differs_at_seven_tenths :
    let β : ℝ := 7 / 10
    let σ : ℝ := 1
    let μ₀ : ℝ := floquetExponent1 β
    let m : ℤ := 0
    let n : ℤ := -1
    let μ₂ : ℝ := regularCurveMu2 β σ μ₀ m n
    higherOrderCoeffB β σ μ₀ 0 μ₂ m n - higherOrderCoeffA β σ μ₀ 0 μ₂ m n ≠
      higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
          higherOrderCoeffA β σ μ₀ 0 μ₂ m n := by
  dsimp only
  let s : ℝ := Real.sqrt (12 / (5 * (7 / 10 : ℝ)) - 3)
  have hrad : (12 : ℝ) / (5 * (7 / 10)) - 3 = 3 / 7 := by norm_num
  have hs_pos : 0 < s := by dsimp only [s]; rw [hrad]; exact Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 / 7 := by dsimp only [s]; rw [hrad]; exact Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 3 / 7 * s := by linear_combination s * hs_sq
  have hs4 : s ^ 4 = 9 / 49 := by linear_combination (s ^ 2 + 3 / 7) * hs_sq
  have hs5 : s ^ 5 = 9 / 49 * s := by linear_combination s * hs4
  have hμ₀ : floquetExponent1 (7 / 10) = (1 - s) / 2 := by rw [floquetExponent1_def]
  have hΩ2 : kawaharaOmega (7 / 10) 2 = -15 := by rw [kawaharaOmega_def]; norm_num
  have hcg_pair :
      kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) =
          -s / 4 - 1 / 20 ∧
        kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) =
          s / 4 - 1 / 20 := by
    rw [hμ₀, kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]
    push_cast; constructor <;> (ring_nf; rw [hs4, hs3, hs_sq]; ring)
  have hΩn : kawaharaOmega (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) = -s / 14 := by
    rw [hμ₀, kawaharaOmega_def]; push_cast; ring_nf; rw [hs5, hs4, hs3, hs_sq]; ring
  have hΩ_diffs :
      kawaharaOmega (7 / 10) (floquetExponent1 (7 / 10) + ((1 : ℤ) : ℝ)) -
          kawaharaOmega (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) =
          (13 * s - 9) / 2 ∧
        kawaharaOmega (7 / 10) (floquetExponent1 (7 / 10) + ((-2 : ℤ) : ℝ)) -
          kawaharaOmega (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) =
          (13 * s + 9) / 2 := by
    rw [hΩn, hμ₀, kawaharaOmega_def, kawaharaOmega_def]
    push_cast; constructor <;> (ring_nf; rw [hs5, hs4, hs3, hs_sq]; ring)
  have hQ_m : modeCouplingQ (7 / 10) 1 (floquetExponent1 (7 / 10)) (-1) (0 + 1) =
      -7 * s / 2 - 5 / 2 := by
    have hd_ne : (13 * s - 9) / 2 ≠ 0 := by
      intro h0
      have : s ^ 2 = (9 / 13 : ℝ) ^ 2 := by rw [show s = 9 / 13 by linarith]
      rw [hs_sq] at this; norm_num at this
    rw [modeCouplingQ_def, show (0 : ℤ) + 1 = (1 : ℤ) from rfl, hΩ_diffs.1, hμ₀, div_eq_iff hd_ne]
    push_cast; ring_nf; rw [hs_sq]; ring
  have hQ_n : modeCouplingQ (7 / 10) 1 (floquetExponent1 (7 / 10)) (-1) (-1 + -1) =
      7 * s / 2 - 5 / 2 := by
    rw [modeCouplingQ_def, show (-1 + -1 : ℤ) = (-2 : ℤ) from rfl, hΩ_diffs.2, hμ₀,
      div_eq_iff (by linarith)]
    push_cast; ring_nf; rw [hs_sq]; ring
  have hD_pair : higherOrderDispersionD (7 / 10) (floquetExponent1 (7 / 10)) 0 =
        3 * s / 2 - 1 / 2 ∧
      higherOrderDispersionD (7 / 10) (floquetExponent1 (7 / 10)) (-1) = 3 * s / 2 + 1 / 2 := by
    rw [higherOrderDispersionD_def, higherOrderDispersionD_def, hμ₀]
    push_cast; constructor <;> (ring_nf; rw [hs3, hs_sq]; ring)
  have hP_pair : higherOrderShiftP (7 / 10) 1 (floquetExponent1 (7 / 10)) (-1) 0 1 =
        -8 * s / 15 - 7 / 15 ∧
      higherOrderShiftP (7 / 10) 1 (floquetExponent1 (7 / 10)) (-1) (-1) (-1) =
        7 / 15 - 8 * s / 15 := by
    rw [higherOrderShiftP_def, higherOrderShiftP_def, stokesU2Mode0_def, stokesC2_def, hΩ2, hQ_m,
      hQ_n, hμ₀]
    push_cast; constructor <;> (ring_nf; rw [hs_sq]; ring)
  have hcg_diff : kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) -
      kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) = -s / 2 := by
    linarith [hcg_pair.1, hcg_pair.2]
  have hcg_sq : (kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) -
      kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ))) ^ 2 =
      3 / 28 := by rw [hcg_diff]; ring_nf; rw [hs_sq]; norm_num
  have hratio : 4 * (1 : ℝ) ^ 2 * (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) *
      (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) /
      (kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) -
        kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ))) ^ 2 =
      -16 / 3 := by rw [hcg_sq, hμ₀]; push_cast; ring_nf; rw [hs_sq]; norm_num
  have hPr_pair : regularCurveShiftP (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 (-1) 0 1 =
        11 / 5 - 128 * s / 15 ∧
      regularCurveShiftP (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 (-1) (-1) (-1) =
        -128 * s / 15 - 11 / 5 := by
    rw [regularCurveShiftP_def, regularCurveShiftP_def, hP_pair.1, hP_pair.2, hratio, hD_pair.1,
      hD_pair.2]
    constructor <;> ring
  have hμ₂ : regularCurveMu2 (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 (-1) = -28 * s / 15 := by
    have hdiv1 : (11 / 5 - 128 * s / 15 - (-128 * s / 15 - 11 / 5)) / (-s / 2) =
        -308 * s / 15 := by rw [div_eq_iff (by linarith)]; ring_nf; rw [hs_sq]; norm_num
    rw [regularCurveMu2_def, hPr_pair.1, hPr_pair.2, hcg_sq, hcg_diff, hdiv1, hμ₀]; push_cast; ring
  have hA : higherOrderCoeffA (7 / 10) 1 (floquetExponent1 (7 / 10)) 0
      (regularCurveMu2 (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 (-1)) 0 (-1) = 94 * s / 75 := by
    rw [higherOrderCoeffA_def, higherOrderCoeffC_def, higherOrderCoeffC_def, hμ₂, hcg_pair.1,
      hcg_pair.2, hP_pair.1, hP_pair.2]; ring
  refine misprint_ne_of_coeffA_ne_zero ?_ (by linarith [hcg_pair.1, hcg_pair.2])
  rw [hA]; positivity

/-! ## Section 3: Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Joint-hypothesis non-vacuity witness for $\Delta n = 1$ at the paper's Figure 1–3, 6–7
parameters $\beta = 7/10$, $\sigma = 1$, $\varepsilon = 1/1000$, $\mu_1 = 0$. -/
theorem nonvacuity_deltaN1_figureParameters :
    let β : ℝ := 7 / 10; let σ : ℝ := 1; let ε : ℝ := 1 / 1000
    let μ₀ : ℝ := floquetExponent1 β; let m : ℤ := 0; let n : ℤ := -1; let μ₁ : ℝ := 0
    let lam₁ : ℂ := firstOrderLambda1Plus β σ μ₀ μ₁ m n
    let γ₀ : ℂ := firstOrderGamma0 β σ μ₀ μ₁ m lam₁
    IsNonresonantBeta β ∧ IsCollisionBeta 1 β ∧ μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      IsNonzeroCollision β μ₀ m n ∧ HasOppositeKreinSignatures μ₀ m n ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 ∧
      0 < firstOrderFloquetHalfWidth β σ μ₀ m n ∧
      IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀ ∧ 0 < lam₁.re ∧
      firstOrderRealPart β σ μ₀ μ₁ m n ≠ 0 ∧
      (ε * firstOrderLambda1Re β σ μ₀ μ₁ m n) ^ 2 / firstOrderEllipseSemiMajor σ μ₀ ε m n ^ 2 +
        (-kawaharaOmega β (μ₀ + (n : ℝ)) + ε * firstOrderLambda1Im β μ₀ μ₁ m n +
          kawaharaOmega β (μ₀ + (n : ℝ))) ^ 2 /
          firstOrderEllipseSemiMinor β σ μ₀ ε m n ^ 2 = 1 := by
  dsimp only
  have hcol : IsCollisionBeta 1 (7 / 10) := by rw [isCollisionBeta_one_iff]; norm_num
  have hnr := isNonresonantBeta_of_isCollisionBeta_one hcol
  obtain ⟨hμ_gt, hμ_lt⟩ := floquetExponent1_mem_Ioo hcol
  have hnz := isNonzeroCollision_one hcol
  have hkrein := hasOppositeKreinSignatures_one hcol
  have hkrein_lt :
      (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) *
        (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) < 0 := by
    have hk := (hasOppositeKreinSignatures_iff (floquetExponent1 (7 / 10)) 0 (-1)).mp hkrein
    linarith
  have hcg_sub := kawaharaGroupVelocity_ne_of_isNonzeroCollision (by decide) hcol rfl hnz
  have hcg_sum :
      kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((0 : ℤ) : ℝ)) +
        kawaharaGroupVelocity (7 / 10) (floquetExponent1 (7 / 10) + ((-1 : ℤ) : ℝ)) ≠ 0 := by
    rw [deltaN1_cgSum_eq hcol]; norm_num
  have hM1_pos := firstOrderFloquetHalfWidth_pos hcg_sub one_ne_zero hkrein_lt
  have hμ1_lt : |(0 : ℝ)| <
      firstOrderFloquetHalfWidth (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 (-1) := by
    simpa using hM1_pos
  have hrad_nonneg :=
    le_of_lt ((firstOrderRadicand_pos_iff hcg_sub one_ne_zero hkrein_lt).mpr hμ1_lt)
  have hre_pos := firstOrderLambda1Plus_re_pos hcg_sub one_ne_zero hkrein_lt hμ1_lt
  have hlam0_ne : firstOrderRealPart (7 / 10) 1 (floquetExponent1 (7 / 10)) 0 0 (-1) ≠ 0 := by
    rw [firstOrderRealPart_def]
    rw [firstOrderLambda1Plus_re, firstOrderLambda1Re_def, firstOrderRadicand_def] at hre_pos
    exact ne_of_gt hre_pos
  refine ⟨hnr, hcol, ⟨le_of_lt hμ_gt, le_of_lt hμ_lt⟩, hnz, hkrein, hcg_sub, hcg_sum, hM1_pos,
    isFirstOrderSolvable_plus_of_abs_lt hcg_sub one_ne_zero hkrein_lt hμ1_lt, hre_pos, hlam0_ne,
    firstOrderAsymptoticEllipse_canonical (by norm_num) hcg_sub hcg_sum one_ne_zero hkrein_lt
      hrad_nonneg⟩

/-- Joint-hypothesis non-vacuity witness for $\Delta n = 2$ at $\beta = 1/4$, $\sigma = 1$,
$\varepsilon = 1/1000$, $\mu_0 = 1 - \sqrt{2/5}$, $m = 0$, $n = -2$. -/
theorem nonvacuity_deltaN2_figureParameters :
    let β : ℝ := 1 / 4; let σ : ℝ := 1; let ε : ℝ := 1 / 1000
    let μ₀ : ℝ := 1 - Real.sqrt (2 / 5); let m : ℤ := 0; let n : ℤ := -2
    let μ₂ : ℝ := secondOrderFloquetCenter β σ μ₀ m n
    let lam₂ : ℂ := secondOrderLambda2Plus β σ μ₀ μ₂ m n
    let γ₀ : ℂ := secondOrderGamma0 β σ μ₀ μ₂ m n lam₂
    IsNonresonantBeta β ∧ IsCollisionBeta 2 β ∧ μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      IsNonzeroCollision β μ₀ m n ∧ HasOppositeKreinSignatures μ₀ m n ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 ∧
      secondOrderCouplingS2 β σ μ₀ n = -2 ∧ secondOrderCouplingS2 β σ μ₀ n ≠ 0 ∧
      0 < secondOrderDiscriminant β σ μ₀ μ₂ m n ∧
      DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n lam₂ γ₀ ∧
      (deltaN2IsolaRe β σ μ₀ μ₂ ε m n) ^ 2 / (secondOrderSemiAxisA β σ μ₀ ε m n) ^ 2 +
        (deltaN2IsolaIm β σ μ₀ μ₂ ε m n - deltaN2MostUnstableIm β σ μ₀ ε m n) ^ 2 /
          (secondOrderSemiAxisB β σ μ₀ ε m n) ^ 2 = 1 := by
  dsimp only
  have hcol : IsCollisionBeta 2 (1 / 4) := by rw [isCollisionBeta_two_iff]; norm_num
  have hnr := isNonresonantBeta_of_isCollisionBeta_two hcol
  have hrad : (3 : ℝ) / (5 * (1 / 4)) - 2 = 2 / 5 := by norm_num
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (3 / (5 * (1 / 4)) - 2) := by
    rw [hrad]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hμ₀_eq : (1 - Real.sqrt (2 / 5) : ℝ) = 1 - Real.sqrt (3 / (5 * (1 / 4)) - 2) := by rw [hrad]
  obtain ⟨hμ_Icc, _, hnz⟩ := (collision_two_iff hcol (1 - Real.sqrt (2 / 5)) 0 (-2)).mpr
    (Or.inr ⟨hμ₀_eq, le_of_lt hsqrt_gt, rfl, rfl⟩)
  have hkrein := hasOppositeKreinSignatures_of_isNonzeroCollision (by decide) hcol rfl hnz
  have hkrein_lt :
      ((1 - Real.sqrt (2 / 5) : ℝ) + ((0 : ℤ) : ℝ)) *
        ((1 - Real.sqrt (2 / 5) : ℝ) + ((-2 : ℤ) : ℝ)) < 0 := by
    have hk := (hasOppositeKreinSignatures_iff (1 - Real.sqrt (2 / 5)) 0 (-2)).mp hkrein
    linarith
  have hcg_sub := kawaharaGroupVelocity_ne_of_isNonzeroCollision (by decide) hcol rfl hnz
  have hroot2 : (1 - Real.sqrt (2 / 5) : ℝ) + ((-2 : ℤ) : ℝ) = collisionRoot2Minus (1 / 4) := by
    rw [collisionRoot2Minus_def, hrad]; push_cast; ring
  have hcg_sum :
      kawaharaGroupVelocity (1 / 4) ((1 - Real.sqrt (2 / 5) : ℝ) + ((0 : ℤ) : ℝ)) +
        kawaharaGroupVelocity (1 / 4) ((1 - Real.sqrt (2 / 5) : ℝ) + ((-2 : ℤ) : ℝ)) ≠ 0 := by
    have hadd : (1 - Real.sqrt (2 / 5) : ℝ) + ((0 : ℤ) : ℝ) = collisionRoot2Minus (1 / 4) + 2 := by
      rw [← hroot2]; push_cast; ring
    rw [hadd, hroot2, deltaN2_cgSum_eq hcol (Or.inr rfl)]; norm_num
  have hS2_eq : secondOrderCouplingS2 (1 / 4) 1 (1 - Real.sqrt (2 / 5)) (-2) = -2 := by
    rw [secondOrderCouplingS2_eq_of_collisionRoot2 hcol 1 _ (-2) (Or.inr hroot2)]; norm_num
  have hS2_ne : secondOrderCouplingS2 (1 / 4) 1 (1 - Real.sqrt (2 / 5)) (-2) ≠ 0 := by
    rw [hS2_eq]; norm_num
  have hD_pos :
      0 < secondOrderDiscriminant (1 / 4) 1 (1 - Real.sqrt (2 / 5))
        (secondOrderFloquetCenter (1 / 4) 1 (1 - Real.sqrt (2 / 5)) 0 (-2)) 0 (-2) := by
    rw [secondOrderDiscriminant_at_center hcg_sub, hS2_eq]; nlinarith
  refine ⟨hnr, hcol, hμ_Icc, hnz, hkrein, hcg_sub, hcg_sum, hS2_eq, hS2_ne, hD_pos,
    deltaN2SecondOrderSolvable_plus hD_pos,
    deltaN2_asymptotic_ellipse_semiAxes_eq (by norm_num) hS2_ne hcg_sub hcg_sum hkrein_lt
      (le_of_lt hD_pos)⟩

/-- Joint-hypothesis non-vacuity witness for $\Delta n = 3$ at the exact rational parameters
$\beta = 68/505$, $\sigma = 1$, $\varepsilon = 1/1000$, $\mu_0 = 1/2$, $m = 2$, $n = -1$,
$\delta = 0$. -/
theorem nonvacuity_deltaN3_witness :
    let β : ℝ := 68 / 505; let σ : ℝ := 1; let ε : ℝ := 1 / 1000
    let μ₀ : ℝ := 1 / 2; let m : ℤ := 2; let n : ℤ := -1; let δ : ℝ := 0
    IsNonresonantBeta β ∧ IsCollisionBeta 3 β ∧ μ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      IsNonzeroCollision β μ₀ m n ∧ HasOppositeKreinSignatures μ₀ m n ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ∧
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 ∧
      thirdOrderCouplingS3 β σ μ₀ n = -2948089 / 2494800 ∧
      thirdOrderCouplingS3 β σ μ₀ n ≠ 0 ∧ 0 < thirdOrderDiscriminant β σ μ₀ δ m n ∧
      (deltaN3IsolaRe β σ μ₀ δ ε m n) ^ 2 / ε ^ 6 +
        (deltaN3IsolaIm β σ μ₀ δ ε m n + kawaharaOmega β (μ₀ + (n : ℝ)) +
            ε ^ 2 * secondOrderImagDrift β σ μ₀ m n) ^ 2 /
          (ε ^ 6 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
              kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
            (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
              kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
        -(thirdOrderCouplingS3 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  dsimp only
  obtain ⟨hnr, hcol, hμ_Icc, ⟨_, hnz⟩, _, _⟩ := not_unique_collision_integers_at_three_68_505
  have hkrein : HasOppositeKreinSignatures (1 / 2) 2 (-1) := by
    rw [hasOppositeKreinSignatures_iff]; norm_num
  have hcg_sub :
      kawaharaGroupVelocity (68 / 505) ((1 / 2 : ℝ) + ((2 : ℤ) : ℝ)) ≠
        kawaharaGroupVelocity (68 / 505) ((1 / 2 : ℝ) + ((-1 : ℤ) : ℝ)) := by
    rw [kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]; norm_num
  have hcg_sum :
      kawaharaGroupVelocity (68 / 505) ((1 / 2 : ℝ) + ((2 : ℤ) : ℝ)) +
        kawaharaGroupVelocity (68 / 505) ((1 / 2 : ℝ) + ((-1 : ℤ) : ℝ)) ≠ 0 := by
    rw [kawaharaGroupVelocity_def, kawaharaGroupVelocity_def]; norm_num
  have hS3_eq : thirdOrderCouplingS3 (68 / 505) 1 (1 / 2) (-1) = -2948089 / 2494800 := by
    rw [thirdOrderCouplingS3_def, modeCouplingQ_def, modeCouplingQ_def, stokesU2Mode2_def,
      stokesU3Mode3_def, kawaharaOmega_def, kawaharaOmega_def, kawaharaOmega_def,
      kawaharaOmega_def, kawaharaOmega_def]; norm_num
  have hS3_ne : thirdOrderCouplingS3 (68 / 505) 1 (1 / 2) (-1) ≠ 0 := by rw [hS3_eq]; norm_num
  have hD_pos : 0 < thirdOrderDiscriminant (68 / 505) 1 (1 / 2) 0 2 (-1) := by
    rw [thirdOrderDiscriminant_def, hS3_eq]; norm_num
  refine ⟨hnr, hcol, hμ_Icc, hnz, hkrein, hcg_sub, hcg_sum, hS3_eq, hS3_ne, hD_pos,
    deltaN3_asymptotic_ellipse_eq (by norm_num) hcg_sub hcg_sum (le_of_lt hD_pos)⟩

end Papers.arxiv_2101_06601
