module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. G. Bostrem, E. G. Ekomasov, J. Kishine,
   A. S. Ovchinnikov, V. E. Sinitsyn, "Dark discrete breather modes in monoaxial chiral
   helimagnet with easy-plane anisotropy", arXiv:2112.04341 (v1),
   https://arxiv.org/abs/2112.04341, DOI: https://doi.org/10.1103/PhysRevB.104.214420. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04341.BrightLattices
public import Papers.arxiv_2112_04341.ClassificationAndBoundary
public import Papers.arxiv_2112_04341.DarkLattices
public import Papers.arxiv_2112_04341.Duffing
public import Papers.arxiv_2112_04341.SpinModel
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Formal Disproofs of Literal Errata in `DarkBreathers.tex`

This module formalizes standard-Lean-axiom refutations (and non-vacuity witnesses for all standing
assumptions) of six mathematical discrepancies found in the compiled text of `arXiv:2112.04341v1`
(`DarkBreathers.tex`), together with the corresponding sharp repairs:

1. **`DarkBreathers.tex:155`** (`erratum_brightTwo_lower_bound`): the type-2 bright lattice
   parameter bound is written `c > -α² / (2 β²)` instead of `c > -α² / (2 β)`.
2. **`DarkBreathers.tex:193`** (`erratum_dark_c_upper_bound`,
   `erratum_dark_c_upper_bound_crNb3S6`): the dark lattice first-integral condition claims
   `0 < c < β / 2 - α`, which is empty in the `CrNb₃S₆` bottom-dark regime
   `Ω = -0.28` where bounded `|darkLattice| < 1` modes exist for `0 < c < -α² / (2 β)`.
3. **`DarkBreathers.tex:251, 256`** (`erratum_shootingA_misbracketed`,
   `erratum_shooting_recursion_missing_factor`): the Eq. (19) shooting recursion misplaces the
   closing parenthesis inside `√(1 - sₙ₋₁² + 2 B √(1 - sₙ²))` in `Aₙ` and omits the factor `sₙ`
   multiplying `√(1 + (1 - sₙ²) q₀² - Aₙ²)` in `sₙ₊₁`.
4. **`DarkBreathers.tex:307`** (`erratum_botDark_boundary_inequality_direction`): the bottom-dark
   boundary estimate reverses `<` to `>` when dividing by the negative factor `1 - 2 B - W`.
5. **`DarkBreathers.tex:347`** (`erratum_dn_K_formula`,
   `erratum_brightTwo_min_div_max_formula`): writes `dn(K, κ) = 1 - κ²` instead of `√(1 - κ²)`.
6. **`DarkBreathers.tex:342`** (`erratum_edgeFirstIntegral_const_coeff`,
   `erratum_edgeFirstIntegral_asymptotic_coeff`): the edge first-integral expansion writes
   `2 (1 + W) / W` instead of `((1 + W) / W)²` for the constant part of the `ψ²` coefficient.

All theorems in this module depend strictly on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* `DarkBreathers.tex`: lines 155, 193, 250–257, 305–309, 342, 347.
-/

public section

namespace Papers.arxiv_2112_04341

open Filter Real TauCeti.Real Topology

/-! ### 1. Type-2 Bright Lower Bound (`DarkBreathers.tex:155`) -/

/-- Sharp positivity equivalence for both type-2 bright breather radicands (`α > 0`, `β > 0`):
both `α² / β² + 2 c / β` and `α² + 2 β c` are positive if and only if `-(α² / (2 β)) < c`. -/
theorem brightTwo_radicand_pos_iff {α β c : ℝ} (hβ : 0 < β) :
    (0 < α ^ 2 / β ^ 2 + 2 * c / β ↔ -(α ^ 2 / (2 * β)) < c) ∧
      (0 < α ^ 2 + 2 * β * c ↔ -(α ^ 2 / (2 * β)) < c) := by
  have h1 : α ^ 2 / β ^ 2 + 2 * c / β = (α ^ 2 + 2 * β * c) / β ^ 2 := by
    field_simp [hβ.ne']
  have h2 : 0 < α ^ 2 + 2 * β * c ↔ -(α ^ 2 / (2 * β)) < c := by
    constructor
    · intro hc
      have hpos : 0 < (2 * β)⁻¹ := inv_pos.mpr (mul_pos two_pos hβ)
      have hprod := mul_pos hc hpos
      have hid : (α ^ 2 + 2 * β * c) * (2 * β)⁻¹ = c + α ^ 2 / (2 * β) := by
        field_simp [hβ.ne']
        ring
      linarith
    · intro hc
      have h := mul_lt_mul_of_pos_left hc (mul_pos two_pos hβ)
      have hmul : 2 * β * -(α ^ 2 / (2 * β)) = -(α ^ 2) := by
        field_simp [hβ.ne']
      linarith
  rw [h1, div_pos_iff_of_pos_right (sq_pos_of_pos hβ)]
  exact ⟨h2, h2⟩

/-- **Disproof of `DarkBreathers.tex:155`**: the printed bound `c > -α² / (2 β²)` does NOT
guarantee positivity of the type-2 bright radicand `α² / β² + 2 c / β` for `c < 0`, as shown by
`(α, β, c) = (1, 1 / 2, -3 / 2)` where `-α² / (2 β²) = -2 < -3 / 2 < 0` yet
`α² / β² + 2 c / β = -2 < 0`. -/
theorem erratum_brightTwo_lower_bound :
    ¬ (∀ α β c : ℝ, 0 < α → 0 < β → -(α ^ 2 / (2 * β ^ 2)) < c → c < 0 →
      0 < α ^ 2 / β ^ 2 + 2 * c / β) := by
  intro h
  have hrad := h 1 (1 / 2) (-3 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)
  norm_num at hrad

/-- Non-vacuity witness for the sharp type-2 bright parameter domain `-(α² / (2 β)) < c < 0` and
its `SolvesDuffing` solution at `(α, β, c) = (1, 1 / 2, -1 / 2)`. -/
theorem erratum_brightTwo_lower_bound_nonvacuity (z0 : ℝ) :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let c : ℝ := -1 / 2
    0 < α ∧ 0 < β ∧ -(α ^ 2 / (2 * β)) < c ∧ c < 0 ∧
      0 < α ^ 2 / β ^ 2 + 2 * c / β ∧
      SolvesDuffing α β (brightLatticeTwo α β c z0) := by
  refine ⟨one_pos, by norm_num, by norm_num, by norm_num, by norm_num,
    solvesDuffing_brightLatticeTwo one_pos (by norm_num) (by norm_num) (by norm_num) z0⟩

/-! ### 2. Dark Breather First-Integral Upper Bound (`DarkBreathers.tex:193`) -/

/-- **Disproof of `DarkBreathers.tex:193` (CrNb₃S₆ specialization)**: in the physical `CrNb₃S₆`
bottom-dark regime at `Ω = -7 / 25` (`-0.28`), `β / 2 - α < 0`, so the interval
`0 < c < β / 2 - α` claimed by Eq. (9) is empty, even though bounded `|darkLattice| < 1`
solutions exist for `0 < c < -α² / (2 β)` (`crNb3S6_botDark_exists`). -/
theorem erratum_dark_c_upper_bound_crNb3S6 :
    ¬ ∃ c : ℝ,
      0 < c ∧
        c < (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).2 / 2 -
          (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).1 := by
  have hw := crNb3S6Witness
  have hB : crNb3S6Params.B = 3 / 20 := hw.1
  have hq : crNb3S6Params.q0 = 4 / 25 := hw.2.1
  have hW_pos : 0 < crNb3S6Params.W := crNb3S6Params.W_pos
  have hW_hi : crNb3S6Params.W < 102 / 100 := by
    rw [ChiralHelimagnetParams.W_def, hq]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hprod :
      crNb3S6Params.W *
          ((crNb3S6Params.botCoeffsOfFreq (-7 / 25)).2 / 2 -
            (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).1) <
        0 := by
    rw [ChiralHelimagnetParams.botCoeffsOfFreq_def, ChiralHelimagnetParams.omegaBot_def]
    dsimp only
    have hW_ne : crNb3S6Params.W ≠ 0 := hW_pos.ne'
    have hid :
        crNb3S6Params.W *
            ((2 - 2 * crNb3S6Params.B - 2 * crNb3S6Params.W) / (2 * crNb3S6Params.W) / 2 -
              (2 - 2 * crNb3S6Params.B - 2 * crNb3S6Params.W - (-7 / 25)) /
                crNb3S6Params.W) =
          3 * crNb3S6Params.B / 2 + 3 * crNb3S6Params.W / 2 - 3 / 2 - 7 / 25 := by
      field_simp [hW_ne]
      ring
    rw [hid, hB]
    linarith
  have hneg :
      (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).2 / 2 -
        (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).1 < 0 := by
    by_contra! hge
    have : 0 ≤ crNb3S6Params.W *
        ((crNb3S6Params.botCoeffsOfFreq (-7 / 25)).2 / 2 -
          (crNb3S6Params.botCoeffsOfFreq (-7 / 25)).1) := mul_nonneg hW_pos.le hge
    linarith
  rintro ⟨c, hc_pos, hc_lt⟩
  linarith

/-- **Disproof of `DarkBreathers.tex:193` (universal claim)**: the bright small-amplitude
condition `c < β / 2 - α` is NOT required for `|darkLattice α β c z0 z| < 1` in the physical
dark regime `(p, ω)` with `α < 0`, `β < 0`, `β < α`, and `0 < c < -α² / (2 β)`, as witnessed by
`crNb3S6_botDark_exists`. -/
theorem erratum_dark_c_upper_bound :
    ¬ (∀ (p : ChiralHelimagnetParams) (ω c z0 : ℝ),
      let α := (p.botCoeffs ω).1
      let β := (p.botCoeffs ω).2
      α < 0 → β < 0 → β < α → 0 < c → c < -(α ^ 2 / (2 * β)) →
      (∀ z : ℝ, |darkLattice α β c z0 z| < 1) →
      c < β / 2 - α) := by
  intro h
  obtain ⟨ω, hOm, hα, hβ, hβα, hc_pos, hc_lt, hbound⟩ := crNb3S6_botDark_exists
  set c := -((crNb3S6Params.botCoeffs ω).1 ^ 2 / (2 * (crNb3S6Params.botCoeffs ω).2)) / 2
  have hc_upper := h crNb3S6Params ω c 0 hα hβ hβα hc_pos hc_lt (hbound 0)
  have heq : crNb3S6Params.botCoeffs ω = crNb3S6Params.botCoeffsOfFreq (-7 / 25) := by
    rw [ChiralHelimagnetParams.botCoeffs_def, hOm]
  rw [heq] at hc_upper
  exact erratum_dark_c_upper_bound_crNb3S6 ⟨c, hc_pos, hc_upper⟩

/-! ### 3. Shooting Recursion Errata (`DarkBreathers.tex:251, 256`) -/

/-- Literal `Aₙ` formula from `DarkBreathers.tex:254-257`, where the closing parenthesis is
misplaced so `+ 2 B √(1 - sₙ²)` sits inside `√(1 - sₙ₋₁² + ...)`. -/
noncomputable def shootingALiteral (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) : ℝ :=
  s_prev * √(1 - s_curr ^ 2) * p.W + s_curr * (Ω - √(1 - s_prev ^ 2 + 2 * p.B * √(1 - s_curr ^ 2)))

theorem shootingALiteral_def (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) :
    shootingALiteral p Ω s_prev s_curr =
      s_prev * √(1 - s_curr ^ 2) * p.W +
        s_curr * (Ω - √(1 - s_prev ^ 2 + 2 * p.B * √(1 - s_curr ^ 2))) := by rfl

/-- Literal Eq. (19) shooting recursion from `DarkBreathers.tex:251` with `shootingALiteral`,
omitting the `sₙ` factor before `√(1 + (1 - sₙ²) q₀² - Aₙ²)`. -/
noncomputable def shootingNextLiteral (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) : ℝ :=
  let A := shootingALiteral p Ω s_prev s_curr
  (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) + √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
    (1 + (1 - s_curr ^ 2) * p.q0 ^ 2)

theorem shootingNextLiteral_def (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) :
    shootingNextLiteral p Ω s_prev s_curr =
      let A := shootingALiteral p Ω s_prev s_curr
      (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) + √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
        (1 + (1 - s_curr ^ 2) * p.q0 ^ 2) := by rfl

/-- Eq. (19) from `DarkBreathers.tex:251` using the repaired `shootingA`, still omitting the `sₙ`
factor in front of the discriminant square root. -/
noncomputable def shootingNextFixedALiteral (p : ChiralHelimagnetParams)
    (Ω s_prev s_curr : ℝ) : ℝ :=
  let A := shootingA p Ω s_prev s_curr
  (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) + √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
    (1 + (1 - s_curr ^ 2) * p.q0 ^ 2)

theorem shootingNextFixedALiteral_def (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) :
    shootingNextFixedALiteral p Ω s_prev s_curr =
      let A := shootingA p Ω s_prev s_curr
      (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) + √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
        (1 + (1 - s_curr ^ 2) * p.q0 ^ 2) := by rfl

/-- **Disproof of `DarkBreathers.tex:256` (misbracketed `Aₙ`)**: `shootingALiteral` differs
from the true `shootingA`, and substituting `shootingALiteral` into the recursion formula violates
`StaticInterior` even at `(crNb3S6Params, Ω = 1 - B √3, s_prev = 0, s_curr = 1 / 2)` where the
repaired recursion `shootingNext` yields an exact nontrivial solution
(`shootingNext_solves_static_witness`). -/
theorem erratum_shootingA_misbracketed :
    ¬ (∀ (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ),
        shootingALiteral p Ω s_prev s_curr = shootingA p Ω s_prev s_curr) ∧
      ¬ StaticInterior crNb3S6Params (1 - crNb3S6Params.B * √3) 0 (1 / 2)
          (let A := shootingALiteral crNb3S6Params (1 - crNb3S6Params.B * √3) 0 (1 / 2)
           (-A * √((1 - (1 / 2 : ℝ) ^ 2) * (1 + crNb3S6Params.q0 ^ 2)) +
             (1 / 2 : ℝ) * √(1 + (1 - (1 / 2 : ℝ) ^ 2) * crNb3S6Params.q0 ^ 2 - A ^ 2)) /
           (1 + (1 - (1 / 2 : ℝ) ^ 2) * crNb3S6Params.q0 ^ 2)) := by
  set p := crNb3S6Params
  set Ω := 1 - p.B * √3
  have hB : p.B = 3 / 20 := crNb3S6Witness.1
  have hu_pos : 0 < 2 * p.B * √(1 - (1 / 2 : ℝ) ^ 2) := by
    have hsqrt : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos (by linarith [hB] : 0 < 2 * p.B) hsqrt]
  have hsqrt_gt : 1 < √(1 + 2 * p.B * √(1 - (1 / 2 : ℝ) ^ 2)) :=
    Real.lt_sqrt_of_sq_lt (by linarith [(one_pow 2 : (1 : ℝ) ^ 2 = 1)])
  have hneq_A : shootingALiteral p Ω 0 (1 / 2) ≠ shootingA p Ω 0 (1 / 2) := by
    rw [shootingALiteral_def, shootingA_def]
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.sqrt_one]
    intro heq
    have hsub : √(1 + 2 * p.B * √(1 - (1 / 2 : ℝ) ^ 2)) = 1 - 2 * p.B * √(1 - (1 / 2 : ℝ) ^ 2) := by
      linarith
    linarith
  refine ⟨fun hall ↦ hneq_A (hall p Ω 0 (1 / 2)), fun hstat ↦ ?_⟩
  set A_lit := shootingALiteral p Ω 0 (1 / 2)
  set D : ℝ := 1 + (1 - (1 / 2 : ℝ) ^ 2) * p.q0 ^ 2
  set cy : ℝ := √(1 - (1 / 2 : ℝ) ^ 2)
  set R : ℝ := √(D - A_lit ^ 2)
  set s_lit :=
    (-A_lit * √((1 - (1 / 2 : ℝ) ^ 2) * (1 + p.q0 ^ 2)) + (1 / 2 : ℝ) * R) / D
  have hA0 : shootingA p Ω 0 (1 / 2) = 0 := by
    rw [shootingA_def]
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.sqrt_one]
    have hcy : cy = √3 / 2 := by
      dsimp [cy]
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change (1 / 2 : ℝ) * (Ω - 1 + 2 * p.B * cy) = 0
    rw [hcy]
    dsimp [Ω]
    ring
  have hAlit_ne : A_lit ≠ 0 := by
    intro hzero
    exact hneq_A (hzero.trans hA0.symm)
  have hcy_sq : cy ^ 2 = 1 - (1 / 2 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have hcy_lo : (4 / 5 : ℝ) < cy := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcy_le : cy ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hD_ge : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg p.q0]
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
  have hD_id : D = 1 / 4 + cy ^ 2 * p.W ^ 2 := by
    dsimp [D]
    rw [hcy_sq, p.W_sq]
    ring
  have hAlit_abs : |A_lit| ≤ 1 / 2 := by
    have hB_le : 2 * p.B * cy ≤ 1 := by nlinarith [hB]
    have hrad_le : √(1 + 2 * p.B * cy) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    have hrad_ge : 1 ≤ √(1 + 2 * p.B * cy) := hsqrt_gt.le
    have hOm_lo : (7 / 10 : ℝ) < Ω := by
      have h3 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp [Ω]; rw [hB]; linarith
    have hOm_hi : Ω < 1 := by
      have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
      dsimp [Ω]; rw [hB]; linarith
    have h2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hAlit_eq : A_lit = (1 / 2 : ℝ) * (Ω - √(1 + 2 * p.B * cy)) := by
      dsimp [A_lit, cy]
      rw [shootingALiteral_def]
      simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
    rw [hAlit_eq, abs_le]
    constructor <;> linarith
  have hA_lit_sq : A_lit ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hAlit_abs]
  have hR_lo : (4 / 5 : ℝ) < R := Real.lt_sqrt_of_sq_lt (by linarith)
  have hR_sq : R ^ 2 = D - A_lit ^ 2 := Real.sq_sqrt (by linarith)
  have hrad_W : √((1 - (1 / 2 : ℝ) ^ 2) * (1 + p.q0 ^ 2)) = cy * p.W := by
    rw [Real.sqrt_mul (by norm_num), ChiralHelimagnetParams.W_def]
  have hs_eq : s_lit = (-A_lit * (cy * p.W) + R / 2) / D := by
    dsimp [s_lit]; rw [hrad_W]; ring
  have hbranch : 0 ≤ A_lit / 2 + p.W * cy * R := by
    have h1 : -1 / 4 ≤ A_lit / 2 := by linarith [(abs_le.mp hAlit_abs).1]
    have hprod1 : (4 / 5 : ℝ) < p.W * cy := by nlinarith [p.one_le_W, hcy_lo]
    have hprod2 : (16 / 25 : ℝ) < p.W * cy * R := by nlinarith [hprod1, hR_lo]
    linarith
  have hkey : D ^ 2 - (-A_lit * (cy * p.W) + R / 2) ^ 2 = (A_lit / 2 + p.W * cy * R) ^ 2 := by
    calc
      D ^ 2 - (-A_lit * (cy * p.W) + R / 2) ^ 2
        = D ^ 2 - (A_lit ^ 2 * (cy ^ 2 * p.W ^ 2) - A_lit * cy * p.W * R +
            (1 / 4 : ℝ) * R ^ 2) := by ring
      _ = D ^ 2 - (A_lit ^ 2 * (cy ^ 2 * p.W ^ 2) - A_lit * cy * p.W * R +
            (1 / 4 : ℝ) * (D - A_lit ^ 2)) := by rw [hR_sq]
      _ = D * (D - 1 / 4) + A_lit ^ 2 * (1 / 4 - cy ^ 2 * p.W ^ 2) +
            A_lit * p.W * cy * R := by ring
      _ = (1 / 4 + cy ^ 2 * p.W ^ 2) * (cy ^ 2 * p.W ^ 2) +
            A_lit ^ 2 * (1 / 4 - cy ^ 2 * p.W ^ 2) + A_lit * p.W * cy * R := by
          rw [hD_id]; ring
      _ = A_lit ^ 2 / 4 + A_lit * p.W * cy * R +
            p.W ^ 2 * cy ^ 2 * (1 / 4 + cy ^ 2 * p.W ^ 2 - A_lit ^ 2) := by ring
      _ = A_lit ^ 2 / 4 + A_lit * p.W * cy * R + p.W ^ 2 * cy ^ 2 * R ^ 2 := by
          rw [← hD_id, hR_sq]
      _ = (A_lit / 2 + p.W * cy * R) ^ 2 := by ring
  have h1_sub : 1 - s_lit ^ 2 = ((A_lit / 2 + p.W * cy * R) / D) ^ 2 := by
    calc
      1 - s_lit ^ 2
        = (D ^ 2 - (-A_lit * (cy * p.W) + R / 2) ^ 2) / D ^ 2 := by
          rw [hs_eq, div_pow, sub_div, div_self (pow_ne_zero 2 hD_pos.ne')]
      _ = (A_lit / 2 + p.W * cy * R) ^ 2 / D ^ 2 := by rw [hkey]
      _ = ((A_lit / 2 + p.W * cy * R) / D) ^ 2 := (div_pow _ _ 2).symm
  have hsqrt_s : √(1 - s_lit ^ 2) = (A_lit / 2 + p.W * cy * R) / D := by
    rw [h1_sub]
    exact Real.sqrt_sq (div_nonneg hbranch hD_pos.le)
  have hstat_eq :
      (1 / 2 : ℝ) * √(1 - s_lit ^ 2) - cy * s_lit * p.W = shootingA p Ω 0 (1 / 2) := by
    change StaticInterior p Ω 0 (1 / 2) s_lit at hstat
    rw [staticInterior_def, genEq1Residual_def] at hstat
    rw [shootingA_def]
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.sqrt_one] at hstat ⊢
    rw [show √(1 - (1 / 2 : ℝ) ^ 2) = cy from rfl] at hstat ⊢
    linarith
  have hAlit_out : (1 / 2 : ℝ) * √(1 - s_lit ^ 2) - cy * s_lit * p.W = A_lit := by
    rw [hsqrt_s, hs_eq]
    have hD_sub : 1 / 4 + cy ^ 2 * p.W ^ 2 = D := hD_id.symm
    have hdiv :
        (1 / 2 : ℝ) * ((A_lit / 2 + p.W * cy * R) / D) -
            cy * ((-A_lit * (cy * p.W) + R / 2) / D) * p.W =
          A_lit * (1 / 4 + cy ^ 2 * p.W ^ 2) / D := by
      ring
    rw [hdiv, hD_sub, mul_div_cancel_right₀ _ hD_pos.ne']
  rw [hAlit_out, hA0] at hstat_eq
  exact hAlit_ne hstat_eq

/-- **Disproof of `DarkBreathers.tex:251` (missing `sₙ` factor)**: omitting `sₙ` before
`√(1 + (1 - sₙ²) q₀² - Aₙ²)` fails `StaticInterior` at `p = crNb3S6Params`, `Ω = -7 / 25`,
`s_prev = 0`, `s_curr = 0`, for BOTH `shootingNextLiteral` and `shootingNextFixedALiteral`
(whereas `shootingNext` satisfies `StaticInterior` with value `0`, via `shootingNext_at_zero`). -/
theorem erratum_shooting_recursion_missing_factor :
    ¬ (∀ (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ),
        |s_prev| ≤ 1 → |s_curr| ≤ 1 →
        shootingALiteral p Ω s_prev s_curr ^ 2 ≤ 1 + (1 - s_curr ^ 2) * p.q0 ^ 2 →
        StaticInterior p Ω s_prev s_curr (shootingNextLiteral p Ω s_prev s_curr)) ∧
      ¬ (∀ (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ),
        |s_prev| ≤ 1 → |s_curr| ≤ 1 →
        shootingA p Ω s_prev s_curr ^ 2 ≤ 1 + (1 - s_curr ^ 2) * p.q0 ^ 2 →
        StaticInterior p Ω s_prev s_curr (shootingNextFixedALiteral p Ω s_prev s_curr)) ∧
      StaticInterior crNb3S6Params (-7 / 25) 0 0 (shootingNext crNb3S6Params (-7 / 25) 0 0) := by
  have hzero := (shootingNext_at_zero crNb3S6Params (-7 / 25) 0 (by norm_num)).2.2
  have hA_lit0 : shootingALiteral crNb3S6Params (-7 / 25) 0 0 = 0 := by
    simp [shootingALiteral_def]
  have hA0 : shootingA crNb3S6Params (-7 / 25) 0 0 = 0 := by
    simp [shootingA_def]
  have hW_ne : crNb3S6Params.W ≠ 0 := crNb3S6Params.W_pos.ne'
  have hval_lit : shootingNextLiteral crNb3S6Params (-7 / 25) 0 0 = (crNb3S6Params.W)⁻¹ := by
    rw [shootingNextLiteral_def, hA_lit0]
    simp only [zero_mul, neg_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, one_mul]
    rw [← crNb3S6Params.W_sq, Real.sqrt_sq crNb3S6Params.W_pos.le,
      sq, div_mul_cancel_left₀ hW_ne]
  have hval_fixed :
      shootingNextFixedALiteral crNb3S6Params (-7 / 25) 0 0 = (crNb3S6Params.W)⁻¹ := by
    rw [shootingNextFixedALiteral_def, hA0]
    simp only [zero_mul, neg_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, one_mul]
    rw [← crNb3S6Params.W_sq, Real.sqrt_sq crNb3S6Params.W_pos.le,
      sq, div_mul_cancel_left₀ hW_ne]
  have hnot_inv : ¬ StaticInterior crNb3S6Params (-7 / 25) 0 0 (crNb3S6Params.W)⁻¹ := by
    rw [staticInterior_def, genEq1Residual_def]
    simp only [mul_zero, zero_mul, sub_self, sub_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_one, one_mul]
    rw [inv_mul_cancel₀ hW_ne]
    norm_num
  refine ⟨fun h ↦ hnot_inv ?_, fun h ↦ hnot_inv ?_, hzero⟩
  · have := h crNb3S6Params (-7 / 25) 0 0 (by norm_num) (by norm_num)
      (by rw [hA_lit0, zero_pow two_ne_zero]; positivity)
    rwa [hval_lit] at this
  · have := h crNb3S6Params (-7 / 25) 0 0 (by norm_num) (by norm_num)
      (by rw [hA0, zero_pow two_ne_zero]; positivity)
    rwa [hval_fixed] at this

/-! ### 4. Bottom-Dark Boundary Inequality Direction (`DarkBreathers.tex:307`) -/

/-- **Disproof of `DarkBreathers.tex:307`**: in the bottom-dark easy-plane regime (`0 < B`,
`Ω(0) < Ω < 1 - B - W`), a nonzero solution `sL ∈ [-1, 1]` of `BoundaryCond p Ω sL sL` satisfies
`(B + W - 1) / (2 B + W - 1) < √(1 - sL²)`, NOT `<`, as witnessed explicitly in `CrNb₃S₆` at
`Ω = -7 / 25` (`botDark_boundary_crNb3S6`). -/
theorem erratum_botDark_boundary_inequality_direction :
    ¬ (∀ (p : ChiralHelimagnetParams) (Ω sL : ℝ),
      0 < p.B → p.omegaBot < Ω → Ω < 1 - p.B - p.W →
      |sL| ≤ 1 → sL ≠ 0 → BoundaryCond p Ω sL sL →
      √(1 - sL ^ 2) < (p.B + p.W - 1) / (2 * p.B + p.W - 1)) := by
  intro h
  obtain ⟨sL, hs_pos, hs_lt, hbc, hgt, _⟩ := botDark_boundary_crNb3S6
  have hw := crNb3S6Witness
  have hB : 0 < crNb3S6Params.B := by rw [hw.1]; norm_num
  have hlt := h crNb3S6Params (-7 / 25) sL hB hw.2.2.2.2.1 hw.2.2.2.2.2
    (abs_le.mpr ⟨by linarith, hs_lt.le⟩) hs_pos.ne' hbc
  linarith

/-! ### 5. Elliptic Identity `dn(K, κ)` (`DarkBreathers.tex:347`) -/

/-- **Disproof of `DarkBreathers.tex:347` (identity `dn(K, κ) = 1 - κ²`)**: for `κ = 1 / 2`,
`jacobiDn (1 / 2) (legendreK (1 / 2)) = √(3 / 4) ≠ 3 / 4 = 1 - (1 / 2)²`. -/
theorem erratum_dn_K_formula :
    ¬ (∀ κ : ℝ, κ ^ 2 < 1 → jacobiDn κ (legendreK κ) = 1 - κ ^ 2) := by
  intro h
  have hdn := h (1 / 2) (by norm_num)
  rw [jacobiDn_legendreK (by norm_num : (1 / 2 : ℝ) ^ 2 < 1)] at hdn
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hdn
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Disproof of `DarkBreathers.tex:347` (`brightLatticeTwo` extrema ratio)**: for any
`α > 0`, `β > 0`, `-(α² / (2 β)) < c < 0`, the ratio `ψ_min / ψ_max = dn(K, κ₂) = √(1 - κ₂²)`
strictly exceeds `1 - κ₂²` since `0 < κ₂² < 1`. -/
theorem erratum_brightTwo_min_div_max_formula :
    ¬ (∀ (α β c z0 : ℝ), 0 < α → 0 < β → -(α ^ 2 / (2 * β)) < c → c < 0 →
      let ψmin := brightLatticeTwo α β c z0 z0
      let ψmax := brightLatticeTwo α β c z0 (z0 + brightTwoPeriod α β c / 2)
      ψmin / ψmax = 1 - brightTwoModulus α β c ^ 2) := by
  intro h
  have hlo : -(2 ^ 2 / (2 * (1 : ℝ))) < (-1 : ℝ) := by norm_num
  have hhi : (-1 : ℝ) < 0 := by norm_num
  have heq :
      brightLatticeTwo (2 : ℝ) 1 (-1) 0 0 /
          brightLatticeTwo (2 : ℝ) 1 (-1) 0 (0 + brightTwoPeriod (2 : ℝ) 1 (-1) / 2) =
        1 - brightTwoModulus (2 : ℝ) 1 (-1) ^ 2 :=
    h 2 1 (-1) 0 (by norm_num) one_pos hlo hhi
  have hrat := (brightLatticeTwo_min_div_max (by norm_num : (0 : ℝ) < 2) one_pos hlo hhi 0).2
  have hk := brightTwoModulus_sq_bounds (by norm_num : (0 : ℝ) < 2) one_pos hlo hhi
  rw [hrat] at heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt (by linarith [hk.2])] at hsq
  nlinarith [hk.1, hk.2]

/-! ### 6. Edge First-Integral Constant Coefficient (`DarkBreathers.tex:342`) -/

/-- Exact discrepancy between `((1 + W) / W)²` in `edgeFirstIntegral_coeff` and the printed term
`2 (1 + W) / W` (`DarkBreathers.tex:342`): `((1 + W) / W)² - 2 (1 + W) / W = -(q₀² / W²)`. -/
theorem edgeFirstIntegral_const_coeff_diff (p : ChiralHelimagnetParams) :
    ((1 + p.W) / p.W) ^ 2 - 2 * ((1 + p.W) / p.W) = -(p.q0 ^ 2 / p.W ^ 2) := by
  have hW : p.W ≠ 0 := p.W_pos.ne'
  have hW2 : p.W ^ 2 - 1 = p.q0 ^ 2 := by linarith [p.W_sq]
  calc
    ((1 + p.W) / p.W) ^ 2 - 2 * ((1 + p.W) / p.W)
      = (1 - p.W ^ 2) / p.W ^ 2 := by field_simp [hW]; ring
    _ = -(p.q0 ^ 2 / p.W ^ 2) := by rw [← hW2]; ring

/-- True small-amplitude `ψ²` leading coefficient along `edgeDerivativeApprox`: as `ψ → 0`
(`ψ ≠ 0`), `(edgeDerivativeApprox p Ω ψ ^ 2 - α ψ² + (β / 2) ψ⁴) / ψ²` converges to
`α² + α (2 + W) / W + ((1 + W) / W)²`. -/
theorem tendsto_edgeFirstIntegral_div_sq (p : ChiralHelimagnetParams) (Ω : ℝ) :
    let α := (p.topCoeffsOfFreq Ω).1
    let β := (p.topCoeffsOfFreq Ω).2
    Tendsto
      (fun ψ : ℝ ↦
        (edgeDerivativeApprox p Ω ψ ^ 2 - α * ψ ^ 2 + (β / 2) * ψ ^ 4) / ψ ^ 2)
      (𝓝[≠] 0)
      (𝓝 (α ^ 2 + α * (2 + p.W) / p.W + ((1 + p.W) / p.W) ^ 2)) := by
  intro α β
  let c0 : ℝ := α ^ 2 + α * (2 + p.W) / p.W + ((1 + p.W) / p.W) ^ 2
  let c2 : ℝ :=
    2 * ((1 + p.W - Ω - 2 * p.B) / p.W) * ((2 * p.B - 1 - p.W) / (2 * p.W)) + β / 2
  let c4 : ℝ := ((2 * p.B - 1 - p.W) / (2 * p.W)) ^ 2
  have hcont : Continuous (fun ψ : ℝ ↦ c0 + c2 * ψ ^ 2 + c4 * ψ ^ 4) := by fun_prop
  have ht0 : Tendsto (fun ψ : ℝ ↦ c0 + c2 * ψ ^ 2 + c4 * ψ ^ 4) (𝓝[≠] 0) (𝓝 c0) := by
    have h0 : c0 + c2 * (0 : ℝ) ^ 2 + c4 * (0 : ℝ) ^ 4 = c0 := by ring
    simpa [h0] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine ht0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ψ hψ
  have hpoly := edgeFirstIntegral_coeff p Ω ψ
  change edgeDerivativeApprox p Ω ψ ^ 2 - α * ψ ^ 2 + (β / 2) * ψ ^ 4 =
      c0 * ψ ^ 2 + c2 * ψ ^ 4 + c4 * ψ ^ 6 at hpoly
  have hψ2 : ψ ^ 2 ≠ 0 := pow_ne_zero 2 hψ
  calc
    c0 + c2 * ψ ^ 2 + c4 * ψ ^ 4
      = (c0 * ψ ^ 2 + c2 * ψ ^ 4 + c4 * ψ ^ 6) / ψ ^ 2 := by rw [eq_div_iff hψ2]; ring
    _ = (edgeDerivativeApprox p Ω ψ ^ 2 - α * ψ ^ 2 + (β / 2) * ψ ^ 4) / ψ ^ 2 := by
        rw [hpoly]

/-- **Disproof of `DarkBreathers.tex:342` (exact constant coefficient)**: `((1 + W) / W)²` does
NOT equal the printed coefficient `2 (1 + W) / W` in general, as witnessed by `crNb3S6Params`
(`q₀ = 4 / 25 ≠ 0`). -/
theorem erratum_edgeFirstIntegral_const_coeff :
    ¬ (∀ p : ChiralHelimagnetParams, ((1 + p.W) / p.W) ^ 2 = 2 * ((1 + p.W) / p.W)) := by
  intro h
  have hq := (edgeFirstIntegral_const_coeff_eq_iff crNb3S6Params).mp (h crNb3S6Params)
  rw [crNb3S6Witness.2.1] at hq
  norm_num at hq

/-- **Disproof of `DarkBreathers.tex:342` (asymptotic `ψ²` coefficient)**: even in the `o(ψ²)`
limit `ψ → 0`, substituting `edgeDerivativeApprox` into `\label{FirstInt}`
does NOT yield `α² + α (2 + W) / W + 2 (1 + W) / W` for general `ChiralHelimagnetParams`, as
witnessed by `crNb3S6Params`. -/
theorem erratum_edgeFirstIntegral_asymptotic_coeff :
    ¬ (∀ (p : ChiralHelimagnetParams) (Ω : ℝ),
      let α := (p.topCoeffsOfFreq Ω).1
      let β := (p.topCoeffsOfFreq Ω).2
      Tendsto
        (fun ψ : ℝ ↦
          (edgeDerivativeApprox p Ω ψ ^ 2 - α * ψ ^ 2 + (β / 2) * ψ ^ 4) / ψ ^ 2)
        (𝓝[≠] 0)
        (𝓝 (α ^ 2 + α * (2 + p.W) / p.W + 2 * ((1 + p.W) / p.W)))) := by
  intro h
  have h1 := tendsto_edgeFirstIntegral_div_sq crNb3S6Params 0
  have h2 := h crNb3S6Params 0
  have heq := tendsto_nhds_unique h1 h2
  have hsub : ((1 + crNb3S6Params.W) / crNb3S6Params.W) ^ 2 =
      2 * ((1 + crNb3S6Params.W) / crNb3S6Params.W) := by linarith
  have hq := (edgeFirstIntegral_const_coeff_eq_iff crNb3S6Params).mp hsub
  rw [crNb3S6Witness.2.1] at hq
  norm_num at hq

end Papers.arxiv_2112_04341
