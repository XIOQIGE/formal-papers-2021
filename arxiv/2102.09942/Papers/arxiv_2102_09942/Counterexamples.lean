module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09942.ExampleDiaz
public import Papers.arxiv_2102_09942.LatticeReduction
public import Papers.arxiv_2102_09942.RelativeNorm

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Counterexamples and Intended-Domain Non-Vacuity Witness

This module formalizes the two Section 3.3 counterexamples
(`counterexample_lattice_bottom_left_entry`, `counterexample_thm3_constC8_vs_constC9`) and the
joint intended-domain non-vacuity witness (`exists_intended_domain_thm3_witness`) on
$M = \mathbb{Q}(i\sqrt{2})$ for István Gaál, *Calculating "small" solutions of inhomogeneous
relative Thue inequalities* (`arXiv:2102.09942v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_09942`:

- `inhomThueLatticeMatrixPaper`: the approximation lattice matrix as printed in Subsection 3.3 of
  `arXiv:2102.09942v1` (with $H$ in the bottom-left entry instead of $H\,\mathrm{Im}(\omega_0)$).
- `counterexample_lattice_bottom_left_entry`: counterexample over $M = \mathbb{Q}$ ($m = 1, n = 4$)
  satisfying every standing and local hypothesis of Theorem 3 while violating eq. `\ref{rrr}` under
  both $c_{8i}$ and $c_{9i}$ when `inhomThueLatticeMatrixPaper` is used.
- `counterexample_thm3_constC8_vs_constC9`: counterexample over $M = \mathbb{Q}(i\sqrt{2})$ ($m = 2,
  n = 4$) using the repaired lattice `inhomThueLatticeMatrix` and satisfying every hypothesis of
  Theorem 3 while showing that substituting $c_{8i}^{\mathrm{corr}}$ (or $c_{8i}^{\mathrm{paper}}$)
  in place of $c_{9i}^{\mathrm{corr}}$ in the numerator of eq. `\ref{rrr}` fails.
- `exists_intended_domain_thm3_witness`: simultaneous intended-domain witness on
  $M = \mathbb{Q}(i\sqrt{2})$ ($m = 2$, $n = 6$, $k = 0$) with non-rational algebraic integers
  $X_0 = Y_0 = 20 + 20i\sqrt{2}$ and nonzero complex shift inhabiting every hypothesis of
  `coordBound_le_of_lll_first_norm_ge` together with a certified `LLLReductionStep` shrinking
  $A_0 = 10^6$ strictly down to $A_{\mathrm{next}} = 2000$.

## Source correspondence

- Subsection 3.3 (``, line 615), bottom-left matrix entry discrepancy:
  `inhomThueLatticeMatrixPaper`, `counterexample_lattice_bottom_left_entry`.
- Subsection 3.3, Theorem 3 (``, eq. `\ref{rrr}`, line 642), numerator constant $c_{8i}$
  vs. $c_{9i}$: `counterexample_thm3_constC8_vs_constC9`.
- Subsection 3.3 & 3.4 (``, ``), joint intended-domain non-vacuity check on
  $M = \mathbb{Q}(i\sqrt{2})$: `exists_intended_domain_thm3_witness`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2102_09942/LatticeReduction.lean`.
-/

public section

open Matrix Module NumberField
open scoped NumberField

namespace Papers.arxiv_2102_09942

/-! ### 1. Printed Lattice Matrix and Bottom-Left Entry Counterexample -/

private lemma constC3_zero_le_of_lam_eq_zero {n : ℕ} (α lam : Fin (n + 1) → ℂ) {j : Fin (n + 1)}
    (hlamj : lam j = 0) {B : ℝ} (hα0 : 0 < ‖α 0‖) (hlam0 : ‖lam 0‖ ≤ B)
    (hmul : ‖α j‖ * ‖lam 0‖ ≤ B * ‖α 0‖) : constC3 α lam 0 j ≤ B := by
  rw [constC3_def, hlamj]
  refine max_le ?_ ?_
  · rw [zero_sub, norm_neg]; exact hlam0
  · rw [mul_zero, zero_sub, norm_neg, norm_mul, div_le_iff₀ hα0]; exact hmul

section BottomLeftCounterexample

/-- Uncorrected approximation lattice generator matrix placing $H$ in the bottom-left entry
$(2m + 2, 0)$ instead of $H\,\mathrm{Im}(\omega_0)$. -/
def inhomThueLatticeMatrixPaper {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ) :
    Matrix (Fin (2 * m + 3)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 2 * m + 2 ∧ c.1 = 0 then H
    else inhomThueLatticeMatrix ω_c α_i lam_i H r c

/-- Definitional unfolding of `inhomThueLatticeMatrixPaper`. -/
theorem inhomThueLatticeMatrixPaper_def {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ) :
    inhomThueLatticeMatrixPaper ω_c α_i lam_i H = Matrix.of fun r c ↦
      if r.1 = 2 * m + 2 ∧ c.1 = 0 then H
      else inhomThueLatticeMatrix ω_c α_i lam_i H r c := by rfl

/-- Entrywise evaluation of `inhomThueLatticeMatrixPaper`. -/
@[simp, grind =]
theorem inhomThueLatticeMatrixPaper_apply {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ)
    (r : Fin (2 * m + 3)) (c : Fin (2 * m + 1)) :
    inhomThueLatticeMatrixPaper ω_c α_i lam_i H r c =
      if r.1 = 2 * m + 2 ∧ c.1 = 0 then H
      else inhomThueLatticeMatrix ω_c α_i lam_i H r c := by rfl

private noncomputable def ratBasis : Module.Basis (Fin 1) ℤ (𝓞 ℚ) :=
  Module.Basis.map (Module.Basis.singleton (Fin 1) ℤ)
    Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.symm

private lemma ratBasis_zero : ratBasis 0 = 1 := by
  rw [ratBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  apply NumberField.RingOfIntegers.ext
  simp

private lemma rat_constC7_eq_one (e : Fin 1 ≃ (ℚ →+* ℂ)) : constC7 ratBasis e = 1 := by
  have hS : basisConjMatrix ratBasis e = 1 := by
    ext j k
    rw [Fin.eq_zero j, Fin.eq_zero k, basisConjMatrix_apply, ratBasis_zero]
    simp
  rw [constC7_def, hS, inv_one, rowSumNorm_def]
  simp

private lemma colZero_ne_zero_of_gl {d : ℕ} (U : GL (Fin (d + 1)) ℤ) :
    (fun r : Fin (d + 1) ↦ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r 0) ≠ 0 := by
  intro hz0
  let z : Fin (d + 1) → ℤ := fun r ↦ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r 0
  have hcol : (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ Pi.single 0 (1 : ℤ) = z := by
    ext r; simp [z, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hid : ((U⁻¹ : GL (Fin (d + 1)) ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z =
      Pi.single 0 (1 : ℤ) := by
    rw [← hcol, Matrix.mulVec_mulVec, U.inv_mul, Matrix.one_mulVec]
  rw [show z = 0 from hz0, Matrix.mulVec_zero] at hid
  simpa using congrFun hid 0

private lemma sq_eq_two_sq_zero {a b : ℕ} (h : a ^ 2 = 2 * b ^ 2) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha
      have hb : b = 0 := by
        have h0 : 2 * b ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h2 | hb0
        · norm_num at h2
        · exact eq_zero_of_pow_eq_zero hb0
      exact ⟨rfl, hb⟩
    · have h2_dvd_a : 2 ∣ a :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b ^ 2, h⟩
      obtain ⟨a', rfl⟩ := h2_dvd_a
      have h2_dvd_b : 2 ∣ b := by
        have hb2 : b ^ 2 = 2 * a' ^ 2 := by linarith
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨a' ^ 2, hb2⟩
      obtain ⟨b', rfl⟩ := h2_dvd_b
      obtain ⟨ha', hb'⟩ := ih a' (by omega) (by linarith)
      omega

private lemma abs_int_add_sqrt_two_ge {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) {M : ℝ}
    (hM : |(u : ℝ)| + |(v : ℝ)| * Real.sqrt 2 ≤ M) (hM_pos : 0 < M) :
    1 / M ≤ |(u : ℝ) + (v : ℝ) * Real.sqrt 2| := by
  have hZ : u ^ 2 - 2 * v ^ 2 ≠ 0 := by
    intro h0
    have hnat : u.natAbs ^ 2 = 2 * v.natAbs ^ 2 := by
      zify; simpa only [sq_abs] using sub_eq_zero.mp h0
    obtain ⟨hu0, hv0⟩ := sq_eq_two_sq_zero hnat
    rcases h with hu | hv
    · exact hu (Int.natAbs_eq_zero.mp hu0)
    · exact hv (Int.natAbs_eq_zero.mp hv0)
  have h1_int : (1 : ℝ) ≤ |(u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2| := by
    exact_mod_cast Int.one_le_abs hZ
  have hconj : |(u : ℝ) - (v : ℝ) * Real.sqrt 2| ≤ M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact hM
  have hprod : |(u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2| =
      |(u : ℝ) + (v : ℝ) * Real.sqrt 2| * |(u : ℝ) - (v : ℝ) * Real.sqrt 2| := by
    rw [← abs_mul]
    congr 1
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2
        = (u : ℝ) ^ 2 - (Real.sqrt 2 ^ 2) * (v : ℝ) ^ 2 := by rw [hs2]
      _ = ((u : ℝ) + (v : ℝ) * Real.sqrt 2) * ((u : ℝ) - (v : ℝ) * Real.sqrt 2) := by ring
  have hmul : (1 : ℝ) ≤ |(u : ℝ) + (v : ℝ) * Real.sqrt 2| * M := by
    calc (1 : ℝ) ≤ |(u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2| := h1_int
      _ = |(u : ℝ) + (v : ℝ) * Real.sqrt 2| * |(u : ℝ) - (v : ℝ) * Real.sqrt 2| := hprod
      _ ≤ |(u : ℝ) + (v : ℝ) * Real.sqrt 2| * M :=
          mul_le_mul_of_nonneg_left hconj (abs_nonneg _)
  exact (div_le_iff₀ hM_pos).mpr (by simpa [one_div] using hmul)

private lemma rat_paper_col0_sq_ge_pell (z : Fin 3 → ℤ) (hz : z ≠ 0) :
    (12 : ℝ) * (99 : ℝ) ^ 2 ≤
      (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 +
      (3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
        (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))) ^ 2 +
      (3e7 * (z 0 : ℝ)) ^ 2 := by
  by_cases htop : (12 : ℝ) * (99 : ℝ) ^ 2 ≤ (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2
  · linarith [sq_nonneg (3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
      (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))), sq_nonneg (3e7 * (z 0 : ℝ))]
  · push Not at htop
    by_cases hz0 : z 0 ≠ 0
    · have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have hsq0 : (3e7 : ℝ) ^ 2 ≤ (3e7 * (z 0 : ℝ)) ^ 2 := by
        have habs : (3e7 : ℝ) ≤ |3e7 * (z 0 : ℝ)| := by
          rw [abs_mul, show |(3e7 : ℝ)| = 3e7 by norm_num]; linarith
        calc (3e7 : ℝ) ^ 2 ≤ |3e7 * (z 0 : ℝ)| ^ 2 := pow_le_pow_left₀ (by norm_num) habs 2
          _ = (3e7 * (z 0 : ℝ)) ^ 2 := sq_abs _
      linarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ), sq_nonneg (z 2 : ℝ),
        sq_nonneg (3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
          (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))),
        show (12 : ℝ) * (99 : ℝ) ^ 2 ≤ (3e7 : ℝ) ^ 2 by norm_num]
    · push Not at hz0
      have hz1_abs : |(z 1 : ℝ)| < 350 := by
        have h1 : (z 1 : ℝ) ^ 2 < 350 ^ 2 := by
          linarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 2 : ℝ),
            show (12 : ℝ) * (99 : ℝ) ^ 2 < 350 ^ 2 by norm_num]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h1 (by norm_num))
      have hz2_abs : |(z 2 : ℝ)| < 350 := by
        have h2 : (z 2 : ℝ) ^ 2 < 350 ^ 2 := by
          linarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ),
            show (12 : ℝ) * (99 : ℝ) ^ 2 < 350 ^ 2 by norm_num]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h2 (by norm_num))
      let u : ℤ := -99 * z 2
      let v : ℤ := z 1 + 70 * z 2
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra! huv0
        rcases huv0 with ⟨hu0, hv0⟩
        apply hz; ext r; simp only [Pi.zero_apply]; fin_cases r
        · exact hz0
        · change z 1 = 0; dsimp [u, v] at hu0 hv0; omega
        · change z 2 = 0; dsimp [u] at hu0; omega
      have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hM : |(u : ℝ)| + |(v : ℝ)| * Real.sqrt 2 ≤ 85000 := by
        have hu_le : |(u : ℝ)| ≤ 99 * 350 := by
          have hc : (u : ℝ) = -99 * (z 2 : ℝ) := by dsimp [u]; push_cast; ring
          rw [hc, abs_mul, show |(-99 : ℝ)| = 99 by norm_num]; linarith
        have hv_le : |(v : ℝ)| ≤ 350 + 70 * 350 := by
          have hc : (v : ℝ) = (z 1 : ℝ) + 70 * (z 2 : ℝ) := by dsimp [v]; push_cast; ring
          rw [hc]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, show |(70 : ℝ)| = 70 by norm_num]; linarith
        nlinarith [abs_nonneg (v : ℝ), Real.sqrt_nonneg 2]
      have hlb := abs_int_add_sqrt_two_ge huv_ne hM (by norm_num)
      have hlin_eq : (z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) + (70 * Real.sqrt 2 - 99) * (z 2 : ℝ) =
          (u : ℝ) + (v : ℝ) * Real.sqrt 2 := by
        rw [hz0]; dsimp [u, v]; push_cast; ring
      have habs : (3e7 / 85000 : ℝ) ≤
          |3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
            (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))| := by
        rw [hlin_eq, abs_mul, show |(3e7 : ℝ)| = 3e7 by norm_num]
        linarith
      have hsq : (3e7 / 85000 : ℝ) ^ 2 ≤
          (3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
            (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))) ^ 2 := by
        calc (3e7 / 85000 : ℝ) ^ 2
            ≤ |3e7 * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
                (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))| ^ 2 :=
              pow_le_pow_left₀ (by norm_num) habs 2
          _ = _ := sq_abs _
      linarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ), sq_nonneg (z 2 : ℝ),
        sq_nonneg (3e7 * (z 0 : ℝ)),
        show (12 : ℝ) * (99 : ℝ) ^ 2 ≤ (3e7 / 85000 : ℝ) ^ 2 by norm_num]

/-- **Counterexample to placing $H$ instead of $H\,\mathrm{Im}(\omega_0)$ in the bottom-left
lattice entry.**
Over $M = \mathbb{Q}$ ($m = 1$, $\omega_0 = 1$, $c_7 = 1$), $n = 4$, $k = 0$, $x = (99)$,
$y = (70)$ ($A = A_0 = 99$), $\alpha = (\sqrt{2}, -1, 2, -2)$, $\lambda = (70\sqrt{2} - 99, 0, 0,
0)$, $c_\lambda = 1$, $c_0 = 10^{-10}$, $\varepsilon_0 = 1 / 2$, and $H = 3 \cdot 10^7$: every
hypothesis of the LLL bound reduction holds and `inhomThueLatticeMatrixPaper` admits a
$(3/4)$-Lovász-reduced basis whose first vector satisfies $\|b_0\| \ge \sqrt{12}\,A_0$, yet the
bound $A \le (2 C H / (\sqrt{3}\,A_0))^{1 / (n - k - 1)}$ fails for both $C = c_{8,0}$
(`constC8Paper` / `constC8Corr`) and $C = c_{9,0}$ (`constC9Paper` / `constC9Corr`). -/
theorem counterexample_lattice_bottom_left_entry :
    ∃ (ω : Module.Basis (Fin 1) ℤ (𝓞 ℚ)) (e : Fin 1 ≃ (ℚ →+* ℂ))
      (α lam : Fin 4 → ℂ) (x y : Fin 1 → ℤ) (σ : ℚ →+* ℂ)
      (c0 c_lam k eps_i A0 H : ℝ) (i : Fin 4) (U : GL (Fin 3) ℤ),
      ω 0 = 1 ∧
      Function.Injective α ∧ (∀ j, α j ≠ 0) ∧ (∀ j, ‖lam j‖ ≤ c_lam) ∧
      embedMax σ ((coordElem ω x : 𝓞 ℚ) : ℚ) ((coordElem ω y : 𝓞 ℚ) : ℚ) =
        houseMax ((coordElem ω x : 𝓞 ℚ) : ℚ) ((coordElem ω y : 𝓞 ℚ) : ℚ) ∧
      k + 1 < (4 : ℝ) ∧ 0 < c0 ∧ 0 < eps_i ∧ eps_i < 1 ∧ 0 < H ∧
      ‖∏ j : Fin 4,
          linearFactor α lam (σ ((coordElem ω x : 𝓞 ℚ) : ℚ))
            (σ ((coordElem ω y : 𝓞 ℚ) : ℚ)) j‖ ≤
        c0 * (houseMax ((coordElem ω x : 𝓞 ℚ) : ℚ) ((coordElem ω y : 𝓞 ℚ) : ℚ)) ^ k ∧
      (∀ j : Fin 4,
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 ℚ) : ℚ))
            (σ ((coordElem ω y : 𝓞 ℚ) : ℚ)) i‖ ≤
          ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 ℚ) : ℚ))
            (σ ((coordElem ω y : 𝓞 ℚ) : ℚ)) j‖) ∧
      max (constC8Paper ω e α lam c0 k eps_i i) (2 * c_lam) ≤ coordBound x y ∧
      max (constC8Corr ω e α lam c0 k eps_i i) (2 * c_lam) ≤ coordBound x y ∧
      coordBound x y ≤ A0 ∧
      ZLattice.IsLovaszReduced (3 / 4)
        (realColVec (inhomThueLatticeMatrixPaper (fun j ↦ σ (ω j : ℚ)) (α i) (lam i) H *
          (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast)) ∧
      Real.sqrt (((2 * 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 1)) * A0 ≤
        ‖realColVec (inhomThueLatticeMatrixPaper (fun j ↦ σ (ω j : ℚ)) (α i) (lam i) H *
          (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) 0‖ ∧
      ¬ (coordBound x y ≤
          (2 * constC8Paper ω e α lam c0 k eps_i i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) ∧
      ¬ (coordBound x y ≤
          (2 * constC8Corr ω e α lam c0 k eps_i i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) ∧
      ¬ (coordBound x y ≤
          (2 * constC9Paper ω e α c0 k i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) ∧
      ¬ (coordBound x y ≤
          (2 * constC9Corr ω e α c0 k i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) := by
  let σ : ℚ →+* ℂ := Rat.castHom ℂ
  have hcard : Fintype.card (ℚ →+* ℂ) = 1 := by
    rw [NumberField.Embeddings.card ℚ ℂ, Module.finrank_self]
  let e0 : Fin 1 ≃ (ℚ →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin 4 → ℂ := ![(Real.sqrt 2 : ℂ), -1, 2, -2]
  let lam0_r : ℝ := 70 * Real.sqrt 2 - 99
  let lam : Fin 4 → ℂ := ![(lam0_r : ℂ), 0, 0, 0]
  let x : Fin 1 → ℤ := ![99]
  let y : Fin 1 → ℤ := ![70]
  let c0 : ℝ := (10 : ℝ)⁻¹ ^ (10 : ℕ)
  let c_lam : ℝ := 1
  let k : ℝ := 0
  let eps_i : ℝ := 1 / 2
  let A0 : ℝ := 99
  let H : ℝ := 3e7
  let B := inhomThueLatticeMatrixPaper (fun j ↦ σ (ratBasis j : ℚ)) (α 0) (lam 0) H
  have hli_B : LinearIndependent ℝ (realColVec B) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v ⟨j.1, by omega⟩) ha
    change _ = (0 : ℝ) at hj
    have hsum : (∑ c : Fin 3, (a c • realColVec B c) ⟨j.1, by omega⟩) = a j := by
      have hcoord : (∑ c : Fin 3, (a c • realColVec B c) ⟨j.1, by omega⟩) =
          ∑ c : Fin 3, a c * B ⟨j.1, by omega⟩ c := by simp [realColVec_apply]
      rw [hcoord, Finset.sum_eq_single j]
      · have hne4 : j.1 ≠ 4 := by omega
        simp [B, hne4, j.2]
      · intro c _ hcj
        have hne4 : j.1 ≠ 4 := by omega
        simp [B, hne4, j.2, Fin.val_ne_of_ne hcj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have happ : (∑ c : Fin 3, a c • realColVec B c) ⟨j.1, by omega⟩ =
        ∑ c : Fin 3, (a c • realColVec B c) ⟨j.1, by omega⟩ := by simp
    rwa [happ, hsum] at hj
  obtain ⟨U, _, _, hU_lov⟩ := exists_gl_isLovaszReduced_real hli_B
  have hs2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt : Real.sqrt 2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_lo : (9899 : ℝ) / 100 < 70 * Real.sqrt 2 := by
    have hsq : ((9899 : ℝ) / 100) ^ 2 < (70 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_hi : 70 * Real.sqrt 2 < 99 := by
    have hsq : (70 * Real.sqrt 2) ^ 2 < (99 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hlam0_norm : ‖lam 0‖ < 1 / 100 := by
    change ‖(lam0_r : ℂ)‖ < 1 / 100
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp [lam0_r]; linarith)]
    dsimp [lam0_r]; linarith
  have hlam_le : ∀ j : Fin 4, ‖lam j‖ ≤ c_lam := fun j ↦ by
    fin_cases j
    · exact hlam0_norm.le.trans (by norm_num [c_lam])
    · simp [lam, c_lam]
    · simp [lam, c_lam]
    · simp [lam, c_lam]
  have hα_inj : Function.Injective α := by
    rintro ⟨i1, hi1⟩ ⟨i2, hi2⟩ h
    have hre : (α ⟨i1, hi1⟩).re = (α ⟨i2, hi2⟩).re := congrArg Complex.re h
    have heq : i1 = i2 := by
      match i1, i2 with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 => change Real.sqrt 2 = -1 at hre; linarith
      | 0, 2 => change Real.sqrt 2 = 2 at hre; linarith
      | 0, 3 => change Real.sqrt 2 = -2 at hre; linarith
      | 1, 0 => change -1 = Real.sqrt 2 at hre; linarith
      | 1, 2 => change (-1 : ℝ) = 2 at hre; norm_num at hre
      | 1, 3 => change (-1 : ℝ) = -2 at hre; norm_num at hre
      | 2, 0 => change 2 = Real.sqrt 2 at hre; linarith
      | 2, 1 => change (2 : ℝ) = -1 at hre; norm_num at hre
      | 2, 3 => change (2 : ℝ) = -2 at hre; norm_num at hre
      | 3, 0 => change -2 = Real.sqrt 2 at hre; linarith
      | 3, 1 => change (-2 : ℝ) = -1 at hre; norm_num at hre
      | 3, 2 => change (-2 : ℝ) = 2 at hre; norm_num at hre
    exact Fin.ext heq
  have hα_ne : ∀ j : Fin 4, α j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hX_coe : ((coordElem ratBasis x : 𝓞 ℚ) : ℚ) = 99 := by
    rw [coordElem_def, Fin.sum_univ_one, ratBasis_zero,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_zsmul, map_one, zsmul_one]
    simp [x]
  have hY_coe : ((coordElem ratBasis y : 𝓞 ℚ) : ℚ) = 70 := by
    rw [coordElem_def, Fin.sum_univ_one, ratBasis_zero,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_zsmul, map_one, zsmul_one]
    simp [y]
  have hcoord : coordBound x y = 99 := by
    rw [coordBound_def]
    have hx_vn : vecInfNorm x = 99 := by rw [vecInfNorm_def]; simp [x, Finset.univ_unique]
    have hy_vn : vecInfNorm y = 70 := by rw [vecInfNorm_def]; simp [y, Finset.univ_unique]
    rw [hx_vn, hy_vn]; norm_num
  have hhouseMax :
      houseMax ((coordElem ratBasis x : 𝓞 ℚ) : ℚ) ((coordElem ratBasis y : 𝓞 ℚ) : ℚ) = 99 := by
    rw [houseMax_def, hX_coe, hY_coe]
    change max (NumberField.house ((99 : ℤ) : ℚ)) (NumberField.house ((70 : ℤ) : ℚ)) = 99
    rw [NumberField.house_intCast, NumberField.house_intCast]; simp; norm_num
  have hembedMax :
      embedMax σ ((coordElem ratBasis x : 𝓞 ℚ) : ℚ) ((coordElem ratBasis y : 𝓞 ℚ) : ℚ) =
        houseMax ((coordElem ratBasis x : 𝓞 ℚ) : ℚ) ((coordElem ratBasis y : 𝓞 ℚ) : ℚ) := by
    rw [embedMax_def, hhouseMax, hX_coe, hY_coe]; simp [σ]; norm_num
  have hb0_zero : linearFactor α lam (σ ((coordElem ratBasis x : 𝓞 ℚ) : ℚ))
      (σ ((coordElem ratBasis y : 𝓞 ℚ) : ℚ)) 0 = 0 := by
    rw [linearFactor_apply, hX_coe, hY_coe]
    simp only [σ, eq_ratCast, Rat.cast_ofNat, α, lam, lam0_r, Matrix.cons_val_zero]
    push_cast; ring
  have hprod_le : ‖∏ j : Fin 4, linearFactor α lam (σ ((coordElem ratBasis x : 𝓞 ℚ) : ℚ))
      (σ ((coordElem ratBasis y : 𝓞 ℚ) : ℚ)) j‖ ≤
        c0 * (houseMax ((coordElem ratBasis x : 𝓞 ℚ) : ℚ)
          ((coordElem ratBasis y : 𝓞 ℚ) : ℚ)) ^ k := by
    rw [Fin.prod_univ_four, hb0_zero, zero_mul, zero_mul, zero_mul, norm_zero]
    exact mul_nonneg (by dsimp [c0]; positivity) (Real.rpow_nonneg (houseMax_nonneg _ _) _)
  have hmin : ∀ j : Fin 4,
      ‖linearFactor α lam (σ ((coordElem ratBasis x : 𝓞 ℚ) : ℚ))
          (σ ((coordElem ratBasis y : 𝓞 ℚ) : ℚ)) 0‖ ≤
        ‖linearFactor α lam (σ ((coordElem ratBasis x : 𝓞 ℚ) : ℚ))
          (σ ((coordElem ratBasis y : 𝓞 ℚ) : ℚ)) j‖ := fun j ↦ by
    rw [hb0_zero, norm_zero]; exact norm_nonneg _
  have hc7 : constC7 ratBasis e0 = 1 := rat_constC7_eq_one e0
  have ha0_norm : ‖α 0‖ = Real.sqrt 2 := by
    simp [α, Complex.norm_real, abs_of_pos (by linarith : 0 < Real.sqrt 2)]
  have hnorm_j_le : ∀ j : Fin 4, ‖α j‖ ≤ 2 := fun j ↦ by
    fin_cases j
    · change ‖α 0‖ ≤ 2; rw [ha0_norm]; linarith
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hc1_lb : ∀ j : Fin 4, j ≠ 0 → (2 / 5 : ℝ) ≤ constC1 α 0 j := fun j hj ↦ by
    rw [constC1_def]
    have hmin_ge : (7 / 10 : ℝ) ≤ min 1 (1 / ‖α 0‖) := by
      rw [ha0_norm]; refine le_min (by norm_num) ?_
      rw [le_div_iff₀ (by linarith)]; linarith
    have hdiff_ge : (29 / 50 : ℝ) ≤ ‖α j - α 0‖ := by
      have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by
        rcases j with ⟨val, hlt⟩; have : val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
      rcases hj123 with rfl | rfl | rfl
      · have h : α 1 - α 0 = ((-1 - Real.sqrt 2 : ℝ) : ℂ) := by dsimp [α]; push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
      · have h : α 2 - α 0 = ((2 - Real.sqrt 2 : ℝ) : ℂ) := by dsimp [α]; push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      · have h : α 3 - α 0 = ((-2 - Real.sqrt 2 : ℝ) : ℂ) := by dsimp [α]; push_cast; ring
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    calc (2 / 5 : ℝ) ≤ (29 / 50) * (7 / 10) := by norm_num
      _ ≤ ‖α j - α 0‖ * min 1 (1 / ‖α 0‖) := by gcongr
  have hc2_ub : ∀ j : Fin 4, j ≠ 0 → constC2 α c0 0 j ≤ 1 / 50 := fun j _ ↦ by
    rw [constC2_def]
    have hc0_root : c0 ^ (1 / (4 : ℝ)) ≤ 1 / 100 := by
      have hc0_le : c0 ≤ (1 / 100 : ℝ) ^ (4 : ℕ) := by dsimp [c0]; norm_num
      have hr :=
        Real.rpow_le_rpow (by dsimp [c0]; positivity) hc0_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hpow : (((1 / 100 : ℝ) ^ (4 : ℕ)) ^ (1 / (4 : ℝ))) = 1 / 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact hr.trans_eq hpow
    have hratio_le : max 1 (‖α j‖ / ‖α 0‖) ≤ 2 := by
      rw [ha0_norm]; refine max_le (by norm_num) ?_
      rw [div_le_iff₀ (by linarith)]; linarith [hnorm_j_le j]
    have hc0_pos : 0 < c0 ^ (1 / (4 : ℝ)) := Real.rpow_pos_of_pos (by dsimp [c0]; positivity) _
    calc c0 ^ (1 / (4 : ℝ)) * max 1 (‖α j‖ / ‖α 0‖) ≤ (1 / 100) * 2 := by gcongr
      _ = 1 / 50 := by norm_num
  have hc3_ub : ∀ j : Fin 4, j ≠ 0 → constC3 α lam 0 j ≤ 1 / 50 := fun j hj ↦
    constC3_zero_le_of_lam_eq_zero α lam (by fin_cases j <;> simp_all [lam])
      (by rw [ha0_norm]; linarith) (by linarith)
      (by rw [ha0_norm]; nlinarith [hnorm_j_le j, norm_nonneg (lam 0)])
  have hc4_ub : constC4 α lam c0 k eps_i 0 ≤ 1 := by
    rw [constC4_def]
    have hsup : (Finset.univ.erase (0 : Fin 4)).sup (fun j ↦
        (max ((2 * constC2 α c0 0 j / (eps_i * constC1 α 0 j)) ^ ((4 : ℝ) / ((4 : ℝ) - k)))
          (2 * constC3 α lam 0 j / ((1 - eps_i) * constC1 α 0 j))).toNNReal) ≤ (1 : NNReal) := by
      rw [Finset.sup_le_iff]
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hc1 := hc1_lb j hj0
      have hc2 := hc2_ub j hj0
      have hc3 := hc3_ub j hj0
      rw [← NNReal.coe_le_coe]
      change ((max ((2 * constC2 α c0 0 j / (eps_i * constC1 α 0 j)) ^ ((4 : ℝ) / ((4 : ℝ) - k)))
        (2 * constC3 α lam 0 j / ((1 - eps_i) * constC1 α 0 j))).toNNReal : ℝ) ≤ 1
      rw [Real.coe_toNNReal']
      refine max_le (max_le ?_ ?_) zero_le_one
      · rw [show ((4 : ℝ) / ((4 : ℝ) - k)) = 1 by simp [k], Real.rpow_one]
        have hdiv : 2 * constC2 α c0 0 j / (eps_i * constC1 α 0 j) ≤
            2 * (1 / 50) / ((1 / 2 : ℝ) * (2 / 5)) := by dsimp [eps_i]; gcongr
        linarith
      · have hdiv : 2 * constC3 α lam 0 j / ((1 - eps_i) * constC1 α 0 j) ≤
            2 * (1 / 50) / ((1 / 2 : ℝ) * (2 / 5)) := by dsimp [eps_i]; gcongr; norm_num
        linarith
    exact_mod_cast hsup
  have hc8_corr_ub : constC8Corr ratBasis e0 α lam c0 k eps_i 0 ≤ 1 := by
    rw [constC8Corr_def, hc7, one_mul]; exact hc4_ub
  have hc8_paper_eq : constC8Paper ratBasis e0 α lam c0 k eps_i 0 =
      constC8Corr ratBasis e0 α lam c0 k eps_i 0 := by
    rw [constC8Paper_def, constC8Corr_def, hc7, div_one, one_mul]
  have hc5_ub : constC5 α c0 0 ≤ 1 := by
    rw [constC5_def]
    have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have hprod_c1 : (2 / 5 : ℝ) ^ 3 ≤ ∏ j ∈ Finset.univ.erase (0 : Fin 4), constC1 α 0 j := by
      rw [herase, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have h1 := hc1_lb 1 (by decide)
      have h2 := hc1_lb 2 (by decide)
      have h3 := hc1_lb 3 (by decide)
      have h23 : (2 / 5 : ℝ) * (2 / 5) ≤ constC1 α 0 2 * constC1 α 0 3 :=
        mul_le_mul h2 h3 (by norm_num) (by linarith)
      calc (2 / 5 : ℝ) ^ 3 = (2 / 5) * ((2 / 5) * (2 / 5)) := by norm_num
        _ ≤ constC1 α 0 1 * (constC1 α 0 2 * constC1 α 0 3) :=
            mul_le_mul h1 h23 (by norm_num) (by linarith)
    have hdiv : (2 : ℝ) ^ (4 - 1) * c0 / ∏ j ∈ Finset.univ.erase (0 : Fin 4), constC1 α 0 j ≤
        (2 : ℝ) ^ 3 * c0 / (2 / 5 : ℝ) ^ 3 := by
      have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
      gcongr
    exact hdiv.trans (by dsimp [c0]; norm_num)
  have hc9_corr_ub : constC9Corr ratBasis e0 α c0 k 0 ≤ 1 := by
    rw [constC9Corr_def, hc7, Real.one_rpow, mul_one]; exact hc5_ub
  have hc9_paper_eq : constC9Paper ratBasis e0 α c0 k 0 = constC9Corr ratBasis e0 α c0 k 0 := by
    rw [constC9Paper_def, constC9Corr_def, hc7, Real.one_rpow, Real.one_rpow]
  have hcol0_lb : Real.sqrt (((2 * 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 1)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) 0‖ := by
    let z : Fin 3 → ℤ := fun r ↦ (U : Matrix (Fin 3) (Fin 3) ℤ) r 0
    have hz_ne : z ≠ 0 := colZero_ne_zero_of_gl U
    have hσω0 : σ ((ratBasis 0 : 𝓞 ℚ) : ℚ) = 1 := by
      rw [show ((ratBasis 0 : 𝓞 ℚ) : ℚ) = 1 by rw [ratBasis_zero]; rfl, map_one]
    have hnorm_eq : ‖realColVec (B * (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) 0‖ ^ 2 =
        (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 +
          (H * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
            (70 * Real.sqrt 2 - 99) * (z 2 : ℝ))) ^ 2 +
          (H * (z 0 : ℝ)) ^ 2 := by
      rw [realColVec_mul_intCast, norm_sq_sum_realColVec, Fin.sum_univ_five]
      have hB0 : ∀ j : Fin 3, B 0 j = if j = 0 then 1 else 0 := fun j ↦ by fin_cases j <;> simp [B]
      have hB1 : ∀ j : Fin 3, B 1 j = if j = 1 then 1 else 0 := fun j ↦ by fin_cases j <;> simp [B]
      have hB2 : ∀ j : Fin 3, B 2 j = if j = 2 then 1 else 0 := fun j ↦ by fin_cases j <;> simp [B]
      have hB3 : (∑ j : Fin 3, (z j : ℝ) * B 3 j) =
          H * ((z 0 : ℝ) + Real.sqrt 2 * (z 1 : ℝ) +
            (70 * Real.sqrt 2 - 99) * (z 2 : ℝ)) := by
        rw [Fin.sum_univ_three]
        simp only [B, inhomThueLatticeMatrixPaper_apply, inhomThueLatticeMatrix_apply]
        simp [hσω0, α, lam, lam0_r]; ring
      have hB4 : (∑ j : Fin 3, (z j : ℝ) * B 4 j) = H * (z 0 : ℝ) := by
        rw [Fin.sum_univ_three]
        simp only [B, inhomThueLatticeMatrixPaper_apply, inhomThueLatticeMatrix_apply]
        simp [hσω0, α, lam, lam0_r]; ring
      simp [z, hB0, hB1, hB2, hB3, hB4]
    have hsq_ge : 12 * A0 ^ 2 ≤
        ‖realColVec (B * (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) 0‖ ^ 2 := by
      rw [hnorm_eq]; exact rat_paper_col0_sq_ge_pell z hz_ne
    have hsqrt_eq : Real.sqrt (((2 * 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 1)) * A0 =
        Real.sqrt 12 * A0 := by norm_num
    rw [hsqrt_eq]
    have hlhs_sq : (Real.sqrt 12 * A0) ^ 2 = 12 * A0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← hlhs_sq] at hsq_ge
    exact (abs_le_of_sq_le_sq' hsq_ge (norm_nonneg _)).2
  have hlov34 : ZLattice.IsLovaszReduced (3 / 4) (realColVec (B *
      (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast)) := by
    have h := hU_lov (3 / 4) (by norm_num)
    have heq : realColVec (B * (U : Matrix (Fin 3) (Fin 3) ℤ).map Int.cast) =
        fun j ↦ ∑ l : Fin 3, ((U : Matrix (Fin 3) (Fin 3) ℤ) l j : ℝ) • realColVec B l := by
      ext j a; simp [realColVec_mul_intCast]
    rwa [heq]
  have hnot_le_of_le_one : ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      ¬ (coordBound x y ≤ (2 * C * H / (Real.sqrt 3 * A0)) ^ (1 / ((4 : ℝ) - k - 1))) := by
    intro C hC0 hC1 hle
    have h3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hbase_lt : 2 * C * H / (Real.sqrt 3 * A0) < 99 ^ (3 : ℕ) := by
      have hnum_le : 2 * C * H ≤ 2 * 1 * 3e7 := by dsimp [H]; gcongr
      have hden_gt : 1.7 * 99 < Real.sqrt 3 * A0 := by dsimp [A0]; linarith
      have hdiv_lt : 2 * C * H / (Real.sqrt 3 * A0) < (2 * 1 * 3e7) / (1.7 * 99) :=
        (div_le_div_of_nonneg_right hnum_le (by dsimp [A0]; positivity)).trans_lt
          (div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt)
      linarith [show (2 * 1 * 3e7 : ℝ) / (1.7 * 99) < 99 ^ (3 : ℕ) by norm_num]
    have hbase_nn : 0 ≤ 2 * C * H / (Real.sqrt 3 * A0) :=
      div_nonneg (by dsimp [H]; positivity) (by dsimp [A0]; positivity)
    have hrpow_lt := Real.rpow_lt_rpow hbase_nn hbase_lt (by norm_num : (0 : ℝ) < 1 / 3)
    have hrhs_eq : ((99 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 99 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hexp_eq : 1 / ((4 : ℝ) - k - 1) = 1 / 3 := by dsimp [k]; norm_num
    rw [hcoord, hexp_eq] at hle
    linarith
  have hc8_nn : 0 ≤ constC8Corr ratBasis e0 α lam c0 k eps_i 0 :=
    (constC8Corr_pos ratBasis e0 (by omega) lam hα_inj hα_ne (by dsimp [c0]; positivity) k
      (by dsimp [eps_i]; norm_num) 0).le
  have hc9_nn : 0 ≤ constC9Corr ratBasis e0 α c0 k 0 :=
    (constC9Corr_pos ratBasis e0 hα_inj hα_ne (by dsimp [c0]; positivity) k 0).le
  have hlow_corr : max (constC8Corr ratBasis e0 α lam c0 k eps_i 0) (2 * c_lam) ≤
      coordBound x y := by
    rw [hcoord]; exact max_le (hc8_corr_ub.trans (by norm_num)) (by dsimp [c_lam]; norm_num)
  refine ⟨ratBasis, e0, α, lam, x, y, σ, c0, c_lam, k, eps_i, A0, H, 0, U, ratBasis_zero,
    hα_inj, hα_ne, hlam_le, hembedMax, by dsimp [k]; norm_num, by dsimp [c0]; positivity,
    by dsimp [eps_i]; norm_num, by dsimp [eps_i]; norm_num, by dsimp [H]; norm_num, hprod_le,
    hmin, by rwa [hc8_paper_eq], hlow_corr, by norm_num [hcoord, A0], hlov34, hcol0_lb, ?_,
    hnot_le_of_le_one hc8_nn hc8_corr_ub, ?_, hnot_le_of_le_one hc9_nn hc9_corr_ub⟩
  · rw [hc8_paper_eq]; exact hnot_le_of_le_one hc8_nn hc8_corr_ub
  · rw [hc9_paper_eq]; exact hnot_le_of_le_one hc9_nn hc9_corr_ub

end BottomLeftCounterexample

/-! ### 2. Base-$P$ Lattice Norm Lower Bound and $\mathbb{Q}(i\sqrt{2})$ Theorems -/

section ImagQuadTwoWitnesses

private lemma int_eq_zero_of_dvd_of_lt {P a : ℤ} (hP : 0 < P) (hdvd : P ∣ a) (hlo : -P < a)
    (hhi : a < P) : a = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hq1 : q ≤ -1 := by omega
    nlinarith
  · simp
  · have hq1 : 1 ≤ q := by omega
    nlinarith

private lemma baseP_triple_eq_zero {P K u v w : ℤ} (hP : 0 < P)
    (hv : -P < v ∧ v < P) (hw : -P < w ∧ w < P)
    (h : P ^ 2 * (u + v) + P * (v + K * w) + w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hw0 : w = 0 :=
    int_eq_zero_of_dvd_of_lt hP ⟨-(P * (u + v) + (v + K * w)), by linarith⟩ hw.1 hw.2
  subst hw0
  have h1 : P * (u + v) + v = 0 := by
    have hmul : P * (P * (u + v) + v) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hP0 | hv0
    · omega
    · exact hv0
  have hv0 : v = 0 := int_eq_zero_of_dvd_of_lt hP ⟨-(u + v), by linarith⟩ hv.1 hv.2
  subst hv0
  have hu0 : u = 0 := by
    have hmul : P * u = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hP0 | hu0
    · omega
    · exact hu0
  exact ⟨hu0, rfl, rfl⟩

private lemma imagQuadTwo_baseP_col0_lb {K P : ℤ} (hP : 0 < P) {A0 H : ℝ} (hA0 : 0 < A0)
    (hP_ge : 2 * Real.sqrt 80 * A0 ≤ (P : ℝ))
    (hH_ge : Real.sqrt 80 * A0 * (P : ℝ) ^ 2 ≤ H)
    (U : GL (Fin 5) ℤ) :
    let ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
    let σ := imagQuadEmbed 2
    let a0 : ℝ := 1 + 1 / (P : ℝ)
    let q : ℝ := ((K * P + 1 : ℤ) : ℝ) / (P : ℝ) ^ 2
    let lam0 : ℂ := (q : ℂ) + Complex.I * ((q * Real.sqrt 2 : ℝ) : ℂ)
    let B := inhomThueLatticeMatrix (fun j ↦ σ (ω j : ImagQuadField 2)) (a0 : ℂ) lam0 H
    Real.sqrt (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 2)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ := by
  dsimp only
  let ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
  let σ := imagQuadEmbed 2
  let a0 : ℝ := 1 + 1 / (P : ℝ)
  let q : ℝ := ((K * P + 1 : ℤ) : ℝ) / (P : ℝ) ^ 2
  let lam0 : ℂ := (q : ℂ) + Complex.I * ((q * Real.sqrt 2 : ℝ) : ℂ)
  let B := inhomThueLatticeMatrix (fun j ↦ σ (ω j : ImagQuadField 2)) (a0 : ℂ) lam0 H
  let z : Fin 5 → ℤ := fun r ↦ (U : Matrix (Fin 5) (Fin 5) ℤ) r 0
  have hz_ne : z ≠ 0 := colZero_ne_zero_of_gl U
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
  have hσω0 : σ (ω 0 : ImagQuadField 2) = 1 := by
    rw [basisMod4Eq12_zero, NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
  have hσω1 : σ (ω 1 : ImagQuadField 2) = Complex.I * (Real.sqrt 2 : ℂ) := by
    rw [basisMod4Eq12_one, imagQuadEmbed_mkIntMod4Eq12]
    simp
  have hnorm_eq : ‖realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ ^ 2 =
      (∑ c : Fin 5, (z c : ℝ) ^ 2) +
        (∑ c : Fin 5, (z c : ℝ) * B 5 c) ^ 2 +
        (∑ c : Fin 5, (z c : ℝ) * B 6 c) ^ 2 := by
    rw [realColVec_mul_intCast, norm_sq_sum_realColVec, Fin.sum_univ_seven]
    have hrow : ∀ r : Fin 5,
        (∑ c : Fin 5, ((U : Matrix (Fin 5) (Fin 5) ℤ) c 0 : ℝ) * B ⟨r.1, by omega⟩ c) =
          (z r : ℝ) :=
      fun r ↦ by
        rw [Finset.sum_eq_single r]
        · simp [B, z, r.2]
        · intro c _ hcr; simp [B, r.2, Fin.val_ne_of_ne hcr.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
    have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
    have hr3 := hrow 3; have hr4 := hrow 4
    dsimp at hr0 hr1 hr2 hr3 hr4
    have h5 : (∑ c : Fin 5, ((U : Matrix (Fin 5) (Fin 5) ℤ) c 0 : ℝ) * B 5 c) =
        ∑ c : Fin 5, (z c : ℝ) * B 5 c := rfl
    have h6 : (∑ c : Fin 5, ((U : Matrix (Fin 5) (Fin 5) ℤ) c 0 : ℝ) * B 6 c) =
        ∑ c : Fin 5, (z c : ℝ) * B 6 c := rfl
    have hsum5 : (∑ c : Fin 5, (z c : ℝ) ^ 2) =
        (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 + (z 3 : ℝ) ^ 2 + (z 4 : ℝ) ^ 2 :=
      Fin.sum_univ_five _
    rw [hr0, hr1, hr2, hr3, hr4, h5, h6, hsum5]
  let I1 : ℤ := P ^ 2 * (z 0 + z 2) + P * (z 2 + K * z 4) + z 4
  let I2 : ℤ := P ^ 2 * (z 1 + z 3) + P * (z 3 + K * z 4) + z 4
  have hrow5 : (∑ c : Fin 5, (z c : ℝ) * B 5 c) = (H / (P : ℝ) ^ 2) * (I1 : ℝ) := by
    have h50 : B 5 0 = H := by simp [B, hσω0]
    have h51 : B 5 1 = 0 := by simp [B, hσω1]
    have h52 : B 5 2 = H * a0 := by simp [B, hσω0]
    have h53 : B 5 3 = 0 := by simp [B, hσω1]
    have h54 : B 5 4 = H * q := by simp [B, lam0]
    rw [Fin.sum_univ_five, h50, h51, h52, h53, h54]
    dsimp [a0, q, I1]; push_cast; field_simp [hP_ne]; ring
  have hrow6 : (∑ c : Fin 5, (z c : ℝ) * B 6 c) =
      (H * Real.sqrt 2 / (P : ℝ) ^ 2) * (I2 : ℝ) := by
    have h60 : B 6 0 = 0 := by simp [B, hσω0]
    have h61 : B 6 1 = H * Real.sqrt 2 := by simp [B, hσω1]
    have h62 : B 6 2 = 0 := by simp [B, hσω0]
    have h63 : B 6 3 = H * (a0 * Real.sqrt 2) := by simp [B, hσω1]
    have h64 : B 6 4 = H * (q * Real.sqrt 2) := by simp [B, lam0]
    rw [Fin.sum_univ_five, h60, h61, h62, h63, h64]
    dsimp [a0, q, I2]; push_cast; field_simp [hP_ne]; ring
  have hsq_ge : 80 * A0 ^ 2 ≤
      ‖realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ ^ 2 := by
    rw [hnorm_eq]
    by_cases htop : 80 * A0 ^ 2 ≤ ∑ c : Fin 5, (z c : ℝ) ^ 2
    · linarith [sq_nonneg (∑ c : Fin 5, (z c : ℝ) * B 5 c),
        sq_nonneg (∑ c : Fin 5, (z c : ℝ) * B 6 c)]
    · push Not at htop
      have hzc_lt : ∀ c : Fin 5, -P < z c ∧ z c < P := fun c ↦ by
        have hc_sq : (z c : ℝ) ^ 2 ≤ ∑ k : Fin 5, (z k : ℝ) ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k : ℝ)) (Finset.mem_univ c)
        have hlt_sq : (z c : ℝ) ^ 2 < (P : ℝ) ^ 2 := by
          have h80 : 80 * A0 ^ 2 = (Real.sqrt 80 * A0) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have hp2 : (Real.sqrt 80 * A0) ^ 2 < (P : ℝ) ^ 2 := by
            have hltP : Real.sqrt 80 * A0 < (P : ℝ) := by
              have : 0 < Real.sqrt 80 * A0 := by positivity
              linarith
            exact pow_lt_pow_left₀ hltP (by positivity) (by decide)
          linarith
        obtain ⟨hl, hr⟩ := abs_lt_of_sq_lt_sq' hlt_sq hP_pos.le
        exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
      have hI_ne : I1 ≠ 0 ∨ I2 ≠ 0 := by
        by_contra! hI0
        obtain ⟨hz0, hz2, hz4⟩ := baseP_triple_eq_zero hP (hzc_lt 2) (hzc_lt 4) hI0.1
        obtain ⟨hz1, hz3, _⟩ := baseP_triple_eq_zero hP (hzc_lt 3) (hzc_lt 4) hI0.2
        apply hz_ne; ext c; simp only [Pi.zero_apply]; fin_cases c <;> assumption
      have hH_pos : 0 < H := (by positivity : 0 < Real.sqrt 80 * A0 * (P : ℝ) ^ 2).trans_le hH_ge
      have hHP_ge : Real.sqrt 80 * A0 ≤ H / (P : ℝ) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr hH_ge
      have hHP_sq : 80 * A0 ^ 2 ≤ (H / (P : ℝ) ^ 2) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hHP_ge 2
        rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h
      have hsum_nn : 0 ≤ ∑ c : Fin 5, (z c : ℝ) ^ 2 :=
        Finset.sum_nonneg fun c _ ↦ sq_nonneg _
      rcases hI_ne with hI1 | hI2
      · have h1 : (1 : ℝ) ≤ |(I1 : ℝ)| := by exact_mod_cast Int.one_le_abs hI1
        have hI1_sq : (1 : ℝ) ≤ (I1 : ℝ) ^ 2 := by nlinarith [sq_abs (I1 : ℝ)]
        rw [hrow5, mul_pow]
        nlinarith [sq_nonneg (H / (P : ℝ) ^ 2), sq_nonneg (∑ c : Fin 5, (z c : ℝ) * B 6 c)]
      · have h1 : (1 : ℝ) ≤ |(I2 : ℝ)| := by exact_mod_cast Int.one_le_abs hI2
        have hI2_sq : (1 : ℝ) ≤ (I2 : ℝ) ^ 2 := by nlinarith [sq_abs (I2 : ℝ)]
        have h2_sq : (H * Real.sqrt 2 / (P : ℝ) ^ 2) ^ 2 = 2 * (H / (P : ℝ) ^ 2) ^ 2 := by
          rw [mul_div_assoc, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [hrow6, mul_pow, h2_sq]
        nlinarith [sq_nonneg (H / (P : ℝ) ^ 2), sq_nonneg (∑ c : Fin 5, (z c : ℝ) * B 5 c)]
  have hsqrt_eq : Real.sqrt (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 2)) * A0 =
      Real.sqrt 80 * A0 := by norm_num
  rw [hsqrt_eq]
  have hlhs_sq : (Real.sqrt 80 * A0) ^ 2 = 80 * A0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← hlhs_sq] at hsq_ge
  exact (abs_le_of_sq_le_sq' hsq_ge (norm_nonneg _)).2

private lemma norm_one_add_I_sqrt_two :
    ‖(1 + Complex.I * (Real.sqrt 2 : ℂ))‖ = Real.sqrt 3 := by
  have hsq : ‖(1 + Complex.I * (Real.sqrt 2 : ℂ))‖ ^ 2 = (Real.sqrt 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
    simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (1 + Complex.I * (Real.sqrt 2 : ℂ)), Real.sqrt_nonneg 3]

private lemma imagQuadTwo_sigma_coordElem_diag (K : ℤ) :
    let ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
    imagQuadEmbed 2 ((coordElem ω ![K, K] : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) =
      (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
  dsimp only
  rw [coordElem_basisMod4Eq12_two, imagQuadEmbed_mkIntMod4Eq12]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

private lemma thm3_ce_constants {a0 : ℝ} {lam0 : ℂ} (ha0_gt : 1 < a0) (ha0_lt : a0 < 101 / 100)
    (hlam0 : ‖lam0‖ ≤ 1 / 5) :
    let α : Fin 4 → ℂ := ![(a0 : ℂ), -1, 2, -2]
    let lam : Fin 4 → ℂ := ![lam0, 0, 0, 0]
    Function.Injective α ∧ (∀ j, α j ≠ 0) ∧ (∀ j, ‖lam j‖ ≤ 1) ∧
      constC4 α lam 1500000 0 (1 / 2) 0 ≤ 350 := by
  dsimp only
  let α : Fin 4 → ℂ := ![(a0 : ℂ), -1, 2, -2]
  let lam : Fin 4 → ℂ := ![lam0, 0, 0, 0]
  have hα_inj : Function.Injective α := by
    intro i1 i2 h
    have hre : (α i1).re = (α i2).re := congrArg Complex.re h
    fin_cases i1 <;> fin_cases i2 <;> simp [α] at hre ⊢ <;> linarith
  have hα_ne : ∀ j : Fin 4, α j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hlam_le : ∀ j : Fin 4, ‖lam j‖ ≤ 1 := fun j ↦ by
    fin_cases j
    · exact hlam0.trans (by norm_num)
    · simp [lam]
    · simp [lam]
    · simp [lam]
  have ha0_norm : ‖α 0‖ = a0 := by simp [α, Complex.norm_real, abs_of_pos (by linarith : 0 < a0)]
  have hnorm_j_le : ∀ j : Fin 4, ‖α j‖ ≤ 2 := fun j ↦ by
    fin_cases j
    · change ‖α 0‖ ≤ 2; rw [ha0_norm]; linarith
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hc1_lb : ∀ j : Fin 4, j ≠ 0 → (9 / 10 : ℝ) ≤ constC1 α 0 j := fun j hj ↦ by
    rw [constC1_def, ha0_norm]
    have hmin_ge : (98 / 100 : ℝ) ≤ min 1 (1 / a0) := by
      refine le_min (by norm_num) ?_; rw [le_div_iff₀ (by linarith)]; linarith
    have hdiff_ge : (98 / 100 : ℝ) ≤ ‖α j - α 0‖ := by
      have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by
        rcases j with ⟨val, hlt⟩; have : val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
      rcases hj123 with rfl | rfl | rfl
      · have h : α 1 - α 0 = ((-1 - a0 : ℝ) : ℂ) := by simp [α]
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
      · have h : α 2 - α 0 = ((2 - a0 : ℝ) : ℂ) := by simp [α]
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
      · have h : α 3 - α 0 = ((-2 - a0 : ℝ) : ℂ) := by simp [α]
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    calc (9 / 10 : ℝ) ≤ (98 / 100) * (98 / 100) := by norm_num
      _ ≤ ‖α j - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc2_ub : ∀ j : Fin 4, j ≠ 0 → constC2 α 1500000 0 j ≤ 72 := fun j _ ↦ by
    rw [constC2_def]
    have hc0_root : (1500000 : ℝ) ^ (1 / (4 : ℝ)) ≤ 36 := by
      have hc0_le : (1500000 : ℝ) ≤ (36 : ℝ) ^ (4 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hc0_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hpow : (((36 : ℝ) ^ (4 : ℕ)) ^ (1 / (4 : ℝ))) = 36 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact hr.trans_eq hpow
    have hratio_le : max 1 (‖α j‖ / ‖α 0‖) ≤ 2 := by
      rw [ha0_norm]; refine max_le (by norm_num) ?_
      rw [div_le_iff₀ (by linarith)]; linarith [hnorm_j_le j]
    have hc0_pos : 0 < (1500000 : ℝ) ^ (1 / (4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc (1500000 : ℝ) ^ (1 / (4 : ℝ)) * max 1 (‖α j‖ / ‖α 0‖) ≤ 36 * 2 := by gcongr
      _ = 72 := by norm_num
  have hc3_ub : ∀ j : Fin 4, j ≠ 0 → constC3 α lam 0 j ≤ 1 := fun j hj ↦
    constC3_zero_le_of_lam_eq_zero α lam (by fin_cases j <;> simp_all [lam])
      (by rw [ha0_norm]; linarith) ((show ‖lam0‖ ≤ 1 / 5 from hlam0).trans (by norm_num))
      (by rw [ha0_norm, show lam 0 = lam0 from rfl]; nlinarith [hnorm_j_le j, norm_nonneg lam0])
  have hc4_ub : constC4 α lam 1500000 0 (1 / 2) 0 ≤ 350 := by
    rw [constC4_def]
    have hsup : (Finset.univ.erase (0 : Fin 4)).sup (fun j ↦
        (max ((2 * constC2 α 1500000 0 j / ((1 / 2) * constC1 α 0 j)) ^
            ((4 : ℝ) / ((4 : ℝ) - 0)))
          (2 * constC3 α lam 0 j / ((1 - (1 / 2)) * constC1 α 0 j))).toNNReal) ≤
          (350 : NNReal) := by
      rw [Finset.sup_le_iff]
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hc1 := hc1_lb j hj0; have hc2 := hc2_ub j hj0; have hc3 := hc3_ub j hj0
      rw [← NNReal.coe_le_coe]
      change ((max ((2 * constC2 α 1500000 0 j / ((1 / 2) * constC1 α 0 j)) ^
          ((4 : ℝ) / ((4 : ℝ) - 0)))
        (2 * constC3 α lam 0 j / ((1 - (1 / 2)) * constC1 α 0 j))).toNNReal : ℝ) ≤ 350
      rw [Real.coe_toNNReal']
      refine max_le (max_le ?_ ?_) (by norm_num)
      · rw [show ((4 : ℝ) / ((4 : ℝ) - 0)) = 1 by norm_num, Real.rpow_one]
        have hdiv : 2 * constC2 α 1500000 0 j / ((1 / 2 : ℝ) * constC1 α 0 j) ≤
            2 * 72 / ((1 / 2 : ℝ) * (9 / 10)) := by gcongr
        linarith
      · have hdiv : 2 * constC3 α lam 0 j / ((1 - (1 / 2 : ℝ)) * constC1 α 0 j) ≤
            2 * 1 / ((1 / 2 : ℝ) * (9 / 10)) := by gcongr; norm_num
        linarith
    exact_mod_cast hsup
  exact ⟨hα_inj, hα_ne, hlam_le, hc4_ub⟩

/-- **Counterexample to substituting $c_{8i}$ for $c_{9i}$ in the LLL reduced coordinate bound.**
Over $M = \mathbb{Q}(i\sqrt{2})$ ($m = 2$, $\omega_0 = 1$, $c_7 = 1$), $n = 4$, $k = 0$,
$x = y = (10^7, 10^7)$ ($A = A_0 = 10^7$), using the repaired lattice matrix
`inhomThueLatticeMatrix`, every hypothesis of the LLL bound reduction holds (including
$\max(c_{8,0}, 2 c_\lambda) \le A \le A_0$ and $\|b_0\| \ge \sqrt{80}\,A_0$), yet the bound
$A \le (2 C H / (\sqrt{3}\,A_0))^{1 / (n - k - 1)}$ fails when $C = c_{9,0}^{\mathrm{corr}}$ is
replaced by $C = c_{8,0}^{\mathrm{corr}}$ (or $C = c_{8,0}^{\mathrm{paper}}$). -/
theorem counterexample_thm3_constC8_vs_constC9 :
    let M := ImagQuadField 2
    ∃ (ω : Module.Basis (Fin 2) ℤ (𝓞 M)) (e : Fin 2 ≃ (M →+* ℂ))
      (α lam : Fin 4 → ℂ) (x y : Fin 2 → ℤ) (σ : M →+* ℂ)
      (c0 c_lam k eps_i A0 H : ℝ) (i : Fin 4) (U : GL (Fin 5) ℤ),
      ω 0 = 1 ∧
      Function.Injective α ∧ (∀ j, α j ≠ 0) ∧ (∀ j, ‖lam j‖ ≤ c_lam) ∧
      embedMax σ ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) =
        houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) ∧
      k + 1 < (4 : ℝ) ∧ 0 < c0 ∧ 0 < eps_i ∧ eps_i < 1 ∧ 0 < H ∧
      ‖∏ j : Fin 4,
          linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) j‖ ≤
        c0 * (houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M)) ^ k ∧
      (∀ j : Fin 4,
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) i‖ ≤
          ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) j‖) ∧
      max (constC8Paper ω e α lam c0 k eps_i i) (2 * c_lam) ≤ coordBound x y ∧
      max (constC8Corr ω e α lam c0 k eps_i i) (2 * c_lam) ≤ coordBound x y ∧
      coordBound x y ≤ A0 ∧
      ZLattice.IsLovaszReduced (3 / 4)
        (realColVec (inhomThueLatticeMatrix (fun j ↦ σ (ω j : M)) (α i) (lam i) H *
          (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast)) ∧
      Real.sqrt (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 2)) * A0 ≤
        ‖realColVec (inhomThueLatticeMatrix (fun j ↦ σ (ω j : M)) (α i) (lam i) H *
          (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ ∧
      ¬ (coordBound x y ≤
          (2 * constC8Paper ω e α lam c0 k eps_i i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) ∧
      ¬ (coordBound x y ≤
          (2 * constC8Corr ω e α lam c0 k eps_i i * H / (Real.sqrt 3 * A0)) ^
            (1 / ((4 : ℝ) - k - 1))) := by
  dsimp only
  let ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
  let e := imagQuadTwoEmbedEquiv
  let σ : ImagQuadField 2 →+* ℂ := imagQuadEmbed 2
  let K : ℤ := 10000000
  let P : ℤ := 200000000
  let a0 : ℝ := 1 + 1 / (P : ℝ)
  let q : ℝ := ((K * P + 1 : ℤ) : ℝ) / (P : ℝ) ^ 2
  let lam0 : ℂ := (q : ℂ) + Complex.I * ((q * Real.sqrt 2 : ℝ) : ℂ)
  let α : Fin 4 → ℂ := ![(a0 : ℂ), -1, 2, -2]
  let lam : Fin 4 → ℂ := ![lam0, 0, 0, 0]
  let x : Fin 2 → ℤ := ![K, K]
  let y : Fin 2 → ℤ := ![K, K]
  let c0 : ℝ := 1500000
  let c_lam : ℝ := 1
  let k : ℝ := 0
  let eps_i : ℝ := 1 / 2
  let A0 : ℝ := 10000000
  let H : ℝ := 4e24
  let B := inhomThueLatticeMatrix (fun j ↦ σ (ω j : ImagQuadField 2)) (α 0) (lam 0) H
  obtain ⟨U, _, _, hU_lov⟩ :=
    exists_gl_isLovaszReduced_real (linearIndependent_inhomThueLatticeCols
      (fun j ↦ σ (ω j : ImagQuadField 2)) (α 0) (lam 0) H)
  have h80_lt : Real.sqrt 80 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcol0_lb : Real.sqrt (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 2)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ :=
    imagQuadTwo_baseP_col0_lb (K := K) (P := P) (by decide) (by dsimp [A0]; norm_num)
      (by dsimp [A0, P]; norm_num; linarith)
      (by dsimp [A0, P, H]; norm_num; nlinarith [Real.sqrt_nonneg 80]) U
  have hlov34 : ZLattice.IsLovaszReduced (3 / 4) (realColVec (B *
      (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast)) := by
    have h := hU_lov (3 / 4) (by norm_num)
    have heq : realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) =
        fun j ↦ ∑ l : Fin 5, ((U : Matrix (Fin 5) (Fin 5) ℤ) l j : ℝ) • realColVec B l := by
      ext j a; simp [realColVec_mul_intCast]
    rwa [heq]
  have hlam0_eq : lam0 = (q : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
    dsimp [lam0]; push_cast; ring
  have hq_pos : 0 < q := by dsimp [q, K, P]; norm_num
  have hq_lt : q < 1 / 10 := by dsimp [q, K, P]; norm_num
  have hlam0_le : ‖lam0‖ ≤ 1 / 5 := by
    rw [hlam0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le,
      norm_one_add_I_sqrt_two]
    exact (mul_lt_mul'' hq_lt h3_lt hq_pos.le (Real.sqrt_nonneg 3)).le.trans (by norm_num)
  obtain ⟨hα_inj, hα_ne, hlam_le, hc4_ub⟩ :=
    thm3_ce_constants (a0 := a0) (lam0 := lam0) (by dsimp [a0, P]; norm_num)
      (by dsimp [a0, P]; norm_num) hlam0_le
  have hcoord : coordBound x y = 10000000 := le_antisymm
    (coordBound_le_iff.mpr ⟨by norm_num, by rw [Fin.forall_fin_two]; norm_num [x, K],
      by rw [Fin.forall_fin_two]; norm_num [y, K]⟩)
    (by simpa [x, K] using abs_left_le_coordBound x y 0)
  have hembed : embedMax σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
      ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) =
      houseMax ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
        ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) :=
    embedMax_eq_houseMax_of_forall_norm_eq σ
      (fun z ↦ (house_eq_norm_imagQuadEmbed z).symm) _ _
  have hσX : σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) =
      (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) :=
    imagQuadTwo_sigma_coordElem_diag K
  have hβ0 : ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ =
        Real.sqrt 3 / (P : ℝ) ^ 2 := by
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ = _
    rw [linearFactor_apply, hσX]
    have h1 : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α 0 * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) + lam 0 =
        (((1 / (P : ℝ) ^ 2 : ℝ) : ℂ)) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
      have hP0 : ((P : ℝ) : ℂ) ≠ 0 := by dsimp [P]; norm_num
      dsimp [α, lam]; rw [hlam0_eq]; dsimp [a0, q]; push_cast; field_simp [hP0]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [P]; positivity),
      norm_one_add_I_sqrt_two, one_div_mul_eq_div]
  have hβ1 : ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 1‖ =
        2 * (K : ℝ) * Real.sqrt 3 := by
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 1‖ = _
    rw [linearFactor_apply, hσX]
    have h1 : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α 1 * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) + lam 1 =
        (((2 * (K : ℝ) : ℝ) : ℂ)) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
      dsimp [α, lam]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [K]; positivity),
      norm_one_add_I_sqrt_two]
  have hβ2 : ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 2‖ =
        (K : ℝ) * Real.sqrt 3 := by
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 2‖ = _
    rw [linearFactor_apply, hσX]
    have h1 : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α 2 * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) + lam 2 =
        (((-(K : ℝ) : ℝ) : ℂ)) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
      dsimp [α, lam]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by dsimp [K]; positivity), norm_one_add_I_sqrt_two]
  have hβ3 : ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 3‖ =
        3 * (K : ℝ) * Real.sqrt 3 := by
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 3‖ = _
    rw [linearFactor_apply, hσX]
    have h1 : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α 3 * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) + lam 3 =
        (((3 * (K : ℝ) : ℝ) : ℂ)) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
      dsimp [α, lam]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [K]; positivity),
      norm_one_add_I_sqrt_two]
  have hprod_le : ‖∏ j : Fin 4, linearFactor α lam
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ ≤
        c0 * (houseMax ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
          ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) ^ k := by
    rw [Complex.norm_prod, Fin.prod_univ_four, hβ0, hβ1, hβ2, hβ3]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hlhs : Real.sqrt 3 / (P : ℝ) ^ 2 * (2 * (K : ℝ) * Real.sqrt 3) *
        ((K : ℝ) * Real.sqrt 3) * (3 * (K : ℝ) * Real.sqrt 3) =
        54 * (K : ℝ) ^ 3 / (P : ℝ) ^ 2 := by
      calc _ = 6 * (K : ℝ) ^ 3 * ((Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt 3 * Real.sqrt 3)) /
          (P : ℝ) ^ 2 := by ring
        _ = 54 * (K : ℝ) ^ 3 / (P : ℝ) ^ 2 := by rw [hsq3]; ring
    rw [hlhs]; dsimp [K, P, c0, k]; norm_num
  have hmin : ∀ j : Fin 4,
      ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
          (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ ≤
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
          (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ := fun j ↦ by
    rcases j with ⟨val, hlt⟩
    match val with
    | 0 => exact le_rfl
    | 1 => change _ ≤ ‖linearFactor α lam _ _ 1‖; rw [hβ0, hβ1]; dsimp [K, P]; nlinarith
    | 2 => change _ ≤ ‖linearFactor α lam _ _ 2‖; rw [hβ0, hβ2]; dsimp [K, P]; nlinarith
    | 3 => change _ ≤ ‖linearFactor α lam _ _ 3‖; rw [hβ0, hβ3]; dsimp [K, P]; nlinarith
  have hc7 : constC7 ω e = 1 := constC7_imagQuadTwo
  have hc8_corr_ub : constC8Corr ω e α lam c0 k eps_i 0 ≤ 350 := by
    rw [constC8Corr_def, hc7, one_mul]; exact hc4_ub
  have hc8_paper_eq : constC8Paper ω e α lam c0 k eps_i 0 = constC8Corr ω e α lam c0 k eps_i 0 := by
    rw [constC8Paper_def, constC8Corr_def, hc7, div_one, one_mul]
  have hnot_c8 : ¬ (coordBound x y ≤
      (2 * constC8Corr ω e α lam c0 k eps_i 0 * H / (Real.sqrt 3 * A0)) ^
        (1 / ((4 : ℝ) - k - 1))) := by
    intro hle
    have hc8_nn : 0 ≤ constC8Corr ω e α lam c0 k eps_i 0 :=
      (constC8Corr_pos ω e (by omega) lam hα_inj hα_ne (by dsimp [c0]; norm_num) k
        (by dsimp [eps_i]; norm_num) 0).le
    have hbase_lt : 2 * constC8Corr ω e α lam c0 k eps_i 0 * H / (Real.sqrt 3 * A0) <
        (10000000 : ℝ) ^ (3 : ℕ) := by
      have hnum_le : 2 * constC8Corr ω e α lam c0 k eps_i 0 * H ≤ 2 * 350 * 4e24 := by
        dsimp [H]; gcongr
      have hden_gt : 1.7 * 10000000 < Real.sqrt 3 * A0 := by dsimp [A0]; linarith
      have hdiv_lt : 2 * constC8Corr ω e α lam c0 k eps_i 0 * H / (Real.sqrt 3 * A0) <
          (2 * 350 * 4e24) / (1.7 * 10000000) :=
        (div_le_div_of_nonneg_right hnum_le (by dsimp [A0]; positivity)).trans_lt
          (div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt)
      linarith [show (2 * 350 * 4e24 : ℝ) / (1.7 * 10000000) < (10000000 : ℝ) ^ (3 : ℕ) by norm_num]
    have hbase_nn : 0 ≤ 2 * constC8Corr ω e α lam c0 k eps_i 0 * H / (Real.sqrt 3 * A0) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hc8_nn) (by dsimp [H]; norm_num))
        (by dsimp [A0]; positivity)
    have hrpow_lt := Real.rpow_lt_rpow hbase_nn hbase_lt (by norm_num : (0 : ℝ) < 1 / 3)
    have hrhs_eq : (((10000000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = 10000000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hexp_eq : 1 / ((4 : ℝ) - k - 1) = 1 / 3 := by dsimp [k]; norm_num
    rw [hcoord, hexp_eq] at hle
    exact (hle.trans_lt (hrpow_lt.trans_eq hrhs_eq)).false
  have hlow_corr : max (constC8Corr ω e α lam c0 k eps_i 0) (2 * c_lam) ≤ coordBound x y := by
    rw [hcoord]; exact max_le (hc8_corr_ub.trans (by norm_num)) (by dsimp [c_lam]; norm_num)
  refine ⟨ω, e, α, lam, x, y, σ, c0, c_lam, k, eps_i, A0, H, 0, U, basisMod4Eq12_zero _ _,
    hα_inj, hα_ne, hlam_le, hembed, by dsimp [k]; norm_num, by dsimp [c0]; norm_num,
    by dsimp [eps_i]; norm_num, by dsimp [eps_i]; norm_num, by dsimp [H]; norm_num, hprod_le,
    hmin, by rwa [hc8_paper_eq], hlow_corr, by norm_num [hcoord, A0], hlov34, hcol0_lb,
    by rwa [hc8_paper_eq], hnot_c8⟩

private lemma thm3_witness_constants {a0 : ℝ} {lam0 : ℂ} (ha0_gt : 1 < a0)
    (ha0_lt : a0 < 101 / 100) (hlam0 : ‖lam0‖ ≤ 1 / 500) :
    let α : Fin 6 → ℂ := ![(a0 : ℂ), -1, 2, -2, 3, -3]
    let lam : Fin 6 → ℂ := ![lam0, 0, 0, 0, 0, 0]
    Function.Injective α ∧ (∀ j, α j ≠ 0) ∧ (∀ j, ‖lam j‖ ≤ 1) ∧
      constC4 α lam 1 0 (1 / 2) 0 ≤ 15 ∧ constC5 α 1 0 ≤ 1 := by
  dsimp only
  let α : Fin 6 → ℂ := ![(a0 : ℂ), -1, 2, -2, 3, -3]
  let lam : Fin 6 → ℂ := ![lam0, 0, 0, 0, 0, 0]
  have hα_inj : Function.Injective α := by
    intro i1 i2 h
    have hre : (α i1).re = (α i2).re := congrArg Complex.re h
    fin_cases i1 <;> fin_cases i2 <;> simp [α] at hre ⊢ <;> linarith
  have hα_ne : ∀ j : Fin 6, α j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hlam_le : ∀ j : Fin 6, ‖lam j‖ ≤ 1 := fun j ↦ by
    fin_cases j
    · exact hlam0.trans (by norm_num)
    · simp [lam]
    · simp [lam]
    · simp [lam]
    · simp [lam]
    · simp [lam]
  have ha0_norm : ‖α 0‖ = a0 := by simp [α, Complex.norm_real, abs_of_pos (by linarith : 0 < a0)]
  have hnorm_j_le : ∀ j : Fin 6, ‖α j‖ ≤ 3 := fun j ↦ by
    fin_cases j
    · change ‖α 0‖ ≤ 3; rw [ha0_norm]; linarith
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
    · norm_num [α]
  have hmin_a0 : (98 / 100 : ℝ) ≤ min 1 (1 / a0) := by
    refine le_min (by norm_num) ?_; rw [le_div_iff₀ (by linarith)]; linarith
  have hc1_1 : (19 / 10 : ℝ) ≤ constC1 α 0 1 := by
    rw [constC1_def, ha0_norm]
    have hd : (2 : ℝ) ≤ ‖α 1 - α 0‖ := by
      have h : α 1 - α 0 = ((-1 - a0 : ℝ) : ℂ) := by simp [α]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    calc (19 / 10 : ℝ) ≤ 2 * (98 / 100) := by norm_num
      _ ≤ ‖α 1 - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc1_2 : (9 / 10 : ℝ) ≤ constC1 α 0 2 := by
    rw [constC1_def, ha0_norm]
    have hd : (98 / 100 : ℝ) ≤ ‖α 2 - α 0‖ := by
      have h : α 2 - α 0 = ((2 - a0 : ℝ) : ℂ) := by simp [α]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    calc (9 / 10 : ℝ) ≤ (98 / 100) * (98 / 100) := by norm_num
      _ ≤ ‖α 2 - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc1_3 : (29 / 10 : ℝ) ≤ constC1 α 0 3 := by
    rw [constC1_def, ha0_norm]
    have hd : (3 : ℝ) ≤ ‖α 3 - α 0‖ := by
      have h : α 3 - α 0 = ((-2 - a0 : ℝ) : ℂ) := by simp [α]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    calc (29 / 10 : ℝ) ≤ 3 * (98 / 100) := by norm_num
      _ ≤ ‖α 3 - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc1_4 : (19 / 10 : ℝ) ≤ constC1 α 0 4 := by
    rw [constC1_def, ha0_norm]
    have hd : (199 / 100 : ℝ) ≤ ‖α 4 - α 0‖ := by
      have h : α 4 - α 0 = ((3 - a0 : ℝ) : ℂ) := by simp [α]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    calc (19 / 10 : ℝ) ≤ (199 / 100) * (98 / 100) := by norm_num
      _ ≤ ‖α 4 - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc1_5 : (39 / 10 : ℝ) ≤ constC1 α 0 5 := by
    rw [constC1_def, ha0_norm]
    have hd : (4 : ℝ) ≤ ‖α 5 - α 0‖ := by
      have h : α 5 - α 0 = ((-3 - a0 : ℝ) : ℂ) := by simp [α]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    calc (39 / 10 : ℝ) ≤ 4 * (98 / 100) := by norm_num
      _ ≤ ‖α 5 - α 0‖ * min 1 (1 / a0) := by gcongr
  have hc1_lb : ∀ j : Fin 6, j ≠ 0 → (9 / 10 : ℝ) ≤ constC1 α 0 j := fun j hj ↦ by
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      rcases j with ⟨val, hlt⟩; have : val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hc2_ub : ∀ j : Fin 6, j ≠ 0 → constC2 α 1 0 j ≤ 3 := fun j _ ↦ by
    rw [constC2_def, Real.one_rpow, one_mul, ha0_norm]
    refine max_le (by norm_num) ?_; rw [div_le_iff₀ (by linarith)]; linarith [hnorm_j_le j]
  have hc3_ub : ∀ j : Fin 6, j ≠ 0 → constC3 α lam 0 j ≤ 1 := fun j hj ↦
    constC3_zero_le_of_lam_eq_zero α lam (by fin_cases j <;> simp_all [lam])
      (by rw [ha0_norm]; linarith) ((show ‖lam0‖ ≤ 1 / 500 from hlam0).trans (by norm_num))
      (by rw [ha0_norm, show lam 0 = lam0 from rfl]; nlinarith [hnorm_j_le j, norm_nonneg lam0])
  have hc4_ub : constC4 α lam 1 0 (1 / 2) 0 ≤ 15 := by
    rw [constC4_def]
    have hsup : (Finset.univ.erase (0 : Fin 6)).sup (fun j ↦
        (max ((2 * constC2 α 1 0 j / ((1 / 2) * constC1 α 0 j)) ^ ((6 : ℝ) / ((6 : ℝ) - 0)))
          (2 * constC3 α lam 0 j / ((1 - (1 / 2)) * constC1 α 0 j))).toNNReal) ≤ (15 : NNReal) := by
      rw [Finset.sup_le_iff]
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hc1 := hc1_lb j hj0; have hc2 := hc2_ub j hj0; have hc3 := hc3_ub j hj0
      rw [← NNReal.coe_le_coe]
      change ((max ((2 * constC2 α 1 0 j / ((1 / 2) * constC1 α 0 j)) ^ ((6 : ℝ) / ((6 : ℝ) - 0)))
        (2 * constC3 α lam 0 j / ((1 - (1 / 2)) * constC1 α 0 j))).toNNReal : ℝ) ≤ 15
      rw [Real.coe_toNNReal']
      refine max_le (max_le ?_ ?_) (by norm_num)
      · rw [show ((6 : ℝ) / ((6 : ℝ) - 0)) = 1 by norm_num, Real.rpow_one]
        have hdiv : 2 * constC2 α 1 0 j / ((1 / 2 : ℝ) * constC1 α 0 j) ≤
            2 * 3 / ((1 / 2 : ℝ) * (9 / 10)) := by gcongr
        linarith
      · have hdiv : 2 * constC3 α lam 0 j / ((1 - (1 / 2 : ℝ)) * constC1 α 0 j) ≤
            2 * 1 / ((1 / 2 : ℝ) * (9 / 10)) := by gcongr; norm_num
        linarith
    exact_mod_cast hsup
  have hc5_ub : constC5 α 1 0 ≤ 1 := by
    rw [constC5_def]
    have herase : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
    have hprod_c1 : (36 : ℝ) ≤ ∏ j ∈ Finset.univ.erase (0 : Fin 6), constC1 α 0 j := by
      rw [herase, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have h45 : (19 / 10 : ℝ) * (39 / 10) ≤ constC1 α 0 4 * constC1 α 0 5 :=
        mul_le_mul hc1_4 hc1_5 (by norm_num) (by linarith)
      have h345 : (29 / 10 : ℝ) * ((19 / 10) * (39 / 10)) ≤
          constC1 α 0 3 * (constC1 α 0 4 * constC1 α 0 5) :=
        mul_le_mul hc1_3 h45 (by norm_num) (by linarith)
      have h2345 : (9 / 10 : ℝ) * ((29 / 10) * ((19 / 10) * (39 / 10))) ≤
          constC1 α 0 2 * (constC1 α 0 3 * (constC1 α 0 4 * constC1 α 0 5)) :=
        mul_le_mul hc1_2 h345 (by norm_num) (by linarith)
      calc (36 : ℝ) ≤ (19 / 10) * ((9 / 10) * ((29 / 10) * ((19 / 10) * (39 / 10)))) := by norm_num
        _ ≤ constC1 α 0 1 * (constC1 α 0 2 * (constC1 α 0 3 * (constC1 α 0 4 * constC1 α 0 5))) :=
            mul_le_mul hc1_1 h2345 (by norm_num) (by linarith)
    have hdiv : (2 : ℝ) ^ (6 - 1) * 1 / ∏ j ∈ Finset.univ.erase (0 : Fin 6), constC1 α 0 j ≤
        (2 : ℝ) ^ 5 * 1 / 36 := by gcongr
    exact hdiv.trans (by norm_num)
  exact ⟨hα_inj, hα_ne, hlam_le, hc4_ub, hc5_ub⟩

/-- **Joint Intended-Domain Non-Vacuity Witness on $M = \mathbb{Q}(i\sqrt{2})$.**
For $M = \mathbb{Q}(i\sqrt{2})$ ($m = 2$, $\omega_0 = 1$), $n = 6$, $k = 0$, non-rational algebraic
integers $X_0 = Y_0 = 20 + 20i\sqrt{2} \in \mathcal{O}_M \setminus \mathbb{Z}$, and nonzero complex
shift $\lambda_0 \ne 0$, every hypothesis of `coordBound_le_of_lll_first_norm_ge` holds jointly
together with a certified `LLLReductionStep` shrinking $A_0 = 10^6$ strictly down to
$A_{\mathrm{next}} = 2000$. -/
theorem exists_intended_domain_thm3_witness :
    let M := ImagQuadField 2
    ∃ (ω : Module.Basis (Fin 2) ℤ (𝓞 M)) (e : Fin 2 ≃ (M →+* ℂ))
      (α lam : Fin 6 → ℂ) (x y : Fin 2 → ℤ) (σ : M →+* ℂ)
      (c0 c_lam eps_i A0 : ℝ) (i : Fin 6)
      (step : LLLReductionStep (fun j ↦ σ (ω j : M)) (α i) (lam i)
        (constC9Corr ω e α c0 0 i) 6 0 A0),
      ω 0 = 1 ∧ x 1 ≠ 0 ∧ y 1 ≠ 0 ∧ lam i ≠ 0 ∧
      Function.Injective α ∧ (∀ j, α j ≠ 0) ∧ (∀ j, ‖lam j‖ ≤ c_lam) ∧
      embedMax σ ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) =
        houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) ∧
      0 < c0 ∧ 0 < eps_i ∧ eps_i < 1 ∧
      ‖∏ j : Fin 6,
          linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) j‖ ≤
        c0 * (houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M)) ^ (0 : ℝ) ∧
      (∀ j : Fin 6,
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) i‖ ≤
          ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M))
            (σ ((coordElem ω y : 𝓞 M) : M)) j‖) ∧
      max (constC8Corr ω e α lam c0 0 eps_i i) (2 * c_lam) ≤ coordBound x y ∧
      coordBound x y ≤ A0 ∧ A0 = 1000000 ∧ step.A_next = 2000 ∧
      coordBound x y ≤ step.A_next := by
  dsimp only
  let ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
  let e := imagQuadTwoEmbedEquiv
  let σ : ImagQuadField 2 →+* ℂ := imagQuadEmbed 2
  let K : ℤ := 20
  let P : ℤ := 20000000
  let a0 : ℝ := 1 + 1 / (P : ℝ)
  let q : ℝ := ((K * P + 1 : ℤ) : ℝ) / (P : ℝ) ^ 2
  let lam0 : ℂ := (q : ℂ) + Complex.I * ((q * Real.sqrt 2 : ℝ) : ℂ)
  let α : Fin 6 → ℂ := ![(a0 : ℂ), -1, 2, -2, 3, -3]
  let lam : Fin 6 → ℂ := ![lam0, 0, 0, 0, 0, 0]
  let x : Fin 2 → ℤ := ![K, K]
  let y : Fin 2 → ℤ := ![K, K]
  let c0 : ℝ := 1
  let c_lam : ℝ := 1
  let eps_i : ℝ := 1 / 2
  let A0 : ℝ := 1000000
  let H : ℝ := 4e21
  let B := inhomThueLatticeMatrix (fun j ↦ σ (ω j : ImagQuadField 2)) (α 0) (lam 0) H
  obtain ⟨U, _, _, hU_lov⟩ :=
    exists_gl_isLovaszReduced_real (linearIndependent_inhomThueLatticeCols
      (fun j ↦ σ (ω j : ImagQuadField 2)) (α 0) (lam 0) H)
  have h80_lt : Real.sqrt 80 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3_gt : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcol0_lb : Real.sqrt (((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * 2)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) 0‖ :=
    imagQuadTwo_baseP_col0_lb (K := K) (P := P) (by decide) (by dsimp [A0]; norm_num)
      (by dsimp [A0, P]; norm_num; linarith)
      (by dsimp [A0, P, H]; norm_num; nlinarith [Real.sqrt_nonneg 80]) U
  have hlov34 : ZLattice.IsLovaszReduced (3 / 4) (realColVec (B *
      (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast)) := by
    have h := hU_lov (3 / 4) (by norm_num)
    have heq : realColVec (B * (U : Matrix (Fin 5) (Fin 5) ℤ).map Int.cast) =
        fun j ↦ ∑ l : Fin 5, ((U : Matrix (Fin 5) (Fin 5) ℤ) l j : ℝ) • realColVec B l := by
      ext j a; simp [realColVec_mul_intCast]
    rwa [heq]
  have hlam0_eq : lam0 = (q : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
    dsimp [lam0]; push_cast; ring
  have hq_pos : 0 < q := by dsimp [q, K, P]; norm_num
  have hq_lt : q < 1 / 1000 := by dsimp [q, K, P]; norm_num
  have hlam0_norm : ‖lam0‖ = q * Real.sqrt 3 := by
    rw [hlam0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le,
      norm_one_add_I_sqrt_two]
  have hlam0_ne : lam 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by change ‖lam0‖ ≠ 0; rw [hlam0_norm]; positivity)
  have hlam0_le : ‖lam0‖ ≤ 1 / 500 := by
    rw [hlam0_norm]
    exact (mul_lt_mul'' hq_lt h3_lt hq_pos.le (Real.sqrt_nonneg 3)).le.trans (by norm_num)
  obtain ⟨hα_inj, hα_ne, hlam_le, hc4_ub, hc5_ub⟩ :=
    thm3_witness_constants (a0 := a0) (lam0 := lam0) (by dsimp [a0, P]; norm_num)
      (by dsimp [a0, P]; norm_num) hlam0_le
  have hcoord : coordBound x y = 20 := le_antisymm
    (coordBound_le_iff.mpr ⟨by norm_num, by rw [Fin.forall_fin_two]; norm_num [x, K],
      by rw [Fin.forall_fin_two]; norm_num [y, K]⟩)
    (by simpa [x, K] using abs_left_le_coordBound x y 0)
  have hembed : embedMax σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
      ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) =
      houseMax ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
        ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) :=
    embedMax_eq_houseMax_of_forall_norm_eq σ
      (fun z ↦ (house_eq_norm_imagQuadEmbed z).symm) _ _
  have hσX : σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2) =
      (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) :=
    imagQuadTwo_sigma_coordElem_diag K
  have hβ0 : ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ =
        Real.sqrt 3 / (P : ℝ) ^ 2 := by
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ = _
    rw [linearFactor_apply, hσX]
    have h1 : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α 0 * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) + lam 0 =
        (((1 / (P : ℝ) ^ 2 : ℝ) : ℂ)) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
      have hP0 : ((P : ℝ) : ℂ) ≠ 0 := by dsimp [P]; norm_num
      dsimp [α, lam]; rw [hlam0_eq]; dsimp [a0, q]; push_cast; field_simp [hP0]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [P]; positivity),
      norm_one_add_I_sqrt_two, one_div_mul_eq_div]
  have hβ_pos : ∀ (j : Fin 6) (m_val : ℝ), 0 ≤ m_val → 1 - α j = (m_val : ℂ) ∨
      1 - α j = -(m_val : ℂ) → lam j = 0 →
      ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
        (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ =
          m_val * (K : ℝ) * Real.sqrt 3 := by
    intro j m_val hm hdiff hlj
    change ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ = _
    rw [linearFactor_apply, hσX, hlj, add_zero]
    have hfac : (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) -
        α j * ((K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ))) =
        (1 - α j) * (K : ℂ) * (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by ring
    rw [hfac]
    rcases hdiff with hp | hn
    · rw [hp, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm,
        Complex.norm_intCast, abs_of_nonneg (by dsimp [K]; positivity), norm_one_add_I_sqrt_two]
    · rw [hn, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hm,
        Complex.norm_intCast, abs_of_nonneg (by dsimp [K]; positivity), norm_one_add_I_sqrt_two]
  have hβ1 := hβ_pos 1 2 (by norm_num) (Or.inl (by simp [α]; norm_num)) rfl
  have hβ2 := hβ_pos 2 1 (by norm_num) (Or.inr (by simp [α]; norm_num)) rfl
  have hβ3 := hβ_pos 3 3 (by norm_num) (Or.inl (by simp [α]; norm_num)) rfl
  have hβ4 := hβ_pos 4 2 (by norm_num) (Or.inr (by simp [α]; norm_num)) rfl
  have hβ5 := hβ_pos 5 4 (by norm_num) (Or.inl (by simp [α]; norm_num)) rfl
  have hprod_le : ‖∏ j : Fin 6, linearFactor α lam
      (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
      (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ ≤
        c0 * (houseMax ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)
          ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) ^ (0 : ℝ) := by
    rw [Complex.norm_prod, Fin.prod_univ_six, hβ0, hβ1, hβ2, hβ3, hβ4, hβ5]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hlhs : Real.sqrt 3 / (P : ℝ) ^ 2 * (2 * (K : ℝ) * Real.sqrt 3) *
        (1 * (K : ℝ) * Real.sqrt 3) * (3 * (K : ℝ) * Real.sqrt 3) *
        (2 * (K : ℝ) * Real.sqrt 3) * (4 * (K : ℝ) * Real.sqrt 3) =
        1296 * (K : ℝ) ^ 5 / (P : ℝ) ^ 2 := by
      calc _ = 48 * (K : ℝ) ^ 5 * ((Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt 3 * Real.sqrt 3) *
          (Real.sqrt 3 * Real.sqrt 3)) / (P : ℝ) ^ 2 := by ring
        _ = 1296 * (K : ℝ) ^ 5 / (P : ℝ) ^ 2 := by rw [hsq3]; ring
    rw [hlhs]; dsimp [K, P, c0]; norm_num
  have hmin : ∀ j : Fin 6,
      ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
          (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) 0‖ ≤
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 (ImagQuadField 2)) : ImagQuadField 2))
          (σ ((coordElem ω y : 𝓞 (ImagQuadField 2)) : ImagQuadField 2)) j‖ := fun j ↦ by
    rcases j with ⟨val, hlt⟩
    match val with
    | 0 => exact le_rfl
    | 1 => change _ ≤ ‖linearFactor α lam _ _ 1‖; rw [hβ0, hβ1]; dsimp [K, P]; nlinarith
    | 2 => change _ ≤ ‖linearFactor α lam _ _ 2‖; rw [hβ0, hβ2]; dsimp [K, P]; nlinarith
    | 3 => change _ ≤ ‖linearFactor α lam _ _ 3‖; rw [hβ0, hβ3]; dsimp [K, P]; nlinarith
    | 4 => change _ ≤ ‖linearFactor α lam _ _ 4‖; rw [hβ0, hβ4]; dsimp [K, P]; nlinarith
    | 5 => change _ ≤ ‖linearFactor α lam _ _ 5‖; rw [hβ0, hβ5]; dsimp [K, P]; nlinarith
  have hc7 : constC7 ω e = 1 := constC7_imagQuadTwo
  have hc8_ub : constC8Corr ω e α lam c0 0 eps_i 0 ≤ 15 := by
    rw [constC8Corr_def, hc7, one_mul]; exact hc4_ub
  have hc9_ub : constC9Corr ω e α c0 0 0 ≤ 1 := by
    rw [constC9Corr_def, hc7, Real.one_rpow, mul_one]; exact hc5_ub
  have hstep_bound :
      (2 * constC9Corr ω e α c0 0 0 * H / (Real.sqrt 3 * A0)) ^ (1 / ((6 : ℝ) - 0 - 1)) ≤
        2000 := by
    have hc9_nn : 0 ≤ constC9Corr ω e α c0 0 0 :=
      (constC9Corr_pos ω e hα_inj hα_ne (by dsimp [c0]; norm_num) 0 0).le
    have hbase_le : 2 * constC9Corr ω e α c0 0 0 * H / (Real.sqrt 3 * A0) ≤
        (2000 : ℝ) ^ (5 : ℕ) := by
      have hnum_le : 2 * constC9Corr ω e α c0 0 0 * H ≤ 2 * 1 * 4e21 := by dsimp [H]; gcongr
      have hden_gt : 1.7 * 1000000 < Real.sqrt 3 * A0 := by dsimp [A0]; linarith
      have hdiv_le : 2 * constC9Corr ω e α c0 0 0 * H / (Real.sqrt 3 * A0) ≤
          (2 * 1 * 4e21) / (1.7 * 1000000) :=
        (div_le_div_of_nonneg_right hnum_le (by dsimp [A0]; positivity)).trans
          (div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt).le
      exact hdiv_le.trans (by norm_num)
    have hbase_nn : 0 ≤ 2 * constC9Corr ω e α c0 0 0 * H / (Real.sqrt 3 * A0) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hc9_nn) (by dsimp [H]; norm_num))
        (by dsimp [A0]; positivity)
    have hr := Real.rpow_le_rpow hbase_nn hbase_le (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hrhs : (((2000 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5)) = 2000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show 1 / ((6 : ℝ) - 0 - 1) = (1 : ℝ) / 5 by norm_num]
    exact hr.trans_eq hrhs
  let step : LLLReductionStep (fun j ↦ σ (ω j : ImagQuadField 2)) (α 0) (lam 0)
      (constC9Corr ω e α c0 0 0) 6 0 A0 :=
    { H := H
      U := U
      A_next := 2000
      H_pos := by dsimp [H]; norm_num
      isLovaszReduced := hlov34
      first_norm_ge := hcol0_lb
      bound_le := hstep_bound }
  have hlow_corr : max (constC8Corr ω e α lam c0 0 eps_i 0) (2 * c_lam) ≤ coordBound x y := by
    rw [hcoord]; exact max_le (hc8_ub.trans (by norm_num)) (by dsimp [c_lam]; norm_num)
  exact ⟨ω, e, α, lam, x, y, σ, c0, c_lam, eps_i, A0, 0, step, basisMod4Eq12_zero _ _,
    by simp [x, K], by simp [y, K], hlam0_ne, hα_inj, hα_ne, hlam_le, hembed,
    by dsimp [c0]; norm_num, by dsimp [eps_i]; norm_num, by dsimp [eps_i]; norm_num,
    hprod_le, hmin, hlow_corr, by norm_num [hcoord, A0], rfl, rfl, by norm_num [hcoord, step]⟩

end ImagQuadTwoWitnesses

end Papers.arxiv_2102_09942
