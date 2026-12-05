module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2107_08340.StandardCycleGenerating

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Series Composition, Compositional Inverse `A = Q_1^{-1}`, and ODE Classification

Following Subsection 3.2 (lines 1193–1330) of Guccione, Guccione, and Valqui
(`arXiv:2107.08340v1`), this module formalizes the formal power series eigenseries `Q_1`, its
compositional inverse `A = Q_1^{-1}`, the bivariate composition formulas for `G` and `F`, and the
classification of formal power series solutions to `g(x) R'(x) = k R(x)`.

## Main declarations

* `Papers.arxiv_2107_08340.pderiv_subst_of_constantCoeff_zero`,
  `Papers.arxiv_2107_08340.bivarYCoeff_zero_subst`,
  `Papers.arxiv_2107_08340.bivarYCoeff_one_subst`,
  `Papers.arxiv_2107_08340.bivarSubstY_powerSeriesSubst`: bivariate substitution helpers and
  chain rule for partial derivatives.
* `Papers.arxiv_2107_08340.sccQ1Coeff`, `Papers.arxiv_2107_08340.sccQ1`,
  `Papers.arxiv_2107_08340.sccSmallG_mul_derivative_sccQ1`,
  `Papers.arxiv_2107_08340.existsUnique_sccQ1`: unique normalized eigenseries `Q_1` of `g d/dx`.
* `Papers.arxiv_2107_08340.sccInvA`, `Papers.arxiv_2107_08340.sccQ1_subst_sccInvA`,
  `Papers.arxiv_2107_08340.sccInvA_subst_sccQ1`: compositional inverse `A = Q_1^{-1}`.
* `Papers.arxiv_2107_08340.sccBigG_eq_subst_sccInvA`,
  `Papers.arxiv_2107_08340.bivarSwap_sccBigG_eq_subst_sccInvA`,
  `Papers.arxiv_2107_08340.sccQSeq`, `Papers.arxiv_2107_08340.sccBigQ`: composition formulas
  `G(x, y) = A(Q_1(x) f(y))` and `F(x, y) = A(Q_1(y) f(x))`.
* `Papers.arxiv_2107_08340.order_eq_of_sccSmallG_mul_derivative`,
  `Papers.arxiv_2107_08340.eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative`: classification of
  nonzero solutions to `g(x) R'(x) = k R(x)`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Subsection 3.2,
  lines 1193–1330):
  * ``: `sccQ1Coeff`, `sccQ1`, `sccSmallG_mul_derivative_sccQ1`,
    `existsUnique_sccQ1`
  * ``: `sccInvA`, `sccBigG_eq_subst_sccInvA`,
    `bivarCoeff_sccBigG_eq_sum`, `bivarSwap_sccBigG_eq_subst_sccInvA`
  * ``: `sccQSeq`, `sccBigQ`, `sccSmallG_mul_pderiv_x_sccBigQ`
  * ``: `order_eq_of_sccSmallG_mul_derivative`,
    `eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative`,
    `exists_eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

/-! ### 1. Bivariate Substitution Helpers and Chain Rule -/

section BivariateSubstHelpers

variable {K : Type*} [CommRing K]

private lemma coeff_pow_eq_zero_of_lt {G : MvPowerSeries (Fin 2) K}
    (hG : MvPowerSeries.constantCoeff G = 0) :
    ∀ (d : ℕ) (e : Fin 2 →₀ ℕ), e 0 + e 1 < d → MvPowerSeries.coeff e (G ^ d) = 0
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | d + 1, e, hlt => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases h2 : ab.2 = 0
    · rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG, mul_zero]
    · have hpos : 0 < ab.2 0 + ab.2 1 := by
        by_contra h0
        apply h2; ext i; fin_cases i <;> simp <;> omega
      have hsum0 : ab.1 0 + ab.2 0 = e 0 := by simpa using DFunLike.congr_fun hab 0
      have hsum1 : ab.1 1 + ab.2 1 = e 1 := by simpa using DFunLike.congr_fun hab 1
      rw [coeff_pow_eq_zero_of_lt hG d ab.1 (by omega), zero_mul]

private lemma pderiv_subst_coe (i : Fin 2) (p : Polynomial K) {G : MvPowerSeries (Fin 2) K}
    (hG : PowerSeries.HasSubst G) :
    MvPowerSeries.pderiv i ((p : PowerSeries K).subst G) =
      (PowerSeries.derivative (p : PowerSeries K)).subst G * MvPowerSeries.pderiv i G := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.coe_C, PowerSeries.subst_C, MvPowerSeries.pderiv_C,
      PowerSeries.derivative_C, ← (PowerSeries.C (R := K)).map_zero,
      PowerSeries.subst_C, map_zero, zero_mul]
  | add p q ihp ihq =>
    rw [Polynomial.coe_add, PowerSeries.subst_add hG, map_add, ihp, ihq, map_add,
      PowerSeries.subst_add hG, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X,
      PowerSeries.subst_mul hG, PowerSeries.subst_X hG,
      Derivation.leibniz, ih, Derivation.leibniz, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_one]
    rw [PowerSeries.subst_add hG, PowerSeries.subst_mul hG, PowerSeries.subst_X hG]
    ring

/-- Chain rule for partial derivatives of a bivariate power series substitution `F(G(x, y))`
when `G` has zero constant term. -/
theorem pderiv_subst_of_constantCoeff_zero (i : Fin 2) (F : PowerSeries K)
    {G : MvPowerSeries (Fin 2) K} (hG : MvPowerSeries.constantCoeff G = 0) :
    MvPowerSeries.pderiv i (F.subst G) =
      (PowerSeries.derivative F).subst G * MvPowerSeries.pderiv i G := by
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG
  ext e
  set m : ℕ := e 0 + e 1 + 2
  set p : Polynomial K := PowerSeries.trunc (m + 1) F
  have he_step :
      (e + Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 +
        (e + Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 < m := by
    fin_cases i <;> simp [m] <;> omega
  have htrunc_eq :
      MvPowerSeries.coeff (e + Finsupp.single i 1) (F.subst G) =
        MvPowerSeries.coeff (e + Finsupp.single i 1) ((p : PowerSeries K).subst G) := by
    rw [PowerSeries.coeff_subst hsub, PowerSeries.coeff_subst hsub]
    refine finsum_congr fun d ↦ ?_
    by_cases hd : d < m
    · rw [PowerSeries.coeff_coe_trunc_of_lt (by omega)]
    · rw [coeff_pow_eq_zero_of_lt hG d _ (by omega), smul_zero, smul_zero]
  rw [MvPowerSeries.coeff_pderiv, htrunc_eq, ← MvPowerSeries.coeff_pderiv,
    pderiv_subst_coe i p hsub, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  have hab_lt : ab.1 0 + ab.1 1 < m := by
    have h0 : ab.1 0 + ab.2 0 = e 0 := by simpa using DFunLike.congr_fun hab 0
    have h1 : ab.1 1 + ab.2 1 = e 1 := by simpa using DFunLike.congr_fun hab 1
    omega
  congr 1
  rw [PowerSeries.coeff_subst hsub, PowerSeries.coeff_subst hsub]
  refine finsum_congr fun d ↦ ?_
  by_cases hd : d < m
  · rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_coe_trunc_of_lt (by omega)]
  · rw [coeff_pow_eq_zero_of_lt hG d ab.1 (by omega), smul_zero, smul_zero]

private lemma bivarYCoeff_zero_mul (P Q : MvPowerSeries (Fin 2) K) :
    bivarYCoeff 0 (P * Q) = bivarYCoeff 0 P * bivarYCoeff 0 Q := by
  rw [bivarYCoeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma bivarYCoeff_zero_one : bivarYCoeff 0 (1 : MvPowerSeries (Fin 2) K) = 1 := by
  have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
  rw [h1, bivarYCoeff_bivarOfX]; simp

private lemma bivarYCoeff_zero_pow (P : MvPowerSeries (Fin 2) K) (d : ℕ) :
    bivarYCoeff 0 (P ^ d) = bivarYCoeff 0 P ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, bivarYCoeff_zero_one]
  | succ d ih => rw [pow_succ, pow_succ, bivarYCoeff_zero_mul, ih]

/-- Constant `y`-coefficient of a bivariate power series substitution `F(H(x, y))`. -/
theorem bivarYCoeff_zero_subst (F : PowerSeries K) {H : MvPowerSeries (Fin 2) K}
    (hH : MvPowerSeries.constantCoeff H = 0) :
    bivarYCoeff 0 (F.subst H) = F.subst (bivarYCoeff 0 H) := by
  have hH0 : PowerSeries.constantCoeff (bivarYCoeff 0 H) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bivarYCoeff,
      ← constantCoeff_bivar, hH]
  have hsubH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH
  have hsub0 : PowerSeries.HasSubst (bivarYCoeff 0 H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hH0
  ext u
  rw [coeff_bivarYCoeff, bivarCoeff_def, PowerSeries.coeff_subst hsubH,
    PowerSeries.coeff_subst' hsub0]
  refine finsum_congr fun d ↦ ?_
  rw [← bivarCoeff_def, ← coeff_bivarYCoeff, bivarYCoeff_zero_pow]

/-- Linear `y`-coefficient of a bivariate power series substitution `F(H(x, y))` when the
constant `y`-coefficient of `H` vanishes. -/
theorem bivarYCoeff_one_subst (F : PowerSeries K) {H : MvPowerSeries (Fin 2) K}
    (hH0 : bivarYCoeff 0 H = 0) :
    bivarYCoeff 1 (F.subst H) = PowerSeries.coeff 1 F • bivarYCoeff 1 H := by
  have hHc : MvPowerSeries.constantCoeff H = 0 := by
    rw [constantCoeff_bivar, ← coeff_bivarYCoeff, hH0, map_zero]
  have hsubH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hHc
  have hpow1 : ∀ d : ℕ, bivarYCoeff 1 (H ^ d) = if d = 1 then bivarYCoeff 1 H else 0 := by
    intro d
    rcases d with _ | _ | d
    · have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
      rw [pow_zero, h1, bivarYCoeff_bivarOfX]; simp
    · simp
    · simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [pow_succ', bivarYCoeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases Nat.eq_zero_or_pos ab.1 with h1 | h1
      · rw [h1, hH0, zero_mul]
      · have h2 : ab.2 = 0 := by omega
        rw [h2, bivarYCoeff_zero_pow, hH0, zero_pow (Nat.succ_ne_zero d), mul_zero]
  ext u
  rw [coeff_bivarYCoeff, bivarCoeff_def, PowerSeries.coeff_subst hsubH, PowerSeries.coeff_smul]
  rw [finsum_eq_single _ 1]
  · rw [← bivarCoeff_def, ← coeff_bivarYCoeff, pow_one]
  · intro d hd
    rw [← bivarCoeff_def, ← coeff_bivarYCoeff, hpow1 d]
    split_ifs with h1
    · exact absurd h1 hd
    · simp

private lemma bivarSwap_subst (F : PowerSeries K) {H : MvPowerSeries (Fin 2) K}
    (hH : MvPowerSeries.constantCoeff H = 0) :
    bivarSwap (F.subst H) = F.subst (bivarSwap H) := by
  have hHs : MvPowerSeries.constantCoeff (bivarSwap H) = 0 := by
    rw [constantCoeff_bivar, bivarCoeff_bivarSwap, ← constantCoeff_bivar, hH]
  have hsubH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH
  have hsubHs : PowerSeries.HasSubst (bivarSwap H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hHs
  refine bivar_ext fun u v ↦ ?_
  rw [bivarCoeff_bivarSwap, bivarCoeff_def, PowerSeries.coeff_subst hsubH,
    bivarCoeff_def, PowerSeries.coeff_subst hsubHs]
  refine finsum_congr fun d ↦ ?_
  rw [← bivarCoeff_def, ← bivarCoeff_def, ← map_pow, bivarCoeff_bivarSwap]

/-- Compatibility of `bivarSubstY` with univariate power series substitution `F.subst G`. -/
theorem bivarSubstY_powerSeriesSubst {s : PowerSeries K}
    (hs : PowerSeries.constantCoeff s = 0) {G : MvPowerSeries (Fin 2) K}
    (hG : PowerSeries.HasSubst G) (F : PowerSeries K) :
    bivarSubstY hs (F.subst G) = F.subst (bivarSubstY hs G) := by
  rw [bivarSubstY_def, bivarSubstY_def]
  exact MvPowerSeries.subst_powerSeriesSubst
    (MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero ((constantCoeff_bivarOfY s).trans hs))) hG F

end BivariateSubstHelpers

/-! ### 2. Normalized Eigenseries `Q_1` and Compositional Inverse `A = Q_1^{-1}` -/

section EigenseriesQ1

variable {K : Type*} [Field K]

/-- Recursive coefficients `b_k` of the normalized eigenseries `Q_1(x) = ∑_{i ≥ 1} b_i x^i`:
`b_0 = 0`, `b_1 = 1`, and `(k - 1) b_k = -∑_{j=1}^{k-1} g_{k - j + 1} j b_j` for `k ≥ 2`. -/
def sccQ1Coeff (f : PowerSeries K) (v₀ : ℕ) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    -(((n + 1 : ℕ) : K)⁻¹ *
      ∑ j : Fin (n + 1),
        coeff (n + 2 - j.1) (sccSmallG f v₀) * ((j.1 + 1 : ℕ) : K) *
          sccQ1Coeff f v₀ (j.1 + 1))

@[simp] theorem sccQ1Coeff_zero (f : PowerSeries K) (v₀ : ℕ) : sccQ1Coeff f v₀ 0 = 0 := by
  rw [sccQ1Coeff]

@[simp] theorem sccQ1Coeff_one (f : PowerSeries K) (v₀ : ℕ) : sccQ1Coeff f v₀ 1 = 1 := by
  rw [sccQ1Coeff]

theorem sccQ1Coeff_succ_succ (f : PowerSeries K) (v₀ n : ℕ) :
    sccQ1Coeff f v₀ (n + 2) =
      -(((n + 1 : ℕ) : K)⁻¹ *
        ∑ j : Fin (n + 1),
          coeff (n + 2 - j.1) (sccSmallG f v₀) * ((j.1 + 1 : ℕ) : K) *
            sccQ1Coeff f v₀ (j.1 + 1)) := by
  rw [sccQ1Coeff]

/-- The unique normalized formal power series `Q_1(x) = ∑_{i ≥ 1} b_i x^i ∈ K⟦X⟧` with `b_1 = 1`
satisfying `g(x) Q_1'(x) = Q_1(x)`. -/
def sccQ1 (f : PowerSeries K) (v₀ : ℕ) : PowerSeries K :=
  mk (sccQ1Coeff f v₀)

theorem sccQ1_def (f : PowerSeries K) (v₀ : ℕ) : sccQ1 f v₀ = mk (sccQ1Coeff f v₀) := by rfl

@[simp, grind =] theorem coeff_sccQ1 (f : PowerSeries K) (v₀ k : ℕ) :
    coeff k (sccQ1 f v₀) = sccQ1Coeff f v₀ k := by
  rw [sccQ1_def, coeff_mk]

theorem coeff_zero_sccQ1 (f : PowerSeries K) (v₀ : ℕ) :
    coeff 0 (sccQ1 f v₀) = 0 := by simp

@[simp] theorem constantCoeff_sccQ1 (f : PowerSeries K) (v₀ : ℕ) :
    constantCoeff (sccQ1 f v₀) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_sccQ1]

theorem coeff_one_sccQ1 (f : PowerSeries K) (v₀ : ℕ) :
    coeff 1 (sccQ1 f v₀) = 1 := by simp

/-- Formal substitution admissibility of `Q_1`. -/
theorem hasSubst_sccQ1 (f : PowerSeries K) (v₀ : ℕ) : HasSubst (sccQ1 f v₀) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_sccQ1 f v₀)

/-- Recursive coefficient identity `(k - 1) b_k = -∑_{j=1}^{k-1} g_{k - j + 1} j b_j` for
`k ≥ 2` in characteristic zero. -/
theorem coeff_sccQ1_rec [CharZero K] (f : PowerSeries K) (v₀ : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℕ) : K) * coeff k (sccQ1 f v₀) =
      -∑ j ∈ Finset.Ico 1 k,
        coeff (k - j + 1) (sccSmallG f v₀) * (j : K) * coeff j (sccQ1 f v₀) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [show n + 2 - 1 = n + 1 by omega, coeff_sccQ1, sccQ1Coeff_succ_succ, mul_neg,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Ico] at hj; omega⟩, Finset.mem_univ _, by
      rw [Finset.mem_Ico] at hj; dsimp; omega⟩)
    (fun j _ ↦ by
      rw [show n + 2 - (j.1 + 1) + 1 = n + 2 - j.1 by omega, coeff_sccQ1])

private lemma coeff_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ : ℕ}
    (hg1 : coeff 1 (sccSmallG f v₀) = 1) (Q : PowerSeries K) (k : ℕ) :
    coeff k (sccSmallG f v₀ * derivative Q) =
      (k : K) * coeff k Q +
        ∑ j ∈ Finset.Ico 1 k, coeff (k - j + 1) (sccSmallG f v₀) * (j : K) * coeff j Q := by
  rcases k with _ | k
  · simp [coeff_mul, coeff_zero_sccSmallG]
  · rw [coeff_mul]
    have hsplit :
        ∑ ab ∈ Finset.antidiagonal (k + 1),
            coeff ab.1 (sccSmallG f v₀) * coeff ab.2 (derivative Q) =
          coeff 1 (sccSmallG f v₀) * coeff k (derivative Q) +
            ∑ ab ∈ (Finset.antidiagonal (k + 1)).erase (1, k),
              coeff ab.1 (sccSmallG f v₀) * coeff ab.2 (derivative Q) :=
      (Finset.add_sum_erase _ (fun ab ↦ coeff ab.1 (sccSmallG f v₀) * coeff ab.2 (derivative Q))
        (a := (1, k)) (Finset.mem_antidiagonal.mpr (add_comm 1 k))).symm
    rw [hsplit, hg1, one_mul, coeff_derivative, mul_comm (coeff (k + 1) Q)]
    have hcast : ((k : K) + 1) = ((k + 1 : ℕ) : K) := by push_cast; rfl
    rw [hcast]; congr 1
    have hzero :
        ∑ ab ∈ (Finset.antidiagonal (k + 1)).erase (1, k),
            coeff ab.1 (sccSmallG f v₀) * coeff ab.2 (derivative Q) =
          ∑ ab ∈ ((Finset.antidiagonal (k + 1)).erase (1, k)).erase (0, k + 1),
            coeff ab.1 (sccSmallG f v₀) * coeff ab.2 (derivative Q) := by
      symm
      refine Finset.sum_subset (Finset.erase_subset _ _) fun ab hab hnot ↦ ?_
      have heq : ab = (0, k + 1) := by
        by_contra hne
        exact hnot (Finset.mem_erase.mpr ⟨hne, hab⟩)
      rw [heq, coeff_zero_sccSmallG, zero_mul]
    rw [hzero]
    refine Finset.sum_bij (fun ab _ ↦ ab.2 + 1) (fun ab hab ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun j hj ↦ ⟨(k + 1 - j + 1, j - 1), ?_, by rw [Finset.mem_Ico] at hj; dsimp; omega⟩)
      (fun ab hab ↦ ?_)
    · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hab
      rw [Finset.mem_Ico]
      have hne0 : ab.1 ≠ 0 := fun h0 ↦ hab.1 (by ext <;> omega)
      have hne1 : ab.1 ≠ 1 := fun h1 ↦ hab.2.1 (by ext <;> omega)
      omega
    · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at ha hb
      ext <;> omega
    · rw [Finset.mem_Ico] at hj
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal]
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, by omega⟩
      · have := congrArg Prod.fst h0; dsimp at this; omega
      · have := congrArg Prod.fst h1; dsimp at this; omega
    · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hab
      have hne0 : ab.1 ≠ 0 := fun h0 ↦ hab.1 (by ext <;> omega)
      rw [coeff_derivative, show k + 1 - (ab.2 + 1) + 1 = ab.1 by omega]
      have hc : (ab.2 : K) + 1 = ((ab.2 + 1 : ℕ) : K) := by push_cast; rfl
      rw [hc]; ring

/-- Defining differential equation `g(x) Q_1'(x) = Q_1(x)` for `sccQ1 f v₀`. -/
theorem sccSmallG_mul_derivative_sccQ1 [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    sccSmallG f v₀ * derivative (sccQ1 f v₀) = sccQ1 f v₀ := by
  ext k
  rw [coeff_sccSmallG_mul_derivative hf.coeff_one_sccSmallG]
  rcases k with _ | _ | n
  · simp
  · simp
  · have hrec := coeff_sccQ1_rec f v₀ (k := n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega] at hrec
    have hcast : ((n + 2 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
    rw [hcast]; linear_combination hrec

/-- Uniqueness of `Q_1` among formal power series satisfying `Q_0 = 0`, `Q_1 = 1`, and
`g Q' = Q`. -/
theorem eq_sccQ1_of_mul_derivative [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {Q : PowerSeries K}
    (hQ0 : coeff 0 Q = 0) (hQ1 : coeff 1 Q = 1)
    (hode : sccSmallG f v₀ * derivative Q = Q) : Q = sccQ1 f v₀ := by
  ext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | n
    · rw [hQ0, coeff_zero_sccQ1]
    · rw [hQ1, coeff_one_sccQ1]
    · have h1 := congrArg (coeff (n + 2)) hode
      have h2 := congrArg (coeff (n + 2)) (sccSmallG_mul_derivative_sccQ1 hf)
      rw [coeff_sccSmallG_mul_derivative hf.coeff_one_sccSmallG] at h1 h2
      have hsum :
          ∑ j ∈ Finset.Ico 1 (n + 2),
              coeff (n + 2 - j + 1) (sccSmallG f v₀) * (j : K) * coeff j Q =
            ∑ j ∈ Finset.Ico 1 (n + 2),
              coeff (n + 2 - j + 1) (sccSmallG f v₀) * (j : K) * coeff j (sccQ1 f v₀) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj; rw [ih j hj.2]
      rw [hsum] at h1
      have hsub :
          (((n + 1 : ℕ) : K)) * (coeff (n + 2) Q - coeff (n + 2) (sccQ1 f v₀)) = 0 := by
        have hcast : ((n + 2 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
        rw [hcast] at h1 h2; linear_combination h1 - h2
      have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hn)

/-- Existence and uniqueness of the normalized formal power series `Q_1` with `Q_0 = 0`,
`Q_1 = 1`, and `g Q' = Q`. -/
theorem existsUnique_sccQ1 [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    ∃! Q : PowerSeries K, coeff 0 Q = 0 ∧ coeff 1 Q = 1 ∧ sccSmallG f v₀ * derivative Q = Q :=
  ⟨sccQ1 f v₀,
    ⟨coeff_zero_sccQ1 f v₀, coeff_one_sccQ1 f v₀, sccSmallG_mul_derivative_sccQ1 hf⟩,
    fun _ ⟨h0, h1, hode⟩ ↦ eq_sccQ1_of_mul_derivative hf h0 h1 hode⟩

/-- Compositional inverse `A = Q_1^{-1} ∈ K⟦X⟧` of `sccQ1 f v₀`. -/
def sccInvA (f : PowerSeries K) (v₀ : ℕ) : PowerSeries K :=
  PowerSeries.substInvOfIsUnit (sccQ1 f v₀) (by rw [coeff_one_sccQ1]; exact isUnit_one)

theorem sccInvA_def (f : PowerSeries K) (v₀ : ℕ) :
    sccInvA f v₀ =
      PowerSeries.substInvOfIsUnit (sccQ1 f v₀)
        (by rw [coeff_one_sccQ1]; exact isUnit_one) := by
  rfl

@[simp] theorem constantCoeff_sccInvA (f : PowerSeries K) (v₀ : ℕ) :
    constantCoeff (sccInvA f v₀) = 0 := by
  rw [sccInvA_def, PowerSeries.constantCoeff_substInvOfIsUnit]

@[simp] theorem coeff_zero_sccInvA (f : PowerSeries K) (v₀ : ℕ) :
    coeff 0 (sccInvA f v₀) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sccInvA]

@[simp] theorem coeff_one_sccInvA (f : PowerSeries K) (v₀ : ℕ) :
    coeff 1 (sccInvA f v₀) = 1 := by
  rw [sccInvA_def, PowerSeries.coeff_one_substInvOfIsUnit]
  have hu : (by rw [coeff_one_sccQ1]; exact isUnit_one :
      IsUnit (coeff 1 (sccQ1 f v₀))).unit = 1 := by
    ext; simp
  rw [hu, inv_one, Units.val_one]

/-- Formal substitution admissibility of `A = Q_1^{-1}`. -/
theorem hasSubst_sccInvA (f : PowerSeries K) (v₀ : ℕ) : HasSubst (sccInvA f v₀) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_sccInvA f v₀)

/-- Right compositional inverse identity `Q_1(A(x)) = x`. -/
theorem sccQ1_subst_sccInvA (f : PowerSeries K) (v₀ : ℕ) :
    (sccQ1 f v₀).subst (sccInvA f v₀) = X := by
  rw [sccInvA_def]
  exact PowerSeries.subst_substInvOfIsUnit_right (sccQ1 f v₀) (constantCoeff_sccQ1 f v₀) _

/-- Left compositional inverse identity `A(Q_1(x)) = x`. -/
theorem sccInvA_subst_sccQ1 (f : PowerSeries K) (v₀ : ℕ) :
    (sccInvA f v₀).subst (sccQ1 f v₀) = X := by
  rw [sccInvA_def]
  exact PowerSeries.subst_substInvOfIsUnit_left (sccQ1 f v₀) (constantCoeff_sccQ1 f v₀) _

end EigenseriesQ1

/-! ### 3. Composition Formula for `G`, Series `Q`, and ODE Classification -/

section CompositionAndODE

variable {K : Type*} [Field K] [CharZero K]

/-- Composition formula `G(x, y) = A(Q_1(x) f(y))` expressing `sccBigG f v₀` in terms of `A`,
`Q_1`, and `f`. -/
theorem sccBigG_eq_subst_sccInvA {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    sccBigG f v₀ = (sccInvA f v₀).subst (bivarOfX (sccQ1 f v₀) * bivarOfY f) := by
  set H : MvPowerSeries (Fin 2) K := bivarOfX (sccQ1 f v₀) * bivarOfY f
  set R : MvPowerSeries (Fin 2) K := (sccInvA f v₀).subst H
  have hH0 : MvPowerSeries.constantCoeff H = 0 := by
    simp [H, map_mul, constantCoeff_bivarOfX, constantCoeff_sccQ1]
  have hR0 : bivarYCoeff 0 R = X := by
    rw [bivarYCoeff_zero_subst (sccInvA f v₀) hH0]
    have hyH : bivarYCoeff 0 H = sccQ1 f v₀ := by
      simp [H, bivarYCoeff_bivarOfX_mul, bivarYCoeff_bivarOfY, hf.coeff_zero]
    rw [hyH, sccInvA_subst_sccQ1]
  have hpde :
      bivarOfY f * MvPowerSeries.pderiv 1 R =
        bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) * MvPowerSeries.pderiv 0 R := by
    have hpx : MvPowerSeries.pderiv 0 R =
        (derivative (sccInvA f v₀)).subst H *
          (bivarOfX (derivative (sccQ1 f v₀)) * bivarOfY f) := by
      rw [pderiv_subst_of_constantCoeff_zero 0 (sccInvA f v₀) hH0]
      simp only [H, Derivation.leibniz, pderiv_zero_bivarOfX, pderiv_zero_bivarOfY,
        smul_eq_mul, mul_zero, zero_add]
      ring
    have hpy : MvPowerSeries.pderiv 1 R =
        (derivative (sccInvA f v₀)).subst H *
          (bivarOfX (sccQ1 f v₀) * bivarOfY (derivative f)) := by
      rw [pderiv_subst_of_constantCoeff_zero 1 (sccInvA f v₀) hH0]
      simp only [H, Derivation.leibniz, pderiv_one_bivarOfX, pderiv_one_bivarOfY,
        smul_eq_mul, mul_zero, add_zero]
    have hgx :
        bivarOfX (sccSmallG f v₀) * bivarOfX (derivative (sccQ1 f v₀)) =
          bivarOfX (sccQ1 f v₀) := by
      rw [← map_mul, sccSmallG_mul_derivative_sccQ1 hf]
    rw [hpx, hpy]
    calc
      bivarOfY f *
          ((derivative (sccInvA f v₀)).subst H *
            (bivarOfX (sccQ1 f v₀) * bivarOfY (derivative f)))
          = (derivative (sccInvA f v₀)).subst H * bivarOfY (derivative f) * bivarOfY f *
              bivarOfX (sccQ1 f v₀) := by ring
      _ = (derivative (sccInvA f v₀)).subst H * bivarOfY (derivative f) * bivarOfY f *
            (bivarOfX (sccSmallG f v₀) * bivarOfX (derivative (sccQ1 f v₀))) := by rw [hgx]
      _ = bivarOfX (sccSmallG f v₀) * bivarOfY (derivative f) *
            ((derivative (sccInvA f v₀)).subst H *
              (bivarOfX (derivative (sccQ1 f v₀)) * bivarOfY f)) := by ring
  exact (eq_sccBigG_of_pderiv_eq hf.coeff_zero hR0 hpde).symm

/-- Swapped composition formula `F(x, y) = G(y, x) = A(Q_1(y) f(x))`. -/
theorem bivarSwap_sccBigG_eq_subst_sccInvA {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    bivarSwap (sccBigG f v₀) = (sccInvA f v₀).subst (bivarOfY (sccQ1 f v₀) * bivarOfX f) := by
  have hH0 : MvPowerSeries.constantCoeff (bivarOfX (sccQ1 f v₀) * bivarOfY f) = 0 := by
    simp [map_mul, constantCoeff_bivarOfX, constantCoeff_sccQ1]
  rw [sccBigG_eq_subst_sccInvA hf, bivarSwap_subst (sccInvA f v₀) hH0, map_mul,
    bivarSwap_bivarOfX, bivarSwap_bivarOfY]

omit [CharZero K] in
private lemma coeff_sccQ1_pow_lt (f : PowerSeries K) (v₀ : ℕ) :
    ∀ (k j : ℕ), j < k → coeff j (sccQ1 f v₀ ^ k) = 0 := by
  intro k j hjk
  have hord : (k : ℕ∞) ≤ (sccQ1 f v₀ ^ k).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (constantCoeff_sccQ1 f v₀)
  exact PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (Nat.cast_lt.mpr hjk) hord)

omit [CharZero K] in
private lemma coeff_sccQ1_pow_self (f : PowerSeries K) (v₀ : ℕ) (k : ℕ) :
    coeff k (sccQ1 f v₀ ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.sum_eq_single (k, 1)]
    · rw [ih, coeff_one_sccQ1, mul_one]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
      · rw [h2, coeff_zero_sccQ1, mul_zero]
      · have hlt : ab.1 < k := by
          have : ab.1 ≠ k := fun h1 ↦ hne (by ext <;> omega)
          omega
        rw [coeff_sccQ1_pow_lt f v₀ k ab.1 hlt, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim

/-- Explicit finite-sum coefficient formula
`G_{u, v} = ∑_{i=1}^u a_i (Q_1^i)_u (f^i)_v` from `G = ∑_{i ≥ 1} a_i Q_1(x)^i f(y)^i`. -/
theorem bivarCoeff_sccBigG_eq_sum {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (u v : ℕ) :
    bivarCoeff u v (sccBigG f v₀) =
      ∑ i ∈ Finset.Icc 1 u,
        coeff i (sccInvA f v₀) * coeff u (sccQ1 f v₀ ^ i) * coeff v (f ^ i) := by
  have hH0 : MvPowerSeries.constantCoeff (bivarOfX (sccQ1 f v₀) * bivarOfY f) = 0 := by
    simp [map_mul, constantCoeff_bivarOfX, constantCoeff_sccQ1]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hH0
  rw [sccBigG_eq_subst_sccInvA hf, bivarCoeff_def, PowerSeries.coeff_subst hsub]
  have hterm : ∀ i : ℕ,
      coeff i (sccInvA f v₀) •
          MvPowerSeries.coeff (bivarExp u v)
            ((bivarOfX (sccQ1 f v₀) * bivarOfY f) ^ i) =
        coeff i (sccInvA f v₀) * coeff u (sccQ1 f v₀ ^ i) * coeff v (f ^ i) := by
    intro i
    rw [mul_pow, ← map_pow, ← map_pow, ← bivarCoeff_def, ← coeff_bivarYCoeff,
      bivarYCoeff_bivarOfX_mul, bivarYCoeff_bivarOfY, mul_comm (sccQ1 f v₀ ^ i),
      ← PowerSeries.smul_eq_C_mul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hterm]
  have hsupp :
      (Function.support fun i : ℕ ↦
          coeff i (sccInvA f v₀) * coeff u (sccQ1 f v₀ ^ i) * coeff v (f ^ i)) ⊆
        ↑(Finset.Icc 1 u) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hi0 : i = 0 := by omega
      exact hi (by rw [hi0, coeff_zero_sccInvA, zero_mul, zero_mul])
    · by_contra hgt
      exact hi (by rw [coeff_sccQ1_pow_lt f v₀ i u (by omega), mul_zero, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsupp]

/-- Eigenseries identity `g(x) (Q_1(x)^k)' = k Q_1(x)^k` for all `k : ℕ`. -/
theorem sccSmallG_mul_derivative_sccQ1_pow {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (k : ℕ) :
    sccSmallG f v₀ * derivative (sccQ1 f v₀ ^ k) = (k : K) • sccQ1 f v₀ ^ k := by
  rcases k with _ | k
  · simp
  · rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, smul_eq_C_mul]
    calc
      sccSmallG f v₀ *
          (((k + 1 : ℕ) : PowerSeries K) * sccQ1 f v₀ ^ k * derivative (sccQ1 f v₀))
          = ((k + 1 : ℕ) : PowerSeries K) * sccQ1 f v₀ ^ k *
              (sccSmallG f v₀ * derivative (sccQ1 f v₀)) := by ring
      _ = ((k + 1 : ℕ) : PowerSeries K) * sccQ1 f v₀ ^ k * sccQ1 f v₀ := by
            rw [sccSmallG_mul_derivative_sccQ1 hf]
      _ = C ((k + 1 : ℕ) : K) * sccQ1 f v₀ ^ (k + 1) := by
            rw [pow_succ, map_natCast]; ring

/-- Component series `Q_i(x) = a_i Q_1(x)^i` (`Q_0 = 0`) associated with `A(x) = ∑ a_i x^i`. -/
def sccQSeq (f : PowerSeries K) (v₀ : ℕ) (i : ℕ) : PowerSeries K :=
  coeff i (sccInvA f v₀) • sccQ1 f v₀ ^ i

omit [CharZero K] in
theorem sccQSeq_def (f : PowerSeries K) (v₀ i : ℕ) :
    sccQSeq f v₀ i = coeff i (sccInvA f v₀) • sccQ1 f v₀ ^ i := by rfl

omit [CharZero K] in
@[simp] theorem sccQSeq_zero (f : PowerSeries K) (v₀ : ℕ) : sccQSeq f v₀ 0 = 0 := by
  simp [sccQSeq_def]

/-- Bivariate series `Q(x, y) = ∑_{i ≥ 1} Q_i(x) y^i ∈ MvPowerSeries (Fin 2) K`. -/
def sccBigQ (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K :=
  bivarMkY (sccQSeq f v₀)

omit [CharZero K] in
theorem sccBigQ_def (f : PowerSeries K) (v₀ : ℕ) :
    sccBigQ f v₀ = bivarMkY (sccQSeq f v₀) := by rfl

omit [CharZero K] in
@[simp, grind =] theorem bivarYCoeff_sccBigQ (f : PowerSeries K) (v₀ i : ℕ) :
    bivarYCoeff i (sccBigQ f v₀) = sccQSeq f v₀ i := by
  simp [sccBigQ_def]

/-- Differential equation `g(x) Q_i'(x) = i Q_i(x)` for each `y`-coefficient `Q_i`. -/
theorem sccSmallG_mul_derivative_sccQSeq {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (i : ℕ) :
    sccSmallG f v₀ * derivative (sccQSeq f v₀ i) = (i : K) • sccQSeq f v₀ i := by
  rw [sccQSeq_def, Derivation.map_smul, mul_smul_comm,
    sccSmallG_mul_derivative_sccQ1_pow hf, smul_comm]

/-- Partial differential equation `g(x) Q_x(x, y) = y Q_y(x, y)` for
`Q = ∑_{i ≥ 1} Q_i(x) y^i`. -/
theorem sccSmallG_mul_pderiv_x_sccBigQ {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccBigQ f v₀) =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (sccBigQ f v₀) := by
  refine bivar_ext_yCoeff fun i ↦ ?_
  rw [bivarYCoeff_bivarOfX_mul, bivarYCoeff_pderiv_zero, bivarYCoeff_sccBigQ,
    sccSmallG_mul_derivative_sccQSeq hf]
  rcases i with _ | i
  · simp
  · rw [bivarYCoeff_X_one_mul, bivarYCoeff_pderiv_one, bivarYCoeff_sccBigQ]
    push_cast; rfl

/-- Any nonzero solution `R` of `g(x) R'(x) = k R(x)` has order `k`. -/
theorem order_eq_of_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ k : ℕ}
    (hf : IsStandardParamSeries f v₀) {R : PowerSeries K} (hR : R ≠ 0)
    (hode : sccSmallG f v₀ * derivative R = (k : K) • R) :
    R.order = (k : ℕ∞) := by
  set r : ℕ := R.order.toNat
  have hr_ne : coeff r R ≠ 0 := PowerSeries.coeff_order hR
  have hlt_zero : ∀ j < r, coeff j R = 0 := fun j hj ↦
    PowerSeries.coeff_of_lt_order_toNat j hj
  have hcoeff_lhs : coeff r (sccSmallG f v₀ * derivative R) = (r : K) * coeff r R := by
    rw [coeff_sccSmallG_mul_derivative hf.coeff_one_sccSmallG]
    have hsum :
        ∑ j ∈ Finset.Ico 1 r,
          coeff (r - j + 1) (sccSmallG f v₀) * (j : K) * coeff j R = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; rw [hlt_zero j hj.2, mul_zero]
    rw [hsum, add_zero]
  have heq := congrArg (coeff r) hode
  rw [hcoeff_lhs, coeff_smul, smul_eq_mul] at heq
  have hrk_cast : (r : K) = (k : K) := mul_right_cancel₀ hr_ne heq
  have hrk : r = k := Nat.cast_injective hrk_cast
  rw [← PowerSeries.coe_toNat_order hR]
  exact congrArg Nat.cast hrk

/-- The degree-`k` coefficient of any nonzero solution `R` of `g(x) R'(x) = k R(x)` is nonzero. -/
theorem coeff_self_ne_zero_of_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ k : ℕ}
    (hf : IsStandardParamSeries f v₀) {R : PowerSeries K} (hR : R ≠ 0)
    (hode : sccSmallG f v₀ * derivative R = (k : K) • R) : coeff k R ≠ 0 :=
  (PowerSeries.order_eq_nat.mp (order_eq_of_sccSmallG_mul_derivative hf hR hode)).1

/-- All coefficients below degree `k` vanish for any solution `R` of `g(x) R'(x) = k R(x)`. -/
theorem coeff_eq_zero_of_lt_of_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ k : ℕ}
    (hf : IsStandardParamSeries f v₀) {R : PowerSeries K}
    (hode : sccSmallG f v₀ * derivative R = (k : K) • R) {j : ℕ} (hjk : j < k) :
    coeff j R = 0 := by
  by_cases hR : R = 0
  · simp [hR]
  · exact (PowerSeries.order_eq_nat.mp (order_eq_of_sccSmallG_mul_derivative hf hR hode)).2 j hjk

/-- Explicit classification `R = C (coeff k R) * Q_1^k` of solutions to `g(x) R'(x) = k R(x)`. -/
theorem eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ k : ℕ}
    (hf : IsStandardParamSeries f v₀) {R : PowerSeries K}
    (hode : sccSmallG f v₀ * derivative R = (k : K) • R) :
    R = C (coeff k R) * sccQ1 f v₀ ^ k := by
  set lam : K := coeff k R
  set Rtilde : PowerSeries K := R - C lam * sccQ1 f v₀ ^ k
  have htilde_ode : sccSmallG f v₀ * derivative Rtilde = (k : K) • Rtilde := by
    have hderiv_C : derivative (C lam * sccQ1 f v₀ ^ k) = C lam * derivative (sccQ1 f v₀ ^ k) := by
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
    rw [show Rtilde = R - C lam * sccQ1 f v₀ ^ k from rfl, map_sub, hderiv_C, mul_sub,
      ← mul_assoc, mul_comm (sccSmallG f v₀) (C lam), mul_assoc,
      sccSmallG_mul_derivative_sccQ1_pow hf, hode, smul_sub, ← smul_eq_C_mul, ← smul_eq_C_mul,
      smul_comm]
  have htilde_k : coeff k Rtilde = 0 := by
    simp [Rtilde, lam, coeff_C_mul, coeff_sccQ1_pow_self]
  by_contra hne
  have htilde_ne : Rtilde ≠ 0 := sub_ne_zero.mpr hne
  exact coeff_self_ne_zero_of_sccSmallG_mul_derivative hf htilde_ne htilde_ode htilde_k

/-- Existential form: every nonzero solution `R` of `g(x) R'(x) = k R(x)` is a scalar multiple of
`Q_1(x)^k`. -/
theorem exists_eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative {f : PowerSeries K} {v₀ k : ℕ}
    (hf : IsStandardParamSeries f v₀) {R : PowerSeries K}
    (hode : sccSmallG f v₀ * derivative R = (k : K) • R) :
    ∃ lam : K, R = C lam * sccQ1 f v₀ ^ k :=
  ⟨coeff k R, eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative hf hode⟩

end CompositionAndODE

end Papers.arxiv_2107_08340

end

end
