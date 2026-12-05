module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2111_04274.Defs

/-!
# Section 2: Limiting Pure Death Process Coming Down from Infinity

Formalizes all Section 2 formulas, identities, monotonicity/increment properties, arrival and
absorption distributions, derivatives, and jump asymptotics for the limiting continuous-time pure
death process $(\eta(y), 0 \le y < \infty)$ governed by the compound parameter $c = 4 b d a^{-2}$
from Serik Sagitov, *Critical branching as a pure death process coming down from infinity*
(`arXiv:2111.04274`, Section 2, lines 177–319).
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Weights $\Gamma_i$, $\gamma_i$ and $k$-Dimensional PGF -/

/-- Scaled weight $\Gamma_i := c (y_1 / y_i)^2$ from Section 2 (line 198). -/
def pureDeathGamma (c y₁ : ℝ) (k : ℕ) (yVec : Fin k → ℝ) (i : Fin k) : ℝ :=
  c * (y₁ / yVec i) ^ 2

/-- Definitional unfolding of `pureDeathGamma`. -/
theorem pureDeathGamma_def (c y₁ : ℝ) (k : ℕ) (yVec : Fin k → ℝ) (i : Fin k) :
    pureDeathGamma c y₁ k yVec i = c * (y₁ / yVec i) ^ 2 := by rfl

/-- Pointwise evaluation of `pureDeathGamma`. -/
@[simp, grind =]
theorem pureDeathGamma_apply (c y₁ : ℝ) (k : ℕ) (yVec : Fin k → ℝ) (i : Fin k) :
    pureDeathGamma c y₁ k yVec i = c * (y₁ / yVec i) ^ 2 := by rfl

/-- Increment weight $\gamma_i := \Gamma_i - \Gamma_{i+1}$ with $\Gamma_{k+1} = 0$ (line 234). -/
def pureDeathSmallGamma (c y₁ : ℝ) (k : ℕ) (yVec : Fin k → ℝ) (i : Fin k) : ℝ :=
  pureDeathGamma c y₁ k yVec i -
    if h : i.val + 1 < k then pureDeathGamma c y₁ k yVec ⟨i.val + 1, h⟩ else 0

/-- Definitional unfolding of `pureDeathSmallGamma`. -/
theorem pureDeathSmallGamma_def (c y₁ : ℝ) (k : ℕ) (yVec : Fin k → ℝ) (i : Fin k) :
    pureDeathSmallGamma c y₁ k yVec i = pureDeathGamma c y₁ k yVec i -
      if h : i.val + 1 < k then pureDeathGamma c y₁ k yVec ⟨i.val + 1, h⟩ else 0 := by rfl

/-- $k$-dimensional probability generating function
$\mathrm{E}(z_1^{\eta(y_1)} \cdots z_k^{\eta(y_k)})$ of the limiting pure death process $\eta$ from
Section 2 (lines 198 and 206), indexed by the pivot count $0 \le j \le k$. -/
def pureDeathMultiPGF (c : ℝ) (k j : ℕ) (yVec zVec : Fin k → ℝ) : ℝ :=
  if hk : 0 < k then
    let y₁ := yVec ⟨0, hk⟩
    if j = 0 then
      1 - (1 + Real.sqrt (1 + ∑ i : Fin k, (∏ m ∈ Finset.univ.filter (· < i), zVec m) *
            (1 - zVec i) * pureDeathGamma c y₁ k yVec i)) / ((1 + Real.sqrt (1 + c)) * y₁)
    else
      (Real.sqrt (1 + (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j),
            (∏ m ∈ Finset.univ.filter (· < i), zVec m) * (1 - zVec i) *
              pureDeathGamma c y₁ k yVec i) +
          c * (∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < j), zVec m) * y₁ ^ 2) -
        Real.sqrt (1 + ∑ i : Fin k, (∏ m ∈ Finset.univ.filter (· < i), zVec m) * (1 - zVec i) *
          pureDeathGamma c y₁ k yVec i)) / ((1 + Real.sqrt (1 + c)) * y₁)
  else 0

/-- Definitional unfolding of `pureDeathMultiPGF`. -/
theorem pureDeathMultiPGF_def (c : ℝ) (k j : ℕ) (yVec zVec : Fin k → ℝ) :
    pureDeathMultiPGF c k j yVec zVec =
      if hk : 0 < k then
        let y₁ := yVec ⟨0, hk⟩
        if j = 0 then
          1 - (1 + Real.sqrt (1 + ∑ i : Fin k, (∏ m ∈ Finset.univ.filter (· < i), zVec m) *
                (1 - zVec i) * pureDeathGamma c y₁ k yVec i)) / ((1 + Real.sqrt (1 + c)) * y₁)
        else
          (Real.sqrt (1 + (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j),
                (∏ m ∈ Finset.univ.filter (· < i), zVec m) * (1 - zVec i) *
                  pureDeathGamma c y₁ k yVec i) +
              c * (∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < j), zVec m) * y₁ ^ 2) -
            Real.sqrt (1 + ∑ i : Fin k, (∏ m ∈ Finset.univ.filter (· < i), zVec m) * (1 - zVec i) *
              pureDeathGamma c y₁ k yVec i)) / ((1 + Real.sqrt (1 + c)) * y₁)
      else 0 := by rfl

/-! ### 2. One-Dimensional PGF and Finiteness/Absorption Probabilities -/

/-- One-dimensional probability generating function $\mathrm{E}(z^{\eta(y)})$ (lines 210–211). -/
def pureDeathPGF (c y z : ℝ) : ℝ :=
  if y < 1 then
    (Real.sqrt (1 + c * (1 - z) + c * z * y ^ 2) - Real.sqrt (1 + c * (1 - z))) /
      ((1 + Real.sqrt (1 + c)) * y)
  else 1 - (1 + Real.sqrt (1 + c * (1 - z))) / ((1 + Real.sqrt (1 + c)) * y)

/-- Definitional unfolding of `pureDeathPGF`. -/
theorem pureDeathPGF_def (c y z : ℝ) :
    pureDeathPGF c y z =
      if y < 1 then
        (Real.sqrt (1 + c * (1 - z) + c * z * y ^ 2) - Real.sqrt (1 + c * (1 - z))) /
          ((1 + Real.sqrt (1 + c)) * y)
      else 1 - (1 + Real.sqrt (1 + c * (1 - z))) / ((1 + Real.sqrt (1 + c)) * y) := by rfl

/-- For $k = 1, j = 1$ ($0 < y < 1$), `pureDeathMultiPGF` reduces to `pureDeathPGF` (line 210). -/
theorem pureDeathMultiPGF_one_one (c y z : ℝ) (hy₀ : 0 < y) (hy₁ : y < 1) :
    pureDeathMultiPGF c 1 1 (fun _ ↦ y) (fun _ ↦ z) = pureDeathPGF c y z := by
  simp [pureDeathMultiPGF_def, pureDeathPGF_def, hy₁, ne_of_gt hy₀, mul_comm]

/-- For $k = 1, j = 0$ ($1 \le y$), `pureDeathMultiPGF` reduces to `pureDeathPGF` (line 211). -/
theorem pureDeathMultiPGF_one_zero (c y z : ℝ) (hy : 1 ≤ y) :
    pureDeathMultiPGF c 1 0 (fun _ ↦ y) (fun _ ↦ z) = pureDeathPGF c y z := by
  have hy_ne : y ≠ 0 := by linarith
  simp [pureDeathMultiPGF_def, pureDeathPGF_def, not_lt.mpr hy, hy_ne, mul_comm]

/-- Finiteness probability $\mathrm{P}(\eta(y) < \infty)$ from Section 2 (line 215). -/
def pureDeathFiniteProb (c y : ℝ) : ℝ :=
  if 0 < y ∧ y < 1 then (Real.sqrt (1 + c * y ^ 2) - 1) / ((1 + Real.sqrt (1 + c)) * y)
  else if 1 ≤ y then 1 - 2 / ((1 + Real.sqrt (1 + c)) * y) else 0

/-- Definitional unfolding of `pureDeathFiniteProb`. -/
theorem pureDeathFiniteProb_def (c y : ℝ) :
    pureDeathFiniteProb c y =
      if 0 < y ∧ y < 1 then (Real.sqrt (1 + c * y ^ 2) - 1) / ((1 + Real.sqrt (1 + c)) * y)
      else if 1 ≤ y then 1 - 2 / ((1 + Real.sqrt (1 + c)) * y) else 0 := by rfl

/-- Zero (absorption) probability $\mathrm{P}(\eta(y) = 0)$ from Section 2 (line 216). -/
def pureDeathZeroProb (y : ℝ) : ℝ := if 1 ≤ y then (y - 1) / y else 0

/-- Definitional unfolding of `pureDeathZeroProb`. -/
theorem pureDeathZeroProb_def (y : ℝ) :
    pureDeathZeroProb y = if 1 ≤ y then (y - 1) / y else 0 := by rfl

/-- Setting $z = 1$ in `pureDeathPGF` gives `pureDeathFiniteProb` for $y > 0$ (line 215). -/
@[simp]
theorem pureDeathPGF_one (c y : ℝ) (hy : 0 < y) :
    pureDeathPGF c y 1 = pureDeathFiniteProb c y := by
  rw [pureDeathPGF_def, pureDeathFiniteProb_def]
  by_cases hlt : y < 1
  · simp [hy, hlt]
  · simp [hlt, not_lt.mp hlt]; norm_num

/-- Setting $z = 0$ in `pureDeathPGF` gives `pureDeathZeroProb` for $y > 0$ (line 216). -/
@[simp]
theorem pureDeathPGF_zero (c y : ℝ) :
    pureDeathPGF c y 0 = pureDeathZeroProb y := by
  rw [pureDeathPGF_def, pureDeathZeroProb_def]
  by_cases hlt : y < 1
  · simp [hlt, not_le.mpr hlt]
  · have hge : 1 ≤ y := not_lt.mp hlt
    have hy_ne : y ≠ 0 := by linarith
    have hc_ne : 1 + Real.sqrt (1 + c) ≠ 0 := by positivity
    simp only [hlt, ↓reduceIte, hge, sub_zero, mul_one]; field_simp

/-- For $c \ge 0$ and $y > 0$, $\mathrm{P}(\eta(y) < \infty) \ge 0$ (line 215). -/
theorem pureDeathFiniteProb_nonneg {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    0 ≤ pureDeathFiniteProb c y := by
  rw [pureDeathFiniteProb_def]
  by_cases hlt : y < 1
  · simp only [hy, hlt, and_self, ↓reduceIte]
    have hnum : 0 ≤ Real.sqrt (1 + c * y ^ 2) - 1 := by
      rw [sub_nonneg, Real.one_le_sqrt]; nlinarith [sq_nonneg y]
    exact div_nonneg hnum (by positivity)
  · simp only [hy, hlt, and_false, ↓reduceIte, not_lt.mp hlt]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have hsqrt : 1 ≤ Real.sqrt (1 + c) := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [not_lt.mp hlt]

/-- For $c \ge 0$ and $y > 0$, $\mathrm{P}(\eta(y) < \infty) < 1$ (line 218). -/
theorem pureDeathFiniteProb_lt_one {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    pureDeathFiniteProb c y < 1 := by
  rw [pureDeathFiniteProb_def]
  by_cases hlt : y < 1
  · simp only [hy, hlt, and_self, ↓reduceIte]
    rw [div_lt_one (by positivity)]
    have hsq : Real.sqrt (1 + c * y ^ 2) ≤ 1 + y * Real.sqrt (1 + c) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + y * Real.sqrt (1 + c))]
      apply Real.sqrt_le_sqrt
      have hcsq : Real.sqrt (1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
      have h1 : (1 + y * Real.sqrt (1 + c)) ^ 2 =
          1 + 2 * y * Real.sqrt (1 + c) + y ^ 2 * Real.sqrt (1 + c) ^ 2 := by ring
      rw [h1, hcsq]
      have h2 : 0 ≤ 2 * y * Real.sqrt (1 + c) := by positivity
      nlinarith [sq_nonneg y]
    linarith
  · simp only [hy, hlt, and_false, ↓reduceIte, not_lt.mp hlt]
    have hpos : 0 < 2 / ((1 + Real.sqrt (1 + c)) * y) := by positivity
    linarith

/-- As $y \to 0^+$, $\mathrm{P}(\eta(y) < \infty) \to 0$, so $\mathrm{P}(\eta(0) = \infty) = 1$
(line 219). -/
theorem tendsto_pureDeathFiniteProb_nhdsGT_zero {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (pureDeathFiniteProb c) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun y ↦ c * y / ((1 + Real.sqrt (1 + c)) * (Real.sqrt (1 + c * y ^ 2) + 1))
  have hEq : pureDeathFiniteProb c =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with y hy
    rw [Set.mem_Ioo] at hy
    have hy₀ : 0 < y := hy.1
    rw [pureDeathFiniteProb_def]; simp only [hy₀, hy.2, and_self, ↓reduceIte, g]
    have hsq : (Real.sqrt (1 + c * y ^ 2) - 1) * (Real.sqrt (1 + c * y ^ 2) + 1) = c * y ^ 2 := by
      have h1 : (Real.sqrt (1 + c * y ^ 2) - 1) * (Real.sqrt (1 + c * y ^ 2) + 1) =
          Real.sqrt (1 + c * y ^ 2) ^ 2 - 1 := by ring
      rw [h1, Real.sq_sqrt (by nlinarith [sq_nonneg y])]; ring
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc (Real.sqrt (1 + c * y ^ 2) - 1) *
          ((1 + Real.sqrt (1 + c)) * (Real.sqrt (1 + c * y ^ 2) + 1))
        = (Real.sqrt (1 + c * y ^ 2) - 1) * (Real.sqrt (1 + c * y ^ 2) + 1) *
            (1 + Real.sqrt (1 + c)) := by ring
      _ = c * y * ((1 + Real.sqrt (1 + c)) * y) := by rw [hsq]; ring
  rw [tendsto_congr' hEq]
  have hcont : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hg0 : g 0 = 0 := by simp [g]
  simpa [hg0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 3. Increment PGFs and Pure Death Monotonicity -/

/-- Transformed PGF variables $w_0 = z_0$ and $w_i = z_i / z_{i-1}$ for $i \ge 1$ (line 227). -/
def pureDeathIncrTransform (k : ℕ) (zVec : Fin k → ℝ) (i : Fin k) : ℝ :=
  if _h : i.val = 0 then zVec i else zVec i / zVec ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `pureDeathIncrTransform`. -/
theorem pureDeathIncrTransform_def (k : ℕ) (zVec : Fin k → ℝ) (i : Fin k) :
    pureDeathIncrTransform k zVec i =
      if _h : i.val = 0 then zVec i else zVec i / zVec ⟨i.val - 1, by omega⟩ := by rfl

/-- Increment probability generating function
$\mathrm{E}(z_1^{\eta(y_1)-\eta(y_2)} \cdots z_{k-1}^{\eta(y_{k-1})-\eta(y_k)} z_k^{\eta(y_k)})$
from Section 2 (lines 231–233). -/
def pureDeathIncrFormula (c : ℝ) (k j : ℕ) (yVec zVec : Fin k → ℝ) : ℝ :=
  if hk : 0 < k then
    let y₁ := yVec ⟨0, hk⟩
    if j = 0 then
      ((1 + Real.sqrt (1 + c)) * y₁ - 1 -
        Real.sqrt (1 + ∑ i : Fin k, (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i)) /
        ((1 + Real.sqrt (1 + c)) * y₁)
    else
      (Real.sqrt (1 + (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j),
            (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i) +
          if hj : j - 1 < k then
            (1 - zVec ⟨j - 1, hj⟩) * pureDeathGamma c y₁ k yVec ⟨j - 1, hj⟩ +
              c * zVec ⟨j - 1, hj⟩ * y₁ ^ 2
          else 0) -
        Real.sqrt (1 + ∑ i : Fin k, (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i)) /
        ((1 + Real.sqrt (1 + c)) * y₁)
  else 0

/-- Definitional unfolding of `pureDeathIncrFormula`. -/
theorem pureDeathIncrFormula_def (c : ℝ) (k j : ℕ) (yVec zVec : Fin k → ℝ) :
    pureDeathIncrFormula c k j yVec zVec =
      if hk : 0 < k then
        let y₁ := yVec ⟨0, hk⟩
        if j = 0 then
          ((1 + Real.sqrt (1 + c)) * y₁ - 1 -
            Real.sqrt (1 + ∑ i : Fin k, (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i)) /
            ((1 + Real.sqrt (1 + c)) * y₁)
        else
          (Real.sqrt (1 + (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j),
                (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i) +
              if hj : j - 1 < k then
                (1 - zVec ⟨j - 1, hj⟩) * pureDeathGamma c y₁ k yVec ⟨j - 1, hj⟩ +
                  c * zVec ⟨j - 1, hj⟩ * y₁ ^ 2
              else 0) -
            Real.sqrt (1 + ∑ i : Fin k, (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i)) /
            ((1 + Real.sqrt (1 + c)) * y₁)
      else 0 := by rfl

private theorem filter_val_lt_succ {k j : ℕ} (hj : j < k) :
    Finset.univ.filter (fun m : Fin k ↦ m.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun m : Fin k ↦ m.val < j)) := by
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem prod_pureDeathIncrTransform_val_lt {k : ℕ} {zVec : Fin k → ℝ}
    (hz : ∀ i : Fin k, zVec i ≠ 0) :
    ∀ (j : ℕ) (hj : j ≤ k),
      (∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < j), pureDeathIncrTransform k zVec m) =
        if _h : j = 0 then 1 else zVec ⟨j - 1, by omega⟩
  | 0, _ => by simp
  | j + 1, hj1 => by
    rw [filter_val_lt_succ hj1, Finset.prod_insert (by simp),
      prod_pureDeathIncrTransform_val_lt hz j (by omega)]
    by_cases hj0 : j = 0
    · subst hj0; simp [pureDeathIncrTransform]
    · simp only [hj0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, pureDeathIncrTransform]
      exact div_mul_cancel₀ _ (hz _)

private theorem prod_lt_mul_one_sub_pureDeathIncrTransform {k : ℕ} {zVec : Fin k → ℝ}
    (hz : ∀ i : Fin k, zVec i ≠ 0) (i : Fin k) :
    (∏ m ∈ Finset.univ.filter (· < i), pureDeathIncrTransform k zVec m) *
        (1 - pureDeathIncrTransform k zVec i) =
      (if _h : i.val = 0 then 1 else zVec ⟨i.val - 1, by omega⟩) - zVec i := by
  have hprod := prod_pureDeathIncrTransform_val_lt hz i.val (le_of_lt i.isLt)
  change (∏ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < i.val),
      pureDeathIncrTransform k zVec m) * (1 - pureDeathIncrTransform k zVec i) = _
  rw [hprod]
  by_cases hi : i.val = 0
  · simp [hi, pureDeathIncrTransform]
  · simp only [hi, ↓reduceDIte, pureDeathIncrTransform]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hz _)]

private theorem sum_pureDeathIncrTransform_val_lt (c y₁ : ℝ) {k : ℕ}
    (yVec zVec : Fin k → ℝ) (hz : ∀ i : Fin k, zVec i ≠ 0) :
    ∀ (j : ℕ) (hj : j ≤ k),
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j),
        (∏ m ∈ Finset.univ.filter (· < i), pureDeathIncrTransform k zVec m) *
          (1 - pureDeathIncrTransform k zVec i) * pureDeathGamma c y₁ k yVec i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j),
          (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i) +
        if _hj0 : j = 0 then 0
        else (1 - zVec ⟨j - 1, by omega⟩) * pureDeathGamma c y₁ k yVec ⟨j - 1, by omega⟩
  | 0, _ => by simp
  | j + 1, hj1 => by
    rw [filter_val_lt_succ hj1, Finset.sum_insert (by simp),
      sum_pureDeathIncrTransform_val_lt c y₁ yVec zVec hz j (by omega),
      prod_lt_mul_one_sub_pureDeathIncrTransform hz ⟨j, hj1⟩]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j + 1) =
          insert ⟨j - 1, by omega⟩ (Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hmem : (⟨j - 1, by omega⟩ : Fin k) ∉
          Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < j) := by simp; omega
      rw [hfilt, Finset.sum_insert hmem]
      have hsmall : pureDeathSmallGamma c y₁ k yVec ⟨j - 1, by omega⟩ =
          pureDeathGamma c y₁ k yVec ⟨j - 1, by omega⟩ - pureDeathGamma c y₁ k yVec ⟨j, hj1⟩ := by
        rw [pureDeathSmallGamma_def]
        have hlt : (⟨j - 1, by omega⟩ : Fin k).val + 1 < k := by dsimp; omega
        simp only [hlt, ↓reduceDIte, sub_right_inj]; congr 1; ext; dsimp; omega
      rw [hsmall]
      simp only [hj0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      ring

private theorem sum_pureDeathIncrTransform_univ (c y₁ : ℝ) {k : ℕ}
    (yVec zVec : Fin k → ℝ) (hz : ∀ i : Fin k, zVec i ≠ 0) :
    (∑ i : Fin k, (∏ m ∈ Finset.univ.filter (· < i), pureDeathIncrTransform k zVec m) *
        (1 - pureDeathIncrTransform k zVec i) * pureDeathGamma c y₁ k yVec i) =
      ∑ i : Fin k, (1 - zVec i) * pureDeathSmallGamma c y₁ k yVec i := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hfilt_all : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ := by ext i; simp
    have hsum := sum_pureDeathIncrTransform_val_lt c y₁ yVec zVec hz k le_rfl
    rw [hfilt_all] at hsum; rw [hsum]; simp only [hk, ↓reduceDIte]
    have huniv : (Finset.univ : Finset (Fin k)) =
        insert ⟨k - 1, by omega⟩ (Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, Finset.mem_filter, true_and,
        true_iff]
      have := i.isLt; omega
    have hmem : (⟨k - 1, by omega⟩ : Fin k) ∉
        Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k) := by simp; omega
    conv_rhs => rw [huniv, Finset.sum_insert hmem]
    have hlast : pureDeathSmallGamma c y₁ k yVec ⟨k - 1, by omega⟩ =
        pureDeathGamma c y₁ k yVec ⟨k - 1, by omega⟩ := by
      rw [pureDeathSmallGamma_def]
      have hnot : ¬ ((⟨k - 1, by omega⟩ : Fin k).val + 1 < k) := by dsimp; omega
      simp [hnot]
    rw [hlast, add_comm]

/-- Algebraic identity (lines 226–234) connecting `pureDeathMultiPGF` at the transformed variables
$w_0 = z_0$, $w_i = z_i / z_{i-1}$ (`pureDeathIncrTransform`) to `pureDeathIncrFormula` when
$z_i \ne 0$ and $y_1 \ne 0$. -/
theorem pureDeathMultiPGF_incrTransform (c : ℝ) (k j : ℕ) (yVec zVec : Fin k → ℝ)
    (hj : j ≤ k) (hy₁ : ∀ hk : 0 < k, yVec ⟨0, hk⟩ ≠ 0) (hz : ∀ i : Fin k, zVec i ≠ 0) :
    pureDeathMultiPGF c k j yVec (pureDeathIncrTransform k zVec) =
      pureDeathIncrFormula c k j yVec zVec := by
  rw [pureDeathMultiPGF_def, pureDeathIncrFormula_def]
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      have hy_ne : yVec ⟨0, hk⟩ ≠ 0 := hy₁ hk
      have hden_ne : (1 + Real.sqrt (1 + c)) * yVec ⟨0, hk⟩ ≠ 0 := mul_ne_zero (by positivity) hy_ne
      rw [sum_pureDeathIncrTransform_univ c (yVec ⟨0, hk⟩) yVec zVec hz]; field_simp; ring
    · have hj_lt : j - 1 < k := by omega
      simp only [hj0, ↓reduceIte, hj_lt, ↓reduceDIte]
      rw [sum_pureDeathIncrTransform_univ c (yVec ⟨0, hk⟩) yVec zVec hz,
        sum_pureDeathIncrTransform_val_lt c (yVec ⟨0, hk⟩) yVec zVec hz j hj,
        prod_pureDeathIncrTransform_val_lt hz j hj]
      simp only [hj0, ↓reduceDIte]; ring_nf
  · simp [hk]

/-- Two-time increment PGF $\mathrm{E}(z^{\eta(y_1) - \eta(y_2)}; \eta(y_1) < \infty)$ from (2.2)
(`\label{lava}`, lines 236–246). -/
def pureDeathTwoIncrPGF (c y₁ y₂ z : ℝ) : ℝ :=
  if y₂ < 1 then
    (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) -
      Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / ((1 + Real.sqrt (1 + c)) * y₁)
  else if y₁ < 1 then
    (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - y₁ ^ 2)) -
      Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / ((1 + Real.sqrt (1 + c)) * y₁)
  else
    1 - (1 + Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / ((1 + Real.sqrt (1 + c)) * y₁)

/-- Definitional unfolding of `pureDeathTwoIncrPGF`. -/
theorem pureDeathTwoIncrPGF_def (c y₁ y₂ z : ℝ) :
    pureDeathTwoIncrPGF c y₁ y₂ z =
      if y₂ < 1 then
        (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) -
          Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / ((1 + Real.sqrt (1 + c)) * y₁)
      else if y₁ < 1 then
        (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - y₁ ^ 2)) -
          Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / ((1 + Real.sqrt (1 + c)) * y₁)
      else 1 - (1 + Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) /
        ((1 + Real.sqrt (1 + c)) * y₁) := by rfl

/-- Specializing `pureDeathIncrFormula` to $k = 2, j = 2, z_0 = z, z_1 = 1$ for $0 < y_1, y_2 < 1$
yields the first expression of (2.2) (`\label{lava}`, line 241). -/
theorem pureDeathIncrFormula_two_two (c y₁ y₂ z : ℝ) (hy₁ : 0 < y₁) (hy₂ : y₂ < 1) :
    pureDeathIncrFormula c 2 2 ![y₁, y₂] ![z, 1] = pureDeathTwoIncrPGF c y₁ y₂ z := by
  have hy₁_ne : y₁ ≠ 0 := ne_of_gt hy₁
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.val + 1 < 2) = {0} := by
    ext i; fin_cases i <;> simp
  rw [pureDeathIncrFormula_def, pureDeathTwoIncrPGF_def]
  simp only [Nat.ofNat_pos, ↓reduceDIte, OfNat.ofNat_ne_zero, ↓reduceIte, Fin.zero_eta,
    Matrix.cons_val_zero, hfilt, Finset.sum_singleton, pureDeathSmallGamma_def, Fin.val_zero,
    zero_add, Matrix.cons_val_one, pureDeathGamma_def, div_self hy₁_ne, one_pow, mul_one,
    show (2 - 1 : ℕ) < 2 by decide, show (⟨2 - 1, by decide⟩ : Fin 2) = 1 from rfl, sub_self,
    zero_mul, zero_add, Fin.sum_univ_two, Fin.val_one, show ¬ (1 + 1 < 2) by decide, sub_zero,
    add_zero, hy₂]; ring_nf

/-- Specializing `pureDeathIncrFormula` to $k = 2, j = 1, z_0 = z, z_1 = 1$ for
$0 < y_1 < 1 \le y_2$ yields the second expression of (2.2) (`\label{lava}`, line 243). -/
theorem pureDeathIncrFormula_two_one (c y₁ y₂ z : ℝ)
    (hy₁_pos : 0 < y₁) (hy₁ : y₁ < 1) (hy₂ : 1 ≤ y₂) :
    pureDeathIncrFormula c 2 1 ![y₁, y₂] ![z, 1] = pureDeathTwoIncrPGF c y₁ y₂ z := by
  have hy₁_ne : y₁ ≠ 0 := ne_of_gt hy₁_pos
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.val + 1 < 1) = ∅ := by
    ext i; fin_cases i <;> simp
  rw [pureDeathIncrFormula_def, pureDeathTwoIncrPGF_def]
  simp only [↓reduceDIte, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, hfilt, Finset.sum_empty,
    add_zero, show (1 - 1 : ℕ) < 2 by decide, show (⟨1 - 1, by decide⟩ : Fin 2) = 0 from rfl,
    pureDeathGamma_def, div_self hy₁_ne, one_pow, mul_one, Fin.sum_univ_two,
    pureDeathSmallGamma_def, Fin.val_zero, zero_add, Nat.one_lt_ofNat, Fin.mk_one,
    Matrix.cons_val_one, Fin.val_one, show ¬ (1 + 1 < 2) by decide, sub_zero, sub_self, zero_mul,
    not_lt.mpr hy₂, hy₁]; ring_nf

/-- Specializing `pureDeathIncrFormula` to $k = 2, j = 0, z_0 = z, z_1 = 1$ for $1 \le y_1 < y_2$
yields the third expression of (2.2) (`\label{lava}`, line 245). -/
theorem pureDeathIncrFormula_two_zero (c y₁ y₂ z : ℝ) (hy₁ : 1 ≤ y₁) (hy₂ : y₁ < y₂) :
    pureDeathIncrFormula c 2 0 ![y₁, y₂] ![z, 1] = pureDeathTwoIncrPGF c y₁ y₂ z := by
  have hy₁_ne : y₁ ≠ 0 := by linarith
  have hnot_y₁ : ¬ (y₁ < 1) := not_lt.mpr hy₁
  have hnot_y₂ : ¬ (y₂ < 1) := not_lt.mpr (by linarith)
  have hden_ne : (1 + Real.sqrt (1 + c)) * y₁ ≠ 0 := mul_ne_zero (by positivity) hy₁_ne
  rw [pureDeathIncrFormula_def, pureDeathTwoIncrPGF_def]
  simp only [Nat.ofNat_pos, ↓reduceDIte, ↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero,
    Fin.sum_univ_two, pureDeathSmallGamma_def, Fin.val_zero, zero_add, Nat.one_lt_ofNat,
    Fin.mk_one, Matrix.cons_val_one, pureDeathGamma_def, div_self hy₁_ne, one_pow, mul_one,
    Fin.val_one, show ¬ (1 + 1 < 2) by decide, sub_zero, sub_self, zero_mul, add_zero,
    hnot_y₂, hnot_y₁]
  have hrad : (1 - z) * (c - c * (y₁ / y₂) ^ 2) = c * (1 - z) * (1 - (y₁ / y₂) ^ 2) := by ring
  rw [hrad]; field_simp; ring

/-- Conditional two-time increment generating function
$\mathrm{E}(z^{\eta(y_1) - \eta(y_2)} \mid \eta(y_1) < \infty)$ from (2.3) (`\label{ava}`,
lines 254–264). -/
def pureDeathCondTwoIncrPGF (c y₁ y₂ z : ℝ) : ℝ :=
  if y₂ < 1 then
    (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) -
      Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
  else if y₁ < 1 then
    (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - y₁ ^ 2)) -
      Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
  else 1 - (Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) - 1) /
    ((1 + Real.sqrt (1 + c)) * y₁ - 2)

/-- Definitional unfolding of `pureDeathCondTwoIncrPGF`. -/
theorem pureDeathCondTwoIncrPGF_def (c y₁ y₂ z : ℝ) :
    pureDeathCondTwoIncrPGF c y₁ y₂ z =
      if y₂ < 1 then
        (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) -
          Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
      else if y₁ < 1 then
        (Real.sqrt (1 + c * y₁ ^ 2 + c * (1 - z) * (1 - y₁ ^ 2)) -
          Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
      else 1 - (Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) - 1) /
        ((1 + Real.sqrt (1 + c)) * y₁ - 2) := by rfl

/-- Dividing `pureDeathTwoIncrPGF` by `pureDeathFiniteProb c y₁` gives `pureDeathCondTwoIncrPGF`
for $c > 0$ and $0 < y_1 < y_2$ (lines 253–264). -/
theorem pureDeathTwoIncrPGF_div_pureDeathFiniteProb (c y₁ y₂ z : ℝ)
    (hc : 0 < c) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    pureDeathTwoIncrPGF c y₁ y₂ z / pureDeathFiniteProb c y₁ =
      pureDeathCondTwoIncrPGF c y₁ y₂ z := by
  have hden_pos : 0 < (1 + Real.sqrt (1 + c)) * y₁ := by positivity
  have hden_ne : (1 + Real.sqrt (1 + c)) * y₁ ≠ 0 := ne_of_gt hden_pos
  rw [pureDeathTwoIncrPGF_def, pureDeathFiniteProb_def, pureDeathCondTwoIncrPGF_def]
  by_cases hy₂ : y₂ < 1
  · simp only [hy₂, ↓reduceIte, hy₁, lt_trans hy hy₂, and_self]
    exact div_div_div_cancel_right₀ hden_ne _ _
  · by_cases hy₁_lt : y₁ < 1
    · simp only [hy₂, ↓reduceIte, hy₁_lt, hy₁, and_self]
      exact div_div_div_cancel_right₀ hden_ne _ _
    · have hy₁_ge : 1 ≤ y₁ := not_lt.mp hy₁_lt
      simp only [hy₂, ↓reduceIte, hy₁_lt, hy₁, and_false, hy₁_ge]
      have hsqrt_gt : 1 < Real.sqrt (1 + c) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hsub_pos : 0 < (1 + Real.sqrt (1 + c)) * y₁ - 2 := by nlinarith
      have hsub_ne : (1 + Real.sqrt (1 + c)) * y₁ - 2 ≠ 0 := ne_of_gt hsub_pos
      have hprob_pos : 0 < 1 - 2 / ((1 + Real.sqrt (1 + c)) * y₁) := by
        rw [sub_pos, div_lt_one hden_pos]; linarith
      rw [div_eq_iff (ne_of_gt hprob_pos)]
      calc
        1 - (1 + Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2))) /
            ((1 + Real.sqrt (1 + c)) * y₁)
          = (1 - (Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) - 1) /
              ((1 + Real.sqrt (1 + c)) * y₁ - 2)) *
            (((1 + Real.sqrt (1 + c)) * y₁ - 2) / ((1 + Real.sqrt (1 + c)) * y₁)) := by
          rw [sub_mul, one_mul, div_mul_div_cancel₀ hsub_ne, sub_div, div_self hden_ne]; ring
        _ = (1 - (Real.sqrt (1 + c * (1 - z) * (1 - (y₁ / y₂) ^ 2)) - 1) /
              ((1 + Real.sqrt (1 + c)) * y₁ - 2)) *
            (1 - 2 / ((1 + Real.sqrt (1 + c)) * y₁)) := by
          congr 1; rw [sub_div, div_self hden_ne]

/-- Conditional no-jump probability $\mathrm{P}(\eta(y_1) - \eta(y_2) = 0 \mid \eta(y_1) < \infty)$
from Section 2 (lines 266–272). -/
def pureDeathNoJumpCondProb (c y₁ y₂ : ℝ) : ℝ :=
  if y₂ < 1 then
    (Real.sqrt (1 + c * (1 + y₁ ^ 2 - (y₁ / y₂) ^ 2)) -
      Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
  else if y₁ < 1 then
    (Real.sqrt (1 + c) - Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2))) /
      (Real.sqrt (1 + c * y₁ ^ 2) - 1)
  else 1 - (Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2)) - 1) / ((1 + Real.sqrt (1 + c)) * y₁ - 2)

/-- Definitional unfolding of `pureDeathNoJumpCondProb`. -/
theorem pureDeathNoJumpCondProb_def (c y₁ y₂ : ℝ) :
    pureDeathNoJumpCondProb c y₁ y₂ =
      if y₂ < 1 then
        (Real.sqrt (1 + c * (1 + y₁ ^ 2 - (y₁ / y₂) ^ 2)) -
          Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2))) / (Real.sqrt (1 + c * y₁ ^ 2) - 1)
      else if y₁ < 1 then
        (Real.sqrt (1 + c) - Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2))) /
          (Real.sqrt (1 + c * y₁ ^ 2) - 1)
      else
        1 - (Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2)) - 1) /
          ((1 + Real.sqrt (1 + c)) * y₁ - 2) := by rfl

/-- Evaluating `pureDeathCondTwoIncrPGF` at $z = 0$ yields `pureDeathNoJumpCondProb`
(lines 265–272). -/
@[simp]
theorem pureDeathCondTwoIncrPGF_zero (c y₁ y₂ : ℝ) :
    pureDeathCondTwoIncrPGF c y₁ y₂ 0 = pureDeathNoJumpCondProb c y₁ y₂ := by
  rw [pureDeathCondTwoIncrPGF_def, pureDeathNoJumpCondProb_def]; split_ifs <;> ring_nf

/-- For $c > 0$ and $0 < y_1 \le 1$,
$\mathrm{P}(\eta(y_1) - \eta(y_2) = 0 \mid \eta(y_1) < \infty) \to 0$ as $y_2 \to \infty$
(line 275). -/
theorem tendsto_pureDeathNoJumpCondProb_atTop {c y₁ : ℝ}
    (hc : 0 < c) (hy₁_pos : 0 < y₁) (hy₁_le : y₁ ≤ 1) :
    Tendsto (fun y₂ ↦ pureDeathNoJumpCondProb c y₁ y₂) atTop (𝓝 0) := by
  have h_ratio : Tendsto (fun y₂ : ℝ ↦ (y₁ / y₂) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y₂ : ℝ ↦ y₁ * y₂⁻¹) atTop (𝓝 (y₁ * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simp only [mul_zero, ← div_eq_mul_inv] at h1; simpa using h1.pow 2
  have h_rad : Tendsto (fun y₂ : ℝ ↦ Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2)))
      atTop (𝓝 (Real.sqrt (1 + c))) := by
    have hsub : Tendsto (fun y₂ : ℝ ↦ 1 - (y₁ / y₂) ^ 2) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_ratio
    simp only [sub_zero] at hsub
    exact (Real.continuous_sqrt.tendsto _).comp
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsub))
  rcases lt_or_eq_of_le hy₁_le with hy₁_lt | rfl
  · have hEq : (fun y₂ ↦ pureDeathNoJumpCondProb c y₁ y₂) =ᶠ[atTop]
        fun y₂ ↦ (Real.sqrt (1 + c) - Real.sqrt (1 + c * (1 - (y₁ / y₂) ^ 2))) /
          (Real.sqrt (1 + c * y₁ ^ 2) - 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y₂ hy₂
      simp [pureDeathNoJumpCondProb_def, not_lt.mpr hy₂, hy₁_lt]
    rw [tendsto_congr' hEq]
    have hnum := (tendsto_const_nhds (x := Real.sqrt (1 + c))).sub h_rad
    rw [sub_self] at hnum; simpa using hnum.div_const (Real.sqrt (1 + c * y₁ ^ 2) - 1)
  · have hEq : (fun y₂ ↦ pureDeathNoJumpCondProb c 1 y₂) =ᶠ[atTop]
        fun y₂ ↦ 1 - (Real.sqrt (1 + c * (1 - (1 / y₂) ^ 2)) - 1) /
          ((1 + Real.sqrt (1 + c)) * 1 - 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y₂ hy₂
      simp [pureDeathNoJumpCondProb_def, not_lt.mpr hy₂]
    rw [tendsto_congr' hEq]
    have hsqrt_gt : 1 < Real.sqrt (1 + c) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hden_eq : (1 + Real.sqrt (1 + c)) * 1 - 2 = Real.sqrt (1 + c) - 1 := by ring
    have hnum : Tendsto (fun y₂ : ℝ ↦ Real.sqrt (1 + c * (1 - (1 / y₂) ^ 2)) - 1)
        atTop (𝓝 (Real.sqrt (1 + c) - 1)) := h_rad.sub tendsto_const_nhds
    have hquot := hnum.div_const ((1 + Real.sqrt (1 + c)) * 1 - 2)
    have h1 : (Real.sqrt (1 + c) - 1) / ((1 + Real.sqrt (1 + c)) * 1 - 2) = 1 := by
      rw [hden_eq, div_self (by linarith)]
    rw [h1] at hquot
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hquot
    rwa [sub_self] at hsub

/-! ### 4. Arrival Time $T$ and Absorption Time $T_0$ Distributions and Densities -/

/-- CDF $\mathrm{P}(T \le y)$ of the coming-down time $T = \sup\{u : \eta(u) = \infty\}$
(line 295). -/
def pureDeathDropCDF (c y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y < 1 then (Real.sqrt (1 + c * y ^ 2) - 1) / ((1 + Real.sqrt (1 + c)) * y)
  else if 1 ≤ y then 1 - 2 / ((1 + Real.sqrt (1 + c)) * y) else 0

/-- Definitional unfolding of `pureDeathDropCDF`. -/
theorem pureDeathDropCDF_def (c y : ℝ) :
    pureDeathDropCDF c y =
      if 0 ≤ y ∧ y < 1 then (Real.sqrt (1 + c * y ^ 2) - 1) / ((1 + Real.sqrt (1 + c)) * y)
      else if 1 ≤ y then 1 - 2 / ((1 + Real.sqrt (1 + c)) * y) else 0 := by rfl

/-- CDF $\mathrm{P}(T_0 \le y)$ of the absorption time $T_0 = \inf\{u : \eta(u) = 0\}$
(line 296). -/
def pureDeathAbsorbCDF (y : ℝ) : ℝ := if 1 ≤ y then (y - 1) / y else 0

/-- Definitional unfolding of `pureDeathAbsorbCDF`. -/
theorem pureDeathAbsorbCDF_def (y : ℝ) :
    pureDeathAbsorbCDF y = if 1 ≤ y then (y - 1) / y else 0 := by rfl

/-- Pareto density $f_0(y) = y^{-2} 1_{\{y > 1\}}$ of the absorption time $T_0$ (line 299). -/
def pureDeathAbsorbPDF (y : ℝ) : ℝ := if 1 < y then 1 / y ^ 2 else 0

/-- Definitional unfolding of `pureDeathAbsorbPDF`. -/
theorem pureDeathAbsorbPDF_def (y : ℝ) :
    pureDeathAbsorbPDF y = if 1 < y then 1 / y ^ 2 else 0 := by rfl

/-- Probability density function $f(y)$ of the coming-down time $T$ (lines 304–310). -/
def pureDeathDropPDF (c y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y < 1 then
    (1 - 1 / Real.sqrt (1 + c * y ^ 2)) / ((1 + Real.sqrt (1 + c)) * y ^ 2)
  else if 1 ≤ y then 2 / ((1 + Real.sqrt (1 + c)) * y ^ 2) else 0

/-- Definitional unfolding of `pureDeathDropPDF`. -/
theorem pureDeathDropPDF_def (c y : ℝ) :
    pureDeathDropPDF c y =
      if 0 ≤ y ∧ y < 1 then
        (1 - 1 / Real.sqrt (1 + c * y ^ 2)) / ((1 + Real.sqrt (1 + c)) * y ^ 2)
      else if 1 ≤ y then 2 / ((1 + Real.sqrt (1 + c)) * y ^ 2) else 0 := by rfl

/-- Agreement of `pureDeathDropCDF` with `pureDeathPGF` at $z = 1$ for $y > 0$ (line 291). -/
theorem pureDeathDropCDF_eq_pureDeathPGF_one (c y : ℝ) (hy : 0 < y) :
    pureDeathDropCDF c y = pureDeathPGF c y 1 := by
  rw [pureDeathPGF_one c y hy, pureDeathDropCDF_def, pureDeathFiniteProb_def]
  by_cases hlt : y < 1 <;> simp [hy, le_of_lt hy, hlt]

/-- Agreement of `pureDeathAbsorbCDF` with `pureDeathPGF` at $z = 0$ (line 291). -/
theorem pureDeathAbsorbCDF_eq_pureDeathPGF_zero (c y : ℝ) :
    pureDeathAbsorbCDF y = pureDeathPGF c y 0 := by
  rw [pureDeathPGF_zero, pureDeathAbsorbCDF_def, pureDeathZeroProb_def]

/-- For $y > 1$, the derivative of `pureDeathAbsorbCDF` is `pureDeathAbsorbPDF y` (line 299). -/
theorem hasDerivAt_pureDeathAbsorbCDF {y : ℝ} (hy : 1 < y) :
    HasDerivAt pureDeathAbsorbCDF (pureDeathAbsorbPDF y) y := by
  have hy_ne : y ≠ 0 := by linarith
  have hEq : pureDeathAbsorbCDF =ᶠ[𝓝 y] fun u ↦ (u - 1) / u := by
    filter_upwards [Ioi_mem_nhds hy] with u hu; simp [pureDeathAbsorbCDF_def, le_of_lt hu]
  have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 y := (hasDerivAt_id y).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ ↦ u) 1 y := hasDerivAt_id y
  refine (((h1.div h2 hy_ne).congr_of_eventuallyEq hEq)).congr_deriv ?_
  simp only [pureDeathAbsorbPDF_def, hy, ↓reduceIte]; ring

/-- When $c = 0$, `pureDeathDropCDF 0 y = pureDeathAbsorbCDF y` (lines 300–301). -/
@[simp]
theorem pureDeathDropCDF_zero (y : ℝ) :
    pureDeathDropCDF 0 y = pureDeathAbsorbCDF y := by
  rw [pureDeathDropCDF_def, pureDeathAbsorbCDF_def]
  by_cases h1 : 0 ≤ y ∧ y < 1
  · simp [h1, not_le.mpr h1.2]
  · by_cases h2 : 1 ≤ y
    · have hy_ne : y ≠ 0 := by linarith
      simp only [h1, ↓reduceIte, h2, add_zero, Real.sqrt_one]; field_simp; ring
    · simp [h1, h2]

/-- For $c \ge 0$ and $y \ge 0$, $\mathrm{P}(T_0 \le y) \le \mathrm{P}(T \le y)$, corresponding to
$T \le T_0$ (line 302). -/
theorem pureDeathAbsorbCDF_le_pureDeathDropCDF {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    pureDeathAbsorbCDF y ≤ pureDeathDropCDF c y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [pureDeathAbsorbCDF_def, pureDeathDropCDF_def]
  · rw [pureDeathAbsorbCDF_def, pureDeathDropCDF_def]
    by_cases hlt : y < 1
    · simp only [not_le.mpr hlt, ↓reduceIte, hy, hlt, and_self]
      have hnum : 0 ≤ Real.sqrt (1 + c * y ^ 2) - 1 := by
        rw [sub_nonneg, Real.one_le_sqrt]; nlinarith [sq_nonneg y]
      exact div_nonneg hnum (by positivity)
    · simp only [not_lt.mp hlt, ↓reduceIte, hy, hlt, and_false]
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have h1 : (y - 1) / y = 1 - 2 / (2 * y) := by field_simp
      rw [h1]; gcongr
      have hsqrt : 1 ≤ Real.sqrt (1 + c) := Real.one_le_sqrt.mpr (by linarith)
      linarith

/-- For $c \ge 0$ and $y \in (0, 1)$, the derivative of `pureDeathDropCDF c` at $y$ is
`pureDeathDropPDF c y` (line 306). -/
theorem hasDerivAt_pureDeathDropCDF_of_mem_Ioo {c y : ℝ}
    (hc : 0 ≤ c) (hy₀ : 0 < y) (hy₁ : y < 1) :
    HasDerivAt (pureDeathDropCDF c) (pureDeathDropPDF c y) y := by
  have hy_ne : y ≠ 0 := ne_of_gt hy₀
  have hrad_pos : 0 < 1 + c * y ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + c * y ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
  have hA_ne : 1 + Real.sqrt (1 + c) ≠ 0 := by positivity
  have hEq : pureDeathDropCDF c =ᶠ[𝓝 y] fun u ↦
      (Real.sqrt (1 + c * u ^ 2) - 1) / ((1 + Real.sqrt (1 + c)) * u) := by
    filter_upwards [Ioo_mem_nhds hy₀ hy₁] with u hu
    rw [Set.mem_Ioo] at hu; simp [pureDeathDropCDF_def, le_of_lt hu.1, hu.2]
  have hpoly : HasDerivAt (fun u : ℝ ↦ 1 + c * u ^ 2) (c * (2 * y ^ (2 - 1))) y :=
    ((hasDerivAt_pow 2 y).const_mul c).const_add 1
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + c * u ^ 2) - 1)
      (c * (2 * y ^ (2 - 1)) / (2 * Real.sqrt (1 + c * y ^ 2))) y :=
    (hpoly.sqrt (ne_of_gt hrad_pos)).sub_const 1
  have hden : HasDerivAt (fun u : ℝ ↦ (1 + Real.sqrt (1 + c)) * u)
      ((1 + Real.sqrt (1 + c)) * 1) y := (hasDerivAt_id y).const_mul (1 + Real.sqrt (1 + c))
  refine ((hsqrt.div hden (mul_ne_zero hA_ne hy_ne)).congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [pureDeathDropPDF_def]
  simp only [le_of_lt hy₀, hy₁, and_self, ↓reduceIte, mul_one]
  have hsq : Real.sqrt (1 + c * y ^ 2) * Real.sqrt (1 + c * y ^ 2) = 1 + c * y ^ 2 :=
    Real.mul_self_sqrt (le_of_lt hrad_pos)
  field_simp; norm_num; linear_combination -hsq

/-- For $y > 1$, the derivative of `pureDeathDropCDF c` at $y$ is `pureDeathDropPDF c y`
(line 308). -/
theorem hasDerivAt_pureDeathDropCDF_of_gt_one {c y : ℝ} (hy : 1 < y) :
    HasDerivAt (pureDeathDropCDF c) (pureDeathDropPDF c y) y := by
  have hy_ne : y ≠ 0 := by linarith
  have hA_ne : 1 + Real.sqrt (1 + c) ≠ 0 := by positivity
  have hEq : pureDeathDropCDF c =ᶠ[𝓝 y] fun u ↦ 1 - 2 / ((1 + Real.sqrt (1 + c)) * u) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    simp [pureDeathDropCDF_def, not_lt.mpr (le_of_lt hu), le_of_lt hu]
  have hden : HasDerivAt (fun u : ℝ ↦ (1 + Real.sqrt (1 + c)) * u)
      ((1 + Real.sqrt (1 + c)) * 1) y := (hasDerivAt_id y).const_mul (1 + Real.sqrt (1 + c))
  have hquot := ((hasDerivAt_const y (2 : ℝ)).div hden (mul_ne_zero hA_ne hy_ne)).const_sub 1
  refine (hquot.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [pureDeathDropPDF_def]
  simp only [not_lt.mpr (le_of_lt hy), and_false, ↓reduceIte, le_of_lt hy, mul_one]
  field_simp; ring

/-- Left limit $f(1-) = \lim_{y \to 1^-} f(y) =
\frac{1 - (1 + c)^{-1/2}}{1 + \sqrt{1 + c}}$ of `pureDeathDropPDF c` at $y = 1$ (line 312). -/
theorem tendsto_pureDeathDropPDF_nhdsLT_one {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (pureDeathDropPDF c) (𝓝[<] 1)
      (𝓝 ((1 - 1 / Real.sqrt (1 + c)) / (1 + Real.sqrt (1 + c)))) := by
  let g : ℝ → ℝ := fun y ↦
    (1 - 1 / Real.sqrt (1 + c * y ^ 2)) / ((1 + Real.sqrt (1 + c)) * y ^ 2)
  have hEq : pureDeathDropPDF c =ᶠ[𝓝[<] 1] g := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with y hy
    rw [Set.mem_Ioo] at hy; simp [pureDeathDropPDF_def, le_of_lt hy.1, hy.2, g]
  rw [tendsto_congr' hEq]
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.div ?_ (by fun_prop) (by positivity)
    exact continuousAt_const.sub (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity))
  have hg1 : g 1 = (1 - 1 / Real.sqrt (1 + c)) / (1 + Real.sqrt (1 + c)) := by simp [g]
  simpa [hg1] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Jump size of `pureDeathDropPDF c` at $y = 1$:
$f(1) - f(1-) = (1 + c)^{-1/2}$ for $c \ge 0$ (line 312). -/
theorem pureDeathDropPDF_jump_at_one {c : ℝ} (hc : 0 ≤ c) :
    pureDeathDropPDF c 1 - (1 - 1 / Real.sqrt (1 + c)) / (1 + Real.sqrt (1 + c)) =
      1 / Real.sqrt (1 + c) := by
  rw [pureDeathDropPDF_def]
  simp only [le_refl, lt_self_iff_false, and_false, ↓reduceIte, one_pow, mul_one]
  have hsqrt_ne : Real.sqrt (1 + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hA_ne : 1 + Real.sqrt (1 + c) ≠ 0 := by positivity
  field_simp; ring

/-- Asymptotic jump ratio $\frac{f(1-)}{f(1)} \to \frac{1}{2}$ as $c \to \infty$ (line 313). -/
theorem tendsto_pureDeathDropPDF_ratio_atTop :
    Tendsto (fun c : ℝ ↦
        ((1 - 1 / Real.sqrt (1 + c)) / (1 + Real.sqrt (1 + c))) / (pureDeathDropPDF c 1))
      atTop (𝓝 (1 / 2)) := by
  have hEq : (fun c : ℝ ↦
        ((1 - 1 / Real.sqrt (1 + c)) / (1 + Real.sqrt (1 + c))) /
          (pureDeathDropPDF c 1)) =ᶠ[atTop]
      fun c : ℝ ↦ (1 - 1 / Real.sqrt (1 + c)) / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c _
    rw [pureDeathDropPDF_def]
    simp only [le_refl, lt_self_iff_false, and_false, ↓reduceIte, one_pow, mul_one]
    have hA_ne : 1 + Real.sqrt (1 + c) ≠ 0 := by positivity
    exact div_div_div_cancel_right₀ hA_ne _ _
  rw [tendsto_congr' hEq]
  have hsqrt_top : Tendsto (fun c : ℝ ↦ Real.sqrt (1 + c)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hinv : Tendsto (fun c : ℝ ↦ 1 / Real.sqrt (1 + c)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_top
  have hnum : Tendsto (fun c : ℝ ↦ 1 - 1 / Real.sqrt (1 + c)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  simp only [sub_zero] at hnum
  exact hnum.div_const 2

end Papers.arxiv_2111_04274
