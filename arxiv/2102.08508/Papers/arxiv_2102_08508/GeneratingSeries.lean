module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2102_08508.Sequences

/-!
# Multivariate Generating Series, Diagonal Truncation, and Laurent Substitutions

This module defines the multivariate formal power series generating functions, coordinate
substitutions, upper diagonal truncation operator $\mathrm{D}^{t,x}$, and Laurent-series
variable-inversion homomorphisms for Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian
numbers and ballot permutations* (`arXiv:2102.08508v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».fin2`, `Papers.«arxiv-2102.08508».fin3`,
  `Papers.«arxiv-2102.08508».fin4`: multi-index constructors on `Fin 2 →₀ ℕ`, `Fin 3 →₀ ℕ`, and
  `Fin 4 →₀ ℕ`.
* `Papers.«arxiv-2102.08508».eulerianFullGF`, `Papers.«arxiv-2102.08508».eulerianGF`,
  `Papers.«arxiv-2102.08508».ballotEulerianGF`, `Papers.«arxiv-2102.08508».refinedEulerianGF`,
  `Papers.«arxiv-2102.08508».hatSymmRefinedGF`, `Papers.«arxiv-2102.08508».oddSymmRefinedGF`,
  `Papers.«arxiv-2102.08508».factorEulerianGF`, `Papers.«arxiv-2102.08508».ballotFactorGF`,
  `Papers.«arxiv-2102.08508».oddCycleSingleGF`, `Papers.«arxiv-2102.08508».oddCycleFullGF`:
  all multivariate generating functions of Section 1.
* `Papers.«arxiv-2102.08508».substTXAddXY`, `Papers.«arxiv-2102.08508».substTNegXY`,
  `Papers.«arxiv-2102.08508».substTXZ`: coordinate substitution families $(t, x + x y)$,
  $(t, -x, y)$, and $(t, x, z)$.
* `Papers.«arxiv-2102.08508».diagonalUpperOp`: upper diagonal truncation $\mathrm{D}^{t,x}$
  retaining monomials $t^d x^n \cdots$ with $2 d < n$.
* `Papers.«arxiv-2102.08508».toLaurentFirstVar`,
  `Papers.«arxiv-2102.08508».laurentFlipFirstVar`, `Papers.«arxiv-2102.08508».flipTX`,
  `Papers.«arxiv-2102.08508».shiftFlipTX`, `Papers.«arxiv-2102.08508».toLaurentVar2`,
  `Papers.«arxiv-2102.08508».toLaurentVar2Of4`, `Papers.«arxiv-2102.08508».laurentSubstXYZInvY`,
  `Papers.«arxiv-2102.08508».evalXYZInvY`: injective Laurent embeddings and ring homomorphisms
  implementing $(t, x) \mapsto (1/t, t x)$ and $(t, x, y) \mapsto (t, x y z, 1/y)$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 187–278, and
  Section 2, lines 394–432): exponential generating functions $A(t,x)$, $B(t,x)$, $A(t,x,y)$,
  $\hat{U}(t,x,y)$, $U(t,x,y)$, $E(t,x,y)$, $B(t,x,y)$, $P(t,x,y)$, $P(t,x,y,z)$, operator
  $\mathrm{D}^{t,x}$, and Laurent substitutions.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries
open scoped LaurentPolynomial

/-! ### 1. Multi-index constructors on `Fin 2 →₀ ℕ`, `Fin 3 →₀ ℕ`, and `Fin 4 →₀ ℕ` -/

section MultiIndices

/-- Two-variable multi-index `single 0 d + single 1 n` on `Fin 2 →₀ ℕ`, representing $t^d x^n$. -/
noncomputable def fin2 (d n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 d + Finsupp.single 1 n

theorem fin2_def (d n : ℕ) : fin2 d n = Finsupp.single 0 d + Finsupp.single 1 n := by rfl

@[simp, grind =] theorem fin2_apply_zero (d n : ℕ) : fin2 d n 0 = d := by simp [fin2_def]
@[simp, grind =] theorem fin2_apply_one (d n : ℕ) : fin2 d n 1 = n := by simp [fin2_def]
@[simp, grind =] theorem fin2_zero : fin2 0 0 = 0 := by simp [fin2_def]

theorem fin2_add (d₁ n₁ d₂ n₂ : ℕ) : fin2 d₁ n₁ + fin2 d₂ n₂ = fin2 (d₁ + d₂) (n₁ + n₂) := by
  ext i; fin_cases i <;> simp

@[simp] theorem fin2_inj {d₁ n₁ d₂ n₂ : ℕ} : fin2 d₁ n₁ = fin2 d₂ n₂ ↔ d₁ = d₂ ∧ n₁ = n₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩,
    fun ⟨hd, hn⟩ ↦ by rw [hd, hn]⟩

@[simp] theorem fin2_eq_zero_iff {d n : ℕ} : fin2 d n = 0 ↔ d = 0 ∧ n = 0 := by
  rw [← fin2_zero, fin2_inj]

theorem eq_fin2 (m : Fin 2 →₀ ℕ) : m = fin2 (m 0) (m 1) := by ext i; fin_cases i <;> simp

theorem cons_single_zero_eq_fin2 (d n : ℕ) :
    Finsupp.cons d (Finsupp.single (0 : Fin 1) n) = fin2 d n := by
  ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rw [Finsupp.cons_succ]; fin_cases j; simp

/-- Three-variable multi-index `single 0 d + single 1 n + single 2 j` on `Fin 3 →₀ ℕ`,
representing $t^d x^n y^j$. -/
noncomputable def fin3 (d n j : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 d + Finsupp.single 1 n + Finsupp.single 2 j

theorem fin3_def (d n j : ℕ) :
    fin3 d n j = Finsupp.single 0 d + Finsupp.single 1 n + Finsupp.single 2 j := by rfl

@[simp, grind =] theorem fin3_apply_zero (d n j : ℕ) : fin3 d n j 0 = d := by simp [fin3_def]
@[simp, grind =] theorem fin3_apply_one (d n j : ℕ) : fin3 d n j 1 = n := by simp [fin3_def]
@[simp, grind =] theorem fin3_apply_two (d n j : ℕ) : fin3 d n j 2 = j := by
  rw [fin3_def, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add, zero_add]

@[simp, grind =] theorem fin3_zero : fin3 0 0 0 = 0 := by simp [fin3_def]

theorem fin3_add (d₁ n₁ j₁ d₂ n₂ j₂ : ℕ) :
    fin3 d₁ n₁ j₁ + fin3 d₂ n₂ j₂ = fin3 (d₁ + d₂) (n₁ + n₂) (j₁ + j₂) := by
  ext i; fin_cases i <;> simp

@[simp] theorem fin3_inj {d₁ n₁ j₁ d₂ n₂ j₂ : ℕ} :
    fin3 d₁ n₁ j₁ = fin3 d₂ n₂ j₂ ↔ d₁ = d₂ ∧ n₁ = n₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1,
      by simpa using DFunLike.congr_fun h 2⟩, fun ⟨hd, hn, hj⟩ ↦ by rw [hd, hn, hj]⟩

@[simp] theorem fin3_eq_zero_iff {d n j : ℕ} : fin3 d n j = 0 ↔ d = 0 ∧ n = 0 ∧ j = 0 := by
  rw [← fin3_zero, fin3_inj]

theorem eq_fin3 (m : Fin 3 →₀ ℕ) : m = fin3 (m 0) (m 1) (m 2) := by ext i; fin_cases i <;> simp

theorem cons_fin2_eq_fin3 (d n j : ℕ) : Finsupp.cons d (fin2 n j) = fin3 d n j := by
  ext i; refine Fin.cases (by simp) (fun s ↦ ?_) i; rw [Finsupp.cons_succ]; fin_cases s <;> simp

/-- Four-variable multi-index `single 0 d + single 1 n + single 2 i + single 3 j` on `Fin 4 →₀ ℕ`,
representing $t^d x^n y^i z^j$. -/
noncomputable def fin4 (d n i j : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 d + Finsupp.single 1 n + Finsupp.single 2 i + Finsupp.single 3 j

theorem fin4_def (d n i j : ℕ) :
    fin4 d n i j =
      Finsupp.single 0 d + Finsupp.single 1 n + Finsupp.single 2 i + Finsupp.single 3 j := by rfl

@[simp, grind =] theorem fin4_apply_zero (d n i j : ℕ) : fin4 d n i j 0 = d := by simp [fin4_def]
@[simp, grind =] theorem fin4_apply_one (d n i j : ℕ) : fin4 d n i j 1 = n := by simp [fin4_def]
@[simp, grind =] theorem fin4_apply_two (d n i j : ℕ) : fin4 d n i j 2 = i := by
  rw [fin4_def, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
  omega

@[simp, grind =] theorem fin4_apply_three (d n i j : ℕ) : fin4 d n i j 3 = j := by
  rw [fin4_def, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]
  omega

@[simp, grind =] theorem fin4_zero : fin4 0 0 0 0 = 0 := by simp [fin4_def]

theorem fin4_add (d₁ n₁ i₁ j₁ d₂ n₂ i₂ j₂ : ℕ) :
    fin4 d₁ n₁ i₁ j₁ + fin4 d₂ n₂ i₂ j₂ = fin4 (d₁ + d₂) (n₁ + n₂) (i₁ + i₂) (j₁ + j₂) := by
  ext s; fin_cases s <;> simp

@[simp] theorem fin4_inj {d₁ n₁ i₁ j₁ d₂ n₂ i₂ j₂ : ℕ} :
    fin4 d₁ n₁ i₁ j₁ = fin4 d₂ n₂ i₂ j₂ ↔ d₁ = d₂ ∧ n₁ = n₂ ∧ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1,
      by simpa using DFunLike.congr_fun h 2, by simpa using DFunLike.congr_fun h 3⟩,
    fun ⟨hd, hn, hi, hj⟩ ↦ by rw [hd, hn, hi, hj]⟩

@[simp] theorem fin4_eq_zero_iff {d n i j : ℕ} :
    fin4 d n i j = 0 ↔ d = 0 ∧ n = 0 ∧ i = 0 ∧ j = 0 := by rw [← fin4_zero, fin4_inj]

theorem eq_fin4 (m : Fin 4 →₀ ℕ) : m = fin4 (m 0) (m 1) (m 2) (m 3) := by
  ext s; fin_cases s <;> simp

theorem cons_fin3_eq_fin4 (d n i j : ℕ) : Finsupp.cons d (fin3 n i j) = fin4 d n i j := by
  ext s; refine Fin.cases (by simp) (fun t ↦ ?_) s; rw [Finsupp.cons_succ]; fin_cases t <;> simp

end MultiIndices

/-! ### 2. Multivariate exponential generating functions -/

section GeneratingFunctions

variable (R : Type*) [Semiring R] [Algebra ℚ R]

/-- Full Eulerian exponential generating function
$\sum_{n \ge 0} A_n(t) x^n / n! = \sum_{n, d} A(n, d) t^d x^n / n!$. -/
noncomputable def eulerianFullGF : MvPowerSeries (Fin 2) R :=
  fun m ↦ algebraMap ℚ R ((eulerianSeq (m 1) (m 0) : ℚ) / (m 1).factorial)

@[simp, grind =] theorem coeff_eulerianFullGF (d n : ℕ) :
    coeff (fin2 d n) (eulerianFullGF R) =
      algebraMap ℚ R ((eulerianSeq n d : ℚ) / n.factorial) := by
  rw [coeff_apply]; simp [eulerianFullGF]

/-- Exponential Eulerian generating function
$A(t, x) = \sum_{n \ge 1, d} A(n, d) t^d x^n / n!$. -/
noncomputable def eulerianGF : MvPowerSeries (Fin 2) R := fun m ↦ if 1 ≤ m 1 then
  algebraMap ℚ R ((eulerianSeq (m 1) (m 0) : ℚ) / (m 1).factorial) else 0

@[simp, grind =] theorem coeff_eulerianGF (d n : ℕ) :
    coeff (fin2 d n) (eulerianGF R) = if 1 ≤ n then
      algebraMap ℚ R ((eulerianSeq n d : ℚ) / n.factorial) else 0 := by
  rw [coeff_apply]; simp [eulerianGF]

@[simp] theorem constantCoeff_eulerianGF : constantCoeff (eulerianGF R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_eulerianGF]
  simp

theorem eulerianFullGF_eq_one_add_eulerianGF : eulerianFullGF R = 1 + eulerianGF R := by
  ext m
  rw [eq_fin2 m, map_add, coeff_eulerianFullGF, coeff_eulerianGF, coeff_one]
  rcases eq_or_ne (m 1) 0 with hn | hn
  · rcases eq_or_ne (m 0) 0 with hd | hd
    · simp [hn, hd]
    · simp [hn, hd, eulerianSeq_zero_of_ne_zero (Int.natCast_ne_zero.mpr hd)]
  · have hpos : 1 ≤ m 1 := by omega
    simp [hpos, hn]

/-- Exponential ballot Eulerian generating function $B(t, x) = \sum_{n, d} b(n, d) t^d x^n / n!$. -/
noncomputable def ballotEulerianGF : MvPowerSeries (Fin 2) R :=
  fun m ↦ algebraMap ℚ R ((ballotEulerian (m 1) (m 0) : ℚ) / (m 1).factorial)

@[simp, grind =] theorem coeff_ballotEulerianGF (d n : ℕ) :
    coeff (fin2 d n) (ballotEulerianGF R) =
      algebraMap ℚ R ((ballotEulerian n d : ℚ) / n.factorial) := by
  rw [coeff_apply]; simp [ballotEulerianGF]

@[simp] theorem constantCoeff_ballotEulerianGF : constantCoeff (ballotEulerianGF R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_ballotEulerianGF]
  simp

/-- Refined Eulerian generating function
$A(t, x, y) = \sum_{n, d} \sum_{j=1}^n A(n, d, j) t^d x^n y^j / ((j - 1)! (n - j)!)$. -/
noncomputable def refinedEulerianGF : MvPowerSeries (Fin 3) R := fun m ↦ if 1 ≤ m 2 ∧ m 2 ≤ m 1 then
  algebraMap ℚ R ((refinedEulerian (m 1) (m 0) (m 2) : ℚ) /
    (((m 2 - 1).factorial * (m 1 - m 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_refinedEulerianGF (d n j : ℕ) :
    coeff (fin3 d n j) (refinedEulerianGF R) = if 1 ≤ j ∧ j ≤ n then
      algebraMap ℚ R ((refinedEulerian n d j : ℚ) /
        (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [refinedEulerianGF]

/-- Symmetrized refined Eulerian generating function
$\hat{U}(t, x, y) = \sum_{n, d} \sum_{j=1}^n U(n, d, j) t^d x^n y^j / ((j - 1)! (n - j)!)$. -/
noncomputable def hatSymmRefinedGF : MvPowerSeries (Fin 3) R := fun m ↦ if 1 ≤ m 2 ∧ m 2 ≤ m 1 then
  algebraMap ℚ R ((symmRefinedEulerian (m 1) (m 0) (m 2) : ℚ) /
    (((m 2 - 1).factorial * (m 1 - m 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_hatSymmRefinedGF (d n j : ℕ) :
    coeff (fin3 d n j) (hatSymmRefinedGF R) = if 1 ≤ j ∧ j ≤ n then
      algebraMap ℚ R ((symmRefinedEulerian n d j : ℚ) /
        (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [hatSymmRefinedGF]

/-- Odd-order upper-half symmetrized refined Eulerian generating function
$U(t, x, y) = \sum_{n\text{ odd}, j} \sum_{2d < n} U(n, d, j) t^d x^n y^j / ((j - 1)! (n - j)!)$. -/
noncomputable def oddSymmRefinedGF : MvPowerSeries (Fin 3) R :=
  fun m ↦ if Odd (m 1) ∧ 1 ≤ m 2 ∧ m 2 ≤ m 1 ∧ 2 * m 0 < m 1 then
    algebraMap ℚ R ((symmRefinedEulerian (m 1) (m 0) (m 2) : ℚ) /
      (((m 2 - 1).factorial * (m 1 - m 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_oddSymmRefinedGF (d n j : ℕ) :
    coeff (fin3 d n j) (oddSymmRefinedGF R) =
      if Odd n ∧ 1 ≤ j ∧ j ≤ n ∧ 2 * d < n then
        algebraMap ℚ R ((symmRefinedEulerian n d j : ℚ) /
          (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [oddSymmRefinedGF]

/-- Factor Eulerian generating function
$E(t, x, y) = \sum_{n, d} \sum_{j=2}^{n-1} E(n, d, j) t^d x^n y^j / ((n - j - 1)! (j - 2)!)$. -/
noncomputable def factorEulerianGF : MvPowerSeries (Fin 3) R :=
  fun m ↦ if 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1 then
    algebraMap ℚ R ((factorEulerian (m 1) (m 0) (m 2) : ℚ) /
      (((m 1 - m 2 - 1).factorial * (m 2 - 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_factorEulerianGF (d n j : ℕ) :
    coeff (fin3 d n j) (factorEulerianGF R) = if 2 ≤ j ∧ j + 1 ≤ n then
      algebraMap ℚ R ((factorEulerian n d j : ℚ) /
        (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [factorEulerianGF]

/-- Ballot factor generating function
$B(t, x, y) = \sum_{n, d} \sum_{j=2}^{n-1} b(n, d, j) t^d x^n y^j / ((n - j - 1)! (j - 2)!)$. -/
noncomputable def ballotFactorGF : MvPowerSeries (Fin 3) R :=
  fun m ↦ if 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1 then
    algebraMap ℚ R ((symmBallotFactor (m 1) (m 0) (m 2) : ℚ) /
      (((m 1 - m 2 - 1).factorial * (m 2 - 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_ballotFactorGF (d n j : ℕ) :
    coeff (fin3 d n j) (ballotFactorGF R) = if 2 ≤ j ∧ j + 1 ≤ n then
      algebraMap ℚ R ((symmBallotFactor n d j : ℚ) /
        (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [ballotFactorGF]

/-- Odd-order single-index cyclic factor generating function
$P(t, x, y) = \sum_{n, d} \sum_{j=2}^{n-1} p_{n,d}(1, j) t^d x^n y^j / ((j - 2)! (n - j - 1)!)$. -/
noncomputable def oddCycleSingleGF : MvPowerSeries (Fin 3) R :=
  fun m ↦ if 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1 then
    algebraMap ℚ R ((oddCycleFactorCount (m 1) (m 0) 1 (m 2) : ℚ) /
      (((m 2 - 2).factorial * (m 1 - m 2 - 1).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_oddCycleSingleGF (d n j : ℕ) :
    coeff (fin3 d n j) (oddCycleSingleGF R) = if 2 ≤ j ∧ j + 1 ≤ n then
      algebraMap ℚ R ((oddCycleFactorCount n d 1 j : ℚ) /
        (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [oddCycleSingleGF]

/-- Four-variable odd-order cyclic factor generating function
$P(t, x, y, z) = \sum_{n, d} \sum_{1 \le i < j \le n - 1} 2 p_{n,d}(i, j) t^d x^n y^i z^j /
((j - i - 1)! (n - j + i - 2)!)$. -/
noncomputable def oddCycleFullGF : MvPowerSeries (Fin 4) R :=
  fun m ↦ if 1 ≤ m 2 ∧ m 2 < m 3 ∧ m 3 + 1 ≤ m 1 then
    algebraMap ℚ R (((2 * oddCycleFactorCount (m 1) (m 0) (m 2) (m 3) : ℕ) : ℚ) /
      (((m 3 - m 2 - 1).factorial * (m 1 + m 2 - m 3 - 2).factorial : ℕ) : ℚ)) else 0

@[simp, grind =] theorem coeff_oddCycleFullGF (d n i j : ℕ) :
    coeff (fin4 d n i j) (oddCycleFullGF R) = if 1 ≤ i ∧ i < j ∧ j + 1 ≤ n then
      algebraMap ℚ R (((2 * oddCycleFactorCount n d i j : ℕ) : ℚ) /
        (((j - i - 1).factorial * (n + i - j - 2).factorial : ℕ) : ℚ)) else 0 := by
  rw [coeff_apply]; simp [oddCycleFullGF]

end GeneratingFunctions

/-! ### 3. Coordinate substitutions, diagonal truncation $\mathrm{D}^{t,x}$, and Laurent bridges -/

section SubstitutionsAndLaurent

/-- Substitution family $(t, x) \mapsto (t, x + x y)$ from `Fin 2` into
`MvPowerSeries (Fin 3) R`. -/
noncomputable def substTXAddXY (R : Type*) [CommRing R] : Fin 2 → MvPowerSeries (Fin 3) R :=
  ![X 0, X 1 + X 1 * X 2]

theorem substTXAddXY_def (R : Type*) [CommRing R] :
    substTXAddXY R = ![X 0, X 1 + X 1 * X 2] := by rfl

@[simp] theorem substTXAddXY_zero (R : Type*) [CommRing R] : substTXAddXY R 0 = X 0 := by rfl

@[simp] theorem substTXAddXY_one (R : Type*) [CommRing R] :
    substTXAddXY R 1 = X 1 + X 1 * X 2 := by rfl

theorem hasSubst_substTXAddXY (R : Type*) [CommRing R] : HasSubst (substTXAddXY R) where
  const_coeff s := by fin_cases s <;> simp
  coeff_zero _ := Set.toFinite _

/-- Substitution family $(t, x, y) \mapsto (t, -x, y)$ on `MvPowerSeries (Fin 3) R`. -/
noncomputable def substTNegXY (R : Type*) [CommRing R] : Fin 3 → MvPowerSeries (Fin 3) R :=
  ![X 0, -X 1, X 2]

theorem substTNegXY_def (R : Type*) [CommRing R] :
    substTNegXY R = ![X 0, -X 1, X 2] := by rfl

@[simp] theorem substTNegXY_zero (R : Type*) [CommRing R] : substTNegXY R 0 = X 0 := by rfl
@[simp] theorem substTNegXY_one (R : Type*) [CommRing R] : substTNegXY R 1 = -X 1 := by rfl
@[simp] theorem substTNegXY_two (R : Type*) [CommRing R] : substTNegXY R 2 = X 2 := by rfl

theorem hasSubst_substTNegXY (R : Type*) [CommRing R] : HasSubst (substTNegXY R) where
  const_coeff s := by fin_cases s <;> simp
  coeff_zero _ := Set.toFinite _

/-- Substitution family $(t, x, u) \mapsto (t, x, z)$ from `Fin 3` into
`MvPowerSeries (Fin 4) R`. -/
noncomputable def substTXZ (R : Type*) [CommRing R] : Fin 3 → MvPowerSeries (Fin 4) R :=
  ![X 0, X 1, X 3]

theorem substTXZ_def (R : Type*) [CommRing R] :
    substTXZ R = ![X 0, X 1, X 3] := by rfl

@[simp] theorem substTXZ_zero (R : Type*) [CommRing R] : substTXZ R 0 = X 0 := by rfl
@[simp] theorem substTXZ_one (R : Type*) [CommRing R] : substTXZ R 1 = X 1 := by rfl
@[simp] theorem substTXZ_two (R : Type*) [CommRing R] : substTXZ R 2 = X 3 := by rfl

theorem hasSubst_substTXZ (R : Type*) [CommRing R] : HasSubst (substTXZ R) where
  const_coeff s := by fin_cases s <;> simp
  coeff_zero _ := Set.toFinite _

private def diagonalUpper {k : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (k + 2)) R) : MvPowerSeries (Fin (k + 2)) R :=
  fun m ↦ if 2 * m 0 < m 1 then coeff m F else 0

private lemma coeff_diagonalUpper {k : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (k + 2)) R) (m : Fin (k + 2) →₀ ℕ) :
    coeff m (diagonalUpper F) = if 2 * m 0 < m 1 then coeff m F else 0 := rfl

/-- Upper diagonal truncation operator $\mathrm{D}^{t,x}$, retaining monomials $t^d x^n \cdots$
with $2 d < n$ (equivalently $d \le (n - 1) / 2$). -/
noncomputable def diagonalUpperOp {k : ℕ} (R : Type*) [Semiring R] :
    MvPowerSeries (Fin (k + 2)) R →ₗ[R] MvPowerSeries (Fin (k + 2)) R where
  toFun := diagonalUpper
  map_add' F G := MvPowerSeries.ext fun m ↦ by
    simp only [map_add, coeff_diagonalUpper]; split_ifs <;> simp
  map_smul' r F := MvPowerSeries.ext fun m ↦ by
    simp only [map_smul, RingHom.id_apply, coeff_diagonalUpper]; split_ifs <;> simp

@[simp, grind =] theorem coeff_diagonalUpperOp {k : ℕ} (R : Type*) [Semiring R]
    (m : Fin (k + 2) →₀ ℕ) (F : MvPowerSeries (Fin (k + 2)) R) :
    coeff m (diagonalUpperOp R F) = if 2 * m 0 < m 1 then coeff m F else 0 := by rfl

@[simp] theorem diagonalUpperOp_idem {k : ℕ} (R : Type*) [Semiring R]
    (F : MvPowerSeries (Fin (k + 2)) R) :
    diagonalUpperOp R (diagonalUpperOp R F) = diagonalUpperOp R F :=
  MvPowerSeries.ext fun m ↦ by simp only [coeff_diagonalUpperOp]; split_ifs <;> rfl

@[simp] theorem diagonalUpperOp_oddSymmRefinedGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    diagonalUpperOp R (oddSymmRefinedGF R) = oddSymmRefinedGF R :=
  MvPowerSeries.ext fun m ↦ by
    rw [eq_fin3 m, coeff_diagonalUpperOp, coeff_oddSymmRefinedGF, fin3_apply_zero, fin3_apply_one]
    split_ifs <;> first | rfl | omega

@[simp] theorem diagonalUpperOp_ballotFactorGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    diagonalUpperOp R (ballotFactorGF R) = ballotFactorGF R :=
  MvPowerSeries.ext fun m ↦ by
    rw [eq_fin3 m, coeff_diagonalUpperOp, coeff_ballotFactorGF, fin3_apply_zero, fin3_apply_one]
    split_ifs with hlt hb
    · rfl
    · rfl
    · rw [symmBallotFactor_eq_zero_of_not_bounds (by omega)]; simp
    · rfl

@[simp] theorem diagonalUpperOp_oddCycleSingleGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    diagonalUpperOp R (oddCycleSingleGF R) = oddCycleSingleGF R :=
  MvPowerSeries.ext fun m ↦ by
    rw [eq_fin3 m, coeff_diagonalUpperOp, coeff_oddCycleSingleGF, fin3_apply_zero, fin3_apply_one]
    split_ifs with hlt hb
    · rfl
    · rfl
    · rw [oddCycleFactorCount_eq_zero_of_not_bounds (by omega)]; simp
    · rfl

/-- Predicate that `F : MvPowerSeries (Fin (k + 1)) R` has finitely many powers of variable `0`
($t$) at every fixed multi-index `m'` in the remaining variables. -/
def HasPolynomialFirstVar {k : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (k + 1)) R) : Prop :=
  ∀ m' : Fin k →₀ ℕ, {d : ℕ | coeff (Finsupp.cons d m') F ≠ 0}.Finite

theorem hasPolynomialFirstVar_def {k : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (k + 1)) R) :
    HasPolynomialFirstVar F ↔
      ∀ m' : Fin k →₀ ℕ, {d : ℕ | coeff (Finsupp.cons d m') F ≠ 0}.Finite := by rfl

theorem hasPolynomialFirstVar_of_le {r : ℕ} {R : Type*} [Semiring R]
    {F : MvPowerSeries (Fin (r + 2)) R} (h : ∀ m, coeff m F ≠ 0 → m 0 ≤ m 1) :
    HasPolynomialFirstVar F := fun m' ↦
  (Finset.finite_toSet (Finset.Iic (m' 0))).subset fun d hd ↦ by
    have hle : (Finsupp.cons d m') 0 ≤ (Finsupp.cons d m') (Fin.succ 0) := h (Finsupp.cons d m') hd
    rw [Finsupp.cons_zero, Finsupp.cons_succ] at hle
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hle)

private lemma laurent_sum_coeff {R : Type*} [Semiring R] {S : Set ℕ} (hS : S.Finite)
    (g : ℕ → R) (hg : ∀ d, g d ≠ 0 → d ∈ S) (z : ℤ) :
    (∑ d ∈ hS.toFinset, LaurentPolynomial.C (g d) * LaurentPolynomial.T (d : ℤ)).coeff z =
      if 0 ≤ z then g z.toNat else 0 := by
  classical
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  split_ifs with hz
  · lift z to ℕ using hz
    rw [Int.toNat_natCast]
    simp only [Nat.cast_inj, Finset.sum_ite_eq', hS.mem_toFinset]
    split_ifs with hmem
    · rfl
    · symm; by_contra hne; exact hmem (hg z hne)
  · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega

/-- Embed `F : MvPowerSeries (Fin (k + 1)) R` (with polynomial slices in variable `0`) into
`MvPowerSeries (Fin k) R[T;T⁻¹]` with `T` representing variable `0` ($t$). -/
noncomputable def toLaurentFirstVar {k : ℕ} {R : Type*} [Semiring R]
    {F : MvPowerSeries (Fin (k + 1)) R} (hF : HasPolynomialFirstVar F) :
    MvPowerSeries (Fin k) R[T;T⁻¹] :=
  fun m' ↦ ∑ d ∈ (hF m').toFinset,
    LaurentPolynomial.C (coeff (Finsupp.cons d m') F) * LaurentPolynomial.T (d : ℤ)

@[simp, grind =] theorem coeff_toLaurentFirstVar {k : ℕ} {R : Type*} [Semiring R]
    {F : MvPowerSeries (Fin (k + 1)) R} (hF : HasPolynomialFirstVar F)
    (m' : Fin k →₀ ℕ) (z : ℤ) :
    (coeff m' (toLaurentFirstVar hF)).coeff z =
      if 0 ≤ z then coeff (Finsupp.cons z.toNat m') F else 0 :=
  laurent_sum_coeff (hF m') (fun d ↦ coeff (Finsupp.cons d m') F) (fun _ h ↦ h) z

theorem toLaurentFirstVar_inj {k : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (k + 1)) R}
    (hF : HasPolynomialFirstVar F) (hG : HasPolynomialFirstVar G) :
    toLaurentFirstVar hF = toLaurentFirstVar hG ↔ F = G := by
  refine ⟨fun h ↦ MvPowerSeries.ext fun m ↦ ?_, fun h ↦ by subst h; ext m' z; simp⟩
  have hz := congr_arg (fun L ↦ (coeff (Finsupp.tail m) L).coeff (m 0 : ℤ)) h
  simpa [Finsupp.cons_tail] using hz

private noncomputable def laurentFlip {r : ℕ} {R : Type*} [CommSemiring R]
    (L : MvPowerSeries (Fin (r + 1)) R[T;T⁻¹]) : MvPowerSeries (Fin (r + 1)) R[T;T⁻¹] :=
  fun m' ↦ LaurentPolynomial.invert (coeff m' L) * LaurentPolynomial.T (m' 0 : ℤ)

private lemma coeff_laurentFlip {r : ℕ} {R : Type*} [CommSemiring R]
    (L : MvPowerSeries (Fin (r + 1)) R[T;T⁻¹]) (m' : Fin (r + 1) →₀ ℕ) :
    coeff m' (laurentFlip L) =
      LaurentPolynomial.invert (coeff m' L) * LaurentPolynomial.T (m' 0 : ℤ) := rfl

private lemma laurentFlip_involutive {r : ℕ} {R : Type*} [CommSemiring R] :
    Function.Involutive (laurentFlip (r := r) (R := R)) := fun L ↦
  MvPowerSeries.ext fun m' ↦ by
    simp only [coeff_laurentFlip, map_mul, LaurentPolynomial.involutive_invert (coeff m' L),
      LaurentPolynomial.invert_T, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
      LaurentPolynomial.T_zero, mul_one]

/-- Involutive ring automorphism $(t, x, \dots) \mapsto (1/t, t x, \dots)$ on
`MvPowerSeries (Fin (r + 1)) R[T;T⁻¹]`, where `T` represents $t$ and index `0` represents $x$. -/
noncomputable def laurentFlipFirstVar {r : ℕ} (R : Type*) [CommSemiring R] :
    MvPowerSeries (Fin (r + 1)) R[T;T⁻¹] ≃+* MvPowerSeries (Fin (r + 1)) R[T;T⁻¹] where
  toFun := laurentFlip
  invFun := laurentFlip
  left_inv := laurentFlip_involutive
  right_inv := laurentFlip_involutive
  map_add' L₁ L₂ := MvPowerSeries.ext fun m' ↦ by simp only [map_add, coeff_laurentFlip, add_mul]
  map_mul' L₁ L₂ := MvPowerSeries.ext fun m' ↦ by
    simp only [coeff_laurentFlip, coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : (m' 0 : ℤ) = (p.1 0 : ℤ) + (p.2 0 : ℤ) := by
      have h := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0; simp at h; omega
    have hcomm := (LaurentPolynomial.T_mul (p.1 0 : ℤ)
      (LaurentPolynomial.invert (coeff p.2 L₂))).symm
    simp only [map_mul, hp0, LaurentPolynomial.T_add, mul_assoc]
    rw [← mul_assoc (LaurentPolynomial.invert (coeff p.2 L₂)), hcomm, mul_assoc]

@[simp, grind =] theorem coeff_laurentFlipFirstVar {r : ℕ} (R : Type*) [CommSemiring R]
    (L : MvPowerSeries (Fin (r + 1)) R[T;T⁻¹]) (m' : Fin (r + 1) →₀ ℕ) :
    coeff m' (laurentFlipFirstVar R L) =
      LaurentPolynomial.invert (coeff m' L) * LaurentPolynomial.T (m' 0 : ℤ) := by rfl

/-- Formal power series lift $F(1/t, t x, \dots)$ for series $F$ supported on $d \le n$, sending
$t^d x^n \cdots \mapsto t^{n - d} x^n \cdots$. -/
noncomputable def flipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) : MvPowerSeries (Fin (r + 2)) R :=
  fun m ↦ if m 0 ≤ m 1 then coeff (Finsupp.cons (m 1 - m 0) (Finsupp.tail m)) F else 0

@[simp, grind =] theorem coeff_flipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) (m : Fin (r + 2) →₀ ℕ) :
    coeff m (flipTX F) =
      if m 0 ≤ m 1 then coeff (Finsupp.cons (m 1 - m 0) (Finsupp.tail m)) F else 0 := by rfl

theorem hasPolynomialFirstVar_flipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) : HasPolynomialFirstVar (flipTX F) :=
  hasPolynomialFirstVar_of_le fun m hm ↦ by
    by_contra hgt; apply hm; rw [coeff_flipTX, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma coeff_mul_T_int {R : Type*} [Semiring R] (f : R[T;T⁻¹]) (k z : ℤ) :
    (f * LaurentPolynomial.T k).coeff z = f.coeff (z - k) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T m a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

/-- Bridge theorem: under `toLaurentFirstVar`, `flipTX F` coincides with the ring automorphism
`laurentFlipFirstVar` whenever `F` is supported on `m 0 ≤ m 1`. -/
theorem toLaurentFirstVar_flipTX {r : ℕ} {R : Type*} [CommSemiring R]
    {F : MvPowerSeries (Fin (r + 2)) R} (hsupp : ∀ m, coeff m F ≠ 0 → m 0 ≤ m 1) :
    toLaurentFirstVar (hasPolynomialFirstVar_flipTX F) =
      laurentFlipFirstVar R (toLaurentFirstVar (hasPolynomialFirstVar_of_le hsupp)) := by
  ext m' z
  rw [coeff_toLaurentFirstVar, coeff_laurentFlipFirstVar,
    coeff_mul_T_int, LaurentPolynomial.invert_apply, coeff_toLaurentFirstVar]
  have hm1 : ∀ d : ℕ, (Finsupp.cons d m') 1 = m' 0 := fun _ ↦ rfl
  by_cases hz0 : 0 ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz0).elim, coeff_flipTX, Finsupp.cons_zero, hm1,
      Finsupp.tail_cons]
    by_cases hzn : z ≤ (m' 0 : ℤ)
    · have hle : z.toNat ≤ m' 0 := by omega
      have hpos : 0 ≤ -(z - (m' 0 : ℤ)) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim,
        show (-(z - (m' 0 : ℤ))).toNat = m' 0 - z.toNat by omega]
    · have hnle : ¬ z.toNat ≤ m' 0 := by omega
      have hneg : ¬ 0 ≤ -(z - (m' 0 : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    have hpos : 0 ≤ -(z - (m' 0 : ℤ)) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
    symm
    by_contra hne
    have hle := hsupp _ hne
    rw [Finsupp.cons_zero] at hle
    have : (Finsupp.cons (-(z - (m' 0 : ℤ))).toNat m') 1 = m' 0 := rfl
    omega

/-- Formal power series lift $(1/t) F(1/t, x t, \dots)$ for series $F$ supported on $d + 1 \le n$,
sending $t^d x^n \cdots \mapsto t^{n - 1 - d} x^n \cdots$. -/
noncomputable def shiftFlipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) : MvPowerSeries (Fin (r + 2)) R :=
  fun m ↦ if m 0 + 1 ≤ m 1 then coeff (Finsupp.cons (m 1 - 1 - m 0) (Finsupp.tail m)) F else 0

@[simp, grind =] theorem coeff_shiftFlipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) (m : Fin (r + 2) →₀ ℕ) :
    coeff m (shiftFlipTX F) =
      if m 0 + 1 ≤ m 1 then coeff (Finsupp.cons (m 1 - 1 - m 0) (Finsupp.tail m)) F else 0 := by rfl

theorem hasPolynomialFirstVar_shiftFlipTX {r : ℕ} {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin (r + 2)) R) : HasPolynomialFirstVar (shiftFlipTX F) :=
  hasPolynomialFirstVar_of_le fun m hm ↦ by
    by_contra hgt; apply hm; rw [coeff_shiftFlipTX, ite_eq_right_iff.mpr fun _ ↦ by omega]

/-- Bridge theorem: under `toLaurentFirstVar`, `shiftFlipTX F` equals
$T^{-1} \cdot \mathrm{laurentFlipFirstVar}(F)$ whenever `F` is supported on `m 0 + 1 ≤ m 1`. -/
theorem toLaurentFirstVar_shiftFlipTX {r : ℕ} {R : Type*} [CommSemiring R]
    {F : MvPowerSeries (Fin (r + 2)) R} (hsupp : ∀ m, coeff m F ≠ 0 → m 0 + 1 ≤ m 1) :
    toLaurentFirstVar (hasPolynomialFirstVar_shiftFlipTX F) =
      MvPowerSeries.C (LaurentPolynomial.T (-1)) *
        laurentFlipFirstVar R (toLaurentFirstVar (hasPolynomialFirstVar_of_le
          (fun m hm ↦ Nat.le_of_succ_le (hsupp m hm)))) := by
  ext m' z
  rw [coeff_toLaurentFirstVar, coeff_C_mul, coeff_laurentFlipFirstVar,
    ← mul_assoc, LaurentPolynomial.T_mul, mul_assoc,
    ← LaurentPolynomial.T_add, show (-1 + (m' 0 : ℤ)) = (m' 0 : ℤ) - 1 by ring,
    coeff_mul_T_int, LaurentPolynomial.invert_apply, coeff_toLaurentFirstVar]
  have hm1 : ∀ d : ℕ, (Finsupp.cons d m') 1 = m' 0 := fun _ ↦ rfl
  by_cases hz0 : 0 ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz0).elim, coeff_shiftFlipTX, Finsupp.cons_zero, hm1,
      Finsupp.tail_cons]
    by_cases hzn : z + 1 ≤ (m' 0 : ℤ)
    · have hle : z.toNat + 1 ≤ m' 0 := by omega
      have hpos : 0 ≤ -(z - ((m' 0 : ℤ) - 1)) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim,
        show (-(z - ((m' 0 : ℤ) - 1))).toNat = m' 0 - 1 - z.toNat by omega]
    · have hnle : ¬ z.toNat + 1 ≤ m' 0 := by omega
      have hneg : ¬ 0 ≤ -(z - ((m' 0 : ℤ) - 1)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
    have hpos : 0 ≤ -(z - ((m' 0 : ℤ) - 1)) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
    symm
    by_contra hne
    have hle := hsupp _ hne
    rw [Finsupp.cons_zero] at hle
    have : (Finsupp.cons (-(z - ((m' 0 : ℤ) - 1))).toNat m') 1 = m' 0 := rfl
    omega

/-- Predicate that `G : MvPowerSeries (Fin 3) R` has finitely many powers of variable `2` ($y$) at
each fixed `(d, n)`. -/
def HasPolynomialVar2 {R : Type*} [Semiring R] (G : MvPowerSeries (Fin 3) R) : Prop :=
  ∀ d n : ℕ, {j : ℕ | coeff (fin3 d n j) G ≠ 0}.Finite

theorem hasPolynomialVar2_def {R : Type*} [Semiring R] (G : MvPowerSeries (Fin 3) R) :
    HasPolynomialVar2 G ↔ ∀ d n : ℕ, {j : ℕ | coeff (fin3 d n j) G ≠ 0}.Finite := by rfl

theorem hasPolynomialVar2_oddCycleSingleGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    HasPolynomialVar2 (oddCycleSingleGF R) := fun d n ↦
  (Finset.finite_toSet (Finset.Iic n)).subset fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Iic]
    by_contra hgt; apply hj; rw [coeff_oddCycleSingleGF, ite_eq_right_iff.mpr fun _ ↦ by omega]

/-- Embed `G : MvPowerSeries (Fin 3) R` into `MvPowerSeries (Fin 2) R[T;T⁻¹]` with `T` representing
variable `2` ($y$) and `Fin 2` indexing `(t, x)`. -/
noncomputable def toLaurentVar2 {R : Type*} [Semiring R] {G : MvPowerSeries (Fin 3) R}
    (hG : HasPolynomialVar2 G) : MvPowerSeries (Fin 2) R[T;T⁻¹] :=
  fun m' ↦ ∑ j ∈ (hG (m' 0) (m' 1)).toFinset,
    LaurentPolynomial.C (coeff (fin3 (m' 0) (m' 1) j) G) * LaurentPolynomial.T (j : ℤ)

@[simp, grind =] theorem coeff_toLaurentVar2 {R : Type*} [Semiring R] {G : MvPowerSeries (Fin 3) R}
    (hG : HasPolynomialVar2 G) (d n : ℕ) (z : ℤ) :
    (coeff (fin2 d n) (toLaurentVar2 hG)).coeff z =
      if 0 ≤ z then coeff (fin3 d n z.toNat) G else 0 := by
  change (∑ j ∈ (hG ((fin2 d n) 0) ((fin2 d n) 1)).toFinset,
    LaurentPolynomial.C (coeff (fin3 ((fin2 d n) 0) ((fin2 d n) 1) j) G) *
      LaurentPolynomial.T (j : ℤ)).coeff z = _
  simp only [fin2_apply_zero, fin2_apply_one]
  exact laurent_sum_coeff (hG d n) (fun j ↦ coeff (fin3 d n j) G) (fun _ h ↦ h) z

/-- Predicate that `H : MvPowerSeries (Fin 4) R` has finitely many powers of variable `2` ($y$) at
each fixed `(d, n, j)` (`(m 0, m 1, m 3)`). -/
def HasPolynomialVar2Of4 {R : Type*} [Semiring R] (H : MvPowerSeries (Fin 4) R) : Prop :=
  ∀ d n j : ℕ, {i : ℕ | coeff (fin4 d n i j) H ≠ 0}.Finite

theorem hasPolynomialVar2Of4_def {R : Type*} [Semiring R] (H : MvPowerSeries (Fin 4) R) :
    HasPolynomialVar2Of4 H ↔ ∀ d n j : ℕ, {i : ℕ | coeff (fin4 d n i j) H ≠ 0}.Finite := by rfl

/-- Embed `H : MvPowerSeries (Fin 4) R` into `MvPowerSeries (Fin 3) R[T;T⁻¹]` with `T` representing
variable `2` ($y$) and `Fin 3` indexing `(t, x, z)`. -/
noncomputable def toLaurentVar2Of4 {R : Type*} [Semiring R] {H : MvPowerSeries (Fin 4) R}
    (hH : HasPolynomialVar2Of4 H) : MvPowerSeries (Fin 3) R[T;T⁻¹] :=
  fun m' ↦ ∑ i ∈ (hH (m' 0) (m' 1) (m' 2)).toFinset,
    LaurentPolynomial.C (coeff (fin4 (m' 0) (m' 1) i (m' 2)) H) * LaurentPolynomial.T (i : ℤ)

@[simp, grind =] theorem coeff_toLaurentVar2Of4 {R : Type*} [Semiring R]
    {H : MvPowerSeries (Fin 4) R} (hH : HasPolynomialVar2Of4 H) (d n j : ℕ) (z : ℤ) :
    (coeff (fin3 d n j) (toLaurentVar2Of4 hH)).coeff z =
      if 0 ≤ z then coeff (fin4 d n z.toNat j) H else 0 := by
  change (∑ i ∈ (hH ((fin3 d n j) 0) ((fin3 d n j) 1) ((fin3 d n j) 2)).toFinset,
    LaurentPolynomial.C (coeff (fin4 ((fin3 d n j) 0) ((fin3 d n j) 1) i ((fin3 d n j) 2)) H) *
      LaurentPolynomial.T (i : ℤ)).coeff z = _
  simp only [fin3_apply_zero, fin3_apply_one, fin3_apply_two]
  exact laurent_sum_coeff (hH d n j) (fun i ↦ coeff (fin4 d n i j) H) (fun _ h ↦ h) z

theorem toLaurentVar2Of4_inj {R : Type*} [Semiring R] {H₁ H₂ : MvPowerSeries (Fin 4) R}
    (h₁ : HasPolynomialVar2Of4 H₁) (h₂ : HasPolynomialVar2Of4 H₂) :
    toLaurentVar2Of4 h₁ = toLaurentVar2Of4 h₂ ↔ H₁ = H₂ := by
  refine ⟨fun h ↦ MvPowerSeries.ext fun m ↦ ?_, fun h ↦ by subst h; ext m' z; simp⟩
  rw [eq_fin4 m]
  have hz := congr_arg (fun L ↦ (coeff (fin3 (m 0) (m 1) (m 3)) L).coeff (m 2 : ℤ)) h
  simpa using hz

/-- Substitution $(t, x, y) \mapsto (t, x y z, 1/y)$ into a series $G(t, x, y)$ supported on
$j \le n$, sending $t^d x^n y^u \mapsto t^d x^n y^{n - u} z^n \in
\mathrm{MvPowerSeries}\ (\mathrm{Fin}\ 4)\ R$. -/
noncomputable def evalXYZInvY {R : Type*} [Semiring R] (G : MvPowerSeries (Fin 3) R) :
    MvPowerSeries (Fin 4) R :=
  fun m ↦ if m 3 = m 1 ∧ m 2 ≤ m 1 then coeff (fin3 (m 0) (m 1) (m 1 - m 2)) G else 0

@[simp, grind =] theorem coeff_evalXYZInvY {R : Type*} [Semiring R]
    (G : MvPowerSeries (Fin 3) R) (d n i j : ℕ) :
    coeff (fin4 d n i j) (evalXYZInvY G) =
      if j = n ∧ i ≤ n then coeff (fin3 d n (n - i)) G else 0 := by
  rw [coeff_apply]; simp [evalXYZInvY]

theorem hasPolynomialVar2Of4_evalXYZInvY {R : Type*} [Semiring R] (G : MvPowerSeries (Fin 3) R) :
    HasPolynomialVar2Of4 (evalXYZInvY G) := fun d n j ↦
  (Finset.finite_toSet (Finset.Iic n)).subset fun i hi ↦ by
    rw [Finset.mem_coe, Finset.mem_Iic]
    by_contra hgt; apply hi; rw [coeff_evalXYZInvY, ite_eq_right_iff.mpr fun _ ↦ by omega]

/-- Genuine ring homomorphism `MvPowerSeries (Fin 2) R[T;T⁻¹] →+* MvPowerSeries (Fin 3) R[T;T⁻¹]`
evaluating $(t, x, T) \mapsto (t, x \cdot T \cdot z, T^{-1})$. -/
noncomputable def laurentSubstXYZInvY (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R[T;T⁻¹] →+* MvPowerSeries (Fin 3) R[T;T⁻¹] :=
  (MvPowerSeries.substAlgHom (σ := Fin 2) (R := R[T;T⁻¹])
    (a := ![X 0, MvPowerSeries.C (LaurentPolynomial.T 1) * X 1 * X 2])
    ⟨fun s ↦ by fin_cases s <;> simp, fun _ ↦ Set.toFinite _⟩).toRingHom.comp
    (MvPowerSeries.map (LaurentPolynomial.invert (R := R)).toRingHom)

theorem laurentSubstXYZInvY_def (R : Type*) [CommRing R] (L : MvPowerSeries (Fin 2) R[T;T⁻¹]) :
    laurentSubstXYZInvY R L =
      MvPowerSeries.subst ![X 0, MvPowerSeries.C (LaurentPolynomial.T 1) * X 1 * X 2]
        (MvPowerSeries.map (LaurentPolynomial.invert (R := R)).toRingHom L) := by
  simp [laurentSubstXYZInvY]

end SubstitutionsAndLaurent

end Papers.arxiv_2102_08508

end
