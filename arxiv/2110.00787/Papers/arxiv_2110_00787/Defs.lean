module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Lei Shang, Min Wu, "On upper and
   lower fast Knintchine spectra of continued fractions", arXiv:2110.00787,
   https://arxiv.org/abs/2110.00787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.FastKhintchine
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Definitions and Basic Properties for Upper and Lower Fast Khintchine Spectra

Core sets, growth exponents, asymptotic equivalences, and rational-point exclusion lemmas for
`arXiv:2110.00787` (*On upper and lower fast Knintchine spectra of continued fractions* by
Lulu Fang, Lei Shang, and Min Wu):

* `Papers.arxiv_2110_00787.cfPartialQuotProd`: partial quotient product
  $\Pi_n(x) = a_1(x) \cdots a_n(x)$.
* `Papers.arxiv_2110_00787.fastKhintchineSet`,
  `Papers.arxiv_2110_00787.upperFastKhintchineSet`,
  `Papers.arxiv_2110_00787.lowerFastKhintchineSet`: the fast Khintchine level set $E(\psi)$,
  upper fast Khintchine set $\overline{E}(\psi)$, and lower fast Khintchine set
  $\underline{E}(\psi)$.
* `Papers.arxiv_2110_00787.lowerGrowthRate`, `Papers.arxiv_2110_00787.upperGrowthRate`,
  `Papers.arxiv_2110_00787.seqRatioGrowthRate`: the growth exponents $b, B, \beta \in [1, \infty]$
  encoded in `ℝ≥0∞`.
* `Papers.arxiv_2110_00787.IsLimsupEquiv`, `Papers.arxiv_2110_00787.IsLiminfEquiv`:
  limsup-equivalence and liminf-equivalence of positive sequences.
* `Papers.arxiv_2110_00787.partialQuotProdInfSet`,
  `Papers.arxiv_2110_00787.upperLimsupProdSet`,
  `Papers.arxiv_2110_00787.lowerLimsupProdSet`,
  `Papers.arxiv_2110_00787.twoScaleSet`: the auxiliary sets $\Pi_\infty$, $F(\psi)$,
  $\widehat{F}(\psi)$, and $\mathbb{E}(\{s_n\})$.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

section Definitions

/-- Product of the first `n` partial quotients $\Pi_n(x) = a_1(x) \cdots a_n(x)$. -/
noncomputable def cfPartialQuotProd (x : ℝ) (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, cfDigit x k

/-- Definitional unfolding of `cfPartialQuotProd`. -/
theorem cfPartialQuotProd_def (x : ℝ) (n : ℕ) :
    cfPartialQuotProd x n = ∏ k ∈ Finset.Icc 1 n, cfDigit x k :=
  rfl

@[simp, grind =]
theorem cfPartialQuotProd_zero (x : ℝ) : cfPartialQuotProd x 0 = 1 := by
  simp [cfPartialQuotProd]

@[simp, grind =]
theorem cfPartialQuotProd_succ (x : ℝ) (n : ℕ) :
    cfPartialQuotProd x (n + 1) = cfPartialQuotProd x n * cfDigit x (n + 1) := by
  rw [cfPartialQuotProd, Finset.prod_Icc_succ_top (by omega)]
  rfl

/-- Fast Khintchine level set
$E(\psi) = \{x \in (0, 1) \mid \lim_{n \to \infty} (\sum_{k=1}^n \log a_k(x)) / \psi(n) = 1\}$. -/
def fastKhintchineSet (ψ : ℕ → ℝ) : Set ℝ :=
  GenContFract.fastKhintchineSet ψ

/-- Definitional unfolding of `fastKhintchineSet`. -/
theorem fastKhintchineSet_def (ψ : ℕ → ℝ) :
    fastKhintchineSet ψ = GenContFract.fastKhintchineSet ψ :=
  rfl

@[simp, grind =]
theorem mem_fastKhintchineSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ fastKhintchineSet ψ ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n)
          atTop (𝓝 1) :=
  GenContFract.mem_fastKhintchineSet_iff

/-- Upper fast Khintchine set
$\overline{E}(\psi) = \{x \in (0, 1) \mid \limsup_{n \to \infty}
(\sum_{k=1}^n \log a_k(x)) / \psi(n) = 1\}$. -/
def upperFastKhintchineSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 |
    limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
      atTop = 1}

/-- Definitional unfolding of `upperFastKhintchineSet`. -/
theorem upperFastKhintchineSet_def (ψ : ℕ → ℝ) :
    upperFastKhintchineSet ψ =
      {x ∈ Ioo (0 : ℝ) 1 |
        limsup
          (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
          atTop = 1} :=
  rfl

@[simp, grind =]
theorem mem_upperFastKhintchineSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ upperFastKhintchineSet ψ ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        limsup
          (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
          atTop = 1 :=
  Iff.rfl

/-- Lower fast Khintchine set
$\underline{E}(\psi) = \{x \in (0, 1) \mid \liminf_{n \to \infty}
(\sum_{k=1}^n \log a_k(x)) / \psi(n) = 1\}$. -/
def lowerFastKhintchineSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 |
    liminf (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
      atTop = 1}

/-- Definitional unfolding of `lowerFastKhintchineSet`. -/
theorem lowerFastKhintchineSet_def (ψ : ℕ → ℝ) :
    lowerFastKhintchineSet ψ =
      {x ∈ Ioo (0 : ℝ) 1 |
        liminf
          (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
          atTop = 1} :=
  rfl

@[simp, grind =]
theorem mem_lowerFastKhintchineSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ lowerFastKhintchineSet ψ ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        liminf
          (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
          atTop = 1 :=
  Iff.rfl

/-- Lower exponential growth rate $b = \exp(\liminf_{n \to \infty} (\log \psi(n)) / n)$. -/
noncomputable def lowerGrowthRate (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  EReal.exp (liminf (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop)

/-- Definitional unfolding of `lowerGrowthRate`. -/
theorem lowerGrowthRate_def (ψ : ℕ → ℝ) :
    lowerGrowthRate ψ =
      EReal.exp (liminf (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop) :=
  rfl

/-- Upper exponential growth rate $B = \exp(\limsup_{n \to \infty} (\log \psi(n)) / n)$. -/
noncomputable def upperGrowthRate (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  EReal.exp (limsup (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop)

/-- Definitional unfolding of `upperGrowthRate`. -/
theorem upperGrowthRate_def (ψ : ℕ → ℝ) :
    upperGrowthRate ψ =
      EReal.exp (limsup (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop) :=
  rfl

/-- Consecutive-ratio upper growth rate $\beta = \limsup_{n \to \infty} \psi(n + 1) / \psi(n)$. -/
noncomputable def seqRatioGrowthRate (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop

/-- Definitional unfolding of `seqRatioGrowthRate`. -/
theorem seqRatioGrowthRate_def (ψ : ℕ → ℝ) :
    seqRatioGrowthRate ψ = limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop :=
  rfl

/-- Limsup-equivalence of functions $\varphi, \varphi' : \mathbb{N} \to \mathbb{R}^+$:
$\limsup_{n \to \infty} \varphi'(n) / \varphi(n) = 1$. -/
def IsLimsupEquiv (φ φ' : ℕ → ℝ) : Prop :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal (φ' n / φ n)) atTop = 1

/-- Definitional unfolding of `IsLimsupEquiv`. -/
theorem isLimsupEquiv_def (φ φ' : ℕ → ℝ) :
    IsLimsupEquiv φ φ' ↔ limsup (fun n : ℕ ↦ ENNReal.ofReal (φ' n / φ n)) atTop = 1 :=
  Iff.rfl

/-- Liminf-equivalence of functions $\varphi, \varphi' : \mathbb{N} \to \mathbb{R}^+$:
$\liminf_{n \to \infty} \varphi'(n) / \varphi(n) = 1$. -/
def IsLiminfEquiv (φ φ' : ℕ → ℝ) : Prop :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal (φ' n / φ n)) atTop = 1

/-- Definitional unfolding of `IsLiminfEquiv`. -/
theorem isLiminfEquiv_def (φ φ' : ℕ → ℝ) :
    IsLiminfEquiv φ φ' ↔ liminf (fun n : ℕ ↦ ENNReal.ofReal (φ' n / φ n)) atTop = 1 :=
  Iff.rfl

/-- Set $\Pi_\infty = \{x \in (0, 1) \mid \limsup_{n \to \infty} (\log \Pi_n(x)) / n = \infty\}$. -/
def partialQuotProdInfSet : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 |
    limsup (fun n : ℕ ↦ ((Real.log (cfPartialQuotProd x n : ℝ) / n : ℝ) : EReal)) atTop = ⊤}

/-- Definitional unfolding of `partialQuotProdInfSet`. -/
theorem partialQuotProdInfSet_def :
    partialQuotProdInfSet =
      {x ∈ Ioo (0 : ℝ) 1 |
        limsup (fun n : ℕ ↦ ((Real.log (cfPartialQuotProd x n : ℝ) / n : ℝ) : EReal))
          atTop = ⊤} :=
  rfl

@[simp, grind =]
theorem mem_partialQuotProdInfSet_iff {x : ℝ} :
    x ∈ partialQuotProdInfSet ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        limsup (fun n : ℕ ↦ ((Real.log (cfPartialQuotProd x n : ℝ) / n : ℝ) : EReal))
          atTop = ⊤ :=
  Iff.rfl

/-- Upper product set $F(\psi, A) = \{x \in (0, 1) \mid \Pi_n(x) \ge A^{\psi(n)} \text{ i.m.}\}$. -/
def upperLimsupProdSet (ψ : ℕ → ℝ) (A : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ)}

/-- Definitional unfolding of `upperLimsupProdSet`. -/
theorem upperLimsupProdSet_def (ψ : ℕ → ℝ) (A : ℝ) :
    upperLimsupProdSet ψ A =
      {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_upperLimsupProdSet_iff {ψ : ℕ → ℝ} {A x : ℝ} :
    x ∈ upperLimsupProdSet ψ A ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ) :=
  Iff.rfl

/-- Lower eventual product set
$\widehat{F}(\psi, A) = \{x \in (0, 1) \mid \Pi_n(x) \ge A^{\psi(n)} \text{ for all large } n\}$. -/
def lowerLimsupProdSet (ψ : ℕ → ℝ) (A : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ)}

/-- Definitional unfolding of `lowerLimsupProdSet`. -/
theorem lowerLimsupProdSet_def (ψ : ℕ → ℝ) (A : ℝ) :
    lowerLimsupProdSet ψ A =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_lowerLimsupProdSet_iff {ψ : ℕ → ℝ} {A x : ℝ} :
    x ∈ lowerLimsupProdSet ψ A ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ᶠ n in atTop, A ^ ψ n ≤ (cfPartialQuotProd x n : ℝ) :=
  Iff.rfl

/-- Two-scale continued-fraction set $\mathbb{E}(\{s_n\})$. -/
def twoScaleSet (s : ℕ → ℝ) : Set ℝ :=
  GenContFract.twoScaleCFSet s

/-- Definitional unfolding of `twoScaleSet`. -/
theorem twoScaleSet_def (s : ℕ → ℝ) :
    twoScaleSet s = GenContFract.twoScaleCFSet s :=
  rfl

@[simp, grind =]
theorem mem_twoScaleSet_iff {s : ℕ → ℝ} {x : ℝ} :
    x ∈ twoScaleSet s ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        ∀ n : ℕ, 1 ≤ n → s n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) ≤ 2 * s n :=
  GenContFract.mem_twoScaleCFSet_iff

end Definitions

end Papers.arxiv_2110_00787
