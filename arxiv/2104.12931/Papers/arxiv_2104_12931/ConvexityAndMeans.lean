module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Shigeru Furuichi,
   Mohammad Sababheh, "Some Operator Inequalities via Convexity", arXiv:2104.12931,
   https://arxiv.org/abs/2104.12931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.Convex.Midpoint
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

/-!
# Section 1: Convexity Refinements, Interpolational Operator Means, and McCarthy Refinements

This module formalizes Section 1 (Introduction) of *Some operator inequalities via convexity*
by Hamid Reza Moradi, Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`):

* **Lemma 1.1** (`lemma_1_1_lower`, `lemma_1_1_upper`, `lemma_1_1`): Dragomir's two-sided refinement
  of Jensen's inequality for convex functions on an interval/convex set $J \subseteq \mathbb{R}$,
  together with its multiplicative counterpart for log-convex functions
  (`lemma_1_1_log_convex_lower`, `lemma_1_1_log_convex_upper`).
* **Kubo–Ando operator means and interpolational paths** (`kuboAndoMean`, `scalarMean`,
  `IsInterpolationalPath`): operator means associated with normalized concave representing functions
  $f \colon (0, \infty) \to (0, \infty)$, the Kaur–Singh–Aujla vector-state inequality
  $\langle (A \sigma B) x, x \rangle \le \langle A x, x \rangle \sigma \langle B x, x \rangle$
  (`re_inner_kuboAndoMean_le_scalarMean`), and the arithmetic and geometric mean paths.
* **Proposition 1.1** (`proposition_1_1_convex`, `proposition_1_1_log_convex`, `proposition_1_1`):
  convexity of $t \mapsto \langle (A \sigma_t B) x, x \rangle$ on $[0, 1]$ for any interpolational
  path $\sigma_t$ of a symmetric operator mean $\sigma$, and log-convexity when $\sigma \le \sharp$.
* **Remark 1.1** (`remark_1_1_log_convex`, `remark_1_1_mccarthy_lower`,
  `remark_1_1_mccarthy_upper`, `remark_1_1`): log-convexity of $t \mapsto \langle B^t x, x \rangle$
  and the two multiplicative refinements of McCarthy's inequalities.

All proofs proceed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Ring Set Topology

namespace Papers.arxiv_2104_12931

/-! ### Lemma 1.1: Dragomir's two-sided refinement of Jensen's inequality -/

private lemma lemma_1_1_lower_of_le_half {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    f ((1 - t) * a + t * b) + 2 * t * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
      (1 - t) * f a + t * f b := by
  have hmid : (a + b) / 2 ∈ J := by
    have := hf.1 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by ring)
    convert this using 1; ring
  have hcomb : (1 - t) * a + t * b = (1 - 2 * t) * a + (2 * t) * ((a + b) / 2) := by ring
  have hstep := hf.2 ha hmid (by linarith : 0 ≤ 1 - 2 * t) (by linarith : 0 ≤ 2 * t) (by ring)
  simp only [smul_eq_mul] at hstep
  rw [← hcomb] at hstep
  linarith

/-- **Lemma 1.1, first inequality** (`main.tex` Lemma 1.1, equation `(1.7)` / ``):
for a convex function $f \colon J \to \mathbb{R}$ on a convex set $J \subseteq \mathbb{R}$,
$a, b \in J$, and $t \in [0, 1]$ with $r = \min\{t, 1 - t\}$,
$$f((1 - t) a + t b) + 2 r \left(\frac{f(a) + f(b)}{2} - f\left(\frac{a + b}{2}\right)\right)
  \le (1 - t) f(a) + t f(b).$$ -/
theorem lemma_1_1_lower {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) * a + t * b) + 2 * min t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
      (1 - t) * f a + t * f b := by
  rcases le_total t (1 / 2 : ℝ) with hle | hge
  · have hmin : min t (1 - t) = t := min_eq_left (by linarith)
    rw [hmin]
    exact lemma_1_1_lower_of_le_half hf ha hb ht.1 hle
  · have hmin : min t (1 - t) = 1 - t := min_eq_right (by linarith)
    have h1 := lemma_1_1_lower_of_le_half hf hb ha (t := 1 - t) (by linarith [ht.2]) (by linarith)
    have harg1 : (1 - (1 - t)) * b + (1 - t) * a = (1 - t) * a + t * b := by ring
    have harg2 : (b + a) / 2 = (a + b) / 2 := by ring
    rw [harg1, harg2] at h1
    rw [hmin]
    linarith

private lemma lemma_1_1_upper_of_le_half {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (1 - t) * f a + t * f b ≤
      f ((1 - t) * a + t * b) + 2 * (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hxt_mem : (1 - t) * a + t * b ∈ J := by
    simpa [smul_eq_mul] using hf.1 ha hb (by linarith) ht₀ (by ring)
  have hcomb : (a + b) / 2 =
      ((1 - 2 * t) / (2 * (1 - t))) * b + (1 / (2 * (1 - t))) * ((1 - t) * a + t * b) := by
    field_simp
    ring
  have hw1 : 0 ≤ (1 - 2 * t) / (2 * (1 - t)) :=
    div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ 1 / (2 * (1 - t)) :=
    div_nonneg zero_le_one (by linarith)
  have hw_sum : (1 - 2 * t) / (2 * (1 - t)) + 1 / (2 * (1 - t)) = 1 := by
    field_simp
    ring
  have hstep := hf.2 hb hxt_mem hw1 hw2 hw_sum
  simp only [smul_eq_mul] at hstep
  rw [← hcomb] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 2 * (1 - t))
  have hsimp : (2 * (1 - t)) *
      ((1 - 2 * t) / (2 * (1 - t)) * f b + 1 / (2 * (1 - t)) * f ((1 - t) * a + t * b)) =
      (1 - 2 * t) * f b + f ((1 - t) * a + t * b) := by
    field_simp
  linarith

/-- **Lemma 1.1, second inequality** (`main.tex` Lemma 1.1, equation `(1.8)` / ``):
for a convex function $f \colon J \to \mathbb{R}$ on a convex set $J \subseteq \mathbb{R}$,
$a, b \in J$, and $t \in [0, 1]$ with $R = \max\{t, 1 - t\}$,
$$(1 - t) f(a) + t f(b) \le
  f((1 - t) a + t b) + 2 R \left(\frac{f(a) + f(b)}{2} - f\left(\frac{a + b}{2}\right)\right).$$ -/
theorem lemma_1_1_upper {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b ≤
      f ((1 - t) * a + t * b) + 2 * max t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  rcases le_total t (1 / 2 : ℝ) with hle | hge
  · have hmax : max t (1 - t) = 1 - t := max_eq_right (by linarith)
    rw [hmax]
    exact lemma_1_1_upper_of_le_half hf ha hb ht.1 hle
  · have hmax : max t (1 - t) = t := max_eq_left (by linarith)
    have h1 := lemma_1_1_upper_of_le_half hf hb ha (t := 1 - t) (by linarith [ht.2]) (by linarith)
    have harg1 : (1 - (1 - t)) * b + (1 - t) * a = (1 - t) * a + t * b := by ring
    have harg2 : (b + a) / 2 = (a + b) / 2 := by ring
    rw [harg1, harg2] at h1
    rw [hmax]
    linarith

/-- **Lemma 1.1** (`main.tex` Lemma 1.1, ``, Dragomir [2]): combined two-sided
refinement of Jensen's inequality for a convex function $f$ on a convex set $J \subseteq \mathbb{R}$
with $r = \min\{t, 1 - t\}$ and $R = \max\{t, 1 - t\}$. -/
theorem lemma_1_1 {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) * a + t * b) + 2 * min t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
        (1 - t) * f a + t * f b ∧
      (1 - t) * f a + t * f b ≤
        f ((1 - t) * a + t * b) + 2 * max t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) :=
  ⟨lemma_1_1_lower hf ha hb ht, lemma_1_1_upper hf ha hb ht⟩

/-- **Multiplicative Lemma 1.1, first inequality** (for log-convex functions
$f \colon J \to (0, \infty)$, used in Remark 1.1):
$$f((1 - t) a + t b) \le
  \left(\frac{f((a + b) / 2)}{\sqrt{f(a) f(b)}}\right)^{2 r} f(a)^{1 - t} f(b)^t.$$ -/
theorem lemma_1_1_log_convex_lower {J : Set ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ s ∈ J, 0 < f s) (hf_log : ConvexOn ℝ J (fun s ↦ Real.log (f s)))
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) * a + t * b) ≤
      (f ((a + b) / 2) / Real.sqrt (f a * f b)) ^ (2 * min t (1 - t)) *
        (f a ^ (1 - t) * f b ^ t) := by
  have hxt_mem : (1 - t) * a + t * b ∈ J := by
    simpa [smul_eq_mul] using hf_log.1 ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hmid_mem : (a + b) / 2 ∈ J := by
    have := hf_log.1 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by ring)
    convert this using 1; ring
  have hfa : 0 < f a := hf_pos a ha
  have hfb : 0 < f b := hf_pos b hb
  have hfxt : 0 < f ((1 - t) * a + t * b) := hf_pos _ hxt_mem
  have hfmid : 0 < f ((a + b) / 2) := hf_pos _ hmid_mem
  have hsqrt : 0 < Real.sqrt (f a * f b) := Real.sqrt_pos.mpr (mul_pos hfa hfb)
  have hlow := lemma_1_1_lower hf_log ha hb ht
  have hlog_sqrt : Real.log (Real.sqrt (f a * f b)) = (Real.log (f a) + Real.log (f b)) / 2 := by
    rw [Real.log_sqrt (mul_pos hfa hfb).le, Real.log_mul hfa.ne' hfb.ne']
  have hlog_ineq : Real.log (f ((1 - t) * a + t * b)) ≤
      Real.log (f ((a + b) / 2) / Real.sqrt (f a * f b)) * (2 * min t (1 - t)) +
        (Real.log (f a) * (1 - t) + Real.log (f b) * t) := by
    rw [Real.log_div hfmid.ne' hsqrt.ne', hlog_sqrt]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hfxt, Real.exp_add, Real.exp_add,
    ← Real.rpow_def_of_pos (div_pos hfmid hsqrt),
    ← Real.rpow_def_of_pos hfa, ← Real.rpow_def_of_pos hfb] at hexp
  exact hexp

/-- **Multiplicative Lemma 1.1, second inequality** (for log-convex functions
$f \colon J \to (0, \infty)$, used in Remark 1.1):
$$f(a)^{1 - t} f(b)^t \le
  \left(\frac{\sqrt{f(a) f(b)}}{f((a + b) / 2)}\right)^{2 R} f((1 - t) a + t b).$$ -/
theorem lemma_1_1_log_convex_upper {J : Set ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ s ∈ J, 0 < f s) (hf_log : ConvexOn ℝ J (fun s ↦ Real.log (f s)))
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Icc (0 : ℝ) 1) :
    f a ^ (1 - t) * f b ^ t ≤
      (Real.sqrt (f a * f b) / f ((a + b) / 2)) ^ (2 * max t (1 - t)) *
        f ((1 - t) * a + t * b) := by
  have hxt_mem : (1 - t) * a + t * b ∈ J := by
    simpa [smul_eq_mul] using hf_log.1 ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hmid_mem : (a + b) / 2 ∈ J := by
    have := hf_log.1 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by ring)
    convert this using 1; ring
  have hfa : 0 < f a := hf_pos a ha
  have hfb : 0 < f b := hf_pos b hb
  have hfxt : 0 < f ((1 - t) * a + t * b) := hf_pos _ hxt_mem
  have hfmid : 0 < f ((a + b) / 2) := hf_pos _ hmid_mem
  have hsqrt : 0 < Real.sqrt (f a * f b) := Real.sqrt_pos.mpr (mul_pos hfa hfb)
  have hup := lemma_1_1_upper hf_log ha hb ht
  have hlog_sqrt : Real.log (Real.sqrt (f a * f b)) = (Real.log (f a) + Real.log (f b)) / 2 := by
    rw [Real.log_sqrt (mul_pos hfa hfb).le, Real.log_mul hfa.ne' hfb.ne']
  have hlog_ineq : Real.log (f a) * (1 - t) + Real.log (f b) * t ≤
      Real.log (Real.sqrt (f a * f b) / f ((a + b) / 2)) * (2 * max t (1 - t)) +
        Real.log (f ((1 - t) * a + t * b)) := by
    rw [Real.log_div hsqrt.ne' hfmid.ne', hlog_sqrt]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_add, Real.exp_add, Real.exp_log hfxt,
    ← Real.rpow_def_of_pos (div_pos hsqrt hfmid),
    ← Real.rpow_def_of_pos hfa, ← Real.rpow_def_of_pos hfb] at hexp
  exact hexp

/-! ### Weighted Arithmetic and Geometric Means and Kubo–Ando Operator Means -/

/-- Weighted arithmetic mean $A \nabla_t B = (1 - t) A + t B$ (`main.tex` line 137). -/
def weightedArithmeticMean {α : Type*} [AddCommMonoid α] [Module ℝ α] (t : ℝ) (A B : α) : α :=
  (1 - t) • A + t • B

theorem weightedArithmeticMean_def {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (t : ℝ) (A B : α) :
    weightedArithmeticMean t A B = (1 - t) • A + t • B := by rfl

@[simp]
theorem weightedArithmeticMean_apply {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (t : ℝ) (A B : α) :
    weightedArithmeticMean t A B = (1 - t) • A + t • B := by rfl

theorem weightedArithmeticMean_zero {α : Type*} [AddCommMonoid α] [Module ℝ α] (A B : α) :
    weightedArithmeticMean 0 A B = A := by
  simp

theorem weightedArithmeticMean_one {α : Type*} [AddCommMonoid α] [Module ℝ α] (A B : α) :
    weightedArithmeticMean 1 A B = B := by
  simp

/-- Symmetric arithmetic mean $A \nabla B = \frac{1}{2} (A + B)$
(`main.tex` line 137 at $t = 1/2$). -/
def arithmeticMean {α : Type*} [AddCommMonoid α] [Module ℝ α] (A B : α) : α :=
  (1 / 2 : ℝ) • (A + B)

theorem arithmeticMean_def {α : Type*} [AddCommMonoid α] [Module ℝ α] (A B : α) :
    arithmeticMean A B = (1 / 2 : ℝ) • (A + B) := by rfl

@[simp]
theorem arithmeticMean_apply {α : Type*} [AddCommMonoid α] [Module ℝ α] (A B : α) :
    arithmeticMean A B = (1 / 2 : ℝ) • (A + B) := by rfl

theorem weightedArithmeticMean_half {α : Type*} [AddCommGroup α] [Module ℝ α] (A B : α) :
    weightedArithmeticMean (1 / 2) A B = arithmeticMean A B := by
  rw [weightedArithmeticMean_def, arithmeticMean_def, smul_add]
  norm_num

/-- Kubo–Ando operator mean $A \sigma_f B = A^{1/2} f(A^{-1/2} B A^{-1/2}) A^{1/2}$ on bounded
Hilbert-space operators, defined via `CFC.conjSqrt` and the continuous functional calculus `cfc`
(`main.tex` equation `(1.1)` / line 59). -/
def kuboAndoMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : ℝ → ℝ) (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  CFC.conjSqrt A (cfc f (CFC.conjSqrt A⁻¹ʳ B))

theorem kuboAndoMean_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℝ → ℝ) (A B : E →L[ℂ] E) :
    kuboAndoMean f A B = CFC.conjSqrt A (cfc f (CFC.conjSqrt A⁻¹ʳ B)) := by rfl

/-- Scalar perspective mean $a \sigma_f b = a f(b / a)$ (with $0 \sigma_f b = 0$) corresponding to
the representing function $f \colon (0, \infty) \to (0, \infty)$. -/
def scalarMean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = 0 then 0 else a * f (b / a)

theorem scalarMean_def (f : ℝ → ℝ) (a b : ℝ) :
    scalarMean f a b = if a = 0 then 0 else a * f (b / a) := by rfl

@[simp]
theorem scalarMean_zero_left (f : ℝ → ℝ) (b : ℝ) : scalarMean f 0 b = 0 := by
  simp [scalarMean_def]

theorem scalarMean_of_ne_zero (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    scalarMean f a b = a * f (b / a) := by
  simp [scalarMean_def, ha]

/-- **Symmetric scalar mean inequality** (`main.tex` line 150 and line 155):
if $f \colon (0, \infty) \to \mathbb{R}$ is concave with $f(1) = 1$ and symmetric
($u f(u^{-1}) = f(u)$ for all $u > 0$), then the arithmetic mean dominates $a \sigma_f b$:
$$a \sigma_f b \le \frac{a + b}{2} \quad \text{for all } a, b > 0.$$ -/
theorem scalarMean_le_average {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Ioi 0) f)
    (hf_one : f 1 = 1) (hf_symm : ∀ u > 0, u * f u⁻¹ = f u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scalarMean f a b ≤ (a + b) / 2 := by
  rw [scalarMean_of_ne_zero f ha.ne']
  have hab_pos : 0 < a + b := add_pos ha hb
  have hba : b / a ∈ Ioi (0 : ℝ) := div_pos hb ha
  have hab : a / b ∈ Ioi (0 : ℝ) := div_pos ha hb
  have hw1 : 0 ≤ a / (a + b) := div_nonneg ha.le hab_pos.le
  have hw2 : 0 ≤ b / (a + b) := div_nonneg hb.le hab_pos.le
  have hw_sum : a / (a + b) + b / (a + b) = 1 := by field_simp
  have hconc := hf_conc.2 hba hab hw1 hw2 hw_sum
  simp only [smul_eq_mul] at hconc
  have harg : a / (a + b) * (b / a) + b / (a + b) * (a / b) = 1 := by
    field_simp
    ring
  rw [harg, hf_one] at hconc
  have hsymm_ab : b * f (a / b) = a * f (b / a) := by
    have h1 := hf_symm (b / a) (div_pos hb ha)
    rw [inv_div] at h1
    calc b * f (a / b) = a * ((b / a) * f (a / b)) := by field_simp
      _ = a * f (b / a) := by rw [h1]
  have hmul := mul_le_mul_of_nonneg_left hconc hab_pos.le
  have hlhs : (a + b) * (a / (a + b) * f (b / a) + b / (a + b) * f (a / b)) =
      2 * (a * f (b / a)) := by
    have h2 : (a + b) * (a / (a + b) * f (b / a) + b / (a + b) * f (a / b)) =
        a * f (b / a) + b * f (a / b) := by
      field_simp
    rw [h2, hsymm_ab]
    ring
  rw [hlhs, mul_one] at hmul
  linarith

/-- If $f(u) \le \sqrt{u}$ for all $u > 0$ ($\sigma \le \sharp$, `main.tex` line 159), then
$a \sigma_f b \le \sqrt{a b}$ for all $a, b > 0$. -/
theorem scalarMean_le_sqrt_mul {f : ℝ → ℝ} (hf_le : ∀ u > 0, f u ≤ Real.sqrt u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scalarMean f a b ≤ Real.sqrt (a * b) := by
  rw [scalarMean_of_ne_zero f ha.ne']
  calc a * f (b / a)
      ≤ a * Real.sqrt (b / a) := mul_le_mul_of_nonneg_left (hf_le _ (div_pos hb ha)) ha.le
    _ = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a * b) := by
        congr 1
        field_simp

private lemma re_inner_pos_of_isStrictlyPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsStrictlyPositive A)
    {x : E} (hx : x ≠ 0) :
    0 < RCLike.re ⟪A x, x⟫_ℂ := by
  rw [CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt] at hA
  rcases hA with ⟨hsqrt_pos, hA_eq⟩
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hinner : RCLike.re ⟪A x, x⟫_ℂ = ‖CFC.sqrt A x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsqrt_sa.isSymmetric.apply_clm]
    conv_lhs => rw [hA_eq, mul_apply_eq_comp]
  rw [hinner]
  have hne : CFC.sqrt A x ≠ 0 := by
    intro hzero
    obtain ⟨u, hu⟩ := hsqrt_pos.isUnit
    have hx0 : x = 0 := by
      calc x = (1 : E →L[ℂ] E) x := rfl
        _ = (↑u⁻¹ * (u : E →L[ℂ] E)) x := by rw [Units.inv_mul]
        _ = (↑u⁻¹ : E →L[ℂ] E) (CFC.sqrt A x) := by rw [hu, mul_apply_eq_comp]
        _ = 0 := by rw [hzero, map_zero]
    exact hx hx0
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

/-- **Kaur–Singh–Aujla vector-state inequality** (`main.tex` line 154, citing `[7, Lemma 4]`):
for a continuous concave function $f \colon (0, \infty) \to \mathbb{R}$, strictly positive
operators $A, B \in \mathcal{B}(\mathcal{H})$, and any vector $x \in \mathcal{H}$,
$$\mathrm{Re}\langle (A \sigma_f B) x, x \rangle \le
  \mathrm{Re}\langle A x, x \rangle \sigma_f \mathrm{Re}\langle B x, x \rangle.$$ -/
theorem re_inner_kuboAndoMean_le_scalarMean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_conc : ConcaveOn ℝ (Ioi 0) f)
    {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    RCLike.re ⟪kuboAndoMean f A B x, x⟫_ℂ ≤
      scalarMean f (RCLike.re ⟪A x, x⟫_ℂ) (RCLike.re ⟪B x, x⟫_ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  have hAx_pos : 0 < RCLike.re ⟪A x, x⟫_ℂ := re_inner_pos_of_isStrictlyPositive hA hx
  rw [scalarMean_of_ne_zero f hAx_pos.ne']
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hX_pos : IsStrictlyPositive X :=
    (CFC.isStrictlyPositive_conjSqrt_iff A⁻¹ʳ B hA.ringInverse).mpr hB
  have hX_sa : IsSelfAdjoint X := hX_pos.isSelfAdjoint
  have hX_spec : spectrum ℝ X ⊆ Ioi 0 := fun r hr ↦
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hX_pos).2 r hr
  set y : E := CFC.sqrt A x
  have hsqrtA_sa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hA_eq : A = CFC.sqrt A * CFC.sqrt A :=
    (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hA).2
  have hy_norm_sq : ‖y‖ ^ 2 = RCLike.re ⟪A x, x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsqrtA_sa.isSymmetric.apply_clm]
    conv_rhs => rw [hA_eq, mul_apply_eq_comp]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have : ‖y‖ ^ 2 = 0 := by simp [hy0]
    linarith
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set u : E := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_norm_pos,
      inv_mul_cancel₀ hy_norm_pos.ne']
  have hy_eq : y = ‖y‖ • u := by
    simp [u, smul_smul, hy_norm_pos.ne']
  have hscale_re : ∀ (T : E →L[ℂ] E),
      RCLike.re ⟪T y, y⟫_ℂ = RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪T u, u⟫_ℂ := fun T ↦ by
    conv_lhs => rw [hy_eq]
    rw [T.map_smul_of_tower, RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y‖ (T u),
      RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y‖ u, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, ← mul_assoc]
    have hcast : ((‖y‖ : ℂ) * (‖y‖ : ℂ) * ⟪T u, u⟫_ℂ).re =
        (‖y‖ ^ 2) * RCLike.re ⟪T u, u⟫_ℂ := by
      have : (‖y‖ : ℂ) * (‖y‖ : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      rfl
    change ((‖y‖ : ℂ) * (‖y‖ : ℂ) * ⟪T u, u⟫_ℂ).re = _
    rw [hcast, hy_norm_sq]
  have hinner_lhs : RCLike.re ⟪kuboAndoMean f A B x, x⟫_ℂ =
      RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪cfc f X u, u⟫_ℂ := by
    rw [kuboAndoMean_def, CFC.conjSqrt_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hsqrtA_sa.isSymmetric.apply_clm]
    exact hscale_re (cfc f X)
  have hsqrt_inv_mul : CFC.sqrt A⁻¹ʳ * CFC.sqrt A = 1 := by
    rw [CFC.sqrt_ringInverse]
    exact Ring.inverse_mul_cancel (CFC.sqrt A)
      (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hA).1
  have hsqrt_inv_sa : IsSelfAdjoint (CFC.sqrt A⁻¹ʳ) := (CFC.sqrt_nonneg A⁻¹ʳ).isSelfAdjoint
  have hXu : RCLike.re ⟪X u, u⟫_ℂ = RCLike.re ⟪B x, x⟫_ℂ / RCLike.re ⟪A x, x⟫_ℂ := by
    have hX_def : X = CFC.sqrt A⁻¹ʳ * B * CFC.sqrt A⁻¹ʳ := CFC.conjSqrt_apply
    have hXy : ⟪X y, y⟫_ℂ = ⟪B x, x⟫_ℂ := by
      rw [hX_def, mul_apply_eq_comp, mul_apply_eq_comp,
        hsqrt_inv_sa.isSymmetric.apply_clm]
      have h1 : CFC.sqrt A⁻¹ʳ y = x := by
        change (CFC.sqrt A⁻¹ʳ * CFC.sqrt A) x = x
        rw [hsqrt_inv_mul]
        rfl
      rw [h1]
    have hXy_re := hscale_re X
    rw [hXy] at hXy_re
    exact (eq_div_iff hAx_pos.ne').mpr (by linarith)
  have hjensen := PaperLib.ContinuousLinearMap.apply_re_inner_le_re_inner_cfc
    hX_sa hX_spec hf_cont.neg hf_conc.neg hu_norm
  have hcfc_neg : cfc (-f) X = -cfc f X := cfc_neg f X
  rw [Pi.neg_apply, hcfc_neg, neg_apply, inner_neg_left, map_neg, neg_le_neg_iff, hXu] at hjensen
  rw [hinner_lhs]
  exact mul_le_mul_of_nonneg_left hjensen hAx_pos.le

/-! ### Interpolational Paths and Proposition 1.1 -/

/-- **Interpolational path (Uhlmann's interpolation) for a symmetric operator mean $\sigma_f$**
(`main.tex` lines 130–135, properties `(c1)`–`(c3)`):
a family of binary operations $\sigma_t$ ($t \in [0, 1]$) on $\mathcal{B}(\mathcal{H})$ is an
interpolational path for the symmetric operator mean $\sigma = \sigma_f$ if for all strictly
positive $A, B \in \mathcal{B}(\mathcal{H})$:
* `(c1)` $A \sigma_0 B = A$, $A \sigma_1 B = B$, and $A \sigma_{1/2} B = A \sigma_f B$;
* `(c2)` $(A \sigma_\alpha B) \sigma_f (A \sigma_\beta B) = A \sigma_{(\alpha + \beta)/2} B$
  for all $\alpha, \beta \in [0, 1]$;
* `(c3)` $\alpha \in [0, 1] \mapsto A \sigma_\alpha B$ is norm continuous;
together with preservation of strict positivity along the path. -/
structure IsInterpolationalPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℝ → ℝ)
    (σ_path : ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E)) : Prop where
  continuousOn_f : ContinuousOn f (Ioi 0)
  concaveOn_f : ConcaveOn ℝ (Ioi 0) f
  f_one : f 1 = 1
  f_pos : ∀ u > 0, 0 < f u
  f_symm : ∀ u > 0, u * f u⁻¹ = f u
  strictlyPositive : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyPositive (σ_path t A B)
  at_zero : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    σ_path 0 A B = A
  at_one : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    σ_path 1 A B = B
  at_half : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    σ_path (1 / 2) A B = kuboAndoMean f A B
  midpoint_mean : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1,
      kuboAndoMean f (σ_path α A B) (σ_path β A B) = σ_path ((α + β) / 2) A B
  continuousOn_path : ∀ {A B : E →L[ℂ] E}, IsStrictlyPositive A → IsStrictlyPositive B →
    ContinuousOn (fun α ↦ σ_path α A B) (Icc 0 1)

/-- Key midpoint inequality in the proof of **Proposition 1.1** (`main.tex` lines 151–162):
$$\mathrm{Re}\langle (A \sigma_{(t + s)/2} B) x, x \rangle \le
  \mathrm{Re}\langle (A \sigma_t B) x, x \rangle \sigma_f
  \mathrm{Re}\langle (A \sigma_s B) x, x \rangle.$$ -/
theorem re_inner_interpolationalPath_midpoint_le_scalarMean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {f : ℝ → ℝ}
    {σ_path : ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E)}
    (hpath : IsInterpolationalPath f σ_path)
    {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (x : E) :
    RCLike.re ⟪σ_path ((t + s) / 2) A B x, x⟫_ℂ ≤
      scalarMean f (RCLike.re ⟪σ_path t A B x, x⟫_ℂ) (RCLike.re ⟪σ_path s A B x, x⟫_ℂ) := by
  rw [← hpath.midpoint_mean hA hB t ht s hs]
  exact re_inner_kuboAndoMean_le_scalarMean hpath.continuousOn_f hpath.concaveOn_f
    (hpath.strictlyPositive hA hB t ht) (hpath.strictlyPositive hA hB s hs) x

private lemma real_midpoint_eq {t s : ℝ} : midpoint ℝ t s = (t + s) / 2 := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  ring

/-- **Proposition 1.1, part 1** (`main.tex` Proposition 1.1, ``, lines 144–158):
for strictly positive operators $A, B \in \mathcal{B}(\mathcal{H})$ and any interpolational path
$\sigma_t$ of a symmetric operator mean $\sigma$, the function
$$f(t) = \mathrm{Re}\langle (A \sigma_t B) x, x \rangle$$
is convex on $[0, 1]$. -/
theorem proposition_1_1_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : ℝ → ℝ}
    {σ_path : ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E)}
    (hpath : IsInterpolationalPath f σ_path)
    {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ RCLike.re ⟪σ_path t A B x, x⟫_ℂ) := by
  have hcont : ContinuousOn (fun t ↦ RCLike.re ⟪σ_path t A B x, x⟫_ℂ) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ (σ_path t A B) x) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℂ E x).continuous.comp_continuousOn (hpath.continuousOn_path hA hB)
    have h2 : ContinuousOn (fun t ↦ ⟪σ_path t A B x, x⟫_ℂ) (Icc 0 1) :=
      ContinuousOn.inner h1 continuousOn_const
    exact RCLike.continuous_re.comp_continuousOn h2
  refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hcont.upperSemicontinuousOn ?_
  intro t ht s hs
  rw [real_midpoint_eq]
  by_cases hx : x = 0
  · simp [hx]
  have hmid := re_inner_interpolationalPath_midpoint_le_scalarMean hpath hA hB ht hs x
  have hpos_t : 0 < RCLike.re ⟪σ_path t A B x, x⟫_ℂ :=
    re_inner_pos_of_isStrictlyPositive (hpath.strictlyPositive hA hB t ht) hx
  have hpos_s : 0 < RCLike.re ⟪σ_path s A B x, x⟫_ℂ :=
    re_inner_pos_of_isStrictlyPositive (hpath.strictlyPositive hA hB s hs) hx
  exact hmid.trans (scalarMean_le_average hpath.concaveOn_f hpath.f_one hpath.f_symm hpos_t hpos_s)

/-- **Proposition 1.1, part 2** (`main.tex` Proposition 1.1, ``, lines 147–163):
if further $\sigma \le \sharp$ (i.e., $f(u) \le \sqrt{u}$ for all $u > 0$), then
$t \mapsto \mathrm{Re}\langle (A \sigma_t B) x, x \rangle$ is log-convex on $[0, 1]$ for
every nonzero $x \in \mathcal{H}$. -/
theorem proposition_1_1_log_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : ℝ → ℝ}
    {σ_path : ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E)}
    (hpath : IsInterpolationalPath f σ_path) (hle_geom : ∀ u > 0, f u ≤ Real.sqrt u)
    {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B)
    {x : E} (hx : x ≠ 0) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ Real.log (RCLike.re ⟪σ_path t A B x, x⟫_ℂ)) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < RCLike.re ⟪σ_path t A B x, x⟫_ℂ := fun t ht ↦
    re_inner_pos_of_isStrictlyPositive (hpath.strictlyPositive hA hB t ht) hx
  have hcont_inner : ContinuousOn (fun t ↦ RCLike.re ⟪σ_path t A B x, x⟫_ℂ) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ (σ_path t A B) x) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℂ E x).continuous.comp_continuousOn (hpath.continuousOn_path hA hB)
    have h2 : ContinuousOn (fun t ↦ ⟪σ_path t A B x, x⟫_ℂ) (Icc 0 1) :=
      ContinuousOn.inner h1 continuousOn_const
    exact RCLike.continuous_re.comp_continuousOn h2
  have hcont : ContinuousOn (fun t ↦ Real.log (RCLike.re ⟪σ_path t A B x, x⟫_ℂ)) (Icc 0 1) :=
    ContinuousOn.log hcont_inner fun t ht ↦ (hpos t ht).ne'
  refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1) hcont.upperSemicontinuousOn ?_
  intro t ht s hs
  rw [real_midpoint_eq]
  have hpt := hpos t ht
  have hps := hpos s hs
  have hpm := hpos ((t + s) / 2) ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hstep1 := re_inner_interpolationalPath_midpoint_le_scalarMean hpath hA hB ht hs x
  have hstep2 := scalarMean_le_sqrt_mul hle_geom hpt hps
  have hle_sqrt := hstep1.trans hstep2
  have hlog := Real.log_le_log hpm hle_sqrt
  rwa [Real.log_sqrt (mul_pos hpt hps).le, Real.log_mul hpt.ne' hps.ne'] at hlog

/-- **Proposition 1.1** (`main.tex` Proposition 1.1, ``): combined convexity and
log-convexity statement for $t \mapsto \mathrm{Re}\langle (A \sigma_t B) x, x \rangle$. -/
theorem proposition_1_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : ℝ → ℝ}
    {σ_path : ℝ → (E →L[ℂ] E) → (E →L[ℂ] E) → (E →L[ℂ] E)}
    (hpath : IsInterpolationalPath f σ_path)
    {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x : E) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ RCLike.re ⟪σ_path t A B x, x⟫_ℂ) ∧
      ((∀ u > 0, f u ≤ Real.sqrt u) → x ≠ 0 →
        ConvexOn ℝ (Icc 0 1) (fun t ↦ Real.log (RCLike.re ⟪σ_path t A B x, x⟫_ℂ))) :=
  ⟨proposition_1_1_convex hpath hA hB x, fun hle hx ↦
    proposition_1_1_log_convex hpath hle hA hB hx⟩

/-! ### Canonical Interpolational Paths and Remark 1.1 (McCarthy Refinements) -/

/-- Weighted geometric mean $A \sharp_t B = A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}$ on bounded
Hilbert-space operators (`main.tex` line 137). -/
def operatorWeightedGeometricMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (t : ℝ) (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  CFC.conjSqrt A ((CFC.conjSqrt A⁻¹ʳ B) ^ t)

theorem operatorWeightedGeometricMean_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (t : ℝ) (A B : E →L[ℂ] E) :
    operatorWeightedGeometricMean t A B = CFC.conjSqrt A ((CFC.conjSqrt A⁻¹ʳ B) ^ t) := by rfl

@[simp]
theorem operatorWeightedGeometricMean_one_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (t : ℝ) (B : E →L[ℂ] E) :
    operatorWeightedGeometricMean t (1 : E →L[ℂ] E) B = B ^ t := by
  simp [operatorWeightedGeometricMean_def, CFC.conjSqrt_apply]

private lemma re_inner_rpow_pos_of_isStrictlyPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ≠ 0) :
    0 < RCLike.re ⟪(B ^ t) x, x⟫_ℂ := by
  have hnorm : ‖(B ^ (t / 2)) x‖ ^ 2 = RCLike.re ⟪(B ^ t) x, x⟫_ℂ := by
    have := norm_rpow_apply_sq hB.nonneg (by linarith [ht.1] : 0 ≤ t / 2) x
    ring_nf at this ⊢
    exact this
  rw [← hnorm]
  have hne : (B ^ (t / 2)) x ≠ 0 := by
    intro h0
    have hcomp : B ^ (1 : ℝ) = (B ^ (1 - t / 2)) ∘L (B ^ (t / 2)) := by
      have h1 : (1 : ℝ) = (1 - t / 2) + t / 2 := by ring
      conv_lhs => rw [h1]
      exact rpow_add_of_nonneg hB.nonneg (by linarith [ht.2]) (by linarith [ht.1])
    rw [CFC.rpow_one B hB.nonneg] at hcomp
    have hBx : B x = 0 := by
      conv_lhs => rw [hcomp]
      rw [comp_apply, h0, map_zero]
    have hB_pos := re_inner_pos_of_isStrictlyPositive hB hx
    rw [hBx, inner_zero_left, map_zero] at hB_pos
    exact lt_irrefl 0 hB_pos
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

private lemma re_inner_mono_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P Q : E →L[ℂ] E} (hPQ : P ≤ Q) (x : E) :
    RCLike.re ⟪P x, x⟫_ℂ ≤ RCLike.re ⟪Q x, x⟫_ℂ := by
  have hsub : 0 ≤ Q - P := sub_nonneg.mpr hPQ
  have hpos := hsub.re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, map_sub, zero_apply, inner_zero_left, map_zero] at hpos
  linarith

/-- For a strictly positive operator $B \in \mathcal{B}(\mathcal{H})$, weights $a, b \ge 0$ with
$a + b = 1$, exponents $t_1, t_2 \in [0, 1]$, and any $x \in \mathcal{H}$,
$$\mathrm{Re}\langle B^{a t_1 + b t_2} x, x \rangle \le
  \left(\mathrm{Re}\langle B^{t_1} x, x \rangle\right)^a
  \left(\mathrm{Re}\langle B^{t_2} x, x \rangle\right)^b.$$ -/
theorem re_inner_rpow_convex_comb_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : E) :
    RCLike.re ⟪(B ^ (a * t₁ + b * t₂)) x, x⟫_ℂ ≤
      (RCLike.re ⟪(B ^ t₁) x, x⟫_ℂ) ^ a * (RCLike.re ⟪(B ^ t₂) x, x⟫_ℂ) ^ b := by
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero, inner_zero_left]
    exact mul_nonneg (Real.rpow_nonneg le_rfl a) (Real.rpow_nonneg le_rfl b)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set u₁ : ℝ := RCLike.re ⟪(B ^ t₁) x, x⟫_ℂ
  set u₂ : ℝ := RCLike.re ⟪(B ^ t₂) x, x⟫_ℂ
  have hu₁ : 0 < u₁ := re_inner_rpow_pos_of_isStrictlyPositive hB ht₁ hx
  have hu₂ : 0 < u₂ := re_inner_rpow_pos_of_isStrictlyPositive hB ht₂ hx
  have hB_sa : IsSelfAdjoint B := hB.isSelfAdjoint
  have hB_spec : ∀ r ∈ spectrum ℝ B, 0 < r :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hB).2
  set c₁ : ℝ := u₁ ^ a * u₂ ^ b * (a / u₁)
  set c₂ : ℝ := u₁ ^ a * u₂ ^ b * (b / u₂)
  have hspec_ineq : ∀ r ∈ spectrum ℝ B,
      r ^ (a * t₁ + b * t₂) ≤ c₁ * r ^ t₁ + c₂ * r ^ t₂ := by
    intro r hr
    have hr_pos : 0 < r := hB_spec r hr
    have hamgm := Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (Real.rpow_nonneg hr_pos.le t₁) hu₁.le)
      (div_nonneg (Real.rpow_nonneg hr_pos.le t₂) hu₂.le) hab
    rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le t₁) hu₁.le,
      Real.div_rpow (Real.rpow_nonneg hr_pos.le t₂) hu₂.le,
      div_mul_div_comm, ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le,
      ← Real.rpow_add hr_pos, mul_comm t₁ a, mul_comm t₂ b] at hamgm
    have hprod_pos : 0 < u₁ ^ a * u₂ ^ b := mul_pos (Real.rpow_pos_of_pos hu₁ a)
      (Real.rpow_pos_of_pos hu₂ b)
    have hmul := mul_le_mul_of_nonneg_left hamgm hprod_pos.le
    rw [mul_div_cancel₀ _ hprod_pos.ne'] at hmul
    calc r ^ (a * t₁ + b * t₂)
        ≤ u₁ ^ a * u₂ ^ b * (a * (r ^ t₁ / u₁) + b * (r ^ t₂ / u₂)) := hmul
      _ = c₁ * r ^ t₁ + c₂ * r ^ t₂ := by
          dsimp [c₁, c₂]
          ring
  have hcont_t1 : ContinuousOn (fun r : ℝ ↦ r ^ t₁) (spectrum ℝ B) :=
    (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hB_spec r hr).ne')
  have hcont_t2 : ContinuousOn (fun r : ℝ ↦ r ^ t₂) (spectrum ℝ B) :=
    (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hB_spec r hr).ne')
  have hcont_t12 : ContinuousOn (fun r : ℝ ↦ r ^ (a * t₁ + b * t₂)) (spectrum ℝ B) :=
    (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hB_spec r hr).ne')
  have hcfc_le : cfc (fun r : ℝ ↦ r ^ (a * t₁ + b * t₂)) B ≤
      cfc (fun r : ℝ ↦ c₁ * r ^ t₁ + c₂ * r ^ t₂) B :=
    cfc_mono (hf := hcont_t12)
      (hg := (continuousOn_const.mul hcont_t1).add (continuousOn_const.mul hcont_t2)) hspec_ineq
  have hcfc_rhs : cfc (fun r : ℝ ↦ c₁ * r ^ t₁ + c₂ * r ^ t₂) B =
      c₁ • (B ^ t₁) + c₂ • (B ^ t₂) := by
    rw [CFC.rpow_eq_cfc_real hB.nonneg, CFC.rpow_eq_cfc_real hB.nonneg,
      ← cfc_const_mul c₁ _ B hcont_t1, ← cfc_const_mul c₂ _ B hcont_t2,
      ← cfc_add (f := fun r : ℝ ↦ c₁ * r ^ t₁) (g := fun r : ℝ ↦ c₂ * r ^ t₂)
        (hf := continuousOn_const.mul hcont_t1) (hg := continuousOn_const.mul hcont_t2)]
  rw [← CFC.rpow_eq_cfc_real hB.nonneg, hcfc_rhs] at hcfc_le
  have hinner_le := re_inner_mono_of_le hcfc_le x
  rw [add_apply, smul_apply, smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c₁,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c₂,
    inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_ofReal, RCLike.conj_ofReal, map_add,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul] at hinner_le
  have hrhs_eq : c₁ * u₁ + c₂ * u₂ = u₁ ^ a * u₂ ^ b := by
    dsimp [c₁, c₂]
    have h1 : a / u₁ * u₁ = a := div_mul_cancel₀ a hu₁.ne'
    have h2 : b / u₂ * u₂ = b := div_mul_cancel₀ b hu₂.ne'
    calc u₁ ^ a * u₂ ^ b * (a / u₁) * u₁ + u₁ ^ a * u₂ ^ b * (b / u₂) * u₂
        = u₁ ^ a * u₂ ^ b * (a / u₁ * u₁ + b / u₂ * u₂) := by ring
      _ = u₁ ^ a * u₂ ^ b * (a + b) := by rw [h1, h2]
      _ = u₁ ^ a * u₂ ^ b := by rw [hab, mul_one]
  exact hinner_le.trans_eq hrhs_eq

/-- **Remark 1.1, log-convexity** (`main.tex` Remark 1.1, lines 165–167):
for any strictly positive operator $B \in \mathcal{B}(\mathcal{H})$ and nonzero $x \in \mathcal{H}$,
the function $f(t) = \mathrm{Re}\langle B^t x, x \rangle$ is log-convex (and convex) on
$[0, 1]$. -/
theorem remark_1_1_log_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B) {x : E} (hx : x ≠ 0) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ Real.log (RCLike.re ⟪(B ^ t) x, x⟫_ℂ)) ∧
      ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ RCLike.re ⟪(B ^ t) x, x⟫_ℂ) := by
  constructor
  · refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpos1 := re_inner_rpow_pos_of_isStrictlyPositive hB ht₁ hx
    have hpos2 := re_inner_rpow_pos_of_isStrictlyPositive hB ht₂ hx
    have ht12 : a * t₁ + b * t₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2, hab]⟩
    have hpos12 := re_inner_rpow_pos_of_isStrictlyPositive hB ht12 hx
    have hle := re_inner_rpow_convex_comb_le hB ht₁ ht₂ ha hb hab x
    have hlog := Real.log_le_log hpos12 hle
    rwa [Real.log_mul (Real.rpow_pos_of_pos hpos1 a).ne' (Real.rpow_pos_of_pos hpos2 b).ne',
      Real.log_rpow hpos1, Real.log_rpow hpos2] at hlog
  · refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpos1 := re_inner_rpow_pos_of_isStrictlyPositive hB ht₁ hx
    have hpos2 := re_inner_rpow_pos_of_isStrictlyPositive hB ht₂ hx
    have hle := re_inner_rpow_convex_comb_le hB ht₁ ht₂ ha hb hab x
    exact hle.trans (Real.geom_mean_le_arith_mean2_weighted ha hb hpos1.le hpos2.le hab)

/-- **Remark 1.1, first multiplicative McCarthy refinement** (`main.tex` Remark 1.1, line 168):
for a strictly positive operator $B \in \mathcal{B}(\mathcal{H})$, a unit vector $x \in \mathcal{H}$
($\|x\| = 1$), and $t \in [0, 1]$ with $r = \min\{t, 1 - t\}$,
$$\mathrm{Re}\langle B^t x, x \rangle \le
  \left(\frac{\mathrm{Re}\langle B^{1/2} x, x \rangle}
    {(\mathrm{Re}\langle B x, x \rangle)^{1/2}}\right)^{2 r}
  \left(\mathrm{Re}\langle B x, x \rangle\right)^t.$$ -/
theorem remark_1_1_mccarthy_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    RCLike.re ⟪(B ^ t) x, x⟫_ℂ ≤
      (RCLike.re ⟪(B ^ (1 / 2 : ℝ)) x, x⟫_ℂ /
        (RCLike.re ⟪B x, x⟫_ℂ) ^ (1 / 2 : ℝ)) ^ (2 * min t (1 - t)) *
      (RCLike.re ⟪B x, x⟫_ℂ) ^ t := by
  have hx_ne : x ≠ 0 := by
    intro h0
    simp [h0] at hx
  have hlog_conv := (remark_1_1_log_convex hB hx_ne).1
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < RCLike.re ⟪(B ^ s) x, x⟫_ℂ := fun s hs ↦
    re_inner_rpow_pos_of_isStrictlyPositive hB hs hx_ne
  have h1 := lemma_1_1_log_convex_lower hpos hlog_conv (a := 0) (b := 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ht
  have hf0 : RCLike.re ⟪(B ^ (0 : ℝ)) x, x⟫_ℂ = 1 := by
    rw [CFC.rpow_zero B hB.nonneg]
    change RCLike.re ⟪x, x⟫_ℂ = 1
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hx, one_pow]
  have hf1 : RCLike.re ⟪(B ^ (1 : ℝ)) x, x⟫_ℂ = RCLike.re ⟪B x, x⟫_ℂ := by
    rw [CFC.rpow_one B hB.nonneg]
  have harg_t : (1 - t) * (0 : ℝ) + t * 1 = t := by ring
  have harg_half : ((0 : ℝ) + 1) / 2 = 1 / 2 := by ring
  rw [harg_t, harg_half, hf0, hf1, one_mul, Real.one_rpow, one_mul,
    Real.sqrt_eq_rpow] at h1
  exact h1

/-- **Remark 1.1, second multiplicative McCarthy refinement** (`main.tex` Remark 1.1, line 170):
for a strictly positive operator $B \in \mathcal{B}(\mathcal{H})$, a unit vector $x \in \mathcal{H}$
($\|x\| = 1$), and $t \in [0, 1]$ with $R = \max\{t, 1 - t\}$,
$$\left(\mathrm{Re}\langle B x, x \rangle\right)^t \le
  \left(\frac{(\mathrm{Re}\langle B x, x \rangle)^{1/2}}
    {\mathrm{Re}\langle B^{1/2} x, x \rangle}\right)^{2 R}
  \mathrm{Re}\langle B^t x, x \rangle.$$ -/
theorem remark_1_1_mccarthy_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (RCLike.re ⟪B x, x⟫_ℂ) ^ t ≤
      ((RCLike.re ⟪B x, x⟫_ℂ) ^ (1 / 2 : ℝ) /
        RCLike.re ⟪(B ^ (1 / 2 : ℝ)) x, x⟫_ℂ) ^ (2 * max t (1 - t)) *
      RCLike.re ⟪(B ^ t) x, x⟫_ℂ := by
  have hx_ne : x ≠ 0 := by
    intro h0
    simp [h0] at hx
  have hlog_conv := (remark_1_1_log_convex hB hx_ne).1
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < RCLike.re ⟪(B ^ s) x, x⟫_ℂ := fun s hs ↦
    re_inner_rpow_pos_of_isStrictlyPositive hB hs hx_ne
  have h1 := lemma_1_1_log_convex_upper hpos hlog_conv (a := 0) (b := 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ht
  have hf0 : RCLike.re ⟪(B ^ (0 : ℝ)) x, x⟫_ℂ = 1 := by
    rw [CFC.rpow_zero B hB.nonneg]
    change RCLike.re ⟪x, x⟫_ℂ = 1
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hx, one_pow]
  have hf1 : RCLike.re ⟪(B ^ (1 : ℝ)) x, x⟫_ℂ = RCLike.re ⟪B x, x⟫_ℂ := by
    rw [CFC.rpow_one B hB.nonneg]
  have harg_t : (1 - t) * (0 : ℝ) + t * 1 = t := by ring
  have harg_half : ((0 : ℝ) + 1) / 2 = 1 / 2 := by ring
  rw [harg_t, harg_half, hf0, hf1, one_mul, Real.one_rpow, one_mul,
    Real.sqrt_eq_rpow] at h1
  exact h1

/-- **Remark 1.1** (`main.tex` Remark 1.1, lines 165–172): combined two-sided multiplicative
refinements of McCarthy's inequalities. -/
theorem remark_1_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    RCLike.re ⟪(B ^ t) x, x⟫_ℂ ≤
        (RCLike.re ⟪(B ^ (1 / 2 : ℝ)) x, x⟫_ℂ /
          (RCLike.re ⟪B x, x⟫_ℂ) ^ (1 / 2 : ℝ)) ^ (2 * min t (1 - t)) *
        (RCLike.re ⟪B x, x⟫_ℂ) ^ t ∧
      (RCLike.re ⟪B x, x⟫_ℂ) ^ t ≤
        ((RCLike.re ⟪B x, x⟫_ℂ) ^ (1 / 2 : ℝ) /
          RCLike.re ⟪(B ^ (1 / 2 : ℝ)) x, x⟫_ℂ) ^ (2 * max t (1 - t)) *
        RCLike.re ⟪(B ^ t) x, x⟫_ℂ :=
  ⟨remark_1_1_mccarthy_lower hB hx ht, remark_1_1_mccarthy_upper hB hx ht⟩

private lemma isStrictlyPositive_smul_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsStrictlyPositive A)
    {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (c • A) := by
  refine IsUnit.isStrictlyPositive ?_ (smul_nonneg hc.le hA.nonneg)
  have h1 : c • A = algebraMap ℝ (E →L[ℂ] E) c * A :=
    (Algebra.smul_def c A).symm
  rw [h1]
  exact ((isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ (E →L[ℂ] E))).mul hA.isUnit

/-- The Kubo–Ando operator mean associated with $f(u) = (1 + u) / 2$ coincides with the symmetric
arithmetic mean $(1 / 2) A + (1 / 2) B$ for strictly positive $A$ and $B \ge 0$. -/
theorem kuboAndoMean_arithmetic_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A B : E →L[ℂ] E} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    kuboAndoMean (fun u : ℝ ↦ (1 + u) / 2) A B = weightedArithmeticMean (1 / 2) A B := by
  rw [kuboAndoMean_def, weightedArithmeticMean_def]
  set X : E →L[ℂ] E := CFC.conjSqrt A⁻¹ʳ B
  have hX_sa : IsSelfAdjoint X := (TauCeti.conjSqrt_nonneg A⁻¹ʳ hB).isSelfAdjoint
  have hcfc : cfc (fun u : ℝ ↦ (1 + u) / 2) X = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • X := by
    have hfun : (fun u : ℝ ↦ (1 + u) / 2) = fun u : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * u := by
      ext u; ring
    rw [hfun, cfc_add (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun u : ℝ ↦ (1 / 2 : ℝ) * u)
      (hf := continuousOn_const) (hg := continuousOn_const.mul continuousOn_id),
      cfc_const (1 / 2 : ℝ) X hX_sa,
      cfc_const_mul (1 / 2 : ℝ) (fun u : ℝ ↦ u) X continuousOn_id,
      cfc_id' ℝ X hX_sa, Algebra.algebraMap_eq_smul_one]
  have hsqrt_unit : IsUnit (CFC.sqrt A) :=
    (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hA).1
  have hconj_X : CFC.conjSqrt A X = B := by
    dsimp [X]
    rw [CFC.conjSqrt_apply, CFC.conjSqrt_apply, CFC.sqrt_ringInverse,
      ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel (CFC.sqrt A) hsqrt_unit,
      one_mul, mul_assoc, Ring.inverse_mul_cancel (CFC.sqrt A) hsqrt_unit, mul_one]
  rw [hcfc, map_add, map_smul, map_smul, CFC.conjSqrt_one A hA.nonneg, hconj_X]
  module

/-- The weighted arithmetic mean path $A \nabla_t B = (1 - t) A + t B$ satisfies
`IsInterpolationalPath` with representing function $f(u) = (1 + u) / 2$
(`main.tex` line 137). -/
theorem isInterpolationalPath_weightedArithmeticMean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    IsInterpolationalPath (E := E) (fun u : ℝ ↦ (1 + u) / 2) weightedArithmeticMean where
  continuousOn_f := (continuousOn_const.add continuousOn_id).div_const 2
  concaveOn_f := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  f_one := by norm_num
  f_pos := fun u hu ↦ by linarith
  f_symm := fun u hu ↦ by
    have : u ≠ 0 := hu.ne'
    field_simp
    ring
  strictlyPositive := fun {A B} hA hB t ht ↦ by
    rw [weightedArithmeticMean_def]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hA
    · refine isStrictlyPositive_add (Or.inr ⟨smul_nonneg (sub_nonneg.mpr ht.2) hA.nonneg,
        isStrictlyPositive_smul_of_pos hB ht_pos⟩)
  at_zero := fun _ _ ↦ weightedArithmeticMean_zero _ _
  at_one := fun _ _ ↦ weightedArithmeticMean_one _ _
  at_half := fun hA hB ↦ (kuboAndoMean_arithmetic_eq hA hB.nonneg).symm
  midpoint_mean := fun {A B} hA hB α hα β hβ ↦ by
    have hα_pos : IsStrictlyPositive (weightedArithmeticMean α A B) := by
      rw [weightedArithmeticMean_def]
      rcases eq_or_lt_of_le hα.1 with rfl | hα_lt
      · simpa using hA
      · exact isStrictlyPositive_add (Or.inr ⟨smul_nonneg (sub_nonneg.mpr hα.2) hA.nonneg,
          isStrictlyPositive_smul_of_pos hB hα_lt⟩)
    have hβ_nonneg : 0 ≤ weightedArithmeticMean β A B :=
      add_nonneg (smul_nonneg (sub_nonneg.mpr hβ.2) hA.nonneg)
        (smul_nonneg hβ.1 hB.nonneg)
    rw [kuboAndoMean_arithmetic_eq hα_pos hβ_nonneg]
    simp only [weightedArithmeticMean_def]
    module
  continuousOn_path := fun _ _ ↦ by
    simp only [weightedArithmeticMean_def]
    exact (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn

end Papers.arxiv_2104_12931

end
