module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# QPSK Multilevel Constellation, Convexity Secants, and Two-Stage LLRs

This module formalizes the QPSK multilevel constellation geometry, two-level set partitioning,
repaired strict-convexity secant inequalities together with counterexamples to the unshifted
secant inequality in the source paper, and the two-stage soft-decision log-likelihood ratios
(LLRs) and SNR/rate identities for repetition-aided multilevel coding over the complex AWGN
channel.

## Main declarations

- `Papers.arxiv_2105_11272.qpskPoint`, `Papers.arxiv_2105_11272.qpskPoint_def`,
  `Papers.arxiv_2105_11272.qpskPoint_zero`, `Papers.arxiv_2105_11272.qpskPoint_one`,
  `Papers.arxiv_2105_11272.qpskPoint_two`, `Papers.arxiv_2105_11272.qpskPoint_three`,
  `Papers.arxiv_2105_11272.norm_qpskPoint`, `Papers.arxiv_2105_11272.norm_sq_qpskPoint`,
  `Papers.arxiv_2105_11272.qpskPoint_injective`: QPSK signal points $q_1, q_2, q_3, q_4$ of
  amplitude $A$, constant-modulus norm identities, and injectivity for $A \neq 0$.
- `Papers.arxiv_2105_11272.qpskAlphabet`, `Papers.arxiv_2105_11272.qpskAlphabet_def`,
  `Papers.arxiv_2105_11272.mem_qpskAlphabet`, `Papers.arxiv_2105_11272.qpskAlphabet_card`,
  `Papers.arxiv_2105_11272.norm_sq_mem_qpskAlphabet`: the four-point QPSK constellation alphabet
  $\mathcal{Q}$, its cardinality $4$ for $A \neq 0$, and constant squared modulus $A^2$.
- `Papers.arxiv_2105_11272.qpskMap`, `Papers.arxiv_2105_11272.qpskMap_def`,
  `Papers.arxiv_2105_11272.qpskMap_false_false`, `Papers.arxiv_2105_11272.qpskMap_false_true`,
  `Papers.arxiv_2105_11272.qpskMap_true_false`, `Papers.arxiv_2105_11272.qpskMap_true_true`,
  `Papers.arxiv_2105_11272.qpskMap_injective`,
  `Papers.arxiv_2105_11272.qpskMap_mem_qpskAlphabet`,
  `Papers.arxiv_2105_11272.norm_sq_qpskMap`: two-level QPSK bit-to-symbol mapper
  $\mathcal{Q}(v^L, v^H)$, injectivity, alphabet membership, and constant energy.
- `Papers.arxiv_2105_11272.qpskLowSubset`, `Papers.arxiv_2105_11272.qpskLowSubset_def`,
  `Papers.arxiv_2105_11272.qpskLowSubset_false`, `Papers.arxiv_2105_11272.qpskLowSubset_true`,
  `Papers.arxiv_2105_11272.qpskHighSubset`, `Papers.arxiv_2105_11272.qpskHighSubset_def`,
  `Papers.arxiv_2105_11272.mem_qpskHighSubset`,
  `Papers.arxiv_2105_11272.disjoint_qpskLowSubset`,
  `Papers.arxiv_2105_11272.qpskLowSubset_union_eq_qpskAlphabet`,
  `Papers.arxiv_2105_11272.disjoint_qpskHighSubset`,
  `Papers.arxiv_2105_11272.qpskHighSubset_union_eq_qpskLowSubset`: two-level set partitioning of
  $\mathcal{Q}$ into low-level BPSK-like subsets and high-level singletons.
- `Papers.arxiv_2105_11272.strictConvexOn_Icc_secant_lt`,
  `Papers.arxiv_2105_11272.strictConvexOn_Icc_zero_secant_lt`,
  `Papers.arxiv_2105_11272.convexOn_Icc_secant_le`: repaired strict-convexity and convexity
  secant inequalities on $(x_a, x_b)$, $(0, x_b)$, and $[x_a, x_b]$.
- `Papers.arxiv_2105_11272.exists_strictConvexOn_not_lt_origin_secant`,
  `Papers.arxiv_2105_11272.exists_lt_origin_secant_not_convexOn`,
  `Papers.arxiv_2105_11272.exists_lt_zero_secant_Ioo_not_convexOn`,
  `Papers.arxiv_2105_11272.not_lt_secant_at_right_endpoint`,
  `Papers.arxiv_2105_11272.not_lt_affine_secant_at_right_endpoint`: compiled counterexamples
  refuting the literal unshifted closed-interval secant characterization and open-interval affine
  secant sufficiency.
- `Papers.arxiv_2105_11272.qpskLowLLR`, `Papers.arxiv_2105_11272.qpskLowLLR_def`,
  `Papers.arxiv_2105_11272.qpskLowLLR_eq`, `Papers.arxiv_2105_11272.qpskLowLLR_eq_log_cosh`,
  `Papers.arxiv_2105_11272.qpskLowLLR_pos_iff`: low-level soft-decision LLR, hyperbolic-cosine
  ratio identity, and quadrant decision equivalence $|y_{\mathrm{im}}| < |y_{\mathrm{re}}|$.
- `Papers.arxiv_2105_11272.qpskHighLLR`, `Papers.arxiv_2105_11272.qpskHighLLR_def`,
  `Papers.arxiv_2105_11272.qpskHighLLR_eq_conditional`,
  `Papers.arxiv_2105_11272.qpskHighLLR_eq_linear`: two-stage conditional high-level LLR and its
  exact linear form in $y_{\mathrm{re}}$ / $y_{\mathrm{im}}$.
- `Papers.arxiv_2105_11272.repetitionCodeRate`,
  `Papers.arxiv_2105_11272.repetitionCodeRate_def`,
  `Papers.arxiv_2105_11272.snrToDb`, `Papers.arxiv_2105_11272.snrToDb_def`,
  `Papers.arxiv_2105_11272.snrGainDb`, `Papers.arxiv_2105_11272.snrGainDb_def`,
  `Papers.arxiv_2105_11272.snrGainDb_eq_sub`: repetition-code rate and decibel SNR gain
  identities.

## Source correspondence

Formalizes Section I, Section II-B, and the simulation rate/SNR definitions of
`arXiv:2105.11272v1` (`convex-09.tex`):

- Section I (`convex-09.tex` lines 49–78, Fig. 1a–1c): `qpskPoint`, `qpskAlphabet`, `qpskMap`,
  `qpskLowSubset`, `qpskHighSubset`, and the two-level partition theorems.
- Section I (`convex-09.tex` lines 131–138, Eq. ``):
  `strictConvexOn_Icc_secant_lt`, `strictConvexOn_Icc_zero_secant_lt`, `convexOn_Icc_secant_le`,
  and counterexamples `exists_strictConvexOn_not_lt_origin_secant`,
  `exists_lt_origin_secant_not_convexOn`, `exists_lt_zero_secant_Ioo_not_convexOn`,
  `not_lt_secant_at_right_endpoint`, `not_lt_affine_secant_at_right_endpoint`.
- Section II-B (`convex-09.tex` lines 222–240, Eqs. `` and ``):
  `qpskLowLLR`, `qpskLowLLR_eq`, `qpskLowLLR_eq_log_cosh`, `qpskLowLLR_pos_iff`, `qpskHighLLR`,
  `qpskHighLLR_eq_conditional`, `qpskHighLLR_eq_linear`, `repetitionCodeRate`, `snrToDb`,
  `snrGainDb`, `snrGainDb_eq_sub`.

## Formalization notes

In Section I (`convex-09.tex`, lines 133–137, Eq. ``), the paper states that for
$x_b > x_a$, if $f(x) < \frac{y_b - y_a}{x_b - x_a} x$ holds for $x \in [x_a, x_b]$, then $f$ is
convex on $[x_a, x_b]$. This statement has four discrepancies:
1. Even when $f$ is strictly convex on $[x_a, x_b]$ (e.g., $f(x) = x^2 + 1$ on $[0, 1]$), the
   unshifted origin secant inequality fails because the vertical offset $f(x_a)$ and horizontal
   shift $(x - x_a)$ are omitted (`exists_strictConvexOn_not_lt_origin_secant`).
2. Conversely, satisfying $f(x) < \frac{f(x_b) - f(x_a)}{x_b - x_a} x$ on $[x_a, x_b]$ does not
   imply convexity of $f$ on $[x_a, x_b]$, as witnessed by the strictly concave function
   $f(x) = -x^2 - 1$ on $[0, 1]$ (`exists_lt_origin_secant_not_convexOn`).
3. Even when $x_a = 0$ and $f(0) = 0$, the strict secant inequality fails at the right endpoint
   $x = x_b \neq 0$ (`not_lt_secant_at_right_endpoint`), so strict convexity only yields the
   strict secant bound on the open interval $(0, x_b)$ (`strictConvexOn_Icc_zero_secant_lt`, and
   `strictConvexOn_Icc_secant_lt` on $(x_a, x_b)$ in general), while ordinary convexity yields the
   non-strict affine secant bound on $[x_a, x_b]$ (`convexOn_Icc_secant_le`).
4. Even with the corrected affine secant line $y(x) = \frac{f(x_b)}{x_b} x$ on the open interval
   $(0, x_b)$ and $f(0) = 0$, satisfying $f(x) < \frac{f(x_b)}{x_b} x$ on $(0, x_b)$ still does
   not imply that $f$ is convex on $[0, x_b]$, as witnessed by $f(x) = x^3 - 3x^2$ on $[0, 3]$
   (`exists_lt_zero_secant_Ioo_not_convexOn`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

/-! ### QPSK Constellation and Two-Level Set Partitioning -/

section Constellation

/-- The $k$-th point of the QPSK constellation of amplitude $A \in \mathbb{R}$, indexing
$q_1 = A + j0$, $q_2 = 0 + jA$, $q_3 = -A + j0$, and $q_4 = 0 - jA$ by `0, 1, 2, 3 : Fin 4`. -/
@[expose] def qpskPoint (A : ℝ) (k : Fin 4) : ℂ :=
  match k with
  | 0 => (A : ℂ)
  | 1 => Complex.I * A
  | 2 => (-A : ℂ)
  | 3 => -Complex.I * A

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskPoint`. -/
theorem qpskPoint_def (A : ℝ) (k : Fin 4) :
    qpskPoint A k = match k with
      | 0 => (A : ℂ)
      | 1 => Complex.I * A
      | 2 => (-A : ℂ)
      | 3 => -Complex.I * A :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskPoint` at index `0` ($q_1 = A + j0$). -/
@[simp]
theorem qpskPoint_zero (A : ℝ) : qpskPoint A 0 = (A : ℂ) := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskPoint` at index `1` ($q_2 = 0 + jA$). -/
@[simp]
theorem qpskPoint_one (A : ℝ) : qpskPoint A 1 = Complex.I * A := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskPoint` at index `2` ($q_3 = -A + j0$). -/
@[simp]
theorem qpskPoint_two (A : ℝ) : qpskPoint A 2 = (-A : ℂ) := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskPoint` at index `3` ($q_4 = 0 - jA$). -/
@[simp]
theorem qpskPoint_three (A : ℝ) : qpskPoint A 3 = -Complex.I * A := rfl

/-- Every QPSK constellation point of amplitude $A$ has Euclidean norm $|A|$. -/
theorem norm_qpskPoint (A : ℝ) (k : Fin 4) : ‖qpskPoint A k‖ = |A| := by
  fin_cases k <;> simp

/-- Every QPSK constellation point of amplitude $A$ has squared Euclidean norm $A^2$. -/
theorem norm_sq_qpskPoint (A : ℝ) (k : Fin 4) : ‖qpskPoint A k‖ ^ 2 = A ^ 2 := by
  rw [norm_qpskPoint, sq_abs]

/-- For nonzero amplitude $A \neq 0$, the four QPSK constellation points are pairwise distinct. -/
theorem qpskPoint_injective {A : ℝ} (hA : A ≠ 0) : Function.Injective (qpskPoint A) := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂
  all_goals first
    | rfl
    | (have hre := congrArg Complex.re h
       simp at hre
       exact absurd (by linarith : A = 0) hA)
    | (have him := congrArg Complex.im h
       simp at him
       exact absurd (by linarith : A = 0) hA)

/-- The four-point QPSK constellation alphabet $\mathcal{Q} = \{q_1, q_2, q_3, q_4\}$ of amplitude
$A \in \mathbb{R}$. -/
@[expose] def qpskAlphabet (A : ℝ) : Finset ℂ :=
  {qpskPoint A 0, qpskPoint A 1, qpskPoint A 2, qpskPoint A 3}

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskAlphabet`. -/
theorem qpskAlphabet_def (A : ℝ) :
    qpskAlphabet A = {qpskPoint A 0, qpskPoint A 1, qpskPoint A 2, qpskPoint A 3} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2105_11272.qpskAlphabet`. -/
@[simp]
theorem mem_qpskAlphabet (A : ℝ) (x : ℂ) :
    x ∈ qpskAlphabet A ↔
      x = (A : ℂ) ∨ x = Complex.I * A ∨ x = (-A : ℂ) ∨ x = -Complex.I * A := by
  simp [qpskAlphabet_def]

/-- For nonzero amplitude $A \neq 0$, the QPSK alphabet $\mathcal{Q}$ has cardinality $4$. -/
theorem qpskAlphabet_card {A : ℝ} (hA : A ≠ 0) : (qpskAlphabet A).card = 4 := by
  have hp : Function.Injective (qpskPoint A) := qpskPoint_injective hA
  rw [qpskAlphabet_def,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide)⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp.ne (by decide), hp.ne (by decide)⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact hp.ne (by decide)),
    Finset.card_singleton]

/-- Every element of `Papers.arxiv_2105_11272.qpskAlphabet A` has squared norm $A^2$. -/
theorem norm_sq_mem_qpskAlphabet {A : ℝ} {x : ℂ} (hx : x ∈ qpskAlphabet A) :
    ‖x‖ ^ 2 = A ^ 2 := by
  rw [qpskAlphabet_def] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact norm_sq_qpskPoint A 0
  · exact norm_sq_qpskPoint A 1
  · exact norm_sq_qpskPoint A 2
  · exact norm_sq_qpskPoint A 3

/-- Two-level QPSK bit-to-symbol mapper $\mathcal{Q}(v^L, v^H)$ corresponding to
$\mathbf{v} = [v^H, v^L]$: `(false, false) ↦ q₁`, `(false, true) ↦ q₃`,
`(true, false) ↦ q₂`, `(true, true) ↦ q₄`. -/
@[expose] def qpskMap (A : ℝ) (vL vH : Bool) : ℂ :=
  match vL, vH with
  | false, false => qpskPoint A 0
  | false, true => qpskPoint A 2
  | true, false => qpskPoint A 1
  | true, true => qpskPoint A 3

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskMap`. -/
theorem qpskMap_def (A : ℝ) (vL vH : Bool) :
    qpskMap A vL vH = match vL, vH with
      | false, false => qpskPoint A 0
      | false, true => qpskPoint A 2
      | true, false => qpskPoint A 1
      | true, true => qpskPoint A 3 :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskMap` at `(false, false)` ($v^L = 0, v^H = 0$). -/
@[simp]
theorem qpskMap_false_false (A : ℝ) : qpskMap A false false = (A : ℂ) := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskMap` at `(false, true)` ($v^L = 0, v^H = 1$). -/
@[simp]
theorem qpskMap_false_true (A : ℝ) : qpskMap A false true = (-A : ℂ) := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskMap` at `(true, false)` ($v^L = 1, v^H = 0$). -/
@[simp]
theorem qpskMap_true_false (A : ℝ) : qpskMap A true false = Complex.I * A := rfl

/-- Evaluation of `Papers.arxiv_2105_11272.qpskMap` at `(true, true)` ($v^L = 1, v^H = 1$). -/
@[simp]
theorem qpskMap_true_true (A : ℝ) : qpskMap A true true = -Complex.I * A := rfl

/-- For nonzero amplitude $A \neq 0$, the two-level QPSK mapper $\mathcal{Q}(v^L, v^H)$ is
injective on `Bool × Bool`. -/
theorem qpskMap_injective {A : ℝ} (hA : A ≠ 0) :
    Function.Injective (Function.uncurry (qpskMap A)) := by
  rintro ⟨vL₁, vH₁⟩ ⟨vL₂, vH₂⟩ h
  have hp : Function.Injective (qpskPoint A) := qpskPoint_injective hA
  cases vL₁ <;> cases vH₁ <;> cases vL₂ <;> cases vH₂ <;>
    simp only [Function.uncurry_apply_pair, qpskMap_def] at h ⊢
  all_goals exact absurd (hp h) (by decide)

/-- Every image of `Papers.arxiv_2105_11272.qpskMap A` lies in
`Papers.arxiv_2105_11272.qpskAlphabet A`. -/
theorem qpskMap_mem_qpskAlphabet (A : ℝ) (vL vH : Bool) :
    qpskMap A vL vH ∈ qpskAlphabet A := by
  cases vL <;> cases vH <;> simp [qpskAlphabet_def]

/-- Every mapped QPSK symbol $\mathcal{Q}(v^L, v^H)$ has squared norm $A^2$. -/
theorem norm_sq_qpskMap (A : ℝ) (vL vH : Bool) :
    ‖qpskMap A vL vH‖ ^ 2 = A ^ 2 :=
  norm_sq_mem_qpskAlphabet (qpskMap_mem_qpskAlphabet A vL vH)

/-- Low-level set-partition subset $\mathcal{Q}(v^L)$ of the QPSK constellation:
$\mathcal{Q}(v^L = 0) = \{q_1, q_3\}$ and $\mathcal{Q}(v^L = 1) = \{q_2, q_4\}$. -/
@[expose] def qpskLowSubset (A : ℝ) (vL : Bool) : Finset ℂ :=
  match vL with
  | false => {qpskPoint A 0, qpskPoint A 2}
  | true => {qpskPoint A 1, qpskPoint A 3}

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskLowSubset`. -/
theorem qpskLowSubset_def (A : ℝ) (vL : Bool) :
    qpskLowSubset A vL = match vL with
      | false => {qpskPoint A 0, qpskPoint A 2}
      | true => {qpskPoint A 1, qpskPoint A 3} :=
  rfl

/-- Low-level subset for $v^L = 0$ (`false`): $\{A, -A\}$. -/
@[simp]
theorem qpskLowSubset_false (A : ℝ) : qpskLowSubset A false = {(A : ℂ), (-A : ℂ)} := rfl

/-- Low-level subset for $v^L = 1$ (`true`): $\{jA, -jA\}$. -/
@[simp]
theorem qpskLowSubset_true (A : ℝ) :
    qpskLowSubset A true = {Complex.I * A, -Complex.I * A} := rfl

/-- High-level singleton subset $\mathcal{Q}(v^L, v^H) = \{\mathcal{Q}(v^L, v^H)\}$ in the
two-level QPSK set partition. -/
@[expose] def qpskHighSubset (A : ℝ) (vL vH : Bool) : Finset ℂ :=
  {qpskMap A vL vH}

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskHighSubset`. -/
theorem qpskHighSubset_def (A : ℝ) (vL vH : Bool) :
    qpskHighSubset A vL vH = {qpskMap A vL vH} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2105_11272.qpskHighSubset`. -/
@[simp]
theorem mem_qpskHighSubset (A : ℝ) (vL vH : Bool) (x : ℂ) :
    x ∈ qpskHighSubset A vL vH ↔ x = qpskMap A vL vH :=
  Finset.mem_singleton

/-- For nonzero amplitude $A \neq 0$, the two low-level QPSK subsets $\mathcal{Q}(v^L = 0)$ and
$\mathcal{Q}(v^L = 1)$ are disjoint. -/
theorem disjoint_qpskLowSubset {A : ℝ} (hA : A ≠ 0) :
    Disjoint (qpskLowSubset A false) (qpskLowSubset A true) := by
  have hp : Function.Injective (qpskPoint A) := qpskPoint_injective hA
  have h01 : qpskPoint A 0 ≠ qpskPoint A 1 := hp.ne (by decide)
  have h03 : qpskPoint A 0 ≠ qpskPoint A 3 := hp.ne (by decide)
  have h21 : qpskPoint A 2 ≠ qpskPoint A 1 := hp.ne (by decide)
  have h23 : qpskPoint A 2 ≠ qpskPoint A 3 := hp.ne (by decide)
  rw [qpskLowSubset_def, qpskLowSubset_def, Finset.disjoint_left]
  intro x hx0 hx1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
  rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
  · exact h01 h
  · exact h03 h
  · exact h21 h
  · exact h23 h

/-- The union of the two low-level subsets $\mathcal{Q}(v^L = 0)$ and $\mathcal{Q}(v^L = 1)$
equals the full QPSK constellation alphabet $\mathcal{Q}$. -/
theorem qpskLowSubset_union_eq_qpskAlphabet (A : ℝ) :
    qpskLowSubset A false ∪ qpskLowSubset A true = qpskAlphabet A := by
  ext x
  simp only [Finset.mem_union, qpskLowSubset_def, qpskAlphabet_def,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- For nonzero amplitude $A \neq 0$ and any low-level bit $v^L$, the two high-level singleton
subsets $\mathcal{Q}(v^L, v^H = 0)$ and $\mathcal{Q}(v^L, v^H = 1)$ are disjoint. -/
theorem disjoint_qpskHighSubset {A : ℝ} (hA : A ≠ 0) (vL : Bool) :
    Disjoint (qpskHighSubset A vL false) (qpskHighSubset A vL true) := by
  rw [qpskHighSubset_def, qpskHighSubset_def, Finset.disjoint_singleton]
  intro h
  have hinj := qpskMap_injective hA (a₁ := (vL, false)) (a₂ := (vL, true)) h
  simp at hinj

/-- For any low-level bit $v^L$, the union of the two high-level singleton subsets
$\mathcal{Q}(v^L, v^H = 0)$ and $\mathcal{Q}(v^L, v^H = 1)$ equals $\mathcal{Q}(v^L)$. -/
theorem qpskHighSubset_union_eq_qpskLowSubset (A : ℝ) (vL : Bool) :
    qpskHighSubset A vL false ∪ qpskHighSubset A vL true = qpskLowSubset A vL := by
  cases vL <;> ext x <;>
    simp only [Finset.mem_union, qpskHighSubset_def, qpskLowSubset_def, qpskMap_def,
      Finset.mem_insert, Finset.mem_singleton]

end Constellation

/-! ### Convexity Secant Inequalities and Counterexamples -/

section ConvexSecant

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is strictly convex on $[x_a, x_b]$ with $x_a < x_b$,
then for every interior point $x \in (x_a, x_b)$, $f(x)$ lies strictly below the affine secant
line joining $(x_a, f(x_a))$ and $(x_b, f(x_b))$. -/
theorem strictConvexOn_Icc_secant_lt {f : ℝ → ℝ} {x_a x_b x : ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc x_a x_b) f) (hab : x_a < x_b)
    (hx : x ∈ Set.Ioo x_a x_b) :
    f x < f x_a + ((f x_b - f x_a) / (x_b - x_a)) * (x - x_a) := by
  rcases hx with ⟨hxa, hxb⟩
  have hden : 0 < x_b - x_a := sub_pos.mpr hab
  set a : ℝ := (x_b - x) / (x_b - x_a)
  set b : ℝ := (x - x_a) / (x_b - x_a)
  have ha : 0 < a := div_pos (sub_pos.mpr hxb) hden
  have hb : 0 < b := div_pos (sub_pos.mpr hxa) hden
  have hab1 : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hconv : a • x_a + b • x_b = x := by
    dsimp [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : (x_b - x) * x_a + (x - x_a) * x_b = x * (x_b - x_a) := by ring
    rw [hnum, mul_div_cancel_right₀ x hden.ne']
  have hlt := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne ha hb hab1
  rw [hconv, smul_eq_mul, smul_eq_mul] at hlt
  have hrhs : a * f x_a + b * f x_b =
      f x_a + ((f x_b - f x_a) / (x_b - x_a)) * (x - x_a) := by
    dsimp [a, b]
    have ha' : (x_b - x) / (x_b - x_a) = 1 - (x - x_a) / (x_b - x_a) := by
      rw [one_sub_div hden.ne']
      ring_nf
    rw [ha']
    ring
  linarith

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is strictly convex on $[0, x_b]$ with $0 < x_b$ and
$f(0) = 0$, then for every interior point $x \in (0, x_b)$, $f(x) < \frac{f(x_b)}{x_b} x$. -/
theorem strictConvexOn_Icc_zero_secant_lt {f : ℝ → ℝ} {x_b x : ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc 0 x_b) f) (hb : 0 < x_b) (hf0 : f 0 = 0)
    (hx : x ∈ Set.Ioo 0 x_b) :
    f x < (f x_b / x_b) * x := by
  have h := strictConvexOn_Icc_secant_lt hf hb hx
  rw [hf0, zero_add, sub_zero, sub_zero, sub_zero] at h
  exact h

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is convex on $[x_a, x_b]$ with $x_a < x_b$, then for
every point $x \in [x_a, x_b]$, $f(x)$ lies on or below the affine secant line joining
$(x_a, f(x_a))$ and $(x_b, f(x_b))$. -/
theorem convexOn_Icc_secant_le {f : ℝ → ℝ} {x_a x_b x : ℝ}
    (hf : ConvexOn ℝ (Set.Icc x_a x_b) f) (hab : x_a < x_b)
    (hx : x ∈ Set.Icc x_a x_b) :
    f x ≤ f x_a + ((f x_b - f x_a) / (x_b - x_a)) * (x - x_a) := by
  rcases hx with ⟨hxa, hxb⟩
  have hden : 0 < x_b - x_a := sub_pos.mpr hab
  set a : ℝ := (x_b - x) / (x_b - x_a)
  set b : ℝ := (x - x_a) / (x_b - x_a)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxb) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxa) hden.le
  have hab1 : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hconv : a • x_a + b • x_b = x := by
    dsimp [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have hnum : (x_b - x) * x_a + (x - x_a) * x_b = x * (x_b - x_a) := by ring
    rw [hnum, mul_div_cancel_right₀ x hden.ne']
  have hle := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ ha hb hab1
  rw [hconv, smul_eq_mul, smul_eq_mul] at hle
  have hrhs : a * f x_a + b * f x_b =
      f x_a + ((f x_b - f x_a) / (x_b - x_a)) * (x - x_a) := by
    dsimp [a, b]
    have ha' : (x_b - x) / (x_b - x_a) = 1 - (x - x_a) / (x_b - x_a) := by
      rw [one_sub_div hden.ne']
      ring_nf
    rw [ha']
    ring
  linarith

/-- Counterexample showing that strict convexity on $[x_a, x_b]$ with $x_a < x_b$ does not imply
the unshifted origin-secant inequality $f(x) < \frac{f(x_b) - f(x_a)}{x_b - x_a} x$ on $[x_a, x_b]$,
witnessed by $f(x) = x^2 + 1$ on $[0, 1]$. -/
theorem exists_strictConvexOn_not_lt_origin_secant :
    ∃ (f : ℝ → ℝ) (x_a x_b : ℝ), x_a < x_b ∧ StrictConvexOn ℝ (Set.Icc x_a x_b) f ∧
      ¬ (∀ x ∈ Set.Icc x_a x_b, f x < ((f x_b - f x_a) / (x_b - x_a)) * x) := by
  refine ⟨fun x : ℝ ↦ x ^ 2 + 1, 0, 1, by norm_num, ?_, ?_⟩
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hdiff : a * (x ^ 2 + 1) + b * (y ^ 2 + 1) - ((a * x + b * y) ^ 2 + 1) =
        a * b * (x - y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hlt : (a * x + b * y) ^ 2 + 1 < a * (x ^ 2 + 1) + b * (y ^ 2 + 1) := by linarith
    simpa [smul_eq_mul] using hlt
  · intro h
    have h0 := h 0 (by norm_num)
    norm_num at h0

/-- Counterexample showing that satisfying $f(x) < \frac{f(x_b) - f(x_a)}{x_b - x_a} x$ for all
$x \in [x_a, x_b]$ with $x_a < x_b$ does not imply convexity of $f$ on $[x_a, x_b]$, witnessed by
the strictly concave function $f(x) = -x^2 - 1$ on $[0, 1]$. -/
theorem exists_lt_origin_secant_not_convexOn :
    ∃ (f : ℝ → ℝ) (x_a x_b : ℝ), x_a < x_b ∧
      (∀ x ∈ Set.Icc x_a x_b, f x < ((f x_b - f x_a) / (x_b - x_a)) * x) ∧
      ¬ ConvexOn ℝ (Set.Icc x_a x_b) f := by
  refine ⟨fun x : ℝ ↦ -x ^ 2 - 1, 0, 1, by norm_num, ?_, ?_⟩
  · intro x _
    have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg (x - 1 / 2)
    norm_num
    linarith
  · intro hf
    have hmid := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    norm_num at hmid

/-- Counterexample showing that even with $x_a = 0$, $f(0) = 0$, and the corrected affine secant
line on the open interval $(0, x_b)$, satisfying $f(x) < \frac{f(x_b)}{x_b} x$ for all
$x \in (0, x_b)$ does not imply convexity of $f$ on $[0, x_b]$, witnessed by
$f(x) = x^3 - 3x^2$ on $[0, 3]$. -/
theorem exists_lt_zero_secant_Ioo_not_convexOn :
    ∃ (f : ℝ → ℝ) (x_b : ℝ), 0 < x_b ∧ f 0 = 0 ∧
      (∀ x ∈ Set.Ioo 0 x_b, f x < (f x_b / x_b) * x) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 x_b) f := by
  refine ⟨fun x : ℝ ↦ x ^ 3 - 3 * x ^ 2, 3, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    have hfac : x ^ 3 - 3 * x ^ 2 = x ^ 2 * (x - 3) := by ring
    have hneg : x ^ 3 - 3 * x ^ 2 < 0 := by
      rw [hfac]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hx.1) (sub_neg.mpr hx.2)
    have hrhs : ((3 ^ 3 - 3 * (3 : ℝ) ^ 2) / 3) * x = 0 := by norm_num
    rw [hrhs]
    exact hneg
  · intro hf
    have hmid := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 3)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    norm_num at hmid

/-- Even when $f(0) = 0$, the strict origin-secant inequality fails at any nonzero right
endpoint $x_b \neq 0$, showing why strict convexity only yields the strict secant bound on the open
interval $(0, x_b)$. -/
theorem not_lt_secant_at_right_endpoint {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {x_b : ℝ} (hb : x_b ≠ 0) :
    ¬ (f x_b < ((f x_b - f 0) / (x_b - 0)) * x_b) := by
  rw [hf0, sub_zero, sub_zero, div_mul_cancel₀ _ hb]
  exact lt_irrefl _

/-- For any function $f \colon \mathbb{R} \to \mathbb{R}$ and distinct endpoints $x_a \neq x_b$,
the strict affine-secant inequality fails at the right endpoint $x_b$. -/
theorem not_lt_affine_secant_at_right_endpoint (f : ℝ → ℝ) {x_a x_b : ℝ} (hab : x_a ≠ x_b) :
    ¬ (f x_b < f x_a + ((f x_b - f x_a) / (x_b - x_a)) * (x_b - x_a)) := by
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm), add_sub_cancel]
  exact lt_irrefl _

end ConvexSecant

/-! ### Two-Stage Soft-Decision LLRs and Simulation Rate/SNR Identities -/

section SoftDecisionLLR

/-- Low-level soft-decision log-likelihood ratio $\mathrm{LLR}^L(y)$ for two-level QPSK
transmission over a complex AWGN channel of noise variance $\sigma^2$ and constellation amplitude
$A$. -/
@[expose] def qpskLowLLR (A σ : ℝ) (y : ℂ) : ℝ :=
  Real.log
    ((∑ vH : Bool, Real.exp (-‖y - qpskMap A false vH‖ ^ 2 / σ ^ 2)) /
      (∑ vH : Bool, Real.exp (-‖y - qpskMap A true vH‖ ^ 2 / σ ^ 2)))

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskLowLLR`. -/
theorem qpskLowLLR_def (A σ : ℝ) (y : ℂ) :
    qpskLowLLR A σ y =
      Real.log
        ((∑ vH : Bool, Real.exp (-‖y - qpskMap A false vH‖ ^ 2 / σ ^ 2)) /
          (∑ vH : Bool, Real.exp (-‖y - qpskMap A true vH‖ ^ 2 / σ ^ 2))) :=
  rfl

/-- Explicit four-point exponential ratio formula for `Papers.arxiv_2105_11272.qpskLowLLR`. -/
theorem qpskLowLLR_eq (A σ : ℝ) (y : ℂ) :
    qpskLowLLR A σ y =
      Real.log
        ((Real.exp (-‖y - (A : ℂ)‖ ^ 2 / σ ^ 2) +
            Real.exp (-‖y + (A : ℂ)‖ ^ 2 / σ ^ 2)) /
          (Real.exp (-‖y - Complex.I * A‖ ^ 2 / σ ^ 2) +
            Real.exp (-‖y + Complex.I * A‖ ^ 2 / σ ^ 2))) := by
  rw [qpskLowLLR_def, Fintype.sum_bool, Fintype.sum_bool]
  simp only [qpskMap_false_true, qpskMap_false_false, qpskMap_true_true, qpskMap_true_false,
    neg_mul, sub_neg_eq_add]
  rw [add_comm (Real.exp (-‖y + (A : ℂ)‖ ^ 2 / σ ^ 2)),
    add_comm (Real.exp (-‖y + Complex.I * A‖ ^ 2 / σ ^ 2))]

private lemma norm_sq_sub_ofReal (y : ℂ) (A : ℝ) :
    ‖y - (A : ℂ)‖ ^ 2 = y.re ^ 2 + y.im ^ 2 + A ^ 2 - 2 * A * y.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

private lemma norm_sq_add_ofReal (y : ℂ) (A : ℝ) :
    ‖y + (A : ℂ)‖ ^ 2 = y.re ^ 2 + y.im ^ 2 + A ^ 2 + 2 * A * y.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  ring

private lemma norm_sq_sub_I_mul (y : ℂ) (A : ℝ) :
    ‖y - Complex.I * A‖ ^ 2 = y.re ^ 2 + y.im ^ 2 + A ^ 2 - 2 * A * y.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add]
  ring

private lemma norm_sq_add_I_mul (y : ℂ) (A : ℝ) :
    ‖y + Complex.I * A‖ ^ 2 = y.re ^ 2 + y.im ^ 2 + A ^ 2 + 2 * A * y.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  ring

/-- Hyperbolic-cosine ratio identity for `Papers.arxiv_2105_11272.qpskLowLLR`:
$\mathrm{LLR}^L(y) =
\ln \frac{\cosh(2 A y_{\mathrm{re}} / \sigma^2)}{\cosh(2 A y_{\mathrm{im}} / \sigma^2)}$. -/
theorem qpskLowLLR_eq_log_cosh (A σ : ℝ) (y : ℂ) :
    qpskLowLLR A σ y =
      Real.log (Real.cosh (2 * A * y.re / σ ^ 2) / Real.cosh (2 * A * y.im / σ ^ 2)) := by
  rw [qpskLowLLR_eq, norm_sq_sub_ofReal, norm_sq_add_ofReal, norm_sq_sub_I_mul,
    norm_sq_add_I_mul]
  set c : ℝ := -(y.re ^ 2 + y.im ^ 2 + A ^ 2) / σ ^ 2
  set u : ℝ := 2 * A * y.re / σ ^ 2
  set v : ℝ := 2 * A * y.im / σ ^ 2
  have h1 :
      -(y.re ^ 2 + y.im ^ 2 + A ^ 2 - 2 * A * y.re) / σ ^ 2 = c + u := by
    dsimp [c, u]
    rw [← add_div]
    ring_nf
  have h2 :
      -(y.re ^ 2 + y.im ^ 2 + A ^ 2 + 2 * A * y.re) / σ ^ 2 = c + -u := by
    dsimp [c, u]
    rw [← neg_div, ← add_div]
    ring_nf
  have h3 :
      -(y.re ^ 2 + y.im ^ 2 + A ^ 2 - 2 * A * y.im) / σ ^ 2 = c + v := by
    dsimp [c, v]
    rw [← add_div]
    ring_nf
  have h4 :
      -(y.re ^ 2 + y.im ^ 2 + A ^ 2 + 2 * A * y.im) / σ ^ 2 = c + -v := by
    dsimp [c, v]
    rw [← neg_div, ← add_div]
    ring_nf
  rw [h1, h2, h3, h4, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    ← mul_add, ← mul_add, mul_div_mul_left _ _ (Real.exp_ne_zero c)]
  have hcosh_u : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    ring
  have hcosh_v : Real.exp v + Real.exp (-v) = 2 * Real.cosh v := by
    rw [Real.cosh_eq]
    ring
  rw [hcosh_u, hcosh_v, mul_div_mul_left _ _ (by norm_num)]

/-- For positive amplitude $0 < A$ and positive noise scale $0 < \sigma$, the low-level LLR is
strictly positive if and only if $|y_{\mathrm{im}}| < |y_{\mathrm{re}}|$. -/
theorem qpskLowLLR_pos_iff {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (y : ℂ) :
    0 < qpskLowLLR A σ y ↔ |y.im| < |y.re| := by
  rw [qpskLowLLR_eq_log_cosh]
  have hpos_div : 0 < Real.cosh (2 * A * y.re / σ ^ 2) / Real.cosh (2 * A * y.im / σ ^ 2) :=
    div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  rw [Real.log_pos_iff hpos_div.le, one_lt_div (Real.cosh_pos _), Real.cosh_lt_cosh]
  have hc : 0 < 2 * A / σ ^ 2 := div_pos (mul_pos (by norm_num) hA) (sq_pos_of_pos hσ)
  have him : |2 * A * y.im / σ ^ 2| = (2 * A / σ ^ 2) * |y.im| := by
    rw [mul_div_right_comm, abs_mul, abs_of_pos hc]
  have hre : |2 * A * y.re / σ ^ 2| = (2 * A / σ ^ 2) * |y.re| := by
    rw [mul_div_right_comm, abs_mul, abs_of_pos hc]
  rw [him, hre, mul_lt_mul_iff_right₀ hc]

/-- High-level soft-decision log-likelihood ratio $\mathrm{LLR}^H(y)$ conditioned on the hard
decision on $\mathrm{LLR}^L(y)$. -/
@[expose] def qpskHighLLR (A σ : ℝ) (y : ℂ) : ℝ :=
  if 0 < qpskLowLLR A σ y then
    Real.log
      (Real.exp (-‖y - (A : ℂ)‖ ^ 2 / σ ^ 2) / Real.exp (-‖y + (A : ℂ)‖ ^ 2 / σ ^ 2))
  else
    Real.log
      (Real.exp (-‖y - Complex.I * A‖ ^ 2 / σ ^ 2) /
        Real.exp (-‖y + Complex.I * A‖ ^ 2 / σ ^ 2))

/-- Definitional equation for `Papers.arxiv_2105_11272.qpskHighLLR`. -/
theorem qpskHighLLR_def (A σ : ℝ) (y : ℂ) :
    qpskHighLLR A σ y =
      if 0 < qpskLowLLR A σ y then
        Real.log
          (Real.exp (-‖y - (A : ℂ)‖ ^ 2 / σ ^ 2) / Real.exp (-‖y + (A : ℂ)‖ ^ 2 / σ ^ 2))
      else
        Real.log
          (Real.exp (-‖y - Complex.I * A‖ ^ 2 / σ ^ 2) /
            Real.exp (-‖y + Complex.I * A‖ ^ 2 / σ ^ 2)) :=
  rfl

/-- Conditional bit-decision representation of `Papers.arxiv_2105_11272.qpskHighLLR` in terms of
the hard decision `vHat := decide (qpskLowLLR A σ y ≤ 0)` and
`Papers.arxiv_2105_11272.qpskMap`. -/
theorem qpskHighLLR_eq_conditional (A σ : ℝ) (y : ℂ) :
    qpskHighLLR A σ y =
      let vHat := decide (qpskLowLLR A σ y ≤ 0)
      Real.log
        (Real.exp (-‖y - qpskMap A vHat false‖ ^ 2 / σ ^ 2) /
          Real.exp (-‖y - qpskMap A vHat true‖ ^ 2 / σ ^ 2)) := by
  rw [qpskHighLLR_def]
  by_cases h : 0 < qpskLowLLR A σ y
  · have hv : decide (qpskLowLLR A σ y ≤ 0) = false := decide_eq_false (not_le_of_gt h)
    simp [h, hv, sub_neg_eq_add]
  · have hv : decide (qpskLowLLR A σ y ≤ 0) = true := decide_eq_true (le_of_not_gt h)
    simp [h, hv, sub_neg_eq_add]

/-- Closed-form linear expression for `Papers.arxiv_2105_11272.qpskHighLLR` when
$\sigma \neq 0$. -/
theorem qpskHighLLR_eq_linear (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    qpskHighLLR A σ y =
      if 0 < qpskLowLLR A σ y then 4 * A * y.re / σ ^ 2 else 4 * A * y.im / σ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [qpskHighLLR_def]
  split_ifs
  · rw [← Real.exp_sub, Real.log_exp, norm_sq_sub_ofReal, norm_sq_add_ofReal]
    field_simp [hσ2]
    ring
  · rw [← Real.exp_sub, Real.log_exp, norm_sq_sub_I_mul, norm_sq_add_I_mul]
    field_simp [hσ2]
    ring

/-- Effective code rate $R_M = R_1 / M$ obtained by $M$-fold repetition of a base rate-$R_1$
code. -/
@[expose] def repetitionCodeRate (R₁ : ℝ) (M : ℕ) : ℝ :=
  R₁ / M

/-- Definitional equation for `Papers.arxiv_2105_11272.repetitionCodeRate`. -/
theorem repetitionCodeRate_def (R₁ : ℝ) (M : ℕ) :
    repetitionCodeRate R₁ M = R₁ / M :=
  rfl

/-- Repetition factor $M = 1$ preserves the base rate $R_1$. -/
@[simp]
theorem repetitionCodeRate_one (R₁ : ℝ) : repetitionCodeRate R₁ 1 = R₁ := by
  simp [repetitionCodeRate_def]

/-- Conversion from linear signal-to-noise ratio $\gamma$ to decibels,
$10 \log_{10}(\gamma)$. -/
@[expose] def snrToDb (γ : ℝ) : ℝ :=
  10 * Real.logb 10 γ

/-- Definitional equation for `Papers.arxiv_2105_11272.snrToDb`. -/
theorem snrToDb_def (γ : ℝ) : snrToDb γ = 10 * Real.logb 10 γ :=
  rfl

/-- Decibel SNR gain $10 \log_{10}(\gamma_{\mathrm{MI}} / \gamma_{\mathrm{sim}})$ comparing a
reference mutual-information SNR $\gamma_{\mathrm{MI}}$ against a simulated SNR
$\gamma_{\mathrm{sim}}$. -/
@[expose] def snrGainDb (γ_MI γ_sim : ℝ) : ℝ :=
  10 * Real.logb 10 (γ_MI / γ_sim)

/-- Definitional equation for `Papers.arxiv_2105_11272.snrGainDb`. -/
theorem snrGainDb_def (γ_MI γ_sim : ℝ) :
    snrGainDb γ_MI γ_sim = 10 * Real.logb 10 (γ_MI / γ_sim) :=
  rfl

/-- For positive SNRs $0 < \gamma_{\mathrm{MI}}$ and $0 < \gamma_{\mathrm{sim}}$, the decibel
SNR gain equals the difference of decibel SNRs
$\mathrm{snrToDb}(\gamma_{\mathrm{MI}}) - \mathrm{snrToDb}(\gamma_{\mathrm{sim}})$. -/
theorem snrGainDb_eq_sub {γ_MI γ_sim : ℝ} (hMI : 0 < γ_MI) (hsim : 0 < γ_sim) :
    snrGainDb γ_MI γ_sim = snrToDb γ_MI - snrToDb γ_sim := by
  rw [snrGainDb_def, snrToDb_def, snrToDb_def, Real.logb_div hMI.ne' hsim.ne', mul_sub]

end SoftDecisionLLR

end Papers.arxiv_2105_11272
