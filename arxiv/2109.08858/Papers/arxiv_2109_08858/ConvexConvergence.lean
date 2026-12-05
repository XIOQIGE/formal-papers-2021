module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.FundamentalLemmas

/-!
# Convex ARCS: Parameter Schedules, Epoch Descent, and Convergence Rate

Formalizes the convex `ARCS` parameter schedules, Appendix B `Lemma 11` (``), and
`Theorem 5` (``) from `arXiv:2109.08858v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_08858.cvxArcsT`, `cvxArcsAlpha`, `cvxGammaFO`, `cvxGammaZO`, `cvxTheta`,
  `cvxEta`, `cvxFOD0`, `cvxZOD0`, `convexFOSchedule`, `convexZOSchedule`: convex first-order and
  zeroth-order `ARCS` parameter schedules and admissibility proofs.
* `Papers.arxiv_2109_08858.cvxLs`, `cvxRs`, `arcs_lemma8_fo_epoch`, `arcs_lemma8_fo`,
  `arcs_lemma8_zo_sharp_epoch`, `arcs_lemma8_zo_sharp`, `arcs_lemma8_zo`: Appendix B one-epoch
  descent bounds (`Lemma 11`, ``), including the sharp zeroth-order bound.
* `Papers.arxiv_2109_08858.arcs_theorem1_fo`, `arcs_theorem1_zo`: convex `ARCS` convergence
  rates (`Theorem 5`, ``).

## Source correspondence

* `main.tex:344-377` (`Theorem 5`, ``): schedules, `arcs_theorem1_fo`,
  `arcs_theorem1_zo`.
* `main.tex:916-999` (`Lemma 11`, ``): `cvxLs`, `cvxRs`, `arcs_lemma8_*`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

/-! ### Convex Parameter Schedules -/

section ConvexSchedules

/-- Inner-loop iteration count `T_s = 2 ^ (s - 1)` for `s ≤ s₀` and `2 ^ (s₀ - 1)` for
`s > s₀`. -/
def cvxArcsT (n s : ℕ) : ℕ :=
  if s ≤ epochThreshold n then 2 ^ (s - 1) else 2 ^ (epochThreshold n - 1)

lemma cvxArcsT_def (n s : ℕ) : cvxArcsT n s =
    if s ≤ epochThreshold n then 2 ^ (s - 1) else 2 ^ (epochThreshold n - 1) := by rfl

/-- Evaluation of `cvxArcsT` for `s ≤ epochThreshold n`. -/
theorem cvxArcsT_of_le {n s : ℕ} (hs : s ≤ epochThreshold n) : cvxArcsT n s = 2 ^ (s - 1) := by
  rw [cvxArcsT_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- Evaluation of `cvxArcsT` for `epochThreshold n < s`. -/
theorem cvxArcsT_of_gt {n s : ℕ} (hs : epochThreshold n < s) :
    cvxArcsT n s = 2 ^ (epochThreshold n - 1) := by
  rw [cvxArcsT_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim]

/-- `cvxArcsT n s` is always at least `1`. -/
theorem cvxArcsT_pos (n s : ℕ) : 1 ≤ cvxArcsT n s := by
  rw [cvxArcsT_def]; split_ifs <;> exact Nat.one_le_two_pow

/-- Upper bound `cvxArcsT n s ≤ n` for `0 < n` and `epochThreshold n < s`. -/
theorem cvxArcsT_le_of_gt {n s : ℕ} (hn : 0 < n) (hs : epochThreshold n < s) :
    cvxArcsT n s ≤ n := by
  rw [cvxArcsT_of_gt hs]; exact two_pow_epochThreshold_sub_one_le hn

/-- Real lower bound `(n : ℝ) / 2 < (cvxArcsT n s : ℝ)` for `epochThreshold n < s`. -/
theorem half_lt_cvxArcsT_of_gt {n s : ℕ} (hs : epochThreshold n < s) :
    (n : ℝ) / 2 < (cvxArcsT n s : ℝ) := by
  rw [cvxArcsT_of_gt hs]; simpa using half_lt_two_pow_epochThreshold_sub_one n

/-- Convex momentum parameter `α_s = 1 / 2` for `s ≤ s₀` and `2 / (s - s₀ + 4)` for `s > s₀`. -/
def cvxArcsAlpha (n s : ℕ) : ℝ :=
  if s ≤ epochThreshold n then 1 / 2 else 2 / ((s - epochThreshold n : ℝ) + 4)

lemma cvxArcsAlpha_def (n s : ℕ) : cvxArcsAlpha n s =
    if s ≤ epochThreshold n then 1 / 2 else 2 / ((s - epochThreshold n : ℝ) + 4) := by rfl

/-- Evaluation of `cvxArcsAlpha` for `s ≤ epochThreshold n`. -/
theorem cvxArcsAlpha_of_le {n s : ℕ} (hs : s ≤ epochThreshold n) : cvxArcsAlpha n s = 1 / 2 := by
  rw [cvxArcsAlpha_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- Evaluation of `cvxArcsAlpha` for `epochThreshold n < s`. -/
theorem cvxArcsAlpha_of_gt {n s : ℕ} (hs : epochThreshold n < s) :
    cvxArcsAlpha n s = 2 / ((s - epochThreshold n : ℝ) + 4) := by
  rw [cvxArcsAlpha_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim]

/-- Unified formula `cvxArcsAlpha n s = 2 / ((s - s₀ : ℝ) + 4)` for `epochThreshold n ≤ s`. -/
theorem cvxArcsAlpha_of_ge {n s : ℕ} (hs : epochThreshold n ≤ s) :
    cvxArcsAlpha n s = 2 / (((s - epochThreshold n : ℕ) : ℝ) + 4) := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [cvxArcsAlpha_of_le le_rfl, Nat.sub_self]; norm_num
  · rw [cvxArcsAlpha_of_gt hgt, Nat.cast_sub hs]

/-- Successor value `cvxArcsAlpha n (s + 1)` when `epochThreshold n ≤ s`. -/
theorem cvxArcsAlpha_succ_of_ge {n s : ℕ} (hs : epochThreshold n ≤ s) :
    cvxArcsAlpha n (s + 1) = 2 / (((s - epochThreshold n : ℕ) : ℝ) + 5) := by
  have hsub : (s : ℝ) + 1 - (epochThreshold n : ℝ) = ((s - epochThreshold n : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hs]; ring
  rw [cvxArcsAlpha_of_gt (Nat.lt_succ_of_le hs), Nat.cast_succ, hsub]; ring_nf

/-- Positivity `0 < cvxArcsAlpha n s`. -/
theorem cvxArcsAlpha_pos (n s : ℕ) : 0 < cvxArcsAlpha n s := by
  rw [cvxArcsAlpha_def]; split_ifs with h
  · norm_num
  · have hlt : (epochThreshold n : ℝ) < s := Nat.cast_lt.2 (not_le.1 h); positivity

/-- Upper bound `cvxArcsAlpha n s ≤ 1 / 2`. -/
theorem cvxArcsAlpha_le_half (n s : ℕ) : cvxArcsAlpha n s ≤ 1 / 2 := by
  rw [cvxArcsAlpha_def]; split_ifs with h
  · exact le_rfl
  · have hlt : (epochThreshold n : ℝ) < s := Nat.cast_lt.2 (not_le.1 h)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- First-order convex subproblem step size `γ_s = 1 / (3 * L * α_s)`. -/
def cvxGammaFO (n : ℕ) (L : ℝ) (s : ℕ) : ℝ := 1 / (3 * L * cvxArcsAlpha n s)
lemma cvxGammaFO_def (n : ℕ) (L : ℝ) (s : ℕ) :
    cvxGammaFO n L s = 1 / (3 * L * cvxArcsAlpha n s) := by rfl
@[simp] lemma cvxGammaFO_apply (n : ℕ) (L : ℝ) (s : ℕ) :
    cvxGammaFO n L s = 1 / (3 * L * cvxArcsAlpha n s) := by rfl

/-- Zeroth-order convex subproblem step size `γ_s = 1 / (5 * L * α_s)`. -/
def cvxGammaZO (n : ℕ) (L : ℝ) (s : ℕ) : ℝ := 1 / (5 * L * cvxArcsAlpha n s)
lemma cvxGammaZO_def (n : ℕ) (L : ℝ) (s : ℕ) :
    cvxGammaZO n L s = 1 / (5 * L * cvxArcsAlpha n s) := by rfl
@[simp] lemma cvxGammaZO_apply (n : ℕ) (L : ℝ) (s : ℕ) :
    cvxGammaZO n L s = 1 / (5 * L * cvxArcsAlpha n s) := by rfl

/-- Convex snapshot averaging weight `θ_t = γ / α * (α + p)` for `t ≤ T_s - 1` and `γ / α` for
`t = T_s`. -/
def cvxTheta (γ α p : ℝ) (Ts t : ℕ) : ℝ := if t ≤ Ts - 1 then γ / α * (α + p) else γ / α
lemma cvxTheta_def (γ α p : ℝ) (Ts t : ℕ) :
    cvxTheta γ α p Ts t = if t ≤ Ts - 1 then γ / α * (α + p) else γ / α := by rfl

/-- Evaluation of `cvxTheta` for `t ≤ Ts - 1`. -/
theorem cvxTheta_of_le {γ α p : ℝ} {Ts t : ℕ} (ht : t ≤ Ts - 1) :
    cvxTheta γ α p Ts t = γ / α * (α + p) := by
  rw [cvxTheta_def, ite_eq_left_iff.2 fun h ↦ (h ht).elim]

/-- Evaluation of `cvxTheta` for `t < Ts`. -/
theorem cvxTheta_of_lt {γ α p : ℝ} {Ts t : ℕ} (ht : t < Ts) :
    cvxTheta γ α p Ts t = γ / α * (α + p) := cvxTheta_of_le (Nat.le_sub_one_of_lt ht)

/-- Evaluation of `cvxTheta` at `t = Ts` when `1 ≤ Ts`. -/
theorem cvxTheta_of_eq {γ α p : ℝ} {Ts : ℕ} (hTs : 1 ≤ Ts) : cvxTheta γ α p Ts Ts = γ / α := by
  rw [cvxTheta_def, ite_eq_right_iff.2 fun h ↦ by omega]

/-- Convex `CondG` stopping tolerance `η_{s,t} = D_0 / (s * T_s * L)`. -/
def cvxEta (n : ℕ) (D0 L : ℝ) (s _t : ℕ) : ℝ := D0 / ((s : ℝ) * (cvxArcsT n s : ℝ) * L)
lemma cvxEta_def (n : ℕ) (D0 L : ℝ) (s t : ℕ) :
    cvxEta n D0 L s t = D0 / ((s : ℝ) * (cvxArcsT n s : ℝ) * L) := by rfl
@[simp] lemma cvxEta_apply (n : ℕ) (D0 L : ℝ) (s t : ℕ) :
    cvxEta n D0 L s t = D0 / ((s : ℝ) * (cvxArcsT n s : ℝ) * L) := by rfl

/-- Nonnegativity of `cvxEta` when `0 ≤ D0` and `0 ≤ L`. -/
theorem cvxEta_nonneg {n : ℕ} {D0 L : ℝ} (hD0 : 0 ≤ D0) (hL : 0 ≤ L) (s t : ℕ) :
    0 ≤ cvxEta n D0 L s t := by rw [cvxEta_def]; positivity

/-- First-order convex potential constant `D_0 = 4 (f(x̃⁰) - f(x*)) + 3 L ‖x⁰ - x*‖²`. -/
def cvxFOD0 {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ) (L : ℝ)
    (x0 xTil0 xStar : E) : ℝ :=
  4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 3 * L * ‖x0 - xStar‖ ^ 2
lemma cvxFOD0_def {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ) (L : ℝ)
    (x0 xTil0 xStar : E) : cvxFOD0 f L x0 xTil0 xStar =
    4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 3 * L * ‖x0 - xStar‖ ^ 2 := by rfl

/-- Nonnegativity of `cvxFOD0` when `xStar` minimizes `finiteSumObj f` on `C` and `xTil0 ∈ C`. -/
theorem cvxFOD0_nonneg {E : Type*} [NormedAddCommGroup E] {C : Set E} {n : ℕ}
    {f : Fin n → E → ℝ} {L : ℝ} (hL : 0 ≤ L) {x0 xTil0 xStar : E} (hxTil0 : xTil0 ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) : 0 ≤ cvxFOD0 f L x0 xTil0 xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  rw [cvxFOD0_def]; positivity

/-- Zeroth-order convex potential constant `D_0 = 4 (f(x̃⁰) - f(x*)) + 5 L ‖x⁰ - x*‖²`. -/
def cvxZOD0 {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 5 * L * ‖x0 - xStar‖ ^ 2
lemma cvxZOD0_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)) : cvxZOD0 f L x0 xTil0 xStar =
    4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 5 * L * ‖x0 - xStar‖ ^ 2 := by rfl

/-- Nonnegativity of `cvxZOD0` when `xStar` minimizes `finiteSumObj f` on `C` and `xTil0 ∈ C`. -/
theorem cvxZOD0_nonneg {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hxTil0 : xTil0 ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) : 0 ≤ cvxZOD0 f L x0 xTil0 xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  rw [cvxZOD0_def]; positivity

/-- First-order convex `ARCS` parameter schedule with `γ_s = 1 / (3 * L * α_s)`. -/
def convexFOSchedule (n : ℕ) (L D0 : ℝ) : ArcsSchedule where
  T := cvxArcsT n; γ := cvxGammaFO n L; α := cvxArcsAlpha n; p _ := 1 / 2
  θ s := cvxTheta (cvxGammaFO n L s) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s)
  η := cvxEta n D0 L

@[simp] lemma convexFOSchedule_T (n : ℕ) (L D0 : ℝ) :
    (convexFOSchedule n L D0).T = cvxArcsT n := by rfl
@[simp] lemma convexFOSchedule_γ (n : ℕ) (L D0 : ℝ) :
    (convexFOSchedule n L D0).γ = cvxGammaFO n L := by rfl
@[simp] lemma convexFOSchedule_α (n : ℕ) (L D0 : ℝ) :
    (convexFOSchedule n L D0).α = cvxArcsAlpha n := by rfl
@[simp] lemma convexFOSchedule_p (n : ℕ) (L D0 : ℝ) (s : ℕ) :
    (convexFOSchedule n L D0).p s = 1 / 2 := by rfl
@[simp] lemma convexFOSchedule_θ (n : ℕ) (L D0 : ℝ) (s t : ℕ) :
    (convexFOSchedule n L D0).θ s t =
      cvxTheta (cvxGammaFO n L s) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) t := by rfl
@[simp] lemma convexFOSchedule_η (n : ℕ) (L D0 : ℝ) :
    (convexFOSchedule n L D0).η = cvxEta n D0 L := by rfl

/-- Zeroth-order convex `ARCS` parameter schedule with `γ_s = 1 / (5 * L * α_s)`. -/
def convexZOSchedule (n : ℕ) (L D0 : ℝ) : ArcsSchedule where
  T := cvxArcsT n; γ := cvxGammaZO n L; α := cvxArcsAlpha n; p _ := 1 / 2
  θ s := cvxTheta (cvxGammaZO n L s) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s)
  η := cvxEta n D0 L

@[simp] lemma convexZOSchedule_T (n : ℕ) (L D0 : ℝ) :
    (convexZOSchedule n L D0).T = cvxArcsT n := by rfl
@[simp] lemma convexZOSchedule_γ (n : ℕ) (L D0 : ℝ) :
    (convexZOSchedule n L D0).γ = cvxGammaZO n L := by rfl
@[simp] lemma convexZOSchedule_α (n : ℕ) (L D0 : ℝ) :
    (convexZOSchedule n L D0).α = cvxArcsAlpha n := by rfl
@[simp] lemma convexZOSchedule_p (n : ℕ) (L D0 : ℝ) (s : ℕ) :
    (convexZOSchedule n L D0).p s = 1 / 2 := by rfl
@[simp] lemma convexZOSchedule_θ (n : ℕ) (L D0 : ℝ) (s t : ℕ) :
    (convexZOSchedule n L D0).θ s t =
      cvxTheta (cvxGammaZO n L s) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) t := by rfl
@[simp] lemma convexZOSchedule_η (n : ℕ) (L D0 : ℝ) :
    (convexZOSchedule n L D0).η = cvxEta n D0 L := by rfl

private lemma cvxTheta_pos_and_sum {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (s : ℕ) :
    (∀ t : ℕ, 0 < cvxTheta γ (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) t) ∧
      0 < ∑ t ∈ Finset.Icc 1 (cvxArcsT n s),
        cvxTheta γ (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) t := by
  have hα := cvxArcsAlpha_pos n s
  have hθ : ∀ t : ℕ, 0 < cvxTheta γ (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) t :=
    fun t ↦ by rw [cvxTheta_def]; split_ifs <;> positivity
  exact ⟨hθ, Finset.sum_pos (fun t _ ↦ hθ t) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, cvxArcsT_pos n s⟩⟩⟩

/-- Parameter admissibility and feasibility for `convexFOSchedule` (`0 < L`, `0 ≤ D0`). -/
theorem convexFOSchedule_valid (n : ℕ) {L D0 : ℝ} (hL : 0 < L) (hD0 : 0 ≤ D0) (s : ℕ) :
    let sched := convexFOSchedule n L D0
    1 ≤ sched.T s ∧ 0 < sched.α s ∧ sched.α s ≤ 1 / 2 ∧ 0 < sched.γ s ∧
      sched.p s = 1 / 2 ∧ 0 < 1 - L * sched.α s * sched.γ s ∧
      0 ≤ 1 - sched.α s - sched.p s ∧
      0 ≤ sched.p s - L * sched.α s * sched.γ s / (1 - L * sched.α s * sched.γ s) ∧
      (∀ t : ℕ, 0 ≤ sched.η s t) ∧ (∀ t : ℕ, 0 < sched.θ s t) ∧
      0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
  dsimp only; have hα := cvxArcsAlpha_pos n s; have hαh := cvxArcsAlpha_le_half n s
  have hγ : 0 < cvxGammaFO n L s := by rw [cvxGammaFO_def]; positivity
  have hLαγ : L * cvxArcsAlpha n s * cvxGammaFO n L s = 1 / 3 := by
    rw [cvxGammaFO_def]; field_simp [hL.ne', hα.ne']
  have hθ := cvxTheta_pos_and_sum (n := n) hγ s
  simp only [convexFOSchedule_T, convexFOSchedule_α, convexFOSchedule_γ, convexFOSchedule_p,
    convexFOSchedule_θ, convexFOSchedule_η, hLαγ]
  exact ⟨cvxArcsT_pos n s, hα, hαh, hγ, trivial, by norm_num, by linarith, by norm_num,
    fun t ↦ cvxEta_nonneg hD0 hL.le s t, hθ.1, hθ.2⟩

/-- Parameter admissibility and feasibility for `convexZOSchedule` (`0 < L`, `0 ≤ D0`). -/
theorem convexZOSchedule_valid (n : ℕ) {L D0 : ℝ} (hL : 0 < L) (hD0 : 0 ≤ D0) (s : ℕ) :
    let sched := convexZOSchedule n L D0
    1 ≤ sched.T s ∧ 0 < sched.α s ∧ sched.α s ≤ 1 / 2 ∧ 0 < sched.γ s ∧
      sched.p s = 1 / 2 ∧ 0 < 1 - L * sched.α s * sched.γ s ∧
      0 ≤ 1 - sched.α s - sched.p s ∧
      0 ≤ sched.p s - 2 * sched.α s * sched.γ s * L / (1 - L * sched.α s * sched.γ s) ∧
      (∀ t : ℕ, 0 ≤ sched.η s t) ∧ (∀ t : ℕ, 0 < sched.θ s t) ∧
      0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
  dsimp only; have hα := cvxArcsAlpha_pos n s; have hαh := cvxArcsAlpha_le_half n s
  have hγ : 0 < cvxGammaZO n L s := by rw [cvxGammaZO_def]; positivity
  have hLαγ : L * cvxArcsAlpha n s * cvxGammaZO n L s = 1 / 5 := by
    rw [cvxGammaZO_def]; field_simp [hL.ne', hα.ne']
  have h2Lαγ : 2 * cvxArcsAlpha n s * cvxGammaZO n L s * L = 2 / 5 := by
    rw [cvxGammaZO_def]; field_simp [hL.ne', hα.ne']
  have hθ := cvxTheta_pos_and_sum (n := n) hγ s
  simp only [convexZOSchedule_T, convexZOSchedule_α, convexZOSchedule_γ, convexZOSchedule_p,
    convexZOSchedule_θ, convexZOSchedule_η, hLαγ, h2Lαγ]
  exact ⟨cvxArcsT_pos n s, hα, hαh, hγ, trivial, by norm_num, by linarith, by norm_num,
    fun t ↦ cvxEta_nonneg hD0 hL.le s t, hθ.1, hθ.2⟩

end ConvexSchedules

/-! ### Appendix B: One-Epoch Descent Lemma (``) -/

section Lemma8

/-- Left-hand-side epoch weight `L_s = γ / α + (T_s - 1) * (γ * (α + p) / α)`. -/
def cvxLs (γ α p : ℝ) (Ts : ℕ) : ℝ := γ / α + ((Ts : ℝ) - 1) * (γ * (α + p) / α)
lemma cvxLs_def (γ α p : ℝ) (Ts : ℕ) :
    cvxLs γ α p Ts = γ / α + ((Ts : ℝ) - 1) * (γ * (α + p) / α) := by rfl
@[simp] lemma cvxLs_apply (γ α p : ℝ) (Ts : ℕ) :
    cvxLs γ α p Ts = γ / α + ((Ts : ℝ) - 1) * (γ * (α + p) / α) := by rfl

/-- Right-hand-side epoch weight `R_s = γ / α * (1 - α) + (T_s - 1) * (γ * p / α)`. -/
def cvxRs (γ α p : ℝ) (Ts : ℕ) : ℝ := γ / α * (1 - α) + ((Ts : ℝ) - 1) * (γ * p / α)
lemma cvxRs_def (γ α p : ℝ) (Ts : ℕ) :
    cvxRs γ α p Ts = γ / α * (1 - α) + ((Ts : ℝ) - 1) * (γ * p / α) := by rfl
@[simp] lemma cvxRs_apply (γ α p : ℝ) (Ts : ℕ) :
    cvxRs γ α p Ts = γ / α * (1 - α) + ((Ts : ℝ) - 1) * (γ * p / α) := by rfl

private lemma sum_Icc_cvxTheta_eq {γ α p : ℝ} {Ts : ℕ} (hTs : 1 ≤ Ts) :
    ∑ t ∈ Finset.Icc 1 Ts, cvxTheta γ α p Ts t = cvxLs γ α p Ts := by
  have hsplit : Finset.Icc 1 Ts = insert Ts (Finset.Icc 1 (Ts - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), cvxTheta_of_eq hTs,
    Finset.sum_congr rfl fun t ht ↦ cvxTheta_of_le (Finset.mem_Icc.1 ht).2, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub hTs, Nat.cast_one, cvxLs_def]
  ring

private lemma cvxLs_pos {γ α p : ℝ} {Ts : ℕ} (hTs : 1 ≤ Ts) (hγ : 0 < γ) (hα : 0 < α)
    (hp : 0 ≤ p) : 0 < cvxLs γ α p Ts := by
  rw [cvxLs_def]
  have h1 : (0 : ℝ) ≤ (Ts : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hTs)
  have h2 : 0 ≤ ((Ts : ℝ) - 1) * (γ * (α + p) / α) := by positivity
  linarith [show 0 < γ / α by positivity]

private lemma sum_range_add_one_eq_sum_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ t ∈ Finset.Icc 1 m, f t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma arcs_inner_telescope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) (s : ℕ) {n : ℕ} (hn : 0 < n)
    (gradComp : Fin n → E → E) {f : Fin n → E → ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hC : HasBoundedDiam C D) {xPrev xTil : E} (x : E) (hxPrev : xPrev ∈ C) (hxTil : xTil ∈ C)
    (hα0 : 0 < sched.α s) (hp0 : 0 ≤ sched.p s) (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hγ : 0 < sched.γ s) (hTs : 1 ≤ sched.T s)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T s),
      sched.θ s t = cvxTheta (sched.γ s) (sched.α s) (sched.p s) (sched.T s) t) (B : ℝ)
    (hstep : ∀ k < sched.T s, ∀ xBarPrev xPrev' : E, xBarPrev ∈ C → xPrev' ∈ C →
      sched.γ s / sched.α s * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ
          (sched.γ s) (sched.α s) (sched.p s) (sched.η s (k + 1)) gradComp xTil i xPrev'
          xBarPrev).2 - finiteSumObj f x)) +
        1 / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (arcsInnerStep C D τ (sched.γ s) (sched.α s)
          (sched.p s) (sched.η s (k + 1)) gradComp xTil i xPrev' xBarPrev).1‖ ^ 2) ≤
      sched.γ s * (1 - sched.α s - sched.p s) / sched.α s *
          (finiteSumObj f xBarPrev - finiteSumObj f x) +
        sched.γ s * sched.p s / sched.α s * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev'‖ ^ 2 + sched.η s (k + 1) + B) :
    cvxLs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
        (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrev xTil σ).2 - finiteSumObj f x)) ≤
      cvxRs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
          (finiteSumObj f xTil - finiteSumObj f x) +
        (1 / 2 * ‖x - xPrev‖ ^ 2 - 1 / 2 * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
          ∑ σ : Fin (sched.T s) → Fin n,
            ‖x - (arcsEpoch C D τ sched s gradComp xPrev xTil σ).1‖ ^ 2)) +
        ∑ t ∈ Finset.Icc 1 (sched.T s), sched.η s t + (sched.T s : ℝ) * B := by
  set Ts := sched.T s; set γ := sched.γ s; set α := sched.α s; set p := sched.p s
  set F := finiteSumObj f; set M : ℝ := ((n ^ Ts : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.2 (pow_pos hn Ts)
  set traj := fun σ ↦ arcsInner C D τ sched s gradComp xPrev xTil σ
  set A : ℕ → ℝ := fun k ↦ M⁻¹ * ∑ σ : Fin Ts → Fin n, (F (traj σ k).2 - F x)
  set N : ℕ → ℝ := fun k ↦ M⁻¹ * ∑ σ : Fin Ts → Fin n, ‖x - (traj σ k).1‖ ^ 2
  have hcard : (Fintype.card (Fin Ts → Fin n) : ℝ) = M := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hA0 : A 0 = F xTil - F x := by
    simp only [A, traj, arcsInner_zero, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hN0 : N 0 = ‖x - xPrev‖ ^ 2 := by
    simp only [N, traj, arcsInner_zero, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hstep_avg : ∀ k ∈ Finset.range Ts, γ / α * A (k + 1) + 1 / 2 * N (k + 1) ≤
      γ * (1 - α - p) / α * A k + γ * p / α * (F xTil - F x) + 1 / 2 * N k +
        sched.η s (k + 1) + B := fun k hk ↦ by
    have hk_lt : k < Ts := Finset.mem_range.1 hk
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      have hm := arcsInner_mem hC τ sched s hα0.le hp0 h1αp gradComp hxPrev hxTil σ k
      hstep k hk_lt (traj σ k).2 (traj σ k).1 hm.2 hm.1) (inv_nonneg.2 hM_pos.le)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    rw [hcard] at hsum
    dsimp only [A, N, traj, Ts] at *
    rw [arcsInner_avg_step_eq C D τ sched s hn gradComp xPrev xTil hk_lt (fun q ↦ F q.2 - F x),
      arcsInner_avg_step_eq C D τ sched s hn gradComp xPrev xTil hk_lt (fun q ↦ ‖x - q.1‖ ^ 2)]
    simp_rw [← Finset.mul_sum]; change _ ≤ _
    refine (le_of_eq (by dsimp only [γ, α, p, M, Ts, traj]; ring)).trans
      (hsum.trans_eq (by dsimp only [γ, α, p, M, Ts, traj]; field_simp [hM_pos.ne']))
  have hsum_all := Finset.sum_le_sum hstep_avg
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_all
  have hN_tele : (1 / 2 : ℝ) * ∑ k ∈ Finset.range Ts, N (k + 1) -
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range Ts, N k = 1 / 2 * N Ts - 1 / 2 * N 0 := by
    have h1 := Finset.sum_range_succ' N (Ts - 1)
    have h2 := Finset.sum_range_succ (fun k ↦ N (k + 1)) (Ts - 1)
    rw [Nat.sub_add_cancel hTs] at h1 h2; linarith
  have hIcc : Finset.Icc 1 Ts = insert Ts (Finset.Icc 1 (Ts - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hθ_sum : ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * A t =
      γ / α * ∑ k ∈ Finset.range Ts, A (k + 1) -
        γ * (1 - α - p) / α * ∑ k ∈ Finset.range Ts, A k + γ * (1 - α - p) / α * A 0 := by
    have hA1 : ∑ k ∈ Finset.range Ts, A (k + 1) = (∑ t ∈ Finset.Icc 1 (Ts - 1), A t) + A Ts := by
      rw [sum_range_add_one_eq_sum_Icc, hIcc, Finset.sum_insert (by simp; omega), add_comm]
    have hA0s : ∑ k ∈ Finset.range Ts, A k = A 0 + ∑ t ∈ Finset.Icc 1 (Ts - 1), A t := by
      have h1 := Finset.sum_range_succ' A (Ts - 1)
      rw [Nat.sub_add_cancel hTs, sum_range_add_one_eq_sum_Icc] at h1; linarith
    have hL : ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * A t =
        (∑ t ∈ Finset.Icc 1 (Ts - 1), (γ / α * A t - γ * (1 - α - p) / α * A t)) +
          γ / α * A Ts := by
      rw [hIcc, Finset.sum_insert (by simp; omega), add_comm,
        hθ Ts (Finset.mem_Icc.2 ⟨hTs, le_rfl⟩), cvxTheta_of_eq hTs]
      refine congrArg (· + γ / α * A Ts) (Finset.sum_congr rfl fun t ht ↦ ?_)
      rw [hθ t (by simp only [Finset.mem_Icc] at ht ⊢; omega),
        cvxTheta_of_le (Finset.mem_Icc.1 ht).2]
      field_simp [hα0.ne']; ring
    rw [hL, hA1, hA0s, Finset.sum_sub_distrib]; simp only [← Finset.mul_sum]; ring
  have hη_eq : ∑ k ∈ Finset.range Ts, sched.η s (k + 1) = ∑ t ∈ Finset.Icc 1 Ts, sched.η s t :=
    sum_range_add_one_eq_sum_Icc (sched.η s) Ts
  have hθ_nn : ∀ t ∈ Finset.Icc 1 Ts, 0 ≤ sched.θ s t := fun t ht ↦ by
    rw [hθ t ht, cvxTheta_def]; split_ifs <;> positivity
  have hθ_sum_eq : ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t = cvxLs γ α p Ts :=
    (Finset.sum_congr rfl fun t ht ↦ hθ t ht).trans (sum_Icc_cvxTheta_eq hTs)
  have hL_pos := cvxLs_pos hTs hγ hα0 hp0
  have hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t := by rwa [hθ_sum_eq]
  have hjensen : cvxLs γ α p Ts * (M⁻¹ * ∑ σ : Fin Ts → Fin n,
        (F (arcsEpoch C D τ sched s gradComp xPrev xTil σ).2 - F x)) ≤
      ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * A t := by
    have hsub : cvxLs γ α p Ts * F x = ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * F x := by
      rw [← Finset.sum_mul, hθ_sum_eq]
    have hpw : ∀ σ : Fin Ts → Fin n, cvxLs γ α p Ts * (F (arcsEpoch C D τ sched s gradComp
          xPrev xTil σ).2 - F x) ≤ ∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * (F (traj σ t).2 - F x) :=
      fun σ ↦ by
        have hj := finiteSumObj_arcsEpoch_snd_le hconv C D τ sched s hθ_nn hθ_pos gradComp
          xPrev xTil σ
        rw [hθ_sum_eq] at hj
        have hm := mul_le_mul_of_nonneg_left hj hL_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at hm
        rw [mul_sub, hsub]
        refine (sub_le_sub_right hm (∑ t ∈ Finset.Icc 1 Ts, sched.θ s t * F x)).trans_eq ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      hpw σ) (inv_nonneg.2 hM_pos.le)
    refine (le_of_eq (by rw [← Finset.mul_sum]; ring)).trans (havg.trans_eq ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [A]; rw [← Finset.mul_sum]; ring
  have hRs_eq : γ * (1 - α - p) / α * A 0 + (Ts : ℝ) * (γ * p / α * (F xTil - F x)) =
      cvxRs γ α p Ts * (F xTil - F x) := by rw [hA0, cvxRs_def]; field_simp [hα0.ne']; ring
  have hNTs_eq : N Ts = M⁻¹ * ∑ σ : Fin Ts → Fin n,
      ‖x - (arcsEpoch C D τ sched s gradComp xPrev xTil σ).1‖ ^ 2 := by
    dsimp only [N, traj, Ts]; simp_rw [arcsEpoch_fst]
  linarith

private lemma arcs_lemma8_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} (hn : 0 < n) (τ : ℝ)
    (sched : ArcsSchedule) (S : ℕ) (gradComp : Fin n → E → E) (f : Fin n → E → ℝ)
    (hα_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.α s) (hp_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.p s)
    (h1_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ 1 - sched.α s - sched.p s)
    (hθn : ∀ s ∈ Finset.Icc 1 S, ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθp : ∀ s ∈ Finset.Icc 1 S, 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    {x0 xTil0 : E} (x : E) (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (H : ℝ)
    (hepoch : ∀ xPrev xTil, xPrev ∈ C → xTil ∈ C →
      cvxLs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
          (((n ^ sched.T (S + 1) : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T (S + 1)) → Fin n,
            (finiteSumObj f (arcsEpoch C D τ sched (S + 1) gradComp xPrev xTil σ).2 -
              finiteSumObj f x)) ≤
        cvxRs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
            (finiteSumObj f xTil - finiteSumObj f x) +
          (1 / 2 * ‖x - xPrev‖ ^ 2 - 1 / 2 * (((n ^ sched.T (S + 1) : ℕ) : ℝ)⁻¹ *
            ∑ σ : Fin (sched.T (S + 1)) → Fin n,
              ‖x - (arcsEpoch C D τ sched (S + 1) gradComp xPrev xTil σ).1‖ ^ 2)) + H) :
    cvxLs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
        ∫ ω, (finiteSumObj f (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω).2 -
            finiteSumObj f x) ∂arcsMeasure sched.T n (S + 1) ≤
      cvxRs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
          ∫ ωPrev, (finiteSumObj f (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).2 -
              finiteSumObj f x) ∂arcsMeasure sched.T n S +
        (1 / 2 * ∫ ωPrev, ‖x - (arcsRun C D τ sched gradComp x0 xTil0 S ωPrev).1‖ ^ 2
            ∂arcsMeasure sched.T n S -
          1 / 2 * ∫ ω, ‖x - (arcsRun C D τ sched gradComp x0 xTil0 (S + 1) ω).1‖ ^ 2
            ∂arcsMeasure sched.T n (S + 1)) + H := by
  rw [integral_arcsMeasure_succ C D τ sched gradComp x0 xTil0 S
      (fun q ↦ finiteSumObj f q.2 - finiteSumObj f x),
    integral_arcsMeasure_succ C D τ sched gradComp x0 xTil0 S (fun q ↦ ‖x - q.1‖ ^ 2)]
  have hmono := integral_arcsMeasure_mono fun ωPrev ↦
    have hm := arcsRun_mem hC τ sched gradComp hx0 hxTil0 hα_p hp_p h1_p hθn hθp ωPrev
    hepoch _ _ hm.1 hm.2
  simp only [integral_arcsMeasure_eq_avg] at hmono ⊢
  set M : ℝ := (Fintype.card (ArcsTape sched.T n S) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨fun _ _ ↦ ⟨0, hn⟩⟩)
  have hcard : (Fintype.card (Fin (sched.T (S + 1)) → Fin n) : ℝ) =
      ((n ^ sched.T (S + 1) : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hN_ne : ((n ^ sched.T (S + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hn.ne')
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hmono ⊢
  change _ ≤ _ at hmono
  refine (le_of_eq (by field_simp [hM_pos.ne', hN_ne])).trans
    (hmono.trans (le_of_eq (by field_simp [hM_pos.ne', hN_ne]; ring)))

/-- Single outer-epoch first-order convex descent inequality over uniform inner tapes. -/
theorem arcs_lemma8_fo_epoch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f)) (sched : ArcsSchedule) (s : ℕ)
    (hT : 1 ≤ sched.T s) (hα0 : 0 < sched.α s) (hα1 : sched.α s ≤ 1) (hγ : 0 < sched.γ s)
    (hp0 : 0 ≤ sched.p s) (hden : 0 < 1 + τ * sched.γ s - L * sched.α s * sched.γ s)
    (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hp_cond : 0 ≤ sched.p s -
      L * sched.α s * sched.γ s / (1 + τ * sched.γ s - L * sched.α s * sched.γ s))
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.η s t)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T s),
      sched.θ s t = cvxTheta (sched.γ s) (sched.α s) (sched.p s) (sched.T s) t)
    {xPrev xTil x : E} (hxPrev : xPrev ∈ C) (hxTil : xTil ∈ C) (hx : x ∈ C) :
    cvxLs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
        (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g xPrev xTil σ).2 - finiteSumObj f x)) ≤
      cvxRs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
          (finiteSumObj f xTil - finiteSumObj f x) +
        (1 / 2 * ‖x - xPrev‖ ^ 2 - 1 / 2 * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
          ∑ σ : Fin (sched.T s) → Fin n,
            ‖x - (arcsEpoch C D τ sched s g xPrev xTil σ).1‖ ^ 2)) +
        ∑ t ∈ Finset.Icc 1 (sched.T s), sched.η s t := by
  have htel := arcs_inner_telescope C D τ sched s hfs.n_pos g hfs.convex_comp hC x hxPrev hxTil
    hα0 hp0 h1αp hγ hT hθ 0 fun k hk xBarPrev xPrev' _ hxPrev' ↦ by
    have hl2 := arcs_lemma2_fo hC hfs hτ hstrong hα0 hα1 hγ
      (hη _ (Finset.mem_Icc.2 ⟨by omega, hk⟩)) hden h1αp hp_cond xBarPrev xTil hxPrev' hx
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (arcsInnerStep C D τ (sched.γ s) (sched.α s)
        (sched.p s) (sched.η s (k + 1)) g xTil i xPrev' xBarPrev).1‖ ^ 2 := by positivity
    have hτγ := mul_nonneg hτ hγ.le
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ (1 + τ * sched.γ s) / 2) hnn
    linarith
  linarith

/-- Full-tape first-order convex one-epoch descent inequality for epoch `S + 1` under
`arcsMeasure`. -/
theorem arcs_lemma8_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f)) (sched : ArcsSchedule) (S : ℕ)
    (hα_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.α s) (hp_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.p s)
    (h1_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ 1 - sched.α s - sched.p s)
    (hθn : ∀ s ∈ Finset.Icc 1 S, ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθp : ∀ s ∈ Finset.Icc 1 S, 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    (hT : 1 ≤ sched.T (S + 1)) (hα0 : 0 < sched.α (S + 1)) (hα1 : sched.α (S + 1) ≤ 1)
    (hγ : 0 < sched.γ (S + 1)) (hp0 : 0 ≤ sched.p (S + 1))
    (hden : 0 < 1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1))
    (h1αp : 0 ≤ 1 - sched.α (S + 1) - sched.p (S + 1))
    (hp_cond : 0 ≤ sched.p (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1) /
      (1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1)))
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), 0 ≤ sched.η (S + 1) t)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.θ (S + 1) t =
      cvxTheta (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) t)
    {x0 xTil0 x : E} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hx : x ∈ C) :
    cvxLs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
        ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 (S + 1) ω).2 - finiteSumObj f x)
          ∂arcsMeasure sched.T n (S + 1) ≤
      cvxRs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
          ∫ ωPrev, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ωPrev).2 -
            finiteSumObj f x) ∂arcsMeasure sched.T n S +
        (1 / 2 * ∫ ωPrev, ‖x - (arcsRun C D τ sched g x0 xTil0 S ωPrev).1‖ ^ 2
            ∂arcsMeasure sched.T n S -
          1 / 2 * ∫ ω, ‖x - (arcsRun C D τ sched g x0 xTil0 (S + 1) ω).1‖ ^ 2
            ∂arcsMeasure sched.T n (S + 1)) +
        ∑ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.η (S + 1) t :=
  arcs_lemma8_lift hC hfs.n_pos τ sched S g f hα_p hp_p h1_p hθn hθp x hx0 hxTil0 _
    fun _ _ h1 h2 ↦ arcs_lemma8_fo_epoch hC hfs hτ hstrong sched (S + 1) hT hα0 hα1 hγ hp0
      hden h1αp hp_cond hη hθ h1 h2 hx

/-- Sharp single outer-epoch zeroth-order convex descent inequality over uniform inner tapes. -/
theorem arcs_lemma8_zo_sharp_epoch {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f)) (hμ : 0 < μ) (sched : ArcsSchedule)
    (s : ℕ) (hT : 1 ≤ sched.T s) (hα0 : 0 < sched.α s) (hα1 : sched.α s ≤ 1)
    (hγ : 0 < sched.γ s) (hp0 : 0 ≤ sched.p s)
    (hden : 0 < 1 + τ * sched.γ s - L * sched.α s * sched.γ s)
    (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hp_cond : 0 ≤ sched.p s -
      2 * sched.α s * sched.γ s * L / (1 + τ * sched.γ s - L * sched.α s * sched.γ s))
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.η s t)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T s),
      sched.θ s t = cvxTheta (sched.γ s) (sched.α s) (sched.p s) (sched.T s) t)
    {xPrev xTil x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hxTil : xTil ∈ C)
    (hx : x ∈ C) :
    cvxLs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
        (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n, (finiteSumObj f
          (arcsEpoch C D τ sched s (arcsZOGrad f μ) xPrev xTil σ).2 - finiteSumObj f x)) ≤
      cvxRs (sched.γ s) (sched.α s) (sched.p s) (sched.T s) *
          (finiteSumObj f xTil - finiteSumObj f x) +
        (1 / 2 * ‖x - xPrev‖ ^ 2 - 1 / 2 * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
          ∑ σ : Fin (sched.T s) → Fin n,
            ‖x - (arcsEpoch C D τ sched s (arcsZOGrad f μ) xPrev xTil σ).1‖ ^ 2)) +
        ∑ t ∈ Finset.Icc 1 (sched.T s), sched.η s t +
        sched.γ s * (sched.T s : ℝ) * D * μ * L * Real.sqrt d / 2 +
        (sched.T s : ℝ) * (sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
          (1 + τ * sched.γ s - L * sched.α s * sched.γ s)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hfs.n_pos
  set B : ℝ := sched.γ s * D * μ * L * Real.sqrt d / 2 +
    sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * sched.γ s - L * sched.α s * sched.γ s)
  have htel := arcs_inner_telescope C D τ sched s hfs.n_pos (arcsZOGrad f μ) hfs.convex_comp hC
    x hxPrev hxTil hα0 hp0 h1αp hγ hT hθ B fun k hk xBarPrev xPrev' hxBarPrev hxPrev' ↦ by
    have hl2 := arcs_lemma2_zo_sharp hC hfs hτ hstrong hα0 hα1 hγ
      (hη _ (Finset.mem_Icc.2 ⟨by omega, hk⟩)) hμ hden h1αp hp_cond xBarPrev xTil hxPrev' hx
    set xU := arcsUnder τ (sched.γ s) (sched.α s) (sched.p s) xBarPrev xPrev' xTil
    set u := centralDiffGrad (finiteSumObj f) μ xU - finiteSumGrad g xU
    set st := fun i : Fin n ↦ arcsInnerStep C D τ (sched.γ s) (sched.α s) (sched.p s)
      (sched.η s (k + 1)) (arcsZOGrad f μ) xTil i xPrev' xBarPrev
    have hu := norm_centralDiffGrad_sub_le_half hfs.hasLipschitzGrad hμ xU
    have hinner_i : ∀ i : Fin n, -sched.γ s * ⟪u, (st i).1 - x⟫ ≤
        sched.γ s * D * μ * L * Real.sqrt d / 2 := fun i ↦ by
      have hm := (arcsInnerStep_mem hC τ (sched.γ s) hα0.le hp0 h1αp (sched.η s (k + 1))
        (arcsZOGrad f μ) hxTil hxPrev' hxBarPrev i).1
      have hcs : -⟪u, (st i).1 - x⟫ ≤ ‖u‖ * ‖(st i).1 - x‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-u) ((st i).1 - x)
      have hprod := mul_le_mul hu (hC.norm_sub_le hm hx) (norm_nonneg _)
        (by have := hfs.L_pos; positivity)
      exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) hγ.le).trans_eq' (by ring) |>.trans_eq
        (by ring)
    have havg : (n : ℝ)⁻¹ * ∑ i : Fin n, (-sched.γ s * ⟪u, (st i).1 - x⟫) ≤
        sched.γ s * D * μ * L * Real.sqrt d / 2 := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinner_i i)
        (inv_nonneg.2 hn_pos.le)).trans_eq ?_
      simp [hn_pos.ne']
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2 := by positivity
    have hτγ := mul_nonneg hτ hγ.le
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ (1 + τ * sched.γ s) / 2) hnn
    dsimp only [B, u, xU, st] at *; linarith
  have hB : (sched.T s : ℝ) * B = sched.γ s * (sched.T s : ℝ) * D * μ * L * Real.sqrt d / 2 +
      (sched.T s : ℝ) * (sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
        (1 + τ * sched.γ s - L * sched.α s * sched.γ s)) := by dsimp only [B]; ring
  linarith

/-- Sharp full-tape zeroth-order one-epoch convex descent inequality at epoch `S + 1` under
`arcsMeasure`. -/
theorem arcs_lemma8_zo_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f)) (hμ : 0 < μ) (sched : ArcsSchedule)
    (S : ℕ) (hα_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.α s)
    (hp_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.p s)
    (h1_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ 1 - sched.α s - sched.p s)
    (hθn : ∀ s ∈ Finset.Icc 1 S, ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθp : ∀ s ∈ Finset.Icc 1 S, 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    (hT : 1 ≤ sched.T (S + 1)) (hα0 : 0 < sched.α (S + 1)) (hα1 : sched.α (S + 1) ≤ 1)
    (hγ : 0 < sched.γ (S + 1)) (hp0 : 0 ≤ sched.p (S + 1))
    (hden : 0 < 1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1))
    (h1αp : 0 ≤ 1 - sched.α (S + 1) - sched.p (S + 1))
    (hp_cond : 0 ≤ sched.p (S + 1) - 2 * sched.α (S + 1) * sched.γ (S + 1) * L /
      (1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1)))
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), 0 ≤ sched.η (S + 1) t)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.θ (S + 1) t =
      cvxTheta (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) t)
    {x0 xTil0 x : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hx : x ∈ C) :
    cvxLs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
        ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (S + 1) ω).2 -
          finiteSumObj f x) ∂arcsMeasure sched.T n (S + 1) ≤
      cvxRs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
          ∫ ωPrev, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ωPrev).2 -
            finiteSumObj f x) ∂arcsMeasure sched.T n S +
        (1 / 2 * ∫ ωPrev, ‖x - (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ωPrev).1‖ ^ 2
            ∂arcsMeasure sched.T n S -
          1 / 2 * ∫ ω, ‖x - (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (S + 1) ω).1‖ ^ 2
            ∂arcsMeasure sched.T n (S + 1)) +
        ∑ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.η (S + 1) t +
        sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d / 2 +
        (sched.T (S + 1) : ℝ) * (sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
          (1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1))) := by
  have hl := arcs_lemma8_lift hC hfs.n_pos τ sched S (arcsZOGrad f μ) f hα_p hp_p h1_p hθn hθp x
    hx0 hxTil0
    (∑ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.η (S + 1) t +
      sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d / 2 +
      (sched.T (S + 1) : ℝ) * (sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
        (1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1))))
    fun _ _ h1 h2 ↦ by
      have he := arcs_lemma8_zo_sharp_epoch hC hfs hτ hstrong hμ sched (S + 1) hT hα0 hα1 hγ hp0
        hden h1αp hp_cond hη hθ h1 h2 hx
      linarith
  linarith

/-- Full-tape zeroth-order one-epoch convex descent inequality at epoch `S + 1` under
`arcsMeasure` with loosened variance constant. -/
theorem arcs_lemma8_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hτ : 0 ≤ τ)
    (hstrong : StrongConvexOn univ τ (finiteSumObj f)) (hμ : 0 < μ) (sched : ArcsSchedule)
    (S : ℕ) (hα_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.α s)
    (hp_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ sched.p s)
    (h1_p : ∀ s ∈ Finset.Icc 1 S, 0 ≤ 1 - sched.α s - sched.p s)
    (hθn : ∀ s ∈ Finset.Icc 1 S, ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθp : ∀ s ∈ Finset.Icc 1 S, 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t)
    (hT : 1 ≤ sched.T (S + 1)) (hα0 : 0 < sched.α (S + 1)) (hα1 : sched.α (S + 1) ≤ 1)
    (hγ : 0 < sched.γ (S + 1)) (hp0 : 0 ≤ sched.p (S + 1))
    (h1Lαγ : 0 < 1 - L * sched.α (S + 1) * sched.γ (S + 1))
    (h1αp : 0 ≤ 1 - sched.α (S + 1) - sched.p (S + 1))
    (hp_cond : 0 < sched.p (S + 1) - 4 * sched.α (S + 1) * sched.γ (S + 1) * L /
      (1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1)))
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), 0 ≤ sched.η (S + 1) t)
    (hθ : ∀ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.θ (S + 1) t =
      cvxTheta (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) t)
    {x0 xTil0 x : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hx : x ∈ C) :
    cvxLs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
        ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (S + 1) ω).2 -
          finiteSumObj f x) ∂arcsMeasure sched.T n (S + 1) ≤
      cvxRs (sched.γ (S + 1)) (sched.α (S + 1)) (sched.p (S + 1)) (sched.T (S + 1)) *
          ∫ ωPrev, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ωPrev).2 -
            finiteSumObj f x) ∂arcsMeasure sched.T n S +
        (1 / 2 * ∫ ωPrev, ‖x - (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ωPrev).1‖ ^ 2
            ∂arcsMeasure sched.T n S -
          1 / 2 * ∫ ω, ‖x - (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (S + 1) ω).1‖ ^ 2
            ∂arcsMeasure sched.T n (S + 1)) +
        ∑ t ∈ Finset.Icc 1 (sched.T (S + 1)), sched.η (S + 1) t +
        sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d +
        (sched.T (S + 1) : ℝ) * (6 * sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
          (1 - L * sched.α (S + 1) * sched.γ (S + 1))) := by
  have hL := hfs.L_pos; have hτγ : 0 ≤ τ * sched.γ (S + 1) := mul_nonneg hτ hγ.le
  have hden : 0 < 1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1) := by linarith
  set A := 1 + τ * sched.γ (S + 1) - L * sched.α (S + 1) * sched.γ (S + 1)
  have hq0 : 0 ≤ sched.α (S + 1) * sched.γ (S + 1) * L / A := by positivity
  have hp2 : 0 ≤ sched.p (S + 1) - 2 * sched.α (S + 1) * sched.γ (S + 1) * L / A := by
    rw [show 2 * sched.α (S + 1) * sched.γ (S + 1) * L / A =
        2 * (sched.α (S + 1) * sched.γ (S + 1) * L / A) by ring]
    rw [show 4 * sched.α (S + 1) * sched.γ (S + 1) * L / A =
        4 * (sched.α (S + 1) * sched.γ (S + 1) * L / A) by ring] at hp_cond
    linarith
  have hsharp := arcs_lemma8_zo_sharp hC hfs hτ hstrong hμ sched S hα_p hp_p h1_p hθn hθp
    hT hα0 hα1 hγ hp0 hden h1αp hp2 hη hθ hx0 hxTil0 hx
  have hbias_nn : 0 ≤ sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d := by
    have := hC.diam_nonneg; positivity
  set q := sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
    (1 - L * sched.α (S + 1) * sched.γ (S + 1))
  have hq1 : sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / A ≤ q := by
    rw [div_le_div_iff₀ hden h1Lαγ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hden_le : sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / A ≤ 6 * q := by
    have : 0 ≤ q := by positivity
    linarith
  have hvar_le := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (sched.T (S + 1)))
  have h6q : 6 * q = 6 * sched.γ (S + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
      (1 - L * sched.α (S + 1) * sched.γ (S + 1)) := by dsimp only [q]; ring
  have hbias_le : sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d / 2 ≤
      sched.γ (S + 1) * (sched.T (S + 1) : ℝ) * D * μ * L * Real.sqrt d := by linarith
  rw [h6q] at hvar_le
  dsimp only [A] at hvar_le; linarith

end Lemma8

/-! ### Convex `ARCS` Convergence Rate (`Theorem 5`, ``) -/

section Theorem1

private lemma sum_Icc_two_pow_sub_one (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, pow_succ]; ring

private lemma cvxRs_one_eq (c : ℝ) (n : ℕ) {L : ℝ} (hL : L ≠ 0) (hc : c ≠ 0) :
    cvxRs (1 / (c * L * cvxArcsAlpha n 1)) (cvxArcsAlpha n 1) (1 / 2) (cvxArcsT n 1) =
      2 / (c * L) := by
  rw [cvxRs_def, cvxArcsAlpha_of_le (epochThreshold_pos n), cvxArcsT_of_le (epochThreshold_pos n),
    Nat.sub_self, pow_zero, Nat.cast_one]
  field_simp; ring

private lemma cvxRs_succ_le_cvxLs (c : ℝ) (n : ℕ) {L : ℝ} (hL : 0 < L) (hc : 0 < c) {s : ℕ}
    (hs : 1 ≤ s) :
    cvxRs (1 / (c * L * cvxArcsAlpha n (s + 1))) (cvxArcsAlpha n (s + 1)) (1 / 2)
        (cvxArcsT n (s + 1)) ≤
      cvxLs (1 / (c * L * cvxArcsAlpha n s)) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) := by
  by_cases hlt : s < epochThreshold n
  · have hs0 : s ≤ epochThreshold n := hlt.le
    rw [cvxRs_def, cvxLs_def, cvxArcsAlpha_of_le hlt, cvxArcsAlpha_of_le hs0,
      cvxArcsT_of_le hlt, cvxArcsT_of_le hs0, show s + 1 - 1 = s by omega]
    have h2 : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    push_cast; rw [h2]; exact le_of_eq (by field_simp [hL.ne', hc.ne']; ring)
  · have hs0 : epochThreshold n ≤ s := not_lt.1 hlt
    have hTs : cvxArcsT n s = 2 ^ (epochThreshold n - 1) := by
      rcases eq_or_lt_of_le hs0 with rfl | hgt
      · exact cvxArcsT_of_le le_rfl
      · exact cvxArcsT_of_gt hgt
    rw [cvxRs_def, cvxLs_def, cvxArcsAlpha_succ_of_ge hs0, cvxArcsAlpha_of_ge hs0, hTs,
      cvxArcsT_of_gt (Nat.lt_succ_of_le hs0)]
    set k : ℝ := ((s - epochThreshold n : ℕ) : ℝ)
    set T0 : ℝ := ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ)
    have hT0 : 1 ≤ T0 := by
      dsimp only [T0]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (epochThreshold n - 1))
    have hdiff : 1 / (c * L * (2 / (k + 4))) / (2 / (k + 4)) + (T0 - 1) *
          (1 / (c * L * (2 / (k + 4))) * (2 / (k + 4) + 1 / 2) / (2 / (k + 4))) -
        (1 / (c * L * (2 / (k + 5))) / (2 / (k + 5)) * (1 - 2 / (k + 5)) +
          (T0 - 1) * (1 / (c * L * (2 / (k + 5))) * (1 / 2) / (2 / (k + 5)))) =
        1 / (4 * c * L) + (T0 - 1) * (2 * k + 7) / (8 * c * L) := by
      field_simp [hL.ne', hc.ne', (by positivity : k + 4 ≠ 0), (by positivity : k + 5 ≠ 0)]; ring
    have hnn : 0 ≤ 1 / (4 * c * L) + (T0 - 1) * (2 * k + 7) / (8 * c * L) := by
      have hT1 : 0 ≤ T0 - 1 := sub_nonneg.2 hT0; positivity
    linarith

private lemma cvxLs_of_le (c : ℝ) (n : ℕ) {L : ℝ} (hL : L ≠ 0) (hc : c ≠ 0) {s : ℕ}
    (hs1 : 1 ≤ s) (hs0 : s ≤ epochThreshold n) :
    cvxLs (1 / (c * L * cvxArcsAlpha n s)) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s) =
      (2 : ℝ) ^ (s + 1) / (c * L) := by
  rw [cvxLs_def, cvxArcsAlpha_of_le hs0, cvxArcsT_of_le hs0,
    show s + 1 = (s - 1) + 2 by omega, pow_add]
  push_cast; field_simp; ring

private lemma cvxLs_ge_of_gt (c : ℝ) (n : ℕ) {L : ℝ} (hL : 0 < L) (hc : 0 < c) {S : ℕ}
    (hS : epochThreshold n < S) :
    (n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2 / (16 * c * L) ≤
      cvxLs (1 / (c * L * cvxArcsAlpha n S)) (cvxArcsAlpha n S) (1 / 2) (cvxArcsT n S) := by
  set K : ℝ := (S : ℝ) - (epochThreshold n : ℝ) + 4
  have hK : 5 ≤ K := by
    have : (epochThreshold n : ℝ) + 1 ≤ S := by exact_mod_cast (hS : epochThreshold n + 1 ≤ S)
    linarith
  set T0 : ℝ := ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ)
  have hT0_1 : 1 ≤ T0 := by
    dsimp only [T0]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (epochThreshold n - 1))
  have hT0_n : (n : ℝ) / 2 < T0 := by simpa [T0] using half_lt_two_pow_epochThreshold_sub_one n
  rw [cvxLs_def, cvxArcsAlpha_of_gt hS, cvxArcsT_of_gt hS]
  have hid : 1 / (c * L * (2 / K)) / (2 / K) + (T0 - 1) *
        (1 / (c * L * (2 / K)) * (2 / K + 1 / 2) / (2 / K)) =
      K * (T0 - 1) / (2 * c * L) + K ^ 2 * (T0 + 1) / (8 * c * L) := by
    field_simp [hL.ne', hc.ne', (by linarith : K ≠ 0)]; ring
  have h1 : 0 ≤ K * (T0 - 1) / (2 * c * L) := by
    have : 0 ≤ T0 - 1 := sub_nonneg.2 hT0_1; positivity
  have h2 : (n : ℝ) * K ^ 2 / (16 * c * L) ≤ K ^ 2 * (T0 + 1) / (8 * c * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ 2 * (T0 + 1))
      (by positivity : 0 ≤ K ^ 2 * (8 * c * L))
    linarith
  linarith

private lemma arcs_outer_telescope (E Lval Rval N H : ℕ → ℝ) {S : ℕ} (hS : 1 ≤ S)
    (hstep : ∀ k : ℕ, Lval (k + 1) * E (k + 1) + 1 / 2 * N (k + 1) ≤
      Rval (k + 1) * E k + 1 / 2 * N k + H (k + 1))
    (hE : ∀ s ∈ Finset.Icc 1 S, 0 ≤ E s)
    (hRL : ∀ s : ℕ, 1 ≤ s → Rval (s + 1) ≤ Lval s) (hN : 0 ≤ N S) :
    Lval S * E S ≤ Rval 1 * E 0 + 1 / 2 * N 0 + ∑ s ∈ Finset.Icc 1 S, H s := by
  have hmain : ∀ m : ℕ, (∀ s ∈ Finset.Icc 1 (m + 1), 0 ≤ E s) →
      Lval (m + 1) * E (m + 1) + 1 / 2 * N (m + 1) ≤
        Rval 1 * E 0 + 1 / 2 * N 0 + ∑ s ∈ Finset.Icc 1 (m + 1), H s := by
    intro m; induction m with
    | zero => intro _; simpa using hstep 0
    | succ m ih =>
      intro hm
      have hih := ih fun s hs ↦ hm s (Finset.mem_Icc.2
        ⟨(Finset.mem_Icc.1 hs).1, (Finset.mem_Icc.1 hs).2.trans (Nat.le_succ _)⟩)
      have hEm1 : 0 ≤ E (m + 1) := hm (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hR := mul_le_mul_of_nonneg_right (hRL (m + 1) (by omega)) hEm1
      have hs := hstep (m + 1)
      rw [Finset.sum_Icc_succ_top (by omega) H]; linarith
  have hres := hmain (S - 1) (by rwa [Nat.sub_add_cancel hS])
  rw [Nat.sub_add_cancel hS] at hres; linarith

private lemma sum_cvxEta_le {n : ℕ} {D0 L : ℝ} (hD0 : 0 ≤ D0) (hL : 0 < L) {S : ℕ}
    (hS : 1 ≤ S) :
    ∑ s ∈ Finset.Icc 1 S, ∑ _t ∈ Finset.Icc 1 (cvxArcsT n s), cvxEta n D0 L s _t ≤
      D0 * (Real.log S + 1) / L := by
  have hrow : ∀ s ∈ Finset.Icc 1 S,
      ∑ _t ∈ Finset.Icc 1 (cvxArcsT n s), cvxEta n D0 L s _t = D0 / L * (s : ℝ)⁻¹ := fun s hs ↦ by
    have hs_pos : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 (Finset.mem_Icc.1 hs).1).ne'
    have hT_pos : (cvxArcsT n s : ℝ) ≠ 0 := (Nat.cast_pos.2 (cvxArcsT_pos n s)).ne'
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, cvxEta_def]
    field_simp [hs_pos, hT_pos, hL.ne']
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le_log_add_one hS)
    (div_nonneg hD0 hL.le)).trans_eq (by ring)

private lemma arcsRun_integral_sub_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ}
    (sched : ArcsSchedule) (gradComp : Fin n → E → E) {f : Fin n → E → ℝ} {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hα : ∀ u, 0 ≤ sched.α u) (hp : ∀ u, 0 ≤ sched.p u)
    (h1αp : ∀ u, 0 ≤ 1 - sched.α u - sched.p u) (hθn : ∀ u t, 0 ≤ sched.θ u t)
    (hθp : ∀ u, 0 < ∑ t ∈ Finset.Icc 1 (sched.T u), sched.θ u t) (s : ℕ) :
    0 ≤ ∫ ω, (finiteSumObj f (arcsRun C D 0 sched gradComp x0 xTil0 s ω).2 -
      finiteSumObj f xStar) ∂arcsMeasure sched.T n s := by
  rw [integral_arcsMeasure_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ω _ ↦ sub_nonneg.2
    (hmin (arcsRun_mem hC 0 sched gradComp hx0 hxTil0 (fun u _ ↦ hα u) (fun u _ ↦ hp u)
      (fun u _ ↦ h1αp u) (fun u _ t _ ↦ hθn u t) (fun u _ ↦ hθp u) ω).2))

private lemma cvx_outer_telescope_bound {n : ℕ} (hn : 0 < n) {L D0 c : ℝ} (hL : 0 < L)
    (hD0 : 0 ≤ D0) (hc : 1 ≤ c) {S : ℕ} (hS : 1 ≤ S) (EE NN B : ℕ → ℝ)
    (hstep : ∀ k : ℕ,
      cvxLs (1 / (c * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE (k + 1) + 1 / 2 * NN (k + 1) ≤
        cvxRs (1 / (c * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE k + 1 / 2 * NN k +
          (∑ _t ∈ Finset.Icc 1 (cvxArcsT n (k + 1)), cvxEta n D0 L (k + 1) _t) + B (k + 1))
    (hEE_nn : ∀ s ∈ Finset.Icc 1 S, 0 ≤ EE s) (hNN_nn : 0 ≤ NN S)
    (h0 : cvxRs (1 / (c * L * cvxArcsAlpha n 1)) (cvxArcsAlpha n 1) (1 / 2) (cvxArcsT n 1) *
        EE 0 + 1 / 2 * NN 0 = D0 / (2 * c * L)) :
    (S ≤ epochThreshold n → EE S ≤ c * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1) +
      (c * L / (2 : ℝ) ^ (S + 1)) * ∑ s ∈ Finset.Icc 1 S, B s) ∧
    (epochThreshold n < S →
      EE S ≤ 16 * c * D0 * (Real.log S + 2) /
          ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2) +
        (16 * c * L / ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2)) *
          ∑ s ∈ Finset.Icc 1 S, B s) := by
  have hc_pos : 0 < c := by linarith
  set LL : ℕ → ℝ := fun s ↦
    cvxLs (1 / (c * L * cvxArcsAlpha n s)) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s)
  set RR : ℕ → ℝ := fun s ↦
    cvxRs (1 / (c * L * cvxArcsAlpha n s)) (cvxArcsAlpha n s) (1 / 2) (cvxArcsT n s)
  set HH : ℕ → ℝ := fun s ↦ (∑ _t ∈ Finset.Icc 1 (cvxArcsT n s), cvxEta n D0 L s _t) + B s
  have htel := arcs_outer_telescope EE LL RR NN HH hS
    (fun k ↦ (hstep k).trans_eq (by dsimp only [HH]; ring)) hEE_nn
    (fun s hs ↦ cvxRs_succ_le_cvxLs c n hL hc_pos hs) hNN_nn
  have hsum_H : ∑ s ∈ Finset.Icc 1 S, HH s ≤
      D0 * (Real.log S + 1) / L + ∑ s ∈ Finset.Icc 1 S, B s := by
    simp only [HH, Finset.sum_add_distrib]
    exact add_le_add (sum_cvxEta_le (n := n) hD0 hL hS) le_rfl
  have hcomb : LL S * EE S ≤
      (D0 / (2 * c * L) + D0 * (Real.log S + 1) / L) + ∑ s ∈ Finset.Icc 1 S, B s := by linarith
  constructor
  · intro hS_le
    have hLS : LL S = (2 : ℝ) ^ (S + 1) / (c * L) :=
      cvxLs_of_le c n hL.ne' hc_pos.ne' hS hS_le
    have hLS_pos : 0 < (2 : ℝ) ^ (S + 1) / (c * L) := by positivity
    rw [hLS] at hcomb
    have hdiv := (le_div_iff₀' hLS_pos).2 hcomb
    rw [add_div] at hdiv
    have hobj : (D0 / (2 * c * L) + D0 * (Real.log S + 1) / L) / ((2 : ℝ) ^ (S + 1) / (c * L)) ≤
        c * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1) := by
      rw [show (D0 / (2 * c * L) + D0 * (Real.log S + 1) / L) / ((2 : ℝ) ^ (S + 1) / (c * L)) =
          (D0 / 2 + c * D0 * (Real.log S + 1)) / (2 : ℝ) ^ (S + 1) by
            field_simp [hL.ne', hc_pos.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hB : (∑ s ∈ Finset.Icc 1 S, B s) / ((2 : ℝ) ^ (S + 1) / (c * L)) =
        (c * L / (2 : ℝ) ^ (S + 1)) * ∑ s ∈ Finset.Icc 1 S, B s := by
      field_simp [hc_pos.ne', hL.ne']
    linarith
  · intro hS_gt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    set K : ℝ := (S : ℝ) - (epochThreshold n : ℝ) + 4
    have hK_pos : 0 < K := by
      have : (epochThreshold n : ℝ) + 1 ≤ S := by exact_mod_cast (hS_gt : epochThreshold n + 1 ≤ S)
      linarith
    have hLS := cvxLs_ge_of_gt c n hL hc_pos hS_gt
    have hlow := mul_le_mul_of_nonneg_right hLS (hEE_nn S (Finset.mem_Icc.2 ⟨hS, le_rfl⟩))
    have hden_pos : 0 < (n : ℝ) * K ^ 2 / (16 * c * L) := by positivity
    have hdiv := (le_div_iff₀' hden_pos).2 (hlow.trans hcomb)
    rw [add_div] at hdiv
    have hobj : (D0 / (2 * c * L) + D0 * (Real.log S + 1) / L) / ((n : ℝ) * K ^ 2 / (16 * c * L)) ≤
        16 * c * D0 * (Real.log S + 2) / ((n : ℝ) * K ^ 2) := by
      rw [show (D0 / (2 * c * L) + D0 * (Real.log S + 1) / L) / ((n : ℝ) * K ^ 2 / (16 * c * L)) =
          (8 * D0 + 16 * c * D0 * (Real.log S + 1)) / ((n : ℝ) * K ^ 2) by
            field_simp [hL.ne', hc_pos.ne', hn_pos.ne', hK_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hB : (∑ s ∈ Finset.Icc 1 S, B s) / ((n : ℝ) * K ^ 2 / (16 * c * L)) =
        (16 * c * L / ((n : ℝ) * K ^ 2)) * ∑ s ∈ Finset.Icc 1 S, B s := by
      field_simp [hc_pos.ne', hL.ne', hn_pos.ne', hK_pos.ne']
    linarith

/-- First-order convex convergence rate: for `1 ≤ S ≤ epochThreshold n`,
`𝔼[f(x̃^S) - f(x*)] ≤ 3 * D0 * (Real.log S + 2) / 2 ^ (S + 1)`; for `epochThreshold n < S`,
`𝔼[f(x̃^S) - f(x*)] ≤ 48 * D0 * (Real.log S + 2) / (n * (S - epochThreshold n + 4) ^ 2)`. -/
theorem arcs_theorem1_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hfs : IsConvexSmoothFiniteSum L f g)
    {x0 xTil0 xStar : E} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) (S : ℕ) (hS : 1 ≤ S) :
    let D0 := cvxFOD0 f L x0 xTil0 xStar
    let sched := convexFOSchedule n L D0
    (S ≤ epochThreshold n →
      ∫ ω, (finiteSumObj f (arcsRun C D 0 sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
          ∂arcsMeasure sched.T n S ≤
        3 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1)) ∧
    (epochThreshold n < S →
      ∫ ω, (finiteSumObj f (arcsRun C D 0 sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
          ∂arcsMeasure sched.T n S ≤
        48 * D0 * (Real.log S + 2) /
          ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2)) := by
  dsimp only; set D0 := cvxFOD0 f L x0 xTil0 xStar; set sched := convexFOSchedule n L D0
  have hL := hfs.L_pos; have hD0 := cvxFOD0_nonneg (x0 := x0) hL.le hxTil0 hmin
  have hval := convexFOSchedule_valid n hL hD0
  set EE : ℕ → ℝ := fun s ↦
    ∫ ω, (finiteSumObj f (arcsRun C D 0 sched g x0 xTil0 s ω).2 - finiteSumObj f xStar)
      ∂arcsMeasure sched.T n s
  set NN : ℕ → ℝ := fun s ↦
    ∫ ω, ‖xStar - (arcsRun C D 0 sched g x0 xTil0 s ω).1‖ ^ 2 ∂arcsMeasure sched.T n s
  have hstep : ∀ k : ℕ,
      cvxLs (1 / (3 * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE (k + 1) + 1 / 2 * NN (k + 1) ≤
        cvxRs (1 / (3 * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE k + 1 / 2 * NN k +
          (∑ _t ∈ Finset.Icc 1 (cvxArcsT n (k + 1)), cvxEta n D0 L (k + 1) _t) + 0 := fun k ↦ by
    have hv := hval (k + 1)
    have h8 := arcs_lemma8_fo hC hfs le_rfl hfs.strongConvexOn_zero_obj sched k
      (fun s _ ↦ (hval s).2.1.le) (fun s _ ↦ by rw [(hval s).2.2.2.2.1]; norm_num)
      (fun s _ ↦ (hval s).2.2.2.2.2.2.1) (fun s _ t _ ↦ ((hval s).2.2.2.2.2.2.2.2.2.1 t).le)
      (fun s _ ↦ (hval s).2.2.2.2.2.2.2.2.2.2) hv.1 hv.2.1 (by linarith [hv.2.2.1])
      hv.2.2.2.1 (by rw [hv.2.2.2.2.1]; norm_num) (by linarith [hv.2.2.2.2.2.1])
      hv.2.2.2.2.2.2.1 (by rw [zero_mul, add_zero]; exact hv.2.2.2.2.2.2.2.1)
      (fun t _ ↦ hv.2.2.2.2.2.2.2.2.1 t) (fun t _ ↦ by simp [sched]) hx0 hxTil0 hxStar
    simp only [sched, convexFOSchedule_γ, convexFOSchedule_α, convexFOSchedule_p,
      convexFOSchedule_T, convexFOSchedule_η, cvxGammaFO_def] at h8
    dsimp only [EE, NN]; linarith
  have hEE_nn : ∀ s ∈ Finset.Icc 1 S, 0 ≤ EE s := fun s _ ↦
    arcsRun_integral_sub_nonneg hC sched g hx0 hxTil0 hmin (fun u ↦ (hval u).2.1.le)
      (fun u ↦ by rw [(hval u).2.2.2.2.1]; norm_num) (fun u ↦ (hval u).2.2.2.2.2.2.1)
      (fun u t ↦ ((hval u).2.2.2.2.2.2.2.2.2.1 t).le) (fun u ↦ (hval u).2.2.2.2.2.2.2.2.2.2) s
  have hNN_nn : 0 ≤ NN S := by
    dsimp only [NN]; rw [integral_arcsMeasure_eq_avg]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h0 : cvxRs (1 / (3 * L * cvxArcsAlpha n 1)) (cvxArcsAlpha n 1) (1 / 2) (cvxArcsT n 1) *
      EE 0 + 1 / 2 * NN 0 = D0 / (2 * 3 * L) := by
    rw [cvxRs_one_eq 3 n hL.ne' (by norm_num)]
    dsimp only [EE, NN]
    rw [integral_arcsMeasure_zero C D 0 sched g x0 xTil0
        (fun q ↦ finiteSumObj f q.2 - finiteSumObj f xStar),
      integral_arcsMeasure_zero C D 0 sched g x0 xTil0 (fun q ↦ ‖xStar - q.1‖ ^ 2),
      norm_sub_rev xStar x0]
    dsimp only [D0]; rw [cvxFOD0_def]
    field_simp [hL.ne']; ring
  simpa [show (16 : ℝ) * 3 = 48 by norm_num] using
    cvx_outer_telescope_bound hfs.n_pos hL hD0 (by norm_num : (1 : ℝ) ≤ 3) hS EE NN
      (fun _ ↦ 0) hstep hEE_nn hNN_nn h0

/-- Zeroth-order convex convergence rate using coordinate finite differences (`arcsZOGrad`).
Proved via `arcs_lemma8_zo_sharp` and `√d ≤ √(d ^ 2 / 2 + 2 * d)`. -/
theorem arcs_theorem1_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsConvexSmoothFiniteSum L f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) (S : ℕ) (hS : 1 ≤ S) :
    let D0 := cvxZOD0 f L x0 xTil0 xStar
    let sched := convexZOSchedule n L D0
    let gradComp := arcsZOGrad f μ
    (S ≤ epochThreshold n →
      ∫ ω, (finiteSumObj f (arcsRun C D 0 sched gradComp x0 xTil0 S ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
        5 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1) +
          D * μ * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) + μ ^ 2 * L * (d : ℝ) / 2) ∧
    (epochThreshold n < S →
      ∫ ω, (finiteSumObj f (arcsRun C D 0 sched gradComp x0 xTil0 S ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
        80 * D0 * (Real.log S + 2) /
            ((n : ℝ) * ((S : ℝ) - (epochThreshold n : ℝ) + 4) ^ 2) +
          2 * ((S : ℝ) - (epochThreshold n : ℝ) + 4) * μ ^ 2 * L * (d : ℝ) +
          4 * ((S : ℝ) - (epochThreshold n : ℝ) + 4) * D * μ * L *
            Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d)) := by
  dsimp only; set D0 := cvxZOD0 f L x0 xTil0 xStar; set sched := convexZOSchedule n L D0
  set gradComp := arcsZOGrad f μ
  have hL := hfs.L_pos; have hD := hC.diam_nonneg
  have hD0 := cvxZOD0_nonneg (x0 := x0) hL.le hxTil0 hmin
  have hval := convexZOSchedule_valid n hL hD0
  set EE : ℕ → ℝ := fun s ↦
    ∫ ω, (finiteSumObj f (arcsRun C D 0 sched gradComp x0 xTil0 s ω).2 - finiteSumObj f xStar)
      ∂arcsMeasure sched.T n s
  set NN : ℕ → ℝ := fun s ↦
    ∫ ω, ‖xStar - (arcsRun C D 0 sched gradComp x0 xTil0 s ω).1‖ ^ 2 ∂arcsMeasure sched.T n s
  set B : ℕ → ℝ := fun s ↦
    sched.γ s * (sched.T s : ℝ) * (D * μ * L * Real.sqrt d / 2) +
      (sched.γ s / sched.α s * (sched.T s : ℝ)) * (μ ^ 2 * L * (d : ℝ) / 4)
  have hstep : ∀ k : ℕ,
      cvxLs (1 / (5 * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE (k + 1) + 1 / 2 * NN (k + 1) ≤
        cvxRs (1 / (5 * L * cvxArcsAlpha n (k + 1))) (cvxArcsAlpha n (k + 1)) (1 / 2)
          (cvxArcsT n (k + 1)) * EE k + 1 / 2 * NN k +
          (∑ _t ∈ Finset.Icc 1 (cvxArcsT n (k + 1)), cvxEta n D0 L (k + 1) _t) + B (k + 1) :=
    fun k ↦ by
    have hv := hval (k + 1)
    have h8 := arcs_lemma8_zo_sharp hC hfs le_rfl hfs.strongConvexOn_zero_obj hμ sched k
      (fun s _ ↦ (hval s).2.1.le) (fun s _ ↦ by rw [(hval s).2.2.2.2.1]; norm_num)
      (fun s _ ↦ (hval s).2.2.2.2.2.2.1) (fun s _ t _ ↦ ((hval s).2.2.2.2.2.2.2.2.2.1 t).le)
      (fun s _ ↦ (hval s).2.2.2.2.2.2.2.2.2.2) hv.1 hv.2.1 (by linarith [hv.2.2.1])
      hv.2.2.2.1 (by rw [hv.2.2.2.2.1]; norm_num) (by linarith [hv.2.2.2.2.2.1])
      hv.2.2.2.2.2.2.1 (by rw [zero_mul, add_zero]; exact hv.2.2.2.2.2.2.2.1)
      (fun t _ ↦ hv.2.2.2.2.2.2.2.2.1 t) (fun t _ ↦ by simp [sched]) hx0 hxTil0 hxStar
    have hαk : cvxArcsAlpha n (k + 1) ≠ 0 := (cvxArcsAlpha_pos n (k + 1)).ne'
    have hden4 : 1 + 0 * (1 / (5 * L * cvxArcsAlpha n (k + 1))) -
        L * cvxArcsAlpha n (k + 1) * (1 / (5 * L * cvxArcsAlpha n (k + 1))) = 4 / 5 := by
      field_simp [hL.ne', hαk]; ring
    have hvar_eq : (sched.T (k + 1) : ℝ) * (sched.γ (k + 1) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) /
          (1 + 0 * sched.γ (k + 1) - L * sched.α (k + 1) * sched.γ (k + 1))) =
        (sched.γ (k + 1) / sched.α (k + 1) * (sched.T (k + 1) : ℝ)) *
          (μ ^ 2 * L * (d : ℝ) / 4) := by
      simp only [sched, convexZOSchedule_γ, convexZOSchedule_α, cvxGammaZO_apply, hden4]
      set αk := cvxArcsAlpha n (k + 1)
      have h1 : (1 / (5 * L * αk)) ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 / 5 : ℝ) =
          μ ^ 2 * (d : ℝ) / (20 * αk ^ 2) := by
        rw [div_pow, one_pow]; field_simp [hL.ne', hαk]; ring
      have h2 : (1 / (5 * L * αk)) / αk * (μ ^ 2 * L * (d : ℝ) / 4) =
          μ ^ 2 * (d : ℝ) / (20 * αk ^ 2) := by
        field_simp [hL.ne', hαk]; ring
      rw [h1, mul_right_comm (1 / (5 * L * αk) / αk), h2, mul_comm]
    dsimp only [EE, NN, B] at h8 hvar_eq ⊢
    simp only [sched, convexZOSchedule_γ, convexZOSchedule_α, convexZOSchedule_p,
      convexZOSchedule_T, convexZOSchedule_η, cvxGammaZO_def] at h8 hvar_eq ⊢
    linarith
  have hEE_nn : ∀ s ∈ Finset.Icc 1 S, 0 ≤ EE s := fun s _ ↦
    arcsRun_integral_sub_nonneg hC sched gradComp hx0 hxTil0 hmin (fun u ↦ (hval u).2.1.le)
      (fun u ↦ by rw [(hval u).2.2.2.2.1]; norm_num) (fun u ↦ (hval u).2.2.2.2.2.2.1)
      (fun u t ↦ ((hval u).2.2.2.2.2.2.2.2.2.1 t).le) (fun u ↦ (hval u).2.2.2.2.2.2.2.2.2.2) s
  have hNN_nn : 0 ≤ NN S := by
    dsimp only [NN]; rw [integral_arcsMeasure_eq_avg]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h0 : cvxRs (1 / (5 * L * cvxArcsAlpha n 1)) (cvxArcsAlpha n 1) (1 / 2) (cvxArcsT n 1) *
      EE 0 + 1 / 2 * NN 0 = D0 / (2 * 5 * L) := by
    rw [cvxRs_one_eq 5 n hL.ne' (by norm_num)]
    dsimp only [EE, NN]
    rw [integral_arcsMeasure_zero C D 0 sched gradComp x0 xTil0
        (fun q ↦ finiteSumObj f q.2 - finiteSumObj f xStar),
      integral_arcsMeasure_zero C D 0 sched gradComp x0 xTil0 (fun q ↦ ‖xStar - q.1‖ ^ 2),
      norm_sub_rev xStar x0]
    dsimp only [D0]; rw [cvxZOD0_def]
    field_simp [hL.ne']; ring
  have hbd := cvx_outer_telescope_bound hfs.n_pos hL hD0 (by norm_num : (1 : ℝ) ≤ 5) hS EE NN B
    hstep hEE_nn hNN_nn h0
  have hsum_B : ∑ s ∈ Finset.Icc 1 S, B s =
      (∑ s ∈ Finset.Icc 1 S, sched.γ s * (sched.T s : ℝ)) * (D * μ * L * Real.sqrt d / 2) +
        (∑ s ∈ Finset.Icc 1 S, sched.γ s / sched.α s * (sched.T s : ℝ)) *
          (μ ^ 2 * L * (d : ℝ) / 4) := by simp only [B, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsqrt : Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  constructor
  · intro hS_le
    have hsum_T : ∑ s ∈ Finset.Icc 1 S, (sched.T s : ℝ) ≤ (2 : ℝ) ^ S := by
      have hc : ∑ s ∈ Finset.Icc 1 S, (sched.T s : ℝ) = ∑ s ∈ Finset.Icc 1 S, (2 : ℝ) ^ (s - 1) :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [convexZOSchedule_T, cvxArcsT_of_le ((Finset.mem_Icc.1 hs).2.trans hS_le)]
          push_cast; rfl
      rw [hc, sum_Icc_two_pow_sub_one S]; linarith
    have hsum_γT : ∑ s ∈ Finset.Icc 1 S, sched.γ s * (sched.T s : ℝ) ≤
        (2 : ℝ) ^ (S + 1) / (5 * L) := by
      have hc : ∑ s ∈ Finset.Icc 1 S, sched.γ s * (sched.T s : ℝ) =
          (2 / (5 * L)) * ∑ s ∈ Finset.Icc 1 S, (sched.T s : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [convexZOSchedule_γ, cvxGammaZO_apply,
          cvxArcsAlpha_of_le ((Finset.mem_Icc.1 hs).2.trans hS_le)]
        ring
      rw [hc]; refine (mul_le_mul_of_nonneg_left hsum_T (by positivity)).trans_eq ?_
      rw [pow_succ']; ring
    have hsum_γαT : ∑ s ∈ Finset.Icc 1 S, sched.γ s / sched.α s * (sched.T s : ℝ) ≤
        2 * ((2 : ℝ) ^ (S + 1) / (5 * L)) := by
      have hc : ∑ s ∈ Finset.Icc 1 S, sched.γ s / sched.α s * (sched.T s : ℝ) =
          (4 / (5 * L)) * ∑ s ∈ Finset.Icc 1 S, (sched.T s : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [convexZOSchedule_γ, convexZOSchedule_α, cvxGammaZO_apply,
          cvxArcsAlpha_of_le ((Finset.mem_Icc.1 hs).2.trans hS_le)]
        ring
      rw [hc]; refine (mul_le_mul_of_nonneg_left hsum_T (by positivity)).trans_eq ?_
      rw [pow_succ']; ring
    have hB_le : (5 * L / (2 : ℝ) ^ (S + 1)) * ∑ s ∈ Finset.Icc 1 S, B s ≤
        D * μ * L * Real.sqrt d / 2 + μ ^ 2 * L * (d : ℝ) / 2 := by
      rw [hsum_B]
      have h1 := mul_le_mul_of_nonneg_right hsum_γT
        (by positivity : 0 ≤ D * μ * L * Real.sqrt d / 2)
      have h2 := mul_le_mul_of_nonneg_right hsum_γαT (by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ) / 4)
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq
        (by field_simp [hL.ne']; ring)
    have hsq : D * μ * L * Real.sqrt d / 2 ≤ D * μ * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) :=
      (by linarith [mul_nonneg (by positivity : 0 ≤ D * μ * L) (Real.sqrt_nonneg d)] :
        _ ≤ D * μ * L * Real.sqrt d).trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    linarith [hbd.1 hS_le]
  · intro hS_gt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hfs.n_pos
    set s0 := epochThreshold n; set K : ℝ := (S : ℝ) - (s0 : ℝ) + 4
    have hK5 : 5 ≤ K := by
      have : (s0 : ℝ) + 1 ≤ S := by exact_mod_cast (hS_gt : s0 + 1 ≤ S)
      linarith
    have hsplit : Finset.Icc 1 S = Finset.Icc 1 s0 ∪ Finset.Icc (s0 + 1) S := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 s0) (Finset.Icc (s0 + 1) S) :=
      Finset.disjoint_left.2 fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hpart1 : ∑ s ∈ Finset.Icc 1 s0, sched.γ s / sched.α s * (sched.T s : ℝ) ≤
        8 * (n : ℝ) / (5 * L) := by
      have hc : ∑ s ∈ Finset.Icc 1 s0, sched.γ s / sched.α s * (sched.T s : ℝ) =
          (4 / (5 * L)) * ∑ s ∈ Finset.Icc 1 s0, (2 : ℝ) ^ (s - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs0 := (Finset.mem_Icc.1 hs).2
        rw [convexZOSchedule_γ, convexZOSchedule_α, convexZOSchedule_T, cvxGammaZO_apply,
          cvxArcsAlpha_of_le hs0, cvxArcsT_of_le hs0]
        push_cast; ring
      have h2n : (2 : ℝ) ^ s0 ≤ 2 * (n : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ).2 (two_pow_epochThreshold_le_two_mul hfs.n_pos))
      rw [hc, sum_Icc_two_pow_sub_one s0]
      exact (mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ^ s0 - 1 ≤ 2 * (n : ℝ))
        (by positivity)).trans_eq (by ring)
    have hpart2 : ∑ s ∈ Finset.Icc (s0 + 1) S, sched.γ s / sched.α s * (sched.T s : ℝ) ≤
        (n : ℝ) * K ^ 3 / (20 * L) := by
      have hterm : ∀ s ∈ Finset.Icc (s0 + 1) S,
          sched.γ s / sched.α s * (sched.T s : ℝ) ≤ (n : ℝ) * K ^ 2 / (20 * L) := fun s hs ↦ by
        have hs_gt : s0 < s := by have := (Finset.mem_Icc.1 hs).1; omega
        have hs_le : (s : ℝ) ≤ S := Nat.cast_le.2 (Finset.mem_Icc.1 hs).2
        have hs_R : (s0 : ℝ) + 1 ≤ s := by exact_mod_cast (hs_gt : s0 + 1 ≤ s)
        have hTs : (sched.T s : ℝ) ≤ n := by exact_mod_cast cvxArcsT_le_of_gt hfs.n_pos hs_gt
        have hrew : sched.γ s / sched.α s * (sched.T s : ℝ) =
            ((s : ℝ) - s0 + 4) ^ 2 * (sched.T s : ℝ) / (20 * L) := by
          simp only [sched, convexZOSchedule_γ, convexZOSchedule_α, cvxGammaZO_def,
            cvxArcsAlpha_of_gt hs_gt]
          field_simp [hL.ne', (by linarith : (s : ℝ) - s0 + 4 ≠ 0)]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right ((mul_le_mul (pow_le_pow_left₀ (by linarith)
          (by linarith) 2) hTs (Nat.cast_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
          (by positivity)
      have hcard : ((Finset.Icc (s0 + 1) S).card : ℝ) ≤ K := by
        rw [Nat.card_Icc, show S + 1 - (s0 + 1) = S - s0 by omega, Nat.cast_sub hS_gt.le]
        linarith
      exact (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))
    have hK3 : 32 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
    have hsum_γαT : ∑ s ∈ Finset.Icc 1 S, sched.γ s / sched.α s * (sched.T s : ℝ) ≤
        ((n : ℝ) * K ^ 2 / (80 * L)) * (8 * K) := by
      rw [hsplit, Finset.sum_union hdisj]
      have h12 : 8 * (n : ℝ) / (5 * L) + (n : ℝ) * K ^ 3 / (20 * L) =
          (n : ℝ) * (32 + K ^ 3) / (20 * L) := by field_simp [hL.ne']; ring
      have h3 : (n : ℝ) * (32 + K ^ 3) / (20 * L) ≤ (n : ℝ) * (2 * K ^ 3) / (20 * L) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
          (by positivity)
      linarith [show (n : ℝ) * (2 * K ^ 3) / (20 * L) = ((n : ℝ) * K ^ 2 / (80 * L)) * (8 * K) by
        field_simp [hL.ne']; ring]
    have hsum_γT : ∑ s ∈ Finset.Icc 1 S, sched.γ s * (sched.T s : ℝ) ≤
        ((n : ℝ) * K ^ 2 / (80 * L)) * (4 * K) := by
      have hle : ∑ s ∈ Finset.Icc 1 S, sched.γ s * (sched.T s : ℝ) ≤
          (1 / 2 : ℝ) * ∑ s ∈ Finset.Icc 1 S, sched.γ s / sched.α s * (sched.T s : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        have hαp := (hval s).2.1; have hγnn := (hval s).2.2.2.1.le
        have hmul_eq : sched.α s * (sched.γ s / sched.α s * (sched.T s : ℝ)) =
            sched.γ s * (sched.T s : ℝ) := by rw [← mul_assoc, mul_div_cancel₀ _ hαp.ne']
        calc sched.γ s * (sched.T s : ℝ) = sched.α s * (sched.γ s / sched.α s * (sched.T s : ℝ)) :=
              hmul_eq.symm
          _ ≤ (1 / 2 : ℝ) * (sched.γ s / sched.α s * (sched.T s : ℝ)) :=
              mul_le_mul_of_nonneg_right (hval s).2.2.1 (by positivity)
      linarith
    have hB_le : (80 * L / ((n : ℝ) * K ^ 2)) * ∑ s ∈ Finset.Icc 1 S, B s ≤
        2 * K * D * μ * L * Real.sqrt d + 2 * K * μ ^ 2 * L * (d : ℝ) := by
      rw [hsum_B]
      have h1 := mul_le_mul_of_nonneg_right hsum_γT
        (by positivity : 0 ≤ D * μ * L * Real.sqrt d / 2)
      have h2 := mul_le_mul_of_nonneg_right hsum_γαT (by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ) / 4)
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq
        (by field_simp [hL.ne', hn_pos.ne', (by linarith : K ≠ 0)]; ring)
    have hsq : 2 * K * D * μ * L * Real.sqrt d ≤
        4 * K * D * μ * L * Real.sqrt ((d : ℝ) ^ 2 / 2 + 2 * d) :=
      (by linarith [mul_nonneg (by positivity : 0 ≤ K * D * μ * L) (Real.sqrt_nonneg d)] :
        _ ≤ 4 * K * D * μ * L * Real.sqrt d).trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    have ht := hbd.2 hS_gt
    rw [show (16 : ℝ) * 5 = 80 by norm_num] at ht
    dsimp only [K, s0] at hB_le hsq ⊢; linarith

end Theorem1

end Papers.arxiv_2109_08858
