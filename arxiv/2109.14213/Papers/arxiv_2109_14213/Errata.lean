/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.Basic

/-!
# Source Discrepancy Counterexamples (`arXiv:2109.14213v1`)

Concrete finite-dimensional counterexamples on genuine carriers (`EuclideanSpace ℝ (Fin 1)` and
two-point probability spaces on `Bool`) witnessing intermediate lemma discrepancies in
`arXiv:2109.14213v1`, while all five main convergence theorems of the paper hold unconditionally as
stated under standard Lean axioms (`SEG.lean`, `AMSGradEG.lean`, `AMSGradEGDRD.lean`, `AEG.lean`,
and `AEGDRD.lean`):

1. **Lemma A.2 (``, `main.tex:339-343`) and Lemma B.1
   (``, `main.tex:524-527`)**:
   In `main.tex:366`, `‖ẑ_t - z*‖₂ ≤ 2 D` is used, whereas Assumption 1(4) (`main.tex:99`) bounds
   `‖z_k‖₂ ≤ D` on main iterates `z_k` (`‖ẑ_t - z*‖₂ ≤ 2 D + η G / δ`). At `t = 1` on a fair-coin
   oracle with `V = 0`, the literal `+ 8 η β_{1t} G D` bound fails (`-819 / 20000 < 81 / 20000`).
2. **Lemma A.4 (``, `main.tex:447-450`) and Lemma B.3
   (``, `main.tex:573-576`)**:
   In `main.tex:457`, `‖z_t - z*‖₂ ≤ D` is used instead of `‖z_t - z*‖₂ ≤ ‖z_t‖₂ + ‖z*‖₂ ≤ 2 D`
   under Assumption 1(4) (`‖z_k‖₂ ≤ D`), missing a factor of `4` (`736 / 125 > 5` on a
   deterministic `d = 1, N = 1` run).
3. **Lemma D.1(1) (``, `main.tex:771-775`)**:
   `main.tex:772` writes `‖x - Π_Z(x)‖² + ‖Π_Z(x) - z‖² ≥ ‖x - z‖²` (`≥` instead of `≤`), whereas
   `main.tex:789` uses the valid `≤` direction (`5 < 9` on `Z = (-∞, 0]`).
4. **Lemma D.5 (``, `main.tex:979-981`) and Lemma D.10
   (``, `main.tex:1161-1163`)**:
   In `main.tex:988`, `tr(S_{N-1}) < 2 d δ N^α` omits the `δ I` term in
   `S_{N-1} = δ I + diag(ŝ_{N-1})` (`tr(S_{N-1}) ≤ d δ + 2 d δ N^α ≤ 3 d δ N^α`); on a
   deterministic `d = 1, N = 11, α = 0` run with `V(z) = -(13/20) z`, the telescoping sum exceeds
   `2 d D² δ N^α = 2`.

## Main declarations

- `vec1`: one-dimensional coordinate constructor on `EuclideanSpace ℝ (Fin 1)`.
- `counterexample_lemma_amsgrad_2`: stochastic `d = 1, t = 1` counterexample to the literal
  `+ 8 η β_{1t} G D` bound in Lemma A.2 (``).
- `counterexample_lemma_amsgrad_4`: deterministic `d = 1, N = 1` counterexample to the missing
  factor of `4` in Lemma A.4 (``).
- `counterexample_lemma_proj_ge`: closed half-line counterexample to the `≥` typo in Lemma D.1(1)
  (``).
- `counterexample_lemma_aeg_3`: deterministic `d = 1, N = 11, α = 0` counterexample to the missing
  `d D² δ` term in Lemma D.5 (``).

## Formalization notes

See `Papers/arxiv_2109_14213/README.md` (`## Formalization Notes`) for full mathematical context and
sharp repaired forms.
-/

public section

namespace Papers.arxiv_2109_14213

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

/-- One-dimensional vector constructor in `EuclideanSpace ℝ (Fin 1)` from a real scalar. -/
def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x)

/-- Definitional unfolding of `vec1`. -/
theorem vec1_def (x : ℝ) : vec1 x = WithLp.toLp 2 (fun _ ↦ x) := by
  unfold vec1; rfl

/-- Coordinate evaluation of `vec1`. -/
@[simp, grind =] theorem vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := by
  unfold vec1; rfl

/-- Norm of `vec1 x` equals `|x|`. -/
@[simp, grind =] theorem norm_vec1 (x : ℝ) : ‖vec1 x‖ = |x| := by
  have hsq : ‖vec1 x‖ ^ 2 = x ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    simp
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [norm_nonneg (vec1 x), abs_nonneg x]

/-- Inner product of `vec1 x` and `vec1 y` equals `x * y`. -/
theorem inner_vec1 (x y : ℝ) : ⟪vec1 x, vec1 y⟫_ℝ = x * y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Diagonal weighted squared norm on `vec1 x` with constant weight `w`. -/
theorem diagNormSq_vec1 (w x : ℝ) : diagNormSq (fun _ : Fin 1 ↦ w) (vec1 x) = w * x ^ 2 := by
  simp [diagNormSq_apply]

theorem vec1_add (x y : ℝ) : vec1 x + vec1 y = vec1 (x + y) := by
  ext i; simp

theorem vec1_sub (x y : ℝ) : vec1 x - vec1 y = vec1 (x - y) := by
  ext i; simp

theorem vec1_smul (c x : ℝ) : c • vec1 x = vec1 (c * x) := by
  ext i; simp

/-! ### 1. Counterexample to Lemma A.2 (``, `main.tex:339-343`) -/

/-- Genuine `d = 1, t = 1` AMSGrad-EG counterexample on a two-point fair-coin space (`Bool`)
satisfying all assumptions of Theorem 3.1 (`V = 0`, `L = 1 / 3`, `z* = 0`, `z_0 = m_0 = v_0 = 0`,
`δ = 1`, `η = 1 ≤ δ / (3 * L)`, `G = 1`, `β_{1,1} = 1 / 10`, `β_2 = 0`, `D = 9 / 200`,
unbiased zero-mean `g_0(true) = 1, g_0(false) = -1` and `ĝ_1 = 0`, `‖g‖_∞ ≤ δ`, `‖g‖_2 ≤ G`,
`‖z_0‖ ≤ D`, `‖z_1(ω)‖ ≤ D` for all `ω ∈ Bool`), where the literal `+ 8 η β_{1,1} G D`
inequality of Lemma A.2 fails on `ω = true` (`81 / 20000 > -819 / 20000`). -/
theorem counterexample_lemma_amsgrad_2 :
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 0
    let zStar : EuclideanSpace ℝ (Fin 1) := vec1 0
    let z0 : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 0
    let g0 : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then vec1 1 else vec1 (-1)
    let gHat1 : Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 0
    let L : ℝ := 1 / 3
    let G : ℝ := 1
    let D : ℝ := 9 / 200
    let δ : ℝ := 1
    let η : ℝ := 1
    let β1 : ℝ := 1 / 10
    let β2 : ℝ := 0
    let m1 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (1 - β1) • g0 ω
    let v1 : Bool → Fin 1 → ℝ := fun ω i ↦ (1 - β2) * (g0 ω i) ^ 2
    let H1 : Bool → Fin 1 → ℝ := fun ω i ↦ δ + Real.sqrt (v1 ω i)
    let zHat1 : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ z0 ω + η • diagMul (diagInv (H1 ω)) (m1 ω)
    let mHat1 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ β1 • m1 ω + (1 - β1) • gHat1 ω
    let vHat1 : Bool → Fin 1 → ℝ :=
      fun ω i ↦ max (β2 * v1 ω i + (1 - β2) * (gHat1 ω i) ^ 2) (v1 ω i)
    let Hhat1 : Bool → Fin 1 → ℝ := fun ω i ↦ δ + Real.sqrt (vHat1 ω i)
    let z1 : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ z0 ω + η • diagMul (diagInv (Hhat1 ω)) (mHat1 ω)
    let epsHat1 : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ gHat1 ω - V (zHat1 ω)
    0 < L ∧ 0 < G ∧ 0 < D ∧ 0 < δ ∧ 0 < η ∧ η ≤ δ / (3 * L) ∧
    0 ≤ β1 ∧ β1 < 1 ∧ 0 ≤ β2 ∧ β2 < 1 ∧
    (∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) ∧
    IsStandardMVI V zStar ∧
    (1 / 2 : ℝ) • g0 true + (1 / 2 : ℝ) • g0 false = V (z0 true) ∧
    (∀ ω, gHat1 ω = V (zHat1 ω)) ∧
    ‖zStar‖ ≤ D ∧ (∀ ω, ‖z0 ω‖ ≤ D) ∧ (∀ ω, ‖z1 ω‖ ≤ D) ∧
    (∀ ω, ‖g0 ω‖ ≤ G) ∧ (∀ ω, ‖gHat1 ω‖ ≤ G) ∧
    (∀ ω i, |g0 ω i| ≤ δ) ∧ (∀ ω i, |gHat1 ω i| ≤ δ) ∧
    diagNormSq (Hhat1 true) (z0 true - zStar) -
      diagNormSq (Hhat1 true) (z0 true - zHat1 true) +
      diagNormSq (Hhat1 true) (zHat1 true - z1 true) +
      2 * ⟪η • epsHat1 true, zHat1 true - zStar⟫_ℝ +
      8 * η * β1 * G * D <
        diagNormSq (Hhat1 true) (z1 true - zStar) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [sub_self, norm_zero, one_div, mul_nonneg_iff_of_pos_left (by positivity)]
    exact norm_nonneg _
  · rw [isStandardMVI_iff]
    intro z
    have hv0 : vec1 0 = 0 := by ext i; simp
    rw [hv0, inner_zero_left]
  · ext i; simp
  · intro ω; rfl
  · simp; norm_num
  · intro ω; simp; norm_num
  · intro ω
    cases ω
    · have hceq : vec1 0 + (1 : ℝ) • diagMul (diagInv (fun i : Fin 1 ↦
          (1 : ℝ) + Real.sqrt (max
            ((0 : ℝ) * ((1 - 0) * ((if false then vec1 1 else vec1 (-1)) i) ^ 2) +
              (1 - 0) * (vec1 0 i) ^ 2)
            ((1 - 0) * ((if false then vec1 1 else vec1 (-1)) i) ^ 2))))
          ((1 / 10 : ℝ) • ((1 - 1 / 10 : ℝ) • (if false then vec1 1 else vec1 (-1))) +
            (1 - 1 / 10 : ℝ) • vec1 0) = vec1 (-(9 / 200)) := by
        ext i; simp; norm_num
      rw [hceq, norm_vec1]; norm_num
    · have hceq : vec1 0 + (1 : ℝ) • diagMul (diagInv (fun i : Fin 1 ↦
          (1 : ℝ) + Real.sqrt (max
            ((0 : ℝ) * ((1 - 0) * ((if true then vec1 1 else vec1 (-1)) i) ^ 2) +
              (1 - 0) * (vec1 0 i) ^ 2)
            ((1 - 0) * ((if true then vec1 1 else vec1 (-1)) i) ^ 2))))
          ((1 / 10 : ℝ) • ((1 - 1 / 10 : ℝ) • (if true then vec1 1 else vec1 (-1))) +
            (1 - 1 / 10 : ℝ) • vec1 0) = vec1 (9 / 200) := by
        ext i; simp; norm_num
      rw [hceq, norm_vec1]; norm_num
  · intro ω; cases ω <;> simp
  · intro ω; simp
  · intro ω i; cases ω <;> simp
  · intro ω i; simp
  · have hH1 : (fun i : Fin 1 ↦ (1 : ℝ) + Real.sqrt ((1 - 0) * (vec1 1 i) ^ 2)) =
        fun _ ↦ (2 : ℝ) := by
      ext i; simp; norm_num
    have hHhat1 : (fun i : Fin 1 ↦ (1 : ℝ) + Real.sqrt (max ((0 : ℝ) * ((1 - 0) * (vec1 1 i) ^ 2) +
        (1 - 0) * (vec1 0 i) ^ 2) ((1 - 0) * (vec1 1 i) ^ 2))) = fun _ ↦ (2 : ℝ) := by
      ext i; simp; norm_num
    simp only [↓reduceIte, hH1, hHhat1, sub_self, smul_zero, inner_zero_left]
    simp only [diagNormSq_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMul_apply, diagInv_apply, vec1_apply, Fin.sum_univ_one]
    norm_num

/-! ### 2. Counterexample to Lemma A.4 (``, `main.tex:447-450`) -/

/-- Deterministic `d = 1, N = 1` AMSGrad-EG counterexample (`σ = 0`, globally clamped
`V(z) = max (-2) (min 2 (1 - z))`, `L = 1`, `z* = 1`, `z_0 = -1`, `D = 1`, `G = 2`, `δ = 3`,
`η = 1 = δ / (3 * L)`, `β_{1,1} = 0`, `β_2 = 0`), satisfying all assumptions of Theorem 3.1
globally on `ℝ^1` (`∀ u, ‖V u‖ ≤ G`, `∀ u i, |V u i| ≤ δ`, `‖z*‖ ≤ D`, `‖z_0‖ ≤ D`,
`‖z_1‖ = 17 / 25 ≤ D`), where `‖z_0 - z*‖_{Ĥ_1}² - ‖z_1 - z*‖_{Ĥ_1}² = 736 / 125` strictly
exceeds `d * D ^ 2 * (δ + G) = 5`. -/
theorem counterexample_lemma_amsgrad_4 :
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ vec1 (max (-2) (min 2 (1 - z 0)))
    let zStar : EuclideanSpace ℝ (Fin 1) := vec1 1
    let z0 : EuclideanSpace ℝ (Fin 1) := vec1 (-1)
    let L : ℝ := 1
    let G : ℝ := 2
    let D : ℝ := 1
    let δ : ℝ := 3
    let η : ℝ := 1
    let g0 : EuclideanSpace ℝ (Fin 1) := V z0
    let H1 : Fin 1 → ℝ := fun i ↦ δ + Real.sqrt ((g0 i) ^ 2)
    let zHat1 : EuclideanSpace ℝ (Fin 1) := z0 + η • diagMul (diagInv H1) g0
    let gHat1 : EuclideanSpace ℝ (Fin 1) := V zHat1
    let vHat1 : Fin 1 → ℝ := fun i ↦ max ((gHat1 i) ^ 2) ((g0 i) ^ 2)
    let Hhat1 : Fin 1 → ℝ := fun i ↦ δ + Real.sqrt (vHat1 i)
    let z1 : EuclideanSpace ℝ (Fin 1) := z0 + η • diagMul (diagInv Hhat1) gHat1
    0 < L ∧ 0 < G ∧ 0 < D ∧ 0 < δ ∧ 0 < η ∧ η ≤ δ / (3 * L) ∧
    (∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) ∧
    IsStandardMVI V zStar ∧
    (∀ u, ‖V u‖ ≤ G) ∧ (∀ u i, |V u i| ≤ δ) ∧
    ‖zStar‖ ≤ D ∧ ‖z0‖ ≤ D ∧ ‖z1‖ ≤ D ∧
    ‖g0‖ ≤ G ∧ ‖gHat1‖ ≤ G ∧
    (∀ i, |g0 i| ≤ δ) ∧ (∀ i, |gHat1 i| ≤ δ) ∧
    (1 : ℝ) * D ^ 2 * (δ + G) <
      diagNormSq Hhat1 (z0 - zStar) - diagNormSq Hhat1 (z1 - zStar) := by
  dsimp only
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [(show (4 : ℝ) = 2 ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
  have hVz0 : vec1 (max (-2) (min 2 (1 - vec1 (-1) 0))) = vec1 2 := by
    ext i; simp; norm_num
  have hH1 : (fun i : Fin 1 ↦ (3 : ℝ) +
      Real.sqrt ((vec1 (max (-2) (min 2 (1 - vec1 (-1) 0))) i) ^ 2)) = fun _ ↦ (5 : ℝ) := by
    ext i; rw [hVz0]; simp; norm_num
  have hzHat1 : vec1 (-1) + (1 : ℝ) • diagMul (diagInv (fun _ ↦ (5 : ℝ)))
      (vec1 (max (-2) (min 2 (1 - vec1 (-1) 0)))) = vec1 (-3 / 5) := by
    rw [hVz0]; ext i; simp; norm_num
  have hVzHat1 : vec1 (max (-2) (min 2 (1 - vec1 (-3 / 5) 0))) = vec1 (8 / 5) := by
    ext i; simp; norm_num
  have hHhat1 : (fun i : Fin 1 ↦ (3 : ℝ) + Real.sqrt
      (max ((vec1 (max (-2) (min 2 (1 - vec1 (-3 / 5) 0))) i) ^ 2)
        ((vec1 (max (-2) (min 2 (1 - vec1 (-1) 0))) i) ^ 2))) =
      fun _ ↦ (5 : ℝ) := by
    ext i
    rw [hVzHat1, hVz0]
    simp only [vec1_apply]
    rw [(show max ((8 / 5 : ℝ) ^ 2) ((2 : ℝ) ^ 2) = 4 by norm_num), hsqrt4]
    norm_num
  have hz1 : vec1 (-1) + (1 : ℝ) • diagMul (diagInv (fun _ ↦ (5 : ℝ)))
      (vec1 (max (-2) (min 2 (1 - vec1 (-3 / 5) 0)))) = vec1 (-17 / 25) := by
    rw [hVzHat1]; ext i; simp; norm_num
  simp only [hH1, hzHat1, hHhat1, hz1]
  simp only [hVz0, hVzHat1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hdiff : vec1 (max (-2) (min 2 (1 - u 0))) - vec1 (max (-2) (min 2 (1 - v 0))) =
        vec1 (max (-2) (min 2 (1 - u 0)) - max (-2) (min 2 (1 - v 0))) := by
      ext i; simp
    have huv : ‖u - v‖ = |u 0 - v 0| := by
      have heq : u - v = vec1 (u 0 - v 0) := by
        ext i; rw [Fin.eq_zero i]; simp
      rw [heq, norm_vec1]
    rw [hdiff, norm_vec1, huv, one_mul]
    rw [abs_le]
    have hle1 : max (-2 : ℝ) (min 2 (1 - u 0)) - max (-2 : ℝ) (min 2 (1 - v 0)) ≤
        |u 0 - v 0| := by
      have h1 : min (2 : ℝ) (1 - u 0) ≤ min (2 : ℝ) (1 - v 0) + |u 0 - v 0| := by
        rcases le_total (1 - v 0) 2 with hv | hv
        · rw [min_eq_right hv]
          exact (min_le_right _ _).trans (by linarith [neg_le_abs (u 0 - v 0)])
        · rw [min_eq_left hv]
          exact (min_le_left _ _).trans (by linarith [abs_nonneg (u 0 - v 0)])
      rcases le_total (-2 : ℝ) (min 2 (1 - u 0)) with hu | hu
      · rw [max_eq_right hu]
        have h2 : min (2 : ℝ) (1 - v 0) ≤ max (-2 : ℝ) (min 2 (1 - v 0)) := le_max_right _ _
        linarith
      · rw [max_eq_left hu]
        have h2 : (-2 : ℝ) ≤ max (-2 : ℝ) (min 2 (1 - v 0)) := le_max_left _ _
        linarith [abs_nonneg (u 0 - v 0)]
    have hle2 : max (-2 : ℝ) (min 2 (1 - v 0)) - max (-2 : ℝ) (min 2 (1 - u 0)) ≤
        |u 0 - v 0| := by
      have h1 : min (2 : ℝ) (1 - v 0) ≤ min (2 : ℝ) (1 - u 0) + |u 0 - v 0| := by
        rcases le_total (1 - u 0) 2 with hu | hu
        · rw [min_eq_right hu]
          exact (min_le_right _ _).trans (by linarith [le_abs_self (u 0 - v 0)])
        · rw [min_eq_left hu]
          exact (min_le_left _ _).trans (by linarith [abs_nonneg (u 0 - v 0)])
      rcases le_total (-2 : ℝ) (min 2 (1 - v 0)) with hv | hv
      · rw [max_eq_right hv]
        have h2 : min (2 : ℝ) (1 - u 0) ≤ max (-2 : ℝ) (min 2 (1 - u 0)) := le_max_right _ _
        linarith
      · rw [max_eq_left hv]
        have h2 : (-2 : ℝ) ≤ max (-2 : ℝ) (min 2 (1 - u 0)) := le_max_left _ _
        linarith [abs_nonneg (u 0 - v 0)]
    exact ⟨by linarith, hle1⟩
  · rw [isStandardMVI_iff]
    intro z
    have hz : z - vec1 1 = vec1 (z 0 - 1) := by
      ext i; rw [Fin.eq_zero i]; simp
    rw [hz, inner_vec1]
    rcases le_total (z 0) 1 with hle | hge
    · have hc : 0 ≤ max (-2 : ℝ) (min 2 (1 - z 0)) :=
        le_max_of_le_right (le_min (by norm_num) (by linarith))
      nlinarith
    · have hc : max (-2 : ℝ) (min 2 (1 - z 0)) ≤ 0 :=
        max_le (by norm_num) (min_le_of_right_le (by linarith))
      nlinarith
  · intro u
    rw [norm_vec1, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro u i
    simp only [vec1_apply, abs_le]
    exact ⟨by linarith [le_max_left (-2 : ℝ) (min 2 (1 - u 0))],
      by linarith [max_le (by norm_num : (-2 : ℝ) ≤ 2) (min_le_left (2 : ℝ) (1 - u 0))]⟩
  · simp
  · simp
  · simp; norm_num
  · simp
  · simp; norm_num
  · intro i; simp; norm_num
  · intro i; simp; norm_num
  · simp [diagNormSq_apply]; norm_num

/-! ### 3. Counterexample to Lemma D.1(1) (``, `main.tex:771-775`) -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with closed convex nonempty set
`Z = {u | u 0 ≤ 0}`: for `x = vec1 2` and `z = vec1 (-1) ∈ Z`, `Π_Z(x) = vec1 0` and
`‖x - Π_Z(x)‖ ^ 2 + ‖Π_Z(x) - z‖ ^ 2 = 5 < 9 = ‖x - z‖ ^ 2`, refuting the `≥` typo in
`main.tex:772`. -/
theorem counterexample_lemma_proj_ge :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 1))) (hne : Z.Nonempty) (hcomp : IsComplete Z)
      (hconv : Convex ℝ Z) (x z : EuclideanSpace ℝ (Fin 1)),
      z ∈ Z ∧
      ‖x - GameTheory.hilbertProjection Z hne hcomp hconv x‖ ^ 2 +
        ‖GameTheory.hilbertProjection Z hne hcomp hconv x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by
  let Z : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ≤ 0}
  have hne : Z.Nonempty := ⟨vec1 0, by simp [Z]⟩
  have hclosed : IsClosed Z := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
      PiLp.continuous_apply 2 _ 0
    exact isClosed_le hcont continuous_const
  have hcomp : IsComplete Z := hclosed.isComplete
  have hconv : Convex ℝ Z := by
    intro u hu v hv a b ha hb _
    change (a • u + b • v) 0 ≤ 0
    have hu' : u 0 ≤ 0 := hu
    have hv' : v 0 ≤ 0 := hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  refine ⟨Z, hne, hcomp, hconv, vec1 2, vec1 (-1), by simp [Z], ?_⟩
  have hproj : GameTheory.hilbertProjection Z hne hcomp hconv (vec1 2) = vec1 0 := by
    symm
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨by simp [Z], fun w hw ↦ ?_⟩
    have hw_eq : w - vec1 0 = vec1 (w 0) := by
      ext i; rw [Fin.eq_zero i]; simp
    have hx_eq : vec1 2 - vec1 0 = vec1 2 := by
      ext i; simp
    rw [hx_eq, hw_eq, inner_vec1]
    have hw0 : w 0 ≤ 0 := hw
    linarith
  rw [hproj, vec1_sub, vec1_sub, vec1_sub, norm_vec1, norm_vec1, norm_vec1]
  norm_num

/-! ### 4. Counterexample to Lemma D.5 (``, `main.tex:979-981`) -/

/-- Deterministic one-dimensional AEG state update `(z, q) ↦ (zNext, q2)` tracking the scalar
iterate `z` and cumulative squared gradient sum `q`. -/
noncomputable def aegDetStep (L δ η : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let z := state.1
  let q := state.2
  let g := -L * z
  let q1 := q + g ^ 2
  let H := δ + Real.sqrt q1
  let zHat := z + η * g / H
  let gHat := -L * zHat
  let q2 := q1 + gHat ^ 2
  let S := δ + Real.sqrt q2
  let zNext := z + η * gHat / S
  (zNext, q2)

/-- Rational interval-enclosure step lemma for `aegDetStep (13 / 20) 1 (5 / 13)`. -/
lemma aegDetStep_bounds {z q zLo zHi qLo qHi spLo spHi zhLo zhHi q2Lo q2Hi sPLo sPHi
    znLo znHi : ℝ}
    (hz : zLo ≤ z ∧ z ≤ zHi) (hq : qLo ≤ q ∧ q ≤ qHi) (hzLo : 0 ≤ zLo)
    (hspLo_nn : 0 ≤ spLo) (hspHi_nn : 0 ≤ spHi)
    (hspLo : spLo ^ 2 ≤ qLo + (13 / 20 : ℝ) ^ 2 * zLo ^ 2)
    (hspHi : qHi + (13 / 20 : ℝ) ^ 2 * zHi ^ 2 ≤ spHi ^ 2)
    (hzhLo_nn : 0 ≤ zhLo)
    (hzhLo : zhLo ≤ zLo * (1 - (1 / 4 : ℝ) / (1 + spLo)))
    (hzhHi : zHi * (1 - (1 / 4 : ℝ) / (1 + spHi)) ≤ zhHi)
    (hq2Lo : q2Lo ≤ qLo + (13 / 20 : ℝ) ^ 2 * zLo ^ 2 + (13 / 20 : ℝ) ^ 2 * zhLo ^ 2)
    (hq2Hi : qHi + (13 / 20 : ℝ) ^ 2 * zHi ^ 2 + (13 / 20 : ℝ) ^ 2 * zhHi ^ 2 ≤ q2Hi)
    (hsPLo_nn : 0 ≤ sPLo) (hsPHi_nn : 0 ≤ sPHi)
    (hsPLo : sPLo ^ 2 ≤ q2Lo) (hsPHi : q2Hi ≤ sPHi ^ 2)
    (hznLo : znLo ≤ zLo - zhHi / (4 * (1 + sPLo)))
    (hznHi : zHi - zhLo / (4 * (1 + sPHi)) ≤ znHi) :
    (znLo ≤ (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).1 ∧
      (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).1 ≤ znHi) ∧
    (q2Lo ≤ (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).2 ∧
      (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).2 ≤ q2Hi) ∧
    Real.sqrt (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).2 ≤ sPHi ∧
    (zhLo / 4) * (zLo + znLo) ≤
      (1 + Real.sqrt (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).2) *
        (z ^ 2 - (aegDetStep (13 / 20) 1 (5 / 13) (z, q)).1 ^ 2) := by
  dsimp only [aegDetStep]
  have hz_nn : 0 ≤ z := hzLo.trans hz.1
  set q1 := q + (-((13 / 20 : ℝ)) * z) ^ 2
  have hq1_lo : qLo + (13 / 20 : ℝ) ^ 2 * zLo ^ 2 ≤ q1 := by
    have hsq : zLo ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith [hzLo, hz.1]) hz.1
    have hmul : (13 / 20 : ℝ) ^ 2 * zLo ^ 2 ≤ (-((13 / 20 : ℝ)) * z) ^ 2 := by
      calc
        (13 / 20 : ℝ) ^ 2 * zLo ^ 2 ≤ (13 / 20 : ℝ) ^ 2 * z ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (-((13 / 20 : ℝ)) * z) ^ 2 := by ring
    exact add_le_add hq.1 hmul
  have hq1_hi : q1 ≤ qHi + (13 / 20 : ℝ) ^ 2 * zHi ^ 2 := by
    have hsq : z ^ 2 ≤ zHi ^ 2 := sq_le_sq' (by linarith [hz_nn, hz.2]) hz.2
    have hmul : (-((13 / 20 : ℝ)) * z) ^ 2 ≤ (13 / 20 : ℝ) ^ 2 * zHi ^ 2 := by
      calc
        (-((13 / 20 : ℝ)) * z) ^ 2 = (13 / 20 : ℝ) ^ 2 * z ^ 2 := by ring
        _ ≤ (13 / 20 : ℝ) ^ 2 * zHi ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact add_le_add hq.2 hmul
  have hsp_lo : spLo ≤ Real.sqrt q1 := Real.le_sqrt_of_sq_le (hspLo.trans hq1_lo)
  have hsp_hi : Real.sqrt q1 ≤ spHi :=
    (Real.sqrt_le_iff).mpr ⟨hspHi_nn, hq1_hi.trans hspHi⟩
  set H := 1 + Real.sqrt q1
  have hH_lo : 1 + spLo ≤ H := add_le_add_right hsp_lo 1
  have hH_hi : H ≤ 1 + spHi := add_le_add_right hsp_hi 1
  have hH1 : 1 ≤ H := le_add_of_nonneg_right (Real.sqrt_nonneg q1)
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  set zHat := z + (5 / 13 : ℝ) * (-((13 / 20 : ℝ)) * z) / H
  have hzHat_eq : zHat = z * (1 - (1 / 4 : ℝ) / H) := by
    have hne : H ≠ 0 := hH_pos.ne'
    change z + (5 / 13 : ℝ) * (-((13 / 20 : ℝ)) * z) / H = z * (1 - (1 / 4 : ℝ) / H)
    field_simp [hne]; ring
  have h1_sub_H : 0 ≤ 1 - (1 / 4 : ℝ) / H := by
    have hle1 : (1 / 4 : ℝ) / H ≤ 1 :=
      (div_le_one hH_pos).mpr (le_trans (by norm_num) hH1)
    exact sub_nonneg.mpr hle1
  have h1_spLo_pos : 0 < 1 + spLo := by linarith [hspLo_nn]
  have h1_sub_nn : 0 ≤ 1 - (1 / 4 : ℝ) / (1 + spLo) := by
    have hle1 : (1 / 4 : ℝ) / (1 + spLo) ≤ 1 :=
      (div_le_one h1_spLo_pos).mpr (by linarith [hspLo_nn])
    exact sub_nonneg.mpr hle1
  have hzHat_lo : zhLo ≤ zHat := by
    rw [hzHat_eq]
    have hdiv_le : (1 / 4 : ℝ) / H ≤ (1 / 4 : ℝ) / (1 + spLo) :=
      div_le_div_of_nonneg_left (by norm_num) h1_spLo_pos hH_lo
    exact hzhLo.trans (mul_le_mul hz.1 (sub_le_sub_left hdiv_le 1) h1_sub_nn hz_nn)
  have hzHat_hi : zHat ≤ zhHi := by
    rw [hzHat_eq]
    have hdiv_ge : (1 / 4 : ℝ) / (1 + spHi) ≤ (1 / 4 : ℝ) / H :=
      div_le_div_of_nonneg_left (by norm_num) hH_pos hH_hi
    exact (mul_le_mul hz.2 (sub_le_sub_left hdiv_ge 1) h1_sub_H (hz_nn.trans hz.2)).trans hzhHi
  have hzHat_nn : 0 ≤ zHat := hzhLo_nn.trans hzHat_lo
  set q2 := q1 + (-((13 / 20 : ℝ)) * zHat) ^ 2
  have hq2_lo : q2Lo ≤ q2 := by
    have hsq : zhLo ^ 2 ≤ zHat ^ 2 := sq_le_sq' (by linarith [hzhLo_nn, hzHat_lo]) hzHat_lo
    have hmul : (13 / 20 : ℝ) ^ 2 * zhLo ^ 2 ≤ (-((13 / 20 : ℝ)) * zHat) ^ 2 := by
      calc
        (13 / 20 : ℝ) ^ 2 * zhLo ^ 2 ≤ (13 / 20 : ℝ) ^ 2 * zHat ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (-((13 / 20 : ℝ)) * zHat) ^ 2 := by ring
    exact hq2Lo.trans (add_le_add hq1_lo hmul)
  have hq2_hi : q2 ≤ q2Hi := by
    have hsq : zHat ^ 2 ≤ zhHi ^ 2 := sq_le_sq' (by linarith [hzHat_nn, hzHat_hi]) hzHat_hi
    have hmul : (-((13 / 20 : ℝ)) * zHat) ^ 2 ≤ (13 / 20 : ℝ) ^ 2 * zhHi ^ 2 := by
      calc
        (-((13 / 20 : ℝ)) * zHat) ^ 2 = (13 / 20 : ℝ) ^ 2 * zHat ^ 2 := by ring
        _ ≤ (13 / 20 : ℝ) ^ 2 * zhHi ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact (add_le_add hq1_hi hmul).trans hq2Hi
  have hsP_lo : sPLo ≤ Real.sqrt q2 := Real.le_sqrt_of_sq_le (hsPLo.trans hq2_lo)
  have hsP_hi : Real.sqrt q2 ≤ sPHi :=
    (Real.sqrt_le_iff).mpr ⟨hsPHi_nn, hq2_hi.trans hsPHi⟩
  set S := 1 + Real.sqrt q2
  have hS_lo : 1 + sPLo ≤ S := add_le_add_right hsP_lo 1
  have hS_hi : S ≤ 1 + sPHi := add_le_add_right hsP_hi 1
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Real.sqrt_nonneg q2)
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  set zNext := z + (5 / 13 : ℝ) * (-((13 / 20 : ℝ)) * zHat) / S
  have hzNext_eq : zNext = z - zHat / (4 * S) := by
    have hne : S ≠ 0 := hS_pos.ne'
    change z + (5 / 13 : ℝ) * (-((13 / 20 : ℝ)) * zHat) / S = z - zHat / (4 * S)
    field_simp [hne]; ring
  have h4S_pos : 0 < 4 * S := mul_pos (by norm_num) hS_pos
  have h4sPLo_pos : 0 < 4 * (1 + sPLo) := by linarith [hsPLo_nn]
  have h4sPHi_pos : 0 < 4 * (1 + sPHi) := by linarith [hsPHi_nn]
  have hzNext_lo : znLo ≤ zNext := by
    rw [hzNext_eq]
    have h1 : zHat / (4 * S) ≤ zhHi / (4 * S) :=
      div_le_div_of_nonneg_right hzHat_hi h4S_pos.le
    have h2 : zhHi / (4 * S) ≤ zhHi / (4 * (1 + sPLo)) :=
      div_le_div_of_nonneg_left (hzHat_nn.trans hzHat_hi) h4sPLo_pos
        (mul_le_mul_of_nonneg_left hS_lo (by norm_num))
    exact hznLo.trans (sub_le_sub hz.1 (h1.trans h2))
  have hzNext_hi : zNext ≤ znHi := by
    rw [hzNext_eq]
    have h1 : zhLo / (4 * (1 + sPHi)) ≤ zHat / (4 * (1 + sPHi)) :=
      div_le_div_of_nonneg_right hzHat_lo h4sPHi_pos.le
    have h2 : zHat / (4 * (1 + sPHi)) ≤ zHat / (4 * S) :=
      div_le_div_of_nonneg_left hzHat_nn h4S_pos
        (mul_le_mul_of_nonneg_left hS_hi (by norm_num))
    exact (sub_le_sub hz.2 (h1.trans h2)).trans hznHi
  have hterm : (zhLo / 4) * (zLo + znLo) ≤ S * (z ^ 2 - zNext ^ 2) := by
    have hid : S * (z ^ 2 - zNext ^ 2) = (zHat / 4) * (z + zNext) := by
      have hdiff : S * (z - zNext) = zHat / 4 := by
        rw [hzNext_eq]; field_simp [hS_pos.ne']; ring
      calc
        S * (z ^ 2 - zNext ^ 2) = (S * (z - zNext)) * (z + zNext) := by ring
        _ = (zHat / 4) * (z + zNext) := by rw [hdiff]
    rw [hid]
    by_cases hsum_nn : 0 ≤ zLo + znLo
    · exact mul_le_mul (div_le_div_of_nonneg_right hzHat_lo (by norm_num))
        (add_le_add hz.1 hzNext_lo) hsum_nn (div_nonneg hzHat_nn (by norm_num))
    · have hzn_nn : 0 ≤ zNext := by
        have hzh_le_z : zHat ≤ z := by
          rw [hzHat_eq]
          exact mul_le_of_le_one_right hz_nn (sub_le_self 1 (by positivity))
        have h4S : (1 : ℝ) ≤ 4 * S := by linarith [hS1]
        have hstep_le : zHat / (4 * S) ≤ z :=
          (div_le_div_of_nonneg_left hzHat_nn zero_lt_one h4S).trans
            ((div_one zHat).le.trans hzh_le_z)
        rw [hzNext_eq]; exact sub_nonneg.mpr hstep_le
      have h1 : (zhLo / 4) * (zLo + znLo) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hzhLo_nn (by norm_num)) (le_of_not_ge hsum_nn)
      have h2 : 0 ≤ (zHat / 4) * (z + zNext) :=
        mul_nonneg (div_nonneg hzHat_nn (by norm_num)) (add_nonneg hz_nn hzn_nn)
      exact h1.trans h2
  exact ⟨⟨hzNext_lo, hzNext_hi⟩, ⟨hq2_lo, hq2_hi⟩, hsP_hi, hterm⟩

/-- Helper executing the 11-step rational enclosure on an abstract recurrence `seq` satisfying
`seq 0 = (1, 0)` and `seq (k + 1) = aegDetStep (13 / 20) 1 (5 / 13) (seq k)`. -/
lemma aegDetStep_seq11_enclosure (seq : ℕ → ℝ × ℝ)
    (h0_eq : seq 0 = (1, 0))
    (hsucc : ∀ k, seq (k + 1) = aegDetStep (13 / 20) 1 (5 / 13) (seq k)) :
    (∀ k ≤ 11, 0 ≤ (seq k).1 ∧ (seq k).1 ≤ 1) ∧
    (∀ k < 11, Real.sqrt (seq (k + 1)).2 ≤ 2) ∧
    2 < ∑ k ∈ Finset.range 11,
      (1 + Real.sqrt (seq (k + 1)).2) * ((seq k).1 ^ 2 - (seq (k + 1)).1 ^ 2) := by
  have h0 : (1 : ℝ) ≤ (seq 0).1 ∧ (seq 0).1 ≤ 1 ∧ (0 : ℝ) ≤ (seq 0).2 ∧ (seq 0).2 ≤ 0 := by
    rw [h0_eq]; norm_num
  have hs0 := aegDetStep_bounds (z := (seq 0).1) (q := (seq 0).2)
    ⟨h0.1, h0.2.1⟩ ⟨h0.2.2.1, h0.2.2.2⟩
    (zLo := 1) (zHi := 1) (qLo := 0) (qHi := 0)
    (spLo := 13 / 20) (spHi := 13 / 20) (zhLo := 106 / 125) (zhHi := 1697 / 2000)
    (q2Lo := 363 / 500) (q2Hi := 727 / 1000) (sPLo := 213 / 250) (sPHi := 853 / 1000)
    (znLo := 177 / 200) (znHi := 443 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 0] at hs0
  have hs1 := aegDetStep_bounds (z := (seq 1).1) (q := (seq 1).2) hs0.1 hs0.2.1
    (spLo := 411 / 400) (spHi := 2059 / 2000) (zhLo := 1551 / 2000) (zhHi := 777 / 1000)
    (q2Lo := 2621 / 2000) (q2Hi := 2629 / 2000) (sPLo := 2289 / 2000) (sPHi := 1147 / 1000)
    (znLo := 397 / 500) (znHi := 199 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 1] at hs1
  have hs2 := aegDetStep_bounds (z := (seq 2).1) (q := (seq 2).2) hs1.1 hs1.2.1
    (spLo := 2511 / 2000) (spHi := 629 / 500) (zhLo := 1411 / 2000) (zhHi := 177 / 250)
    (q2Lo := 3573 / 2000) (q2Hi := 3589 / 2000) (sPLo := 2673 / 2000) (sPHi := 67 / 50)
    (znLo := 359 / 500) (znHi := 721 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 2] at hs2
  have hs3 := aegDetStep_bounds (z := (seq 3).1) (q := (seq 3).2) hs2.1 hs2.2.1
    (spLo := 2831 / 2000) (spHi := 2839 / 2000) (zhLo := 1287 / 2000) (zhHi := 647 / 1000)
    (q2Lo := 4357 / 2000) (q2Hi := 4383 / 2000) (sPLo := 2951 / 2000) (sPHi := 2961 / 2000)
    (znLo := 261 / 400) (znHi := 1313 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 3] at hs3
  have hs4 := aegDetStep_bounds (z := (seq 4).1) (q := (seq 4).2) hs3.1 hs3.2.1
    (spLo := 3071 / 2000) (spHi := 1541 / 1000) (zhLo := 147 / 250) (zhHi := 74 / 125)
    (q2Lo := 313 / 125) (q2Hi := 1009 / 400) (sPLo := 791 / 500) (sPHi := 3177 / 2000)
    (znLo := 119 / 200) (znHi := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 4] at hs4
  have hs5 := aegDetStep_bounds (z := (seq 5).1) (q := (seq 5).2) hs4.1 hs4.2.1
    (spLo := 3257 / 2000) (spHi := 409 / 250) (zhLo := 269 / 500) (zhHi := 1087 / 2000)
    (q2Lo := 5551 / 2000) (q2Hi := 14 / 5) (sPLo := 3331 / 2000) (sPHi := 3347 / 2000)
    (znLo := 68 / 125) (znHi := 11 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 5] at hs5
  have hs6 := aegDetStep_bounds (z := (seq 6).1) (q := (seq 6).2) hs5.1 hs5.2.1
    (spLo := 1703 / 1000) (spHi := 3423 / 2000) (zhLo := 987 / 2000) (zhHi := 999 / 2000)
    (q2Lo := 3003 / 1000) (q2Hi := 6067 / 2000) (sPLo := 693 / 400) (sPHi := 871 / 500)
    (znLo := 249 / 500) (znHi := 1011 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 6] at hs6
  have hs7 := aegDetStep_bounds (z := (seq 7).1) (q := (seq 7).2) hs6.1 hs6.2.1
    (spLo := 141 / 80) (spHi := 709 / 400) (zhLo := 181 / 400) (zhHi := 23 / 50)
    (q2Lo := 1597 / 500) (q2Hi := 3231 / 1000) (sPLo := 1787 / 1000) (sPHi := 719 / 400)
    (znLo := 913 / 2000) (znHi := 931 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 7] at hs7
  have hs8 := aegDetStep_bounds (z := (seq 8).1) (q := (seq 8).2) hs7.1 hs7.2.1
    (spLo := 3623 / 2000) (spHi := 1823 / 1000) (zhLo := 831 / 2000) (zhHi := 849 / 2000)
    (q2Lo := 6709 / 2000) (q2Hi := 6799 / 2000) (sPLo := 3663 / 2000) (sPHi := 461 / 250)
    (znLo := 419 / 1000) (znHi := 429 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 8] at hs8
  have hs9 := aegDetStep_bounds (z := (seq 9).1) (q := (seq 9).2) hs8.1 hs8.2.1
    (spLo := 3703 / 2000) (spHi := 373 / 200) (zhLo := 191 / 500) (zhHi := 49 / 125)
    (q2Lo := 349 / 100) (q2Hi := 1417 / 400) (sPLo := 467 / 250) (sPHi := 753 / 400)
    (znLo := 769 / 2000) (znHi := 99 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 9] at hs9
  have hs10 := aegDetStep_bounds (z := (seq 10).1) (q := (seq 10).2) hs9.1 hs9.2.1
    (spLo := 3769 / 2000) (spHi := 19 / 10) (zhLo := 351 / 1000) (zhHi := 181 / 500)
    (q2Lo := 901 / 250) (q2Hi := 7329 / 2000) (sPLo := 949 / 500) (sPHi := 3829 / 2000)
    (znLo := 353 / 1000) (znHi := 183 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hsucc 10] at hs10
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_trans (by norm_num) h0.1, h0.2.1⟩
    · exact ⟨le_trans (by norm_num) hs0.1.1, hs0.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs1.1.1, hs1.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs2.1.1, hs2.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs3.1.1, hs3.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs4.1.1, hs4.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs5.1.1, hs5.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs6.1.1, hs6.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs7.1.1, hs7.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs8.1.1, hs8.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs9.1.1, hs9.1.2.trans (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) hs10.1.1, hs10.1.2.trans (by norm_num)⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0.2.2.1.trans (by norm_num)
    · exact hs1.2.2.1.trans (by norm_num)
    · exact hs2.2.2.1.trans (by norm_num)
    · exact hs3.2.2.1.trans (by norm_num)
    · exact hs4.2.2.1.trans (by norm_num)
    · exact hs5.2.2.1.trans (by norm_num)
    · exact hs6.2.2.1.trans (by norm_num)
    · exact hs7.2.2.1.trans (by norm_num)
    · exact hs8.2.2.1.trans (by norm_num)
    · exact hs9.2.2.1.trans (by norm_num)
    · exact hs10.2.2.1.trans (by norm_num)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have hsum_le :
        (0 : ℝ) +
          (106 / 125 / 4) * (1 + 177 / 200) +
          (1551 / 2000 / 4) * (177 / 200 + 397 / 500) +
          (1411 / 2000 / 4) * (397 / 500 + 359 / 500) +
          (1287 / 2000 / 4) * (359 / 500 + 261 / 400) +
          (147 / 250 / 4) * (261 / 400 + 119 / 200) +
          (269 / 500 / 4) * (119 / 200 + 68 / 125) +
          (987 / 2000 / 4) * (68 / 125 + 249 / 500) +
          (181 / 400 / 4) * (249 / 500 + 913 / 2000) +
          (831 / 2000 / 4) * (913 / 2000 + 419 / 1000) +
          (191 / 500 / 4) * (419 / 1000 + 769 / 2000) +
          (351 / 1000 / 4) * (769 / 2000 + 353 / 1000) ≤
        (((((((((((0 +
          (1 + Real.sqrt (seq (0 + 1)).2) * ((seq 0).1 ^ 2 - (seq (0 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (1 + 1)).2) * ((seq 1).1 ^ 2 - (seq (1 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (2 + 1)).2) * ((seq 2).1 ^ 2 - (seq (2 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (3 + 1)).2) * ((seq 3).1 ^ 2 - (seq (3 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (4 + 1)).2) * ((seq 4).1 ^ 2 - (seq (4 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (5 + 1)).2) * ((seq 5).1 ^ 2 - (seq (5 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (6 + 1)).2) * ((seq 6).1 ^ 2 - (seq (6 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (7 + 1)).2) * ((seq 7).1 ^ 2 - (seq (7 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (8 + 1)).2) * ((seq 8).1 ^ 2 - (seq (8 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (9 + 1)).2) * ((seq 9).1 ^ 2 - (seq (9 + 1)).1 ^ 2)) +
          (1 + Real.sqrt (seq (10 + 1)).2) * ((seq 10).1 ^ 2 - (seq (10 + 1)).1 ^ 2)) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hs0.2.2.2) hs1.2.2.2) hs2.2.2.2)
          hs3.2.2.2) hs4.2.2.2) hs5.2.2.2) hs6.2.2.2) hs7.2.2.2) hs8.2.2.2) hs9.2.2.2) hs10.2.2.2
    exact lt_of_lt_of_le (by norm_num) hsum_le

/-- Deterministic `d = 1, N = 11, α = 0` Adaptive Extra-Gradient (AEG) counterexample (`σ = 0`,
globally clamped `V(z) = max (-1) (min 1 (-(13 / 20) * z))`, `L = 13 / 20`, `z* = 0`, `z_0 = 1`,
`D = 1`, `δ = 1`, `η = 5 / 13 = δ / (4 * L)`, `G = 2`), satisfying all assumptions of Theorem D.2
(``, including global `∀ u, ‖V u‖ ≤ G`, `∀ u i, |V u i| ≤ δ`, exact trajectory
agreement `V (z k) = -L • z k` and `V (zHat k) = -L • zHat k`, `‖z_k - z*‖ ≤ D`, and
`ŝ_{k, 0} ≤ 2 * δ * (k + 1) ^ 0 = 2` for all `0 ≤ k < 11`), where
`∑_{k=0}^{10} (‖z_k - z*‖_{S_k}² - ‖z_{k+1} - z*‖_{S_k}²) > 2 = 2 * d * D ^ 2 * δ * N ^ α`,
refuting the literal constant `2` in Lemma D.5 (``, `main.tex:979-981`). -/
theorem counterexample_lemma_aeg_3 :
    let L : ℝ := 13 / 20
    let δ : ℝ := 1
    let η : ℝ := 5 / 13
    let D : ℝ := 1
    let G : ℝ := 2
    let α : ℝ := 0
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ vec1 (max (-1) (min 1 (-L * u 0)))
    let zStar : EuclideanSpace ℝ (Fin 1) := vec1 0
    let seq : ℕ → ℝ × ℝ := fun k ↦ (aegDetStep L δ η)^[k] (1, 0)
    let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ vec1 (seq k).1
    let zHat : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
      vec1 ((seq k).1 + η * (-L * (seq k).1) / (δ + Real.sqrt ((seq k).2 + (-L * (seq k).1) ^ 2)))
    let sPost : ℕ → Fin 1 → ℝ := fun k _ ↦ Real.sqrt (seq (k + 1)).2
    let S : ℕ → Fin 1 → ℝ := fun k i ↦ δ + sPost k i
    0 < L ∧ 0 < δ ∧ 0 < η ∧ η ≤ δ / (4 * L) ∧ 0 < D ∧ 0 < G ∧ 0 ≤ α ∧ α ≤ 1 / 2 ∧
    (∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) ∧
    IsStandardMVI V zStar ∧
    (∀ u, ‖V u‖ ≤ G) ∧ (∀ u i, |V u i| ≤ δ) ∧
    (∀ k ≤ 11, ‖z k - zStar‖ ≤ D) ∧
    (∀ k < 11, V (z k) = vec1 (-L * (z k) 0) ∧ V (zHat k) = vec1 (-L * (zHat k) 0)) ∧
    (∀ k < 11, ‖V (z k)‖ ≤ G) ∧
    (∀ k < 11, ∀ i, sPost k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) ∧
    2 * (1 : ℝ) * D ^ 2 * δ * (11 : ℝ) ^ α <
      ∑ k ∈ Finset.range 11,
        (diagNormSq (S k) (z k - zStar) - diagNormSq (S k) (z (k + 1) - zStar)) := by
  let seq : ℕ → ℝ × ℝ := fun k ↦ (aegDetStep (13 / 20) 1 (5 / 13))^[k] (1, 0)
  have henc := aegDetStep_seq11_enclosure seq rfl (fun k ↦ Function.iterate_succ_apply' _ k (1, 0))
  obtain ⟨hz_bdd, hs_bdd, hsum_gt⟩ := henc
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hdiff : vec1 (max (-1) (min 1 (-(13 / 20 : ℝ) * u 0))) -
        vec1 (max (-1) (min 1 (-(13 / 20 : ℝ) * v 0))) =
        vec1 (max (-1) (min 1 (-(13 / 20 : ℝ) * u 0)) -
          max (-1) (min 1 (-(13 / 20 : ℝ) * v 0))) := by
      ext i; simp
    have huv : ‖u - v‖ = |u 0 - v 0| := by
      have heq : u - v = vec1 (u 0 - v 0) := by
        ext i; rw [Fin.eq_zero i]; simp
      rw [heq, norm_vec1]
    rw [hdiff, norm_vec1, huv, abs_le]
    have habs_L : (13 / 20 : ℝ) * |u 0 - v 0| = |-(13 / 20 : ℝ) * u 0 - -(13 / 20 : ℝ) * v 0| := by
      rw [show -(13 / 20 : ℝ) * u 0 - -(13 / 20 : ℝ) * v 0 = -(13 / 20 : ℝ) * (u 0 - v 0) by ring,
        abs_mul, show |-(13 / 20 : ℝ)| = 13 / 20 by norm_num]
    have hle1 : max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) -
        max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * v 0)) ≤ (13 / 20 : ℝ) * |u 0 - v 0| := by
      have h1 : min (1 : ℝ) (-(13 / 20 : ℝ) * u 0) ≤
          min (1 : ℝ) (-(13 / 20 : ℝ) * v 0) + (13 / 20 : ℝ) * |u 0 - v 0| := by
        rcases le_total (-(13 / 20 : ℝ) * v 0) 1 with hv | hv
        · rw [min_eq_right hv]
          have hsub := le_abs_self (-(13 / 20 : ℝ) * u 0 - -(13 / 20 : ℝ) * v 0)
          exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_left hv]
          exact (min_le_left _ _).trans (by linarith [abs_nonneg (u 0 - v 0)])
      rcases le_total (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) with hu | hu
      · rw [max_eq_right hu]
        have h2 : min (1 : ℝ) (-(13 / 20 : ℝ) * v 0) ≤
            max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * v 0)) := le_max_right _ _
        linarith
      · rw [max_eq_left hu]
        have h2 : (-1 : ℝ) ≤ max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * v 0)) := le_max_left _ _
        linarith [abs_nonneg (u 0 - v 0)]
    have hle2 : max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * v 0)) -
        max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) ≤ (13 / 20 : ℝ) * |u 0 - v 0| := by
      have h1 : min (1 : ℝ) (-(13 / 20 : ℝ) * v 0) ≤
          min (1 : ℝ) (-(13 / 20 : ℝ) * u 0) + (13 / 20 : ℝ) * |u 0 - v 0| := by
        rcases le_total (-(13 / 20 : ℝ) * u 0) 1 with hu | hu
        · rw [min_eq_right hu]
          have hsub := neg_le_abs (-(13 / 20 : ℝ) * u 0 - -(13 / 20 : ℝ) * v 0)
          exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_left hu]
          exact (min_le_left _ _).trans (by linarith [abs_nonneg (u 0 - v 0)])
      rcases le_total (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * v 0)) with hv | hv
      · rw [max_eq_right hv]
        have h2 : min (1 : ℝ) (-(13 / 20 : ℝ) * u 0) ≤
            max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) := le_max_right _ _
        linarith
      · rw [max_eq_left hv]
        have h2 : (-1 : ℝ) ≤ max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) := le_max_left _ _
        linarith [abs_nonneg (u 0 - v 0)]
    exact ⟨by linarith, hle1⟩
  · rw [isStandardMVI_iff]
    intro u
    have hu : u - vec1 0 = vec1 (u 0) := by
      ext i; rw [Fin.eq_zero i]; simp
    rw [hu, inner_vec1]
    rcases le_total (u 0) 0 with hle | hge
    · have hc : 0 ≤ max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) :=
        le_max_of_le_right (le_min (by norm_num) (by linarith))
      nlinarith
    · have hc : max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) ≤ 0 :=
        max_le (by norm_num) (min_le_of_right_le (by linarith))
      nlinarith
  · intro u
    rw [norm_vec1, abs_le]
    have hge : (-1 : ℝ) ≤ max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) := le_max_left _ _
    have hle : max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * u 0)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  · intro u i
    simp only [vec1_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro k hk
    change ‖vec1 (seq k).1 - vec1 0‖ ≤ 1
    rw [vec1_sub, sub_zero, norm_vec1, abs_of_nonneg (hz_bdd k hk).1]
    exact (hz_bdd k hk).2
  · intro k hk
    have hk11 : k ≤ 11 := by omega
    obtain ⟨hz0, hz1⟩ := hz_bdd k hk11
    constructor
    · ext i; simp only [vec1_apply]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · ext i; simp only [vec1_apply]
      have hH_ge1 : (1 : ℝ) ≤ 1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2) := by
        linarith [Real.sqrt_nonneg ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2)]
      have hH_pos : 0 < 1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2) := by linarith
      have hstep_le : (seq k).1 + (5 / 13 : ℝ) * (-(13 / 20 : ℝ) * (seq k).1) /
          (1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2)) ≤ 1 := by
        have hneg : (5 / 13 : ℝ) * (-(13 / 20 : ℝ) * (seq k).1) /
            (1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hH_pos.le
        linarith
      have hstep_ge : 0 ≤ (seq k).1 + (5 / 13 : ℝ) * (-(13 / 20 : ℝ) * (seq k).1) /
          (1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2)) := by
        have hdiv : (seq k).1 / (4 * (1 +
            Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2))) ≤ (seq k).1 / 4 :=
          div_le_div_of_nonneg_left hz0 (by norm_num) (by linarith)
        have heq : (seq k).1 + (5 / 13 : ℝ) * (-(13 / 20 : ℝ) * (seq k).1) /
            (1 + Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2)) =
            (seq k).1 - (seq k).1 / (4 * (1 +
              Real.sqrt ((seq k).2 + (-(13 / 20 : ℝ) * (seq k).1) ^ 2))) := by
          field_simp [hH_pos.ne']; ring
        rw [heq]; linarith
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · intro k _
    change ‖vec1 (max (-1) (min 1 (-(13 / 20 : ℝ) * vec1 (seq k).1 0)))‖ ≤ 2
    rw [norm_vec1, abs_le]
    have hge : (-1 : ℝ) ≤ max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * vec1 (seq k).1 0)) :=
      le_max_left _ _
    have hle : max (-1 : ℝ) (min 1 (-(13 / 20 : ℝ) * vec1 (seq k).1 0)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  · intro k hk _
    change Real.sqrt (seq (k + 1)).2 ≤ 2 * 1 * ((k + 1 : ℕ) : ℝ) ^ (0 : ℝ)
    rw [Real.rpow_zero, mul_one, mul_one]
    exact hs_bdd k hk
  · change 2 * (1 : ℝ) * 1 ^ 2 * 1 * (11 : ℝ) ^ (0 : ℝ) <
      ∑ k ∈ Finset.range 11,
        (diagNormSq (fun _ : Fin 1 ↦ 1 + Real.sqrt (seq (k + 1)).2) (vec1 (seq k).1 - vec1 0) -
          diagNormSq (fun _ : Fin 1 ↦ 1 + Real.sqrt (seq (k + 1)).2)
            (vec1 (seq (k + 1)).1 - vec1 0))
    have hterm_eq : ∀ k,
        diagNormSq (fun _ : Fin 1 ↦ (1 : ℝ) + Real.sqrt (seq (k + 1)).2)
            (vec1 (seq k).1 - vec1 0) -
          diagNormSq (fun _ : Fin 1 ↦ (1 : ℝ) + Real.sqrt (seq (k + 1)).2)
            (vec1 (seq (k + 1)).1 - vec1 0) =
        (1 + Real.sqrt (seq (k + 1)).2) * ((seq k).1 ^ 2 - (seq (k + 1)).1 ^ 2) := by
      intro k
      simp only [vec1_sub, sub_zero, diagNormSq_vec1]
      ring
    rw [Real.rpow_zero, (show 2 * (1 : ℝ) * 1 ^ 2 * 1 * 1 = 2 by norm_num),
      Finset.sum_congr rfl (fun k _ ↦ hterm_eq k)]
    exact hsum_gt

end Papers.arxiv_2109_14213
