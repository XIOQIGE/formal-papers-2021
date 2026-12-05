module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2107_11875.SpinSpaces

import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2107_11875.Series

/-!
# Admissible Spin Interactions and Generalized Lipschitz Estimates (Lemma `\ref{lemma-gl}`)

This file imports `SpinSpaces` and formalizes Section 7 (`\label{spins}`, `main.tex:909-968` and
`\label{sec-lemma-gl}`, `main.tex:989-1087`) of `arXiv:2107.11875`:
- **Definition `\ref{def-admiss}` (`IsAdmissibleInteraction`)**: finite-range and uniform
  Lipschitz pair interactions $V_{xy} : \mathbb{R}^2 \to \mathbb{R}$.
- **Drift operator $\overline{V}$ (`spinDriftOp`)**: belongs to $\mathcal{GL}_q(\mathfrak{X})$
  under `HasPolynomialDensityBound`, `IsAdmissibleInteraction`, and a uniform zero-spin bound
  `\exists C₀ ≥ 0, ∀ x y, |V x y 0 0| ≤ C₀` (`spinDriftOp_hasGeneralizedLipschitzConst`),
  together with `spin_lemma_gl_counterexample` proving that dropping the zero-value bound breaks
  Step 1 of Lemma `\ref{lemma-gl}`.
- **Diagonal Hilbert–Schmidt diffusion $\widehat{V}$ (`spinDiagMulCLM`, `spinDiffusionOp`)**:
  belongs to $\mathcal{GL}_q(\mathfrak{X}, \mathfrak{H})$ with the same generalized Lipschitz
  constant (`spinDiffusionOp_hasGeneralizedLipschitzConst`).
- **Condition `\ref{cond-inter1}` (`IsAdmissibleSpinSystem`)**: admissibility of `(φ, Ψ)`.

## Main declarations

- `Papers.«arxiv-2107.11875».IsAdmissibleInteraction`,
  `Papers.«arxiv-2107.11875».spinDriftRaw`, `Papers.«arxiv-2107.11875».spinDriftLipConst`,
  `Papers.«arxiv-2107.11875».spinDriftOp`,
  `Papers.«arxiv-2107.11875».spinDriftOp_hasGeneralizedLipschitzConst`,
  `Papers.«arxiv-2107.11875».spinDriftOp_isGeneralizedLipschitz`,
  `Papers.«arxiv-2107.11875».spin_lemma_gl_counterexample`.
- `Papers.«arxiv-2107.11875».spinDiagMulCLM`,
  `Papers.«arxiv-2107.11875».isHilbertSchmidt_spinDiagMulCLM`,
  `Papers.«arxiv-2107.11875».hilbertSchmidtNorm_spinDiagMulCLM_eq`,
  `Papers.«arxiv-2107.11875».spinDiffusionOp`,
  `Papers.«arxiv-2107.11875».spinDiffusionOp_hasGeneralizedLipschitzConst`,
  `Papers.«arxiv-2107.11875».spinDiffusionOp_isGeneralizedLipschitz`.
- `Papers.«arxiv-2107.11875».IsAdmissibleSpinSystem`,
  `Papers.«arxiv-2107.11875».spinTopIdx`.

## Source correspondence

- Definition `\ref{def-admiss}` (`main.tex:912-930`): `IsAdmissibleInteraction`.
- Operators $\overline{V}, \widehat{V}$ and Lemma `\ref{lemma-gl}` (`main.tex:932-952, 989-1087`):
  `spinDriftRaw`, `spinDriftOp`, `spinDriftOp_hasGeneralizedLipschitzConst`, `spinDiagMulCLM`,
  `spinDiffusionOp`, `spinDiffusionOp_hasGeneralizedLipschitzConst`.
- Condition `\ref{cond-inter1}` (`main.tex:959-963`): `IsAdmissibleSpinSystem`.

## Formalization notes

- In Step 1 of the proof of Lemma `\ref{lemma-gl}` (`main.tex:1001`), the bound
  `|\sum_{y} V_{xy}(q_x, q_y)|^2 \le 3 C^2 \sum_{y \in \gamma_{x, r}} n_x (1 + |q_x|^2 + |q_y|^2)`
  implicitly assumes a uniform bound on the zero-spin interaction values
  `\sup_{x, y \in \gamma} |V_{xy}(0, 0)| < \infty` (e.g., `V_{xy}(0, 0) = 0`), which is not
  listed in Definition `\ref{def-admiss}`. Without this bound, even the zero configuration fails
  to map into `S_β^γ` (`spin_lemma_gl_counterexample`). Step 2 for differences
  `\overline{V}(q') - \overline{V}(q'')` requires no zero-value assumption, and we include the
  explicit uniform zero-value bound
  `\exists C_0 \ge 0, \forall x y \in \gamma, |V_{xy}(0, 0)| \le C_0`
  in `spinDriftOp` and `spinDiffusionOp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11875

/-! ### 1. Admissible Pair Interactions and Drift $\overline{V}$ -/

section AdmissibleAndLemmaGL

/-- A pair-interaction family `V : γ → γ → ℝ → ℝ → ℝ` is admissible with range `r > 0` and
Lipschitz constant `C > 0` if `V x y q₁ q₂ = 0` whenever `dist x y ≥ r` and
`|V x y q₁ q₂ - V x y q₁' q₂'| ≤ C * (|q₁ - q₁'| + |q₂ - q₂'|)`. -/
def IsAdmissibleInteraction {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C : ℝ) (V : γ → γ → ℝ → ℝ → ℝ) : Prop :=
  0 < r ∧ 0 < C ∧
    (∀ x y : γ, r ≤ dist x.1 y.1 → ∀ q₁ q₂ : ℝ, V x y q₁ q₂ = 0) ∧
    (∀ x y : γ, ∀ q₁ q₂ q₁' q₂' : ℝ,
      |V x y q₁ q₂ - V x y q₁' q₂'| ≤ C * (|q₁ - q₁'| + |q₂ - q₂'|))

/-- Definitional unfolding of `IsAdmissibleInteraction`. -/
theorem isAdmissibleInteraction_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C : ℝ) (V : γ → γ → ℝ → ℝ → ℝ) :
    IsAdmissibleInteraction γ r C V =
      (0 < r ∧ 0 < C ∧
        (∀ x y : γ, r ≤ dist x.1 y.1 → ∀ q₁ q₂ : ℝ, V x y q₁ q₂ = 0) ∧
        (∀ x y : γ, ∀ q₁ q₂ q₁' q₂' : ℝ,
          |V x y q₁ q₂ - V x y q₁' q₂'| ≤ C * (|q₁ - q₁'| + |q₂ - q₂'|))) := by
  unfold IsAdmissibleInteraction; rfl

@[simp, grind =]
theorem isAdmissibleInteraction_iff {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C : ℝ) (V : γ → γ → ℝ → ℝ → ℝ) :
    IsAdmissibleInteraction γ r C V ↔
      0 < r ∧ 0 < C ∧
        (∀ x y : γ, r ≤ dist x.1 y.1 → ∀ q₁ q₂ : ℝ, V x y q₁ q₂ = 0) ∧
        (∀ x y : γ, ∀ q₁ q₂ q₁' q₂' : ℝ,
          |V x y q₁ q₂ - V x y q₁' q₂'| ≤ C * (|q₁ - q₁'| + |q₂ - q₂'|)) :=
  Iff.rfl

theorem IsAdmissibleInteraction.mono_range {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ C : ℝ} {V : γ → γ → ℝ → ℝ → ℝ} (hadm : IsAdmissibleInteraction γ r₁ C V)
    (hr : r₁ ≤ r₂) : IsAdmissibleInteraction γ r₂ C V :=
  ⟨lt_of_lt_of_le hadm.1 hr, hadm.2.1,
    fun x y hxy q₁ q₂ ↦ hadm.2.2.1 x y (hr.trans hxy) q₁ q₂, hadm.2.2.2⟩

theorem IsAdmissibleInteraction.zero_bound_of_eq_zero {d : ℕ}
    {γ : Set (EuclideanSpace ℝ (Fin d))} {V : γ → γ → ℝ → ℝ → ℝ}
    (hV0 : ∀ x y : γ, V x y 0 0 = 0) :
    ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀ :=
  ⟨0, le_rfl, fun x y ↦ by simp [hV0 x y]⟩

theorem IsAdmissibleInteraction.zero_bound_of_le {d : ℕ}
    {γ : Set (EuclideanSpace ℝ (Fin d))} {r C : ℝ} {V : γ → γ → ℝ → ℝ → ℝ}
    (hadm : IsAdmissibleInteraction γ r C V) (hV0 : ∀ x y : γ, |V x y 0 0| ≤ C) :
    ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀ :=
  ⟨C, hadm.2.1.le, hV0⟩

/-- Coordinate formula $\overline{V}_x(\bar{q}) = \sum_{y \in \gamma_{x, r}} V_{xy}(q_x, q_y)$. -/
noncomputable def spinDriftRaw {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (V : γ → γ → ℝ → ℝ → ℝ)
    (q : γ → ℝ) (x : γ) : ℝ :=
  ∑ y ∈ neighborFinset hγ r x.1, V x y (q x) (q y)

/-- Definitional unfolding of `spinDriftRaw`. -/
theorem spinDriftRaw_def {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) (r : ℝ) (V : γ → γ → ℝ → ℝ → ℝ)
    (q : γ → ℝ) (x : γ) :
    spinDriftRaw hγ r V q x = ∑ y ∈ neighborFinset hγ r x.1, V x y (q x) (q y) := by
  unfold spinDriftRaw; rfl

/-- Explicit generalized Lipschitz constant `L_V > 0` for the spin drift and diffusion
operators. -/
noncomputable def spinDriftLipConst (b r C q a_γ : ℝ) : ℝ :=
  Real.sqrt (2 * C ^ 2 * a_γ ^ 2 *
    (max (b / (2 / q)) 1 * (2 / q)) ^ (2 / q) *
    (1 + Real.exp (b * r) * (1 + r) ^ (1 / q)))

theorem spinDriftLipConst_pos {b r C q a_γ : ℝ} (hr : 0 < r) (hq : 0 < q) (hC : 0 < C)
    (haγ : 0 < a_γ) :
    0 < spinDriftLipConst b r C q a_γ := by
  rw [spinDriftLipConst, Real.sqrt_pos]
  have h2 : 0 < max (b / (2 / q)) 1 * (2 / q) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by positivity)
  have h3 : 0 < (max (b / (2 / q)) 1 * (2 / q)) ^ (2 / q) := Real.rpow_pos_of_pos h2 _
  have h4 : 0 ≤ 1 + r := by linarith
  have h5 : 0 < 1 + Real.exp (b * r) * (1 + r) ^ (1 / q) := by positivity
  positivity

private lemma spinDriftRaw_sub_estimate {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b α β : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (ha : a ≤ α) (hαβ : α < β) (hb : β ≤ b)
    (q₁ q₂ : SpinSpace γ α) :
    Summable (fun x : γ ↦
      (spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (q₂ : γ → ℝ) x) ^ 2 *
        Real.exp (-β * ‖x.1‖)) ∧
    (∑' x : γ,
      (spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (q₂ : γ → ℝ) x) ^ 2 *
        Real.exp (-β * ‖x.1‖)) ≤
      (spinDriftLipConst b r C q a_γ / (β - α) ^ (1 / q)) ^ 2 * ‖q₁ - q₂‖ ^ 2 := by
  have : Countable γ := hγ.countable
  obtain ⟨hq, haγ, hdens_pt⟩ := (hasPolynomialDensityBound_iff γ r q a_γ).mp hdens
  have hq0 : 0 < q := by linarith
  have hr : 0 < r := hadm.1
  have hC : 0 < C := hadm.2.1
  have hβα_pos : 0 < β - α := sub_pos.mpr hαβ
  have hβ0 : 0 < β := lt_of_lt_of_le ha0 (ha.trans hαβ.le)
  have hba_le : β - α ≤ b := by linarith
  let M₁ : ℝ := (max (b / (2 / q)) 1 * (2 / q)) ^ (2 / q)
  have hM₁_pos : 0 < M₁ := by
    dsimp only [M₁]
    exact Real.rpow_pos_of_pos
      (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by positivity)) _
  let Δ : γ → ℝ := fun x ↦ ((q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x) ^ 2
  have hΔ_summable : Summable (fun x : γ ↦ Δ x * Real.exp (-α * ‖x.1‖)) :=
    ((memLp_spinWeightMeasure_iff α ((q₁ - q₂ : SpinSpace γ α) : γ → ℝ)).mp
      (Lp.memLp (q₁ - q₂))).congr fun x ↦ by dsimp only [Δ]; rw [spinSpace_sub_apply]
  have hΔ_tsum : (∑' x : γ, Δ x * Real.exp (-α * ‖x.1‖)) = ‖q₁ - q₂‖ ^ 2 := by
    rw [norm_sq_spinSpace_eq_tsum (q₁ - q₂)]
    exact tsum_congr fun x ↦ by dsimp only [Δ]; rw [spinSpace_sub_apply]
  have hsup_pt : ∀ z : γ,
      (1 + ‖z.1‖) ^ (2 / q) * Real.exp (-(β - α) * ‖z.1‖) ≤ M₁ / (β - α) ^ (2 / q) := fun z ↦
    one_add_rpow_mul_exp_neg_le_div (by positivity : 0 < 2 / q) hβα_pos hba_le (norm_nonneg z.1)
  have hpartA_pt : ∀ x : γ,
      (neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖) ≤
        (a_γ ^ 2 * M₁ / (β - α) ^ (2 / q)) * (Δ x * Real.exp (-α * ‖x.1‖)) := by
    intro x
    have hnx2 : (neighborCount γ r x.1 : ℝ) ^ 2 ≤ a_γ ^ 2 * (1 + ‖x.1‖) ^ (2 / q) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdens_pt x.1) 2
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖x.1‖) ^ (1 / q)) 2,
        ← Real.rpow_mul (by positivity)] at h1
      push_cast at h1; rwa [show (1 / q) * (2 : ℝ) = 2 / q by ring] at h1
    have hexp_split : Real.exp (-β * ‖x.1‖) =
        Real.exp (-(β - α) * ‖x.1‖) * Real.exp (-α * ‖x.1‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖)
        = (neighborCount γ r x.1 : ℝ) ^ 2 * Real.exp (-(β - α) * ‖x.1‖) *
            (Δ x * Real.exp (-α * ‖x.1‖)) := by rw [hexp_split]; ring
      _ ≤ (a_γ ^ 2 * (1 + ‖x.1‖) ^ (2 / q)) * Real.exp (-(β - α) * ‖x.1‖) *
            (Δ x * Real.exp (-α * ‖x.1‖)) := by gcongr
      _ = a_γ ^ 2 * ((1 + ‖x.1‖) ^ (2 / q) * Real.exp (-(β - α) * ‖x.1‖)) *
            (Δ x * Real.exp (-α * ‖x.1‖)) := by ring
      _ ≤ a_γ ^ 2 * (M₁ / (β - α) ^ (2 / q)) * (Δ x * Real.exp (-α * ‖x.1‖)) := by
          gcongr; exact hsup_pt x
      _ = (a_γ ^ 2 * M₁ / (β - α) ^ (2 / q)) * (Δ x * Real.exp (-α * ‖x.1‖)) := by ring
  have hpartA_summable : Summable (fun x : γ ↦
      (neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖)) :=
    (hΔ_summable.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) hpartA_pt
  have hpartA_le : (∑' x : γ,
      (neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖)) ≤
      (a_γ ^ 2 * M₁ / (β - α) ^ (2 / q)) * ‖q₁ - q₂‖ ^ 2 := by
    rw [← hΔ_tsum, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hpartA_pt hpartA_summable (hΔ_summable.mul_left _)
  let N_sum : γ → ℝ := fun y ↦ ∑ x ∈ neighborFinset hγ r y.1, (neighborCount γ r x.1 : ℝ)
  have hN_bound : ∀ y : γ,
      N_sum y ≤ a_γ ^ 2 * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (2 / q) := by
    intro y
    have hterm : ∀ x ∈ neighborFinset hγ r y.1,
        (neighborCount γ r x.1 : ℝ) ≤ a_γ * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q) := by
      intro x hx; rw [mem_neighborFinset_iff] at hx
      have hnorm : 1 + ‖x.1‖ ≤ (1 + r) * (1 + ‖y.1‖) := by
        have htri : ‖x.1‖ ≤ ‖y.1‖ + r := by
          calc ‖x.1‖ = ‖y.1 + (x.1 - y.1)‖ := by abel_nf
            _ ≤ ‖y.1‖ + ‖x.1 - y.1‖ := norm_add_le _ _
            _ = ‖y.1‖ + dist y.1 x.1 := by rw [dist_eq_norm, norm_sub_rev]
            _ ≤ ‖y.1‖ + r := by linarith
        nlinarith [norm_nonneg y.1]
      have hrpow := Real.rpow_le_rpow (by positivity) hnorm (by positivity : (0 : ℝ) ≤ 1 / q)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow
      calc (neighborCount γ r x.1 : ℝ) ≤ a_γ * (1 + ‖x.1‖) ^ (1 / q) := hdens_pt x.1
        _ ≤ a_γ * ((1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q)) := by gcongr
        _ = a_γ * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q) := by ring
    calc N_sum y
        ≤ ∑ _x ∈ neighborFinset hγ r y.1,
            a_γ * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q) := Finset.sum_le_sum hterm
      _ = (neighborCount γ r y.1 : ℝ) *
            (a_γ * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset]
      _ ≤ (a_γ * (1 + ‖y.1‖) ^ (1 / q)) *
            (a_γ * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (1 / q)) := by gcongr; exact hdens_pt y.1
      _ = a_γ ^ 2 * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (2 / q) := by
          have hadd := Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y.1‖) (1 / q) (1 / q)
          rw [show 1 / q + 1 / q = 2 / q by ring] at hadd; rw [hadd]; ring
  have hpartB_y_pt : ∀ y : γ,
      Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖) ≤
        (Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) * M₁ / (β - α) ^ (2 / q)) *
          (Δ y * Real.exp (-α * ‖y.1‖)) := by
    intro y
    have hexp_split : Real.exp (-β * ‖y.1‖) =
        Real.exp (-(β - α) * ‖y.1‖) * Real.exp (-α * ‖y.1‖) := by
      rw [← Real.exp_add]; congr 1; ring
    have hN_nn : 0 ≤ N_sum y := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖)
        = Real.exp (b * r) * (N_sum y * Real.exp (-(β - α) * ‖y.1‖)) *
            (Δ y * Real.exp (-α * ‖y.1‖)) := by rw [hexp_split]; ring
      _ ≤ Real.exp (b * r) *
            ((a_γ ^ 2 * (1 + r) ^ (1 / q) * (1 + ‖y.1‖) ^ (2 / q)) *
              Real.exp (-(β - α) * ‖y.1‖)) * (Δ y * Real.exp (-α * ‖y.1‖)) := by
          gcongr; exact hN_bound y
      _ = Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) *
            ((1 + ‖y.1‖) ^ (2 / q) * Real.exp (-(β - α) * ‖y.1‖)) *
            (Δ y * Real.exp (-α * ‖y.1‖)) := by ring
      _ ≤ Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) *
            (M₁ / (β - α) ^ (2 / q)) * (Δ y * Real.exp (-α * ‖y.1‖)) := by
          gcongr; exact hsup_pt y
      _ = (Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) * M₁ / (β - α) ^ (2 / q)) *
            (Δ y * Real.exp (-α * ‖y.1‖)) := by ring
  have hpartB_y_summable : Summable (fun y : γ ↦
      Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖)) :=
    (hΔ_summable.mul_left _).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg _)) (Real.exp_pos _).le)
      hpartB_y_pt
  let K : γ → γ → ℝ := fun x y ↦
    if dist x.1 y.1 < r then
      (neighborCount γ r x.1 : ℝ) * Δ y * Real.exp (-β * ‖x.1‖)
    else 0
  have hK_nn : ∀ x y, 0 ≤ K x y := fun x y ↦ by dsimp only [K]; split_ifs <;> positivity
  have hK_row : ∀ x : γ,
      (∑' y : γ, K x y) =
        (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
          Real.exp (-β * ‖x.1‖) := by
    intro x
    rw [tsum_eq_sum (s := neighborFinset hγ r x.1) fun y hy ↦ by
      rw [mem_neighborFinset_iff] at hy
      dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [mem_neighborFinset_iff] at hy
    dsimp only [K]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hK_col_le : ∀ y : γ,
      Summable (K · y) ∧
        (∑' x : γ, K x y) ≤ Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖) := by
    intro y
    refine ⟨summable_of_ne_finset_zero (s := neighborFinset hγ r y.1) fun x hx ↦ ?_, ?_⟩
    · rw [mem_neighborFinset_iff, dist_comm] at hx
      dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    · rw [tsum_eq_sum (s := neighborFinset hγ r y.1) fun x hx ↦ by
        rw [mem_neighborFinset_iff, dist_comm] at hx
        dsimp only [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      calc ∑ x ∈ neighborFinset hγ r y.1, K x y
          ≤ ∑ x ∈ neighborFinset hγ r y.1,
              Real.exp (b * r) * (neighborCount γ r x.1 : ℝ) * Δ y * Real.exp (-β * ‖y.1‖) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [mem_neighborFinset_iff] at hx
            have hx' : dist x.1 y.1 < r := by rwa [dist_comm]
            dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h]
            have hexp_xy : Real.exp (-β * ‖x.1‖) ≤ Real.exp (b * r) * Real.exp (-β * ‖y.1‖) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have htri : ‖y.1‖ ≤ ‖x.1‖ + r := by
                calc ‖y.1‖ = ‖x.1 + (y.1 - x.1)‖ := by abel_nf
                  _ ≤ ‖x.1‖ + ‖y.1 - x.1‖ := norm_add_le _ _
                  _ = ‖x.1‖ + dist x.1 y.1 := by rw [dist_eq_norm, norm_sub_rev]
                  _ ≤ ‖x.1‖ + r := by linarith
              nlinarith
            calc (neighborCount γ r x.1 : ℝ) * Δ y * Real.exp (-β * ‖x.1‖)
                ≤ (neighborCount γ r x.1 : ℝ) * Δ y *
                    (Real.exp (b * r) * Real.exp (-β * ‖y.1‖)) := by gcongr
              _ = Real.exp (b * r) * (neighborCount γ r x.1 : ℝ) * Δ y *
                    Real.exp (-β * ‖y.1‖) := by ring
        _ = Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖) := by
            dsimp only [N_sum]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  let K' : γ × γ → ℝ := fun p ↦ K p.1 p.2
  have hK_swap : Summable (fun p : γ × γ ↦ K' p.swap) :=
    (summable_prod_of_nonneg (fun p ↦ hK_nn p.2 p.1)).mpr
      ⟨fun y ↦ (hK_col_le y).1, hpartB_y_summable.of_nonneg_of_le
        (fun y ↦ tsum_nonneg fun x ↦ hK_nn x y) (fun y ↦ (hK_col_le y).2)⟩
  have hK_prod : Summable K' := (Equiv.prodComm γ γ).summable_iff.mp hK_swap
  have hK_decomp := (summable_prod_of_nonneg (fun p ↦ hK_nn p.1 p.2)).mp hK_prod
  have hK_swap_decomp := (summable_prod_of_nonneg (fun p ↦ hK_nn p.2 p.1)).mp hK_swap
  have hK_comm : (∑' x : γ, ∑' y : γ, K x y) = ∑' y : γ, ∑' x : γ, K x y := by
    rw [← hK_prod.tsum_prod' hK_decomp.1, ← (Equiv.prodComm γ γ).tsum_eq K']
    have hswap_eq :
        (fun c : γ × γ ↦ K' ((Equiv.prodComm γ γ) c)) = fun c : γ × γ ↦ K' c.swap := rfl
    rw [hswap_eq, hK_swap.tsum_prod' (fun y ↦ (hK_col_le y).1)]; rfl
  have hpartB_summable : Summable (fun x : γ ↦
      (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
        Real.exp (-β * ‖x.1‖)) := by
    simpa only [hK_row] using hK_decomp.2
  have hpartB_le : (∑' x : γ,
      (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
        Real.exp (-β * ‖x.1‖)) ≤
      (Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) * M₁ / (β - α) ^ (2 / q)) *
        ‖q₁ - q₂‖ ^ 2 := by
    simp_rw [← hK_row]
    rw [hK_comm, ← hΔ_tsum, ← tsum_mul_left]
    calc ∑' y : γ, ∑' x : γ, K x y
        ≤ ∑' y : γ, Real.exp (b * r) * N_sum y * Δ y * Real.exp (-β * ‖y.1‖) :=
          Summable.tsum_le_tsum (fun y ↦ (hK_col_le y).2)
            hK_swap_decomp.2 hpartB_y_summable
      _ ≤ ∑' y : γ,
            (Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) * M₁ / (β - α) ^ (2 / q)) *
              (Δ y * Real.exp (-α * ‖y.1‖)) :=
          Summable.tsum_le_tsum hpartB_y_pt hpartB_y_summable (hΔ_summable.mul_left _)
  have hpt_all : ∀ x : γ,
      (spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (q₂ : γ → ℝ) x) ^ 2 *
        Real.exp (-β * ‖x.1‖) ≤
        2 * C ^ 2 * ((neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖) +
          (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
            Real.exp (-β * ‖x.1‖)) := by
    intro x
    have hdiff_sum :
        spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (q₂ : γ → ℝ) x =
          ∑ y ∈ neighborFinset hγ r x.1,
            (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
              V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)) := by
      simp only [spinDriftRaw, Finset.sum_sub_distrib]
    have hcs := sq_sum_le_card_mul_sum_sq (s := neighborFinset hγ r x.1)
      (f := fun y ↦ V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
        V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y))
    rw [card_neighborFinset] at hcs
    have hlip_sum :
        ∑ y ∈ neighborFinset hγ r x.1,
          (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
            V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)) ^ 2 ≤
          2 * C ^ 2 * ∑ y ∈ neighborFinset hγ r x.1, (Δ x + Δ y) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      have hlip := hadm.2.2.2 x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y)
        ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)
      have hsq : (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
          V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)) ^ 2 ≤
          C ^ 2 * (|(q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x| +
            |(q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y|) ^ 2 := by
        rw [← mul_pow]; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have h2ab : (|(q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x| +
          |(q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y|) ^ 2 ≤ 2 * (Δ x + Δ y) := by
        dsimp only [Δ]
        have hx2 : |(q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x| ^ 2 =
            ((q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x) ^ 2 := sq_abs _
        have hy2 : |(q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y| ^ 2 =
            ((q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|(q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x| -
          |(q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y|)]
      calc (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
              V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)) ^ 2
          ≤ C ^ 2 * (|(q₁ : γ → ℝ) x - (q₂ : γ → ℝ) x| +
              |(q₁ : γ → ℝ) y - (q₂ : γ → ℝ) y|) ^ 2 := hsq
        _ ≤ C ^ 2 * (2 * (Δ x + Δ y)) := by gcongr
        _ = 2 * C ^ 2 * (Δ x + Δ y) := by ring
    have hinner_id :
        (neighborCount γ r x.1 : ℝ) * (2 * C ^ 2 * ∑ y ∈ neighborFinset hγ r x.1, (Δ x + Δ y)) *
          Real.exp (-β * ‖x.1‖) =
          2 * C ^ 2 * ((neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖) +
            (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
              Real.exp (-β * ‖x.1‖)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset,
        ← Finset.mul_sum]; ring
    rw [hdiff_sum]
    calc (∑ y ∈ neighborFinset hγ r x.1,
            (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
              V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y))) ^ 2 * Real.exp (-β * ‖x.1‖)
        ≤ ((neighborCount γ r x.1 : ℝ) * ∑ y ∈ neighborFinset hγ r x.1,
            (V x y ((q₁ : γ → ℝ) x) ((q₁ : γ → ℝ) y) -
              V x y ((q₂ : γ → ℝ) x) ((q₂ : γ → ℝ) y)) ^ 2) * Real.exp (-β * ‖x.1‖) := by
          gcongr
      _ ≤ ((neighborCount γ r x.1 : ℝ) *
            (2 * C ^ 2 * ∑ y ∈ neighborFinset hγ r x.1, (Δ x + Δ y))) *
            Real.exp (-β * ‖x.1‖) := by gcongr
      _ = _ := hinner_id
  have hsum_all := (hpartA_summable.add hpartB_summable).mul_left (2 * C ^ 2)
  refine ⟨hsum_all.of_nonneg_of_le (fun _ ↦ by positivity) hpt_all, ?_⟩
  calc ∑' x : γ,
        (spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (q₂ : γ → ℝ) x) ^ 2 *
          Real.exp (-β * ‖x.1‖)
      ≤ ∑' x : γ, 2 * C ^ 2 *
          ((neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖) +
            (∑ y ∈ neighborFinset hγ r x.1, (neighborCount γ r x.1 : ℝ) * Δ y) *
              Real.exp (-β * ‖x.1‖)) :=
        Summable.tsum_le_tsum hpt_all
          (hsum_all.of_nonneg_of_le (fun _ ↦ by positivity) hpt_all) hsum_all
    _ = 2 * C ^ 2 *
          ((∑' x : γ, (neighborCount γ r x.1 : ℝ) ^ 2 * Δ x * Real.exp (-β * ‖x.1‖)) +
            (∑' x : γ, (∑ y ∈ neighborFinset hγ r x.1,
              (neighborCount γ r x.1 : ℝ) * Δ y) * Real.exp (-β * ‖x.1‖))) := by
        rw [tsum_mul_left, hpartA_summable.tsum_add hpartB_summable]
    _ ≤ 2 * C ^ 2 *
          ((a_γ ^ 2 * M₁ / (β - α) ^ (2 / q)) * ‖q₁ - q₂‖ ^ 2 +
            (Real.exp (b * r) * a_γ ^ 2 * (1 + r) ^ (1 / q) * M₁ / (β - α) ^ (2 / q)) *
              ‖q₁ - q₂‖ ^ 2) := by gcongr
    _ = (spinDriftLipConst b r C q a_γ / (β - α) ^ (1 / q)) ^ 2 * ‖q₁ - q₂‖ ^ 2 := by
        rw [div_pow, spinDriftLipConst, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((β - α) ^ (1 / q)) 2, ← Real.rpow_mul hβα_pos.le]
        push_cast; rw [show (1 / q) * (2 : ℝ) = 2 / q by ring]; dsimp only [M₁]; ring

private lemma spinDriftRaw_summable {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b α β : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (ha : a ≤ α) (hαβ : α < β) (hb : β ≤ b)
    (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    (q₁ : SpinSpace γ α) :
    Summable (fun x : γ ↦ (spinDriftRaw hγ r V (q₁ : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) := by
  have : Countable γ := hγ.countable
  obtain ⟨C₀, hC₀, hV0⟩ := h0
  have hβ_ge_a : a ≤ β := ha.trans hαβ.le
  have hdeg := summable_neighborCount_sq_mul_exp hγ hadm.1 hdens ha0
  let z0 : SpinSpace γ α := 0
  have hzero_summable :
      Summable (fun x : γ ↦ (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 *
        Real.exp (-β * ‖x.1‖)) := by
    refine (hdeg.mul_left (C₀ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
    have hae0 := Lp.coeFn_zero ℝ 2 (spinWeightMeasure γ α)
    rw [ae_spinWeightMeasure_eq] at hae0; dsimp only [Filter.EventuallyEq] at hae0
    rw [Measure.ae_count_iff] at hae0
    have hsum_le : |spinDriftRaw hγ r V (z0 : γ → ℝ) x| ≤ (neighborCount γ r x.1 : ℝ) * C₀ := by
      dsimp only [spinDriftRaw]
      calc |∑ y ∈ neighborFinset hγ r x.1, V x y ((z0 : γ → ℝ) x) ((z0 : γ → ℝ) y)|
          ≤ ∑ y ∈ neighborFinset hγ r x.1, |V x y ((z0 : γ → ℝ) x) ((z0 : γ → ℝ) y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y ∈ neighborFinset hγ r x.1, |V x y 0 0| :=
            Finset.sum_congr rfl fun y _ ↦ by
              have hx0 : (z0 : γ → ℝ) x = 0 := hae0 x
              have hy0 : (z0 : γ → ℝ) y = 0 := hae0 y
              rw [hx0, hy0]
        _ ≤ ∑ _y ∈ neighborFinset hγ r x.1, C₀ := Finset.sum_le_sum fun y _ ↦ hV0 x y
        _ = (neighborCount γ r x.1 : ℝ) * C₀ := by
            rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset]
    have hsq : (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 ≤
        C₀ ^ 2 * (neighborCount γ r x.1 : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2; rw [sq_abs, mul_pow] at h1; linarith
    have hexp_le : Real.exp (-β * ‖x.1‖) ≤ Real.exp (-a * ‖x.1‖) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x.1])
    calc (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)
        ≤ (C₀ ^ 2 * (neighborCount γ r x.1 : ℝ) ^ 2) * Real.exp (-a * ‖x.1‖) :=
          mul_le_mul hsq hexp_le (Real.exp_pos _).le (by positivity)
      _ = C₀ ^ 2 * ((neighborCount γ r x.1 : ℝ) ^ 2 * Real.exp (-a * ‖x.1‖)) := by ring
  have hdiff_summable := (spinDriftRaw_sub_estimate hγ hdens hadm ha0 ha hαβ hb q₁ z0).1
  refine ((hdiff_summable.add hzero_summable).mul_left 2).of_nonneg_of_le
    (fun _ ↦ by positivity) fun x ↦ ?_
  have h2ab : (spinDriftRaw hγ r V (q₁ : γ → ℝ) x) ^ 2 ≤
      2 * ((spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 +
        (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2) := by
    nlinarith [sq_nonneg (spinDriftRaw hγ r V (q₁ : γ → ℝ) x -
      2 * spinDriftRaw hγ r V (z0 : γ → ℝ) x)]
  calc (spinDriftRaw hγ r V (q₁ : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)
      ≤ 2 * ((spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 +
          (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2) * Real.exp (-β * ‖x.1‖) := by gcongr
    _ = 2 * ((spinDriftRaw hγ r V (q₁ : γ → ℝ) x - spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 *
          Real.exp (-β * ‖x.1‖) +
          (spinDriftRaw hγ r V (z0 : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) := by ring

/-- The drift operator $\overline{V} : S_\alpha^\gamma \to S_\beta^\gamma$. -/
noncomputable def spinDriftOp {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u : SpinSpace γ α.1) :
    SpinSpace γ β.1 :=
  let _ : Countable γ := hγ.countable
  ofSummableSpinSpace β.1 (spinDriftRaw hγ r V (u : γ → ℝ))
    (spinDriftRaw_summable hγ hdens hadm ha0 α.2.1 hαβ β.2.2 h0 u)

@[simp, grind =]
theorem spinDriftOp_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u : SpinSpace γ α.1) (x : γ) :
    ((spinDriftOp hγ hdens hadm ha0 h0 hαβ u : SpinSpace γ β.1) : γ → ℝ) x =
      spinDriftRaw hγ r V (u : γ → ℝ) x :=
  let _ : Countable γ := hγ.countable
  ofSummableSpinSpace_apply β.1 _ _ x

private lemma spinDriftOp_scaleCompatible {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
    (u : SpinSpace γ α.1) :
    spinLpEmbed γ (Subtype.coe_le_coe.mpr hβ) (spinDriftOp hγ hdens hadm ha0 h0 h₁ u) =
      spinDriftOp hγ hdens hadm ha0 h0 h₂ (spinLpEmbed γ (Subtype.coe_le_coe.mpr hα) u) := by
  let _ : Countable γ := hγ.countable
  rw [Lp.ext_iff, ae_spinWeightMeasure_eq γ β'.1]
  dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
  rw [spinHilbertScale_embed_apply γ hβ, spinDriftOp_apply, spinDriftOp_apply]
  dsimp only [spinDriftRaw]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [spinHilbertScale_embed_apply γ hα, spinHilbertScale_embed_apply γ hα]

/-- The drift operator $\overline{V}$ belongs to $\mathcal{GL}_q(\mathfrak{X})$ with explicit
generalized Lipschitz constant `spinDriftLipConst b r C q a_γ`. -/
theorem spinDriftOp_hasGeneralizedLipschitzConst {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀) :
    NormedSpace.HasGeneralizedLipschitzConst
      (spinHilbertScale γ a b).toBanachScale
      (spinHilbertScale γ a b).toBanachScale
      q (spinDriftLipConst b r C q a_γ)
      (fun {_ _} hαβ u ↦ spinDriftOp hγ hdens hadm ha0 h0 hαβ u) := by
  let _ : Countable γ := hγ.countable
  obtain ⟨hq, haγ, _⟩ := (hasPolynomialDensityBound_iff γ r q a_γ).mp hdens
  refine ⟨by linarith, spinDriftLipConst_pos hadm.1 (by linarith) hadm.2.1 haγ,
    fun hα hβ h₁ h₂ u ↦ spinDriftOp_scaleCompatible hγ hdens hadm ha0 h0 hα hβ h₁ h₂ u, ?_⟩
  intro α β h (u : SpinSpace γ α.1) (v : SpinSpace γ α.1)
  dsimp only
  have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr h
  have hsq := (spinDriftRaw_sub_estimate hγ hdens hadm ha0 α.2.1 h β.2.2 u v).2
  have hnorm_sq :
      ‖spinDriftOp hγ hdens hadm ha0 h0 h u - spinDriftOp hγ hdens hadm ha0 h0 h v‖ ^ 2 =
        ∑' x : γ,
          (spinDriftRaw hγ r V (u : γ → ℝ) x - spinDriftRaw hγ r V (v : γ → ℝ) x) ^ 2 *
            Real.exp (-(β : ℝ) * ‖x.1‖) := by
    rw [norm_sq_spinSpace_eq_tsum]
    exact tsum_congr fun x ↦ by
      rw [spinSpace_sub_apply, spinDriftOp_apply, spinDriftOp_apply]
  have hsqrt := Real.sqrt_le_sqrt (hnorm_sq.trans_le hsq)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg
      (spinDriftLipConst_pos hadm.1 (by linarith) hadm.2.1 haγ).le
      (Real.rpow_nonneg hβα_pos.le _)),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Membership $\overline{V} \in \mathcal{GL}_q(\mathfrak{X})$. -/
theorem spinDriftOp_isGeneralizedLipschitz {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀) :
    NormedSpace.IsGeneralizedLipschitz
      (spinHilbertScale γ a b).toBanachScale
      (spinHilbertScale γ a b).toBanachScale q
      (fun {_ _} hαβ u ↦ spinDriftOp hγ hdens hadm ha0 h0 hαβ u) :=
  (spinDriftOp_hasGeneralizedLipschitzConst hγ hdens hadm ha0 h0).isGeneralizedLipschitz

/-- Counterexample showing that without a uniform bound on `|V x y 0 0|`, the zero configuration
fails to map into `S_b^γ`: on the regular lattice `γ = {(k) : k : ℕ} ⊂ ℝ¹` (which satisfies
`LocallyFiniteConfiguration` and `HasPolynomialDensityBound γ 1 3 3`), the diagonal interaction
`V x y q₁ q₂ = if x = y then exp (b * ‖x‖) else 0` satisfies `IsAdmissibleInteraction γ 1 1 V`,
yet for every `b ≥ 0` and `α : ℝ`, the drift image of `0 ∈ S_α^γ` diverges in `S_b^γ`
(`¬ Summable` and `¬ MemLp`). -/
theorem spin_lemma_gl_counterexample (α b : ℝ) (hb : 0 ≤ b) :
    ∃ (γ : Set (EuclideanSpace ℝ (Fin 1))) (hγ : LocallyFiniteConfiguration γ)
      (V : γ → γ → ℝ → ℝ → ℝ),
      HasPolynomialDensityBound γ 1 3 3 ∧
      IsAdmissibleInteraction γ 1 1 V ∧
      ¬ Summable (fun x : γ ↦
        (spinDriftRaw hγ 1 V ((0 : SpinSpace γ α) : γ → ℝ) x) ^ 2 * Real.exp (-b * ‖x.1‖)) ∧
      ¬ MemLp (spinDriftRaw hγ 1 V ((0 : SpinSpace γ α) : γ → ℝ)) 2 (spinWeightMeasure γ b) := by
  let pt : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)
  let γ : Set (EuclideanSpace ℝ (Fin 1)) := Set.range pt
  let toNat : ℕ → γ := fun k ↦ ⟨pt k, ⟨k, rfl⟩⟩
  have htoNat_inj : Function.Injective toNat := by
    intro k₁ k₂ h
    have h0 : (pt k₁).ofLp 0 = (pt k₂).ofLp 0 := congrArg (fun z : γ ↦ z.1.ofLp 0) h
    simpa [pt] using h0
  let hy_ex : ∀ z : γ, ∃ k : ℕ, pt k = z.1 := fun z ↦ z.2
  let kOf : γ → ℕ := fun z ↦ Classical.choose (hy_ex z)
  have hkOf_spec : ∀ z : γ, pt (kOf z) = z.1 := fun z ↦ Classical.choose_spec (hy_ex z)
  have hcoord_le_dist : ∀ (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      |x.ofLp 0 - (k : ℝ)| ≤ dist x (pt k) := fun x k ↦ by
    rw [dist_eq_norm]
    simpa [pt] using PiLp.norm_apply_le (x - pt k) 0
  have hball_finite : ∀ (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ),
      Finite {y : γ // dist x y.1 < r} := by
    intro x r
    let N : ℕ := Nat.ceil (|x.ofLp 0| + max r 0) + 1
    let idx : {y : γ // dist x y.1 < r} → Fin N := fun y ↦
      ⟨kOf y.1, by
        have hk := hkOf_spec y.1
        have hd : |x.ofLp 0 - (kOf y.1 : ℝ)| < r :=
          lt_of_le_of_lt (hcoord_le_dist x _) (hk ▸ y.2)
        have hk_lt : (kOf y.1 : ℝ) < |x.ofLp 0| + max r 0 := by
          linarith [(abs_sub_lt_iff.mp hd).2, le_abs_self (x.ofLp 0), le_max_left r 0]
        have hk_le : kOf y.1 ≤ Nat.ceil (|x.ofLp 0| + max r 0) := by
          exact_mod_cast hk_lt.le.trans (Nat.le_ceil _)
        omega⟩
    have hidx_inj : Function.Injective idx := by
      intro y₁ y₂ hy
      have hk : kOf y₁.1 = kOf y₂.1 := congrArg Fin.val hy
      apply Subtype.ext
      apply Subtype.ext
      rw [← hkOf_spec y₁.1, ← hkOf_spec y₂.1, hk]
    exact Finite.of_injective idx hidx_inj
  have hγ : LocallyFiniteConfiguration γ :=
    (locallyFiniteConfiguration_iff γ).mpr ⟨Set.countable_range pt, hball_finite⟩
  have hdens : HasPolynomialDensityBound γ 1 3 3 := by
    rw [hasPolynomialDensityBound_iff]
    refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    let m : ℤ := Int.floor (x.ofLp 0)
    let toBool : {y : γ // dist x y.1 < 1} → Bool := fun y ↦ decide ((kOf y.1 : ℤ) = m)
    have htoBool_inj : Function.Injective toBool := by
      intro y₁ y₂ hy
      have hm1 : (kOf y₁.1 : ℤ) = m ∨ (kOf y₁.1 : ℤ) = m + 1 := by
        have hk1 := hkOf_spec y₁.1
        have hd1 : |x.ofLp 0 - (kOf y₁.1 : ℝ)| < 1 :=
          lt_of_le_of_lt (hcoord_le_dist x _) (hk1 ▸ y₁.2)
        have hfl : (m : ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 < (m : ℝ) + 1 :=
          ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have hlt1 : (m : ℝ) - 1 < (kOf y₁.1 : ℝ) := by
          linarith [(abs_sub_lt_iff.mp hd1).1, (abs_sub_lt_iff.mp hd1).2]
        have hlt2 : (kOf y₁.1 : ℝ) < (m : ℝ) + 2 := by
          linarith [(abs_sub_lt_iff.mp hd1).1, (abs_sub_lt_iff.mp hd1).2]
        have hz1 : m - 1 < (kOf y₁.1 : ℤ) := by exact_mod_cast hlt1
        have hz2 : (kOf y₁.1 : ℤ) < m + 2 := by exact_mod_cast hlt2
        omega
      have hm2 : (kOf y₂.1 : ℤ) = m ∨ (kOf y₂.1 : ℤ) = m + 1 := by
        have hk2 := hkOf_spec y₂.1
        have hd2 : |x.ofLp 0 - (kOf y₂.1 : ℝ)| < 1 :=
          lt_of_le_of_lt (hcoord_le_dist x _) (hk2 ▸ y₂.2)
        have hfl : (m : ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 < (m : ℝ) + 1 :=
          ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have hlt1 : (m : ℝ) - 1 < (kOf y₂.1 : ℝ) := by
          linarith [(abs_sub_lt_iff.mp hd2).1, (abs_sub_lt_iff.mp hd2).2]
        have hlt2 : (kOf y₂.1 : ℝ) < (m : ℝ) + 2 := by
          linarith [(abs_sub_lt_iff.mp hd2).1, (abs_sub_lt_iff.mp hd2).2]
        have hz1 : m - 1 < (kOf y₂.1 : ℤ) := by exact_mod_cast hlt1
        have hz2 : (kOf y₂.1 : ℤ) < m + 2 := by exact_mod_cast hlt2
        omega
      have hkeq : kOf y₁.1 = kOf y₂.1 := by
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · omega
        · simp [toBool, h1, h2] at hy
        · simp [toBool, h1, h2] at hy
        · omega
      apply Subtype.ext; apply Subtype.ext
      rw [← hkOf_spec y₁.1, ← hkOf_spec y₂.1, hkeq]
    let : Fintype {y : γ // dist x y.1 < 1} := @Fintype.ofFinite _ (hγ.finite_ball x 1)
    have hcard : neighborCount γ 1 x ≤ 2 := by
      rw [neighborCount_def, Nat.card_eq_fintype_card]
      calc Fintype.card {y : γ // dist x y.1 < 1}
          ≤ Fintype.card Bool := Fintype.card_le_of_injective toBool htoBool_inj
        _ = 2 := by simp
    have hpow : (1 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith [norm_nonneg x]) (by norm_num)
    calc (neighborCount γ 1 x : ℝ) ≤ 2 := by exact_mod_cast hcard
      _ ≤ 3 := by norm_num
      _ ≤ 3 * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by linarith
  let V : γ → γ → ℝ → ℝ → ℝ := fun x y _ _ ↦ if x = y then Real.exp (b * ‖x.1‖) else 0
  have hadm : IsAdmissibleInteraction γ 1 1 V := by
    refine ⟨one_pos, one_pos, ?_, ?_⟩
    · intro x y hxy _ _
      have hne : x ≠ y := fun h ↦ by subst h; simp at hxy; linarith
      simp [V, hne]
    · intro x y _ _ _ _
      simp only [V, sub_self, abs_zero]
      positivity
  have hge1 : ∀ x : γ,
      1 ≤ (spinDriftRaw hγ 1 V ((0 : SpinSpace γ α) : γ → ℝ) x) ^ 2 * Real.exp (-b * ‖x.1‖) := by
    intro x
    have hx_mem : x ∈ neighborFinset hγ 1 x.1 := (mem_neighborFinset_iff hγ 1 x.1 x).mpr (by simp)
    have hraw : spinDriftRaw hγ 1 V ((0 : SpinSpace γ α) : γ → ℝ) x = Real.exp (b * ‖x.1‖) := by
      dsimp only [spinDriftRaw, V]
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h]
    rw [hraw, sq, mul_assoc, ← Real.exp_add]
    have hexp_eq : b * ‖x.1‖ + -b * ‖x.1‖ = 0 := by ring
    rw [hexp_eq, Real.exp_zero, mul_one]
    exact Real.one_le_exp (mul_nonneg hb (norm_nonneg x.1))
  have hnot_sum : ¬ Summable (fun x : γ ↦
      (spinDriftRaw hγ 1 V ((0 : SpinSpace γ α) : γ → ℝ) x) ^ 2 * Real.exp (-b * ‖x.1‖)) := by
    intro hsum
    have htend := (hsum.comp_injective htoNat_inj).tendsto_atTop_zero
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have h1 := hge1 (toNat k)
    dsimp only [Function.comp_apply] at hk
    linarith
  have : Countable γ := hγ.countable
  refine ⟨γ, hγ, V, hdens, hadm, hnot_sum, ?_⟩
  rw [memLp_spinWeightMeasure_iff]
  exact hnot_sum

end AdmissibleAndLemmaGL

/-! ### 2. Diagonal Multiplication Operators and Hilbert–Schmidt Diffusion $\widehat{V}$ -/

section DiffusionAndSystem

private lemma diagMul_summable {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) (σ : SpinNoiseSpace γ) :
    Summable (fun x : γ ↦ ((w : γ → ℝ) x * (σ : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) := by
  have hw := (memLp_spinWeightMeasure_iff β (w : γ → ℝ)).mp (Lp.memLp w)
  refine (hw.mul_left (‖σ‖ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
  have hσ := apply_sq_le_norm_sq_spinNoiseSpace σ x
  calc ((w : γ → ℝ) x * (σ : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)
      = ((σ : γ → ℝ) x) ^ 2 * (((w : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) := by ring
    _ ≤ ‖σ‖ ^ 2 * (((w : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) := by gcongr

/-- Diagonal multiplication operator `σ ↦ (w x * σ x)_{x ∈ γ}` from `SpinNoiseSpace γ` to
`SpinSpace γ β`. -/
noncomputable def spinDiagMulCLM {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) :
    SpinNoiseSpace γ →L[ℝ] SpinSpace γ β :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦
        ofSummableSpinSpace β (fun x : γ ↦ (w : γ → ℝ) x * (σ : γ → ℝ) x) (diagMul_summable w σ)
      map_add' := fun σ₁ σ₂ ↦ by
        rw [Lp.ext_iff, ae_spinWeightMeasure_eq]
        dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
        have hσ : ((σ₁ + σ₂ : SpinNoiseSpace γ) : γ → ℝ) x =
            (σ₁ : γ → ℝ) x + (σ₂ : γ → ℝ) x := by
          have hae := Lp.coeFn_add σ₁ σ₂
          dsimp only [Filter.EventuallyEq] at hae; rw [Measure.ae_count_iff] at hae; exact hae x
        rw [spinSpace_add_apply, ofSummableSpinSpace_apply, ofSummableSpinSpace_apply,
          ofSummableSpinSpace_apply, hσ, mul_add]
      map_smul' := fun c σ ↦ by
        rw [Lp.ext_iff, RingHom.id_apply, ae_spinWeightMeasure_eq]
        dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
        have hσ : ((c • σ : SpinNoiseSpace γ) : γ → ℝ) x = c * (σ : γ → ℝ) x := by
          have hae := Lp.coeFn_smul c σ
          dsimp only [Filter.EventuallyEq] at hae; rw [Measure.ae_count_iff] at hae; exact hae x
        rw [spinSpace_smul_apply, ofSummableSpinSpace_apply, ofSummableSpinSpace_apply, hσ]
        ring }
    ‖w‖
    fun σ ↦ by
      have hw := (memLp_spinWeightMeasure_iff β (w : γ → ℝ)).mp (Lp.memLp w)
      have hsq : ‖ofSummableSpinSpace β (fun x : γ ↦ (w : γ → ℝ) x * (σ : γ → ℝ) x)
          (diagMul_summable w σ)‖ ^ 2 ≤ (‖w‖ * ‖σ‖) ^ 2 := by
        rw [norm_sq_spinSpace_eq_tsum, mul_pow, norm_sq_spinSpace_eq_tsum w, ← tsum_mul_right]
        simp_rw [ofSummableSpinSpace_apply]
        refine Summable.tsum_le_tsum (fun x ↦ ?_) (diagMul_summable w σ) (hw.mul_right (‖σ‖ ^ 2))
        have hσ := apply_sq_le_norm_sq_spinNoiseSpace σ x
        calc ((w : γ → ℝ) x * (σ : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)
            = (((w : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) * ((σ : γ → ℝ) x) ^ 2 := by ring
          _ ≤ (((w : γ → ℝ) x) ^ 2 * Real.exp (-β * ‖x.1‖)) * ‖σ‖ ^ 2 := by gcongr
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt

@[simp, grind =]
theorem spinDiagMulCLM_apply {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) (σ : SpinNoiseSpace γ) (x : γ) :
    ((spinDiagMulCLM w σ : SpinSpace γ β) : γ → ℝ) x = (w : γ → ℝ) x * (σ : γ → ℝ) x := by
  simp only [spinDiagMulCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ofSummableSpinSpace_apply]

private lemma spinDiagMulCLM_sub {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w₁ w₂ : SpinSpace γ β) :
    spinDiagMulCLM w₁ - spinDiagMulCLM w₂ = spinDiagMulCLM (w₁ - w₂) := by
  ext σ
  rw [ae_spinWeightMeasure_eq]
  dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
  have hlhs : ((spinDiagMulCLM w₁ - spinDiagMulCLM w₂) σ : γ → ℝ) x =
      ((spinDiagMulCLM w₁ σ - spinDiagMulCLM w₂ σ : SpinSpace γ β) : γ → ℝ) x := rfl
  rw [hlhs, spinSpace_sub_apply, spinDiagMulCLM_apply, spinDiagMulCLM_apply,
    spinDiagMulCLM_apply, spinSpace_sub_apply, sub_mul]

private lemma spinDiagMulCLM_basis_norm_sq {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) (z : γ) :
    ‖spinDiagMulCLM w (spinNoiseHilbertBasis γ z)‖ ^ 2 =
      ((w : γ → ℝ) z) ^ 2 * Real.exp (-β * ‖z.1‖) := by
  rw [norm_sq_spinSpace_eq_tsum]
  simp_rw [spinDiagMulCLM_apply, spinNoiseHilbertBasis_apply]
  have hterm : (fun x : γ ↦ ((w : γ → ℝ) x * (if x = z then (1 : ℝ) else 0)) ^ 2 *
      Real.exp (-β * ‖x.1‖)) =
      fun x : γ ↦ if x = z then ((w : γ → ℝ) z) ^ 2 * Real.exp (-β * ‖z.1‖) else 0 := by
    ext x; by_cases hxz : x = z
    · subst hxz; simp
    · simp [hxz]
  rw [hterm, tsum_ite_eq]

theorem isHilbertSchmidt_spinDiagMulCLM {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) :
    (spinDiagMulCLM w).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _
      (spinNoiseHilbertBasis γ),
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  simp_rw [spinDiagMulCLM_basis_norm_sq]
  exact (memLp_spinWeightMeasure_iff β (w : γ → ℝ)).mp (Lp.memLp w)

theorem hilbertSchmidtNorm_spinDiagMulCLM_eq {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    [Countable γ] {β : ℝ} (w : SpinSpace γ β) :
    (spinDiagMulCLM w).hilbertSchmidtNorm = ‖w‖ := by
  have hsq : (spinDiagMulCLM w).hilbertSchmidtNorm ^ 2 = ‖w‖ ^ 2 := by
    rw [(spinDiagMulCLM w).sq_hilbertSchmidtNorm (spinNoiseHilbertBasis γ),
      ContinuousLinearMap.hilbertSchmidtEnergy_def, norm_sq_spinSpace_eq_tsum,
      ENNReal.tsum_toReal_eq (fun z ↦ ENNReal.pow_ne_top (by simp))]
    refine tsum_congr fun z ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
      ENNReal.toReal_ofReal (sq_nonneg _), spinDiagMulCLM_basis_norm_sq]
  have hsqrt := Real.sqrt_le_sqrt (le_of_eq hsq)
  have hsqrt' := Real.sqrt_le_sqrt (le_of_eq hsq.symm)
  rw [Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt hsqrt'
  exact le_antisymm hsqrt hsqrt'

/-- The Hilbert–Schmidt diffusion operator
$\widehat{V}(\bar{q}) : \mathcal{H} \to S_\beta^\gamma$. -/
noncomputable def spinDiffusionOp {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u : SpinSpace γ α.1) :
    NormedSpace.HilbertSchmidtOperator (SpinNoiseSpace γ) (SpinSpace γ β.1) :=
  let _ : Countable γ := hγ.countable
  TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt
    (spinDiagMulCLM (spinDriftOp hγ hdens hadm ha0 h0 hαβ u))
    (isHilbertSchmidt_spinDiagMulCLM _)

theorem norm_spinDiffusionOp_eq {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u : SpinSpace γ α.1) :
    ‖spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u‖ =
      ‖spinDriftOp hγ hdens hadm ha0 h0 hαβ u‖ := by
  let _ : Countable γ := hγ.countable
  rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm, spinDiffusionOp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
    hilbertSchmidtNorm_spinDiagMulCLM_eq]

theorem norm_spinDiffusionOp_le {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u : SpinSpace γ α.1) :
    ‖spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u‖ ≤
      ‖spinDriftOp hγ hdens hadm ha0 h0 hαβ u‖ :=
  (norm_spinDiffusionOp_eq hγ hdens hadm ha0 h0 hαβ u).le

theorem norm_spinDiffusionOp_sub_eq {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α β : Set.Icc a b} (hαβ : α < β) (u v : SpinSpace γ α.1) :
    ‖spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u -
        spinDiffusionOp hγ hdens hadm ha0 h0 hαβ v‖ =
      ‖spinDriftOp hγ hdens hadm ha0 h0 hαβ u -
        spinDriftOp hγ hdens hadm ha0 h0 hαβ v‖ := by
  let _ : Countable γ := hγ.countable
  rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
  have hsub : (spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u -
      spinDiffusionOp hγ hdens hadm ha0 h0 hαβ v).toContinuousLinearMap =
      (spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u).toContinuousLinearMap -
      (spinDiffusionOp hγ hdens hadm ha0 h0 hαβ v).toContinuousLinearMap := rfl
  rw [hsub, spinDiffusionOp, spinDiffusionOp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
    spinDiagMulCLM_sub, hilbertSchmidtNorm_spinDiagMulCLM_eq]

private lemma spinDiffusionOp_scaleCompatible {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀)
    {α α' β β' : Set.Icc a b} (hα : α ≤ α') (hβ : β ≤ β') (h₁ : α < β) (h₂ : α' < β')
    (u : SpinSpace γ α.1) :
    NormedSpace.HilbertSchmidtOperator.compLeft (spinLpEmbed γ (Subtype.coe_le_coe.mpr hβ))
        (spinDiffusionOp hγ hdens hadm ha0 h0 h₁ u) =
      spinDiffusionOp hγ hdens hadm ha0 h0 h₂ (spinLpEmbed γ (Subtype.coe_le_coe.mpr hα) u) := by
  let _ : Countable γ := hγ.countable
  refine TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective ?_
  ext σ
  rw [ae_spinWeightMeasure_eq γ β'.1]
  dsimp only [Filter.EventuallyEq]; rw [Measure.ae_count_iff]; intro x
  have hlhs : ((NormedSpace.HilbertSchmidtOperator.compLeft
      (spinLpEmbed γ (Subtype.coe_le_coe.mpr hβ))
      (spinDiffusionOp hγ hdens hadm ha0 h0 h₁ u)).toContinuousLinearMap σ :
      γ → ℝ) x =
      ((spinLpEmbed γ (Subtype.coe_le_coe.mpr hβ)
        ((spinDiffusionOp hγ hdens hadm ha0 h0 h₁ u).toContinuousLinearMap σ) :
        SpinSpace γ β'.1) : γ → ℝ) x := by
    rw [NormedSpace.HilbertSchmidtOperator.toContinuousLinearMap_compLeft,
      ContinuousLinearMap.comp_apply]
  rw [hlhs, spinHilbertScale_embed_apply γ hβ]
  simp only [spinDiffusionOp,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt, spinDiagMulCLM_apply]
  have hcomp_d := spinDriftOp_scaleCompatible hγ hdens hadm ha0 h0 hα hβ h₁ h₂ u
  have hx := congrArg (fun w : SpinSpace γ β'.1 ↦ (w : γ → ℝ) x) hcomp_d
  rw [spinHilbertScale_embed_apply γ hβ] at hx
  rw [hx]

/-- The diffusion operator $\widehat{V}$ belongs to $\mathcal{GL}_q(\mathfrak{X}, \mathfrak{H})$
with generalized Lipschitz constant `spinDriftLipConst b r C q a_γ`. -/
theorem spinDiffusionOp_hasGeneralizedLipschitzConst {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀) :
    NormedSpace.HasGeneralizedLipschitzConst
      (spinHilbertScale γ a b).toBanachScale
      ((spinHilbertScale γ a b).hsScale (SpinNoiseSpace γ))
      q (spinDriftLipConst b r C q a_γ)
      (fun {_ _} hαβ u ↦ spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u) := by
  let _ : Countable γ := hγ.countable
  obtain ⟨hq, haγ, _⟩ := (hasPolynomialDensityBound_iff γ r q a_γ).mp hdens
  exact ⟨by linarith, spinDriftLipConst_pos hadm.1 (by linarith) hadm.2.1 haγ,
    fun hα hβ h₁ h₂ u ↦ spinDiffusionOp_scaleCompatible hγ hdens hadm ha0 h0 hα hβ h₁ h₂ u,
    fun h u v ↦ (norm_spinDiffusionOp_sub_eq hγ hdens hadm ha0 h0 h u v).trans_le
      ((spinDriftOp_hasGeneralizedLipschitzConst (b := b) hγ hdens hadm ha0 h0).norm_sub_le
        h u v)⟩

/-- Membership $\widehat{V} \in \mathcal{GL}_q(\mathfrak{X}, \mathfrak{H})$. -/
theorem spinDiffusionOp_isGeneralizedLipschitz {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    (hγ : LocallyFiniteConfiguration γ) {r q a_γ C a b : ℝ}
    {V : γ → γ → ℝ → ℝ → ℝ}
    (hdens : HasPolynomialDensityBound γ r q a_γ)
    (hadm : IsAdmissibleInteraction γ r C V)
    (ha0 : 0 < a) (h0 : ∃ C₀ ≥ 0, ∀ x y : γ, |V x y 0 0| ≤ C₀) :
    NormedSpace.IsGeneralizedLipschitz
      (spinHilbertScale γ a b).toBanachScale
      ((spinHilbertScale γ a b).hsScale (SpinNoiseSpace γ)) q
      (fun {_ _} hαβ u ↦ spinDiffusionOp hγ hdens hadm ha0 h0 hαβ u) :=
  (spinDiffusionOp_hasGeneralizedLipschitzConst hγ hdens hadm ha0 h0).isGeneralizedLipschitz

/-- Admissibility of both pair-interaction families `φ` (drift) and `Ψ` (diffusion). -/
def IsAdmissibleSpinSystem {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C_φ C_Ψ : ℝ) (φ Ψ : γ → γ → ℝ → ℝ → ℝ) : Prop :=
  IsAdmissibleInteraction γ r C_φ φ ∧ IsAdmissibleInteraction γ r C_Ψ Ψ

/-- Admissibility of the drift pair interaction `φ`. -/
theorem IsAdmissibleSpinSystem.drift_adm {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {r C_φ C_Ψ : ℝ} {φ Ψ : γ → γ → ℝ → ℝ → ℝ}
    (h : IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ) :
    IsAdmissibleInteraction γ r C_φ φ := h.1

/-- Admissibility of the diffusion pair interaction `Ψ`. -/
theorem IsAdmissibleSpinSystem.diffusion_adm {d : ℕ} {γ : Set (EuclideanSpace ℝ (Fin d))}
    {r C_φ C_Ψ : ℝ} {φ Ψ : γ → γ → ℝ → ℝ → ℝ}
    (h : IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ) :
    IsAdmissibleInteraction γ r C_Ψ Ψ := h.2

/-- Definitional unfolding of `IsAdmissibleSpinSystem`. -/
theorem isAdmissibleSpinSystem_def {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C_φ C_Ψ : ℝ) (φ Ψ : γ → γ → ℝ → ℝ → ℝ) :
    IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ =
      (IsAdmissibleInteraction γ r C_φ φ ∧ IsAdmissibleInteraction γ r C_Ψ Ψ) := by
  unfold IsAdmissibleSpinSystem; rfl

@[simp, grind =]
theorem isAdmissibleSpinSystem_iff {d : ℕ} (γ : Set (EuclideanSpace ℝ (Fin d)))
    (r C_φ C_Ψ : ℝ) (φ Ψ : γ → γ → ℝ → ℝ → ℝ) :
    IsAdmissibleSpinSystem γ r C_φ C_Ψ φ Ψ ↔
      IsAdmissibleInteraction γ r C_φ φ ∧ IsAdmissibleInteraction γ r C_Ψ Ψ :=
  Iff.rfl

/-- Upper scale endpoint `b` embedded into `Set.Icc a b` when `α₀ < α` and `α < b`. -/
@[expose] def spinTopIdx {a b : ℝ} {α₀ α : Set.Icc a b}
    (hα₀α : α₀ < α) (hαb : (α : ℝ) < b) : Set.Icc a b :=
  ⟨b, le_trans α₀.2.1 (le_trans (Subtype.mk_le_mk.mpr hα₀α.le) hαb.le), le_rfl⟩

end DiffusionAndSystem

end Papers.arxiv_2107_11875

end
