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
# Adaptive Extra-Gradient (AEG) Convergence under Standard MVI

Formalization of Algorithm 4 (`alg-aeg`) and Theorem D.2 (`thm-aeg`, together with its supporting
intermediate lemmas in Appendix D.2) from Dou and Li (`arXiv:2109.14213v1`), *On the One-sided
Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization*.

In outer iteration `k ∈ {0, …, N - 1}` (corresponding to loop index `k + 1 ∈ {1, …, N}` in
Algorithm 4), AEG queries a mini-batch stochastic oracle `g k` at `z k`, forms the pre-step
diagonal preconditioner `H_k = δ I + \mathrm{diag}(s_k)` using cumulative coordinate norms over
`g_0, …, g_k` and `ĝ_0, …, ĝ_{k-1}`, performs the shadow step `ẑ_{k+1} = z_k + η H_k⁻¹ g_k`,
queries `ĝ_k` at `ẑ_{k+1}`, updates the post-step preconditioner
`S_k = δ I + \mathrm{diag}(ŝ_k)` using `g_0, …, g_k` and `ĝ_0, …, ĝ_k`, and performs the real
update `z_{k+1} = z_k + η S_k⁻¹ ĝ_k`. Note the 0-indexed vs. 1-indexed alignment between line 6
of Algorithm 4 (`ŝ_{k-1,i} = ‖(g_{0:k-1,i}, ĝ_{1:k,i})‖_2`) and Theorem D.2 (`‖(g_{1:k,i},
ĝ_{1:k,i})‖_2 ≤ 2 δ k^α`): after `k + 1` outer evaluations (`k ∈ {0, …, N - 1}`), the post-step
cumulative coordinate norm `aegCumNormPost` aggregates `k + 1` primal-dual evaluations of `g` and
`k + 1` evaluations of `ĝ`, bounded by `2 * δ * ((k + 1 : ℕ) : ℝ) ^ α`.

## Main declarations

- `aegCumNormPre`, `aegCumNormPost`, `aegWeightH`, `aegWeightS`: cumulative coordinate `ℓ₂` norms
  and adaptive diagonal preconditioners `H_k` and `S_k` of Algorithm 4 (`alg-aeg`).
- `lemma_aeg_one`, `lemma_aeg_two`: one-step weighted three-point inequality (`lemma-aeg-1`) and
  extragradient step-difference bound (`lemma-aeg-2`).
- `lemma_aeg_three_repaired`, `lemma_aeg_four`: telescoping trajectory bound (`≤ 3 d D² δ N^α`,
  repairing the missing `δ I` trace term in `lemma-aeg-3`) and preconditioner-shift sum bound
  (`lemma-aeg-4`).
- `sum_integral_coord_noise_weighted_le`, `sum_integral_pair_coord_noise_le`,
  `sum_integral_aeg_noise_le`: coordinatewise stopping-time expected weighted noise bounds
  (with verbatim `lemma_aeg_five` under Assumption 1(3) proved in `AEGWitness.lean`).
- `thm_aeg`, `thm_aeg_sqrt_rate`: unconditional convergence guarantees for Adaptive
  Extra-Gradient (`thm-aeg`) with the exact published constants `(16, 200, 40, 50, 2)` and
  worst-case `O(N^{-1/2})` rate under `α ≤ 1 / 2`.

## Source correspondence

- `main.tex:650-665` (``): `aegCumNormPre`, `aegCumNormPost`, `aegWeightH`,
  `aegWeightS`.
- `main.tex:698-715` (``): `thm_aeg`, `thm_aeg_sqrt_rate`.
- `main.tex:884-889` (``): `lemma_aeg_one`.
- `main.tex:917-924` (``): `lemma_aeg_two`.
- `main.tex:979-981` (``): `lemma_aeg_three_repaired`.
- `main.tex:993-995` (``): `lemma_aeg_four`.
- `main.tex:1012-1014` (``): `sum_integral_aeg_noise_le` (and `lemma_aeg_five`
  in `AEGWitness.lean`).

## Formalization notes

In `arXiv:2109.14213v1`, Lemma D.5 (``, `main.tex:979-981`) writes
`\mathrm{tr}(S_{N-1}) < 2 d δ N^α`, omitting the `δ I` summand in
`S_{N-1} = δ I + \mathrm{diag}(ŝ_{N-1})` (refuted on a deterministic `d = 1, N = 11` run by
`counterexample_lemma_aeg_3` in `Errata.lean`; see `README.md` Formalization Notes §4). Using
`1 ≤ (N : ℝ) ^ α` for `1 ≤ N` and `0 ≤ α` gives `\mathrm{tr}(S_{N-1}) ≤ 3 d δ N^α`
(`lemma_aeg_three_repaired`), while `lemma-aeg-4` (`main.tex:993-995`) holds verbatim via
`\mathrm{tr}(S_{N-1}) - \mathrm{tr}(H_0)`. For `lemma-aeg-5` (`main.tex:1012-1015`),
`lemma_aeg_five` in `AEGWitness.lean` proves the verbatim bound under Assumption 1(3), while
`sum_integral_aeg_noise_le` proves a self-contained `‖·‖_∞`-free stopping-time bound directly
from `BatchOracleEval`, recovering `thm-aeg` verbatim via tightened rational Young parameters.
-/

public section

namespace Papers.arxiv_2109_14213

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Adaptive Preconditioner Weights for AEG -/

section AEGWeights

variable {d : ℕ}

/-- Pre-step cumulative coordinate `ℓ₂` norm `s_{k,i}` in Algorithm 4 (`alg-aeg`), aggregating
`g 0, …, g k` and `gHat 0, …, gHat (k - 1)`. -/
noncomputable def aegCumNormPre (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 + ∑ j ∈ Finset.range k, (gHat j i) ^ 2)

theorem aegCumNormPre_def (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    aegCumNormPre g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
        ∑ j ∈ Finset.range k, (gHat j i) ^ 2) := by unfold aegCumNormPre; rfl

@[simp, grind =] theorem aegCumNormPre_apply (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegCumNormPre g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
        ∑ j ∈ Finset.range k, (gHat j i) ^ 2) := by unfold aegCumNormPre; rfl

/-- Post-step cumulative coordinate `ℓ₂` norm `ŝ_{k,i}` in Algorithm 4 (`alg-aeg`), aggregating
`g 0, …, g k` and `gHat 0, …, gHat k`. -/
noncomputable def aegCumNormPost (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 + ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2)

theorem aegCumNormPost_def (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    aegCumNormPost g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2) := by unfold aegCumNormPost; rfl

@[simp, grind =] theorem aegCumNormPost_apply (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegCumNormPost g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2) := by unfold aegCumNormPost; rfl

/-- Diagonal weight `H_k = δ I + \mathrm{diag}(s_k)` of the shadow step in Algorithm 4. -/
noncomputable def aegWeightH (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  δ + aegCumNormPre g gHat k i

theorem aegWeightH_def (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    aegWeightH δ g gHat k i = δ + aegCumNormPre g gHat k i := by unfold aegWeightH; rfl

@[simp, grind =] theorem aegWeightH_apply (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegWeightH δ g gHat k i = δ + aegCumNormPre g gHat k i := by unfold aegWeightH; rfl

/-- Diagonal weight `S_k = δ I + \mathrm{diag}(ŝ_k)` of the real step in Algorithm 4. -/
noncomputable def aegWeightS (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) : ℝ :=
  δ + aegCumNormPost g gHat k i

theorem aegWeightS_def (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    aegWeightS δ g gHat k i = δ + aegCumNormPost g gHat k i := by unfold aegWeightS; rfl

@[simp, grind =] theorem aegWeightS_apply (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegWeightS δ g gHat k i = δ + aegCumNormPost g gHat k i := by unfold aegWeightS; rfl

/-- Lower bound `δ ≤ H_{k,i}` for every coordinate `i`. -/
theorem le_aegWeightH (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    δ ≤ aegWeightH δ g gHat k i := by
  simp only [aegWeightH_apply, aegCumNormPre_apply]
  linarith [Real.sqrt_nonneg (∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
    ∑ j ∈ Finset.range k, (gHat j i) ^ 2)]

/-- Monotonicity `H_{k,i} ≤ S_{k,i}` within iteration `k`. -/
theorem aegWeightH_le_aegWeightS (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegWeightH δ g gHat k i ≤ aegWeightS δ g gHat k i := by
  simp only [aegWeightH_apply, aegWeightS_apply, aegCumNormPre_apply, aegCumNormPost_apply]
  have hle : ∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 + ∑ j ∈ Finset.range k, (gHat j i) ^ 2 ≤
      ∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 + ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2 := by
    rw [Finset.sum_range_succ (fun j ↦ (gHat j i) ^ 2) k]; linarith [sq_nonneg (gHat k i)]
  linarith [Real.sqrt_le_sqrt hle]

/-- Monotonicity `S_{k,i} ≤ H_{k+1,i}` across consecutive iterations. -/
theorem aegWeightS_le_aegWeightH_succ (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : Fin d) :
    aegWeightS δ g gHat k i ≤ aegWeightH δ g gHat (k + 1) i := by
  simp only [aegWeightS_apply, aegWeightH_apply, aegCumNormPost_apply, aegCumNormPre_apply]
  have hle : ∑ j ∈ Finset.range (k + 1), (g j i) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2 ≤
      ∑ j ∈ Finset.range (k + 2), (g j i) ^ 2 + ∑ j ∈ Finset.range (k + 1), (gHat j i) ^ 2 := by
    rw [Finset.sum_range_succ (fun j ↦ (g j i) ^ 2) (k + 1)]; linarith [sq_nonneg (g (k + 1) i)]
  linarith [Real.sqrt_le_sqrt hle]

/-- Monotonicity `S_{k,i} ≤ S_{k+1,i}` of the post-step preconditioners. -/
theorem aegWeightS_mono (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    aegWeightS δ g gHat k i ≤ aegWeightS δ g gHat (k + 1) i :=
  (aegWeightS_le_aegWeightH_succ δ g gHat k i).trans (aegWeightH_le_aegWeightS δ g gHat (k + 1) i)

/-- Lower bound `δ ≤ S_{k,i}` for every coordinate `i`. -/
theorem le_aegWeightS (δ : ℝ) (g gHat : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    δ ≤ aegWeightS δ g gHat k i :=
  (le_aegWeightH δ g gHat k i).trans (aegWeightH_le_aegWeightS δ g gHat k i)

end AEGWeights

/-! ### Deterministic Extragradient Lemmas (`lemma-aeg-1` through `lemma-aeg-4`) -/

section DeterministicLemmas

variable {d : ℕ}

private lemma diagNormSq_neg (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (-u) = diagNormSq w u := by
  simp only [diagNormSq_apply, PiLp.neg_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- One-step weighted three-point inequality for AEG (`lemma-aeg-1`, `main.tex:884-889`):
under `zNext = zPrev + η • S⁻¹ gHat` and standard MVI at `zStar`,
`‖zNext - z*‖_S² ≤ ‖zPrev - z*‖_S² - ‖zPrev - ẑ‖_S² + ‖zNext - ẑ‖_S² +
  2⟨η (ĝ - V ẑ), ẑ - z*⟩`. -/
theorem lemma_aeg_one {S : Fin d → ℝ} (hS : ∀ i, 0 < S i)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {zPrev zHat zNext gHat : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 0 ≤ η)
    (hstep : zNext = zPrev + η • diagMul (diagInv S) gHat) :
    diagNormSq S (zNext - zStar) ≤
      diagNormSq S (zPrev - zStar) - diagNormSq S (zPrev - zHat) +
        diagNormSq S (zNext - zHat) + 2 * ⟪η • (gHat - V zHat), zHat - zStar⟫_ℝ := by
  have h3 := three_point_diag_update_eq (fun i ↦ (hS i).ne') zPrev zHat zNext zStar gHat η hstep
  have hsymm : diagNormSq S (zHat - zNext) = diagNormSq S (zNext - zHat) := by
    simp only [diagNormSq_apply, PiLp.sub_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hmvi_hat : ⟪V zHat, zHat - zStar⟫_ℝ ≤ 0 := isStandardMVI_iff.mp hmvi zHat
  have hdecomp : 2 * η * ⟪gHat, zHat - zStar⟫_ℝ =
      2 * η * ⟪V zHat, zHat - zStar⟫_ℝ + 2 * ⟪η • (gHat - V zHat), zHat - zStar⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    conv_lhs => rw [show gHat = V zHat + (gHat - V zHat) by abel, inner_add_left]
    ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hη) hmvi_hat]

private lemma lip_diagNormSq_inv_le {δ L : ℝ} (hδ : 0 < δ)
    {S : Fin d → ℝ} (hS_le : ∀ i, δ ≤ S i)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) (zPrev zHat : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (diagInv S) (V zHat - V zPrev) ≤
      (L ^ 2 / δ ^ 2) * diagNormSq S (zPrev - zHat) := by
  have hl := hLip zHat zPrev; rw [norm_sub_rev zHat zPrev] at hl
  have hlip_sq : ‖V zHat - V zPrev‖ ^ 2 ≤ L ^ 2 * ‖zPrev - zHat‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow L _ 2)
  have hb : ‖zPrev - zHat‖ ^ 2 ≤ diagNormSq S (zPrev - zHat) / δ :=
    (le_div_iff₀' hδ).mpr (mul_norm_sq_le_diagNormSq hS_le (zPrev - zHat))
  calc
    diagNormSq (diagInv S) (V zHat - V zPrev) ≤ ‖V zHat - V zPrev‖ ^ 2 / δ :=
      diagNormSq_inv_le_div hδ hS_le (V zHat - V zPrev)
    _ ≤ (L ^ 2 * (diagNormSq S (zPrev - zHat) / δ)) / δ :=
      div_le_div_of_nonneg_right
        (hlip_sq.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg L))) hδ.le
    _ = (L ^ 2 / δ ^ 2) * diagNormSq S (zPrev - zHat) := by ring

private lemma step_diff_diagNormSq_eq {η : ℝ} {H S : Fin d → ℝ}
    {zPrev zHat zNext g gHat : EuclideanSpace ℝ (Fin d)}
    (hHat : zHat = zPrev + η • diagMul (diagInv H) g)
    (hNext : zNext = zPrev + η • diagMul (diagInv S) gHat) :
    diagNormSq S (zNext - zHat) =
      η ^ 2 * diagNormSq S
        (diagMul (diagInv S) (gHat - g) + diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by
  have hdiff : zNext - zHat =
      η • (diagMul (diagInv S) (gHat - g) + diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by
    ext i; simp only [hNext, hHat, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMul_apply, diagInv_apply]; ring
  rw [hdiff]; simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Extragradient step-difference bound for AEG (`lemma-aeg-2`, `main.tex:917-924`). -/
theorem lemma_aeg_two {δ L η : ℝ} (hδ : 0 < δ)
    {H S : Fin d → ℝ} (hH : ∀ i, δ ≤ H i) (hHS : ∀ i, H i ≤ S i)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zPrev zHat zNext g gHat : EuclideanSpace ℝ (Fin d)}
    (hHat : zHat = zPrev + η • diagMul (diagInv H) g)
    (hNext : zNext = zPrev + η • diagMul (diagInv S) gHat) :
    diagNormSq S (zNext - zHat) ≤
      (6 * η ^ 2 * L ^ 2 / δ ^ 2) * diagNormSq S (zPrev - zHat) +
        6 * η ^ 2 * (diagNormSq (diagInv H) (g - V zPrev) +
          diagNormSq (diagInv S) (gHat - V zHat)) +
        2 * η ^ 2 * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by
  have hH_pos : ∀ i, 0 < H i := fun i ↦ lt_of_lt_of_le hδ (hH i)
  have hS_le : ∀ i, δ ≤ S i := fun i ↦ (hH i).trans (hHS i)
  have hS_pos : ∀ i, 0 < S i := fun i ↦ lt_of_lt_of_le hδ (hS_le i)
  have h1 := diagNormSq_add_le_two (fun i ↦ (hS_pos i).le)
    (diagMul (diagInv S) (gHat - g)) (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)
  rw [diagNormSq_diagMul_inv (fun i ↦ (hS_pos i).ne') (gHat - g)] at h1
  have hg_split : gHat - g = (V zHat - V zPrev) + (gHat - V zHat) + -(g - V zPrev) := by abel
  have h2 := diagNormSq_add3_le_three (w := diagInv S)
    (fun i ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hS_pos i).le)
    (V zHat - V zPrev) (gHat - V zHat) (-(g - V zPrev))
  rw [← hg_split, diagNormSq_neg] at h2
  have hV_bound := lip_diagNormSq_inv_le hδ hS_le hLip zPrev zHat
  have herr_mono := diagNormSq_inv_mono hH_pos hHS (g - V zPrev)
  rw [step_diff_diagNormSq_eq hHat hNext]
  have hcomb : diagNormSq S
        (diagMul (diagInv S) (gHat - g) + diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) ≤
      6 * (L ^ 2 / δ ^ 2 * diagNormSq S (zPrev - zHat)) +
        6 * (diagNormSq (diagInv H) (g - V zPrev) + diagNormSq (diagInv S) (gHat - V zHat)) +
        2 * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by linarith
  exact (mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)).trans_eq (by ring)

/-- Repaired telescoping trajectory bound (`lemma-aeg-3`, `main.tex:979-981`), accounting for the
`δ I` trace term in `S_{N-1} = δ I + \mathrm{diag}(ŝ_{N-1})` via `1 ≤ (N : ℝ) ^ α`. -/
theorem lemma_aeg_three_repaired {N : ℕ} (hN : 1 ≤ N) {δ D α : ℝ}
    (hδ : 0 < δ) (hα : 0 ≤ α)
    {z g gHat : ℕ → EuclideanSpace ℝ (Fin d)} {zStar : EuclideanSpace ℝ (Fin d)}
    (hz_bdd : ∀ k ≤ N, ‖z k - zStar‖ ≤ D)
    (hcum : ∀ k < N, ∀ i : Fin d,
      aegCumNormPost g gHat k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    ∑ k ∈ Finset.range N,
      (diagNormSq (aegWeightS δ g gHat k) (z k - zStar) -
        diagNormSq (aegWeightS δ g gHat k) (z (k + 1) - zStar)) ≤
      3 * (d : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α := by
  let W : ℕ → Fin d → ℝ := fun t ↦ if t = 0 then fun _ ↦ 0 else aegWeightS δ g gHat (t - 1)
  have hW_nn : ∀ t i, 0 ≤ W t i := by
    intro t i
    by_cases ht : t = 0
    · simp [W, ht]
    · simp only [W, ht, ↓reduceIte]
      linarith [le_aegWeightS δ g gHat (t - 1) i]
  have hW_mono : ∀ t i, W t i ≤ W (t + 1) i := by
    intro t i
    by_cases ht : t = 0
    · simp only [W, ht, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self]
      linarith [le_aegWeightS δ g gHat 0 i]
    · have ht1 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      simp only [W, ht, ht1, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : t - 1 + 1 = t := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht)
      simpa [hsub] using aegWeightS_mono δ g gHat (t - 1) i
  have htel := sum_telescoping_diagNormSq_le hN hW_nn hW_mono hz_bdd
  have hsum_eq :
      ∑ k ∈ Finset.range N,
        (diagNormSq (aegWeightS δ g gHat k) (z k - zStar) -
          diagNormSq (aegWeightS δ g gHat k) (z (k + 1) - zStar)) =
      ∑ k ∈ Finset.range N,
        (diagNormSq (W (k + 1)) (z k - zStar) -
          diagNormSq (W (k + 1)) (z (k + 1) - zStar)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [W]
  rw [hsum_eq]
  have hN_ne : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  have hWN : W N = aegWeightS δ g gHat (N - 1) := by simp [W, hN_ne]
  rw [hWN] at htel
  have hNa_ge_one : (1 : ℝ) ≤ (N : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast hN) hα
  have htr : ∑ i : Fin d, aegWeightS δ g gHat (N - 1) i ≤
      3 * (d : ℝ) * δ * (N : ℝ) ^ α := by
    calc
      ∑ i : Fin d, aegWeightS δ g gHat (N - 1) i
          ≤ ∑ _i : Fin d, (3 * δ * (N : ℝ) ^ α) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hc := hcum (N - 1) (Nat.sub_lt hN zero_lt_one) i
            have hNcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
              rw [Nat.sub_add_cancel hN]
            rw [hNcast] at hc
            simp only [aegWeightS_apply]
            nlinarith
      _ = 3 * (d : ℝ) * δ * (N : ℝ) ^ α := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    ∑ k ∈ Finset.range N,
        (diagNormSq (W (k + 1)) (z k - zStar) -
          diagNormSq (W (k + 1)) (z (k + 1) - zStar))
        ≤ D ^ 2 * ∑ i : Fin d, aegWeightS δ g gHat (N - 1) i := htel
    _ ≤ D ^ 2 * (3 * (d : ℝ) * δ * (N : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left htr (sq_nonneg D)
    _ = 3 * (d : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α := by ring

/-- Preconditioner-shift sum bound for AEG (`lemma-aeg-4`, `main.tex:993-995`), holding verbatim
via cancellation of `δ` in `\mathrm{tr}(S_{N-1}) - \mathrm{tr}(H_0)`. -/
theorem lemma_aeg_four {N : ℕ} (hN : 1 ≤ N) {δ G α : ℝ} (hδ : 0 < δ)
    {g gHat : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg_bdd : ∀ k < N, ‖g k‖ ≤ G)
    (hcum : ∀ k < N, ∀ i : Fin d,
      aegCumNormPost g gHat k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    ∑ k ∈ Finset.range N,
      diagNormSq (aegWeightS δ g gHat k)
        (diagMul (fun i ↦ (aegWeightS δ g gHat k i)⁻¹ - (aegWeightH δ g gHat k i)⁻¹) (g k)) ≤
      2 * (d : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ := by
  have hstep : ∀ k ∈ Finset.range N,
      diagNormSq (aegWeightS δ g gHat k)
        (diagMul (fun i ↦ (aegWeightS δ g gHat k i)⁻¹ - (aegWeightH δ g gHat k i)⁻¹) (g k)) ≤
        G ^ 2 * (∑ i : Fin d, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i)) / δ ^ 2 := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have heq : diagNormSq (aegWeightS δ g gHat k)
          (diagMul (fun i ↦ (aegWeightS δ g gHat k i)⁻¹ - (aegWeightH δ g gHat k i)⁻¹) (g k)) =
        diagNormSq (aegWeightS δ g gHat k)
          (diagMul (fun i ↦
            (aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) (g k)) := by
      simp only [diagNormSq_apply, diagMul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [heq]
    have h1 := diagNormSq_inv_sub_le hδ (le_aegWeightH δ g gHat k)
      (aegWeightH_le_aegWeightS δ g gHat k) (g k)
    have hg_sq : ‖g k‖ ^ 2 ≤ G ^ 2 := by
      have hgk := hg_bdd k hk_lt
      have hG0 : 0 ≤ G := (norm_nonneg _).trans hgk
      exact sq_le_sq' (by linarith [norm_nonneg (g k)]) hgk
    have hdiff_nn : 0 ≤ ∑ i : Fin d, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (aegWeightH_le_aegWeightS δ g gHat k i)
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg_sq hdiff_nn) (sq_nonneg δ))
  have htel_coord : ∀ i : Fin d,
      ∑ k ∈ Finset.range N, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i) ≤
        aegWeightS δ g gHat (N - 1) i - aegWeightH δ g gHat 0 i := by
    intro i
    have hind : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range m, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i) ≤
          aegWeightS δ g gHat (m - 1) i - aegWeightH δ g gHat 0 i := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        have hstep_n : aegWeightS δ g gHat (n - 1) i ≤ aegWeightH δ g gHat n i := by
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
          simpa [hsub] using aegWeightS_le_aegWeightH_succ δ g gHat (n - 1) i
        simp only [Nat.add_sub_cancel]
        linarith
    exact hind N hN
  have hsum_diff :
      ∑ k ∈ Finset.range N, ∑ i : Fin d, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i) ≤
        2 * (d : ℝ) * δ * (N : ℝ) ^ α := by
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin d, ∑ k ∈ Finset.range N, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i)
          ≤ ∑ i : Fin d, (aegWeightS δ g gHat (N - 1) i - aegWeightH δ g gHat 0 i) :=
            Finset.sum_le_sum fun i _ ↦ htel_coord i
      _ ≤ ∑ _i : Fin d, (2 * δ * (N : ℝ) ^ α) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hc := hcum (N - 1) (Nat.sub_lt hN zero_lt_one) i
            have hNcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by rw [Nat.sub_add_cancel hN]
            rw [hNcast] at hc
            have hH0 : δ ≤ aegWeightH δ g gHat 0 i := le_aegWeightH δ g gHat 0 i
            simp only [aegWeightS_apply]
            linarith
      _ = 2 * (d : ℝ) * δ * (N : ℝ) ^ α := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc
    ∑ k ∈ Finset.range N,
        diagNormSq (aegWeightS δ g gHat k)
          (diagMul (fun i ↦ (aegWeightS δ g gHat k i)⁻¹ - (aegWeightH δ g gHat k i)⁻¹) (g k))
        ≤ ∑ k ∈ Finset.range N,
            G ^ 2 * (∑ i : Fin d, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i)) / δ ^ 2 :=
          Finset.sum_le_sum hstep
    _ = (G ^ 2 / δ ^ 2) *
          ∑ k ∈ Finset.range N,
            ∑ i : Fin d, (aegWeightS δ g gHat k i - aegWeightH δ g gHat k i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    _ ≤ (G ^ 2 / δ ^ 2) * (2 * (d : ℝ) * δ * (N : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hsum_diff (by positivity)
    _ = 2 * (d : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ := by
          field_simp [hδ.ne']

end DeterministicLemmas

/-! ### Coordinatewise Stopping-Time Expected Weighted Noise Bounds -/

section CoordinateNoise

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

private lemma sq_le_sq_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

private lemma stronglyMeasurable_finset_sum {ι : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- One-step predictable weighted coordinate variance bound: for any `ℱ t`-measurable bounded
nonnegative weight `W` and vector `e : E`,
`∫ ω, W ω * ⟪g ω - V (z ω), e⟫_ℝ ^ 2 ∂μ ≤ ∫ ω, W ω * ⟪g ω, e⟫_ℝ ^ 2 ∂μ`. -/
theorem batchOracleEval_weighted_coord_err_sq_le
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {t : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} (hV_cont : Continuous V) {z g : Ω → E} {m : ℕ} {σ G : ℝ}
    (h : BatchOracleEval ℱ t μ V z g m σ G) (e : E)
    {W : Ω → ℝ} (hW_meas : StronglyMeasurable[ℱ t] W)
    (hW_nn : ∀ ω, 0 ≤ W ω) {C : ℝ} (hC : 0 ≤ C) (hW_bdd : ∀ ω, W ω ≤ C) :
    ∫ ω, W ω * ⟪g ω - V (z ω), e⟫_ℝ ^ 2 ∂μ ≤ ∫ ω, W ω * ⟪g ω, e⟫_ℝ ^ 2 ∂μ := by
  have hg_L2 : MemLp g 2 μ :=
    MemLp.of_bound h.g_int.aestronglyMeasurable G (Filter.Eventually.of_forall h.g_bdd)
  have hVz_L2 : MemLp (fun ω ↦ V (z ω)) 2 μ := by
    rw [show (fun ω ↦ V (z ω)) = fun ω ↦ g ω - (g ω - V (z ω)) by ext ω; abel]
    exact hg_L2.sub h.err_L2
  have hVze_meas : StronglyMeasurable[ℱ t] (fun ω ↦ ⟪V (z ω), e⟫_ℝ) :=
    ((innerSL ℝ).flip e).continuous.comp_stronglyMeasurable
      (hV_cont.comp_stronglyMeasurable h.z_meas)
  let u : Ω → E := fun ω ↦ (W ω * ⟪V (z ω), e⟫_ℝ) • e
  have hu_meas : StronglyMeasurable[ℱ t] u := (hW_meas.mul hVze_meas).smul_const e
  have hW_mΩ : AEStronglyMeasurable W μ := (hW_meas.mono (ℱ.le t)).aestronglyMeasurable
  have hu_L2 : MemLp u 2 μ := by
    refine MemLp.mono' (hVz_L2.norm.const_mul (C * ‖e‖ ^ 2))
      (hu_meas.mono (ℱ.le t)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [u, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn ω)]
    calc
      W ω * |⟪V (z ω), e⟫_ℝ| * ‖e‖ ≤ C * (‖V (z ω)‖ * ‖e‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hW_bdd ω) (abs_real_inner_le_norm _ _) (abs_nonneg _) hC) (norm_nonneg e)
      _ = C * ‖e‖ ^ 2 * ‖V (z ω)‖ := by ring
  have hcross0 : ∫ ω, ⟪g ω - V (z ω), u ω⟫_ℝ ∂μ = 0 :=
    h.integral_err_inner_eq_zero hu_meas hu_L2
  have herr_sq_int : Integrable (fun ω ↦ ‖g ω - V (z ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h.err_L2.aestronglyMeasurable).mp h.err_L2
  have hVz_sq_int : Integrable (fun ω ↦ ‖V (z ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hVz_L2.aestronglyMeasurable).mp hVz_L2
  have hint_mul : ∀ {f : Ω → E}, AEStronglyMeasurable f μ →
      Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ → Integrable (fun ω ↦ W ω * ⟪f ω, e⟫_ℝ ^ 2) μ := by
    intro f hfm hf_int
    have haesm : AEStronglyMeasurable (fun ω ↦ W ω * ⟪f ω, e⟫_ℝ ^ 2) μ := by
      rw [show (fun ω ↦ W ω * ⟪f ω, e⟫_ℝ ^ 2) = W * fun ω ↦ ⟪f ω, e⟫_ℝ ^ 2 by ext ω; simp]
      exact hW_mΩ.mul ((((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable hfm).pow 2)
    refine Integrable.mono' (hf_int.const_mul (C * ‖e‖ ^ 2)) haesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW_nn ω) (sq_nonneg _))]
    have hsq : ⟪f ω, e⟫_ℝ ^ 2 ≤ ‖f ω‖ ^ 2 * ‖e‖ ^ 2 := by
      simpa only [mul_pow] using sq_le_sq_of_abs_le (abs_real_inner_le_norm (f ω) e)
    exact (mul_le_mul (hW_bdd ω) hsq (sq_nonneg _) hC).trans_eq (by ring)
  have hint_err := hint_mul h.err_L2.aestronglyMeasurable herr_sq_int
  have hint_Vz := hint_mul hVz_L2.aestronglyMeasurable hVz_sq_int
  have hint_cross : Integrable (fun ω ↦ 2 * ⟪g ω - V (z ω), u ω⟫_ℝ) μ := by
    have hu_sq_int := (memLp_two_iff_integrable_sq_norm hu_L2.aestronglyMeasurable).mp hu_L2
    refine (Integrable.mono' (herr_sq_int.add hu_sq_int)
      (h.err_L2.aestronglyMeasurable.inner hu_L2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).const_mul 2
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm (g ω - V (z ω)) (u ω),
      sq_nonneg (‖g ω - V (z ω)‖ - ‖u ω‖), norm_nonneg (g ω - V (z ω)), norm_nonneg (u ω)]
  have hint_err_Vz : Integrable
      (fun ω ↦ W ω * ⟪g ω - V (z ω), e⟫_ℝ ^ 2 + W ω * ⟪V (z ω), e⟫_ℝ ^ 2) μ := by
    change Integrable ((fun ω ↦ W ω * ⟪g ω - V (z ω), e⟫_ℝ ^ 2) +
      fun ω ↦ W ω * ⟪V (z ω), e⟫_ℝ ^ 2) μ
    exact hint_err.add hint_Vz
  have hid : (fun ω ↦ W ω * ⟪g ω, e⟫_ℝ ^ 2) =
      fun ω ↦ (W ω * ⟪g ω - V (z ω), e⟫_ℝ ^ 2 + W ω * ⟪V (z ω), e⟫_ℝ ^ 2) +
        2 * ⟪g ω - V (z ω), u ω⟫_ℝ := by
    ext ω
    have hge : ⟪g ω, e⟫_ℝ = ⟪g ω - V (z ω), e⟫_ℝ + ⟪V (z ω), e⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    simp only [u, inner_smul_right, hge]; ring
  rw [hid, integral_add hint_err_Vz hint_cross,
    integral_add hint_err hint_Vz, integral_const_mul, hcross0, mul_zero, add_zero]
  have hVz_nn : 0 ≤ ∫ ω, W ω * ⟪V (z ω), e⟫_ℝ ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ mul_nonneg (hW_nn ω) (sq_nonneg _)
  linarith

/-- Coordinatewise stopping-time expected weighted noise bound along any chronological sequence
of `T` stochastic oracle evaluations. -/
theorem sum_integral_coord_noise_weighted_le
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} (hV_cont : Continuous V) {zSeq gSeq : ℕ → Ω → E}
    {m T : ℕ} {σ G δ B : ℝ} (hδ : 0 < δ) (hG : 0 < G)
    {e : E} (he : ‖e‖ ≤ 1)
    (hEval : ∀ t < T, BatchOracleEval ℱ t μ V (zSeq t) (gSeq t) m σ G)
    (hBdd : ∀ ω, Real.sqrt (∑ j ∈ Finset.range T, ⟪gSeq j ω, e⟫_ℝ ^ 2) ≤ B) :
    (∀ t < T, Integrable (fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + Real.sqrt (∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2))) μ) ∧
    ∑ t ∈ Finset.range T, ∫ ω, ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + Real.sqrt (∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2)) ∂μ ≤
      (17 / 16) * G ^ 2 / δ + (21 / 4) * B := by
  let U : ℕ → Ω → ℝ := fun t ω ↦ Real.sqrt (∑ j ∈ Finset.range t, ⟪gSeq j ω, e⟫_ℝ ^ 2)
  have hU_nn : ∀ t ω, 0 ≤ U t ω := fun t ω ↦ Real.sqrt_nonneg _
  have hU_mono : ∀ t ω, U t ω ≤ U (t + 1) ω := by
    intro t ω; refine Real.sqrt_le_sqrt ?_; rw [Finset.sum_range_succ]
    linarith [sq_nonneg ⟪gSeq t ω, e⟫_ℝ]
  have hU_meas : ∀ t ≤ T, StronglyMeasurable[ℱ t] (U t) := by
    intro t ht
    refine Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_finset_sum (Finset.range t) fun j hj ↦ ?_)
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hg_meas := ((hEval j (hj_lt.trans_le ht)).g_meas).mono (ℱ.mono (by omega : j + 1 ≤ t))
    exact (((innerSL ℝ).flip e).continuous.comp_stronglyMeasurable hg_meas).pow 2
  have gx_bdd : ∀ t < T, ∀ ω, ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ G ^ 2 := by
    intro t ht ω
    have hgb : ‖gSeq t ω‖ * ‖e‖ ≤ G := by
      simpa only [mul_one] using mul_le_mul ((hEval t ht).g_bdd ω) he (norm_nonneg e) hG.le
    exact sq_le_sq_of_abs_le ((abs_real_inner_le_norm _ _).trans hgb)
  have herr_e_sq : ∀ t < T, ∀ ω,
      ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 ≤ ‖gSeq t ω - V (zSeq t ω)‖ ^ 2 := fun t _ ω ↦
    sq_le_sq_of_abs_le ((abs_real_inner_le_norm _ _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hint_w_err : ∀ t < T, ∀ {W : Ω → ℝ}, AEStronglyMeasurable W μ →
      (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ δ⁻¹) →
      Integrable (fun ω ↦ W ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ := by
    intro t ht W hWm hWnn hWle
    have herr_sq_int :=
      (memLp_two_iff_integrable_sq_norm (hEval t ht).err_L2.aestronglyMeasurable).mp
        (hEval t ht).err_L2
    have haesm : AEStronglyMeasurable
        (fun ω ↦ W ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ := by
      rw [show (fun ω ↦ W ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) =
          W * fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 by ext ω; simp]
      exact hWm.mul ((((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable
        (hEval t ht).err_L2.aestronglyMeasurable).pow 2)
    refine Integrable.mono' (herr_sq_int.const_mul δ⁻¹) haesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hWnn ω) (sq_nonneg _))]
    exact mul_le_mul (hWle ω) (herr_e_sq t ht ω) (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hint_term : ∀ t < T, Integrable (fun ω ↦ ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 /
      (δ + U (t + 1) ω)) μ := by
    intro t ht
    have hden_m : AEStronglyMeasurable (fun ω ↦ (δ + U (t + 1) ω)⁻¹) μ :=
      (((stronglyMeasurable_const.add
        ((hU_meas (t + 1) (by omega)).mono (ℱ.le (t + 1)))).measurable).inv).stronglyMeasurable
        |>.aestronglyMeasurable
    exact (hint_w_err t ht hden_m (fun ω ↦ inv_nonneg.mpr (by linarith [hU_nn (t + 1) ω]))
      (fun ω ↦ inv_anti₀ hδ (by linarith [hU_nn (t + 1) ω]))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [div_eq_inv_mul])
  refine ⟨hint_term, ?_⟩
  let A : ℕ → Set Ω := fun t ↦ {ω | U t ω < (1 / 4) * G}
  let W₁ : ℕ → Ω → ℝ := fun t ↦ Set.indicator (A t) (fun _ ↦ δ⁻¹)
  let W₂ : ℕ → Ω → ℝ := fun t ↦ Set.indicator (A t)ᶜ (fun ω ↦ (δ + U t ω)⁻¹)
  have hAt_meas : ∀ t ≤ T, MeasurableSet[ℱ t] (A t) := fun t ht ↦
    (hU_meas t ht).measurable measurableSet_Iio
  have hW₁_props : ∀ t < T, StronglyMeasurable[ℱ t] (W₁ t) ∧
      (∀ ω, 0 ≤ W₁ t ω) ∧ (∀ ω, W₁ t ω ≤ δ⁻¹) := fun t ht ↦
    ⟨stronglyMeasurable_const.indicator (hAt_meas t ht.le),
      fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hδ.le) ω,
      fun ω ↦ by by_cases hω : ω ∈ A t <;> simp [W₁, hω, inv_nonneg.mpr hδ.le]⟩
  have hW₂_props : ∀ t < T, StronglyMeasurable[ℱ t] (W₂ t) ∧
      (∀ ω, 0 ≤ W₂ t ω) ∧ (∀ ω, W₂ t ω ≤ δ⁻¹) := by
    intro t ht
    have hinv_m : StronglyMeasurable[ℱ t] (fun ω ↦ (δ + U t ω)⁻¹) :=
      ((stronglyMeasurable_const.add (hU_meas t ht.le)).measurable.inv).stronglyMeasurable
    refine ⟨hinv_m.indicator (hAt_meas t ht.le).compl,
      fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ inv_nonneg.mpr (by linarith [hU_nn t ω'])) ω,
      fun ω ↦ ?_⟩
    by_cases hω : ω ∈ (A t)ᶜ
    · simp only [W₂, hω, Set.indicator_of_mem]; exact inv_anti₀ hδ (by linarith [hU_nn t ω])
    · simp [W₂, hω, inv_nonneg.mpr hδ.le]
  have hstep_le : ∀ t ∈ Finset.range T,
      ∫ ω, ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 / (δ + U (t + 1) ω) ∂μ ≤
        (∫ ω, W₁ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ) +
          (∫ ω, W₂ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    obtain ⟨hW₁_meas, hW₁_nn, hW₁_bdd⟩ := hW₁_props t ht_lt
    obtain ⟨hW₂_meas, hW₂_nn, hW₂_bdd⟩ := hW₂_props t ht_lt
    have hb₁ := batchOracleEval_weighted_coord_err_sq_le hV_cont (hEval t ht_lt) e
      hW₁_meas hW₁_nn (inv_nonneg.mpr hδ.le) hW₁_bdd
    have hb₂ := batchOracleEval_weighted_coord_err_sq_le hV_cont (hEval t ht_lt) e
      hW₂_meas hW₂_nn (inv_nonneg.mpr hδ.le) hW₂_bdd
    have hint_W1 := hint_w_err t ht_lt (hW₁_meas.mono (ℱ.le t)).aestronglyMeasurable
      hW₁_nn hW₁_bdd
    have hint_W2 := hint_w_err t ht_lt (hW₂_meas.mono (ℱ.le t)).aestronglyMeasurable
      hW₂_nn hW₂_bdd
    have hpw : ∀ ω, ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 / (δ + U (t + 1) ω) ≤
        W₁ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 +
          W₂ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 := by
      intro ω; by_cases hω : ω ∈ A t
      · have hnotc : ω ∉ (A t)ᶜ := by simp [hω]
        dsimp only [W₁, W₂]
        rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hnotc, zero_mul, add_zero,
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ hδ (by linarith [hU_nn (t + 1) ω])) (sq_nonneg _)
      · dsimp only [W₁, W₂]
        rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (hω : ω ∈ (A t)ᶜ),
          zero_mul, zero_add, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by linarith [hU_nn t ω]) (by linarith [hU_mono t ω])) (sq_nonneg _)
    have hint_W12 : Integrable (fun ω ↦ W₁ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2 +
        W₂ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ := by
      change Integrable ((fun ω ↦ W₁ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) +
        fun ω ↦ W₂ t ω * ⟪gSeq t ω - V (zSeq t ω), e⟫_ℝ ^ 2) μ
      exact hint_W1.add hint_W2
    have hint_mono := integral_mono (hint_term t ht_lt) hint_W12 hpw
    rw [integral_add hint_W1 hint_W2] at hint_mono; linarith
  have hint_xg : ∀ t < T, ∀ {W : Ω → ℝ}, AEStronglyMeasurable W μ →
      (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ δ⁻¹) →
      Integrable (fun ω ↦ W ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := by
    intro t ht W hWm hWnn hWle
    have haesm : AEStronglyMeasurable (fun ω ↦ W ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := by
      rw [show (fun ω ↦ W ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) =
          W * fun ω ↦ ⟪gSeq t ω, e⟫_ℝ ^ 2 by ext ω; simp]
      exact hWm.mul ((((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable
        (hEval t ht).g_int.aestronglyMeasurable).pow 2)
    refine Integrable.of_bound haesm (δ⁻¹ * G ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hWnn ω) (sq_nonneg _))]
    exact mul_le_mul (hWle ω) (gx_bdd t ht ω) (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hint_xW1 : ∀ t < T, Integrable (fun ω ↦ W₁ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := fun t ht ↦
    hint_xg t ht ((hW₁_props t ht).1.mono (ℱ.le t)).aestronglyMeasurable
      (hW₁_props t ht).2.1 (hW₁_props t ht).2.2
  have hint_xW2 : ∀ t < T, Integrable (fun ω ↦ W₂ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2) μ := fun t ht ↦
    hint_xg t ht ((hW₂_props t ht).1.mono (ℱ.le t)).aestronglyMeasurable
      (hW₂_props t ht).2.1 (hW₂_props t ht).2.2
  have hsum_W1_pw : ∀ ω,
      ∑ t ∈ Finset.range T, W₁ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ (17 / 16) * G ^ 2 / δ := by
    intro ω; classical
    let Sω := (Finset.range T).filter (fun t ↦ U t ω < (1 / 4) * G)
    have hfilter_eq : ∑ t ∈ Finset.range T, W₁ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 =
        δ⁻¹ * ∑ t ∈ Sω, ⟪gSeq t ω, e⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hω : U t ω < (1 / 4) * G
      · dsimp only [W₁]; rw [Set.indicator_of_mem (hω : ω ∈ A t)]; simp only [hω, ↓reduceIte]
      · dsimp only [W₁]; rw [Set.indicator_of_notMem (hω : ω ∉ A t), zero_mul]
        simp only [hω, ↓reduceIte]
    rw [hfilter_eq]
    have hS_bound : ∑ t ∈ Sω, ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ (17 / 16) * G ^ 2 := by
      by_cases hne : Sω.Nonempty
      · let tStar := Sω.max' hne
        have ht_mem : tStar ∈ Sω := Finset.max'_mem Sω hne
        have ht_lt : tStar < T := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
        have hUt_lt : U tStar ω < (1 / 4) * G := (Finset.mem_filter.mp ht_mem).2
        have hsub : Sω ⊆ Finset.range (tStar + 1) := fun t ht ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Sω t ht))
        have hle1 : ∑ t ∈ Sω, ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤
            ∑ t ∈ Finset.range (tStar + 1), ⟪gSeq t ω, e⟫_ℝ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        rw [Finset.sum_range_succ] at hle1
        have hsq_eq : U tStar ω ^ 2 = ∑ j ∈ Finset.range tStar, ⟪gSeq j ω, e⟫_ℝ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hsq_lt : U tStar ω ^ 2 ≤ ((1 / 4) * G) ^ 2 :=
          sq_le_sq' (by linarith [hU_nn tStar ω]) hUt_lt.le
        linarith [gx_bdd tStar ht_lt ω, show ((1 / 4) * G) ^ 2 = (1 / 16) * G ^ 2 by ring]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    exact (mul_le_mul_of_nonneg_left hS_bound (inv_nonneg.mpr hδ.le)).trans_eq (by ring)
  have hsum_W2_pw : ∀ ω,
      ∑ t ∈ Finset.range T, W₂ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ (21 / 4) * B := by
    intro ω
    have hterm_le : ∀ t ∈ Finset.range T,
        W₂ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ (21 / 4) * (U (t + 1) ω - U t ω) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      by_cases hω : ω ∈ (A t)ᶜ
      · have hU_ge : (1 / 4) * G ≤ U t ω := not_lt.mp hω
        have hUt_pos : 0 < U t ω := by linarith
        dsimp only [W₂]; rw [Set.indicator_of_mem hω]
        have hUsq_t : U t ω ^ 2 = ∑ j ∈ Finset.range t, ⟪gSeq j ω, e⟫_ℝ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hUsq_t1 : U (t + 1) ω ^ 2 = ∑ j ∈ Finset.range (t + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hdiff_sq : ⟪gSeq t ω, e⟫_ℝ ^ 2 = U (t + 1) ω ^ 2 - U t ω ^ 2 := by
          rw [hUsq_t1, hUsq_t, Finset.sum_range_succ]; ring
        have hx_le16 : ⟪gSeq t ω, e⟫_ℝ ^ 2 ≤ 16 * U t ω ^ 2 := by
          nlinarith [gx_bdd t ht_lt ω]
        have hUt1_le' : U (t + 1) ω ≤ (17 / 4) * U t ω :=
          (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (U t ω)]) (by positivity)).2
        calc
          (δ + U t ω)⁻¹ * ⟪gSeq t ω, e⟫_ℝ ^ 2
              ≤ (U t ω)⁻¹ * ⟪gSeq t ω, e⟫_ℝ ^ 2 :=
                mul_le_mul_of_nonneg_right (inv_anti₀ hUt_pos (by linarith)) (sq_nonneg _)
          _ = (U (t + 1) ω - U t ω) * ((U (t + 1) ω + U t ω) * (U t ω)⁻¹) := by
                rw [hdiff_sq]; ring
          _ ≤ (U (t + 1) ω - U t ω) * ((21 / 4 * U t ω) * (U t ω)⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hUt_pos.le))
                  (sub_nonneg.mpr (hU_mono t ω))
          _ = (21 / 4) * (U (t + 1) ω - U t ω) := by field_simp [hUt_pos.ne']
      · dsimp only [W₂]; rw [Set.indicator_of_notMem hω, zero_mul]; linarith [hU_mono t ω]
    have hsum := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ U t ω) T,
      show U 0 ω = 0 by simp [U], sub_zero] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (hBdd ω) (by positivity))
  have hint_sum1 : ∑ t ∈ Finset.range T, ∫ ω, W₁ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ ≤
      (17 / 16) * G ^ 2 / δ := by
    rw [← integral_sum_finset (Finset.range T) (fun t ht ↦ hint_xW1 t (Finset.mem_range.mp ht))]
    exact (integral_mono (integrable_sum_finset _ fun t ht ↦ hint_xW1 t (Finset.mem_range.mp ht))
      (integrable_const _) hsum_W1_pw).trans_eq (by simp)
  have hint_sum2 : ∑ t ∈ Finset.range T, ∫ ω, W₂ t ω * ⟪gSeq t ω, e⟫_ℝ ^ 2 ∂μ ≤
      (21 / 4) * B := by
    rw [← integral_sum_finset (Finset.range T) (fun t ht ↦ hint_xW2 t (Finset.mem_range.mp ht))]
    exact (integral_mono (integrable_sum_finset _ fun t ht ↦ hint_xW2 t (Finset.mem_range.mp ht))
      (integrable_const _) hsum_W2_pw).trans_eq (by simp)
  exact (Finset.sum_le_sum hstep_le).trans
    (Finset.sum_add_distrib.trans_le (add_le_add hint_sum1 hint_sum2))

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), f t = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ (fun k ↦ f (2 * k) + f (2 * k + 1)) m, add_assoc]

/-- Paired extragradient coordinate noise bound over `N` outer iterations (`2 * N` evaluations),
exported so both `AEG` and `AEG-DRD` reuse it directly on any coordinate Riesz vector `e`. -/
theorem sum_integral_pair_coord_noise_le
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} (hV_cont : Continuous V) {z zHat g gHat : ℕ → Ω → E}
    {m N : ℕ} {σ G δ B : ℝ} (hδ : 0 < δ) (hG : 0 < G)
    {e : E} (he : ‖e‖ ≤ 1)
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hBdd : ∀ ω, Real.sqrt (∑ j ∈ Finset.range N, ⟪g j ω, e⟫_ℝ ^ 2 +
      ∑ j ∈ Finset.range N, ⟪gHat j ω, e⟫_ℝ ^ 2) ≤ B) :
    (∀ k < N, Integrable (fun ω ↦
      (δ + Real.sqrt (∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
        ∑ j ∈ Finset.range k, ⟪gHat j ω, e⟫_ℝ ^ 2))⁻¹ *
        ⟪g k ω - V (z k ω), e⟫_ℝ ^ 2) μ) ∧
    (∀ k < N, Integrable (fun ω ↦
      (δ + Real.sqrt (∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
        ∑ j ∈ Finset.range (k + 1), ⟪gHat j ω, e⟫_ℝ ^ 2))⁻¹ *
        ⟪gHat k ω - V (zHat (k + 1) ω), e⟫_ℝ ^ 2) μ) ∧
    ∑ k ∈ Finset.range N,
      ((∫ ω, (δ + Real.sqrt (∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
          ∑ j ∈ Finset.range k, ⟪gHat j ω, e⟫_ℝ ^ 2))⁻¹ *
          ⟪g k ω - V (z k ω), e⟫_ℝ ^ 2 ∂μ) +
        (∫ ω, (δ + Real.sqrt (∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
          ∑ j ∈ Finset.range (k + 1), ⟪gHat j ω, e⟫_ℝ ^ 2))⁻¹ *
          ⟪gHat k ω - V (zHat (k + 1) ω), e⟫_ℝ ^ 2 ∂μ)) ≤
      (17 / 16) * G ^ 2 / δ + (21 / 4) * B := by
  let zSeq : ℕ → Ω → E := fun t ↦ if t % 2 = 0 then z (t / 2) else zHat (t / 2 + 1)
  let gSeq : ℕ → Ω → E := fun t ↦ if t % 2 = 0 then g (t / 2) else gHat (t / 2)
  have hz_even : ∀ k, zSeq (2 * k) = z k := fun k ↦ by simp [zSeq, show (2 * k) / 2 = k by omega]
  have hg_even : ∀ k, gSeq (2 * k) = g k := fun k ↦ by simp [gSeq, show (2 * k) / 2 = k by omega]
  have hz_odd : ∀ k, zSeq (2 * k + 1) = zHat (k + 1) := fun k ↦ by
    simp [zSeq, show (2 * k + 1) / 2 = k by omega]
  have hg_odd : ∀ k, gSeq (2 * k + 1) = gHat k := fun k ↦ by
    simp [gSeq, show (2 * k + 1) / 2 = k by omega]
  have hEval : ∀ t < 2 * N, BatchOracleEval ℱ t μ V (zSeq t) (gSeq t) m σ G := by
    intro t ht; by_cases hev : t % 2 = 0
    · rw [show t = 2 * (t / 2) by omega, hz_even, hg_even]; exact hg (t / 2) (by omega)
    · rw [show t = 2 * (t / 2) + 1 by omega, hz_odd, hg_odd]; exact hgHat (t / 2) (by omega)
  have hsum_even : ∀ n ω, ∑ j ∈ Finset.range (2 * n), ⟪gSeq j ω, e⟫_ℝ ^ 2 =
      ∑ j ∈ Finset.range n, ⟪g j ω, e⟫_ℝ ^ 2 + ∑ j ∈ Finset.range n, ⟪gHat j ω, e⟫_ℝ ^ 2 := by
    intro n ω; rw [sum_range_two_mul (fun j ↦ ⟪gSeq j ω, e⟫_ℝ ^ 2) n, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hg_even, hg_odd]
  have hsum_odd : ∀ k ω, ∑ j ∈ Finset.range (2 * k + 1), ⟪gSeq j ω, e⟫_ℝ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
        ∑ j ∈ Finset.range k, ⟪gHat j ω, e⟫_ℝ ^ 2 := by
    intro k ω
    rw [Finset.sum_range_succ, hsum_even k ω, hg_even,
      Finset.sum_range_succ (fun j ↦ ⟪g j ω, e⟫_ℝ ^ 2) k]; ring
  have hsum_post : ∀ k ω, ∑ j ∈ Finset.range (2 * k + 2), ⟪gSeq j ω, e⟫_ℝ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ⟪g j ω, e⟫_ℝ ^ 2 +
        ∑ j ∈ Finset.range (k + 1), ⟪gHat j ω, e⟫_ℝ ^ 2 := fun k ω ↦ by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, hsum_even (k + 1) ω]
  obtain ⟨hint, htot⟩ := sum_integral_coord_noise_weighted_le hV_cont hδ hG he hEval
    (fun ω ↦ by rw [hsum_even N ω]; exact hBdd ω)
  refine ⟨fun k hk ↦ (hint (2 * k) (by omega)).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [hz_even, hg_even, hsum_odd k ω, div_eq_inv_mul]),
    fun k hk ↦ (hint (2 * k + 1) (by omega)).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [hz_odd, hg_odd, show (2 * k + 1) + 1 = 2 * k + 2 by omega, hsum_post k ω,
          div_eq_inv_mul]), ?_⟩
  rw [sum_range_two_mul _ N] at htot
  refine Eq.trans_le (Finset.sum_congr rfl fun k _ ↦ ?_) htot
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hz_even, hg_even, hsum_odd k ω, div_eq_inv_mul])
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [hz_odd, hg_odd, show (2 * k + 1) + 1 = 2 * k + 2 by omega, hsum_post k ω,
        div_eq_inv_mul])

/-- Expected adaptive weighted noise bound for AEG (`sum_integral_aeg_noise_le`, replacing
`lemma-aeg-5` at `main.tex:1012-1014`). -/
theorem sum_integral_aeg_noise_le {d : ℕ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV_cont : Continuous V)
    {z zHat g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m N : ℕ} (hN : 1 ≤ N) {σ G δ α : ℝ} (hδ : 0 < δ) (hG : 0 < G)
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hcum : ∀ k < N, ∀ ω (i : Fin d),
      aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ) ∧
    ∑ k ∈ Finset.range N, ∫ ω,
      (diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) ∂μ ≤
      (17 / 16) * (d : ℝ) * G ^ 2 / δ + (21 / 2) * (d : ℝ) * δ * (N : ℝ) ^ α := by
  have hsingle_inner : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = u i := fun u i ↦ by
    simp [EuclideanSpace.inner_single_right]
  have hsingle_norm : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    intro i
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_eq_sum_sq, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hcoord : ∀ i : Fin d,
      (∀ k < N, Integrable (fun ω ↦
        (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ * (g k ω i - (V (z k ω)) i) ^ 2) μ) ∧
      (∀ k < N, Integrable (fun ω ↦
        (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
          (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2) μ) ∧
      ∑ k ∈ Finset.range N,
        ((∫ ω, (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ *
            (g k ω i - (V (z k ω)) i) ^ 2 ∂μ) +
          (∫ ω, (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
            (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2 ∂μ)) ≤
        (17 / 16) * G ^ 2 / δ + (21 / 2) * δ * (N : ℝ) ^ α := by
    intro i
    have hBdd : ∀ ω,
        Real.sqrt (∑ j ∈ Finset.range N, ⟪g j ω, EuclideanSpace.single i 1⟫_ℝ ^ 2 +
          ∑ j ∈ Finset.range N, ⟪gHat j ω, EuclideanSpace.single i 1⟫_ℝ ^ 2) ≤
        2 * δ * (N : ℝ) ^ α := by
      intro ω
      have hc := hcum (N - 1) (Nat.sub_lt hN zero_lt_one) ω i
      simp only [aegCumNormPost_apply, Nat.sub_add_cancel hN] at hc
      simpa only [hsingle_inner] using hc
    obtain ⟨hp1, hp2, hp3⟩ := sum_integral_pair_coord_noise_le hV_cont hδ hG (hsingle_norm i)
      hg hgHat hBdd
    simp only [hsingle_inner, PiLp.sub_apply] at hp1 hp2 hp3
    refine ⟨fun k hk ↦ by simpa only [aegWeightH_apply, aegCumNormPre_apply] using hp1 k hk,
      fun k hk ↦ by simpa only [aegWeightS_apply, aegCumNormPost_apply] using hp2 k hk, ?_⟩
    rw [show (21 / 4 : ℝ) * (2 * δ * (N : ℝ) ^ α) = (21 / 2) * δ * (N : ℝ) ^ α by ring] at hp3
    simpa only [aegWeightH_apply, aegCumNormPre_apply, aegWeightS_apply,
      aegCumNormPost_apply] using hp3
  have h1_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω))) μ := by
    intro k hk; simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    exact integrable_sum_finset Finset.univ fun i _ ↦ (hcoord i).1 k hk
  have h2_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ := by
    intro k hk; simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    exact integrable_sum_finset Finset.univ fun i _ ↦ (hcoord i).2.1 k hk
  refine ⟨fun k hk ↦ (h1_int k hk).add (h2_int k hk), ?_⟩
  have hswap :
      ∑ k ∈ Finset.range N, ∫ ω,
        (diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
        diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k))
          (gHat k ω - V (zHat (k + 1) ω))) ∂μ =
      ∑ i : Fin d, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ *
            (g k ω i - (V (z k ω)) i) ^ 2 ∂μ) +
          (∫ ω, (aegWeightS δ (g · ω) (gHat · ω) k i)⁻¹ *
            (gHat k ω i - (V (zHat (k + 1) ω)) i) ^ 2 ∂μ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [integral_add (h1_int k hk_lt) (h2_int k hk_lt)]
    simp only [diagNormSq_apply, diagInv_apply, PiLp.sub_apply]
    rw [integral_sum_finset Finset.univ (fun i _ ↦ (hcoord i).1 k hk_lt),
      integral_sum_finset Finset.univ (fun i _ ↦ (hcoord i).2.1 k hk_lt),
      ← Finset.sum_add_distrib]
  rw [hswap]
  exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).2.2).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]; ring)

end CoordinateNoise

/-! ### Unconditional Convergence of Adaptive Extra-Gradient (`thm-aeg`) -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma sum_diagNormSq_inv_diff_le {d N : ℕ} (hN : 1 ≤ N) {δ G : ℝ} (hδ : 0 < δ)
    {g gHat : ℕ → EuclideanSpace ℝ (Fin d)} (hg_bdd : ∀ k < N, ‖g k‖ ≤ G) :
    ∑ k ∈ Finset.range N,
      (diagNormSq (diagInv (aegWeightH δ g gHat k)) (g k) -
        diagNormSq (diagInv (aegWeightS δ g gHat k)) (g k)) ≤
      (d : ℝ) * G ^ 2 / δ := by
  have hcoord_tel : ∀ i : Fin d,
      ∑ k ∈ Finset.range N,
        ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) ≤ δ⁻¹ := by
    intro i
    have hind : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range m,
          ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) ≤
          (aegWeightH δ g gHat 0 i)⁻¹ - (aegWeightS δ g gHat (m - 1) i)⁻¹ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel]
        have hle : aegWeightS δ g gHat (n - 1) i ≤ aegWeightH δ g gHat n i := by
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
          simpa [hsub] using aegWeightS_le_aegWeightH_succ δ g gHat (n - 1) i
        have hpos : 0 < aegWeightS δ g gHat (n - 1) i :=
          lt_of_lt_of_le hδ (le_aegWeightS δ g gHat (n - 1) i)
        have hinv : (aegWeightH δ g gHat n i)⁻¹ ≤ (aegWeightS δ g gHat (n - 1) i)⁻¹ :=
          inv_anti₀ hpos hle
        linarith
    have h1 := hind N hN
    have hS_pos : 0 < aegWeightS δ g gHat (N - 1) i :=
      lt_of_lt_of_le hδ (le_aegWeightS δ g gHat (N - 1) i)
    have hS_inv_nn : 0 ≤ (aegWeightS δ g gHat (N - 1) i)⁻¹ := inv_nonneg.mpr hS_pos.le
    have hH0_inv : (aegWeightH δ g gHat 0 i)⁻¹ ≤ δ⁻¹ :=
      inv_anti₀ hδ (le_aegWeightH δ g gHat 0 i)
    linarith
  have hstep : ∀ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ g gHat k)) (g k) -
        diagNormSq (diagInv (aegWeightS δ g gHat k)) (g k) ≤
      ∑ i : Fin d, ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) * G ^ 2 := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp only [diagNormSq_apply, diagInv_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hH_pos : 0 < aegWeightH δ g gHat k i :=
      lt_of_lt_of_le hδ (le_aegWeightH δ g gHat k i)
    have hinv_ge : 0 ≤ (aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ hH_pos (aegWeightH_le_aegWeightS δ g gHat k i))
    have hgi_le : |g k i| ≤ G :=
      (PiLp.norm_apply_le (g k) i).trans (hg_bdd k hk_lt)
    have hgi_sq : (g k i) ^ 2 ≤ G ^ 2 := sq_le_sq_of_abs_le hgi_le
    calc
      (aegWeightH δ g gHat k i)⁻¹ * (g k i) ^ 2 - (aegWeightS δ g gHat k i)⁻¹ * (g k i) ^ 2
          = ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) * (g k i) ^ 2 := by ring
      _ ≤ ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) * G ^ 2 :=
          mul_le_mul_of_nonneg_left hgi_sq hinv_ge
  calc
    ∑ k ∈ Finset.range N,
        (diagNormSq (diagInv (aegWeightH δ g gHat k)) (g k) -
          diagNormSq (diagInv (aegWeightS δ g gHat k)) (g k))
        ≤ ∑ k ∈ Finset.range N,
            ∑ i : Fin d,
              ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹) * G ^ 2 :=
          Finset.sum_le_sum hstep
    _ = ∑ i : Fin d,
          (∑ k ∈ Finset.range N,
            ((aegWeightH δ g gHat k i)⁻¹ - (aegWeightS δ g gHat k i)⁻¹)) * G ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _i : Fin d, δ⁻¹ * G ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoord_tel i) (sq_nonneg G)
    _ = (d : ℝ) * G ^ 2 / δ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma aeg_per_step_bound {d : ℕ} {δ L η : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    {H S : Fin d → ℝ} (hH : ∀ i, δ ≤ H i) (hHS : ∀ i, H i ≤ S i)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zPrev zHat zNext g gHat : EuclideanSpace ℝ (Fin d)}
    (hHat : zHat = zPrev + η • diagMul (diagInv H) g)
    (hNext : zNext = zPrev + η • diagMul (diagInv S) gHat) :
    diagNormSq (diagInv H) (V zPrev) ≤
      (192 / (71 * η ^ 2)) *
        (diagNormSq S (zPrev - zStar) - diagNormSq S (zNext - zStar)) +
      (693 / 71) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) +
      (6 / 5) * (diagNormSq (diagInv H) g - diagNormSq (diagInv S) g) +
      (4000 / 213) *
        (diagNormSq (diagInv H) (g - V zPrev) + diagNormSq (diagInv S) (gHat - V zHat)) +
      (384 / (71 * η)) * ⟪gHat - V zHat, zHat - zStar⟫_ℝ := by
  have hH_pos : ∀ i, 0 < H i := fun i ↦ lt_of_lt_of_le hδ (hH i)
  have hS_le : ∀ i, δ ≤ S i := fun i ↦ (hH i).trans (hHS i)
  have hS_pos : ∀ i, 0 < S i := fun i ↦ lt_of_lt_of_le hδ (hS_le i)
  have hS_nn : ∀ i, 0 ≤ S i := fun i ↦ (hS_pos i).le
  have hHinv_nn : ∀ i, 0 ≤ diagInv H i := fun i ↦ by
    simp only [diagInv_apply]; exact inv_nonneg.mpr (hH_pos i).le
  have hSinv_nn : ∀ i, 0 ≤ diagInv S i := fun i ↦ by
    simp only [diagInv_apply]; exact inv_nonneg.mpr (hS_pos i).le
  have h1 := lemma_aeg_one (zHat := zHat) hS_pos hmvi hη0.le hNext
  rw [inner_smul_left, RCLike.conj_to_real] at h1
  have hsmul := step_diff_diagNormSq_eq hHat hNext
  have hyp := diagNormSq_add_le hS_nn (show (0 : ℝ) < 2 / 3 by norm_num)
    (diagMul (diagInv S) (gHat - g)) (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)
  rw [diagNormSq_diagMul_inv (fun i ↦ (hS_pos i).ne') (gHat - g),
    (show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num),
    (show (1 : ℝ) + (2 / 3 : ℝ)⁻¹ = 5 / 2 by norm_num)] at hyp
  have hg_split : gHat - g = (V zHat - V zPrev) + ((gHat - V zHat) + -(g - V zPrev)) := by abel
  have hya := diagNormSq_add_le hSinv_nn (show (0 : ℝ) < 3 / 2 by norm_num)
    (V zHat - V zPrev) ((gHat - V zHat) + -(g - V zPrev))
  rw [← hg_split, (show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num),
    (show (1 : ℝ) + (3 / 2 : ℝ)⁻¹ = 5 / 3 by norm_num)] at hya
  have hyr := diagNormSq_add_le hSinv_nn (show (0 : ℝ) < 3 / 2 by norm_num)
    (gHat - V zHat) (-(g - V zPrev))
  rw [diagNormSq_neg, (show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num),
    (show (1 : ℝ) + (3 / 2 : ℝ)⁻¹ = 5 / 3 by norm_num)] at hyr
  have hV_bound := lip_diagNormSq_inv_le hδ hS_le hLip zPrev zHat
  have herr_mono := diagNormSq_inv_mono hH_pos hHS (g - V zPrev)
  have hηL : η ^ 2 * (L ^ 2 / δ ^ 2) ≤ 1 / 16 := by
    have hmul : η * L ≤ δ / 4 := by
      linarith [(le_div_iff₀ (show 0 < 4 * L by positivity)).mp hη]
    have hdiv : η * L / δ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hδ (by norm_num)]; linarith
    have hnn : 0 ≤ η * L / δ := by positivity
    calc
      η ^ 2 * (L ^ 2 / δ ^ 2) = (η * L / δ) ^ 2 := by ring
      _ ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith) hdiv
      _ = 1 / 16 := by norm_num
  have hstep_diff : diagNormSq S (zNext - zHat) ≤
      (25 / 96) * diagNormSq S (zPrev - zHat) +
        η ^ 2 * ((125 / 18) * diagNormSq (diagInv S) (gHat - V zHat) +
          (125 / 27) * diagNormSq (diagInv H) (g - V zPrev) +
          (5 / 2) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)) := by
    have hinner_le : diagNormSq S
          (diagMul (diagInv S) (gHat - g) + diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) ≤
        (25 / 6) * ((L ^ 2 / δ ^ 2) * diagNormSq S (zPrev - zHat)) +
          (125 / 18) * diagNormSq (diagInv S) (gHat - V zHat) +
          (125 / 27) * diagNormSq (diagInv H) (g - V zPrev) +
          (5 / 2) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinner_le (sq_nonneg η)
    rw [← hsmul] at hmul
    have hzz_nn : 0 ≤ diagNormSq S (zPrev - zHat) := diagNormSq_nonneg hS_nn _
    have hr : η ^ 2 * ((25 / 6) * ((L ^ 2 / δ ^ 2) * diagNormSq S (zPrev - zHat))) =
        (25 / 6) * (η ^ 2 * (L ^ 2 / δ ^ 2)) * diagNormSq S (zPrev - zHat) := by ring
    nlinarith
  have h71 : (71 / 96) * diagNormSq S (zPrev - zHat) ≤
      (diagNormSq S (zPrev - zStar) - diagNormSq S (zNext - zStar)) +
        η ^ 2 * ((125 / 18) * diagNormSq (diagInv S) (gHat - V zHat) +
          (125 / 27) * diagNormSq (diagInv H) (g - V zPrev) +
          (5 / 2) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)) +
        2 * η * ⟪gHat - V zHat, zHat - zStar⟫_ℝ := by linarith
  have hzHat_norm : diagNormSq S (zPrev - zHat) =
      η ^ 2 * diagNormSq S (diagMul (diagInv H) g) := by
    have hsub : zPrev - zHat = -(η • diagMul (diagInv H) g) := by rw [hHat]; abel
    rw [hsub, diagNormSq_neg]
    simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hgS_le : diagNormSq (diagInv S) g ≤
      (5 / 3 / η ^ 2) * diagNormSq S (zPrev - zHat) +
        (5 / 2) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) := by
    have hgs : diagMul (diagInv S) g =
        diagMul (diagInv H) g + diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g := by
      ext i; simp only [PiLp.add_apply, diagMul_apply, diagInv_apply]; ring
    have hw := diagNormSq_add_le hS_nn (show (0 : ℝ) < 2 / 3 by norm_num)
      (diagMul (diagInv H) g) (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)
    rw [← hgs, diagNormSq_diagMul_inv (fun i ↦ (hS_pos i).ne') g,
      (show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num),
      (show (1 : ℝ) + (2 / 3 : ℝ)⁻¹ = 5 / 2 by norm_num)] at hw
    have hdiv : diagNormSq S (diagMul (diagInv H) g) =
        (1 / η ^ 2) * diagNormSq S (zPrev - zHat) := by
      rw [hzHat_norm]; field_simp [hη0.ne']
    rw [hdiv] at hw
    linarith [show (5 / 3 : ℝ) * (1 / η ^ 2 * diagNormSq S (zPrev - zHat)) =
      (5 / 3 / η ^ 2) * diagNormSq S (zPrev - zHat) by ring]
  have hVz_le : diagNormSq (diagInv H) (V zPrev) ≤
      (6 / 5) * diagNormSq (diagInv H) g + 6 * diagNormSq (diagInv H) (g - V zPrev) := by
    have hsplit : V zPrev = g + -(g - V zPrev) := by abel
    have hb := diagNormSq_add_le hHinv_nn (show (0 : ℝ) < 1 / 5 by norm_num) g (-(g - V zPrev))
    rw [← hsplit, diagNormSq_neg, (show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num),
      (show (1 : ℝ) + (1 / 5 : ℝ)⁻¹ = 6 by norm_num)] at hb
    exact hb
  have hmul71 := mul_le_mul_of_nonneg_left h71
    (show 0 ≤ (192 : ℝ) / (71 * η ^ 2) by positivity)
  have hscale_lhs : (192 / (71 * η ^ 2)) * ((71 / 96) * diagNormSq S (zPrev - zHat)) =
      (2 / η ^ 2) * diagNormSq S (zPrev - zHat) := by field_simp [hη0.ne']; ring
  have hrhs_expand :
      (192 / (71 * η ^ 2)) *
        ((diagNormSq S (zPrev - zStar) - diagNormSq S (zNext - zStar)) +
          η ^ 2 * ((125 / 18) * diagNormSq (diagInv S) (gHat - V zHat) +
            (125 / 27) * diagNormSq (diagInv H) (g - V zPrev) +
            (5 / 2) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g)) +
          2 * η * ⟪gHat - V zHat, zHat - zStar⟫_ℝ) =
      (192 / (71 * η ^ 2)) *
        (diagNormSq S (zPrev - zStar) - diagNormSq S (zNext - zStar)) +
        (4000 / 213) * diagNormSq (diagInv S) (gHat - V zHat) +
        (8000 / 639) * diagNormSq (diagInv H) (g - V zPrev) +
        (480 / 71) * diagNormSq S (diagMul (fun i ↦ (S i)⁻¹ - (H i)⁻¹) g) +
        (384 / (71 * η)) * ⟪gHat - V zHat, zHat - zStar⟫_ℝ := by
    field_simp [hη0.ne']; ring
  rw [hscale_lhs, hrhs_expand] at hmul71
  have herr_nn : 0 ≤ diagNormSq (diagInv H) (g - V zPrev) := diagNormSq_nonneg hHinv_nn _
  have hm := mul_le_mul_of_nonneg_left hgS_le (show (0 : ℝ) ≤ 6 / 5 by norm_num)
  linarith [show (6 / 5 : ℝ) * ((5 / 3 / η ^ 2) * diagNormSq S (zPrev - zHat)) =
    (2 / η ^ 2) * diagNormSq S (zPrev - zHat) by ring]

/-- Unconditional convergence of Adaptive Extra-Gradient (`thm-aeg`, `main.tex:698-715`) under
standard MVI, Lipschitz continuity, bounded stochastic gradients, bounded iterate distance to
`zStar`, and sublinear cumulative coordinate gradient growth `≤ 2 δ (k + 1)^α` (`0 ≤ α`). -/
theorem thm_aeg {d m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ α η σ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hα0 : 0 ≤ α)
    (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z zHat g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hzHat_step : ∀ k < N, ∀ ω,
      zHat (k + 1) ω = z k ω + η • diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω))
    (hz_step : ∀ k < N, ∀ ω,
      z (k + 1) ω =
        z k ω + η • diagMul (diagInv (aegWeightS δ (g · ω) (gHat · ω) k)) (gHat k ω))
    (hz_bdd : ∀ k ≤ N, ∀ ω, ‖z k ω - zStar‖ ≤ D)
    (hcum : ∀ k < N, ∀ ω (i : Fin d),
      aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (1 / (N : ℝ)) * ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω)) ∂μ ≤
      (16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) /
        (N : ℝ) ^ (1 - α) +
      (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) / (N : ℝ) := by
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]; intro u ε hε
    refine ⟨ε / L, div_pos hε hL, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    exact (hLip v u).trans_lt ((mul_lt_mul_of_pos_left hv hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
  obtain ⟨hint_noise, hnoise_sum⟩ :=
    sum_integral_aeg_noise_le hV_cont hN hδ hG hg hgHat hcum
  have hcoord_sq_sm : ∀ (i : Fin d) {f : Ω → EuclideanSpace ℝ (Fin d)},
      StronglyMeasurable[mΩ] f → StronglyMeasurable[mΩ] (fun ω ↦ (f ω i) ^ 2) := by
    intro i f hfm
    let proj := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have heq : (fun ω ↦ (f ω i) ^ 2) = fun ω ↦ (proj (f ω)) ^ 2 := by
      ext ω
      change (f ω i) ^ 2 = ⟪EuclideanSpace.single i (1 : ℝ), f ω⟫_ℝ ^ 2
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [heq]
    exact
      ((proj.continuous.comp_stronglyMeasurable hfm).measurable.pow_const 2).stronglyMeasurable
  have hint_lhs : Integrable (fun ω ↦ ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω))) μ := by
    refine integrable_sum_finset (Finset.range N) fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp only [diagNormSq_apply, diagInv_apply]
    refine integrable_sum_finset Finset.univ fun i _ ↦ ?_
    have hs1 : StronglyMeasurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), (g j ω i) ^ 2) :=
      stronglyMeasurable_finset_sum _ fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        exact hcoord_sq_sm i ((hg j (by omega)).g_meas.mono (ℱ.le _))
    have hs2 : StronglyMeasurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.range k, (gHat j ω i) ^ 2) :=
      stronglyMeasurable_finset_sum _ fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        exact hcoord_sq_sm i ((hgHat j (by omega)).g_meas.mono (ℱ.le _))
    have hHinv_m : AEStronglyMeasurable
        (fun ω ↦ (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹) μ :=
      ((stronglyMeasurable_const.add
        (Real.continuous_sqrt.comp_stronglyMeasurable (hs1.add hs2))).measurable.inv
        |>.stronglyMeasurable).aestronglyMeasurable
    have hVz_m : AEStronglyMeasurable (fun ω ↦ (V (z k ω) i) ^ 2) μ :=
      (hcoord_sq_sm i (hV_cont.comp_stronglyMeasurable
        ((hg k hk_lt).z_meas.mono (ℱ.le _)))).aestronglyMeasurable
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ * (V (z k ω) i) ^ 2) μ := by
      rw [show (fun ω ↦ (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ * (V (z k ω) i) ^ 2) =
          (fun ω ↦ (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹) *
            fun ω ↦ (V (z k ω) i) ^ 2 by ext ω; simp]
      exact hHinv_m.mul hVz_m
    refine Integrable.of_bound haesm (δ⁻¹ * (L * D) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hHinv_nn : 0 ≤ (aegWeightH δ (g · ω) (gHat · ω) k i)⁻¹ :=
      inv_nonneg.mpr (lt_of_lt_of_le hδ (le_aegWeightH δ (g · ω) (gHat · ω) k i)).le
    rw [Real.norm_of_nonneg (mul_nonneg hHinv_nn (sq_nonneg _))]
    have hVi_le : |V (z k ω) i| ≤ L * D :=
      (PiLp.norm_apply_le (V (z k ω)) i).trans
        ((norm_le_lip_of_isStandardMVI hL.le hLip hmvi (z k ω)).trans
          (mul_le_mul_of_nonneg_left (hz_bdd k hk_lt.le ω) hL.le))
    exact mul_le_mul (inv_anti₀ hδ (le_aegWeightH δ (g · ω) (gHat · ω) k i))
      (sq_le_sq_of_abs_le hVi_le) (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hcross_props : ∀ k < N,
      Integrable (fun ω ↦ ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ) μ ∧
      (∫ ω, ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ ∂μ) = 0 := by
    intro k hk_lt
    have hu_meas : StronglyMeasurable[ℱ (2 * k + 1)] (fun ω ↦ zHat (k + 1) ω - zStar) :=
      (hgHat k hk_lt).z_meas.sub stronglyMeasurable_const
    have hzHat_bdd : ∀ ω, ‖zHat (k + 1) ω - zStar‖ ≤ D + η * (G / δ) := by
      intro ω
      have hsub : zHat (k + 1) ω - zStar =
          (z k ω - zStar) +
            η • diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω) := by
        rw [hzHat_step k hk_lt ω]; abel
      have hstep_le : ‖diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω)‖ ≤
          G / δ := by
        have hsq : ‖diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω)‖ ^ 2 ≤
            (G / δ) ^ 2 := by
          rw [norm_sq_eq_sum_sq]
          calc
            ∑ i : Fin d, (diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω) i) ^ 2
                ≤ ∑ i : Fin d, (δ⁻¹) ^ 2 * (g k ω i) ^ 2 := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [diagMul_apply, diagInv_apply, mul_pow]
                  have hHpos : 0 < aegWeightH δ (g · ω) (gHat · ω) k i :=
                    lt_of_lt_of_le hδ (le_aegWeightH δ (g · ω) (gHat · ω) k i)
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (inv_nonneg.mpr hHpos.le)
                      (inv_anti₀ hδ (le_aegWeightH δ (g · ω) (gHat · ω) k i)) 2) (sq_nonneg _)
            _ = (δ⁻¹) ^ 2 * ‖g k ω‖ ^ 2 := by rw [← Finset.mul_sum, norm_sq_eq_sum_sq]
            _ ≤ (δ⁻¹) ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (g k ω), hG]) ((hg k hk_lt).g_bdd ω))
                (sq_nonneg _)
            _ = (G / δ) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      rw [hsub]
      calc
        ‖(z k ω - zStar) +
            η • diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω)‖
            ≤ ‖z k ω - zStar‖ +
                ‖η • diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω)‖ :=
              norm_add_le _ _
        _ = ‖z k ω - zStar‖ +
              η * ‖diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη0.le]
        _ ≤ D + η * (G / δ) :=
            add_le_add (hz_bdd k hk_lt.le ω) (mul_le_mul_of_nonneg_left hstep_le hη0.le)
    have hu_L2 : MemLp (fun ω ↦ zHat (k + 1) ω - zStar) 2 μ :=
      MemLp.of_bound (hu_meas.mono (ℱ.le _)).aestronglyMeasurable (D + η * (G / δ))
        (Filter.Eventually.of_forall hzHat_bdd)
    have herr_int : Integrable (fun ω ↦ gHat k ω - V (zHat (k + 1) ω)) μ :=
      (hgHat k hk_lt).g_int.sub (hgHat k hk_lt).z_int
    have hcr_int : Integrable
        (fun ω ↦ ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ) μ := by
      refine Integrable.mono' (herr_int.norm.mul_const (D + η * (G / δ)))
        (herr_int.aestronglyMeasurable.inner (hu_meas.mono (ℱ.le _)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hzHat_bdd ω) (norm_nonneg _))
    exact ⟨hcr_int, (hgHat k hk_lt).integral_err_inner_eq_zero hu_meas hu_L2⟩
  let C_det : ℝ :=
    (576 / 71) * ((d : ℝ) * D ^ 2 * δ / η ^ 2) * (N : ℝ) ^ α +
      (1386 / 71) * ((d : ℝ) * G ^ 2 / δ) * (N : ℝ) ^ α +
      (6 / 5) * ((d : ℝ) * G ^ 2 / δ)
  let E_noise : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N,
    (diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      diagNormSq (diagInv (aegWeightS δ (g · ω) (gHat · ω) k)) (gHat k ω - V (zHat (k + 1) ω)))
  let E_cross : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N,
    ⟪gHat k ω - V (zHat (k + 1) ω), zHat (k + 1) ω - zStar⟫_ℝ
  have hpw : ∀ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω)) ≤
      C_det + (4000 / 213) * E_noise ω + (384 / (71 * η)) * E_cross ω := by
    intro ω
    have hstep_sum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) ↦
      aeg_per_step_bound hδ hL hη0 hη
        (le_aegWeightH δ (g · ω) (gHat · ω) k)
        (aegWeightH_le_aegWeightS δ (g · ω) (gHat · ω) k)
        hmvi hLip
        (hzHat_step k (Finset.mem_range.mp hk) ω)
        (hz_step k (Finset.mem_range.mp hk) ω)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep_sum
    have ht1 := lemma_aeg_three_repaired hN hδ hα0 (fun k hk ↦ hz_bdd k hk ω)
      (fun k hk i ↦ hcum k hk ω i)
    have ht2 := lemma_aeg_four hN hδ (fun k hk ↦ (hg k hk).g_bdd ω)
      (fun k hk i ↦ hcum k hk ω i)
    have ht3 := sum_diagNormSq_inv_diff_le hN hδ (gHat := (gHat · ω))
      (fun k hk ↦ (hg k hk).g_bdd ω)
    have hm1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (192 : ℝ) / (71 * η ^ 2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left ht2 (show (0 : ℝ) ≤ 693 / 71 by norm_num)
    have hm3 := mul_le_mul_of_nonneg_left ht3 (show (0 : ℝ) ≤ 6 / 5 by norm_num)
    have hc_eq :
        (192 / (71 * η ^ 2)) * (3 * (d : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α) +
          (693 / 71) * (2 * (d : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ) +
          (6 / 5) * ((d : ℝ) * G ^ 2 / δ) = C_det := by
      dsimp only [C_det]; ring
    dsimp only [E_noise, E_cross]
    rw [Finset.sum_add_distrib]
    linarith
  have hint_E_noise : Integrable E_noise μ :=
    integrable_sum_finset _ fun k hk ↦ hint_noise k (Finset.mem_range.mp hk)
  have hint_E_cross : Integrable E_cross μ :=
    integrable_sum_finset _ fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).1
  have hint_c1 : Integrable (fun ω ↦ (4000 / 213) * E_noise ω) μ := hint_E_noise.const_mul _
  have hint_c2 : Integrable (fun ω ↦ (384 / (71 * η)) * E_cross ω) μ := hint_E_cross.const_mul _
  have hint_ab : Integrable (fun ω ↦ C_det + (4000 / 213) * E_noise ω) μ := by
    change Integrable ((fun _ ↦ C_det) + _) μ; exact (integrable_const C_det).add hint_c1
  have hint_rhs : Integrable
      (fun ω ↦ C_det + (4000 / 213) * E_noise ω + (384 / (71 * η)) * E_cross ω) μ := by
    change Integrable ((fun ω ↦ C_det + (4000 / 213) * E_noise ω) + _) μ
    exact hint_ab.add hint_c2
  have hint_le := integral_mono hint_lhs hint_rhs hpw
  rw [integral_add hint_ab hint_c2, integral_add (integrable_const C_det) hint_c1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_sum_finset _ (fun k hk ↦ hint_noise k (Finset.mem_range.mp hk)),
    integral_sum_finset _ (fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).1),
    Finset.sum_eq_zero (fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).2),
    mul_zero, add_zero] at hint_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hNa_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hN) hα0
  have hNa_pos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have htot_sum : ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω)) ∂μ ≤
      (16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) *
        (N : ℝ) ^ α +
      (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) := by
    have h1 : C_det + (4000 / 213) *
          ((17 / 16) * (d : ℝ) * G ^ 2 / δ + (21 / 2) * (d : ℝ) * δ * (N : ℝ) ^ α) =
        (576 / 71) * ((d : ℝ) * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α) +
          (14000 / 71) * ((d : ℝ) * δ * (N : ℝ) ^ α) +
          (1386 / 71) * ((d : ℝ) * G ^ 2 / δ * (N : ℝ) ^ α) +
          (4250 / 213) * ((d : ℝ) * G ^ 2 / δ) +
          (6 / 5) * ((d : ℝ) * G ^ 2 / δ) := by
      dsimp only [C_det]; ring
    have h2 :
        (16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) *
          (N : ℝ) ^ α +
        (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) =
        16 * ((d : ℝ) * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α) +
          200 * ((d : ℝ) * δ * (N : ℝ) ^ α) +
          40 * ((d : ℝ) * G ^ 2 / δ * (N : ℝ) ^ α) +
          2 * ((d : ℝ) * G ^ 2 / δ) +
          50 * δ * σ ^ 2 / (m : ℝ) := by ring
    have hnoise_mul :=
      mul_le_mul_of_nonneg_left hnoise_sum (show (0 : ℝ) ≤ 4000 / 213 by norm_num)
    have hle1 : ∫ ω, ∑ k ∈ Finset.range N,
        diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω)) ∂μ ≤
        C_det + (4000 / 213) *
          ((17 / 16) * (d : ℝ) * G ^ 2 / δ + (21 / 2) * (d : ℝ) * δ * (N : ℝ) ^ α) :=
      hint_le.trans (add_le_add_right hnoise_mul C_det)
    rw [h1] at hle1
    rw [h2]
    have htA : 0 ≤ (d : ℝ) * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α := by positivity
    have htB : 0 ≤ (d : ℝ) * δ * (N : ℝ) ^ α := by positivity
    have htC : 0 ≤ (d : ℝ) * G ^ 2 / δ * (N : ℝ) ^ α := by positivity
    have htD : 0 ≤ (d : ℝ) * G ^ 2 / δ := by positivity
    have hG_Na : (d : ℝ) * G ^ 2 / δ ≤ (d : ℝ) * G ^ 2 / δ * (N : ℝ) ^ α :=
      le_mul_of_one_le_right htD hNa_ge1
    have hvar_nn : 0 ≤ 50 * δ * σ ^ 2 / (m : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (pow_nonneg hσ 2)) hm_pos.le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left htot_sum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hrpow : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have hrhs_eq :
      (1 / (N : ℝ)) *
        ((16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) *
          (N : ℝ) ^ α +
        (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ)) =
      (16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) /
        (N : ℝ) ^ (1 - α) +
      (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) / (N : ℝ) := by
    let K := 16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ
    change (1 / (N : ℝ)) * (K * (N : ℝ) ^ α +
        (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ)) =
      K / (N : ℝ) ^ (1 - α) +
        (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) / (N : ℝ)
    rw [mul_add, one_div_mul_eq_div, one_div_mul_eq_div]
    congr 1
    exact (congrArg (K * (N : ℝ) ^ α / ·) hrpow.symm).trans
      (mul_div_mul_right K ((N : ℝ) ^ (1 - α)) hNa_pos.ne')
  exact hdiv.trans_eq hrhs_eq

/-- Worst-case `O(N^{-1/2})` convergence corollary of `thm_aeg` under `0 ≤ α ≤ 1 / 2`
(`main.tex:709-714`). -/
theorem thm_aeg_sqrt_rate {d m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ α η σ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z zHat g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hzHat_step : ∀ k < N, ∀ ω,
      zHat (k + 1) ω = z k ω + η • diagMul (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (g k ω))
    (hz_step : ∀ k < N, ∀ ω,
      z (k + 1) ω =
        z k ω + η • diagMul (diagInv (aegWeightS δ (g · ω) (gHat · ω) k)) (gHat k ω))
    (hz_bdd : ∀ k ≤ N, ∀ ω, ‖z k ω - zStar‖ ≤ D)
    (hcum : ∀ k < N, ∀ ω (i : Fin d),
      aegCumNormPost (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (1 / (N : ℝ)) * ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegWeightH δ (g · ω) (gHat · ω) k)) (V (z k ω)) ∂μ ≤
      (16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ) /
        Real.sqrt (N : ℝ) +
      (50 * δ * σ ^ 2 / (m : ℝ) + 2 * G ^ 2 * (d : ℝ) / δ) / (N : ℝ) := by
  have hmain := thm_aeg hm hN hmvi hL hG hD hδ hσ hα0 hη0 hη hLip hg hgHat hzHat_step
    hz_step hz_bdd hcum
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hnum_nn : 0 ≤
      16 * (d : ℝ) * D ^ 2 * δ / η ^ 2 + 200 * (d : ℝ) * δ + 40 * (d : ℝ) * G ^ 2 / δ := by
    positivity
  exact hmain.trans (add_le_add_left (div_le_div_of_nonneg_left hnum_nn hsqrt_pos hsqrt_le) _)

end Convergence

end Papers.arxiv_2109_14213
