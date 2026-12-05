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

public import Papers.arxiv_2109_14213.AEG

/-!
# Adaptive Extra-Gradient with Dual Rate Decay (AEG-DRD) under One-Sided MVI

Formalization of Algorithm 5 (`alg-aeg-dwd`) and Theorem D.3 (`thm-aeg-oneside`, together with its
supporting intermediate lemmas in Appendix D.3) from Dou and Li (`arXiv:2109.14213v1`), *On the
One-sided Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization*.

On the product Euclidean space
`WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))` (total dimension
`d = n₁ + n₂`), outer iteration `k ∈ {0, …, N - 1}` (corresponding to loop index
`k + 1 ∈ {1, …, N}` in Algorithm 5) maintains primal diagonal preconditioners
`A_k, C_k : Fin n₁ → ℝ` and dual diagonal preconditioners `B_k, D_k : Fin n₂ → ℝ`, performs primal
steps with constant step size `η` and dual steps with harmonic decay `η / (k + 1)`. As in
`AEG.lean`, note the 0-indexed vs. 1-indexed alignment between line 7 of Algorithm 5
(`ŝ_{k-1,i} = ‖(g_{0:k-1,i}, ĝ_{1:k,i})‖_2`) and Theorem D.3 (`‖(g_{1:k,i}, ĝ_{1:k,i})‖_2 ≤
2 δ k^α`): after `k + 1` outer evaluations (`k ∈ {0, …, N - 1}`), `aegDrdCumNormPostX` and
`aegDrdCumNormPostY` aggregate `k + 1` evaluations of `g` and `k + 1` evaluations of `ĝ`,
bounded coordinatewise by `2 * δ * ((k + 1 : ℕ) : ℝ) ^ α`.

## Main declarations

- `aegDrdCumNormPreX`, `aegDrdCumNormPostX`, `aegDrdCumNormPreY`, `aegDrdCumNormPostY`,
  `aegDrdWeightA`, `aegDrdWeightB`, `aegDrdWeightC`, `aegDrdWeightD`: primal and dual cumulative
  coordinate norms and block preconditioners `A_k, B_k, C_k, D_k` of Algorithm 5 (`alg-aeg-dwd`).
- `lemma_aeg_oneside_one`, `lemma_aeg_oneside_two`: primal weighted three-point inequality
  (`lemma-aeg-oneside-1`) and primal extragradient step-difference bound (`lemma-aeg-oneside-2`).
- `lemma_aeg_oneside_three_repaired`, `lemma_aeg_oneside_four`, `lemma_aeg_oneside_dual_sum`:
  repaired primal telescoping bound (`≤ 3 d D² δ N^α` for `lemma-aeg-oneside-3`), primal
  preconditioner-shift bound, and dual rate-decay step-norm sum (`main.tex:1179-1187`).
- `sum_integral_aeg_drd_noise_le`: coordinatewise stopping-time expected block-weighted noise
  bound on `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))`.
- `thm_aeg_oneside`, `thm_aeg_oneside_sqrt_rate`: unconditional one-sided convergence guarantees
  for AEG-DRD (`thm-aeg-oneside`) with the exact published constants `(16, 200, 40, 24, 50)` and
  worst-case `O(N^{-1/2})` rate under `0 ≤ α ≤ 1 / 2`.

## Source correspondence

- `main.tex:719-735` (``): `aegDrdCumNormPreX`, `aegDrdCumNormPostX`,
  `aegDrdCumNormPreY`, `aegDrdCumNormPostY`, `aegDrdWeightA`, `aegDrdWeightB`, `aegDrdWeightC`,
  `aegDrdWeightD`.
- `main.tex:738-756` (``): `thm_aeg_oneside`, `thm_aeg_oneside_sqrt_rate`.
- `main.tex:1049-1051` (``): `lemma_aeg_oneside_one`.
- `main.tex:1085-1092` (``): `lemma_aeg_oneside_two`.
- `main.tex:1155-1158`: `sum_integral_aeg_drd_noise_le`, `lemma_aeg_oneside_four`.
- `main.tex:1161-1163` (``): `lemma_aeg_oneside_three_repaired`.
- `main.tex:1179-1187`: `lemma_aeg_oneside_dual_sum`.

## Formalization notes

In `arXiv:2109.14213v1`, Lemma D.10 (``, `main.tex:1161-1163`) bounds
`\mathrm{tr}(C_{N-1}) < \mathrm{tr}(S_{N-1}) ≤ 2 d δ N^α`, omitting the `δ I` summand in
`S_{N-1} = δ I + \mathrm{diag}(ŝ_{N-1})` (the same omission documented for Lemma D.5 in
`README.md` Formalization Notes §4 and `counterexample_lemma_aeg_3` in `Errata.lean`). Using
`1 ≤ (N : ℝ) ^ α` for `1 ≤ N` and `0 ≤ α` yields `≤ 3 d D^2 δ N^α`
(`lemma_aeg_oneside_three_repaired`, and similarly a factor `3` in `lemma_aeg_oneside_dual_sum`);
combined with `sum_integral_aeg_drd_noise_le` and tightened rational Young parameters,
`thm-aeg-oneside` holds verbatim with its exact published constants.
-/

public section

namespace Papers.arxiv_2109_14213

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Block Preconditioner Weights for AEG-DRD (`alg-aeg-dwd`) -/

section AEGDRDWeights

variable {n₁ n₂ : ℕ}

/-- Pre-step primal cumulative coordinate `ℓ₂` norm `s_{k,i}^x` (`i : Fin n₁`) in Algorithm 5. -/
noncomputable def aegDrdCumNormPreX
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : ℝ :=
  aegCumNormPre (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i

theorem aegDrdCumNormPreX_def
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdCumNormPreX g gHat k i =
      aegCumNormPre (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i := by
  unfold aegDrdCumNormPreX; rfl

@[simp, grind =] theorem aegDrdCumNormPreX_apply
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdCumNormPreX g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), ((g j).fst i) ^ 2 +
        ∑ j ∈ Finset.range k, ((gHat j).fst i) ^ 2) := by
  rw [aegDrdCumNormPreX_def, aegCumNormPre_apply]

/-- Post-step primal cumulative coordinate `ℓ₂` norm `ŝ_{k,i}^x` (`i : Fin n₁`) in
Algorithm 5. -/
noncomputable def aegDrdCumNormPostX
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : ℝ :=
  aegCumNormPost (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i

theorem aegDrdCumNormPostX_def
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdCumNormPostX g gHat k i =
      aegCumNormPost (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i := by
  unfold aegDrdCumNormPostX; rfl

@[simp, grind =] theorem aegDrdCumNormPostX_apply
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdCumNormPostX g gHat k i =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), ((g j).fst i) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), ((gHat j).fst i) ^ 2) := by
  rw [aegDrdCumNormPostX_def, aegCumNormPost_apply]

/-- Pre-step dual cumulative coordinate `ℓ₂` norm `s_{k,l}^y` (`l : Fin n₂`) in Algorithm 5. -/
noncomputable def aegDrdCumNormPreY
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : ℝ :=
  aegCumNormPre (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l

theorem aegDrdCumNormPreY_def
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdCumNormPreY g gHat k l =
      aegCumNormPre (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l := by
  unfold aegDrdCumNormPreY; rfl

@[simp, grind =] theorem aegDrdCumNormPreY_apply
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdCumNormPreY g gHat k l =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), ((g j).snd l) ^ 2 +
        ∑ j ∈ Finset.range k, ((gHat j).snd l) ^ 2) := by
  rw [aegDrdCumNormPreY_def, aegCumNormPre_apply]

/-- Post-step dual cumulative coordinate `ℓ₂` norm `ŝ_{k,l}^y` (`l : Fin n₂`) in Algorithm 5. -/
noncomputable def aegDrdCumNormPostY
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : ℝ :=
  aegCumNormPost (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l

theorem aegDrdCumNormPostY_def
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdCumNormPostY g gHat k l =
      aegCumNormPost (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l := by
  unfold aegDrdCumNormPostY; rfl

@[simp, grind =] theorem aegDrdCumNormPostY_apply
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdCumNormPostY g gHat k l =
      Real.sqrt (∑ j ∈ Finset.range (k + 1), ((g j).snd l) ^ 2 +
        ∑ j ∈ Finset.range (k + 1), ((gHat j).snd l) ^ 2) := by
  rw [aegDrdCumNormPostY_def, aegCumNormPost_apply]

/-- Primal shadow-step diagonal weight `A_k = δ I + \mathrm{diag}(s_k^x)` in Algorithm 5. -/
noncomputable def aegDrdWeightA (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : ℝ :=
  aegWeightH δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i

theorem aegDrdWeightA_def (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdWeightA δ g gHat k i =
      aegWeightH δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i := by
  unfold aegDrdWeightA; rfl

@[simp, grind =] theorem aegDrdWeightA_apply (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdWeightA δ g gHat k i = δ + aegDrdCumNormPreX g gHat k i := by
  rw [aegDrdWeightA_def, aegWeightH_apply, aegDrdCumNormPreX_def]

/-- Dual shadow-step diagonal weight `B_k = δ I + \mathrm{diag}(s_k^y)` in Algorithm 5. -/
noncomputable def aegDrdWeightB (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : ℝ :=
  aegWeightH δ (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l

theorem aegDrdWeightB_def (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdWeightB δ g gHat k l =
      aegWeightH δ (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l := by
  unfold aegDrdWeightB; rfl

@[simp, grind =] theorem aegDrdWeightB_apply (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdWeightB δ g gHat k l = δ + aegDrdCumNormPreY g gHat k l := by
  rw [aegDrdWeightB_def, aegWeightH_apply, aegDrdCumNormPreY_def]

/-- Primal real-step diagonal weight `C_k = δ I + \mathrm{diag}(ŝ_k^x)` in Algorithm 5. -/
noncomputable def aegDrdWeightC (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : ℝ :=
  aegWeightS δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i

theorem aegDrdWeightC_def (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdWeightC δ g gHat k i =
      aegWeightS δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k i := by
  unfold aegDrdWeightC; rfl

@[simp, grind =] theorem aegDrdWeightC_apply (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) :
    aegDrdWeightC δ g gHat k i = δ + aegDrdCumNormPostX g gHat k i := by
  rw [aegDrdWeightC_def, aegWeightS_apply, aegDrdCumNormPostX_def]

/-- Dual real-step diagonal weight `D_k = δ I + \mathrm{diag}(ŝ_k^y)` in Algorithm 5. -/
noncomputable def aegDrdWeightD (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : ℝ :=
  aegWeightS δ (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l

theorem aegDrdWeightD_def (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdWeightD δ g gHat k l =
      aegWeightS δ (fun j ↦ (g j).snd) (fun j ↦ (gHat j).snd) k l := by
  unfold aegDrdWeightD; rfl

@[simp, grind =] theorem aegDrdWeightD_apply (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) :
    aegDrdWeightD δ g gHat k l = δ + aegDrdCumNormPostY g gHat k l := by
  rw [aegDrdWeightD_def, aegWeightS_apply, aegDrdCumNormPostY_def]

theorem le_aegDrdWeightA (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : δ ≤ aegDrdWeightA δ g gHat k i := le_aegWeightH δ _ _ k i

theorem le_aegDrdWeightB (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : δ ≤ aegDrdWeightB δ g gHat k l := le_aegWeightH δ _ _ k l

theorem le_aegDrdWeightC (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : δ ≤ aegDrdWeightC δ g gHat k i := le_aegWeightS δ _ _ k i

theorem le_aegDrdWeightD (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : δ ≤ aegDrdWeightD δ g gHat k l := le_aegWeightS δ _ _ k l

theorem aegDrdWeightA_le_C (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : aegDrdWeightA δ g gHat k i ≤ aegDrdWeightC δ g gHat k i :=
  aegWeightH_le_aegWeightS δ _ _ k i

theorem aegDrdWeightB_le_D (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : aegDrdWeightB δ g gHat k l ≤ aegDrdWeightD δ g gHat k l :=
  aegWeightH_le_aegWeightS δ _ _ k l

theorem aegDrdWeightC_le_A_succ (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : aegDrdWeightC δ g gHat k i ≤ aegDrdWeightA δ g gHat (k + 1) i :=
  aegWeightS_le_aegWeightH_succ δ _ _ k i

theorem aegDrdWeightD_le_B_succ (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : aegDrdWeightD δ g gHat k l ≤ aegDrdWeightB δ g gHat (k + 1) l :=
  aegWeightS_le_aegWeightH_succ δ _ _ k l

theorem aegDrdWeightC_mono (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (i : Fin n₁) : aegDrdWeightC δ g gHat k i ≤ aegDrdWeightC δ g gHat (k + 1) i :=
  aegWeightS_mono δ _ _ k i

theorem aegDrdWeightD_mono (δ : ℝ)
    (g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    (k : ℕ) (l : Fin n₂) : aegDrdWeightD δ g gHat k l ≤ aegDrdWeightD δ g gHat (k + 1) l :=
  aegWeightS_mono δ _ _ k l

end AEGDRDWeights

/-! ### Deterministic One-Sided Extragradient Lemmas (`main.tex:1049-1187`) -/

section DeterministicLemmas

variable {n₁ n₂ : ℕ}

private lemma diagNormSq_neg_drd {d : ℕ} (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (-u) = diagNormSq w u := by
  simp only [diagNormSq_apply, PiLp.neg_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma sq_le_sq_of_abs_le_drd {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

private lemma norm_fst_le_prod_norm
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [prod_norm_sq_eq]; linarith [sq_nonneg ‖z.snd‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

private lemma norm_snd_le_prod_norm
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [prod_norm_sq_eq]; linarith [sq_nonneg ‖z.fst‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

/-- Primal one-step weighted three-point inequality for AEG-DRD (`lemma-aeg-oneside-1`,
`main.tex:1049-1051`) under one-sided MVI at `zStar`. -/
theorem lemma_aeg_oneside_one {C : Fin n₁ → ℝ} (hC : ∀ i, 0 < C i)
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {zPrev zHat zNext gHat :
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {η : ℝ} (hη : 0 ≤ η)
    (hx_step : zNext.fst = zPrev.fst + η • diagMul (diagInv C) gHat.fst) :
    diagNormSq C (zNext.fst - zStar.fst) ≤
      diagNormSq C (zPrev.fst - zStar.fst) - diagNormSq C (zPrev.fst - zHat.fst) +
        diagNormSq C (zNext.fst - zHat.fst) +
        2 * ⟪η • (gHat.fst - (V zHat).fst), zHat.fst - zStar.fst⟫_ℝ := by
  have h3 := three_point_diag_update_eq (fun i ↦ (hC i).ne')
    zPrev.fst zHat.fst zNext.fst zStar.fst gHat.fst η hx_step
  have hsymm : diagNormSq C (zHat.fst - zNext.fst) = diagNormSq C (zNext.fst - zHat.fst) := by
    simp only [diagNormSq_apply, PiLp.sub_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hmvi_hat : ⟪(V zHat).fst, zHat.fst - zStar.fst⟫_ℝ ≤ 0 := isOneSidedMVI_iff.mp hmvi zHat
  have hdecomp : 2 * η * ⟪gHat.fst, zHat.fst - zStar.fst⟫_ℝ =
      2 * η * ⟪(V zHat).fst, zHat.fst - zStar.fst⟫_ℝ +
        2 * ⟪η • (gHat.fst - (V zHat).fst), zHat.fst - zStar.fst⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    conv_lhs => rw [show gHat.fst = (V zHat).fst + (gHat.fst - (V zHat).fst) by abel,
      inner_add_left]
    ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hη) hmvi_hat]

private lemma lip_primal_diagNormSq_inv_le {δ L : ℝ} (hδ : 0 < δ)
    {C : Fin n₁ → ℝ} {D_w : Fin n₂ → ℝ}
    (hC_le : ∀ i, δ ≤ C i) (hD_le : ∀ l, δ ≤ D_w l)
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    (zPrev zHat : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    diagNormSq (diagInv C) ((V zHat).fst - (V zPrev).fst) ≤
      (L ^ 2 / δ ^ 2) *
        (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)) := by
  have hl : ‖(V zHat).fst - (V zPrev).fst‖ ≤ L * ‖zPrev - zHat‖ := by
    have h1 : ‖(V zHat - V zPrev).fst‖ ≤ ‖V zHat - V zPrev‖ :=
      norm_fst_le_prod_norm (V zHat - V zPrev)
    have h2 := hLip zHat zPrev; rw [norm_sub_rev zHat zPrev] at h2
    exact h1.trans h2
  have hlip_sq : ‖(V zHat).fst - (V zPrev).fst‖ ^ 2 ≤ L ^ 2 * ‖zPrev - zHat‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow L _ 2)
  have hprod_le : ‖zPrev - zHat‖ ^ 2 ≤
      (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)) / δ := by
    rw [le_div_iff₀' hδ, prod_norm_sq_eq]
    have hx := mul_norm_sq_le_diagNormSq hC_le (zPrev.fst - zHat.fst)
    have hy := mul_norm_sq_le_diagNormSq hD_le (zPrev.snd - zHat.snd)
    change δ * (‖zPrev.fst - zHat.fst‖ ^ 2 + ‖zPrev.snd - zHat.snd‖ ^ 2) ≤ _
    linarith
  calc
    diagNormSq (diagInv C) ((V zHat).fst - (V zPrev).fst)
        ≤ ‖(V zHat).fst - (V zPrev).fst‖ ^ 2 / δ :=
          diagNormSq_inv_le_div hδ hC_le ((V zHat).fst - (V zPrev).fst)
    _ ≤ (L ^ 2 *
          ((diagNormSq C (zPrev.fst - zHat.fst) +
            diagNormSq D_w (zPrev.snd - zHat.snd)) / δ)) / δ :=
          div_le_div_of_nonneg_right
            (hlip_sq.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg L))) hδ.le
    _ = (L ^ 2 / δ ^ 2) *
          (diagNormSq C (zPrev.fst - zHat.fst) +
            diagNormSq D_w (zPrev.snd - zHat.snd)) := by ring

private lemma primal_step_diff_diagNormSq_eq {η : ℝ} {A C : Fin n₁ → ℝ}
    {xPrev xHat xNext gx gHatx : EuclideanSpace ℝ (Fin n₁)}
    (hxHat : xHat = xPrev + η • diagMul (diagInv A) gx)
    (hxNext : xNext = xPrev + η • diagMul (diagInv C) gHatx) :
    diagNormSq C (xNext - xHat) =
      η ^ 2 * diagNormSq C
        (diagMul (diagInv C) (gHatx - gx) + diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) gx) := by
  have hdiff : xNext - xHat =
      η • (diagMul (diagInv C) (gHatx - gx) + diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) gx) := by
    ext i; simp only [hxNext, hxHat, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMul_apply, diagInv_apply]; ring
  rw [hdiff]; simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Primal extragradient step-difference bound for AEG-DRD (`lemma-aeg-oneside-2`,
`main.tex:1085-1092`). -/
theorem lemma_aeg_oneside_two {δ L η : ℝ} (hδ : 0 < δ)
    {A C : Fin n₁ → ℝ} {B D_w : Fin n₂ → ℝ}
    (hA : ∀ i, δ ≤ A i) (hAC : ∀ i, A i ≤ C i)
    (hB : ∀ l, δ ≤ B l) (hBD : ∀ l, B l ≤ D_w l)
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zPrev zHat zNext g gHat :
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hxHat : zHat.fst = zPrev.fst + η • diagMul (diagInv A) g.fst)
    (hxNext : zNext.fst = zPrev.fst + η • diagMul (diagInv C) gHat.fst) :
    diagNormSq C (zNext.fst - zHat.fst) ≤
      (6 * η ^ 2 * L ^ 2 / δ ^ 2) *
        (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)) +
      6 * η ^ 2 *
        (blockDiagNormSq (diagInv A) (diagInv B) (g - V zPrev) +
          blockDiagNormSq (diagInv C) (diagInv D_w) (gHat - V zHat)) +
      2 * η ^ 2 * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) := by
  have hA_pos : ∀ i, 0 < A i := fun i ↦ lt_of_lt_of_le hδ (hA i)
  have hC_le : ∀ i, δ ≤ C i := fun i ↦ (hA i).trans (hAC i)
  have hC_pos : ∀ i, 0 < C i := fun i ↦ lt_of_lt_of_le hδ (hC_le i)
  have hB_pos : ∀ l, 0 < B l := fun l ↦ lt_of_lt_of_le hδ (hB l)
  have hD_le : ∀ l, δ ≤ D_w l := fun l ↦ (hB l).trans (hBD l)
  have hD_pos : ∀ l, 0 < D_w l := fun l ↦ lt_of_lt_of_le hδ (hD_le l)
  have h1 := diagNormSq_add_le_two (fun i ↦ (hC_pos i).le)
    (diagMul (diagInv C) (gHat.fst - g.fst)) (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)
  rw [diagNormSq_diagMul_inv (fun i ↦ (hC_pos i).ne') (gHat.fst - g.fst)] at h1
  have hg_split : gHat.fst - g.fst =
      ((V zHat).fst - (V zPrev).fst) + (gHat.fst - (V zHat).fst) + -(g.fst - (V zPrev).fst) := by
    abel
  have h2 := diagNormSq_add3_le_three (w := diagInv C)
    (fun i ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hC_pos i).le)
    ((V zHat).fst - (V zPrev).fst) (gHat.fst - (V zHat).fst) (-(g.fst - (V zPrev).fst))
  rw [← hg_split, diagNormSq_neg_drd] at h2
  have hV_bound := lip_primal_diagNormSq_inv_le hδ hC_le hD_le hLip zPrev zHat
  have herr_mono := diagNormSq_inv_mono hA_pos hAC (g.fst - (V zPrev).fst)
  have hy_err1 : 0 ≤ diagNormSq (diagInv B) ((g - V zPrev).snd) :=
    diagNormSq_nonneg (fun l ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hB_pos l).le) _
  have hy_err2 : 0 ≤ diagNormSq (diagInv D_w) ((gHat - V zHat).snd) :=
    diagNormSq_nonneg (fun l ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hD_pos l).le) _
  rw [primal_step_diff_diagNormSq_eq hxHat hxNext]
  have hcomb : diagNormSq C
        (diagMul (diagInv C) (gHat.fst - g.fst) +
          diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) ≤
      6 * (L ^ 2 / δ ^ 2 *
        (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd))) +
      6 * (blockDiagNormSq (diagInv A) (diagInv B) (g - V zPrev) +
        blockDiagNormSq (diagInv C) (diagInv D_w) (gHat - V zHat)) +
      2 * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) := by
    simp only [blockDiagNormSq_apply]
    change _ ≤ _ + 6 * ((diagNormSq (diagInv A) (g.fst - (V zPrev).fst) + _) +
      (diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) + _)) + _
    linarith
  exact (mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)).trans_eq (by ring)

/-- Repaired primal telescoping trajectory bound (`lemma-aeg-oneside-3`, `main.tex:1161-1163`),
accounting for the `δ I` trace term via `1 ≤ (N : ℝ) ^ α`. -/
theorem lemma_aeg_oneside_three_repaired {N : ℕ} (hN : 1 ≤ N) {δ D α : ℝ}
    (hδ : 0 < δ) (hα : 0 ≤ α)
    {z g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hz_bdd : ∀ k ≤ N, ‖z k - zStar‖ ≤ D)
    (hcumX : ∀ k < N, ∀ i : Fin n₁,
      aegDrdCumNormPostX g gHat k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    ∑ k ∈ Finset.range N,
      (diagNormSq (aegDrdWeightC δ g gHat k) ((z k).fst - zStar.fst) -
        diagNormSq (aegDrdWeightC δ g gHat k) ((z (k + 1)).fst - zStar.fst)) ≤
      3 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α := by
  have hx_bdd : ∀ k ≤ N, ‖(z k).fst - zStar.fst‖ ≤ D := fun k hk ↦
    (norm_fst_le_prod_norm (z k - zStar)).trans (hz_bdd k hk)
  have hbase := lemma_aeg_three_repaired hN hδ hα
    (z := fun j ↦ (z j).fst) (g := fun j ↦ (g j).fst) (gHat := fun j ↦ (gHat j).fst)
    hx_bdd (fun k hk i ↦ by simpa only [aegDrdCumNormPostX_def] using hcumX k hk i)
  have hn_le : (n₁ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n₁ n₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hNa_nn : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos hN_pos α).le
  have hfac_nn : 0 ≤ 3 * D ^ 2 * δ * (N : ℝ) ^ α := by positivity
  have hC_eq : ∀ k, aegDrdWeightC δ g gHat k =
      aegWeightS δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k :=
    fun k ↦ funext (aegDrdWeightC_def δ g gHat k)
  calc
    ∑ k ∈ Finset.range N,
        (diagNormSq (aegDrdWeightC δ g gHat k) ((z k).fst - zStar.fst) -
          diagNormSq (aegDrdWeightC δ g gHat k) ((z (k + 1)).fst - zStar.fst))
        ≤ (n₁ : ℝ) * (3 * D ^ 2 * δ * (N : ℝ) ^ α) := by
          simp_rw [hC_eq]; linarith
    _ ≤ ((n₁ + n₂ : ℕ) : ℝ) * (3 * D ^ 2 * δ * (N : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right hn_le hfac_nn
    _ = 3 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α := by ring

/-- Primal preconditioner-shift sum bound for AEG-DRD (`main.tex:1158`), inherited from
`lemma_aeg_four` on the primal block `Fin n₁`. -/
theorem lemma_aeg_oneside_four {N : ℕ} (hN : 1 ≤ N) {δ G α : ℝ} (hδ : 0 < δ)
    {g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg_bdd : ∀ k < N, ‖g k‖ ≤ G)
    (hcumX : ∀ k < N, ∀ i : Fin n₁,
      aegDrdCumNormPostX g gHat k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    ∑ k ∈ Finset.range N,
      diagNormSq (aegDrdWeightC δ g gHat k)
        (diagMul (fun i ↦ (aegDrdWeightC δ g gHat k i)⁻¹ - (aegDrdWeightA δ g gHat k i)⁻¹)
          (g k).fst) ≤
      2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ := by
  have hgx_bdd : ∀ k < N, ‖(g k).fst‖ ≤ G := fun k hk ↦
    (norm_fst_le_prod_norm (g k)).trans (hg_bdd k hk)
  have hbase := lemma_aeg_four hN hδ (g := fun j ↦ (g j).fst) (gHat := fun j ↦ (gHat j).fst)
    hgx_bdd (fun k hk i ↦ by simpa only [aegDrdCumNormPostX_def] using hcumX k hk i)
  have hn_le : (n₁ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n₁ n₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hNa_nn : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos hN_pos α).le
  have hfac_nn : 0 ≤ 2 * G ^ 2 * (N : ℝ) ^ α / δ := by positivity
  have hC_eq : ∀ k, aegDrdWeightC δ g gHat k =
      aegWeightS δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k :=
    fun k ↦ funext (aegDrdWeightC_def δ g gHat k)
  have hA_eq : ∀ k, aegDrdWeightA δ g gHat k =
      aegWeightH δ (fun j ↦ (g j).fst) (fun j ↦ (gHat j).fst) k :=
    fun k ↦ funext (aegDrdWeightA_def δ g gHat k)
  calc
    ∑ k ∈ Finset.range N,
        diagNormSq (aegDrdWeightC δ g gHat k)
          (diagMul (fun i ↦ (aegDrdWeightC δ g gHat k i)⁻¹ - (aegDrdWeightA δ g gHat k i)⁻¹)
            (g k).fst)
        ≤ (n₁ : ℝ) * (2 * G ^ 2 * (N : ℝ) ^ α / δ) := by
          simp_rw [hC_eq, hA_eq]
          exact hbase.trans_eq (by ring)
    _ ≤ ((n₁ + n₂ : ℕ) : ℝ) * (2 * G ^ 2 * (N : ℝ) ^ α / δ) :=
          mul_le_mul_of_nonneg_right hn_le hfac_nn
    _ = 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ := by ring

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ t ∈ Finset.Icc 1 n, f t := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Dual step-norm sum bound under `η / (k + 1)` rate decay and `0 ≤ α ≤ 1 / 2`
(`main.tex:1179-1187`), using `∑_{t=1}^N t^{α - 2} ≤ ∑_{t=1}^N t^{-3/2} ≤ 3`. -/
theorem lemma_aeg_oneside_dual_sum {N : ℕ} {δ G η α : ℝ}
    (hδ : 0 < δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {z zHat g gHat : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg_bdd : ∀ k < N, ‖g k‖ ≤ G)
    (hyHat_step : ∀ k < N,
      (zHat (k + 1)).snd =
        (z k).snd +
          (η / ((k + 1 : ℕ) : ℝ)) • diagMul (diagInv (aegDrdWeightB δ g gHat k)) (g k).snd)
    (hcumY : ∀ k < N, ∀ l : Fin n₂,
      aegDrdCumNormPostY g gHat k l ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    ∑ k ∈ Finset.range N,
      diagNormSq (aegDrdWeightD δ g gHat k) ((z k).snd - (zHat (k + 1)).snd) ≤
      9 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ := by
  have hn2_le : (n₂ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n₂ n₁
  have hstep : ∀ k ∈ Finset.range N,
      diagNormSq (aegDrdWeightD δ g gHat k) ((z k).snd - (zHat (k + 1)).snd) ≤
        (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) *
          ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have ht1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have ht_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one ht1
    have hta_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ α := Real.one_le_rpow ht1 hα0
    have hta_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ α := (Real.rpow_pos_of_pos ht_pos α).le
    have hsub : (z k).snd - (zHat (k + 1)).snd =
        -((η / ((k + 1 : ℕ) : ℝ)) • diagMul (diagInv (aegDrdWeightB δ g gHat k)) (g k).snd) := by
      rw [hyHat_step k hk_lt]; abel
    rw [hsub, diagNormSq_neg_drd]
    have hnorm_eq :
        diagNormSq (aegDrdWeightD δ g gHat k)
            ((η / ((k + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (aegDrdWeightB δ g gHat k)) (g k).snd) =
          (η ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) *
            ∑ l : Fin n₂,
              aegDrdWeightD δ g gHat k l *
                ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 * ((g k).snd l) ^ 2 := by
      simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    rw [hnorm_eq]
    have hcoord_sum :
        ∑ l : Fin n₂,
            aegDrdWeightD δ g gHat k l *
              ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 * ((g k).snd l) ^ 2 ≤
          ((n₁ + n₂ : ℕ) : ℝ) * ((3 * G ^ 2 / δ) * ((k + 1 : ℕ) : ℝ) ^ α) := by
      calc
        ∑ l : Fin n₂,
            aegDrdWeightD δ g gHat k l *
              ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 * ((g k).snd l) ^ 2
            ≤ ∑ _l : Fin n₂, (3 * G ^ 2 / δ) * ((k + 1 : ℕ) : ℝ) ^ α := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hDl : aegDrdWeightD δ g gHat k l ≤ 3 * δ * ((k + 1 : ℕ) : ℝ) ^ α := by
                have hc := hcumY k hk_lt l
                rw [aegDrdWeightD_apply]; nlinarith
              have hBpos : 0 < aegDrdWeightB δ g gHat k l :=
                lt_of_lt_of_le hδ (le_aegDrdWeightB δ g gHat k l)
              have hBinv_sq : ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 ≤ (δ⁻¹) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hBpos.le)
                  (inv_anti₀ hδ (le_aegDrdWeightB δ g gHat k l)) 2
              have hgl_abs : |(g k).snd l| ≤ G :=
                (PiLp.norm_apply_le (g k).snd l).trans
                  ((norm_snd_le_prod_norm (g k)).trans (hg_bdd k hk_lt))
              have hgl_sq : ((g k).snd l) ^ 2 ≤ G ^ 2 := sq_le_sq_of_abs_le_drd hgl_abs
              have hprod1 : aegDrdWeightD δ g gHat k l *
                    ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 ≤
                  (3 * δ * ((k + 1 : ℕ) : ℝ) ^ α) * (δ⁻¹) ^ 2 :=
                mul_le_mul hDl hBinv_sq (sq_nonneg _) (by positivity)
              exact (mul_le_mul hprod1 hgl_sq (sq_nonneg _) (by positivity)).trans_eq
                (by field_simp [hδ.ne'])
        _ = (n₂ : ℝ) * ((3 * G ^ 2 / δ) * ((k + 1 : ℕ) : ℝ) ^ α) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n₁ + n₂ : ℕ) : ℝ) * ((3 * G ^ 2 / δ) * ((k + 1 : ℕ) : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_right hn2_le (by positivity)
    have hrpow_le : ((k + 1 : ℕ) : ℝ) ^ α / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_two ((k + 1 : ℕ) : ℝ), ← Real.rpow_sub ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc
      (η ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) *
          ∑ l : Fin n₂,
            aegDrdWeightD δ g gHat k l *
              ((aegDrdWeightB δ g gHat k l)⁻¹) ^ 2 * ((g k).snd l) ^ 2
          ≤ (η ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) *
              (((n₁ + n₂ : ℕ) : ℝ) * ((3 * G ^ 2 / δ) * ((k + 1 : ℕ) : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left hcoord_sum (by positivity)
      _ = (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) *
            (((k + 1 : ℕ) : ℝ) ^ α / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) *
            ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  calc
    ∑ k ∈ Finset.range N,
        diagNormSq (aegDrdWeightD δ g gHat k) ((z k).snd - (zHat (k + 1)).snd)
        ≤ ∑ k ∈ Finset.range N,
            (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) *
              ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum hstep
    _ = (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) *
          ∑ t ∈ Finset.Icc 1 N, (t : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Finset.mul_sum,
            sum_range_succ_eq_sum_Icc (fun t : ℕ ↦ (t : ℝ) ^ (-(3 / 2 : ℝ))) N]
    _ ≤ (3 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) * 3 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_rpow_neg_three_halves_le_three N) (by positivity)
    _ = 9 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ := by ring

end DeterministicLemmas

/-! ### Expected Block-Weighted Noise Bound & Convergence of AEG-DRD (`thm-aeg-oneside`) -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_finset_sum_drd {ι : Type*} {m : MeasurableSpace Ω}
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

private lemma integrable_sum_finset_drd {ι : Type*} {μ : Measure Ω}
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

private lemma integral_sum_finset_drd {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_sum_finset_drd s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Expected adaptive block-weighted noise bound for AEG-DRD (`main.tex:1155`), summing
`sum_integral_pair_coord_noise_le` over the `n₁` primal and `n₂` dual coordinates. -/
theorem sum_integral_aeg_drd_noise_le {n₁ n₂ : ℕ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hV_cont : Continuous V)
    {z zHat g gHat :
      ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {m N : ℕ} (hN : 1 ≤ N) {σ G δ α : ℝ} (hδ : 0 < δ) (hG : 0 < G)
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hcumX : ∀ k < N, ∀ ω (i : Fin n₁),
      aegDrdCumNormPostX (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α)
    (hcumY : ∀ k < N, ∀ ω (l : Fin n₂),
      aegDrdCumNormPostY (g · ω) (gHat · ω) k l ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (∀ k < N, Integrable (fun ω ↦
      blockDiagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      blockDiagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ) ∧
    ∑ k ∈ Finset.range N, ∫ ω,
      (blockDiagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      blockDiagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) ∂μ ≤
      (17 / 16) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ +
        (21 / 2) * ((n₁ + n₂ : ℕ) : ℝ) * δ * (N : ℝ) ^ α := by
  let eX : Fin n₁ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    fun i ↦ WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), 0)
  let eY : Fin n₂ → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    fun l ↦ WithLp.toLp 2 (0, EuclideanSpace.single l (1 : ℝ))
  have heX_inner : ∀ u i, ⟪u, eX i⟫_ℝ = u.fst i := fun u i ↦ by
    rw [WithLp.prod_inner_apply]
    change ⟪u.fst, EuclideanSpace.single i (1 : ℝ)⟫_ℝ + ⟪u.snd, 0⟫_ℝ = u.fst i
    simp [EuclideanSpace.inner_single_right]
  have heY_inner : ∀ u l, ⟪u, eY l⟫_ℝ = u.snd l := fun u l ↦ by
    rw [WithLp.prod_inner_apply]
    change ⟪u.fst, 0⟫_ℝ + ⟪u.snd, EuclideanSpace.single l (1 : ℝ)⟫_ℝ = u.snd l
    simp [EuclideanSpace.inner_single_right]
  have heX_norm : ∀ i : Fin n₁, ‖eX i‖ ≤ 1 := by
    intro i
    have hsq : ‖eX i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [prod_norm_sq_eq]
      change ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 +
        ‖(0 : EuclideanSpace ℝ (Fin n₂))‖ ^ 2 ≤ 1 ^ 2
      rw [norm_zero, norm_sq_eq_sum_sq,
        Finset.sum_eq_single i (fun r _ hri ↦ by simp [hri])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have heY_norm : ∀ l : Fin n₂, ‖eY l‖ ≤ 1 := by
    intro l
    have hsq : ‖eY l‖ ^ 2 ≤ 1 ^ 2 := by
      rw [prod_norm_sq_eq]
      change ‖(0 : EuclideanSpace ℝ (Fin n₁))‖ ^ 2 +
        ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 ≤ 1 ^ 2
      rw [norm_zero, norm_sq_eq_sum_sq,
        Finset.sum_eq_single l (fun r _ hrl ↦ by simp [hrl])
          (fun hl ↦ False.elim (hl (Finset.mem_univ l)))]
      simp
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hcoordX : ∀ i : Fin n₁,
      (∀ k < N, Integrable (fun ω ↦
        (aegDrdWeightA δ (g · ω) (gHat · ω) k i)⁻¹ *
          ((g k ω).fst i - (V (z k ω)).fst i) ^ 2) μ) ∧
      (∀ k < N, Integrable (fun ω ↦
        (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ *
          ((gHat k ω).fst i - (V (zHat (k + 1) ω)).fst i) ^ 2) μ) ∧
      ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightA δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((g k ω).fst i - (V (z k ω)).fst i) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((gHat k ω).fst i - (V (zHat (k + 1) ω)).fst i) ^ 2 ∂μ)) ≤
        (17 / 16) * G ^ 2 / δ + (21 / 2) * δ * (N : ℝ) ^ α := by
    intro i
    have hBdd : ∀ ω,
        Real.sqrt (∑ j ∈ Finset.range N, ⟪g j ω, eX i⟫_ℝ ^ 2 +
          ∑ j ∈ Finset.range N, ⟪gHat j ω, eX i⟫_ℝ ^ 2) ≤
        2 * δ * (N : ℝ) ^ α := by
      intro ω
      have hc := hcumX (N - 1) (Nat.sub_lt hN zero_lt_one) ω i
      simp only [aegDrdCumNormPostX_apply, Nat.sub_add_cancel hN] at hc
      simpa only [heX_inner] using hc
    obtain ⟨hp1, hp2, hp3⟩ := sum_integral_pair_coord_noise_le hV_cont hδ hG (heX_norm i)
      hg hgHat hBdd
    simp only [heX_inner] at hp1 hp2 hp3
    have hsub1 : ∀ k ω, (g k ω - V (z k ω)).fst i = (g k ω).fst i - (V (z k ω)).fst i :=
      fun _ _ ↦ rfl
    have hsub2 : ∀ k ω, (gHat k ω - V (zHat (k + 1) ω)).fst i =
        (gHat k ω).fst i - (V (zHat (k + 1) ω)).fst i := fun _ _ ↦ rfl
    simp only [hsub1, hsub2] at hp1 hp2 hp3
    refine ⟨fun k hk ↦ by
        simpa only [aegDrdWeightA_apply, aegDrdCumNormPreX_apply] using hp1 k hk,
      fun k hk ↦ by simpa only [aegDrdWeightC_apply, aegDrdCumNormPostX_apply] using hp2 k hk, ?_⟩
    rw [show (21 / 4 : ℝ) * (2 * δ * (N : ℝ) ^ α) = (21 / 2) * δ * (N : ℝ) ^ α by ring] at hp3
    simpa only [aegDrdWeightA_apply, aegDrdCumNormPreX_apply, aegDrdWeightC_apply,
      aegDrdCumNormPostX_apply] using hp3
  have hcoordY : ∀ l : Fin n₂,
      (∀ k < N, Integrable (fun ω ↦
        (aegDrdWeightB δ (g · ω) (gHat · ω) k l)⁻¹ *
          ((g k ω).snd l - (V (z k ω)).snd l) ^ 2) μ) ∧
      (∀ k < N, Integrable (fun ω ↦
        (aegDrdWeightD δ (g · ω) (gHat · ω) k l)⁻¹ *
          ((gHat k ω).snd l - (V (zHat (k + 1) ω)).snd l) ^ 2) μ) ∧
      ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightB δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((g k ω).snd l - (V (z k ω)).snd l) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightD δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((gHat k ω).snd l - (V (zHat (k + 1) ω)).snd l) ^ 2 ∂μ)) ≤
        (17 / 16) * G ^ 2 / δ + (21 / 2) * δ * (N : ℝ) ^ α := by
    intro l
    have hBdd : ∀ ω,
        Real.sqrt (∑ j ∈ Finset.range N, ⟪g j ω, eY l⟫_ℝ ^ 2 +
          ∑ j ∈ Finset.range N, ⟪gHat j ω, eY l⟫_ℝ ^ 2) ≤
        2 * δ * (N : ℝ) ^ α := by
      intro ω
      have hc := hcumY (N - 1) (Nat.sub_lt hN zero_lt_one) ω l
      simp only [aegDrdCumNormPostY_apply, Nat.sub_add_cancel hN] at hc
      simpa only [heY_inner] using hc
    obtain ⟨hp1, hp2, hp3⟩ := sum_integral_pair_coord_noise_le hV_cont hδ hG (heY_norm l)
      hg hgHat hBdd
    simp only [heY_inner] at hp1 hp2 hp3
    have hsub1 : ∀ k ω, (g k ω - V (z k ω)).snd l = (g k ω).snd l - (V (z k ω)).snd l :=
      fun _ _ ↦ rfl
    have hsub2 : ∀ k ω, (gHat k ω - V (zHat (k + 1) ω)).snd l =
        (gHat k ω).snd l - (V (zHat (k + 1) ω)).snd l := fun _ _ ↦ rfl
    simp only [hsub1, hsub2] at hp1 hp2 hp3
    refine ⟨fun k hk ↦ by
        simpa only [aegDrdWeightB_apply, aegDrdCumNormPreY_apply] using hp1 k hk,
      fun k hk ↦ by simpa only [aegDrdWeightD_apply, aegDrdCumNormPostY_apply] using hp2 k hk, ?_⟩
    rw [show (21 / 4 : ℝ) * (2 * δ * (N : ℝ) ^ α) = (21 / 2) * δ * (N : ℝ) ^ α by ring] at hp3
    simpa only [aegDrdWeightB_apply, aegDrdCumNormPreY_apply, aegDrdWeightD_apply,
      aegDrdCumNormPostY_apply] using hp3
  have hfst_sub : ∀ (u v : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
      (i : Fin n₁), (u - v).fst i = u.fst i - v.fst i := fun _ _ _ ↦ rfl
  have hsnd_sub : ∀ (u v : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
      (l : Fin n₂), (u - v).snd l = u.snd l - v.snd l := fun _ _ _ ↦ rfl
  have hA_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
        ((g k ω - V (z k ω)).fst)) μ := fun k hk ↦ by
    simp only [diagNormSq_apply, diagInv_apply, hfst_sub]
    exact integrable_sum_finset_drd Finset.univ fun i _ ↦ (hcoordX i).1 k hk
  have hB_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k))
        ((g k ω - V (z k ω)).snd)) μ := fun k hk ↦ by
    simp only [diagNormSq_apply, diagInv_apply, hsnd_sub]
    exact integrable_sum_finset_drd Finset.univ fun l _ ↦ (hcoordY l).1 k hk
  have hC_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
        ((gHat k ω - V (zHat (k + 1) ω)).fst)) μ := fun k hk ↦ by
    simp only [diagNormSq_apply, diagInv_apply, hfst_sub]
    exact integrable_sum_finset_drd Finset.univ fun i _ ↦ (hcoordX i).2.1 k hk
  have hD_int : ∀ k < N, Integrable (fun ω ↦
      diagNormSq (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
        ((gHat k ω - V (zHat (k + 1) ω)).snd)) μ := fun k hk ↦ by
    simp only [diagNormSq_apply, diagInv_apply, hsnd_sub]
    exact integrable_sum_finset_drd Finset.univ fun l _ ↦ (hcoordY l).2.1 k hk
  have hAB_int : ∀ k < N, Integrable (fun ω ↦
      blockDiagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω))) μ := fun k hk ↦ by
    simp only [blockDiagNormSq_apply]; exact (hA_int k hk).add (hB_int k hk)
  have hCD_int : ∀ k < N, Integrable (fun ω ↦
      blockDiagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω))) μ := fun k hk ↦ by
    simp only [blockDiagNormSq_apply]; exact (hC_int k hk).add (hD_int k hk)
  refine ⟨fun k hk ↦ (hAB_int k hk).add (hCD_int k hk), ?_⟩
  have hsplit_sum :
      ∑ k ∈ Finset.range N, ∫ ω,
        (blockDiagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
          (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
        blockDiagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
          (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
          (gHat k ω - V (zHat (k + 1) ω))) ∂μ =
      (∑ i : Fin n₁, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightA δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((g k ω).fst i - (V (z k ω)).fst i) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((gHat k ω).fst i - (V (zHat (k + 1) ω)).fst i) ^ 2 ∂μ))) +
      (∑ l : Fin n₂, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightB δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((g k ω).snd l - (V (z k ω)).snd l) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightD δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((gHat k ω).snd l - (V (zHat (k + 1) ω)).snd l) ^ 2 ∂μ))) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N),
      Finset.sum_comm (s := Finset.univ) (t := Finset.range N), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [integral_add (hAB_int k hk_lt) (hCD_int k hk_lt)]
    simp only [blockDiagNormSq_apply]
    rw [integral_add (hA_int k hk_lt) (hB_int k hk_lt),
      integral_add (hC_int k hk_lt) (hD_int k hk_lt)]
    simp only [diagNormSq_apply, diagInv_apply, hfst_sub, hsnd_sub]
    rw [integral_sum_finset_drd Finset.univ (fun i _ ↦ (hcoordX i).1 k hk_lt),
      integral_sum_finset_drd Finset.univ (fun l _ ↦ (hcoordY l).1 k hk_lt),
      integral_sum_finset_drd Finset.univ (fun i _ ↦ (hcoordX i).2.1 k hk_lt),
      integral_sum_finset_drd Finset.univ (fun l _ ↦ (hcoordY l).2.1 k hk_lt),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [hsplit_sum]
  have hX_le :
      ∑ i : Fin n₁, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightA δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((g k ω).fst i - (V (z k ω)).fst i) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ *
            ((gHat k ω).fst i - (V (zHat (k + 1) ω)).fst i) ^ 2 ∂μ)) ≤
      (n₁ : ℝ) * ((17 / 16) * G ^ 2 / δ + (21 / 2) * δ * (N : ℝ) ^ α) :=
    (Finset.sum_le_sum fun i _ ↦ (hcoordX i).2.2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hY_le :
      ∑ l : Fin n₂, ∑ k ∈ Finset.range N,
        ((∫ ω, (aegDrdWeightB δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((g k ω).snd l - (V (z k ω)).snd l) ^ 2 ∂μ) +
          (∫ ω, (aegDrdWeightD δ (g · ω) (gHat · ω) k l)⁻¹ *
            ((gHat k ω).snd l - (V (zHat (k + 1) ω)).snd l) ^ 2 ∂μ)) ≤
      (n₂ : ℝ) * ((17 / 16) * G ^ 2 / δ + (21 / 2) * δ * (N : ℝ) ^ α) :=
    (Finset.sum_le_sum fun l _ ↦ (hcoordY l).2.2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  exact (add_le_add hX_le hY_le).trans_eq (by rw [Nat.cast_add]; ring)

private lemma aeg_drd_per_step_bound {n₁ n₂ : ℕ} {δ L η : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    {A C : Fin n₁ → ℝ} {B D_w : Fin n₂ → ℝ}
    (hA : ∀ i, δ ≤ A i) (hAC : ∀ i, A i ≤ C i)
    (hB : ∀ l, δ ≤ B l) (hBD : ∀ l, B l ≤ D_w l)
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {zPrev zHat zNext g gHat :
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hxHat : zHat.fst = zPrev.fst + η • diagMul (diagInv A) g.fst)
    (hxNext : zNext.fst = zPrev.fst + η • diagMul (diagInv C) gHat.fst) :
    diagNormSq (diagInv C) ((V zPrev).fst) ≤
      (192 / (71 * η ^ 2)) *
        (diagNormSq C (zPrev.fst - zStar.fst) - diagNormSq C (zNext.fst - zStar.fst)) +
      (50 / (71 * η ^ 2)) * diagNormSq D_w (zPrev.snd - zHat.snd) +
      (693 / 71) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) +
      (4000 / 213) *
        (blockDiagNormSq (diagInv A) (diagInv B) (g - V zPrev) +
          blockDiagNormSq (diagInv C) (diagInv D_w) (gHat - V zHat)) +
      (384 / (71 * η)) * ⟪gHat.fst - (V zHat).fst, zHat.fst - zStar.fst⟫_ℝ := by
  have hA_pos : ∀ i, 0 < A i := fun i ↦ lt_of_lt_of_le hδ (hA i)
  have hC_le : ∀ i, δ ≤ C i := fun i ↦ (hA i).trans (hAC i)
  have hC_pos : ∀ i, 0 < C i := fun i ↦ lt_of_lt_of_le hδ (hC_le i)
  have hC_nn : ∀ i, 0 ≤ C i := fun i ↦ (hC_pos i).le
  have hB_pos : ∀ l, 0 < B l := fun l ↦ lt_of_lt_of_le hδ (hB l)
  have hD_le : ∀ l, δ ≤ D_w l := fun l ↦ (hB l).trans (hBD l)
  have hD_pos : ∀ l, 0 < D_w l := fun l ↦ lt_of_lt_of_le hδ (hD_le l)
  have hD_nn : ∀ l, 0 ≤ D_w l := fun l ↦ (hD_pos l).le
  have hCinv_nn : ∀ i, 0 ≤ diagInv C i := fun i ↦ by
    simp only [diagInv_apply]; exact inv_nonneg.mpr (hC_pos i).le
  have hAinv_nn : ∀ i, 0 ≤ diagInv A i := fun i ↦ by
    simp only [diagInv_apply]; exact inv_nonneg.mpr (hA_pos i).le
  have h1 := lemma_aeg_oneside_one (zHat := zHat) hC_pos hmvi hη0.le hxNext
  rw [inner_smul_left, RCLike.conj_to_real] at h1
  have hsmul := primal_step_diff_diagNormSq_eq hxHat hxNext
  have hyp := diagNormSq_add_le hC_nn (show (0 : ℝ) < 2 / 3 by norm_num)
    (diagMul (diagInv C) (gHat.fst - g.fst)) (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)
  rw [diagNormSq_diagMul_inv (fun i ↦ (hC_pos i).ne') (gHat.fst - g.fst),
    (show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num),
    (show (1 : ℝ) + (2 / 3 : ℝ)⁻¹ = 5 / 2 by norm_num)] at hyp
  have hg_split : gHat.fst - g.fst =
      ((V zHat).fst - (V zPrev).fst) +
        ((gHat.fst - (V zHat).fst) + -(g.fst - (V zPrev).fst)) := by abel
  have hya := diagNormSq_add_le hCinv_nn (show (0 : ℝ) < 3 / 2 by norm_num)
    ((V zHat).fst - (V zPrev).fst) ((gHat.fst - (V zHat).fst) + -(g.fst - (V zPrev).fst))
  rw [← hg_split, (show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num),
    (show (1 : ℝ) + (3 / 2 : ℝ)⁻¹ = 5 / 3 by norm_num)] at hya
  have hyr := diagNormSq_add_le hCinv_nn (show (0 : ℝ) < 3 / 2 by norm_num)
    (gHat.fst - (V zHat).fst) (-(g.fst - (V zPrev).fst))
  rw [diagNormSq_neg_drd, (show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num),
    (show (1 : ℝ) + (3 / 2 : ℝ)⁻¹ = 5 / 3 by norm_num)] at hyr
  have hV_bound := lip_primal_diagNormSq_inv_le hδ hC_le hD_le hLip zPrev zHat
  have herr_mono := diagNormSq_inv_mono hA_pos hAC (g.fst - (V zPrev).fst)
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
  have hstep_diff : diagNormSq C (zNext.fst - zHat.fst) ≤
      (25 / 96) *
        (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)) +
      η ^ 2 * ((125 / 18) * diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) +
        (125 / 27) * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) +
        (5 / 2) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)) := by
    have hinner_le : diagNormSq C
          (diagMul (diagInv C) (gHat.fst - g.fst) +
            diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) ≤
        (25 / 6) * ((L ^ 2 / δ ^ 2) *
          (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd))) +
          (125 / 18) * diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) +
          (125 / 27) * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) +
          (5 / 2) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinner_le (sq_nonneg η)
    rw [← hsmul] at hmul
    have hzz_nn : 0 ≤ diagNormSq C (zPrev.fst - zHat.fst) +
        diagNormSq D_w (zPrev.snd - zHat.snd) :=
      add_nonneg (diagNormSq_nonneg hC_nn _) (diagNormSq_nonneg hD_nn _)
    have hr : η ^ 2 * ((25 / 6) * ((L ^ 2 / δ ^ 2) *
          (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)))) =
        (25 / 6) * (η ^ 2 * (L ^ 2 / δ ^ 2)) *
          (diagNormSq C (zPrev.fst - zHat.fst) + diagNormSq D_w (zPrev.snd - zHat.snd)) := by ring
    nlinarith
  have h71 : (71 / 96) * diagNormSq C (zPrev.fst - zHat.fst) ≤
      (diagNormSq C (zPrev.fst - zStar.fst) - diagNormSq C (zNext.fst - zStar.fst)) +
        (25 / 96) * diagNormSq D_w (zPrev.snd - zHat.snd) +
        η ^ 2 * ((125 / 18) * diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) +
          (125 / 27) * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) +
          (5 / 2) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)) +
        2 * η * ⟪gHat.fst - (V zHat).fst, zHat.fst - zStar.fst⟫_ℝ := by linarith
  have hxHat_norm : diagNormSq C (zPrev.fst - zHat.fst) =
      η ^ 2 * diagNormSq C (diagMul (diagInv A) g.fst) := by
    have hsub : zPrev.fst - zHat.fst = -(η • diagMul (diagInv A) g.fst) := by
      rw [hxHat]; abel
    rw [hsub, diagNormSq_neg_drd]
    simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hgC_le : diagNormSq (diagInv C) g.fst ≤
      (5 / 3 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst) +
        (5 / 2) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) := by
    have hgs : diagMul (diagInv C) g.fst =
        diagMul (diagInv A) g.fst + diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst := by
      ext i; simp only [PiLp.add_apply, diagMul_apply, diagInv_apply]; ring
    have hw := diagNormSq_add_le hC_nn (show (0 : ℝ) < 2 / 3 by norm_num)
      (diagMul (diagInv A) g.fst) (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)
    rw [← hgs, diagNormSq_diagMul_inv (fun i ↦ (hC_pos i).ne') g.fst,
      (show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num),
      (show (1 : ℝ) + (2 / 3 : ℝ)⁻¹ = 5 / 2 by norm_num)] at hw
    have hdiv : diagNormSq C (diagMul (diagInv A) g.fst) =
        (1 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst) := by
      rw [hxHat_norm]; field_simp [hη0.ne']
    rw [hdiv] at hw
    linarith [show (5 / 3 : ℝ) * (1 / η ^ 2 * diagNormSq C (zPrev.fst - zHat.fst)) =
      (5 / 3 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst) by ring]
  have hVx_le : diagNormSq (diagInv C) ((V zPrev).fst) ≤
      (6 / 5) * diagNormSq (diagInv C) g.fst +
        6 * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) := by
    have hsplit : (V zPrev).fst = g.fst + -(g.fst - (V zPrev).fst) := by abel
    have hb := diagNormSq_add_le hCinv_nn (show (0 : ℝ) < 1 / 5 by norm_num)
      g.fst (-(g.fst - (V zPrev).fst))
    rw [← hsplit, diagNormSq_neg_drd, (show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num),
      (show (1 : ℝ) + (1 / 5 : ℝ)⁻¹ = 6 by norm_num)] at hb
    linarith
  have hmul71 := mul_le_mul_of_nonneg_left h71
    (show 0 ≤ (192 : ℝ) / (71 * η ^ 2) by positivity)
  have hscale_lhs : (192 / (71 * η ^ 2)) * ((71 / 96) * diagNormSq C (zPrev.fst - zHat.fst)) =
      (2 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst) := by field_simp [hη0.ne']; ring
  have hrhs_expand :
      (192 / (71 * η ^ 2)) *
        ((diagNormSq C (zPrev.fst - zStar.fst) - diagNormSq C (zNext.fst - zStar.fst)) +
          (25 / 96) * diagNormSq D_w (zPrev.snd - zHat.snd) +
          η ^ 2 * ((125 / 18) * diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) +
            (125 / 27) * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) +
            (5 / 2) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst)) +
          2 * η * ⟪gHat.fst - (V zHat).fst, zHat.fst - zStar.fst⟫_ℝ) =
      (192 / (71 * η ^ 2)) *
        (diagNormSq C (zPrev.fst - zStar.fst) - diagNormSq C (zNext.fst - zStar.fst)) +
        (50 / (71 * η ^ 2)) * diagNormSq D_w (zPrev.snd - zHat.snd) +
        (4000 / 213) * diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) +
        (8000 / 639) * diagNormSq (diagInv A) (g.fst - (V zPrev).fst) +
        (480 / 71) * diagNormSq C (diagMul (fun i ↦ (C i)⁻¹ - (A i)⁻¹) g.fst) +
        (384 / (71 * η)) * ⟪gHat.fst - (V zHat).fst, zHat.fst - zStar.fst⟫_ℝ := by
    field_simp [hη0.ne']; ring
  rw [hscale_lhs, hrhs_expand] at hmul71
  have herrX_nn : 0 ≤ diagNormSq (diagInv A) (g.fst - (V zPrev).fst) :=
    diagNormSq_nonneg hAinv_nn _
  have hy_err1 : 0 ≤ diagNormSq (diagInv B) ((g - V zPrev).snd) :=
    diagNormSq_nonneg (fun l ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hB_pos l).le) _
  have hy_err2 : 0 ≤ diagNormSq (diagInv D_w) ((gHat - V zHat).snd) :=
    diagNormSq_nonneg (fun l ↦ by simp only [diagInv_apply]; exact inv_nonneg.mpr (hD_pos l).le) _
  have hm := mul_le_mul_of_nonneg_left hgC_le (show (0 : ℝ) ≤ 6 / 5 by norm_num)
  simp only [blockDiagNormSq_apply]
  change _ ≤ _ + _ + _ + (4000 / 213) *
    ((diagNormSq (diagInv A) (g.fst - (V zPrev).fst) + _) +
      (diagNormSq (diagInv C) (gHat.fst - (V zHat).fst) + _)) + _
  linarith [show (6 / 5 : ℝ) * ((5 / 3 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst)) =
    (2 / η ^ 2) * diagNormSq C (zPrev.fst - zHat.fst) by ring]

/-- Unconditional one-sided convergence of Adaptive Extra-Gradient with Dual Rate Decay
(`thm-aeg-oneside`, `main.tex:738-756`) under one-sided MVI, Lipschitz continuity, bounded
stochastic gradients, bounded iterate distance to `zStar`, and sublinear cumulative coordinate
gradient growth `≤ 2 δ (k + 1)^α` (`0 ≤ α ≤ 1 / 2`). -/
theorem thm_aeg_oneside {n₁ n₂ m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ α η σ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z zHat g gHat :
      ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hzHat_step : ∀ k < N, ∀ ω,
      zHat (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst + η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst,
          (z k ω).snd + (η / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω).snd))
    (hz_step : ∀ k < N, ∀ ω,
      z (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst +
            η • diagMul (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) (gHat k ω).fst,
          (z k ω).snd + (η / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k)) (gHat k ω).snd))
    (hz_bdd : ∀ k ≤ N, ∀ ω, ‖z k ω - zStar‖ ≤ D)
    (hcumX : ∀ k < N, ∀ ω (i : Fin n₁),
      aegDrdCumNormPostX (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α)
    (hcumY : ∀ k < N, ∀ ω (l : Fin n₂),
      aegDrdCumNormPostY (g · ω) (gHat · ω) k l ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (1 / (N : ℝ)) * ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ∂μ ≤
      (16 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ / η ^ 2 +
        200 * ((n₁ + n₂ : ℕ) : ℝ) * δ +
        40 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) / (N : ℝ) ^ (1 - α) +
      (24 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) / (N : ℝ) := by
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]; intro u ε hε
    refine ⟨ε / L, div_pos hε hL, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    exact (hLip v u).trans_lt ((mul_lt_mul_of_pos_left hv hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
  obtain ⟨hint_noise, hnoise_sum⟩ :=
    sum_integral_aeg_drd_noise_le hV_cont hN hδ hG hg hgHat hcumX hcumY
  have hfst_sm : ∀ {m' : MeasurableSpace Ω}
      {f : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))},
      StronglyMeasurable[m'] f → StronglyMeasurable[m'] (fun ω ↦ (f ω).fst) := fun hfm ↦
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp_stronglyMeasurable hfm
  have hcoord_sq_sm : ∀ (i : Fin n₁) {f : Ω → EuclideanSpace ℝ (Fin n₁)},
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
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst)) μ := by
    refine integrable_sum_finset_drd (Finset.range N) fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp only [diagNormSq_apply, diagInv_apply]
    refine integrable_sum_finset_drd Finset.univ fun i _ ↦ ?_
    have hs1 : StronglyMeasurable[mΩ]
        (fun ω ↦ ∑ j ∈ Finset.range (k + 1), ((g j ω).fst i) ^ 2) :=
      stronglyMeasurable_finset_sum_drd _ fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        exact hcoord_sq_sm i (hfst_sm ((hg j (by omega)).g_meas.mono (ℱ.le _)))
    have hs2 : StronglyMeasurable[mΩ]
        (fun ω ↦ ∑ j ∈ Finset.range (k + 1), ((gHat j ω).fst i) ^ 2) :=
      stronglyMeasurable_finset_sum_drd _ fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        exact hcoord_sq_sm i (hfst_sm ((hgHat j (by omega)).g_meas.mono (ℱ.le _)))
    have hCinv_m : AEStronglyMeasurable
        (fun ω ↦ (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹) μ := by
      simp only [aegDrdWeightC_apply, aegDrdCumNormPostX_apply]
      exact ((((stronglyMeasurable_const : StronglyMeasurable[mΩ] fun _ : Ω ↦ δ).add
        (Real.continuous_sqrt.comp_stronglyMeasurable (hs1.add hs2))).measurable.inv
        |>.stronglyMeasurable).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hVx_m : AEStronglyMeasurable (fun ω ↦ ((V (z k ω)).fst i) ^ 2) μ :=
      (hcoord_sq_sm i (hfst_sm (hV_cont.comp_stronglyMeasurable
        ((hg k hk_lt).z_meas.mono (ℱ.le _))))).aestronglyMeasurable
    have haesm : AEStronglyMeasurable
        (fun ω ↦ (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ * ((V (z k ω)).fst i) ^ 2) μ := by
      rw [show (fun ω ↦ (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ * ((V (z k ω)).fst i) ^ 2) =
          (fun ω ↦ (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹) *
            fun ω ↦ ((V (z k ω)).fst i) ^ 2 by ext ω; simp]
      exact hCinv_m.mul hVx_m
    refine Integrable.of_bound haesm (δ⁻¹ * (L * D) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hCinv_nn : 0 ≤ (aegDrdWeightC δ (g · ω) (gHat · ω) k i)⁻¹ :=
      inv_nonneg.mpr (lt_of_lt_of_le hδ (le_aegDrdWeightC δ (g · ω) (gHat · ω) k i)).le
    rw [Real.norm_of_nonneg (mul_nonneg hCinv_nn (sq_nonneg _))]
    have hVxi_le : |(V (z k ω)).fst i| ≤ L * D :=
      (PiLp.norm_apply_le (V (z k ω)).fst i).trans
        ((norm_fst_le_lip_of_isOneSidedMVI hL.le hLip hmvi (z k ω)).trans
          (mul_le_mul_of_nonneg_left
            ((norm_fst_le_prod_norm (z k ω - zStar)).trans (hz_bdd k hk_lt.le ω)) hL.le))
    exact mul_le_mul (inv_anti₀ hδ (le_aegDrdWeightC δ (g · ω) (gHat · ω) k i))
      (sq_le_sq_of_abs_le_drd hVxi_le) (sq_nonneg _) (inv_nonneg.mpr hδ.le)
  have hxHat_eq : ∀ k < N, ∀ ω,
      (zHat (k + 1) ω).fst =
        (z k ω).fst +
          η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst :=
    fun k hk ω ↦ congrArg Prod.fst (congrArg WithLp.ofLp (hzHat_step k hk ω))
  have hyHat_eq : ∀ k < N, ∀ ω,
      (zHat (k + 1) ω).snd =
        (z k ω).snd +
          (η / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω).snd :=
    fun k hk ω ↦ congrArg Prod.snd (congrArg WithLp.ofLp (hzHat_step k hk ω))
  have hx_eq : ∀ k < N, ∀ ω,
      (z (k + 1) ω).fst =
        (z k ω).fst +
          η • diagMul (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) (gHat k ω).fst :=
    fun k hk ω ↦ congrArg Prod.fst (congrArg WithLp.ofLp (hz_step k hk ω))
  have hcross_props : ∀ k < N,
      Integrable
        (fun ω ↦ ⟪(gHat k ω).fst - (V (zHat (k + 1) ω)).fst,
          (zHat (k + 1) ω).fst - zStar.fst⟫_ℝ) μ ∧
      (∫ ω, ⟪(gHat k ω).fst - (V (zHat (k + 1) ω)).fst,
          (zHat (k + 1) ω).fst - zStar.fst⟫_ℝ ∂μ) = 0 := by
    intro k hk_lt
    let embedX : EuclideanSpace ℝ (Fin n₁) →
        WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
      fun x ↦ WithLp.toLp 2 (x, 0)
    have hembed_cont : Continuous embedX :=
      (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
    let u : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
      fun ω ↦ embedX ((zHat (k + 1) ω - zStar).fst)
    have hu_meas : StronglyMeasurable[ℱ (2 * k + 1)] u :=
      hembed_cont.comp_stronglyMeasurable
        (hfst_sm ((hgHat k hk_lt).z_meas.sub stronglyMeasurable_const))
    have hxHat_bdd : ∀ ω, ‖(zHat (k + 1) ω).fst - zStar.fst‖ ≤ D + η * (G / δ) := by
      intro ω
      have hsub : (zHat (k + 1) ω).fst - zStar.fst =
          ((z k ω).fst - zStar.fst) +
            η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst := by
        rw [hxHat_eq k hk_lt ω]; abel
      have hstep_le :
          ‖diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst‖ ≤ G / δ := by
        have hsq :
            ‖diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst‖ ^ 2 ≤
              (G / δ) ^ 2 := by
          rw [norm_sq_eq_sum_sq]
          calc
            ∑ i : Fin n₁,
                (diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst i) ^ 2
                ≤ ∑ i : Fin n₁, (δ⁻¹) ^ 2 * ((g k ω).fst i) ^ 2 := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [diagMul_apply, diagInv_apply, mul_pow]
                  have hApos : 0 < aegDrdWeightA δ (g · ω) (gHat · ω) k i :=
                    lt_of_lt_of_le hδ (le_aegDrdWeightA δ (g · ω) (gHat · ω) k i)
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (inv_nonneg.mpr hApos.le)
                      (inv_anti₀ hδ (le_aegDrdWeightA δ (g · ω) (gHat · ω) k i)) 2)
                    (sq_nonneg _)
            _ = (δ⁻¹) ^ 2 * ‖(g k ω).fst‖ ^ 2 := by rw [← Finset.mul_sum, norm_sq_eq_sum_sq]
            _ ≤ (δ⁻¹) ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (g k ω).fst, hG])
                  ((norm_fst_le_prod_norm (g k ω)).trans ((hg k hk_lt).g_bdd ω)))
                (sq_nonneg _)
            _ = (G / δ) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      rw [hsub]
      calc
        ‖((z k ω).fst - zStar.fst) +
            η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst‖
            ≤ ‖(z k ω).fst - zStar.fst‖ +
                ‖η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst‖ :=
              norm_add_le _ _
        _ = ‖(z k ω).fst - zStar.fst‖ +
              η * ‖diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη0.le]
        _ ≤ D + η * (G / δ) :=
            add_le_add ((norm_fst_le_prod_norm (z k ω - zStar)).trans (hz_bdd k hk_lt.le ω))
              (mul_le_mul_of_nonneg_left hstep_le hη0.le)
    have hu_bdd : ∀ ω, ‖u ω‖ ≤ D + η * (G / δ) := by
      intro ω
      have hsq : ‖u ω‖ ^ 2 ≤ (D + η * (G / δ)) ^ 2 := by
        rw [prod_norm_sq_eq]
        change ‖(zHat (k + 1) ω).fst - zStar.fst‖ ^ 2 +
          ‖(0 : EuclideanSpace ℝ (Fin n₂))‖ ^ 2 ≤ _
        rw [norm_zero, sq (0 : ℝ), mul_zero, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hxHat_bdd ω) 2
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hu_L2 : MemLp u 2 μ :=
      MemLp.of_bound (hu_meas.mono (ℱ.le _)).aestronglyMeasurable (D + η * (G / δ))
        (Filter.Eventually.of_forall hu_bdd)
    have hinner_eq : (fun ω ↦ ⟪(gHat k ω).fst - (V (zHat (k + 1) ω)).fst,
          (zHat (k + 1) ω).fst - zStar.fst⟫_ℝ) =
        fun ω ↦ ⟪gHat k ω - V (zHat (k + 1) ω), u ω⟫_ℝ := by
      ext ω
      rw [WithLp.prod_inner_apply]
      change _ = ⟪(gHat k ω).fst - (V (zHat (k + 1) ω)).fst,
        (zHat (k + 1) ω).fst - zStar.fst⟫_ℝ + ⟪(gHat k ω - V (zHat (k + 1) ω)).snd, 0⟫_ℝ
      simp
    rw [hinner_eq]
    have herr_int : Integrable (fun ω ↦ gHat k ω - V (zHat (k + 1) ω)) μ :=
      (hgHat k hk_lt).g_int.sub (hgHat k hk_lt).z_int
    have hcr_int : Integrable (fun ω ↦ ⟪gHat k ω - V (zHat (k + 1) ω), u ω⟫_ℝ) μ := by
      refine Integrable.mono' (herr_int.norm.mul_const (D + η * (G / δ)))
        (herr_int.aestronglyMeasurable.inner (hu_meas.mono (ℱ.le _)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hu_bdd ω) (norm_nonneg _))
    exact ⟨hcr_int, (hgHat k hk_lt).integral_err_inner_eq_zero hu_meas hu_L2⟩
  let d : ℝ := ((n₁ + n₂ : ℕ) : ℝ)
  let C_det : ℝ :=
    (576 / 71) * (d * D ^ 2 * δ / η ^ 2) * (N : ℝ) ^ α +
      (1386 / 71) * (d * G ^ 2 / δ) * (N : ℝ) ^ α +
      (450 / 71) * (d * G ^ 2 / δ)
  let E_noise : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N,
    (blockDiagNormSq (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k))
      (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω - V (z k ω)) +
      blockDiagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k))
        (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k))
        (gHat k ω - V (zHat (k + 1) ω)))
  let E_cross : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range N,
    ⟪(gHat k ω).fst - (V (zHat (k + 1) ω)).fst, (zHat (k + 1) ω).fst - zStar.fst⟫_ℝ
  have hpw : ∀ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ≤
      C_det + (4000 / 213) * E_noise ω + (384 / (71 * η)) * E_cross ω := by
    intro ω
    have hstep_sum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) ↦
      aeg_drd_per_step_bound hδ hL hη0 hη
        (le_aegDrdWeightA δ (g · ω) (gHat · ω) k)
        (aegDrdWeightA_le_C δ (g · ω) (gHat · ω) k)
        (le_aegDrdWeightB δ (g · ω) (gHat · ω) k)
        (aegDrdWeightB_le_D δ (g · ω) (gHat · ω) k)
        hmvi hLip
        (hxHat_eq k (Finset.mem_range.mp hk) ω)
        (hx_eq k (Finset.mem_range.mp hk) ω)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep_sum
    have ht1 := lemma_aeg_oneside_three_repaired hN hδ hα0
      (z := (z · ω)) (g := (g · ω)) (gHat := (gHat · ω))
      (fun k hk ↦ hz_bdd k hk ω) (fun k hk i ↦ hcumX k hk ω i)
    have ht_dual := lemma_aeg_oneside_dual_sum hδ hα0 hα1
      (z := (z · ω)) (zHat := (zHat · ω)) (g := (g · ω)) (gHat := (gHat · ω))
      (fun k hk ↦ (hg k hk).g_bdd ω) (fun k hk ↦ hyHat_eq k hk ω)
      (fun k hk l ↦ hcumY k hk ω l)
    have ht2 := lemma_aeg_oneside_four hN hδ (g := (g · ω)) (gHat := (gHat · ω))
      (fun k hk ↦ (hg k hk).g_bdd ω) (fun k hk i ↦ hcumX k hk ω i)
    have hm1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (192 : ℝ) / (71 * η ^ 2) by positivity)
    have hm_dual := mul_le_mul_of_nonneg_left ht_dual
      (show 0 ≤ (50 : ℝ) / (71 * η ^ 2) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left ht2 (show (0 : ℝ) ≤ 693 / 71 by norm_num)
    have hc_eq :
        (192 / (71 * η ^ 2)) * (3 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ * (N : ℝ) ^ α) +
          (50 / (71 * η ^ 2)) * (9 * η ^ 2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) +
          (693 / 71) * (2 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (N : ℝ) ^ α / δ) = C_det := by
      dsimp only [C_det, d]; field_simp [hη0.ne', hδ.ne']; ring
    dsimp only [E_noise, E_cross]
    rw [Finset.sum_add_distrib]
    linarith
  have hint_E_noise : Integrable E_noise μ :=
    integrable_sum_finset_drd _ fun k hk ↦ hint_noise k (Finset.mem_range.mp hk)
  have hint_E_cross : Integrable E_cross μ :=
    integrable_sum_finset_drd _ fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).1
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
    integral_sum_finset_drd _ (fun k hk ↦ hint_noise k (Finset.mem_range.mp hk)),
    integral_sum_finset_drd _ (fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).1),
    Finset.sum_eq_zero (fun k hk ↦ (hcross_props k (Finset.mem_range.mp hk)).2),
    mul_zero, add_zero] at hint_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hNa_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hN) hα0
  have hNa_pos : (0 : ℝ) < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have htot_sum : ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ∂μ ≤
      (16 * d * D ^ 2 * δ / η ^ 2 + 200 * d * δ + 40 * d * G ^ 2 / δ) * (N : ℝ) ^ α +
      (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) := by
    have h1 : C_det + (4000 / 213) *
          ((17 / 16) * d * G ^ 2 / δ + (21 / 2) * d * δ * (N : ℝ) ^ α) =
        (576 / 71) * (d * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α) +
          (14000 / 71) * (d * δ * (N : ℝ) ^ α) +
          (1386 / 71) * (d * G ^ 2 / δ * (N : ℝ) ^ α) +
          (4250 / 213) * (d * G ^ 2 / δ) +
          (450 / 71) * (d * G ^ 2 / δ) := by
      dsimp only [C_det]; ring
    have h2 :
        (16 * d * D ^ 2 * δ / η ^ 2 + 200 * d * δ + 40 * d * G ^ 2 / δ) * (N : ℝ) ^ α +
          (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) =
        16 * (d * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α) +
          200 * (d * δ * (N : ℝ) ^ α) +
          40 * (d * G ^ 2 / δ * (N : ℝ) ^ α) +
          24 * (d * G ^ 2 / δ) +
          50 * δ * σ ^ 2 / (m : ℝ) := by ring
    have hnoise_mul :=
      mul_le_mul_of_nonneg_left hnoise_sum (show (0 : ℝ) ≤ 4000 / 213 by norm_num)
    have hle1 : ∫ ω, ∑ k ∈ Finset.range N,
        diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ∂μ ≤
        C_det + (4000 / 213) *
          ((17 / 16) * d * G ^ 2 / δ + (21 / 2) * d * δ * (N : ℝ) ^ α) :=
      hint_le.trans (add_le_add_right hnoise_mul C_det)
    rw [h1] at hle1
    rw [h2]
    have htA : 0 ≤ d * D ^ 2 * δ / η ^ 2 * (N : ℝ) ^ α := by positivity
    have htB : 0 ≤ d * δ * (N : ℝ) ^ α := by positivity
    have htC : 0 ≤ d * G ^ 2 / δ * (N : ℝ) ^ α := by positivity
    have htD : 0 ≤ d * G ^ 2 / δ := by positivity
    have hG_Na : d * G ^ 2 / δ ≤ d * G ^ 2 / δ * (N : ℝ) ^ α :=
      le_mul_of_one_le_right htD hNa_ge1
    have hvar_nn : 0 ≤ 50 * δ * σ ^ 2 / (m : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (pow_nonneg hσ 2)) hm_pos.le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left htot_sum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hrpow : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have hrhs_eq :
      (1 / (N : ℝ)) *
        ((16 * d * D ^ 2 * δ / η ^ 2 + 200 * d * δ + 40 * d * G ^ 2 / δ) * (N : ℝ) ^ α +
          (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ))) =
      (16 * d * D ^ 2 * δ / η ^ 2 + 200 * d * δ + 40 * d * G ^ 2 / δ) / (N : ℝ) ^ (1 - α) +
        (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) / (N : ℝ) := by
    let K := 16 * d * D ^ 2 * δ / η ^ 2 + 200 * d * δ + 40 * d * G ^ 2 / δ
    change (1 / (N : ℝ)) *
        (K * (N : ℝ) ^ α + (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ))) =
      K / (N : ℝ) ^ (1 - α) + (24 * d * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) / (N : ℝ)
    rw [mul_add, one_div_mul_eq_div, one_div_mul_eq_div]
    congr 1
    exact (congrArg (K * (N : ℝ) ^ α / ·) hrpow.symm).trans
      (mul_div_mul_right K ((N : ℝ) ^ (1 - α)) hNa_pos.ne')
  exact hdiv.trans_eq hrhs_eq

/-- Worst-case `O(N^{-1/2})` one-sided convergence corollary of `thm_aeg_oneside` under
`0 ≤ α ≤ 1 / 2` (`main.tex:749-756`). -/
theorem thm_aeg_oneside_sqrt_rate {n₁ n₂ m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ α η σ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hη0 : 0 < η) (hη : η ≤ δ / (4 * L))
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z zHat g gHat :
      ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ k < N, BatchOracleEval ℱ (2 * k) μ V (z k) (g k) m σ G)
    (hgHat : ∀ k < N, BatchOracleEval ℱ (2 * k + 1) μ V (zHat (k + 1)) (gHat k) m σ G)
    (hzHat_step : ∀ k < N, ∀ ω,
      zHat (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst + η • diagMul (diagInv (aegDrdWeightA δ (g · ω) (gHat · ω) k)) (g k ω).fst,
          (z k ω).snd + (η / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightB δ (g · ω) (gHat · ω) k)) (g k ω).snd))
    (hz_step : ∀ k < N, ∀ ω,
      z (k + 1) ω = WithLp.toLp 2
        ((z k ω).fst +
            η • diagMul (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) (gHat k ω).fst,
          (z k ω).snd + (η / ((k + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (aegDrdWeightD δ (g · ω) (gHat · ω) k)) (gHat k ω).snd))
    (hz_bdd : ∀ k ≤ N, ∀ ω, ‖z k ω - zStar‖ ≤ D)
    (hcumX : ∀ k < N, ∀ ω (i : Fin n₁),
      aegDrdCumNormPostX (g · ω) (gHat · ω) k i ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α)
    (hcumY : ∀ k < N, ∀ ω (l : Fin n₂),
      aegDrdCumNormPostY (g · ω) (gHat · ω) k l ≤ 2 * δ * ((k + 1 : ℕ) : ℝ) ^ α) :
    (1 / (N : ℝ)) * ∫ ω, ∑ k ∈ Finset.range N,
      diagNormSq (diagInv (aegDrdWeightC δ (g · ω) (gHat · ω) k)) ((V (z k ω)).fst) ∂μ ≤
      (16 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ / η ^ 2 +
        200 * ((n₁ + n₂ : ℕ) : ℝ) * δ +
        40 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ) / Real.sqrt (N : ℝ) +
      (24 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ + 50 * δ * σ ^ 2 / (m : ℝ)) / (N : ℝ) := by
  have hmain := thm_aeg_oneside hm hN hmvi hL hG hD hδ hσ hα0 hα1 hη0 hη hLip hg hgHat
    hzHat_step hz_step hz_bdd hcumX hcumY
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hnum_nn : 0 ≤
      16 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * δ / η ^ 2 +
        200 * ((n₁ + n₂ : ℕ) : ℝ) * δ +
        40 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 / δ := by positivity
  exact hmain.trans (add_le_add_left (div_le_div_of_nonneg_left hnum_nn hsqrt_pos hsqrt_le) _)

end Convergence

end Papers.arxiv_2109_14213
