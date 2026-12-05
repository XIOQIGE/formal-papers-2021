module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.Defs

import Mathlib.Analysis.Convex.Jensen

/-!
# Appendix A Averaging Lemma (`arxiv-2108.07356`)

Formalizes the iterate averaging sequence and Appendix A averaging inequality
(`Lemma 42` / `lem:avg`) from Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui,
*Stochastic Optimization under Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `augWeight`, `augProd`, `avgIterate`: augmented averaging weights `ρHat_t`, cumulative products
  `ΓHat_t`, and averaged iterates `xHat_t`.
* `sum_augWeight_div_augProd` (`eq:convexco`), `avgIterate_eq_sum` (`avgaltdef`): convex
  combination representation of `xHat_t`.
* `averaging_lemma` (`lem:avg`), `averaging_lemma_const`, `avgIterate_eq_of_isAvgPSGRun`:
  general and constant-weight Appendix A averaging bounds and correspondence with `IsAvgPSGRun`.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Appendix A (`apdx:avg`): `augWeight`, `augProd`, `avgIterate`, `sum_augWeight_div_augProd`,
  `avgIterate_eq_sum`, and `averaging_lemma` (`lem:avg`).
-/

@[expose] public section

noncomputable section

open Finset Set

namespace Papers.arxiv_2108_07356

/-! ### Augmented Weights, Products, and Averaged Iterates -/

/-- Augmented averaging weight `ρHat_i = (c₁ + c₂) * ρ_i / (1 + c₂ * ρ_i)`. -/
def augWeight (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((c₁ + c₂) * ρ i) / (1 + c₂ * ρ i)

/-- Unfolding identity for `augWeight`. -/
theorem augWeight_def (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (i : ℕ) :
    augWeight c₁ c₂ ρ i = ((c₁ + c₂) * ρ i) / (1 + c₂ * ρ i) := rfl

/-- Complement weight identity `1 - augWeight c₁ c₂ ρ i = (1 - c₁ * ρ i) / (1 + c₂ * ρ i)`
when `1 + c₂ * ρ i ≠ 0`. -/
theorem one_sub_augWeight {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {i : ℕ} (hden : 1 + c₂ * ρ i ≠ 0) :
    1 - augWeight c₁ c₂ ρ i = (1 - c₁ * ρ i) / (1 + c₂ * ρ i) := by
  rw [augWeight_def]
  field_simp [hden]
  ring

/-- Nonnegativity of `augWeight c₁ c₂ ρ i` when `0 ≤ c₁ + c₂`, `0 ≤ ρ i`, and
`0 < 1 + c₂ * ρ i`. -/
theorem augWeight_nonneg {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {i : ℕ}
    (hc : 0 ≤ c₁ + c₂) (hρ : 0 ≤ ρ i) (hden : 0 < 1 + c₂ * ρ i) :
    0 ≤ augWeight c₁ c₂ ρ i :=
  div_nonneg (mul_nonneg hc hρ) hden.le

/-- Positivity of `1 - augWeight c₁ c₂ ρ i` when `0 < 1 - c₁ * ρ i` and `0 < 1 + c₂ * ρ i`. -/
theorem one_sub_augWeight_pos {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {i : ℕ}
    (h1 : 0 < 1 - c₁ * ρ i) (h2 : 0 < 1 + c₂ * ρ i) :
    0 < 1 - augWeight c₁ c₂ ρ i := by
  rw [one_sub_augWeight h2.ne']
  exact div_pos h1 h2

/-- Cumulative product `ΓHat_t = ∏_{i=1}^t (1 - ρHat_i)` with `ΓHat_0 = 1`. -/
def augProd (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, (1 - augWeight c₁ c₂ ρ i)

/-- Unfolding identity for `augProd`. -/
theorem augProd_def (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (t : ℕ) :
    augProd c₁ c₂ ρ t = ∏ i ∈ Finset.Icc 1 t, (1 - augWeight c₁ c₂ ρ i) := rfl

/-- At `t = 0`, `augProd c₁ c₂ ρ 0 = 1`. -/
@[simp, grind =]
theorem augProd_zero (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) : augProd c₁ c₂ ρ 0 = 1 := by
  simp [augProd_def]

private lemma icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_icc_one_succ (t : ℕ) : t + 1 ∉ Finset.Icc 1 t := by
  simp only [Finset.mem_Icc]
  omega

private lemma icc_telescope (V Γ : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (V (i - 1) / Γ (i - 1) - V i / Γ i) = V 0 / Γ 0 - V t / Γ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [icc_one_succ, Finset.sum_insert (notMem_icc_one_succ t), ih]
      simp only [Nat.add_sub_cancel]
      ring

/-- Inductive step `augProd c₁ c₂ ρ (t + 1) =
augProd c₁ c₂ ρ t * (1 - augWeight c₁ c₂ ρ (t + 1))`. -/
theorem augProd_succ (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (t : ℕ) :
    augProd c₁ c₂ ρ (t + 1) = augProd c₁ c₂ ρ t * (1 - augWeight c₁ c₂ ρ (t + 1)) := by
  rw [augProd_def, icc_one_succ, Finset.prod_insert (notMem_icc_one_succ t), mul_comm, augProd_def]

/-- Positivity of `augProd c₁ c₂ ρ t` when `1 - c₁ * ρ i > 0` and `1 + c₂ * ρ i > 0` for
`i ∈ Icc 1 t`. -/
theorem augProd_pos {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {t : ℕ}
    (h1 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 - c₁ * ρ i)
    (h2 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 + c₂ * ρ i) :
    0 < augProd c₁ c₂ ρ t :=
  Finset.prod_pos fun i hi ↦ one_sub_augWeight_pos (h1 i hi) (h2 i hi)

/-- Averaged iterate sequence defined recursively by `xHat_0 = x_0` and
`xHat_{t+1} = (1 - ρHat_{t+1}) • xHat_t + ρHat_{t+1} • x_{t+1}`. -/
def avgIterate {H : Type*} [AddCommGroup H] [Module ℝ H]
    (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (x : ℕ → H) : ℕ → H
  | 0 => x 0
  | t + 1 =>
      (1 - augWeight c₁ c₂ ρ (t + 1)) • avgIterate c₁ c₂ ρ x t +
        augWeight c₁ c₂ ρ (t + 1) • x (t + 1)

/-- At `t = 0`, `avgIterate c₁ c₂ ρ x 0 = x 0`. -/
@[simp, grind =]
theorem avgIterate_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (x : ℕ → H) : avgIterate c₁ c₂ ρ x 0 = x 0 := rfl

/-- Step recurrence for `avgIterate`. -/
theorem avgIterate_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (c₁ c₂ : ℝ) (ρ : ℕ → ℝ) (x : ℕ → H) (t : ℕ) :
    avgIterate c₁ c₂ ρ x (t + 1) =
      (1 - augWeight c₁ c₂ ρ (t + 1)) • avgIterate c₁ c₂ ρ x t +
        augWeight c₁ c₂ ρ (t + 1) • x (t + 1) := rfl

/-- Convex combination normalization (`eq:convexco`):
`1 + ∑_{i=1}^t (ρHat_i / ΓHat_i) = 1 / ΓHat_t`. -/
theorem sum_augWeight_div_augProd {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {t : ℕ}
    (h1 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 - c₁ * ρ i)
    (h2 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 + c₂ * ρ i) :
    1 + ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i =
      (augProd c₁ c₂ ρ t)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hsub : ∀ i ∈ Finset.Icc 1 t, _ := fun i hi ↦
        Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2.trans (Nat.le_succ t)⟩
      have iht := ih (fun i hi ↦ h1 i (hsub i hi)) (fun i hi ↦ h2 i (hsub i hi))
      have ht_pos : 0 < augProd c₁ c₂ ρ t :=
        augProd_pos (fun i hi ↦ h1 i (hsub i hi)) (fun i hi ↦ h2 i (hsub i hi))
      have hw_pos : 0 < 1 - augWeight c₁ c₂ ρ (t + 1) :=
        one_sub_augWeight_pos (h1 _ (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 t, le_rfl⟩))
          (h2 _ (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 t, le_rfl⟩))
      rw [icc_one_succ, Finset.sum_insert (notMem_icc_one_succ t), augProd_succ]
      have hlhs : 1 + (augWeight c₁ c₂ ρ (t + 1) / (augProd c₁ c₂ ρ t *
            (1 - augWeight c₁ c₂ ρ (t + 1))) +
          ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) =
          (1 + ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) +
            augWeight c₁ c₂ ρ (t + 1) /
              (augProd c₁ c₂ ρ t * (1 - augWeight c₁ c₂ ρ (t + 1))) := by
        ring
      rw [hlhs, iht]
      field_simp [ht_pos.ne', hw_pos.ne']
      ring

/-- Unrolled representation of `avgIterate` (`avgaltdef`):
`xHat_t = ΓHat_t • (x_0 + ∑_{i=1}^t (ρHat_i / ΓHat_i) • x_i)`. -/
theorem avgIterate_eq_sum {H : Type*} [AddCommGroup H] [Module ℝ H]
    {c₁ c₂ : ℝ} {ρ : ℕ → ℝ} {x : ℕ → H} {t : ℕ}
    (h1 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 - c₁ * ρ i)
    (h2 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 + c₂ * ρ i) :
    avgIterate c₁ c₂ ρ x t =
      augProd c₁ c₂ ρ t •
        (x 0 + ∑ i ∈ Finset.Icc 1 t,
          (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) • x i) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hsub : ∀ i ∈ Finset.Icc 1 t, _ := fun i hi ↦
        Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2.trans (Nat.le_succ t)⟩
      have iht := ih (fun i hi ↦ h1 i (hsub i hi)) (fun i hi ↦ h2 i (hsub i hi))
      have ht_pos : 0 < augProd c₁ c₂ ρ t :=
        augProd_pos (fun i hi ↦ h1 i (hsub i hi)) (fun i hi ↦ h2 i (hsub i hi))
      have hw_pos : 0 < 1 - augWeight c₁ c₂ ρ (t + 1) :=
        one_sub_augWeight_pos (h1 _ (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 t, le_rfl⟩))
          (h2 _ (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 t, le_rfl⟩))
      rw [avgIterate_succ, iht, smul_smul, icc_one_succ,
        Finset.sum_insert (notMem_icc_one_succ t), augProd_succ]
      have hcoef : (augProd c₁ c₂ ρ t * (1 - augWeight c₁ c₂ ρ (t + 1))) *
          (augWeight c₁ c₂ ρ (t + 1) / (augProd c₁ c₂ ρ t * (1 - augWeight c₁ c₂ ρ (t + 1)))) =
          augWeight c₁ c₂ ρ (t + 1) := by
        field_simp [ht_pos.ne', hw_pos.ne']
      rw [smul_add, smul_add, smul_add, smul_smul, hcoef,
        mul_comm (1 - augWeight c₁ c₂ ρ (t + 1))]
      abel

/-! ### Appendix A Averaging Lemma (`lem:avg`) -/

/-- **Lemma 42 (Averaging / `lem:avg`)**: if a convex function `h` on a convex domain `S` and
sequences `(x_i)`, `(V_i)`, `(ω_i)` satisfy
`ρ_i h(x_i) ≤ (1 - c₁ ρ_i) V_{i-1} - (1 + c₂ ρ_i) V_i + ω_i` for `1 ≤ i ≤ t`, with
`c₁ + c₂ > 0`, `ρ_i ≥ 0`, `1 - c₁ ρ_i > 0`, `1 + c₂ ρ_i > 0`, and `x_i ∈ S`, then
`h(xHat_t)/(c₁+c₂) + V_t ≤ ΓHat_t (h(x_0)/(c₁+c₂) + V_0 + ∑_{i=1}^t ω_i/(ΓHat_i(1+c₂ ρ_i)))`. -/
theorem averaging_lemma {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : Set H} {h : H → ℝ} (hh : ConvexOn ℝ S h)
    {c₁ c₂ : ℝ} (hc : 0 < c₁ + c₂)
    {ρ V ω : ℕ → ℝ} {x : ℕ → H} {t : ℕ}
    (hx : ∀ i ≤ t, x i ∈ S)
    (hρ_nn : ∀ i ∈ Finset.Icc 1 t, 0 ≤ ρ i)
    (h1 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 - c₁ * ρ i)
    (h2 : ∀ i ∈ Finset.Icc 1 t, 0 < 1 + c₂ * ρ i)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      ρ i * h (x i) ≤ (1 - c₁ * ρ i) * V (i - 1) - (1 + c₂ * ρ i) * V i + ω i) :
    h (avgIterate c₁ c₂ ρ x t) / (c₁ + c₂) + V t ≤
      augProd c₁ c₂ ρ t *
        (h (x 0) / (c₁ + c₂) + V 0 +
          ∑ i ∈ Finset.Icc 1 t, ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i))) := by
  have hΓ_pos : ∀ i ≤ t, 0 < augProd c₁ c₂ ρ i := fun i hi ↦
    augProd_pos (fun j hj ↦ h1 j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
      (Finset.mem_Icc.1 hj).2.trans hi⟩))
      (fun j hj ↦ h2 j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
        (Finset.mem_Icc.1 hj).2.trans hi⟩))
  have ht_pos : 0 < augProd c₁ c₂ ρ t := hΓ_pos t le_rfl
  let w : ℕ → ℝ := fun i ↦
    if i = 0 then augProd c₁ c₂ ρ t
    else augProd c₁ c₂ ρ t * (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i)
  have hw_nn : ∀ i ∈ Finset.range (t + 1), 0 ≤ w i := by
    intro i hi
    by_cases hi0 : i = 0
    · simp [w, hi0, ht_pos.le]
    · simp only [w, hi0, ↓reduceIte]
      have hicc : i ∈ Finset.Icc 1 t :=
        Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero hi0, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)⟩
      exact mul_nonneg ht_pos.le (div_nonneg
        (augWeight_nonneg hc.le (hρ_nn i hicc) (h2 i hicc))
        (hΓ_pos i (Finset.mem_Icc.1 hicc).2).le)
  have hIco_eq : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
    ext i
    simp [Finset.mem_Ico, Finset.mem_Icc]
  have hw_sum : ∑ i ∈ Finset.range (t + 1), w i = 1 := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos t), hIco_eq]
    have hsplit : ∑ i ∈ Finset.Icc 1 t, w i =
        augProd c₁ c₂ ρ t * ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.1 hi).1
      simp [w, hi0]
    simp only [w, ↓reduceIte, hsplit]
    calc augProd c₁ c₂ ρ t +
          augProd c₁ c₂ ρ t * ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i
        = augProd c₁ c₂ ρ t *
            (1 + ∑ i ∈ Finset.Icc 1 t, augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) := by ring
      _ = augProd c₁ c₂ ρ t * (augProd c₁ c₂ ρ t)⁻¹ := by rw [sum_augWeight_div_augProd h1 h2]
      _ = 1 := mul_inv_cancel₀ ht_pos.ne'
  have havg_sum : ∑ i ∈ Finset.range (t + 1), w i • x i = avgIterate c₁ c₂ ρ x t := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos t), hIco_eq, avgIterate_eq_sum h1 h2,
      smul_add, Finset.smul_sum]
    have hsum_eq : ∑ i ∈ Finset.Icc 1 t, w i • x i =
        ∑ i ∈ Finset.Icc 1 t, augProd c₁ c₂ ρ t •
          ((augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) • x i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.1 hi).1
      simp [w, hi0, smul_smul]
    simp only [w, ↓reduceIte, hsum_eq]
  have hjensen : h (avgIterate c₁ c₂ ρ x t) ≤
      augProd c₁ c₂ ρ t *
        (h (x 0) + ∑ i ∈ Finset.Icc 1 t,
          (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) * h (x i)) := by
    have hmap := hh.map_sum_le hw_nn hw_sum fun i hi ↦
      hx i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [havg_sum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos t), hIco_eq] at hmap
    have hterm : ∑ i ∈ Finset.Icc 1 t, w i • h (x i) =
        augProd c₁ c₂ ρ t * ∑ i ∈ Finset.Icc 1 t,
          (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) * h (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.1 hi).1
      simp only [w, hi0, ↓reduceIte, smul_eq_mul, mul_assoc]
    rw [hterm] at hmap
    simp only [w, ↓reduceIte, smul_eq_mul] at hmap
    linarith
  have hstep : ∀ i ∈ Finset.Icc 1 t,
      augWeight c₁ c₂ ρ i / ((c₁ + c₂) * augProd c₁ c₂ ρ i) * h (x i) ≤
        V (i - 1) / augProd c₁ c₂ ρ (i - 1) - V i / augProd c₁ c₂ ρ i +
          ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) := by
    intro i hi
    have hi_le : i ≤ t := (Finset.mem_Icc.1 hi).2
    have hi_ge : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hΓi : 0 < augProd c₁ c₂ ρ i := hΓ_pos i hi_le
    have h2i : 0 < 1 + c₂ * ρ i := h2 i hi
    have hden_pos : 0 < augProd c₁ c₂ ρ i * (1 + c₂ * ρ i) := mul_pos hΓi h2i
    have hdiv := div_le_div_of_nonneg_right (hrec i hi) hden_pos.le
    have hlhs : (ρ i * h (x i)) / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) =
        augWeight c₁ c₂ ρ i / ((c₁ + c₂) * augProd c₁ c₂ ρ i) * h (x i) := by
      rw [augWeight_def]
      field_simp [hc.ne', hΓi.ne', h2i.ne']
    have hΓ_sub : augProd c₁ c₂ ρ i =
        augProd c₁ c₂ ρ (i - 1) * (1 - augWeight c₁ c₂ ρ i) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi_ge
      simpa [Nat.add_sub_cancel] using augProd_succ c₁ c₂ ρ k
    have hΓ_prev : 0 < augProd c₁ c₂ ρ (i - 1) := hΓ_pos (i - 1) ((Nat.sub_le i 1).trans hi_le)
    have h1i : 0 < 1 - c₁ * ρ i := h1 i hi
    have hprev_coef : (1 - c₁ * ρ i) / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) =
        (augProd c₁ c₂ ρ (i - 1))⁻¹ := by
      rw [hΓ_sub, one_sub_augWeight h2i.ne']
      calc (1 - c₁ * ρ i) /
            (augProd c₁ c₂ ρ (i - 1) * ((1 - c₁ * ρ i) / (1 + c₂ * ρ i)) * (1 + c₂ * ρ i))
          = (1 - c₁ * ρ i) / (augProd c₁ c₂ ρ (i - 1) * (1 - c₁ * ρ i)) := by
              rw [mul_assoc, div_mul_cancel₀ _ h2i.ne']
        _ = (1 * (1 - c₁ * ρ i)) / (augProd c₁ c₂ ρ (i - 1) * (1 - c₁ * ρ i)) := by
              rw [one_mul]
        _ = 1 / augProd c₁ c₂ ρ (i - 1) := mul_div_mul_right 1 _ h1i.ne'
        _ = (augProd c₁ c₂ ρ (i - 1))⁻¹ := one_div _
    have hrhs : ((1 - c₁ * ρ i) * V (i - 1) - (1 + c₂ * ρ i) * V i + ω i) /
          (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) =
        V (i - 1) / augProd c₁ c₂ ρ (i - 1) - V i / augProd c₁ c₂ ρ i +
          ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) := by
      have hsplit : ((1 - c₁ * ρ i) * V (i - 1) - (1 + c₂ * ρ i) * V i + ω i) /
            (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) =
          ((1 - c₁ * ρ i) / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i))) * V (i - 1) -
            ((1 + c₂ * ρ i) * V i) / ((1 + c₂ * ρ i) * augProd c₁ c₂ ρ i) +
            ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)) := by
        ring
      rw [hsplit, hprev_coef, inv_mul_eq_div, mul_div_mul_left _ _ h2i.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have htel : ∑ i ∈ Finset.Icc 1 t,
      (V (i - 1) / augProd c₁ c₂ ρ (i - 1) - V i / augProd c₁ c₂ ρ i) =
      V 0 - V t / augProd c₁ c₂ ρ t := by
    simpa [augProd_zero] using icc_telescope V (augProd c₁ c₂ ρ) t
  have hsum_ineq := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, htel] at hsum_ineq
  have hsum_lhs : (1 / (c₁ + c₂)) * ∑ i ∈ Finset.Icc 1 t,
        (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) * h (x i) =
      ∑ i ∈ Finset.Icc 1 t,
        augWeight c₁ c₂ ρ i / ((c₁ + c₂) * augProd c₁ c₂ ρ i) * h (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hdiv_jensen := div_le_div_of_nonneg_right hjensen hc.le
  have hcomb : h (avgIterate c₁ c₂ ρ x t) / (c₁ + c₂) ≤
      augProd c₁ c₂ ρ t *
        (h (x 0) / (c₁ + c₂) + V 0 - V t / augProd c₁ c₂ ρ t +
          ∑ i ∈ Finset.Icc 1 t, ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i))) := by
    calc h (avgIterate c₁ c₂ ρ x t) / (c₁ + c₂)
        ≤ (augProd c₁ c₂ ρ t *
            (h (x 0) + ∑ i ∈ Finset.Icc 1 t,
              (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) * h (x i))) / (c₁ + c₂) := hdiv_jensen
      _ = augProd c₁ c₂ ρ t *
            (h (x 0) / (c₁ + c₂) + (1 / (c₁ + c₂)) * ∑ i ∈ Finset.Icc 1 t,
              (augWeight c₁ c₂ ρ i / augProd c₁ c₂ ρ i) * h (x i)) := by ring
      _ = augProd c₁ c₂ ρ t *
            (h (x 0) / (c₁ + c₂) + ∑ i ∈ Finset.Icc 1 t,
              augWeight c₁ c₂ ρ i / ((c₁ + c₂) * augProd c₁ c₂ ρ i) * h (x i)) := by
            rw [hsum_lhs]
      _ ≤ augProd c₁ c₂ ρ t *
            (h (x 0) / (c₁ + c₂) +
              (V 0 - V t / augProd c₁ c₂ ρ t +
                ∑ i ∈ Finset.Icc 1 t, ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i)))) := by
            refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
            linarith
      _ = augProd c₁ c₂ ρ t *
            (h (x 0) / (c₁ + c₂) + V 0 - V t / augProd c₁ c₂ ρ t +
              ∑ i ∈ Finset.Icc 1 t, ω i / (augProd c₁ c₂ ρ i * (1 + c₂ * ρ i))) := by ring
  have hvt : augProd c₁ c₂ ρ t * (V t / augProd c₁ c₂ ρ t) = V t := by
    field_simp [ht_pos.ne']
  linarith [hcomb, hvt]

/-! ### Constant-Step Specialization and Correspondence with `IsAvgPSGRun` -/

/-- Constant weight specialization of `augWeight`. -/
@[simp]
theorem augWeight_const (c₁ c₂ ρ₀ : ℝ) (i : ℕ) :
    augWeight c₁ c₂ (fun _ ↦ ρ₀) i = ((c₁ + c₂) * ρ₀) / (1 + c₂ * ρ₀) := rfl

/-- Constant weight specialization of `augProd`. -/
@[simp]
theorem augProd_const (c₁ c₂ ρ₀ : ℝ) (t : ℕ) :
    augProd c₁ c₂ (fun _ ↦ ρ₀) t = (1 - ((c₁ + c₂) * ρ₀) / (1 + c₂ * ρ₀)) ^ t := by
  simp [augProd_def, Nat.card_Icc]

/-- Along a constant-step `IsAvgPSGRun`, the averaged iterates equal
`avgIterate ((μ - γ) / 2) (-μ / 4) (fun _ ↦ 2 * η) x t`. -/
theorem avgIterate_eq_of_isAvgPSGRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ γ η : ℝ} {r : ℕ → H → EReal} {g x xhat : ℕ → H}
    (hrun : IsAvgPSGRun (μ - 2 * γ) μ r (fun _ ↦ η) g x xhat) (t : ℕ) :
    xhat t = avgIterate ((μ - γ) / 2) (-μ / 4) (fun _ ↦ 2 * η) x t := by
  induction t with
  | zero => exact hrun.xhat_zero
  | succ t ih =>
      rw [hrun.xhat_succ t, ih, avgIterate_succ, augWeight_const]
      have hwt : ((μ - γ) / 2 + -μ / 4) * (2 * η) / (1 + -μ / 4 * (2 * η)) =
          (μ - 2 * γ) * η / (2 - μ * η) := by
        by_cases hzero : 2 - μ * η = 0
        · have hzero' : 1 + -μ / 4 * (2 * η) = 0 := by linarith
          simp [hzero, hzero']
        · have hzero' : 1 + -μ / 4 * (2 * η) ≠ 0 := by
            intro h; apply hzero; linarith
          rw [div_eq_div_iff hzero' hzero]
          ring
      rw [hwt]

/-- Constant-step version of the Appendix A averaging lemma (`lem:avg`), rewriting the weighted
sum over `i ∈ Finset.range t`. -/
theorem averaging_lemma_const {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : Set H} {h : H → ℝ} (hh : ConvexOn ℝ S h)
    {c₁ c₂ ρ₀ : ℝ} (hc : 0 < c₁ + c₂) (hρ : 0 ≤ ρ₀)
    (h1 : 0 < 1 - c₁ * ρ₀) (h2 : 0 < 1 + c₂ * ρ₀)
    {V ω : ℕ → ℝ} {x : ℕ → H} {t : ℕ}
    (hx : ∀ i ≤ t, x i ∈ S)
    (hrec : ∀ i ∈ Finset.Icc 1 t,
      ρ₀ * h (x i) ≤ (1 - c₁ * ρ₀) * V (i - 1) - (1 + c₂ * ρ₀) * V i + ω i) :
    let ρHat := ((c₁ + c₂) * ρ₀) / (1 + c₂ * ρ₀)
    h (avgIterate c₁ c₂ (fun _ ↦ ρ₀) x t) / (c₁ + c₂) + V t ≤
      (1 - ρHat) ^ t * (h (x 0) / (c₁ + c₂) + V 0) +
        (1 + c₂ * ρ₀)⁻¹ * ∑ i ∈ Finset.range t, (1 - ρHat) ^ (t - 1 - i) * ω (i + 1) := by
  intro ρHat
  have hgen := averaging_lemma hh hc (ρ := fun _ ↦ ρ₀) (V := V) (ω := ω) hx
    (fun _ _ ↦ hρ) (fun _ _ ↦ h1) (fun _ _ ↦ h2) hrec
  simp only [augProd_const] at hgen
  have h1ρ : 0 < 1 - ρHat := by
    dsimp only [ρHat]
    rw [← augWeight_const c₁ c₂ ρ₀ 0]
    exact one_sub_augWeight_pos h1 h2
  have hsum : (1 - ρHat) ^ t *
        ∑ i ∈ Finset.Icc 1 t, ω i / ((1 - ρHat) ^ i * (1 + c₂ * ρ₀)) =
      (1 + c₂ * ρ₀)⁻¹ * ∑ i ∈ Finset.range t, (1 - ρHat) ^ (t - 1 - i) * ω (i + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show Finset.Icc 1 t = Finset.image Nat.succ (Finset.range t) by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Nat.succ_eq_add_one]
      constructor
      · intro hm; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega]
    rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.succ.inj hab)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < t := Finset.mem_range.1 hi
    have hpow : (1 - ρHat) ^ t / (1 - ρHat) ^ (i + 1) = (1 - ρHat) ^ (t - 1 - i) := by
      rw [div_eq_mul_inv, ← pow_sub₀ _ h1ρ.ne' hi_lt]
      congr 1
      omega
    rw [← hpow]
    field_simp [h2.ne', pow_ne_zero (i + 1) h1ρ.ne']
  calc h (avgIterate c₁ c₂ (fun _ ↦ ρ₀) x t) / (c₁ + c₂) + V t
      ≤ (1 - ρHat) ^ t * (h (x 0) / (c₁ + c₂) + V 0 +
          ∑ i ∈ Finset.Icc 1 t, ω i / ((1 - ρHat) ^ i * (1 + c₂ * ρ₀))) := hgen
    _ = (1 - ρHat) ^ t * (h (x 0) / (c₁ + c₂) + V 0) +
          (1 - ρHat) ^ t * ∑ i ∈ Finset.Icc 1 t, ω i / ((1 - ρHat) ^ i * (1 + c₂ * ρ₀)) := by
          ring
    _ = (1 - ρHat) ^ t * (h (x 0) / (c₁ + c₂) + V 0) +
          (1 + c₂ * ρ₀)⁻¹ * ∑ i ∈ Finset.range t, (1 - ρHat) ^ (t - 1 - i) * ω (i + 1) := by
          rw [hsum]

end Papers.arxiv_2108_07356
