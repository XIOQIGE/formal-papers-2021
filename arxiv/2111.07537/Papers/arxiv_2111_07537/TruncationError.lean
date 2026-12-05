module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.Consistency
public import Papers.arxiv_2111_07537.CrossAndAvgEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Landau–Lifshitz BDF2 Scheme: Full-Discretization Truncation Error

Uniform $\ell^\infty$ and discrete $\ell^2$ truncation error bounds `(consistency-2)` for the
BDF2 linear projection scheme of Cai–Chen–Wang–Xie (`arXiv:2111.07537`), under standard Lean
axioms:

1. `gridLinfNorm_truncError_le`: `‖τ^{n+2}‖_∞ ≤ C_τ (k^2 + h^2)`.
2. `truncation_error_le`: `‖τ^{n+2}‖_2 ≤ C_τ (k^2 + h^2)` (`(consistency-2)`).

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: convergence}`):
  * `\label{consistency-2}`: `gridLinfNorm_truncError_le`, `truncation_error_le`.

## Formalization Notes

* `manuscript_arXiv.tex:415–420` writes `𝒜_h ∇_h m_h = ∇_h (𝒜_x u_h, 𝒜_y v_h, 𝒜_z w_h)`
  (`literalAvgGrad`), whose off-diagonal terms incur an `Ω(h)` error (formalized on an explicit
  counterexample field in `LiteralAvgGradErrata.lean`). Using the row-wise centered operator
  `avgGradSq` restores second-order consistency `truncation_error_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Slice Calculus and Centered Average-Gradient Consistency Helpers -/

section TruncationHelpers

private lemma vecNorm_le_sqrt_three_of_comp' {v : Fin 3 → ℝ} {B : ℝ}
    (hv : ∀ a : Fin 3, |v a| ≤ B) (hB : 0 ≤ B) :
    vecNorm v ≤ Real.sqrt 3 * B := by
  rw [vecNorm_apply, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) hB)]
  refine Real.sqrt_le_sqrt ?_
  rw [vecSqNorm_eq_sum, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq : ∀ a : Fin 3, v a ^ 2 ≤ B ^ 2 := fun a ↦ by
    rw [← sq_abs (v a)]; exact sq_le_sq' (by linarith [abs_nonneg (v a), hv a]) (hv a)
  linarith [hsq 0, hsq 1, hsq 2]

private lemma update_mem_cubeDomain' {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Function.update x j s ∈ cubeDomain :=
  (mem_cubeDomain_iff _).mpr fun k ↦ by
    by_cases hk : k = j <;> simp [Function.update, hk, hs, (mem_cubeDomain_iff x).mp hx k]

private lemma contDiffOn_slice_line' {n : WithTop ℕ∞} {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ n u cubeDomain) {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) (j : Fin 3) :
    ContDiffOn ℝ n (fun s ↦ u (Function.update x j s)) (Set.Icc 0 1) := by
  have hupd : ContDiff ℝ n (fun s : ℝ ↦ Function.update x j s) :=
    contDiff_pi.mpr fun k ↦ by
      by_cases hk : k = j
      · subst hk; rw [show (fun s : ℝ ↦ Function.update x k s k) = id from funext fun _ ↦ by simp]
        exact contDiff_id
      · simpa [Function.update, hk] using contDiff_const
  exact hu.comp hupd.contDiffOn fun _ hs ↦ update_mem_cubeDomain' hx j hs

private lemma derivWithin_lincomb {f₀ f₁ f₂ : ℝ → ℝ} {c₂ : ℝ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : ContDiffOn ℝ 1 f₀ (Set.Icc 0 1)) (hf₁ : ContDiffOn ℝ 1 f₁ (Set.Icc 0 1))
    (hf₂ : ContDiffOn ℝ 1 f₂ (Set.Icc 0 1)) :
    derivWithin (fun σ ↦ 2 * f₁ σ - f₀ σ + c₂ * f₂ σ) (Set.Icc 0 1) s =
      2 * derivWithin f₁ (Set.Icc 0 1) s - derivWithin f₀ (Set.Icc 0 1) s +
        c₂ * derivWithin f₂ (Set.Icc 0 1) s := by
  have hd₀ := ((hf₀.differentiableOn (by norm_num)) s hs).hasDerivWithinAt
  have hd₁ := ((hf₁.differentiableOn (by norm_num)) s hs).hasDerivWithinAt
  have hd₂ := ((hf₂.differentiableOn (by norm_num)) s hs).hasDerivWithinAt
  exact (((hd₁.const_mul 2).sub hd₀).add (hd₂.const_mul c₂)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma iteratedDerivWithin_two_lincomb {f₀ f₁ f₂ : ℝ → ℝ} {c₂ : ℝ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hf₀ : ContDiffOn ℝ 2 f₀ (Set.Icc 0 1)) (hf₁ : ContDiffOn ℝ 2 f₁ (Set.Icc 0 1))
    (hf₂ : ContDiffOn ℝ 2 f₂ (Set.Icc 0 1)) :
    iteratedDerivWithin 2 (fun σ ↦ 2 * f₁ σ - f₀ σ + c₂ * f₂ σ) (Set.Icc 0 1) s =
      2 * iteratedDerivWithin 2 f₁ (Set.Icc 0 1) s -
        iteratedDerivWithin 2 f₀ (Set.Icc 0 1) s +
        c₂ * iteratedDerivWithin 2 f₂ (Set.Icc 0 1) s := by
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hg₀ : ContDiffOn ℝ 1 (derivWithin f₀ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have h := hf₀
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h
    exact h.2.2
  have hg₁ : ContDiffOn ℝ 1 (derivWithin f₁ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have h := hf₁
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h
    exact h.2.2
  have hg₂ : ContDiffOn ℝ 1 (derivWithin f₂ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have h := hf₂
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI01_ud] at h
    exact h.2.2
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun σ hσ ↦ derivWithin_lincomb hσ (hf₀.of_le (by norm_num))
      (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)))
      (derivWithin_lincomb hs (hf₀.of_le (by norm_num)) (hf₁.of_le (by norm_num))
        (hf₂.of_le (by norm_num))),
    derivWithin_lincomb hs hg₀ hg₁ hg₂,
    ← iteratedDerivWithin_one (f := f₀), ← iteratedDerivWithin_succ,
    ← iteratedDerivWithin_one (f := f₁), ← iteratedDerivWithin_succ,
    ← iteratedDerivWithin_one (f := f₂), ← iteratedDerivWithin_succ]

private lemma contDiffOn_lincomb {u₀ u₁ u₂ : (Fin 3 → ℝ) → ℝ} {c₂ : ℝ} {n : WithTop ℕ∞}
    (hu₀ : ContDiffOn ℝ n u₀ cubeDomain) (hu₁ : ContDiffOn ℝ n u₁ cubeDomain)
    (hu₂ : ContDiffOn ℝ n u₂ cubeDomain) :
    ContDiffOn ℝ n (fun x ↦ 2 * u₁ x - u₀ x + c₂ * u₂ x) cubeDomain :=
  ((contDiffOn_const.mul hu₁).sub hu₀).add (contDiffOn_const.mul hu₂)

private lemma avgGrad_diff_comp_bd {N : ℕ} (hN : 0 < N) {M M₂ M₃ : ℝ}
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1 : ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx3 : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun x ↦ u x a) cubeDomain)
    (hM1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |derivWithin (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M)
    (hM2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₂)
    (hM3 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 3 (fun s ↦ u (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M₃)
    (p : Fin N × Fin N × Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    |avgGradSq N h (interpVec h u) p -
        ∑ j : Fin 3, vecSqNorm (fun a ↦ derivWithin (fun s ↦
          u (Function.update (cellPoint h p) j s) a) (Set.Icc 0 1) (cellPoint h p j))| ≤
      9 * (2 * M + (M₂ + M₃)) * (M₂ + M₃) * h ^ 2 := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_le1 : h ^ 2 ≤ 1 := by
    have hh1 : h ≤ 1 := by dsimp [h]; rw [div_le_one hN_pos]; exact_mod_cast hN
    have hh_nn : 0 ≤ h := by dsimp [h]; positivity
    nlinarith
  have hx := cellPoint_mem_cubeDomain (N := N) p
  let d : Fin 3 → Fin 3 → ℝ := fun j a ↦
    derivWithin (fun s ↦ u (Function.update (cellPoint h p) j s) a) (Set.Icc 0 1)
      (cellPoint h p j)
  let g : Fin 3 → Fin 3 → ℝ := ![avgGradX N h (interpVec h u) p,
    avgGradY N h (interpVec h u) p, avgGradZ N h (interpVec h u) p]
  have hdiff : ∀ j a : Fin 3, |g j a - d j a| ≤ (M₂ + M₃) * h ^ 2 := fun j a ↦ by
    fin_cases j
    · exact avgGradX_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3 p a
    · exact avgGradY_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3 p a
    · exact avgGradZ_interpVec_sub_abs_le N hN M₂ M₃ u hbc1 hx3 hM2 hM3 p a
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM1 _ hx 0 0)
  have hM23_nn : 0 ≤ (M₂ + M₃) * h ^ 2 := le_trans (abs_nonneg _) (hdiff 0 0)
  have hM23' : 0 ≤ M₂ + M₃ := by
    have hh_pos : 0 < h ^ 2 := by dsimp [h]; positivity
    exact nonneg_of_mul_nonneg_left hM23_nn hh_pos
  have hterm : ∀ j a : Fin 3, |g j a ^ 2 - d j a ^ 2| ≤
      (2 * M + (M₂ + M₃)) * (M₂ + M₃) * h ^ 2 := fun j a ↦ by
    have hd_bd : |d j a| ≤ M := hM1 (cellPoint h p) hx j a
    have hg_bd : |g j a| ≤ M + (M₂ + M₃) * h ^ 2 := by
      have htri := abs_add_le (g j a - d j a) (d j a)
      rw [sub_add_cancel] at htri
      linarith [htri, hdiff j a, hd_bd]
    have hsum_bd : |g j a + d j a| ≤ 2 * M + (M₂ + M₃) := by
      calc |g j a + d j a| ≤ |g j a| + |d j a| := abs_add_le _ _
        _ ≤ (M + (M₂ + M₃) * h ^ 2) + M := add_le_add hg_bd hd_bd
        _ ≤ 2 * M + (M₂ + M₃) := by nlinarith
    rw [show g j a ^ 2 - d j a ^ 2 = (g j a + d j a) * (g j a - d j a) by ring, abs_mul]
    calc |g j a + d j a| * |g j a - d j a|
        ≤ (2 * M + (M₂ + M₃)) * ((M₂ + M₃) * h ^ 2) :=
          mul_le_mul hsum_bd (hdiff j a) (abs_nonneg _) (by linarith)
      _ = (2 * M + (M₂ + M₃)) * (M₂ + M₃) * h ^ 2 := by ring
  have heq : avgGradSq N h (interpVec h u) p - ∑ j : Fin 3, vecSqNorm (d j) =
      ∑ j : Fin 3, ∑ a : Fin 3, (g j a ^ 2 - d j a ^ 2) := by
    rw [avgGradSq_apply, vecGradSq_apply, Fin.sum_univ_three]
    simp only [g, vecSqNorm_eq_sum, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [heq]
  calc |∑ j : Fin 3, ∑ a : Fin 3, (g j a ^ 2 - d j a ^ 2)|
      ≤ ∑ j : Fin 3, |∑ a : Fin 3, (g j a ^ 2 - d j a ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, ∑ a : Fin 3, |g j a ^ 2 - d j a ^ 2| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ∑ _a : Fin 3, (2 * M + (M₂ + M₃)) * (M₂ + M₃) * h ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦ hterm j a
    _ = 9 * (2 * M + (M₂ + M₃)) * (M₂ + M₃) * h ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end TruncationHelpers

/-! ### 2. Modular Bounds for the Truncation Error Decomposition -/

section TruncationSubBounds

private lemma trunc_hat_lap_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1_m : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ m τ (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx4 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m τ x a) cubeDomain)
    (hM_x2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialSecondDeriv m τ x j a| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (vecLaplacian N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))))) ≤
      36 * M := by
  intro h
  let hat_mfn : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (2 : ℝ) • m (t + k) x - m t x
  have hext_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) : GridVec N) =
      interpVec h hat_mfn := by
    ext p a; simp only [extrapVec_apply, interpVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hat_mfn]
  rw [hext_eq]
  have h12 := gridLinfNorm_vecLaplacian_interpVec_le N hN (3 * M) hat_mfn
    (fun x hx j hxj a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_lincomb (c₂ := 0) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        (contDiffOn_const (c := 0))
      have heq_fn : (fun s ↦ hat_mfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a -
            m t (Function.update x j s) a + 0 * 0 := by
        ext s; simp [hat_mfn]
      rw [heq_fn, hd, hbc1_m (t + k) ht1_mem x hx j hxj a, hbc1_m t ht_mem x hx j hxj a]
      ring)
    (fun a ↦ by
      simpa only [hat_mfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using
        contDiffOn_lincomb (c₂ := 0) ((hx4 t ht_mem a).of_le (by norm_num))
          ((hx4 (t + k) ht1_mem a).of_le (by norm_num)) (contDiffOn_const (c := 0)))
    (fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := iteratedDerivWithin_two_lincomb (c₂ := 0) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        (contDiffOn_const (c := 0))
      have heq_fn : (fun s ↦ hat_mfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a -
            m t (Function.update x j s) a + 0 * 0 := by
        ext s; simp [hat_mfn]
      rw [heq_fn, hd, zero_mul, add_zero]
      have h1 := hM_x2 (t + k) ht1_mem x hx j a
      have h0 := hM_x2 t ht_mem x hx j a
      simp only [spatialSecondDeriv_apply] at h1 h0
      calc |2 * iteratedDerivWithin 2 (fun s ↦ m (t + k) (Function.update x j s) a)
              (Set.Icc 0 1) (x j) -
            iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)|
          ≤ |2 * iteratedDerivWithin 2 (fun s ↦ m (t + k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| +
              |iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| := abs_sub _ _
        _ ≤ 2 * M + M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = 3 * M := by ring)
  exact h12.trans_eq (by ring)

private lemma trunc_w_lap_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ} (hk : 0 < k)
    (ht0 : 0 ≤ t) (htT : t + 2 * k ≤ T)
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (ht2_mem : t + 2 * k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hbc1_m : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ m τ (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0)
    (hx4 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m τ x a) cubeDomain)
    (ht2_x2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialSecondDeriv m τ x j a) (Set.Icc 0 T))
    (hM_tx2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialSecondDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (vecLaplacian N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) -
      interpVec h (m (t + 2 * k)))) ≤ 12 * (M * k ^ 2) := by
  intro h
  let wfn : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (2 : ℝ) • m (t + k) x - m t x - m (t + 2 * k) x
  have hw_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) : GridVec N) -
      interpVec h (m (t + 2 * k)) = interpVec h wfn := by
    ext p a; simp only [extrapVec_apply, interpVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      wfn]
  rw [hw_eq]
  exact gridLinfNorm_vecLaplacian_interpVec_le N hN (M * k ^ 2) wfn
    (fun x hx j hxj a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_lincomb (c₂ := -1) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + 2 * k) ht2_mem a) hx j).of_le (by norm_num))
      have heq_fn : (fun s ↦ wfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a +
            (-1) * m (t + 2 * k) (Function.update x j s) a := by
        ext s; simp only [wfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn, hd, hbc1_m (t + k) ht1_mem x hx j hxj a, hbc1_m t ht_mem x hx j hxj a,
        hbc1_m (t + 2 * k) ht2_mem x hx j hxj a]
      ring)
    (fun a ↦ by
      have heq_fn : (fun x ↦ wfn x a) =
          fun x ↦ 2 * m (t + k) x a - m t x a + (-1) * m (t + 2 * k) x a := by
        ext x; simp only [wfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn]
      exact contDiffOn_lincomb (c₂ := -1) ((hx4 t ht_mem a).of_le (by norm_num))
        ((hx4 (t + k) ht1_mem a).of_le (by norm_num))
        ((hx4 (t + 2 * k) ht2_mem a).of_le (by norm_num)))
    (fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := iteratedDerivWithin_two_lincomb (c₂ := -1) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + 2 * k) ht2_mem a) hx j).of_le (by norm_num))
      have heq_fn : (fun s ↦ wfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a +
            (-1) * m (t + 2 * k) (Function.update x j s) a := by
        ext s; simp only [wfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn, hd]
      have hext := extrap_time_error_le hk ht0 htT (ht2_x2 x hx j a)
        fun s hs ↦ hM_tx2 s (Set.Ioo_subset_Icc_self hs) x hx j a
      simpa only [spatialSecondDeriv_apply, neg_one_mul, ← sub_eq_add_neg] using hext)

private lemma trunc_w_grad_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ} (hk : 0 < k)
    (ht0 : 0 ≤ t) (htT : t + 2 * k ≤ T)
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (ht2_mem : t + 2 * k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx4 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m τ x a) cubeDomain)
    (ht2_x1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialDeriv m τ x j a) (Set.Icc 0 T))
    (hM_tx1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridGradLinfNorm N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) -
      interpVec h (m (t + 2 * k))) ≤ 3 * (M * k ^ 2) := by
  intro h
  let wfn : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (2 : ℝ) • m (t + k) x - m t x - m (t + 2 * k) x
  have hw_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) -
      interpVec h (m (t + 2 * k)) : GridVec N) = interpVec h wfn := by
    ext p a; simp only [extrapVec_apply, interpVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      wfn]
  rw [hw_eq]
  exact gridGradLinfNorm_interpVec_le N hN (M * k ^ 2) wfn
    (fun a ↦ by
      have heq_fn : (fun x ↦ wfn x a) =
          fun x ↦ 2 * m (t + k) x a - m t x a + (-1) * m (t + 2 * k) x a := by
        ext x; simp only [wfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn]
      exact contDiffOn_lincomb (c₂ := -1) ((hx4 t ht_mem a).of_le (by norm_num))
        ((hx4 (t + k) ht1_mem a).of_le (by norm_num))
        ((hx4 (t + 2 * k) ht2_mem a).of_le (by norm_num)))
    (fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_lincomb (c₂ := -1) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + 2 * k) ht2_mem a) hx j).of_le (by norm_num))
      have heq_fn : (fun s ↦ wfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a +
            (-1) * m (t + 2 * k) (Function.update x j s) a := by
        ext s; simp only [wfn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn, hd]
      have hext := extrap_time_error_le hk ht0 htT (ht2_x1 x hx j a)
        fun s hs ↦ hM_tx1 s (Set.Ioo_subset_Icc_self hs) x hx j a
      simpa only [spatialDeriv_apply, neg_one_mul, ← sub_eq_add_neg] using hext)

private lemma trunc_sump_grad_le (N : ℕ) (hN : 0 < N) {T t k M : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) T) (ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T)
    (ht2_mem : t + 2 * k ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hx4 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m τ x a) cubeDomain)
    (hM_x1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m τ x j a| ≤ M) :
    let h : ℝ := 1 / (N : ℝ)
    gridGradLinfNorm N h (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) +
      interpVec h (m (t + 2 * k))) ≤ 3 * (4 * M) := by
  intro h
  let sumpfn : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun x ↦ (2 : ℝ) • m (t + k) x - m t x + m (t + 2 * k) x
  have hsump_eq : (extrapVec (interpVec h (m t)) (interpVec h (m (t + k))) +
      interpVec h (m (t + 2 * k)) : GridVec N) = interpVec h sumpfn := by
    ext p a; simp only [extrapVec_apply, interpVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sumpfn]
  rw [hsump_eq]
  exact gridGradLinfNorm_interpVec_le N hN (4 * M) sumpfn
    (fun a ↦ by
      have heq_fn : (fun x ↦ sumpfn x a) =
          fun x ↦ 2 * m (t + k) x a - m t x a + 1 * m (t + 2 * k) x a := by
        ext x; simp only [sumpfn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn]
      exact contDiffOn_lincomb (c₂ := 1) ((hx4 t ht_mem a).of_le (by norm_num))
        ((hx4 (t + k) ht1_mem a).of_le (by norm_num))
        ((hx4 (t + 2 * k) ht2_mem a).of_le (by norm_num)))
    (fun x hx j a ↦ by
      have hx_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
      have hd := derivWithin_lincomb (c₂ := 1) hx_cc
        ((contDiffOn_slice_line' (hx4 t ht_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + k) ht1_mem a) hx j).of_le (by norm_num))
        ((contDiffOn_slice_line' (hx4 (t + 2 * k) ht2_mem a) hx j).of_le (by norm_num))
      have heq_fn : (fun s ↦ sumpfn (Function.update x j s) a) =
          fun s ↦ 2 * m (t + k) (Function.update x j s) a - m t (Function.update x j s) a +
            1 * m (t + 2 * k) (Function.update x j s) a := by
        ext s; simp only [sumpfn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_fn, hd, one_mul]
      have h1 := hM_x1 (t + k) ht1_mem x hx j a
      have h0 := hM_x1 t ht_mem x hx j a
      have h2 := hM_x1 (t + 2 * k) ht2_mem x hx j a
      simp only [spatialDeriv_apply] at h1 h0 h2
      calc |2 * derivWithin (fun s ↦ m (t + k) (Function.update x j s) a) (Set.Icc 0 1) (x j) -
            derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) +
            derivWithin (fun s ↦ m (t + 2 * k) (Function.update x j s) a)
              (Set.Icc 0 1) (x j)|
          ≤ |2 * derivWithin (fun s ↦ m (t + k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j) -
              derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| +
              |derivWithin (fun s ↦ m (t + 2 * k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| := abs_add_le _ _
        _ ≤ (|2 * derivWithin (fun s ↦ m (t + k) (Function.update x j s) a)
                (Set.Icc 0 1) (x j)| +
              |derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)|) +
              M := add_le_add (abs_sub _ _) h2
        _ ≤ 2 * M + M + M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = 4 * M := by ring)

private lemma truncError_pt_decomp (N : ℕ) (h k α : ℝ) (u₀ u₁ u₂ : GridVec N)
    (p : Fin N × Fin N × Fin N) (td L₂ : Fin 3 → ℝ) (G₂ : ℝ)
    (hpde : td = -(u₂ p ⨯₃ L₂) + α • L₂ + (α * G₂) • u₂ p) :
    let hat_u := extrapVec u₀ u₁
    ((3 / (2 * k)) • u₂ p - (2 / k) • u₁ p + (1 / (2 * k)) • u₀ p) +
        (hat_u p ⨯₃ vecLaplacian N h hat_u p) - α • vecLaplacian N h u₂ p -
        (α * avgGradSq N h hat_u p) • hat_u p =
      (((3 / (2 * k)) • u₂ p - (2 / k) • u₁ p + (1 / (2 * k)) • u₀ p) - td) +
        ((hat_u p - u₂ p) ⨯₃ vecLaplacian N h hat_u p) +
        (u₂ p ⨯₃ vecLaplacian N h (hat_u - u₂) p) +
        (u₂ p ⨯₃ (vecLaplacian N h u₂ p - L₂)) -
        α • (vecLaplacian N h u₂ p - L₂) -
        (α * avgGradDot N h (hat_u + u₂) (hat_u - u₂) p) • hat_u p -
        (α * (avgGradSq N h u₂ p - G₂)) • hat_u p -
        (α * G₂) • (hat_u p - u₂ p) := by
  intro hat_u
  have hlap_diff : vecLaplacian N h hat_u p =
      vecLaplacian N h (hat_u - u₂) p + vecLaplacian N h u₂ p := by
    have hsub := congrFun (vecLaplacian_sub N h hat_u u₂) p
    ext a; have ha := congrFun hsub a; simp only [Pi.sub_apply, Pi.add_apply] at ha ⊢; linarith
  have hcr_eq : hat_u p ⨯₃ vecLaplacian N h hat_u p - u₂ p ⨯₃ L₂ =
      (hat_u p - u₂ p) ⨯₃ vecLaplacian N h hat_u p +
        u₂ p ⨯₃ vecLaplacian N h (hat_u - u₂) p +
        u₂ p ⨯₃ (vecLaplacian N h u₂ p - L₂) := by
    rw [hlap_diff]
    ext a; fin_cases a <;> simp [crossProduct] <;> ring
  have havg := avgGradSq_sub_eq N h hat_u u₂ p
  ext a
  have ha_cr := congrFun hcr_eq a
  have ha_pde := congrFun hpde a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    at ha_cr ha_pde ⊢
  rw [← havg]
  linarith [ha_cr, ha_pde]

private lemma trunc_av1_dot_bd (N : ℕ) (h M k : ℝ) (hM_nn : 0 ≤ M)
    (hat_u u₂ : GridVec N) (p : Fin N × Fin N × Fin N)
    (hsump_grad : gridGradLinfNorm N h (hat_u + u₂) ≤ 3 * (4 * M))
    (hw_grad : gridGradLinfNorm N h (hat_u - u₂) ≤ 3 * (M * k ^ 2)) :
    |avgGradDot N h (hat_u + u₂) (hat_u - u₂) p| ≤ 108 * M ^ 2 * k ^ 2 := by
  have ha1 : avgGradSq N h (hat_u + u₂) p ≤ 3 * (12 * M) ^ 2 :=
    (avgGradSq_le_three_mul_gridGradLinfNorm_sq N h (hat_u + u₂) p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridGradLinfNorm_nonneg _ _ _)
        (hsump_grad.trans_eq (by ring)) 2) (by norm_num))
  have ha2 : avgGradSq N h (hat_u - u₂) p ≤ 3 * (3 * (M * k ^ 2)) ^ 2 :=
    (avgGradSq_le_three_mul_gridGradLinfNorm_sq N h (hat_u - u₂) p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridGradLinfNorm_nonneg _ _ _) hw_grad 2)
        (by norm_num))
  have hr1 : Real.sqrt (avgGradSq N h (hat_u + u₂) p) ≤ Real.sqrt 3 * (12 * M) := by
    calc Real.sqrt (avgGradSq N h (hat_u + u₂) p)
        ≤ Real.sqrt (3 * (12 * M) ^ 2) := Real.sqrt_le_sqrt ha1
      _ = Real.sqrt 3 * Real.sqrt ((12 * M) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 3 * (12 * M) := by rw [Real.sqrt_sq (by positivity)]
  have hr2 : Real.sqrt (avgGradSq N h (hat_u - u₂) p) ≤ Real.sqrt 3 * (3 * (M * k ^ 2)) := by
    calc Real.sqrt (avgGradSq N h (hat_u - u₂) p)
        ≤ Real.sqrt (3 * (3 * (M * k ^ 2)) ^ 2) := Real.sqrt_le_sqrt ha2
      _ = Real.sqrt 3 * Real.sqrt ((3 * (M * k ^ 2)) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 3 * (3 * (M * k ^ 2)) := by rw [Real.sqrt_sq (by positivity)]
  calc |avgGradDot N h (hat_u + u₂) (hat_u - u₂) p|
      ≤ Real.sqrt (avgGradSq N h (hat_u + u₂) p) *
          Real.sqrt (avgGradSq N h (hat_u - u₂) p) := abs_avgGradDot_le _ _ _ _ _
    _ ≤ (Real.sqrt 3 * (12 * M)) * (Real.sqrt 3 * (3 * (M * k ^ 2))) :=
        mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt 3 ^ 2) * 36 * M ^ 2 * k ^ 2 := by ring
    _ = 108 * M ^ 2 * k ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring

end TruncationSubBounds

/-! ### 3. Main Truncation Error Estimates `(consistency-2)` -/

section MainTruncationBounds

/-- **Uniform $\ell^\infty$ full-discretization truncation error estimate `(consistency-2)`**:
for a classical LL solution `m ∈ C^3([0, T]; C^0) ∩ C^2([0, T]; C^2) ∩ L^∞([0, T]; C^4)` with
uniform derivative bound `M`, `um q = 𝒫_h m(q k)`, and `(n + 2) k ≤ T`, the truncation error
`truncError N h k α um n` satisfies `‖τ^{n+2}‖_∞ ≤ C_τ (k^2 + h^2)`. -/
theorem gridLinfNorm_truncError_le (N : ℕ) (hN : 0 < N) {T k α M : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hT : 0 < T)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (ht3 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 3 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (ht2_x1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialDeriv m τ x j a) (Set.Icc 0 T))
    (ht2_x2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialSecondDeriv m τ x j a) (Set.Icc 0 T))
    (hx4 : ∀ t ∈ Set.Icc 0 T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hxt2 : ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain))
    (hM_t : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M)
    (hM_tx : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 2 (fun s ↦ spatialSecondDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M)
    (hM_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧
      |spatialSecondDeriv m t x j a| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M ∧
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M)
    (n : ℕ) (hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
    gridLinfNorm (truncError N h k α um n) ≤
      (15 * M + α * M + (72 + 324 * α) * M ^ 2 + 18 * α * M ^ 3) * (k ^ 2 + h ^ 2) := by
  intro h um
  have hx₀ : (0 : Fin 3 → ℝ) ∈ cubeDomain :=
    (mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM_t 0 ⟨le_rfl, hT.le⟩ 0 hx₀ 0).1
  set t : ℝ := (n : ℝ) * k
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hk.le
  have htT : t + 2 * k ≤ T := by
    have heq : t + 2 * k = ((n + 2 : ℕ) : ℝ) * k := by push_cast; ring
    linarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, by linarith⟩
  have ht1_mem : t + k ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have ht2_mem : t + 2 * k ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, htT⟩
  have hum0 : um n = interpVec h (m t) := rfl
  have hum1 : um (n + 1) = interpVec h (m (t + k)) := by
    simp only [um, Nat.cast_add, Nat.cast_one, add_mul, one_mul, t]
  have hum2 : um (n + 2) = interpVec h (m (t + 2 * k)) := by
    simp only [um, Nat.cast_add, Nat.cast_ofNat, add_mul, t]
  have hbc1_m : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
      (x j = 0 ∨ x j = 1) → ∀ a : Fin 3,
      derivWithin (fun s ↦ m τ (Function.update x j s) a) (Set.Icc 0 1) (x j) = 0 :=
    fun τ hτ x hx j hxj a ↦ by
      simpa only [spatialDeriv_apply, Pi.zero_apply] using
        congrFun (((isLLSolution_def α T m₀ m).mp hsol).2.2.1 τ hτ x hx j hxj) a
  have hbc3_m2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3, (x j = 0 ∨ x j = 1) →
      iteratedDerivWithin 3 (fun s ↦ m (t + 2 * k) (Function.update x j s) a)
        (Set.Icc 0 1) (x j) = 0 :=
    fun x hx j a hxj ↦
      third_normal_deriv_eq_zero_of_isLLSolution hα hT hsol hx4 hxt2 ht2_mem hx hxj a
  have hhat_lap : gridLinfNorm (vecLaplacian N h (extrapVec (um n) (um (n + 1)))) ≤ 36 * M := by
    rw [hum0, hum1]
    exact trunc_hat_lap_le N hN ht_mem ht1_mem m hbc1_m hx4
      fun τ hτ x hx j a ↦ (hM_x τ hτ x hx j a).2.1
  have hw_lap : gridLinfNorm (vecLaplacian N h
      (extrapVec (um n) (um (n + 1)) - um (n + 2))) ≤ 12 * (M * k ^ 2) := by
    rw [hum0, hum1, hum2]
    exact trunc_w_lap_le N hN hk ht0 htT ht_mem ht1_mem ht2_mem m hbc1_m hx4 ht2_x2
      fun τ hτ x hx j a ↦ (hM_tx τ hτ x hx j a).2
  have hu2_lap_err : gridLinfNorm (vecLaplacian N h (um (n + 2)) -
      fun p ↦ continuousLaplacian m (t + 2 * k) (cellPoint h p)) ≤ M * h ^ 2 := by
    rw [hum2]
    exact vecLaplacian_interpVec_sub_continuousLaplacian_le N hN (t + 2 * k) m
      (fun x hx j hxj ↦ ((isLLSolution_def α T m₀ m).mp hsol).2.2.1 (t + 2 * k) ht2_mem x hx j hxj)
      hbc3_m2 (hx4 (t + 2 * k) ht2_mem)
      (fun x hx j a ↦ (hM_x (t + 2 * k) ht2_mem x hx j a).2.2.2)
  have hhat_sub_u2 : gridLinfNorm (extrapVec (um n) (um (n + 1)) - um (n + 2)) ≤
      Real.sqrt 3 * M * k ^ 2 := by
    rw [hum0, hum1, hum2]
    exact gridLinfNorm_extrap_interpVec_sub_le N hk ht0 htT m
      (fun x hx a ↦ (ht3 x hx a).of_le (by norm_num))
      fun τ hτ x hx a ↦ (hM_t τ hτ x hx a).1
  have hw_grad : gridGradLinfNorm N h (extrapVec (um n) (um (n + 1)) - um (n + 2)) ≤
      3 * (M * k ^ 2) := by
    rw [hum0, hum1, hum2]
    exact trunc_w_grad_le N hN hk ht0 htT ht_mem ht1_mem ht2_mem m hx4 ht2_x1
      fun τ hτ x hx j a ↦ (hM_tx τ hτ x hx j a).1
  have hsump_grad : gridGradLinfNorm N h (extrapVec (um n) (um (n + 1)) + um (n + 2)) ≤
      3 * (4 * M) := by
    rw [hum0, hum1, hum2]
    exact trunc_sump_grad_le N hN ht_mem ht1_mem ht2_mem m hx4
      fun τ hτ x hx j a ↦ (hM_x τ hτ x hx j a).1
  have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [gridLinfNorm_le_iff (by positivity)]
  intro p
  set x := cellPoint h p
  have hx : x ∈ cubeDomain := cellPoint_mem_cubeDomain (N := N) p
  have hu2_val : um (n + 2) p = m (t + 2 * k) x := by rw [hum2, interpVec_apply]
  have hu1_val : um (n + 1) p = m (t + k) x := by rw [hum1, interpVec_apply]
  have hu0_val : um n p = m t x := by rw [hum0, interpVec_apply]
  have hpde : timeDeriv T m (t + 2 * k) x =
      -(um (n + 2) p ⨯₃ continuousLaplacian m (t + 2 * k) x) +
        α • continuousLaplacian m (t + 2 * k) x +
        (α * continuousGradSq m (t + 2 * k) x) • um (n + 2) p := by
    rw [hu2_val]; exact ((isLLSolution_def α T m₀ m).mp hsol).1 (t + 2 * k) ht2_mem x hx
  have hu2_unit : vecNorm (um (n + 2) p) = 1 := by
    rw [hu2_val]; exact ((isLLSolution_def α T m₀ m).mp hsol).2.1 (t + 2 * k) ht2_mem x hx
  have hhat_norm : vecNorm (extrapVec (um n) (um (n + 1)) p) ≤ 3 := by
    have hu1_unit : vecNorm (um (n + 1) p) = 1 := by
      rw [hu1_val]; exact ((isLLSolution_def α T m₀ m).mp hsol).2.1 (t + k) ht1_mem x hx
    have hu0_unit : vecNorm (um n p) = 1 := by
      rw [hu0_val]; exact ((isLLSolution_def α T m₀ m).mp hsol).2.1 t ht_mem x hx
    rw [extrapVec_apply]
    calc vecNorm ((2 : ℝ) • um (n + 1) p - um n p)
        ≤ vecNorm ((2 : ℝ) • um (n + 1) p) + vecNorm (um n p) := vecNorm_sub_le _ _
      _ = 2 * vecNorm (um (n + 1) p) + vecNorm (um n p) := by
          rw [vecNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 3 := by rw [hu1_unit, hu0_unit]; ring
  set hat_u := extrapVec (um n) (um (n + 1))
  set u₂ := um (n + 2)
  set L₂ := continuousLaplacian m (t + 2 * k) x
  set G₂ := continuousGradSq m (t + 2 * k) x
  have hdecomp := truncError_pt_decomp N h k α (um n) (um (n + 1)) u₂ p
    (timeDeriv T m (t + 2 * k) x) L₂ G₂ hpde
  have hb_time : vecNorm (((3 / (2 * k)) • u₂ p - (2 / k) • um (n + 1) p +
      (1 / (2 * k)) • um n p) - timeDeriv T m (t + 2 * k) x) ≤ 2 * M * k ^ 2 := by
    have hcomp : ∀ a : Fin 3,
        |(((3 / (2 * k)) • u₂ p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) -
          timeDeriv T m (t + 2 * k) x) a| ≤ (5 / 6 : ℝ) * M * k ^ 2 := fun a ↦ by
      have hbdf := bdf2_time_diff_error_le hk ht0 htT (ht3 x hx a)
        fun s hs ↦ (hM_t s (Set.Ioo_subset_Icc_self hs) x hx a).2
      have hteq :
          (((3 / (2 * k)) • u₂ p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) -
            timeDeriv T m (t + 2 * k) x) a =
          ((3 / 2 : ℝ) * m (t + 2 * k) x a - 2 * m (t + k) x a + (1 / 2 : ℝ) * m t x a) / k -
            derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) (t + 2 * k) := by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, timeDeriv_apply,
          u₂, hu2_val, hu1_val, hu0_val]
        ring
      rw [hteq]; exact hbdf
    calc vecNorm (((3 / (2 * k)) • u₂ p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) -
          timeDeriv T m (t + 2 * k) x)
        ≤ Real.sqrt 3 * ((5 / 6 : ℝ) * M * k ^ 2) :=
          vecNorm_le_sqrt_three_of_comp' hcomp (by positivity)
      _ ≤ 2 * ((5 / 6 : ℝ) * M * k ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrt3_le2 (by positivity)
      _ ≤ 2 * M * k ^ 2 := by nlinarith [mul_nonneg hM_nn (sq_nonneg k)]
  have hhat_sub_pt : vecNorm (hat_u p - u₂ p) ≤ 2 * M * k ^ 2 := by
    calc vecNorm (hat_u p - u₂ p) ≤ gridLinfNorm (hat_u - u₂) :=
          vecNorm_le_gridLinfNorm (hat_u - u₂) p
      _ ≤ Real.sqrt 3 * M * k ^ 2 := hhat_sub_u2
      _ = Real.sqrt 3 * (M * k ^ 2) := by ring
      _ ≤ 2 * (M * k ^ 2) := mul_le_mul_of_nonneg_right hsqrt3_le2 (by positivity)
      _ = 2 * M * k ^ 2 := by ring
  have hb_cr1 : vecNorm ((hat_u p - u₂ p) ⨯₃ vecLaplacian N h hat_u p) ≤ 72 * M ^ 2 * k ^ 2 := by
    have hl := (vecNorm_le_gridLinfNorm (vecLaplacian N h hat_u) p).trans hhat_lap
    calc vecNorm ((hat_u p - u₂ p) ⨯₃ vecLaplacian N h hat_u p)
        ≤ vecNorm (hat_u p - u₂ p) * vecNorm (vecLaplacian N h hat_u p) := vecNorm_cross_le _ _
      _ ≤ (2 * M * k ^ 2) * (36 * M) :=
          mul_le_mul hhat_sub_pt hl (vecNorm_nonneg _) (by positivity)
      _ = 72 * M ^ 2 * k ^ 2 := by ring
  have hb_cr2 : vecNorm (u₂ p ⨯₃ vecLaplacian N h (hat_u - u₂) p) ≤ 12 * M * k ^ 2 := by
    have hl := (vecNorm_le_gridLinfNorm (vecLaplacian N h (hat_u - u₂)) p).trans hw_lap
    calc vecNorm (u₂ p ⨯₃ vecLaplacian N h (hat_u - u₂) p)
        ≤ vecNorm (u₂ p) * vecNorm (vecLaplacian N h (hat_u - u₂) p) := vecNorm_cross_le _ _
      _ ≤ 1 * (12 * (M * k ^ 2)) := by rw [hu2_unit]; exact mul_le_mul_of_nonneg_left hl zero_le_one
      _ = 12 * M * k ^ 2 := by ring
  have hlap_u2_err : vecNorm (vecLaplacian N h u₂ p - L₂) ≤ M * h ^ 2 :=
    (vecNorm_le_gridLinfNorm
      (vecLaplacian N h u₂ - fun q ↦ continuousLaplacian m (t + 2 * k) (cellPoint h q)) p).trans
      hu2_lap_err
  have hb_cr3 : vecNorm (u₂ p ⨯₃ (vecLaplacian N h u₂ p - L₂)) ≤ M * h ^ 2 := by
    calc vecNorm (u₂ p ⨯₃ (vecLaplacian N h u₂ p - L₂))
        ≤ vecNorm (u₂ p) * vecNorm (vecLaplacian N h u₂ p - L₂) := vecNorm_cross_le _ _
      _ ≤ 1 * (M * h ^ 2) := by
          rw [hu2_unit]; exact mul_le_mul_of_nonneg_left hlap_u2_err zero_le_one
      _ = M * h ^ 2 := one_mul _
  have hb_lap : vecNorm (α • (vecLaplacian N h u₂ p - L₂)) ≤ α * M * h ^ 2 := by
    rw [vecNorm_smul, abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left hlap_u2_err hα.le).trans_eq (by ring)
  have hb_av1 : vecNorm ((α * avgGradDot N h (hat_u + u₂) (hat_u - u₂) p) • hat_u p) ≤
      324 * α * M ^ 2 * k ^ 2 := by
    have hdot := trunc_av1_dot_bd N h M k hM_nn hat_u u₂ p hsump_grad hw_grad
    rw [vecNorm_smul, abs_mul, abs_of_pos hα]
    calc α * |avgGradDot N h (hat_u + u₂) (hat_u - u₂) p| * vecNorm (hat_u p)
        ≤ α * (108 * M ^ 2 * k ^ 2) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdot hα.le) hhat_norm (vecNorm_nonneg _)
            (by positivity)
      _ = 324 * α * M ^ 2 * k ^ 2 := by ring
  have hb_av2 : vecNorm ((α * (avgGradSq N h u₂ p - G₂)) • hat_u p) ≤
      216 * α * M ^ 2 * h ^ 2 := by
    have hdiff := avgGrad_diff_comp_bd hN (m (t + 2 * k))
      (fun y hy j hxj a ↦ hbc1_m (t + 2 * k) ht2_mem y hy j hxj a)
      (fun a ↦ (hx4 (t + 2 * k) ht2_mem a).of_le (by norm_num))
      (fun y hy j a ↦ by
        simpa only [spatialDeriv_apply] using (hM_x (t + 2 * k) ht2_mem y hy j a).1)
      (fun y hy j a ↦ by
        simpa only [spatialSecondDeriv_apply] using (hM_x (t + 2 * k) ht2_mem y hy j a).2.1)
      (fun y hy j a ↦ (hM_x (t + 2 * k) ht2_mem y hy j a).2.2.1) p
    have hsq_eq : avgGradSq N h u₂ p - G₂ = avgGradSq N h (interpVec h (m (t + 2 * k))) p -
        ∑ j : Fin 3, vecSqNorm (fun a ↦ derivWithin
          (fun s ↦ m (t + 2 * k) (Function.update (cellPoint h p) j s) a)
          (Set.Icc 0 1) (cellPoint h p j)) := by
      simp only [u₂, hum2, G₂, continuousGradSq_apply, x]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦
        congrArg vecSqNorm (funext fun a ↦ spatialDeriv_apply _ _ _ _ a)
    have hdiff' : |avgGradSq N h u₂ p - G₂| ≤ 72 * M ^ 2 * h ^ 2 := by
      rw [hsq_eq]; exact hdiff.trans_eq (by ring)
    rw [vecNorm_smul, abs_mul, abs_of_pos hα]
    calc α * |avgGradSq N h u₂ p - G₂| * vecNorm (hat_u p)
        ≤ α * (72 * M ^ 2 * h ^ 2) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff' hα.le) hhat_norm (vecNorm_nonneg _)
            (by positivity)
      _ = 216 * α * M ^ 2 * h ^ 2 := by ring
  have hb_av3 : vecNorm ((α * G₂) • (hat_u p - u₂ p)) ≤ 18 * α * M ^ 3 * k ^ 2 := by
    have hG2_nn : 0 ≤ G₂ := by
      dsimp [G₂]; rw [continuousGradSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ vecSqNorm_nonneg _
    have hG2_le : G₂ ≤ 9 * M ^ 2 := by
      dsimp [G₂]; rw [continuousGradSq_apply, Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3, vecSqNorm (spatialDeriv m (t + 2 * k) x j) ≤ 3 * M ^ 2 := fun j ↦ by
        rw [vecSqNorm_eq_sum]
        have hcomp : ∀ a : Fin 3, spatialDeriv m (t + 2 * k) x j a ^ 2 ≤ M ^ 2 := fun a ↦ by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (spatialDeriv m (t + 2 * k) x j a),
            (hM_x (t + 2 * k) ht2_mem x hx j a).1]) (hM_x (t + 2 * k) ht2_mem x hx j a).1
        linarith [hcomp 0, hcomp 1, hcomp 2]
      linarith [hterm 0, hterm 1, hterm 2]
    rw [vecNorm_smul, abs_of_nonneg (mul_nonneg hα.le hG2_nn)]
    calc α * G₂ * vecNorm (hat_u p - u₂ p)
        ≤ α * (9 * M ^ 2) * (2 * M * k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG2_le hα.le) hhat_sub_pt (vecNorm_nonneg _)
            (by positivity)
      _ = 18 * α * M ^ 3 * k ^ 2 := by ring
  have htri : vecNorm (truncError N h k α um n p) ≤
      vecNorm (((3 / (2 * k)) • u₂ p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) -
        timeDeriv T m (t + 2 * k) x) +
      vecNorm ((hat_u p - u₂ p) ⨯₃ vecLaplacian N h hat_u p) +
      vecNorm (u₂ p ⨯₃ vecLaplacian N h (hat_u - u₂) p) +
      vecNorm (u₂ p ⨯₃ (vecLaplacian N h u₂ p - L₂)) +
      vecNorm (α • (vecLaplacian N h u₂ p - L₂)) +
      vecNorm ((α * avgGradDot N h (hat_u + u₂) (hat_u - u₂) p) • hat_u p) +
      vecNorm ((α * (avgGradSq N h u₂ p - G₂)) • hat_u p) +
      vecNorm ((α * G₂) • (hat_u p - u₂ p)) := by
    rw [truncError_apply, hdecomp]
    dsimp only [hat_u]
    refine (vecNorm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (vecNorm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (vecNorm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (vecNorm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (vecNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (vecNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact vecNorm_add_le _ _
  have hk2_nn : 0 ≤ k ^ 2 := sq_nonneg k
  have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
  have h15 : 14 * M * k ^ 2 + M * h ^ 2 ≤ 15 * M * (k ^ 2 + h ^ 2) := by
    have : 0 ≤ M * h ^ 2 := mul_nonneg hM_nn hh2_nn
    have : 0 ≤ M * k ^ 2 := mul_nonneg hM_nn hk2_nn
    linarith
  have haM : α * M * h ^ 2 ≤ α * M * (k ^ 2 + h ^ 2) := by
    rw [mul_add]
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hα.le hM_nn) hk2_nn)
  have h72 : 72 * M ^ 2 * k ^ 2 ≤ 72 * M ^ 2 * (k ^ 2 + h ^ 2) := by
    rw [mul_add]
    exact le_add_of_nonneg_right (by positivity)
  have h324 : 324 * α * M ^ 2 * k ^ 2 + 216 * α * M ^ 2 * h ^ 2 ≤
      324 * α * M ^ 2 * (k ^ 2 + h ^ 2) := by
    have : 0 ≤ 108 * α * M ^ 2 * h ^ 2 := by positivity
    linarith
  have h18 : 18 * α * M ^ 3 * k ^ 2 ≤ 18 * α * M ^ 3 * (k ^ 2 + h ^ 2) := by
    rw [mul_add]
    exact le_add_of_nonneg_right (by positivity)
  linarith

/-- **Discrete $\ell^2$ truncation error estimate `(consistency-2)`**:
under the regularity hypotheses of `gridLinfNorm_truncError_le`,
`‖τ^{n+2}‖_2 ≤ C_τ (k^2 + h^2)` on `h = 1 / N`. -/
theorem truncation_error_le (N : ℕ) (hN : 0 < N) {T k α M : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hT : 0 < T)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (ht3 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 3 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (ht2_x1 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialDeriv m τ x j a) (Set.Icc 0 T))
    (ht2_x2 : ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      ContDiffOn ℝ 2 (fun τ ↦ spatialSecondDeriv m τ x j a) (Set.Icc 0 T))
    (hx4 : ∀ t ∈ Set.Icc 0 T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hxt2 : ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain))
    (hM_t : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M)
    (hM_tx : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ spatialDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M ∧
      |iteratedDerivWithin 2 (fun s ↦ spatialSecondDeriv m s x j a) (Set.Icc 0 T) τ| ≤ M)
    (hM_x : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ j a : Fin 3,
      |spatialDeriv m t x j a| ≤ M ∧
      |spatialSecondDeriv m t x j a| ≤ M ∧
      |iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M ∧
      |iteratedDerivWithin 4 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)| ≤ M)
    (n : ℕ) (hnT : ((n + 2 : ℕ) : ℝ) * k ≤ T) :
    let h : ℝ := 1 / (N : ℝ)
    let um : ℕ → GridVec N := fun q ↦ interpVec h (m ((q : ℝ) * k))
    gridL2Norm N h (truncError N h k α um n) ≤
      (15 * M + α * M + (72 + 324 * α) * M ^ 2 + 18 * α * M ^ 3) * (k ^ 2 + h ^ 2) := by
  intro h um
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hNh : (N : ℝ) * h ≤ 1 := by
    dsimp [h]; rw [mul_one_div_cancel hN_pos.ne']
  exact (gridL2Norm_le_gridLinfNorm N hN hh_nn hNh (truncError N h k α um n)).trans
    (gridLinfNorm_truncError_le N hN hk hα hT hsol ht3 ht2_x1 ht2_x2 hx4 hxt2 hM_t hM_tx hM_x
      n hnT)

end MainTruncationBounds

end Papers.arxiv_2111_07537
