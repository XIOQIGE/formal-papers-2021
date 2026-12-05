module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.TriangleEstimates
public import Papers.arxiv_2110_07264.CylinderEstimates
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Cover estimates, word equivalence classes, and transfer matrices

This module formalizes:
1. **Lemma 4.1 (`dimH_rauzyGasket_le_of_tendsto`)**: if
   $X_n = \sum_{|\underline{i}| = n} \mathrm{area}(\Delta_{\underline{i}})^\delta
   \mathrm{diam}(\Delta_{\underline{i}})^{1-\delta} \to 0$ as $n \to \infty$, then
   $\dim_H(\mathcal{G}) \le 1 + \delta$.
2. **Definitions 2.1–2.6**: the word index set $\mathcal{V}$, the $S_3$ orbit equivalence $\sim$,
   word adjacency $\underline{v} \mapsto_j \underline{v}'$, the finite matrix $B$, the sequences
   $a_k, b_k$, and the infinite matrix $D$ together with the series identity for
   $\sum_{k=1}^\infty (D^k)_{\ostar, \ostar}$.
3. **Definitions 4.2–4.3**: the cylinder partition of $\{0, 1, 2\}^n$ for $n > m$ into
   $A_{n, \underline{v}}$, $A_{n, k}$, and constant words, and the component sums
   $X_{n, \underline{v}}$ and $X_{n, k}$.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology
open scoped Matrix MeasureTheory NNReal ENNReal

/-! ## Section 4.1: Covering triangles by balls and Lemma 4.1 -/

/-- The level-$n$ cover sum
$X_n = \sum_{|\underline{i}| = n} \mathrm{area}(\Delta_{\underline{i}})^\delta
\mathrm{diam}(\Delta_{\underline{i}})^{1-\delta}$. -/
noncomputable def X_total (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ w : Fin n → Fin 3, wordArea w ^ δ * wordDiam w ^ (1 - δ)

lemma X_total_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ X_total n δ :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Real.rpow_nonneg (wordArea_pos w).le _) (Real.rpow_nonneg (wordDiam_nonneg w) _)

/-- Exact area identity in the simplex plane: for $A, B, C \in \Delta$,
$2\,\mathrm{triangleArea}(A, B, C) =
\sqrt{\|B - A\|^2 \|C - A\|^2 - \langle B - A, C - A \rangle^2}$. -/
private lemma two_mul_triangleArea_eq_sqrt {p : Fin 3 → Vec3} (hp : ∀ r, p r ∈ stdSimplex3) :
    let u := p 1 - p 0
    let v := p 2 - p 0
    2 * triangleArea p = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - @inner ℝ _ _ u v ^ 2) := by
  dsimp only
  have hsum0 : (p 0) 0 + (p 0) 1 + (p 0) 2 = 1 := by simpa [Fin.sum_univ_three] using (hp 0).2
  have hsum1 : (p 1) 0 + (p 1) 1 + (p 1) 2 = 1 := by simpa [Fin.sum_univ_three] using (hp 1).2
  have hsum2 : (p 2) 0 + (p 2) 1 + (p 2) 2 = 1 := by simpa [Fin.sum_univ_three] using (hp 2).2
  have hdet : Matrix.det (Matrix.of fun i r : Fin 3 ↦ p r i) =
      ((p 1) 0 - (p 0) 0) * ((p 2) 1 - (p 0) 1) - ((p 1) 1 - (p 0) 1) * ((p 2) 0 - (p 0) 0) := by
    have hp02 : (p 0) 2 = 1 - (p 0) 0 - (p 0) 1 := by linarith
    have hp12 : (p 1) 2 = 1 - (p 1) 0 - (p 1) 1 := by linarith
    have hp22 : (p 2) 2 = 1 - (p 2) 0 - (p 2) 1 := by linarith
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    rw [hp02, hp12, hp22]
    ring
  have hnorm_u : ‖p 1 - p 0‖ ^ 2 =
      ((p 1) 0 - (p 0) 0) ^ 2 + ((p 1) 1 - (p 0) 1) ^ 2 + ((p 1) 2 - (p 0) 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_v : ‖p 2 - p 0‖ ^ 2 =
      ((p 2) 0 - (p 0) 0) ^ 2 + ((p 2) 1 - (p 0) 1) ^ 2 + ((p 2) 2 - (p 0) 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hinner : @inner ℝ _ _ (p 1 - p 0) (p 2 - p 0) =
      ((p 1) 0 - (p 0) 0) * ((p 2) 0 - (p 0) 0) +
      ((p 1) 1 - (p 0) 1) * ((p 2) 1 - (p 0) 1) +
      ((p 1) 2 - (p 0) 2) * ((p 2) 2 - (p 0) 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hlagrange : ‖p 1 - p 0‖ ^ 2 * ‖p 2 - p 0‖ ^ 2 - @inner ℝ _ _ (p 1 - p 0) (p 2 - p 0) ^ 2 =
      (Real.sqrt 3 * |Matrix.det (Matrix.of fun i r : Fin 3 ↦ p r i)|) ^ 2 := by
    rw [hnorm_u, hnorm_v, hinner, hdet, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have hu2 : (p 1) 2 - (p 0) 2 = -(((p 1) 0 - (p 0) 0) + ((p 1) 1 - (p 0) 1)) := by linarith
    have hv2 : (p 2) 2 - (p 0) 2 = -(((p 2) 0 - (p 0) 0) + ((p 2) 1 - (p 0) 1)) := by linarith
    rw [hu2, hv2]
    ring
  rw [hlagrange, Real.sqrt_sq (by positivity)]
  simp [triangleArea_def]
  ring

/-- **Geometric covering lemma (Figure 2 / Lemma 4.1)**: each cylinder triangle
$\Delta_{\underline{i}}$ satisfies $\mathrm{area}(\Delta_{\underline{i}}) \le
\frac{1}{2}\mathrm{diam}(\Delta_{\underline{i}})^2$ and can be covered by
$N \le \frac{2\,\mathrm{diam}(\Delta_{\underline{i}})^2}{\mathrm{area}(\Delta_{\underline{i}})}$
closed balls of radius $\frac{3\,\mathrm{area}(\Delta_{\underline{i}})}
{\mathrm{diam}(\Delta_{\underline{i}})}$. -/
theorem triangle_covered_by_balls {n : ℕ} (w : Fin n → Fin 3) :
    2 * wordArea w ≤ wordDiam w ^ 2 ∧
    ∃ (N : ℕ) (c : Fin N → Vec3),
      (N : ℝ) ≤ 2 * wordDiam w ^ 2 / wordArea w ∧
      wordSimplex w ⊆ ⋃ k : Fin N,
        Metric.closedBall (c k) (3 * wordArea w / wordDiam w) := by
  let q : Fin 3 → Vec3 := fun r ↦ wordMap w (simplexVertex r)
  have hq : ∀ r, q r ∈ stdSimplex3 := fun r ↦
    wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 r)
  have hd_pos : 0 < wordDiam w := wordDiam_pos w
  have ha_pos : 0 < wordArea w := wordArea_pos w
  let d : ℝ := wordDiam w
  let a : ℝ := 2 * wordArea w / d
  have ha_gt : 0 < a := by positivity
  have hex_perm : ∃ σ : Equiv.Perm (Fin 3), dist (q (σ 1)) (q (σ 0)) = d := by
    have hle01 : dist (q 1) (q 0) ≤ d := vertex_dist_le_wordDiam w 1 0
    have hle12 : dist (q 2) (q 1) ≤ d := vertex_dist_le_wordDiam w 2 1
    have hle02 : dist (q 0) (q 2) ≤ d := vertex_dist_le_wordDiam w 0 2
    have hmax_of : ∀ (a b c : Vec3), dist b c ≤ dist a b → dist c a ≤ dist a b →
        ∀ j l : Fin 3, dist (![a, b, c] j) (![a, b, c] l) ≤ dist a b := by
      intro a b c hbc hca j l
      fin_cases j <;> fin_cases l <;> simp only [dist_self]
      all_goals first
        | exact dist_nonneg
        | exact le_rfl | exact (dist_comm _ _).le
        | exact hbc | exact (dist_comm _ _).trans_le hbc
        | exact hca | exact (dist_comm _ _).trans_le hca
    by_cases h1 : dist (q 2) (q 1) ≤ dist (q 1) (q 0) ∧ dist (q 0) (q 2) ≤ dist (q 1) (q 0)
    · refine ⟨1, le_antisymm hle01 (wordDiam_le_of_vertex_dist w dist_nonneg fun j l ↦ ?_)⟩
      change dist (q j) (q l) ≤ dist (q 1) (q 0)
      have h := hmax_of (q 1) (q 0) (q 2) h1.2 h1.1
      fin_cases j <;> fin_cases l
      · exact h 1 1
      · exact h 1 0
      · exact h 1 2
      · exact h 0 1
      · exact h 0 0
      · exact h 0 2
      · exact h 2 1
      · exact h 2 0
      · exact h 2 2
    · by_cases h2 : dist (q 0) (q 2) ≤ dist (q 2) (q 1)
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
            left_inv := fun i ↦ by fin_cases i <;> rfl,
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        refine ⟨σ, le_antisymm hle12 (wordDiam_le_of_vertex_dist w dist_nonneg fun j l ↦ ?_)⟩
        change dist (q j) (q l) ≤ dist (q 2) (q 1)
        have h1' : dist (q 1) (q 0) ≤ dist (q 2) (q 1) := by
          by_contra hlt; exact h1 ⟨le_of_not_ge hlt, h2.trans (le_of_not_ge hlt)⟩
        have h := hmax_of (q 2) (q 1) (q 0) h1' h2
        fin_cases j <;> fin_cases l
        · exact h 2 2
        · exact h 2 1
        · exact h 2 0
        · exact h 1 2
        · exact h 1 1
        · exact h 1 0
        · exact h 0 2
        · exact h 0 1
        · exact h 0 0
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
            left_inv := fun i ↦ by fin_cases i <;> rfl,
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        refine ⟨σ, le_antisymm hle02 (wordDiam_le_of_vertex_dist w dist_nonneg fun j l ↦ ?_)⟩
        change dist (q j) (q l) ≤ dist (q 0) (q 2)
        have h2' : dist (q 2) (q 1) ≤ dist (q 0) (q 2) := le_of_not_ge h2
        have h1' : dist (q 1) (q 0) ≤ dist (q 0) (q 2) := by
          by_contra hlt; exact h1 ⟨h2'.trans (le_of_not_ge hlt), le_of_not_ge hlt⟩
        have h := hmax_of (q 0) (q 2) (q 1) h2' h1'
        fin_cases j <;> fin_cases l
        · exact h 0 0
        · exact h 0 2
        · exact h 0 1
        · exact h 2 0
        · exact h 2 2
        · exact h 2 1
        · exact h 1 0
        · exact h 1 2
        · exact h 1 1
  obtain ⟨σ, hAB⟩ := hex_perm
  let A := q (σ 0)
  let B := q (σ 1)
  let C := q (σ 2)
  let u := B - A
  let v := C - A
  have hu_norm : ‖u‖ = d := by simpa [u, dist_eq_norm] using hAB
  have hv_le : ‖v‖ ≤ d := by
    simpa [v, dist_eq_norm] using vertex_dist_le_wordDiam w (σ 2) (σ 0)
  have hCB_le : ‖v - u‖ ≤ d := by
    have : v - u = C - B := by unfold u v; abel
    rw [this]
    simpa [dist_eq_norm] using vertex_dist_le_wordDiam w (σ 2) (σ 1)
  have harea_eq : 2 * wordArea w = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - @inner ℝ _ _ u v ^ 2) := by
    have hperm_area : triangleArea (q ∘ σ) = wordArea w := by
      simp only [wordArea_def, triangleArea_def]
      have hmat : (Matrix.of fun i r : Fin 3 ↦ (q ∘ σ) r i) =
          (Matrix.of fun i r : Fin 3 ↦ q r i).submatrix id σ := rfl
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [← Matrix.det_transpose, hmat, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose, abs_mul, hsign, one_mul]
    rw [← hperm_area]
    exact two_mul_triangleArea_eq_sqrt fun r ↦ hq (σ r)
  let uHat : Vec3 := d⁻¹ • u
  have huHat_norm : ‖uHat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), hu_norm,
      inv_mul_cancel₀ hd_pos.ne']
  let sC : ℝ := @inner ℝ _ _ v uHat
  let wC : Vec3 := v - sC • uHat
  have hwC_orth : @inner ℝ _ _ wC uHat = 0 := by
    simp only [wC, sC, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, huHat_norm, one_pow, mul_one, sub_self]
  have hsC_nonneg : 0 ≤ sC := by
    have h1 : ‖v - u‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCB_le 2
    rw [norm_sub_sq_real, hu_norm] at h1
    have h2 : 0 ≤ @inner ℝ _ _ v u := by
      linarith [sq_nonneg ‖v‖]
    simp only [sC, uHat, inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 hd_pos.le) h2
  have hsC_le : sC ≤ d := by
    calc sC ≤ ‖v‖ * ‖uHat‖ := real_inner_le_norm v uHat
      _ = ‖v‖ := by rw [huHat_norm, mul_one]
      _ ≤ d := hv_le
  have hpyth : ‖v‖ ^ 2 = sC ^ 2 + ‖wC‖ ^ 2 := by
    have hv_eq : v = sC • uHat + wC := by simp [wC]
    calc ‖v‖ ^ 2 = ‖sC • uHat + wC‖ ^ 2 := by rw [← hv_eq]
      _ = ‖sC • uHat‖ ^ 2 + 2 * @inner ℝ _ _ (sC • uHat) wC + ‖wC‖ ^ 2 := norm_add_sq_real _ _
      _ = sC ^ 2 + ‖wC‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, huHat_norm, mul_one, sq_abs, inner_smul_left,
          RCLike.conj_to_real, real_inner_comm, hwC_orth]
        ring
  have hwC_norm : ‖wC‖ = a := by
    have hinner_uv : @inner ℝ _ _ u v = d * sC := by
      have hu_eq : u = d • uHat := by
        dsimp only [uHat]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hu_eq, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hsq : (d * ‖wC‖) ^ 2 = (2 * wordArea w) ^ 2 := by
      rw [harea_eq, Real.sq_sqrt (by
        rw [hu_norm, hinner_uv, hpyth]; nlinarith [sq_nonneg ‖wC‖])]
      rw [hu_norm, hinner_uv, hpyth]
      ring
    have heq : d * ‖wC‖ = 2 * wordArea w := by
      nlinarith [mul_nonneg hd_pos.le (norm_nonneg wC), wordArea_pos w]
    simp only [a]
    rw [← heq, mul_div_cancel_left₀ _ hd_pos.ne']
  have ha_le_d : a ≤ d := by
    rw [← hwC_norm]
    have hsq : ‖wC‖ ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_nonneg sC, pow_le_pow_left₀ (norm_nonneg _) hv_le 2]
    nlinarith [norm_nonneg wC, hd_pos]
  have harea_le : 2 * wordArea w ≤ wordDiam w ^ 2 := by
    have h1 : a * d ≤ d * d := mul_le_mul_of_nonneg_right ha_le_d hd_pos.le
    have had : a * d = 2 * wordArea w := div_mul_cancel₀ _ hd_pos.ne'
    simpa [d, sq, had] using h1
  refine ⟨harea_le, ?_⟩
  let N : ℕ := Nat.floor (d / a) + 1
  refine ⟨N, fun k : Fin N ↦ A + (((k.val : ℝ) + 1 / 2) * a) • uHat, ?_, ?_⟩
  · have hfloor : (Nat.floor (d / a) : ℝ) ≤ d / a := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ d / a := (one_le_div ha_gt).2 ha_le_d
    have hN : (N : ℝ) ≤ 2 * (d / a) := by
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc (N : ℝ) ≤ 2 * (d / a) := hN
      _ = wordDiam w ^ 2 / wordArea w := by
          simp only [a, d]
          field_simp [hd_pos.ne', ha_pos.ne']
      _ ≤ 2 * wordDiam w ^ 2 / wordArea w := by
          rw [mul_div_assoc]
          have : 0 ≤ wordDiam w ^ 2 / wordArea w := by positivity
          linarith only [this]
  · intro x hx
    rw [wordSimplex_eq_convexHull, mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨ι, _, t, p, ht0, ht1, hp, rfl⟩ := hx
    choose rp hrp using hp
    let wt : Fin 3 → ℝ := fun j ↦ ∑ i ∈ univ.filter (fun i : ι ↦ σ.symm (rp i) = j), t i
    have hwt0 : ∀ j, 0 ≤ wt j := fun j ↦ Finset.sum_nonneg fun i _ ↦ ht0 i
    have hwt_sum : wt 0 + wt 1 + wt 2 = 1 := by
      rw [← Fin.sum_univ_three]
      have hpart : (∑ j ∈ (univ : Finset (Fin 3)),
          ∑ i ∈ univ.filter (fun i : ι ↦ σ.symm (rp i) = j), t i) = ∑ i : ι, t i :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) t
      exact hpart.trans ht1
    have hx_comb : (∑ i : ι, t i • p i) = wt 0 • A + wt 1 • B + wt 2 • C := by
      have hpart : (∑ j ∈ (univ : Finset (Fin 3)),
          ∑ i ∈ univ.filter (fun i : ι ↦ σ.symm (rp i) = j), t i • p i) = ∑ i : ι, t i • p i :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ t i • p i)
      rw [← hpart, Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3,
          (∑ i ∈ univ.filter (fun i : ι ↦ σ.symm (rp i) = j), t i • p i) = wt j • q (σ j) := by
        intro j
        dsimp only [wt]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hidx : σ.symm (rp i) = j := (Finset.mem_filter.1 hi).2
        have hrpi : rp i = σ j := by rw [← hidx, Equiv.apply_symm_apply]
        rw [← hrp i, hrpi]
      rw [hterm 0, hterm 1, hterm 2]
    let τ : ℝ := wt 1 * d + wt 2 * sC
    have hτ0 : 0 ≤ τ := by
      have := hwt0 1; have := hwt0 2
      positivity
    have hτd : τ ≤ d := by
      have h1 : wt 2 * sC ≤ wt 2 * d := mul_le_mul_of_nonneg_left hsC_le (hwt0 2)
      have h2 : wt 1 + wt 2 ≤ 1 := by linarith [hwt0 0]
      nlinarith
    have hx_diff : (∑ i : ι, t i • p i) - A = τ • uHat + wt 2 • wC := by
      have hA_comb : (wt 0 + wt 1 + wt 2) • A = A := by rw [hwt_sum, one_smul]
      have hu_eq : u = d • uHat := by
        dsimp only [uHat]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      have hv_eq : v = sC • uHat + wC := by simp [wC]
      rw [hx_comb]
      calc wt 0 • A + wt 1 • B + wt 2 • C - A
          = wt 0 • A + wt 1 • (A + u) + wt 2 • (A + v) - (wt 0 + wt 1 + wt 2) • A := by
            rw [hA_comb]; simp [u, v]
        _ = wt 1 • u + wt 2 • v := by module
        _ = wt 1 • (d • uHat) + wt 2 • (sC • uHat + wC) := by rw [hu_eq, hv_eq]
        _ = τ • uHat + wt 2 • wC := by unfold τ; module
    let kNat : ℕ := Nat.floor (τ / a)
    have hk_lt : kNat < N := by
      have hfl : Nat.floor (τ / a) ≤ Nat.floor (d / a) :=
        Nat.floor_mono (div_le_div_of_nonneg_right hτd ha_gt.le)
      omega
    refine mem_iUnion.2 ⟨⟨kNat, hk_lt⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hk_le : (kNat : ℝ) * a ≤ τ :=
      (le_div_iff₀ ha_gt).1 (Nat.floor_le (by positivity))
    have hk_gt : τ < ((kNat : ℝ) + 1) * a :=
      (div_lt_iff₀ ha_gt).1 (Nat.lt_floor_add_one (τ / a))
    have hcoeff_sq : (τ - ((kNat : ℝ) + 1 / 2) * a) ^ 2 ≤ (a / 2) ^ 2 := by
      nlinarith
    have hw2_le : wt 2 ≤ 1 := by linarith [hwt0 0, hwt0 1]
    have hdiff_center :
        (∑ i : ι, t i • p i) - (A + (((kNat : ℝ) + 1 / 2) * a) • uHat) =
          (τ - ((kNat : ℝ) + 1 / 2) * a) • uHat + wt 2 • wC := by
      calc (∑ i : ι, t i • p i) - (A + (((kNat : ℝ) + 1 / 2) * a) • uHat)
          = ((∑ i : ι, t i • p i) - A) - (((kNat : ℝ) + 1 / 2) * a) • uHat := by abel
        _ = (τ • uHat + wt 2 • wC) - (((kNat : ℝ) + 1 / 2) * a) • uHat := by rw [hx_diff]
        _ = (τ - ((kNat : ℝ) + 1 / 2) * a) • uHat + wt 2 • wC := by module
    have hnorm_sq :
        ‖(∑ i : ι, t i • p i) - (A + (((kNat : ℝ) + 1 / 2) * a) • uHat)‖ ^ 2 ≤
          (3 * wordArea w / wordDiam w) ^ 2 := by
      have horth : @inner ℝ _ _ ((τ - ((kNat : ℝ) + 1 / 2) * a) • uHat) (wt 2 • wC) = 0 := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm, hwC_orth,
          mul_zero, mul_zero]
      have hpyth2 : ‖(τ - ((kNat : ℝ) + 1 / 2) * a) • uHat + wt 2 • wC‖ ^ 2 =
          |τ - ((kNat : ℝ) + 1 / 2) * a| ^ 2 + (wt 2 * a) ^ 2 := by
        rw [norm_add_sq_real, horth, norm_smul _ uHat, norm_smul _ wC, Real.norm_eq_abs,
          Real.norm_of_nonneg (hwt0 2), huHat_norm, hwC_norm, mul_one]
        ring
      have h1 : |τ - ((kNat : ℝ) + 1 / 2) * a| ^ 2 ≤ (a / 2) ^ 2 := by
        rw [sq_abs]; exact hcoeff_sq
      have h2 : (wt 2 * a) ^ 2 ≤ a ^ 2 := by
        have hw2_sq : wt 2 ^ 2 ≤ 1 := by
          have hw2_nonneg : 0 ≤ wt 2 := hwt0 2
          nlinarith only [hw2_nonneg, hw2_le]
        calc (wt 2 * a) ^ 2 = wt 2 ^ 2 * a ^ 2 := by ring
          _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hw2_sq (sq_nonneg a)
          _ = a ^ 2 := one_mul _
      have hrad_eq : 3 * wordArea w / wordDiam w = (3 / 2 : ℝ) * a := by
        simp only [a, d]; ring
      rw [hdiff_center, hpyth2, hrad_eq]
      linarith only [h1, h2, sq_nonneg a]
    have hsq_imp : ∀ x y : ℝ, x ^ 2 ≤ y ^ 2 → 0 ≤ y → x ≤ y := fun x y hxy hy ↦ by
      nlinarith only [hxy, hy]
    exact hsq_imp _ _ hnorm_sq (by positivity)

/-- **Lemma 4.1**: if $\delta > 0$ and $X_n \to 0$ as $n \to \infty$, then
$\dim_H(\mathcal{G}) \le 1 + \delta$. -/
theorem dimH_rauzyGasket_le_of_tendsto {δ : ℝ} (hδ : 0 < δ)
    (hlim : Tendsto (fun n ↦ X_total n δ) atTop (𝓝 0)) :
    dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ) := by
  let _ : MeasurableSpace Vec3 := borel Vec3
  have _ : BorelSpace Vec3 := ⟨rfl⟩
  let dNN : ℝ≥0 := ⟨1 + δ, by positivity⟩
  have hdNN_coe : (dNN : ℝ≥0∞) = ENNReal.ofReal (1 + δ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [← hdNN_coe]
  suffices hμ : μH[(dNN : ℝ)] rauzyGasket = 0 by
    apply dimH_le_of_hausdorffMeasure_ne_top
    simp [hμ]
  have ediam_closedBall_le : ∀ (c₀ : Vec3) {r₀ : ℝ}, 0 ≤ r₀ →
      Metric.ediam (Metric.closedBall c₀ r₀) ≤ 2 * ENNReal.ofReal r₀ := by
    intro c₀ r₀ hr₀
    refine (Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_).trans_eq
      (by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)])
    calc dist x y ≤ dist x c₀ + dist c₀ y := dist_triangle x c₀ y
      _ ≤ r₀ + r₀ := add_le_add (Metric.mem_closedBall.1 hx)
          (by rw [dist_comm]; exact Metric.mem_closedBall.1 hy)
      _ = 2 * r₀ := by ring
  have hcover_data : ∀ (n : ℕ) (w : Fin n → Fin 3),
      ∃ (N : ℕ) (c : Fin N → Vec3),
        (N : ℝ) ≤ 2 * wordDiam w ^ 2 / wordArea w ∧
        wordSimplex w ⊆ ⋃ k : Fin N,
          Metric.closedBall (c k) (3 * wordArea w / wordDiam w) := fun n w ↦
    (triangle_covered_by_balls w).2
  choose N c hN_le hsub_tri using hcover_data
  let ι : ℕ → Type := fun n ↦ Σ w : Fin n → Fin 3, Fin (N n w)
  let t : ∀ n : ℕ, ι n → Set Vec3 := fun n p ↦
    Metric.closedBall (c n p.1 p.2) (3 * wordArea p.1 / wordDiam p.1)
  let r : ℕ → ℝ≥0∞ := fun n ↦
    if n = 0 then ∞
    else ENNReal.ofReal (6 * max (Real.sqrt 2 / (Nat.sqrt n + 1 : ℝ))
      (Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / Nat.sqrt n)))
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hsqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b * b, fun n hn ↦ Nat.le_sqrt.2 hn⟩
    have hterm1 : Tendsto (fun n : ℕ ↦ Real.sqrt 2 / (Nat.sqrt n + 1 : ℝ)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hsqrt_tendsto)
      exact tendsto_const_nhds.div_atTop hden
    have hbase_lt : (2 / 3 : ℝ) ^ lambdaConst < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) lambdaConst_pos
    have hbase_nonneg : 0 ≤ (2 / 3 : ℝ) ^ lambdaConst := Real.rpow_nonneg (by norm_num) _
    have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / Nat.sqrt n) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b ↦ ⟨max 1 (b * b), fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hbb : b * b ≤ n := le_trans (le_max_right _ _) hn
      have hbs : b ≤ Nat.sqrt n := Nat.le_sqrt.2 hbb
      have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn1
      have hmul : b * Nat.sqrt n ≤ n :=
        (Nat.mul_le_mul_right _ hbs).trans (Nat.sqrt_le n)
      exact (Nat.le_div_iff_mul_le hs1).2 hmul
    have hterm2 : Tendsto (fun n : ℕ ↦ Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / Nat.sqrt n))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt).comp hdiv_tendsto)
    have hmax : Tendsto (fun n : ℕ ↦
        6 * max (Real.sqrt 2 / (Nat.sqrt n + 1 : ℝ))
          (Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / Nat.sqrt n))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hterm1.max hterm2)
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (6 * max (Real.sqrt 2 / (Nat.sqrt n + 1 : ℝ))
          (Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / Nat.sqrt n)))) atTop (𝓝 0) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmax).trans_eq (by simp)
    refine hofReal.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [r, hn]
  have ht_diam : ∀ᶠ n in atTop, ∀ p : ι n, Metric.ediam (t n p) ≤ r n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro ⟨w, k⟩
    have hn0 : n ≠ 0 := by omega
    have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
    have ha_pos := wordArea_pos w
    have hd_pos := wordDiam_pos w
    have harea_le := (triangle_covered_by_balls w).1
    have hrad_le : 3 * wordArea w / wordDiam w ≤
        3 * max (Real.sqrt 2 / (Nat.sqrt n + 1 : ℝ))
          (Real.sqrt 2 * ((2 / 3 : ℝ) ^ lambdaConst) ^ (n / Nat.sqrt n)) := by
      have h1 : 3 * wordArea w / wordDiam w ≤ 3 * wordDiam w := by
        rw [div_le_iff₀ hd_pos]
        nlinarith [sq_nonneg (wordDiam w)]
      exact h1.trans (mul_le_mul_of_nonneg_left (wordDiam_le_max_of_block (Nat.sqrt n) hs1 n w)
        (by norm_num))
    calc Metric.ediam (t n ⟨w, k⟩)
        ≤ 2 * ENNReal.ofReal (3 * wordArea w / wordDiam w) :=
          ediam_closedBall_le _ (by positivity)
      _ = ENNReal.ofReal (2 * (3 * wordArea w / wordDiam w)) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ r n := by
          simp only [r, hn0, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hst : ∀ᶠ n in atTop, rauzyGasket ⊆ ⋃ p : ι n, t n p := by
    refine Eventually.of_forall fun n x hx ↦ ?_
    have hx_lvl : x ∈ levelUnion n := rauzyGasket_subset_levelUnion n hx
    rw [levelUnion_def, mem_iUnion] at hx_lvl
    obtain ⟨w, hw⟩ := hx_lvl
    have hxk := hsub_tri n w hw
    rw [mem_iUnion] at hxk
    obtain ⟨k, hk⟩ := hxk
    exact mem_iUnion.2 ⟨⟨w, k⟩, hk⟩
  have hlim_sum :
      Tendsto (fun n : ℕ ↦ ∑ p : ι n, Metric.ediam (t n p) ^ (dNN : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (6 : ℝ) ^ (1 + δ) * X_total n δ))
        atTop (𝓝 0) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hlim)).trans_eq (by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hd_pos_real : (0 : ℝ) < (dNN : ℝ) := by change 0 < 1 + δ; positivity
    have hterm_le : ∀ w : Fin n → Fin 3,
        ∑ k : Fin (N n w), Metric.ediam (t n ⟨w, k⟩) ^ (dNN : ℝ) ≤
          ENNReal.ofReal (2 * (6 : ℝ) ^ (1 + δ) * (wordArea w ^ δ * wordDiam w ^ (1 - δ))) := by
      intro w
      have ha_pos := wordArea_pos w
      have hd_pos := wordDiam_pos w
      have hdiam_ball : ∀ k : Fin (N n w),
          Metric.ediam (t n ⟨w, k⟩) ^ (dNN : ℝ) ≤
            ENNReal.ofReal ((6 * wordArea w / wordDiam w) ^ (1 + δ)) := by
        intro k
        have h1 : Metric.ediam (t n ⟨w, k⟩) ≤ ENNReal.ofReal (6 * wordArea w / wordDiam w) := by
          calc Metric.ediam (t n ⟨w, k⟩)
              ≤ 2 * ENNReal.ofReal (3 * wordArea w / wordDiam w) :=
                ediam_closedBall_le _ (by positivity)
            _ = ENNReal.ofReal (6 * wordArea w / wordDiam w) := by
                rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
                ring_nf
        have hd_eq : (dNN : ℝ) = 1 + δ := rfl
        calc Metric.ediam (t n ⟨w, k⟩) ^ (dNN : ℝ)
            ≤ ENNReal.ofReal (6 * wordArea w / wordDiam w) ^ (dNN : ℝ) :=
              ENNReal.rpow_le_rpow h1 hd_pos_real.le
          _ = ENNReal.ofReal ((6 * wordArea w / wordDiam w) ^ (1 + δ)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos_real.le, hd_eq]
      calc ∑ k : Fin (N n w), Metric.ediam (t n ⟨w, k⟩) ^ (dNN : ℝ)
          ≤ ∑ _k : Fin (N n w), ENNReal.ofReal ((6 * wordArea w / wordDiam w) ^ (1 + δ)) :=
            Finset.sum_le_sum fun k _ ↦ hdiam_ball k
        _ = ENNReal.ofReal ((N n w : ℝ) * (6 * wordArea w / wordDiam w) ^ (1 + δ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (2 * (6 : ℝ) ^ (1 + δ) * (wordArea w ^ δ * wordDiam w ^ (1 - δ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_nonneg : 0 ≤ (6 * wordArea w / wordDiam w) ^ (1 + δ) := by positivity
            calc (N n w : ℝ) * (6 * wordArea w / wordDiam w) ^ (1 + δ)
                ≤ (2 * wordDiam w ^ 2 / wordArea w) * (6 * wordArea w / wordDiam w) ^ (1 + δ) :=
                  mul_le_mul_of_nonneg_right (hN_le n w) hpow_nonneg
              _ = 2 * (6 : ℝ) ^ (1 + δ) * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by
                  rw [mul_div_assoc (6 : ℝ),
                    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity),
                    Real.div_rpow ha_pos.le hd_pos.le, Real.rpow_add ha_pos, Real.rpow_one,
                    Real.rpow_add hd_pos, Real.rpow_one, Real.rpow_sub hd_pos, Real.rpow_one]
                  field_simp [ha_pos.ne', hd_pos.ne']
    calc ∑ p : ι n, Metric.ediam (t n p) ^ (dNN : ℝ)
        = ∑ w : Fin n → Fin 3, ∑ k : Fin (N n w), Metric.ediam (t n ⟨w, k⟩) ^ (dNN : ℝ) :=
          Fintype.sum_sigma (fun p : ι n ↦ Metric.ediam (t n p) ^ (dNN : ℝ))
      _ ≤ ∑ w : Fin n → Fin 3,
            ENNReal.ofReal (2 * (6 : ℝ) ^ (1 + δ) * (wordArea w ^ δ * wordDiam w ^ (1 - δ))) :=
          Finset.sum_le_sum fun w _ ↦ hterm_le w
      _ = ENNReal.ofReal (2 * (6 : ℝ) ^ (1 + δ) * X_total n δ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ by
            have := wordArea_pos w; have := wordDiam_pos w; positivity]
          simp only [X_total, Finset.mul_sum]
  have hle_liminf := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (dNN : ℝ) rauzyGasket r hr_tendsto t ht_diam hst
  rw [hlim_sum.liminf_eq] at hle_liminf
  exact le_antisymm hle_liminf bot_le

/-! ## Section 2: Index set $\mathcal{V}$, orbit equivalence $\sim$, and matrices $B, D$ -/

/-- **Definition 2.1**: a word `v : Fin (m + 1) → Fin 3` lies in $\mathcal{V}_k$ for some
$1 \le k < m$ if it starts with $k$ copies of `0` followed by `1`. -/
def IsVWord (m : ℕ) (v : Fin (m + 1) → Fin 3) : Prop :=
  ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
    (∀ i : Fin (m + 1), i.val < k → v i = 0) ∧ v ⟨k, by omega⟩ = 1

instance (m : ℕ) : DecidablePred (IsVWord m) := fun v ↦
  decidable_of_iff
    (∃ k ∈ Finset.Ico 1 m,
      (∀ i : Fin (m + 1), i.val < k → v i = 0) ∧ ∀ hk : k < m + 1, v ⟨k, hk⟩ = 1)
    ⟨fun ⟨k, hk, h1, h2⟩ ↦ ⟨k, (Finset.mem_Ico.1 hk).1, (Finset.mem_Ico.1 hk).2, h1, h2 _⟩,
     fun ⟨k, hk1, hkm, h1, h2⟩ ↦ ⟨k, Finset.mem_Ico.2 ⟨hk1, hkm⟩, h1, fun _ ↦ h2⟩⟩

/-- The finite index set $\mathcal{V} = \bigcup_{k=1}^{m-1} \mathcal{V}_k$. -/
abbrev VSet (m : ℕ) := {v : Fin (m + 1) → Fin 3 // IsVWord m v}

/-- The distinguished word $\ostar = (0, 1^m)$ (written $(1, 2^m)$ in 1-indexed notation). -/
def ostarWord (m : ℕ) : Fin (m + 1) → Fin 3 :=
  fun i ↦ if i.val = 0 then 0 else 1

lemma isVWord_ostarWord {m : ℕ} (hm : 2 ≤ m) : IsVWord m (ostarWord m) :=
  ⟨1, le_rfl, by omega,
   fun i hi ↦ by simp [ostarWord, Nat.lt_one_iff.1 hi],
   by simp [ostarWord]⟩

/-- The distinguished element $\ostar \in \mathcal{V}$ for $m \ge 2$. -/
def ostarV {m : ℕ} (hm : 2 ≤ m) : VSet m :=
  ⟨ostarWord m, isVWord_ostarWord hm⟩

/-- **Remark 2.2**: $S_3$ permutation equivalence $\underline{i} \sim \underline{v}$ on
words of equal length. -/
def WordEquiv {l : ℕ} (u v : Fin l → Fin 3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i, σ (u i) = v i

instance {l : ℕ} (u v : Fin l → Fin 3) : Decidable (WordEquiv u v) :=
  Fintype.decidableExistsFintype

lemma wordEquiv_refl {l : ℕ} (u : Fin l → Fin 3) : WordEquiv u u :=
  ⟨1, fun _ ↦ rfl⟩

lemma wordEquiv_symm {l : ℕ} {u v : Fin l → Fin 3} (h : WordEquiv u v) : WordEquiv v u := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun i ↦ by rw [← hσ i, Equiv.symm_apply_apply]⟩

lemma wordEquiv_trans {l : ℕ} {u v w : Fin l → Fin 3}
    (h1 : WordEquiv u v) (h2 : WordEquiv v w) : WordEquiv u w := by
  obtain ⟨σ1, hσ1⟩ := h1
  obtain ⟨σ2, hσ2⟩ := h2
  exact ⟨σ1.trans σ2, fun i ↦ by simp [hσ1 i, hσ2 i]⟩

/-- Uniqueness of canonical representatives in $\mathcal{V}$: if $\underline{v}_1, \underline{v}_2
\in \mathcal{V}$ satisfy $\underline{v}_1 \sim \underline{v}_2$, then
$\underline{v}_1 = \underline{v}_2$. -/
theorem wordEquiv_vSet_eq {m : ℕ} {v₁ v₂ : VSet m} (h : WordEquiv v₁.1 v₂.1) :
    v₁ = v₂ := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨k₁, hk1_pos, hk1_lt, hp1, h1⟩ := v₁.2
  obtain ⟨k₂, hk2_pos, hk2_lt, hp2, h2⟩ := v₂.2
  have hσ0 : σ 0 = 0 := by
    have := hσ ⟨0, Nat.zero_lt_succ m⟩
    rwa [hp1 ⟨0, Nat.zero_lt_succ m⟩ hk1_pos, hp2 ⟨0, Nat.zero_lt_succ m⟩ hk2_pos] at this
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hσ ⟨k₁, by omega⟩
      rw [h1, hp2 _ hlt] at this
      exact absurd (σ.injective (this.trans hσ0.symm)) (by decide)
    · have := hσ ⟨k₂, by omega⟩
      rw [hp1 _ hgt, h2, hσ0] at this
      exact absurd this (by decide)
  subst hk_eq
  have hσ1 : σ 1 = 1 := by
    have := hσ ⟨k₁, by omega⟩
    rwa [h1, h2] at this
  have hσ2 : σ 2 = 2 := by
    have h02 : σ 2 ≠ 0 := by
      rw [← hσ0]; exact fun h ↦ absurd (σ.injective h) (by decide)
    have h12 : σ 2 ≠ 1 := by
      rw [← hσ1]; exact fun h ↦ absurd (σ.injective h) (by decide)
    match h : σ 2 with
    | 0 => exact absurd h h02
    | 1 => exact absurd h h12
    | 2 => rfl
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [← hσ i]
  match h : v₁.1 i with
  | 0 => exact hσ0.symm
  | 1 => exact hσ1.symm
  | 2 => exact hσ2.symm

/-- Every word `u : Fin (m + 1) → Fin 3` whose first change from `u 0` occurs at index
$1 \le k < m$ is equivalent to a unique element of $\mathcal{V}$. -/
theorem exists_unique_vSet_of_first_diff {m : ℕ} {u : Fin (m + 1) → Fin 3}
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (hpref : ∀ i : Fin (m + 1), i.val < k → u i = u 0)
    (hdiff : u ⟨k, by omega⟩ ≠ u 0) :
    ∃! v : VSet m, WordEquiv u v.1 := by
  let a := u 0
  let b := u ⟨k, by omega⟩
  have hab : b ≠ a := hdiff
  let σ : Equiv.Perm (Fin 3) :=
    (Equiv.swap 0 a).trans (Equiv.swap (Equiv.swap 0 a b) 1)
  have hσa : σ a = 0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_right]
    have hne : (0 : Fin 3) ≠ Equiv.swap 0 a b := by
      intro heq
      have h1 : Equiv.swap 0 a (0 : Fin 3) = Equiv.swap 0 a (Equiv.swap 0 a b) :=
        congrArg (Equiv.swap 0 a) heq
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
      exact hab h1.symm
    exact Equiv.swap_apply_of_ne_of_ne hne (by decide)
  have hσb : σ b = 1 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
  let v0 : Fin (m + 1) → Fin 3 := fun i ↦ σ (u i)
  have hv0 : IsVWord m v0 := ⟨k, hk1, hkm,
    fun i hi ↦ by dsimp only [v0]; rw [hpref i hi, hσa],
    by simp only [v0, b, hσb]⟩
  refine ⟨⟨v0, hv0⟩, ⟨σ, fun _ ↦ rfl⟩, fun w hw ↦ ?_⟩
  exact wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm hw) ⟨σ, fun _ ↦ rfl⟩)

/-- Canonical `VSet m` representative of a word `u : Fin (m + 1) → Fin 3` with first change at
$1 \le k < m$. -/
noncomputable def toVSet {m : ℕ} (u : Fin (m + 1) → Fin 3)
    (h : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → u i = u 0) ∧ u ⟨k, by omega⟩ ≠ u 0) : VSet m :=
  Classical.choose (exists_unique_vSet_of_first_diff
    h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1 h.choose_spec.2.2.2)

lemma wordEquiv_toVSet {m : ℕ} (u : Fin (m + 1) → Fin 3)
    (h : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → u i = u 0) ∧ u ⟨k, by omega⟩ ≠ u 0) :
    WordEquiv u (toVSet u h).1 :=
  (Classical.choose_spec (exists_unique_vSet_of_first_diff
    h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1 h.choose_spec.2.2.2)).1

/-- **Definition 2.3 (Adjacency target)**: given $\underline{v} \in \mathcal{V}$ and
$j \in \{0, 1, 2\}$, `stepWord m v j` is the unique $\underline{v}' \in \mathcal{V} \cup \{m\}$
(with `Sum.inr ()` representing state $m$) such that $\underline{v} \mapsto_j \underline{v}'$. -/
noncomputable def stepWord (m : ℕ) (v : VSet m) (j : Fin 3) : VSet m ⊕ Unit :=
  let u : Fin (m + 1) → Fin 3 := fun i ↦
    if i.val = 0 then j else v.1 ⟨i.val - 1, by omega⟩
  @dite _ (∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → u i = u 0) ∧ u ⟨k, by omega⟩ ≠ u 0)
    (Classical.propDecidable _)
    (fun hu ↦ Sum.inl (toVSet u hu))
    (fun _ ↦ Sum.inr ())

/-- **Definition 2.3**: adjacency relation $\underline{v} \mapsto_j \underline{v}'$. -/
def WordAdj (m : ℕ) (v : VSet m) (j : Fin 3) (v' : VSet m ⊕ Unit) : Prop :=
  stepWord m v j = v'

lemma stepWord_spec (m : ℕ) (v : VSet m) (j : Fin 3) :
    let u : Fin (m + 1) → Fin 3 := fun i ↦
      if i.val = 0 then j else v.1 ⟨i.val - 1, by omega⟩
    match stepWord m v j with
    | Sum.inl v' => WordEquiv u v'.1
    | Sum.inr () => ∀ i : Fin (m + 1), i.val < m → u i = u 0 := by
  let u : Fin (m + 1) → Fin 3 := fun i ↦
    if i.val = 0 then j else v.1 ⟨i.val - 1, by omega⟩
  change match @dite _ (∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → u i = u 0) ∧ u ⟨k, by omega⟩ ≠ u 0)
      (Classical.propDecidable _)
      (fun hu ↦ Sum.inl (toVSet u hu))
      (fun _ ↦ Sum.inr ()) with
    | Sum.inl v' => WordEquiv u v'.1
    | Sum.inr () => ∀ i : Fin (m + 1), i.val < m → u i = u 0
  by_cases hu : ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hkm : k < m),
      (∀ i : Fin (m + 1), i.val < k → u i = u 0) ∧ u ⟨k, by omega⟩ ≠ u 0
  · simp only [hu, ↓reduceDIte]
    exact wordEquiv_toVSet u hu
  · simp only [hu, ↓reduceDIte]
    obtain ⟨k, hk1, hkm, hpref, hk1_val⟩ := v.2
    by_cases hj0 : j = 0
    · by_cases hkm1 : k + 1 < m
      · exfalso
        apply hu
        refine ⟨k + 1, by omega, hkm1, fun i hi ↦ ?_, ?_⟩
        · by_cases hi0 : i.val = 0
          · simp only [u, hi0, ↓reduceIte, hj0, Fin.val_zero]
          · simp only [u, hi0, ↓reduceIte, hj0, Fin.val_zero]
            exact hpref ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        · simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hj0, Fin.val_zero]
          have : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp)
          rw [this, hk1_val]
          decide
      · intro i hi
        by_cases hi0 : i.val = 0
        · simp only [u, hi0, ↓reduceIte, hj0, Fin.val_zero]
        · simp only [u, hi0, ↓reduceIte, hj0, Fin.val_zero]
          exact hpref ⟨i.val - 1, by omega⟩ (by dsimp; omega)
    · exfalso
      apply hu
      refine ⟨1, le_rfl, by omega, fun i hi ↦ ?_, ?_⟩
      · have hi0 : i.val = 0 := Nat.lt_one_iff.1 hi
        simp only [u, hi0, ↓reduceIte, Fin.val_zero]
      · simp only [u, one_ne_zero, ↓reduceIte, Fin.val_zero]
        have : (⟨1 - 1, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by simp)
        rw [this, hpref ⟨0, Nat.zero_lt_succ m⟩ hk1]
        exact Ne.symm hj0

/-- Note after Definition 2.4: $\underline{w} \mapsto_j \ostar$ never occurs for any
$\underline{w} \in \mathcal{V}$ and $j \in \{0, 1, 2\}$. -/
theorem stepWord_ne_ostar {m : ℕ} (hm : 2 ≤ m) (w : VSet m) (j : Fin 3) :
    stepWord m w j ≠ Sum.inl (ostarV hm) := by
  intro heq
  have hsp := stepWord_spec m w j
  rw [heq] at hsp
  dsimp only at hsp
  obtain ⟨σ, hσ⟩ := hsp
  obtain ⟨k, hk1, hkm, hpref, hk1_val⟩ := w.2
  have hσj : σ j = 0 := by
    have := hσ ⟨0, Nat.zero_lt_succ m⟩
    simpa [ostarV, ostarWord] using this
  have hσ0 : σ 0 = 1 := by
    have := hσ ⟨1, by omega⟩
    have hidx : (⟨1 - 1, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext rfl
    simp only [one_ne_zero, ↓reduceIte, hidx, ostarV, ostarWord] at this
    rw [hpref ⟨0, Nat.zero_lt_succ m⟩ hk1] at this
    exact this
  have hσ1 : σ 1 = 1 := by
    have := hσ ⟨k + 1, by omega⟩
    have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hidx, hk1_val,
      ostarV, ostarWord] at this
    exact this
  exact absurd (σ.injective (hσ0.trans hσ1.symm)) (by decide)

/-- The supremum $\max_{x \in \Delta_{\underline{w}}} (2 - x_j)^{-p}$. -/
noncomputable def maxInvRpow {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3) (p : ℝ) : ℝ :=
  sSup ((fun x : Vec3 ↦ (2 - x j)⁻¹ ^ p) '' wordSimplex w)

lemma le_maxInvRpow {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3) (p : ℝ)
    {x : Vec3} (hx : x ∈ wordSimplex w) :
    (2 - x j)⁻¹ ^ p ≤ maxInvRpow w j p := by
  have hcont : ContinuousOn (fun y : Vec3 ↦ (2 - y j)⁻¹ ^ p) (wordSimplex w) := by
    refine ContinuousOn.rpow_const ?_ fun y hy ↦
      Or.inl (inv_ne_zero (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w hy) j).ne')
    refine ContinuousOn.inv₀ (continuousOn_const.sub ?_) fun y hy ↦
      (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w hy) j).ne'
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
  have hbdd : BddAbove ((fun y : Vec3 ↦ (2 - y j)⁻¹ ^ p) '' wordSimplex w) :=
    ((isCompact_wordSimplex w).image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

lemma exists_eq_maxInvRpow {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3) (p : ℝ) :
    ∃ x ∈ wordSimplex w, maxInvRpow w j p = (2 - x j)⁻¹ ^ p := by
  have hcont : ContinuousOn (fun y : Vec3 ↦ (2 - y j)⁻¹ ^ p) (wordSimplex w) := by
    refine ContinuousOn.rpow_const ?_ fun y hy ↦
      Or.inl (inv_ne_zero (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w hy) j).ne')
    refine ContinuousOn.inv₀ (continuousOn_const.sub ?_) fun y hy ↦
      (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w hy) j).ne'
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
  obtain ⟨x, hx, hmax⟩ := (isCompact_wordSimplex w).exists_isMaxOn (wordSimplex_nonempty w) hcont
  refine ⟨x, hx, le_antisymm ?_ (le_maxInvRpow w j p hx)⟩
  refine csSup_le ((wordSimplex_nonempty w).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

lemma maxInvRpow_pos {n : ℕ} (w : Fin n → Fin 3) (j : Fin 3) (p : ℝ) :
    0 < maxInvRpow w j p := by
  obtain ⟨x, hx, heq⟩ := exists_eq_maxInvRpow w j p
  rw [heq]
  exact Real.rpow_pos_of_pos
    (inv_pos.2 (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w hx) j)) _

/-- **Definition 2.4**: the finite matrix $B$ indexed by $\mathcal{V} \cup \{m\}$
(`VSet m ⊕ Unit`). -/
noncomputable def matrixB (m : ℕ) (δ : ℝ) :
    Matrix (VSet m ⊕ Unit) (VSet m ⊕ Unit) ℝ :=
  Matrix.of fun v w ↦
    match w with
    | Sum.inl w₀ =>
      ∑ j : Fin 3, if stepWord m w₀ j = v then
        maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ))
      else 0
    | Sum.inr () => 0

lemma matrixB_nonneg (m : ℕ) (δ : ℝ) (v w : VSet m ⊕ Unit) :
    0 ≤ matrixB m δ v w := by
  simp only [matrixB, Matrix.of_apply]
  cases w with
  | inr u => simp
  | inl w₀ =>
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact (maxInvRpow_pos w₀.1 j _).le
    · exact le_rfl

lemma matrixB_ostar_eq_zero {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (w : VSet m ⊕ Unit) :
    matrixB m δ (Sum.inl (ostarV hm)) w = 0 := by
  simp only [matrixB, Matrix.of_apply]
  cases w with
  | inr u => rfl
  | inl w₀ =>
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [stepWord_ne_ostar hm w₀ j]

@[simp]
lemma matrixB_inr_eq_zero (m : ℕ) (δ : ℝ) (v : VSet m ⊕ Unit) :
    matrixB m δ v (Sum.inr ()) = 0 := by
  simp [matrixB]

/-- **Definition 2.5**: the sequence
$a_k = \left(\frac{k+1}{2k+1}\right)^{3\delta + \lambda(1-\delta)} +
\frac{1}{8^\delta}\left(\frac{k+1}{2k+1}\right)^{\lambda(1-\delta)}$. -/
noncomputable def seqA (δ : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) / (2 * k + 1)) ^ (3 * δ + lambdaConst * (1 - δ)) +
    (1 / (8 : ℝ) ^ δ) * ((k + 1 : ℝ) / (2 * k + 1)) ^ (lambdaConst * (1 - δ))

/-- **Definition 2.5**: the sequence
$b_k = \left(\frac{k+2}{k+3}\right)^{3\delta + \lambda(1-\delta)}$. -/
noncomputable def seqB (δ : ℝ) (k : ℕ) : ℝ :=
  ((k + 2 : ℝ) / (k + 3)) ^ (3 * δ + lambdaConst * (1 - δ))

lemma seqA_pos (δ : ℝ) (k : ℕ) : 0 < seqA δ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < ((k + 1 : ℝ) / (2 * k + 1)) ^ (3 * δ + lambdaConst * (1 - δ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (1 / (8 : ℝ) ^ δ) * ((k + 1 : ℝ) / (2 * k + 1)) ^ (lambdaConst * (1 - δ)) :=
    mul_pos (one_div_pos.2 (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (by positivity) _)
  unfold seqA; linarith

lemma seqB_pos (δ : ℝ) (k : ℕ) : 0 < seqB δ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact Real.rpow_pos_of_pos (by positivity) _

/-- **Definition 2.6**: the infinite matrix $D$ indexed by $\mathcal{V} \cup \{m, m+1, \dots\}$
(`VSet m ⊕ ℕ`, where `Sum.inr r` represents $m + r$). -/
noncomputable def matrixD {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    (VSet m ⊕ ℕ) → (VSet m ⊕ ℕ) → ℝ
  | Sum.inl v, Sum.inl w => matrixB m δ (Sum.inl v) (Sum.inl w)
  | Sum.inl v, Sum.inr r => if v = ostarV hm then seqA δ (m + r) else 0
  | Sum.inr 0, Sum.inl w => matrixB m δ (Sum.inr ()) (Sum.inl w)
  | Sum.inr (r + 1), Sum.inr s => if r = s then seqB δ (m + r) else 0
  | Sum.inr _, _ => 0

/-- Entries $(D^k)_{i, j}$ of the $k$-th power of the locally finite infinite matrix $D$. -/
noncomputable def matrixDPow {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    ℕ → (VSet m ⊕ ℕ) → (VSet m ⊕ ℕ) → ℝ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j =>
    (∑ w : VSet m, matrixD hm δ i (Sum.inl w) * matrixDPow hm δ k (Sum.inl w) j) +
      (∑' r : ℕ, matrixD hm δ i (Sum.inr r) * matrixDPow hm δ k (Sum.inr r) j)

/-! ## Section 4.2: Cylinder partition of $\{0, 1, 2\}^n$ and component sums -/

/-- The word-indexed cylinder sets $A_{n, \underline{v}} = \{\underline{i} \in \{0, 1, 2\}^n :
(i_0, \dots, i_m) \sim \underline{v}\}$ for $n > m$ and $\underline{v} \in \mathcal{V}$. -/
def wordCyl (m n : ℕ) (v : VSet m) : Set (Fin n → Fin 3) :=
  {w | ∃ hmn : m < n, WordEquiv (fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩) v.1}

instance (m n : ℕ) (v : VSet m) : DecidablePred (· ∈ wordCyl m n v) := fun w ↦
  decidable_of_iff
    (∃ hmn : m < n, WordEquiv (fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩) v.1) Iff.rfl

instance (n k : ℕ) : DecidablePred (· ∈ numCyl n k) := fun w ↦
  decidable_of_iff
    (∃ hk : k < n,
      (∀ m : Fin n, m.val < k → w m = w ⟨0, by omega⟩) ∧ w ⟨k, hk⟩ ≠ w ⟨0, by omega⟩)
    Iff.rfl

/-- The three constant words $(j^n)$ for $j \in \{0, 1, 2\}$. -/
def constCyl (n : ℕ) (j : Fin 3) : Set (Fin n → Fin 3) :=
  {w | w = fun _ ↦ j}

instance (n : ℕ) (j : Fin 3) : DecidablePred (· ∈ constCyl n j) := fun w ↦
  decidable_of_iff (w = fun _ ↦ j) Iff.rfl

/-- **Definition 4.2 (Partition identity)**: for $2 \le m < n$, $\{0, 1, 2\}^n$ decomposes
disjointly into $\bigsqcup_{\underline{v} \in \mathcal{V}} A_{n, \underline{v}}$,
$\bigsqcup_{k=m}^{n-1} A_{n, k}$, and $\bigsqcup_{j=0}^2 \{(j^n)\}$. -/
theorem sum_univ_eq_partition {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ w : Fin n → Fin 3, f w) =
      (∑ v : VSet m, ∑ w : Fin n → Fin 3 with w ∈ wordCyl m n v, f w) +
      (∑ k ∈ Finset.Ico m n, ∑ w : Fin n → Fin 3 with w ∈ numCyl n k, f w) +
      (∑ j : Fin 3, ∑ w : Fin n → Fin 3 with w ∈ constCyl n j, f w) := by
  have hn0 : 0 < n := by omega
  let diffSet (w : Fin n → Fin 3) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ w i ≠ w ⟨0, hn0⟩
  let tag : (Fin n → Fin 3) → VSet m ⊕ (Finset.Ico m n ⊕ Fin 3) := fun w ↦
    match hmin : (diffSet w).min with
    | ⊤ => Sum.inr (Sum.inr (w ⟨0, hn0⟩))
    | (iMin : Fin n) =>
      have hk_mem : w iMin ≠ w ⟨0, hn0⟩ :=
        (Finset.mem_filter.1 (Finset.mem_of_min hmin)).2
      have hk1 : 1 ≤ iMin.val := by
        by_contra hk0
        have : iMin = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
        exact hk_mem (congrArg w this)
      have hpref : ∀ i : Fin n, i.val < iMin.val → w i = w ⟨0, hn0⟩ := by
        intro i hi
        by_contra hne
        have hle : (diffSet w).min ≤ i :=
          Finset.min_le (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        rw [hmin] at hle
        exact not_lt_of_ge (WithTop.coe_le_coe.1 hle) hi
      if hkm : iMin.val < m then
        let u : Fin (m + 1) → Fin 3 := fun i ↦ w ⟨i.val, by omega⟩
        have hu : ∃ (k' : ℕ) (_hk1 : 1 ≤ k') (hkm' : k' < m),
            (∀ i : Fin (m + 1), i.val < k' → u i = u 0) ∧ u ⟨k', by omega⟩ ≠ u 0 :=
          ⟨iMin.val, hk1, hkm, fun i hi ↦ hpref ⟨i.val, by omega⟩ hi, hk_mem⟩
        Sum.inl (toVSet u hu)
      else
        Sum.inr (Sum.inl ⟨iMin.val, Finset.mem_Ico.2 ⟨by omega, iMin.isLt⟩⟩)
  have htag_v : ∀ (w : Fin n → Fin 3) (v : VSet m), tag w = Sum.inl v ↔ w ∈ wordCyl m n v := by
    intro w v
    dsimp only [tag]
    split
    · next hmin =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, σ, hσ⟩
      obtain ⟨k, hk1, hkm', hp, h1⟩ := v.2
      have hconst : ∀ i : Fin n, w i = w ⟨0, hn0⟩ := by
        intro i
        by_contra hne
        have hle : (diffSet w).min ≤ i :=
          Finset.min_le (show i ∈ diffSet w from Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        rw [hmin] at hle
        exact not_lt_of_ge hle (WithTop.coe_lt_top i)
      have h0 := hσ ⟨0, Nat.zero_lt_succ m⟩
      have hk := hσ ⟨k, by omega⟩
      dsimp only at h0 hk
      rw [hconst ⟨0, hn0⟩, hp ⟨0, Nat.zero_lt_succ m⟩ hk1] at h0
      rw [hconst ⟨k, by omega⟩, h1] at hk
      exact absurd (h0.symm.trans hk) (by decide)
    · next iMin hmin =>
      split_ifs with hkm
      · simp only [Sum.inl.injEq]
        constructor
        · rintro rfl
          exact ⟨hmn, wordEquiv_toVSet _ _⟩
        · rintro ⟨_, hwv⟩
          exact wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm (wordEquiv_toVSet _ _)) hwv)
      · simp only [false_iff]
        rintro ⟨_, σ, hσ⟩
        obtain ⟨k', hk1', hkm', hp, h1⟩ := v.2
        have hpref_k' : w ⟨k', by omega⟩ = w ⟨0, hn0⟩ := by
          by_contra hne
          have hle : (diffSet w).min ≤ (⟨k', by omega⟩ : Fin n) :=
            Finset.min_le
              (show (⟨k', by omega⟩ : Fin n) ∈ diffSet w from
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          rw [hmin] at hle
          have hle' : iMin.val ≤ k' := Fin.le_def.1 (WithTop.coe_le_coe.1 hle)
          omega
        have h0 := hσ ⟨0, Nat.zero_lt_succ m⟩
        have hk := hσ ⟨k', by omega⟩
        dsimp only at h0 hk
        rw [hp ⟨0, Nat.zero_lt_succ m⟩ hk1'] at h0
        rw [hpref_k', h1] at hk
        exact absurd (h0.symm.trans hk) (by decide)
  have htag_k : ∀ (w : Fin n → Fin 3) (k : Finset.Ico m n),
      tag w = Sum.inr (Sum.inl k) ↔ w ∈ numCyl n k.1 := by
    intro w ⟨k, hk_ico⟩
    obtain ⟨hmk, hkn⟩ := Finset.mem_Ico.1 hk_ico
    dsimp only [tag]
    split
    · next hmin =>
      simp only [Sum.inr.injEq, reduceCtorEq, false_iff]
      rintro ⟨_, _, hdiff⟩
      have hle : (diffSet w).min ≤ (⟨k, hkn⟩ : Fin n) :=
        Finset.min_le
          (show (⟨k, hkn⟩ : Fin n) ∈ diffSet w from
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hdiff⟩)
      rw [hmin] at hle
      exact not_lt_of_ge hle (WithTop.coe_lt_top _)
    · next iMin hmin =>
      split_ifs with hkm
      · simp only [false_iff]
        rintro ⟨_, hpref, _⟩
        have hk_mem := (Finset.mem_filter.1 (Finset.mem_of_min hmin)).2
        exact hk_mem (hpref iMin (by omega))
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq]
        constructor
        · rintro rfl
          refine ⟨hkn, fun i hi ↦ ?_, (Finset.mem_filter.1 (Finset.mem_of_min hmin)).2⟩
          by_contra hne
          have hle : (diffSet w).min ≤ i :=
            Finset.min_le (show i ∈ diffSet w from Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
          rw [hmin] at hle
          exact not_lt_of_ge (WithTop.coe_le_coe.1 hle) hi
        · rintro ⟨_, hpref, hdiff⟩
          have hle1 : (diffSet w).min ≤ (⟨k, hkn⟩ : Fin n) :=
            Finset.min_le
              (show (⟨k, hkn⟩ : Fin n) ∈ diffSet w from
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hdiff⟩)
          rw [hmin] at hle1
          have hle1' : iMin.val ≤ k := Fin.le_def.1 (WithTop.coe_le_coe.1 hle1)
          have hle2 : k ≤ iMin.val := by
            by_contra hlt
            exact (Finset.mem_filter.1 (Finset.mem_of_min hmin)).2 (hpref iMin (by omega))
          omega
  have htag_j : ∀ (w : Fin n → Fin 3) (j : Fin 3),
      tag w = Sum.inr (Sum.inr j) ↔ w ∈ constCyl n j := by
    intro w j
    dsimp only [tag]
    split
    · next hmin =>
      simp only [Sum.inr.injEq, constCyl, Set.mem_ofPred_eq]
      have hconst : ∀ i : Fin n, w i = w ⟨0, hn0⟩ := by
        intro i
        by_contra hne
        have hle : (diffSet w).min ≤ i :=
          Finset.min_le (show i ∈ diffSet w from Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        rw [hmin] at hle
        exact not_lt_of_ge hle (WithTop.coe_lt_top i)
      constructor
      · rintro rfl; exact funext fun i ↦ hconst i
      · rintro rfl; rfl
    · next iMin hmin =>
      have hne_const : ¬ (w = fun _ ↦ j) := by
        rintro rfl
        exact (Finset.mem_filter.1 (Finset.mem_of_min hmin)).2 rfl
      split_ifs <;> simp [constCyl, hne_const]
  have hsplit := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (g := tag) (f := f)
  rw [← hsplit, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp [htag_v]
  · congr 1
    · rw [← Finset.sum_coe_sort (Finset.Ico m n)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w; simp [htag_k]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w; simp [htag_j]

/-- **Definition 4.3**: word-indexed component sum $X_{n, \underline{v}}$ for
$\underline{v} \in \mathcal{V} \cup \{m\}$ (with `Sum.inr ()` denoting state $m$, i.e.
$A_{n, m}$). -/
noncomputable def X_word (m n : ℕ) (δ : ℝ) : VSet m ⊕ Unit → ℝ
  | Sum.inl v => ∑ w : Fin n → Fin 3 with w ∈ wordCyl m n v,
      wordArea w ^ δ * wordDiam w ^ (1 - δ)
  | Sum.inr () => ∑ w : Fin n → Fin 3 with w ∈ numCyl n m,
      wordArea w ^ δ * wordDiam w ^ (1 - δ)

/-- **Definition 4.3**: number-indexed component sum $X_{n, k}$ for $k \ge 1$. -/
noncomputable def X_num (n k : ℕ) (δ : ℝ) : ℝ :=
  ∑ w : Fin n → Fin 3 with w ∈ numCyl n k,
    wordArea w ^ δ * wordDiam w ^ (1 - δ)

lemma X_word_nonneg (m n : ℕ) (δ : ℝ) (v : VSet m ⊕ Unit) : 0 ≤ X_word m n δ v := by
  cases v with
  | inl v₀ =>
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Real.rpow_nonneg (wordArea_pos w).le _) (Real.rpow_nonneg (wordDiam_nonneg w) _)
  | inr u =>
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Real.rpow_nonneg (wordArea_pos w).le _) (Real.rpow_nonneg (wordDiam_nonneg w) _)

lemma X_num_nonneg (n k : ℕ) (δ : ℝ) : 0 ≤ X_num n k δ :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Real.rpow_nonneg (wordArea_pos w).le _) (Real.rpow_nonneg (wordDiam_nonneg w) _)

/-- Definitional unfolding lemma for `X_total`. -/
lemma X_total_def (n : ℕ) (δ : ℝ) :
    X_total n δ = ∑ w : Fin n → Fin 3, wordArea w ^ δ * wordDiam w ^ (1 - δ) := rfl

/-- Definitional unfolding lemma for `ostarWord`. -/
lemma ostarWord_def (m : ℕ) :
    ostarWord m = fun i ↦ if i.val = 0 then 0 else 1 := rfl

/-- Definitional unfolding lemma for `ostarV`. -/
lemma ostarV_def {m : ℕ} (hm : 2 ≤ m) :
    ostarV hm = ⟨ostarWord m, isVWord_ostarWord hm⟩ := rfl

/-- Definitional unfolding lemma for `matrixB`. -/
lemma matrixB_def (m : ℕ) (δ : ℝ) :
    matrixB m δ =
      Matrix.of fun v w ↦
        match w with
        | Sum.inl w₀ =>
          ∑ j : Fin 3, if stepWord m w₀ j = v then
            maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ))
          else 0
        | Sum.inr () => 0 := rfl

/-- Definitional unfolding lemma for `seqA`. -/
lemma seqA_def (δ : ℝ) (k : ℕ) :
    seqA δ k =
      ((k + 1 : ℝ) / (2 * k + 1)) ^ (3 * δ + lambdaConst * (1 - δ)) +
        (1 / (8 : ℝ) ^ δ) * ((k + 1 : ℝ) / (2 * k + 1)) ^ (lambdaConst * (1 - δ)) := rfl

/-- Definitional unfolding lemma for `seqB`. -/
lemma seqB_def (δ : ℝ) (k : ℕ) :
    seqB δ k = ((k + 2 : ℝ) / (k + 3)) ^ (3 * δ + lambdaConst * (1 - δ)) := rfl

/-- Definitional unfolding lemma for `matrixD`. -/
lemma matrixD_def {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (x y : VSet m ⊕ ℕ) :
    matrixD hm δ x y =
      match x, y with
      | Sum.inl v, Sum.inl w => matrixB m δ (Sum.inl v) (Sum.inl w)
      | Sum.inl v, Sum.inr r => if v = ostarV hm then seqA δ (m + r) else 0
      | Sum.inr 0, Sum.inl w => matrixB m δ (Sum.inr ()) (Sum.inl w)
      | Sum.inr (r + 1), Sum.inr s => if r = s then seqB δ (m + r) else 0
      | Sum.inr _, _ => 0 := by
  cases x with
  | inl v => cases y <;> rfl
  | inr r => cases r <;> cases y <;> rfl

/-- Definitional unfolding lemma for `matrixDPow`. -/
lemma matrixDPow_def {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    (∀ i j, matrixDPow hm δ 0 i j = if i = j then 1 else 0) ∧
      (∀ k i j, matrixDPow hm δ (k + 1) i j =
        (∑ w : VSet m, matrixD hm δ i (Sum.inl w) * matrixDPow hm δ k (Sum.inl w) j) +
          (∑' r : ℕ, matrixD hm δ i (Sum.inr r) * matrixDPow hm δ k (Sum.inr r) j)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Definitional unfolding lemma for `constCyl`. -/
lemma constCyl_def (n : ℕ) (j : Fin 3) :
    constCyl n j = {w | w = fun _ ↦ j} := rfl

/-- Definitional unfolding lemma for `X_word`. -/
lemma X_word_def (m n : ℕ) (δ : ℝ) :
    (∀ v, X_word m n δ (Sum.inl v) =
      ∑ w : Fin n → Fin 3 with w ∈ wordCyl m n v,
        wordArea w ^ δ * wordDiam w ^ (1 - δ)) ∧
      (X_word m n δ (Sum.inr ()) =
        ∑ w : Fin n → Fin 3 with w ∈ numCyl n m,
          wordArea w ^ δ * wordDiam w ^ (1 - δ)) :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- Definitional unfolding lemma for `X_num`. -/
lemma X_num_def (n k : ℕ) (δ : ℝ) :
    X_num n k δ =
      ∑ w : Fin n → Fin 3 with w ∈ numCyl n k,
        wordArea w ^ δ * wordDiam w ^ (1 - δ) := rfl

end Papers.arxiv_2110_07264
