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
public import Papers.arxiv_2110_07264.CoverAndWords

import Mathlib.Analysis.PSeries

/-!
# Inductive bounds on component sums (Section 5)

This module formalizes Section 5 of Pollicott–Sewell (`arXiv:2110.07264`):
1. **Lemma 5.1 (`X_num_succ_le`)**: $X_{n+1, k+1} \le b_k X_{n, k}$ for $0 < \delta < 1$ and
   $1 \le k < n$.
2. **Boundary sequence $c_n$ (`seqC`, `summable_seqC`)**:
   $c_n = 6\,\mathrm{area}(\Delta_{(1, 0^n)})^\delta \mathrm{diam}(\Delta_{(1, 0^n)})^{1-\delta}$
   satisfies $c_n = O(n^{-1-\delta})$ and $\sum_{n=0}^\infty c_n < \infty$ for every $\delta > 0$.
3. **Lemma 5.2 (`X_word_ostar_succ_le`, `X_word_other_succ_le`)**:
   $X_{n+1, \ostar} \le c_n + \sum_{k=m}^{n-1} a_k X_{n, k}$ and, for
   $\underline{v} \in (\mathcal{V} \cup \{m\}) \setminus \{\ostar\}$,
   $X_{n+1, \underline{v}} \le
   \sum_{\underline{w} \in \mathcal{V}} B_{\underline{v}, \underline{w}} X_{n, \underline{w}}$.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology
open scoped Matrix

/-! ## Section 5.1: Bounds on $X_{n, k}$ (Lemma 5.1) -/

/-- **Lemma 5.1 (Number Lemma)**: for $\delta \in (0, 1)$ and $1 \le k < n$,
$X_{n+1, k+1} \le b_k X_{n, k}$. -/
theorem X_num_succ_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    X_num (n + 1) (k + 1) δ ≤ seqB δ k * X_num n k δ := by
  classical
  let s_n : Finset (Fin n → Fin 3) := Finset.univ.filter fun w ↦ w ∈ numCyl n k
  let s_n1 : Finset (Fin (n + 1) → Fin 3) := Finset.univ.filter fun u ↦ u ∈ numCyl (n + 1) (k + 1)
  have h_image : s_n1 = s_n.image (fun w ↦ Fin.cons (w ⟨0, by omega⟩) w) := by
    ext u
    simp only [s_n1, s_n, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hk1_lt, hpref, hdiff⟩
      refine ⟨Fin.tail u, ⟨by omega, fun m hm ↦ ?_, ?_⟩, ?_⟩
      · simp only [Fin.tail]
        have h1 := hpref m.succ (Nat.succ_lt_succ hm)
        have h2 := hpref ⟨1, by omega⟩ (by dsimp; omega)
        exact h1.trans h2.symm
      · simp only [Fin.tail]
        have h2 := hpref ⟨1, by omega⟩ (by dsimp; omega)
        intro heq
        exact hdiff (heq.trans h2)
      · ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, Fin.tail, Fin.succ_mk, Nat.zero_add]
          exact congrArg Fin.val (hpref ⟨1, by omega⟩ (by dsimp; omega))
        · intro idx; rfl
    · rintro ⟨w, ⟨_, hpref, hdiff⟩, rfl⟩
      refine ⟨by omega, fun idx ↦ ?_, ?_⟩
      · refine Fin.cases (fun _ ↦ rfl) (fun r hm ↦ ?_) idx
        exact hpref r (Nat.lt_of_succ_lt_succ hm)
      · have heq : (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).succ :=
          Fin.ext rfl
        rw [heq, Fin.cons_succ]
        exact hdiff
  have hinj :
      Set.InjOn (fun w : Fin n → Fin 3 ↦ (Fin.cons (w ⟨0, by omega⟩) w : Fin (n + 1) → Fin 3))
        ↑s_n := by
    intro w₁ _ w₂ _ heq
    funext i
    have := congrFun heq i.succ
    simpa [Fin.cons_succ] using this
  have hterm : ∀ w ∈ s_n,
      wordArea (Fin.cons (w ⟨0, by omega⟩) w) ^ δ *
        wordDiam (Fin.cons (w ⟨0, by omega⟩) w) ^ (1 - δ) ≤
      seqB δ k * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by
    intro w hw
    have hw_mem : w ∈ numCyl n k := (Finset.mem_filter.1 hw).2
    let M : ℝ := (k + 2 : ℝ) / (k + 3)
    have hM : 0 ≤ M := by positivity
    have hb : ∀ x ∈ wordSimplex w, (2 - x (w ⟨0, by omega⟩))⁻¹ ≤ M := fun x hx ↦
      numCyl_inv_le_first hk1 hw_mem hx
    have harea : wordArea (Fin.cons (w ⟨0, by omega⟩) w) ≤ M ^ 3 * wordArea w :=
      wordArea_cons_le_of_bound (w ⟨0, by omega⟩) w hM hb
    have hdiam : wordDiam (Fin.cons (w ⟨0, by omega⟩) w) ≤ M ^ lambdaConst * wordDiam w :=
      wordDiam_cons_le_of_bound (w ⟨0, by omega⟩) w hM hb
    have harea_pow : wordArea (Fin.cons (w ⟨0, by omega⟩) w) ^ δ ≤
        (M ^ 3) ^ δ * wordArea w ^ δ := by
      rw [← Real.mul_rpow (by positivity) (wordArea_pos w).le]
      exact Real.rpow_le_rpow (wordArea_pos _).le harea hδ0.le
    have hdiam_pow : wordDiam (Fin.cons (w ⟨0, by omega⟩) w) ^ (1 - δ) ≤
        (M ^ lambdaConst) ^ (1 - δ) * wordDiam w ^ (1 - δ) := by
      rw [← Real.mul_rpow (by positivity) (wordDiam_nonneg w)]
      exact Real.rpow_le_rpow (wordDiam_nonneg _) hdiam (by linarith)
    calc wordArea (Fin.cons (w ⟨0, by omega⟩) w) ^ δ *
            wordDiam (Fin.cons (w ⟨0, by omega⟩) w) ^ (1 - δ)
        ≤ ((M ^ 3) ^ δ * wordArea w ^ δ) *
            ((M ^ lambdaConst) ^ (1 - δ) * wordDiam w ^ (1 - δ)) :=
          mul_le_mul harea_pow hdiam_pow
            (Real.rpow_nonneg (wordDiam_nonneg _) _)
            (mul_nonneg (Real.rpow_natCast M 3 ▸ Real.rpow_nonneg (Real.rpow_nonneg hM 3) δ)
              (Real.rpow_nonneg (wordArea_pos w).le δ))
      _ = ((M ^ 3) ^ δ * (M ^ lambdaConst) ^ (1 - δ)) *
            (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by ring
      _ = seqB δ k * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by
          congr 1
          rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM, ← Real.rpow_mul hM,
            ← Real.rpow_add (by dsimp [M]; positivity)]
          simp [seqB_def, M]
  calc X_num (n + 1) (k + 1) δ
      = ∑ u ∈ s_n1, wordArea u ^ δ * wordDiam u ^ (1 - δ) := rfl
    _ = ∑ w ∈ s_n, wordArea (Fin.cons (w ⟨0, by omega⟩) w) ^ δ *
          wordDiam (Fin.cons (w ⟨0, by omega⟩) w) ^ (1 - δ) := by
        rw [h_image, Finset.sum_image hinj]
    _ ≤ ∑ w ∈ s_n, seqB δ k * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) :=
        Finset.sum_le_sum hterm
    _ = seqB δ k * X_num n k δ := by
        rw [← Finset.mul_sum]; rfl

/-! ## Section 5.2: Boundary sequence $c_n$ and its summability -/

/-- The boundary sequence $c_n := 6\,\mathrm{area}(\Delta_{(1, 0^n)})^\delta
\mathrm{diam}(\Delta_{(1, 0^n)})^{1-\delta}$ from Lemma 5.2. -/
noncomputable def seqC (n : ℕ) (δ : ℝ) : ℝ :=
  6 * wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ *
    wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ)

lemma seqC_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ seqC n δ := by
  unfold seqC
  have := wordArea_pos (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3)))
  have := wordDiam_nonneg (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3)))
  positivity

/-- Exact area and diameter bounds for $\Delta_{(1, 0^n)} = T_1 T_0^n(\Delta)$:
$\mathrm{area}(\Delta_{(1, 0^n)}) \le (n + 1)^{-2}$ and
$\mathrm{diam}(\Delta_{(1, 0^n)}) \le 2 (n + 1)^{-1}$. -/
theorem area_diam_one_zero_pow_le (n : ℕ) :
    wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ≤ 1 / (n + 1 : ℝ) ^ 2 ∧
    wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ≤ 2 / (n + 1 : ℝ) := by
  let z_n : Fin n → Fin 3 := fun _ ↦ 0
  have h_area_z : wordArea z_n = (Real.sqrt 3 / 2) * (1 / (n + 1 : ℝ) ^ 2) := by
    have h0 := iterRauzyZero_apply n (simplexVertex_mem_stdSimplex3 0)
    have h1 := iterRauzyZero_apply n (simplexVertex_mem_stdSimplex3 1)
    have h2 := iterRauzyZero_apply n (simplexVertex_mem_stdSimplex3 2)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hsub1 : (n + 1 : ℝ) - n * 1 = 1 := by ring
    have hsub0 : (n + 1 : ℝ) - n * 0 = n + 1 := by ring
    have hdet : Matrix.det (Matrix.of fun i r : Fin 3 ↦ wordMap z_n (simplexVertex r) i) =
        1 / (n + 1 : ℝ) ^ 2 := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, z_n, h0, h1, h2, mkVec3_apply,
        simplexVertex_apply_self,
        simplexVertex_apply_of_ne (by decide : (0 : Fin 3) ≠ 1),
        simplexVertex_apply_of_ne (by decide : (0 : Fin 3) ≠ 2),
        simplexVertex_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        simplexVertex_apply_of_ne (by decide : (1 : Fin 3) ≠ 2),
        simplexVertex_apply_of_ne (by decide : (2 : Fin 3) ≠ 0),
        simplexVertex_apply_of_ne (by decide : (2 : Fin 3) ≠ 1),
        ↓reduceIte, Fin.reduceEq]
      rw [hsub1, hsub0]
      field_simp [hn1]
      ring
    simp only [wordArea_def, triangleArea_def, hdet,
      abs_of_pos (by positivity : 0 < 1 / (n + 1 : ℝ) ^ 2)]
  have h_area_le : wordArea (Fin.cons 1 z_n) ≤ 1 / (n + 1 : ℝ) ^ 2 := by
    have hb : ∀ x ∈ wordSimplex z_n, (2 - x 1)⁻¹ ≤ 1 := fun x hx ↦ by
      rw [← inv_one]
      exact inv_anti₀ zero_lt_one (one_le_two_sub_coord (wordSimplex_subset_stdSimplex3 z_n hx) 1)
    have h1 := wordArea_cons_le_of_bound 1 z_n zero_le_one hb
    rw [one_pow, one_mul, h_area_z] at h1
    have hs3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hfac : Real.sqrt 3 / 2 ≤ 1 := by linarith
    calc wordArea (Fin.cons 1 z_n) ≤ (Real.sqrt 3 / 2) * (1 / (n + 1 : ℝ) ^ 2) := h1
      _ ≤ 1 * (1 / (n + 1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = 1 / (n + 1 : ℝ) ^ 2 := one_mul _
  have h_diam_le : wordDiam (Fin.cons 1 z_n) ≤ 2 / (n + 1 : ℝ) := by
    have h1 := (wordDiam_cons_le 1 z_n).trans (wordDiam_const_le n 0)
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc wordDiam (Fin.cons 1 z_n) ≤ Real.sqrt 2 / (n + 1 : ℝ) := h1
      _ ≤ 2 / (n + 1 : ℝ) := div_le_div_of_nonneg_right hs2 (by positivity)
  exact ⟨h_area_le, h_diam_le⟩

/-- **Summability of $c_n$ (Lemma 5.2)**: for every $\delta \in (0, 1)$,
$\sum_{n=0}^\infty c_n < \infty$. -/
theorem summable_seqC {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Summable (fun n : ℕ ↦ seqC n δ) := by
  have h_bound : ∀ n : ℕ, seqC n δ ≤ 12 * ((n + 1 : ℝ)⁻¹) ^ (1 + δ) := by
    intro n
    obtain ⟨ha, hd⟩ := area_diam_one_zero_pow_le n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have ha_pow : wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ ≤
        ((n + 1 : ℝ)⁻¹) ^ (2 * δ) := by
      have h1 : (1 / (n + 1 : ℝ) ^ 2) ^ δ = ((n + 1 : ℝ)⁻¹) ^ (2 * δ) := by
        rw [one_div, ← inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [← h1]
      exact Real.rpow_le_rpow (wordArea_pos _).le ha hδ0.le
    have hd_pow : wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ) ≤
        2 * ((n + 1 : ℝ)⁻¹) ^ (1 - δ) := by
      have h1 : (2 / (n + 1 : ℝ)) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * ((n + 1 : ℝ)⁻¹) ^ (1 - δ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity)]
      have h2 : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      calc wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ)
          ≤ (2 / (n + 1 : ℝ)) ^ (1 - δ) := Real.rpow_le_rpow (wordDiam_nonneg _) hd (by linarith)
        _ = (2 : ℝ) ^ (1 - δ) * ((n + 1 : ℝ)⁻¹) ^ (1 - δ) := h1
        _ ≤ 2 * ((n + 1 : ℝ)⁻¹) ^ (1 - δ) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
    calc seqC n δ
        = 6 * wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ *
            wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ) := rfl
      _ ≤ 6 * ((n + 1 : ℝ)⁻¹) ^ (2 * δ) * (2 * ((n + 1 : ℝ)⁻¹) ^ (1 - δ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by norm_num)) hd_pow
            (Real.rpow_nonneg (wordDiam_nonneg _) _) (by positivity)
      _ = 12 * (((n + 1 : ℝ)⁻¹) ^ (2 * δ) * ((n + 1 : ℝ)⁻¹) ^ (1 - δ)) := by ring
      _ = 12 * ((n + 1 : ℝ)⁻¹) ^ (1 + δ) := by
          rw [← Real.rpow_add (by positivity)]
          ring_nf
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ (1 + δ)) := by
    have h0 : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹ ^ (1 + δ)) := by
      simpa [Real.inv_rpow (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv (p := 1 + δ)).2 (by linarith)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h0
  exact Summable.of_nonneg_of_le (fun n ↦ seqC_nonneg n δ) h_bound (hsum_nat.mul_left 12)

/-! ## Section 5.3: Bounds on $X_{n, \underline{v}}$ (Lemma 5.2) -/

/-- Three-variable AM-GM inequality $3 (x y z)^{1/3} \le x + y + z$ in the form
$(a b c)^\delta \le \frac{1}{3}(a^{3\delta} + b^{3\delta} + c^{3\delta})$ for $a, b, c > 0$. -/
private lemma rpow_prod_three_le {a b c δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b * c) ^ δ ≤ (1 / 3 : ℝ) * (a ^ (3 * δ) + b ^ (3 * δ) + c ^ (3 * δ)) := by
  let x := a ^ δ
  let y := b ^ δ
  let z := c ^ δ
  have hx : 0 ≤ x := Real.rpow_nonneg ha.le _
  have hy : 0 ≤ y := Real.rpow_nonneg hb.le _
  have hz : 0 ≤ z := Real.rpow_nonneg hc.le _
  have hprod : (a * b * c) ^ δ = x * y * z := by
    rw [Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le, Real.mul_rpow ha.le hb.le]
  have hx3 : a ^ (3 * δ) = x ^ 3 := by
    dsimp [x]
    rw [show (3 : ℝ) * δ = δ * (3 : ℕ) by push_cast; ring, Real.rpow_mul ha.le, Real.rpow_natCast]
  have hy3 : b ^ (3 * δ) = y ^ 3 := by
    dsimp [y]
    rw [show (3 : ℝ) * δ = δ * (3 : ℕ) by push_cast; ring, Real.rpow_mul hb.le, Real.rpow_natCast]
  have hz3 : c ^ (3 * δ) = z ^ 3 := by
    dsimp [z]
    rw [show (3 : ℝ) * δ = δ * (3 : ℕ) by push_cast; ring, Real.rpow_mul hc.le, Real.rpow_natCast]
  rw [hprod, hx3, hy3, hz3]
  have hcubic : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  linarith

/-- **Lemma 5.2 (Part 1)**: for $\delta \in (0, 1)$ and $2 \le m < n$,
$X_{n+1, \ostar} \le c_n + \sum_{k=m}^{n-1} a_k X_{n, k}$. -/
theorem X_word_ostar_succ_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    X_word m (n + 1) δ (Sum.inl (ostarV hm)) ≤
      seqC n δ + ∑ k ∈ Finset.Ico m n, seqA δ k * X_num n k δ := by
  classical
  -- A word `u : Fin (n + 1) → Fin 3` is in `wordCyl m (n + 1) (ostarV hm)` iff
  -- `u 0 ≠ u 1` and `u 1 = u 2 = ... = u m`.
  have hmem_iff : ∀ u : Fin (n + 1) → Fin 3,
      u ∈ wordCyl m (n + 1) (ostarV hm) ↔
        u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ ∧
        ∀ i : Fin (m + 1), 1 ≤ i.val → u ⟨i.val, by omega⟩ = u ⟨1, by omega⟩ := by
    intro u
    constructor
    · rintro ⟨_, σ, hσ⟩
      have h0 : σ (u ⟨0, by omega⟩) = 0 := by
        simpa [ostarV_def, ostarWord_def] using hσ 0
      have h1 : σ (u ⟨1, by omega⟩) = 1 := by
        have h10 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        simpa [ostarV_def, ostarWord_def, h10] using hσ ⟨1, by omega⟩
      refine ⟨fun heq ↦ absurd (h0.symm.trans ((congrArg σ heq).trans h1)) (by decide), ?_⟩
      intro i hi
      have hi_eq : σ (u ⟨i.val, by omega⟩) = 1 := by
        have := hσ i
        have hi0 : i ≠ 0 := by
          intro h
          subst h
          simp at hi
        simpa [ostarV_def, ostarWord_def, hi0] using this
      exact σ.injective (hi_eq.trans h1.symm)
    · rintro ⟨hne01, hconst_tail⟩
      refine ⟨by omega, ?_⟩
      let a := u ⟨0, by omega⟩
      let b := u ⟨1, by omega⟩
      have hab : b ≠ a := Ne.symm hne01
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
      have hσb : σ b = 1 := by simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
      refine ⟨σ, fun i ↦ ?_⟩
      by_cases hi0 : i.val = 0
      · simp only [ostarV_def, ostarWord_def, hi0, ↓reduceIte]
        exact hσa
      · simp only [ostarV_def, ostarWord_def, hi0, ↓reduceIte]
        rw [hconst_tail i (by omega)]
        exact hσb
  -- Reindex `wordCyl m (n + 1) (ostarV hm)` as `(w, j)` with `j ≠ w 0` and `w` starting with `m`
  -- identical letters
  let W_star : Finset (Fin n → Fin 3) := Finset.univ.filter fun w ↦
    ∀ i : Fin m, w ⟨i.val, by omega⟩ = w ⟨0, by omega⟩
  let P_star : Finset ((Fin n → Fin 3) × Fin 3) :=
    (W_star ×ˢ Finset.univ).filter fun p ↦ p.2 ≠ p.1 ⟨0, by omega⟩
  have hsum_pairs :
      X_word m (n + 1) δ (Sum.inl (ostarV hm)) =
        ∑ w ∈ W_star, ∑ j : Fin 3 with j ≠ w ⟨0, by omega⟩,
          wordArea (Fin.cons j w) ^ δ * wordDiam (Fin.cons j w) ^ (1 - δ) := by
    have hbij :
        (Finset.univ.filter fun u : Fin (n + 1) → Fin 3 ↦ u ∈ wordCyl m (n + 1) (ostarV hm)) =
          P_star.image (fun p ↦ Fin.cons p.2 p.1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff, Finset.mem_image, P_star,
        Finset.mem_product, W_star]
      constructor
      · rintro ⟨hne01, hconst_tail⟩
        refine ⟨(Fin.tail u, u ⟨0, by omega⟩), ⟨⟨fun i ↦ ?_, trivial⟩, ?_⟩, ?_⟩
        · simp only [Fin.tail]
          exact hconst_tail ⟨i.val + 1, by omega⟩ (by dsimp; omega)
        · simpa [Fin.tail] using hne01
        · ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
      · rintro ⟨⟨w, j⟩, ⟨⟨hw_pref, _⟩, hj⟩, rfl⟩
        refine ⟨hj, fun i hi ↦ ?_⟩
        have hi_eq : (⟨i.val, by omega⟩ : Fin (n + 1)) = (⟨i.val - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by dsimp; omega)
        have h1_eq : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ := Fin.ext rfl
        rw [hi_eq, h1_eq, Fin.cons_succ, Fin.cons_succ]
        exact hw_pref ⟨i.val - 1, by omega⟩
    have hinj :
        Set.InjOn (fun p : (Fin n → Fin 3) × Fin 3 ↦ (Fin.cons p.2 p.1 : Fin (n + 1) → Fin 3))
          ↑P_star := by
      intro p₁ _ p₂ _ heq
      ext1
      · funext i
        have := congrFun heq i.succ
        simpa [Fin.cons_succ] using this
      · have := congrFun heq 0
        simpa using this
    simp only [X_word_def]
    rw [hbij, Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_filter]
  -- Partition `W_star` into `constCyl n i` (`i : Fin 3`) and `numCyl n k` (`k ∈ Ico m n`)
  have hW_split : ∀ g : (Fin n → Fin 3) → ℝ,
      (∑ w ∈ W_star, g w) =
        (∑ i : Fin 3, ∑ w : Fin n → Fin 3 with w ∈ constCyl n i, g w) +
        (∑ k ∈ Finset.Ico m n, ∑ w : Fin n → Fin 3 with w ∈ numCyl n k, g w) := by
    intro g
    have hpart := sum_univ_eq_partition hm hmn (fun w ↦ if w ∈ W_star then g w else 0)
    have h_v_zero : ∀ v : VSet m,
        (∑ w : Fin n → Fin 3 with w ∈ wordCyl m n v, if w ∈ W_star then g w else 0) = 0 := by
      intro v
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw_cyl : w ∈ wordCyl m n v := (Finset.mem_filter.1 hw).2
      split_ifs with hwW
      · exfalso
        obtain ⟨_, σ, hσ⟩ := hw_cyl
        obtain ⟨k, hk1, hkm, hp, h1⟩ := v.2
        have hw_pref := (Finset.mem_filter.1 hwW).2
        have h0 := hσ 0
        have hk := hσ ⟨k, by omega⟩
        dsimp only at h0 hk
        rw [hp 0 (by dsimp; omega)] at h0
        rw [hw_pref ⟨k, hkm⟩, h1] at hk
        exact absurd (h0.symm.trans hk) (by decide)
      · rfl
    have h_const_eq : ∀ i : Fin 3,
        (∑ w : Fin n → Fin 3 with w ∈ constCyl n i, if w ∈ W_star then g w else 0) =
          ∑ w : Fin n → Fin 3 with w ∈ constCyl n i, g w := by
      intro i
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw_c : w = fun _ ↦ i := (Finset.mem_filter.1 hw).2
      have hwW : w ∈ W_star := Finset.mem_filter.2 ⟨Finset.mem_univ w, fun _ ↦ by simp [hw_c]⟩
      simp [hwW]
    have h_num_eq : ∀ k ∈ Finset.Ico m n,
        (∑ w : Fin n → Fin 3 with w ∈ numCyl n k, if w ∈ W_star then g w else 0) =
          ∑ w : Fin n → Fin 3 with w ∈ numCyl n k, g w := by
      intro k hk_ico
      obtain ⟨hmk, hkn⟩ := Finset.mem_Ico.1 hk_ico
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have ⟨_, hpref, _⟩ := (Finset.mem_filter.1 hw).2
      have hwW : w ∈ W_star :=
        Finset.mem_filter.2 ⟨Finset.mem_univ w, fun r ↦ hpref ⟨r.val, by omega⟩ (by dsimp; omega)⟩
      simp [hwW]
    have h_univ_eq : (∑ w : Fin n → Fin 3, if w ∈ W_star then g w else 0) = ∑ w ∈ W_star, g w := by
      rw [← Finset.sum_filter]
      simp
    rw [← h_univ_eq, hpart, Finset.sum_eq_zero (fun v _ ↦ h_v_zero v), zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ h_const_eq i
    · exact Finset.sum_congr rfl h_num_eq
  -- Bound the constant-word part by `seqC n δ`
  have hconst_bound :
      (∑ i : Fin 3, ∑ w : Fin n → Fin 3 with w ∈ constCyl n i,
        ∑ j : Fin 3 with j ≠ w ⟨0, by omega⟩,
          wordArea (Fin.cons j w) ^ δ * wordDiam (Fin.cons j w) ^ (1 - δ)) = seqC n δ := by
    have hsymm : ∀ (i j : Fin 3), j ≠ i →
        wordArea (Fin.cons j (fun _ : Fin n ↦ i)) ^ δ *
          wordDiam (Fin.cons j (fun _ : Fin n ↦ i)) ^ (1 - δ) =
        wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ *
          wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ) := by
      intro i j hji
      let σ : Equiv.Perm (Fin 3) :=
        (Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i j) 1)
      have hσi : σ i = 0 := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_right]
        have hne : (0 : Fin 3) ≠ Equiv.swap 0 i j := by
          intro heq
          have h1 : Equiv.swap 0 i (0 : Fin 3) = Equiv.swap 0 i (Equiv.swap 0 i j) :=
            congrArg (Equiv.swap 0 i) heq
          rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
          exact hji h1.symm
        exact Equiv.swap_apply_of_ne_of_ne hne (by decide)
      have hσj : σ j = 1 := by simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
      have hperm_w :
          (fun r : Fin (n + 1) ↦ σ (Fin.cons (α := fun _ ↦ Fin 3) j (fun _ : Fin n ↦ i) r)) =
          Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3)) := by
        ext r
        refine Fin.cases ?_ ?_ r
        · simp [hσj]
        · intro s; simp [hσi]
      rw [← wordArea_perm σ (Fin.cons j (fun _ : Fin n ↦ i)),
        ← wordDiam_perm σ (Fin.cons j (fun _ : Fin n ↦ i)), hperm_w]
    have heach_i : ∀ i : Fin 3,
        (∑ w : Fin n → Fin 3 with w ∈ constCyl n i,
          ∑ j : Fin 3 with j ≠ w ⟨0, by omega⟩,
            wordArea (Fin.cons j w) ^ δ * wordDiam (Fin.cons j w) ^ (1 - δ)) =
        2 * (wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ *
          wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ)) := by
      intro i
      have hfilt : (Finset.univ.filter fun w : Fin n → Fin 3 ↦ w ∈ constCyl n i) =
          {fun _ : Fin n ↦ i} := by
        ext w; simp [constCyl_def]
      rw [hfilt, Finset.sum_singleton]
      fin_cases i
      · simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq, Fin.zero_eta]
        rw [ite_eq_right (fun h ↦ absurd h (by decide)), ite_eq_left (fun h ↦ absurd h (by decide)),
          ite_eq_left (fun h ↦ absurd h (by decide)), zero_add,
          hsymm 0 1 (by decide), hsymm 0 2 (by decide)]
        ring
      · simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq, Fin.mk_one]
        rw [ite_eq_left (fun h ↦ absurd h (by decide)), ite_eq_right (fun h ↦ absurd h (by decide)),
          ite_eq_left (fun h ↦ absurd h (by decide)), add_zero,
          hsymm 1 0 (by decide), hsymm 1 2 (by decide)]
        ring
      · simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq]
        rw [ite_eq_left (fun h ↦ absurd h (by decide)), ite_eq_left (fun h ↦ absurd h (by decide)),
          ite_eq_right (fun h ↦ absurd h (by decide)), add_zero]
        change wordArea (Fin.cons 0 (fun _ : Fin n ↦ (2 : Fin 3))) ^ δ *
            wordDiam (Fin.cons 0 (fun _ : Fin n ↦ (2 : Fin 3))) ^ (1 - δ) +
          wordArea (Fin.cons 1 (fun _ : Fin n ↦ (2 : Fin 3))) ^ δ *
            wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (2 : Fin 3))) ^ (1 - δ) =
          2 * (wordArea (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ δ *
            wordDiam (Fin.cons 1 (fun _ : Fin n ↦ (0 : Fin 3))) ^ (1 - δ))
        rw [hsymm 2 0 (by decide), hsymm 2 1 (by decide)]
        ring
    rw [Fin.sum_univ_three, heach_i 0, heach_i 1, heach_i 2]
    unfold seqC; ring
  -- Bound the `numCyl n k` part by `seqA δ k * X_num n k δ`
  have hnum_bound : ∀ k ∈ Finset.Ico m n,
      (∑ w : Fin n → Fin 3 with w ∈ numCyl n k,
        ∑ j : Fin 3 with j ≠ w ⟨0, by omega⟩,
          wordArea (Fin.cons j w) ^ δ * wordDiam (Fin.cons j w) ^ (1 - δ)) ≤
      seqA δ k * X_num n k δ := by
    intro k hk_ico
    obtain ⟨hmk, hkn⟩ := Finset.mem_Ico.1 hk_ico
    have hk1 : 1 ≤ k := by omega
    rw [seqA_def, X_num_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw_mem : w ∈ numCyl n k := (Finset.mem_filter.1 hw).2
    let i₀ := w ⟨0, by omega⟩
    let M : ℝ := (k + 1 : ℝ) / (2 * k + 1)
    have hM : 0 ≤ M := by positivity
    have hdiam_each : ∀ j : Fin 3, j ≠ i₀ →
        wordDiam (Fin.cons j w) ^ (1 - δ) ≤
          M ^ (lambdaConst * (1 - δ)) * wordDiam w ^ (1 - δ) := by
      intro j hj
      have hd1 := wordDiam_cons_le_of_bound j w hM fun x hx ↦ numCyl_inv_le_other hk1 hw_mem hj hx
      have hd2 : wordDiam (Fin.cons j w) ^ (1 - δ) ≤
          (M ^ lambdaConst) ^ (1 - δ) * wordDiam w ^ (1 - δ) := by
        rw [← Real.mul_rpow (by positivity) (wordDiam_nonneg w)]
        exact Real.rpow_le_rpow (wordDiam_nonneg _) hd1 (by linarith)
      rwa [← Real.rpow_mul hM] at hd2
    have harea_each : ∀ j : Fin 3,
        wordArea (Fin.cons j w) ^ δ ≤
          ((1 / 3 : ℝ) * ∑ r : Fin 3, (2 - wordMap w (simplexVertex r) j)⁻¹ ^ (3 * δ)) *
            wordArea w ^ δ := by
      intro j
      rw [wordArea_cons, Real.mul_rpow (Finset.prod_nonneg fun r _ ↦
        inv_nonneg.2 (two_sub_coord_pos
          (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 r)) j).le)
        (wordArea_pos w).le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (wordArea_pos w).le _)
      rw [Fin.prod_univ_three, Fin.sum_univ_three]
      exact rpow_prod_three_le
        (inv_pos.2 (two_sub_coord_pos
          (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 0)) j))
        (inv_pos.2 (two_sub_coord_pos
          (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 1)) j))
        (inv_pos.2 (two_sub_coord_pos
          (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 2)) j))
    have hsum_areas :
        (∑ j : Fin 3 with j ≠ i₀, wordArea (Fin.cons j w) ^ δ) ≤
          (M ^ (3 * δ) + 1 / (8 : ℝ) ^ δ) * wordArea w ^ δ := by
      calc (∑ j : Fin 3 with j ≠ i₀, wordArea (Fin.cons j w) ^ δ)
          ≤ ∑ j : Fin 3 with j ≠ i₀,
              ((1 / 3 : ℝ) * ∑ r : Fin 3, (2 - wordMap w (simplexVertex r) j)⁻¹ ^ (3 * δ)) *
                wordArea w ^ δ :=
            Finset.sum_le_sum fun j _ ↦ harea_each j
        _ = ((1 / 3 : ℝ) * ∑ r : Fin 3,
              ∑ j : Fin 3 with j ≠ i₀, (2 - wordMap w (simplexVertex r) j)⁻¹ ^ (3 * δ)) *
              wordArea w ^ δ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((1 / 3 : ℝ) * ∑ _r : Fin 3, (M ^ (3 * δ) + 1 / (8 : ℝ) ^ δ)) * wordArea w ^ δ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ ↦ ?_) (by norm_num))
              (Real.rpow_nonneg (wordArea_pos w).le _)
            have hr_mem : wordMap w (simplexVertex r) ∈ wordSimplex w :=
              ⟨simplexVertex r, simplexVertex_mem_stdSimplex3 r, rfl⟩
            rcases (by omega : i₀.val = 0 ∨ i₀.val = 1 ∨ i₀.val = 2) with h0 | h1 | h2
            · have h : w ⟨0, by omega⟩ = 0 := Fin.ext h0
              simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq, i₀, h]
              rw [ite_eq_right (fun h' ↦ absurd h' (by decide)),
                ite_eq_left (fun h' ↦ absurd h' (by decide)),
                ite_eq_left (fun h' ↦ absurd h' (by decide)), zero_add]
              exact numCyl_sum_rpow_le hk1 hw_mem (by rw [h]; decide) (by rw [h]; decide)
                (by decide) hδ0 hr_mem
            · have h : w ⟨0, by omega⟩ = 1 := Fin.ext h1
              simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq, i₀, h]
              rw [ite_eq_left (fun h' ↦ absurd h' (by decide)),
                ite_eq_right (fun h' ↦ absurd h' (by decide)),
                ite_eq_left (fun h' ↦ absurd h' (by decide)), add_zero]
              exact numCyl_sum_rpow_le hk1 hw_mem (by rw [h]; decide) (by rw [h]; decide)
                (by decide) hδ0 hr_mem
            · have h : w ⟨0, by omega⟩ = 2 := Fin.ext h2
              simp only [Fin.sum_univ_three, Finset.sum_filter, ne_eq, i₀, h]
              rw [ite_eq_left (fun h' ↦ absurd h' (by decide)),
                ite_eq_left (fun h' ↦ absurd h' (by decide)),
                ite_eq_right (fun h' ↦ absurd h' (by decide)), add_zero]
              exact numCyl_sum_rpow_le hk1 hw_mem (by rw [h]; decide) (by rw [h]; decide)
                (by decide) hδ0 hr_mem
        _ = (M ^ (3 * δ) + 1 / (8 : ℝ) ^ δ) * wordArea w ^ δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc (∑ j : Fin 3 with j ≠ i₀,
            wordArea (Fin.cons j w) ^ δ * wordDiam (Fin.cons j w) ^ (1 - δ))
        ≤ ∑ j : Fin 3 with j ≠ i₀,
            wordArea (Fin.cons j w) ^ δ * (M ^ (lambdaConst * (1 - δ)) * wordDiam w ^ (1 - δ)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (hdiam_each j (Finset.mem_filter.1 hj).2) (Real.rpow_nonneg (wordArea_pos _).le _)
      _ = (∑ j : Fin 3 with j ≠ i₀, wordArea (Fin.cons j w) ^ δ) *
            (M ^ (lambdaConst * (1 - δ)) * wordDiam w ^ (1 - δ)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((M ^ (3 * δ) + 1 / (8 : ℝ) ^ δ) * wordArea w ^ δ) *
            (M ^ (lambdaConst * (1 - δ)) * wordDiam w ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_right hsum_areas
            (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (wordDiam_nonneg w) _))
      _ = (M ^ (3 * δ + lambdaConst * (1 - δ)) +
            (1 / (8 : ℝ) ^ δ) * M ^ (lambdaConst * (1 - δ))) *
            (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by
          rw [Real.rpow_add (by dsimp [M]; positivity)]
          ring
  rw [hsum_pairs, hW_split, hconst_bound]
  exact add_le_add_right (Finset.sum_le_sum hnum_bound) _

private lemma wordMap_prefix {k n : ℕ} (hkn : k ≤ n) (w : Fin n → Fin 3) (y : Vec3) :
    ∃ z : Vec3, (y ∈ stdSimplex3 → z ∈ stdSimplex3) ∧
      wordMap w y = wordMap (fun i : Fin k ↦ w ⟨i.val, by omega⟩) z := by
  induction k generalizing n with
  | zero =>
    exact ⟨wordMap w y, fun hy ↦ wordMap_mem_stdSimplex3 w hy, rfl⟩
  | succ k ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := ih (by omega) (Fin.tail w)
    refine ⟨z, hz_mem, ?_⟩
    rw [wordMap_succ, hz_eq, wordMap_succ]
    rfl

/-- Compatibility of `stepWord` with $S_3$ equivalence: if $(w_0, \dots, w_m) \sim \underline{w}_0$,
then $(j, w_0, \dots, w_{m-1})$ maps to `stepWord m w₀ (σ j)`. -/
private lemma stepWord_of_trunc_equiv {m : ℕ} (w_trunc : Fin (m + 1) → Fin 3) (w₀ : VSet m)
    (σ : Equiv.Perm (Fin 3)) (hσ : ∀ i : Fin (m + 1), σ (w_trunc i) = w₀.1 i) (j : Fin 3) :
    let u_trunc : Fin (m + 1) → Fin 3 := fun i ↦
      if i.val = 0 then j else w_trunc ⟨i.val - 1, by omega⟩
    match stepWord m w₀ (σ j) with
    | Sum.inl v' => WordEquiv u_trunc v'.1
    | Sum.inr () => ∀ i : Fin (m + 1), i.val < m → u_trunc i = u_trunc 0 := by
  dsimp only
  have hsp := stepWord_spec m w₀ (σ j)
  dsimp only at hsp
  have hrel : ∀ i : Fin (m + 1),
      σ (if i.val = 0 then j else w_trunc ⟨i.val - 1, by omega⟩) =
        (if i.val = 0 then σ j else w₀.1 ⟨i.val - 1, by omega⟩) := by
    intro i
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte, hσ]
  cases hsw : stepWord m w₀ (σ j) with
  | inl v' =>
    rw [hsw] at hsp
    obtain ⟨τ, hτ⟩ := hsp
    refine ⟨σ.trans τ, fun i ↦ ?_⟩
    simp only [Equiv.trans_apply, hrel i]
    exact hτ i
  | inr u =>
    rw [hsw] at hsp
    intro i hi
    apply σ.injective
    rw [hrel i, hrel 0]
    exact hsp i hi

/-- **Lemma 5.2 (Part 2)**: for $\delta \in (0, 1)$, $2 \le m < n$, and
$\underline{v} \in (\mathcal{V} \cup \{m\}) \setminus \{\ostar\}$,
$X_{n+1, \underline{v}} \le \sum_{\underline{w} \in \mathcal{V}} B_{\underline{v}, \underline{w}}
X_{n, \underline{w}}$. -/
theorem X_word_other_succ_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {v : VSet m ⊕ Unit} (hv : v ≠ Sum.inl (ostarV hm)) :
    X_word m (n + 1) δ v ≤ ∑ w : VSet m, matrixB m δ v (Sum.inl w) * X_word m n δ (Sum.inl w) := by
  classical
  let inTarget : (Fin (n + 1) → Fin 3) → Prop := fun u ↦
    match v with
    | Sum.inl v₀ => u ∈ wordCyl m (n + 1) v₀
    | Sum.inr () => u ∈ numCyl (n + 1) m
  have hLHS_eq : X_word m (n + 1) δ v =
      ∑ u : Fin (n + 1) → Fin 3 with inTarget u,
        wordArea u ^ δ * wordDiam u ^ (1 - δ) := by
    cases v with
    | inl v₀ => simp [X_word_def, inTarget]
    | inr u => cases u; simp [X_word_def, inTarget]
  -- Every `u` with `inTarget u` has `Fin.tail u ∈ wordCyl m n w₀` for a unique `w₀ : VSet m`
  have htail_in_V : ∀ u : Fin (n + 1) → Fin 3, inTarget u →
      ∃ w₀ : VSet m, Fin.tail u ∈ wordCyl m n w₀ := by
    intro u hu
    -- First show `Fin.tail u` is not constant on its first `m` coordinates
    have hnot_const :
        ¬ ∀ i : Fin m, (Fin.tail u) ⟨i.val, by omega⟩ = (Fin.tail u) ⟨0, by omega⟩ := by
      intro hconst
      cases v with
      | inr unit_val =>
        obtain ⟨_, hpref, hdiff⟩ := hu
        have h1 : u ⟨m, by omega⟩ = u ⟨1, by omega⟩ := by
          have h := hconst ⟨m - 1, by omega⟩
          simp only [Fin.tail, Fin.succ_mk] at h
          convert h using 2; ext; dsimp; omega
        have h2 : u ⟨1, by omega⟩ = u ⟨0, by omega⟩ := hpref ⟨1, by omega⟩ (by dsimp; omega)
        exact hdiff (h1.trans h2)
      | inl v₀ =>
        obtain ⟨_, σ, hσ⟩ := hu
        -- Then `u 0, ..., u m` has `u 1 = ... = u m`
        have htail_eq : ∀ i : Fin (m + 1), 1 ≤ i.val → u ⟨i.val, by omega⟩ = u ⟨1, by omega⟩ := by
          intro i hi
          have h := hconst ⟨i.val - 1, by omega⟩
          simp only [Fin.tail, Fin.succ_mk] at h
          convert h using 2; ext; dsimp; omega
        by_cases h01 : u ⟨0, by omega⟩ = u ⟨1, by omega⟩
        · -- Then `u 0 = u 1 = ... = u m`, contradicting `v₀ ∈ VSet m`
          obtain ⟨k, hk1, hkm, hp, h1⟩ := v₀.2
          have h0 := hσ 0
          have hk := hσ ⟨k, by omega⟩
          dsimp only at h0 hk
          rw [hp 0 (by dsimp; omega)] at h0
          rw [htail_eq ⟨k, by omega⟩ hk1, h01.symm, h1] at hk
          exact absurd (h0.symm.trans hk) (by decide)
        · -- Then `u` has `u 0 ≠ u 1 = ... = u m`, so `v₀ = ostarV hm`, contradicting `hv`!
          apply hv
          congr 1
          apply wordEquiv_vSet_eq
          let a := u ⟨0, by omega⟩
          let b := u ⟨1, by omega⟩
          have hab : b ≠ a := Ne.symm h01
          let τ : Equiv.Perm (Fin 3) :=
            (Equiv.swap 0 a).trans (Equiv.swap (Equiv.swap 0 a b) 1)
          have hτa : τ a = 0 := by
            simp only [τ, Equiv.trans_apply, Equiv.swap_apply_right]
            have hne : (0 : Fin 3) ≠ Equiv.swap 0 a b := by
              intro heq
              have h1 : Equiv.swap 0 a (0 : Fin 3) = Equiv.swap 0 a (Equiv.swap 0 a b) :=
                congrArg (Equiv.swap 0 a) heq
              rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
              exact hab h1.symm
            exact Equiv.swap_apply_of_ne_of_ne hne (by decide)
          have hτb : τ b = 1 := by simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left]
          refine wordEquiv_trans (wordEquiv_symm ⟨σ, hσ⟩) ⟨τ, fun i ↦ ?_⟩
          by_cases hi0 : i.val = 0
          · simp only [ostarV_def, ostarWord_def, hi0, ↓reduceIte]
            exact hτa
          · simp only [ostarV_def, ostarWord_def, hi0, ↓reduceIte]
            rw [htail_eq i (by omega)]
            exact hτb
    -- Find the smallest `k ∈ [1, m - 1]` where `(Fin.tail u) k ≠ (Fin.tail u) 0`
    let S := (Finset.univ : Finset (Fin m)).filter fun i ↦
      (Fin.tail u) ⟨i.val, by omega⟩ ≠ (Fin.tail u) ⟨0, by omega⟩
    have hS : S.Nonempty := by
      push Not at hnot_const
      obtain ⟨i, hi⟩ := hnot_const
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    let iMin := S.min' hS
    have hk_mem := Finset.mem_filter.1 (S.min'_mem hS)
    have hk1 : 1 ≤ iMin.val := by
      by_contra hk0
      have h0 : iMin.val = 0 := by omega
      exact hk_mem.2 (by congr 1; exact Fin.ext h0)
    have hkm : iMin.val < m := iMin.isLt
    let ut : Fin (m + 1) → Fin 3 := fun i ↦ (Fin.tail u) ⟨i.val, by omega⟩
    have hut : ∃ (k' : ℕ) (_hk1 : 1 ≤ k') (hkm' : k' < m),
        (∀ i : Fin (m + 1), i.val < k' → ut i = ut 0) ∧ ut ⟨k', by omega⟩ ≠ ut 0 := by
      refine ⟨iMin.val, hk1, hkm, fun i hi ↦ ?_, hk_mem.2⟩
      by_contra hne
      have hle := S.min'_le ⟨i.val, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge hle hi
    exact ⟨toVSet ut hut, hmn, wordEquiv_toVSet ut hut⟩
  -- For each `w₀ : VSet m` and `w ∈ wordCyl m n w₀`, choose a canonical `σ_{w₀, w} : Perm (Fin 3)`
  -- witnessing `(w 0, ..., w m) ~ w₀.1`
  have hex_σ : ∀ (w₀ : VSet m) (w : Fin n → Fin 3),
      w ∈ wordCyl m n w₀ → ∃ σ : Equiv.Perm (Fin 3),
        ∀ i : Fin (m + 1), σ (w ⟨i.val, by omega⟩) = w₀.1 i := fun w₀ w hw ↦ hw.2
  choose σOf hσOf using hex_σ
  -- Map each `(w₀, j, w)` with `stepWord m w₀ j = v` and `w ∈ wordCyl m n w₀` to
  -- `Fin.cons ((σOf w₀ w hw).symm j) w`
  let Triple := Σ (w₀ : VSet m) (j : Fin 3), {w : Fin n → Fin 3 // w ∈ wordCyl m n w₀}
  let validTriple : Triple → Prop := fun t ↦ stepWord m t.1 t.2.1 = v
  let toWord : Triple → (Fin (n + 1) → Fin 3) := fun t ↦
    Fin.cons ((σOf t.1 t.2.2.1 t.2.2.2).symm t.2.1) t.2.2.1
  have himg_eq :
      (Finset.univ.filter fun u : Fin (n + 1) → Fin 3 ↦ inTarget u) =
        (Finset.univ.filter validTriple).image toWord := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      obtain ⟨w₀, hw₀⟩ := htail_in_V u hu
      let σ := σOf w₀ (Fin.tail u) hw₀
      let j := σ (u ⟨0, by omega⟩)
      have hsw : stepWord m w₀ j = v := by
        have hsp := stepWord_of_trunc_equiv (fun i : Fin (m + 1) ↦ (Fin.tail u) ⟨i.val, by omega⟩)
          w₀ σ (hσOf w₀ (Fin.tail u) hw₀) (u ⟨0, by omega⟩)
        dsimp only at hsp
        have hu_trunc_eq : (fun i : Fin (m + 1) ↦
            if i.val = 0 then u ⟨0, by omega⟩
            else (Fin.tail u) ⟨i.val - 1, by omega⟩) =
            fun i : Fin (m + 1) ↦ u ⟨i.val, by omega⟩ := by
          ext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte]
          · simp only [hi0, ↓reduceIte, Fin.tail]
            congr 2; ext; dsimp; omega
        rw [hu_trunc_eq] at hsp
        cases hsw_case : stepWord m w₀ j with
        | inl v' =>
          rw [hsw_case] at hsp
          cases v with
          | inr unit_val =>
            exfalso
            obtain ⟨_, hpref, hdiff⟩ := hu
            obtain ⟨τ, hτ⟩ := hsp
            obtain ⟨k, hk1, hkm, hp, h1⟩ := v'.2
            have h0 := hτ 0
            have hk := hτ ⟨k, by omega⟩
            dsimp only at h0 hk
            rw [hp 0 (by dsimp; omega)] at h0
            rw [hpref ⟨k, by omega⟩ (by omega), h1] at hk
            exact absurd (h0.symm.trans hk) (by decide)
          | inl v₀ =>
            congr 1
            exact wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm hsp) hu.2)
        | inr unit_val =>
          rw [hsw_case] at hsp
          cases v with
          | inr unit_val' => rfl
          | inl v₀ =>
            exfalso
            obtain ⟨_, τ, hτ⟩ := hu
            obtain ⟨k, hk1, hkm, hp, h1⟩ := v₀.2
            have h0 := hτ 0
            have hk := hτ ⟨k, by omega⟩
            dsimp only at h0 hk
            rw [hp 0 (by dsimp; omega)] at h0
            have hsp_k := hsp ⟨k, by omega⟩ hkm
            have hk_eq : (if (⟨k, by omega⟩ : Fin (m + 1)).val = 0 then u ⟨0, by omega⟩
                else (Fin.tail u) ⟨(⟨k, by omega⟩ : Fin (m + 1)).val - 1, by omega⟩) =
                u ⟨k, by omega⟩ := congrFun hu_trunc_eq ⟨k, by omega⟩
            have h0_eq : (if (0 : Fin (m + 1)).val = 0 then u ⟨0, by omega⟩
                else (Fin.tail u) ⟨(0 : Fin (m + 1)).val - 1, by omega⟩) =
                u ⟨0, by omega⟩ := congrFun hu_trunc_eq 0
            rw [hk_eq, h0_eq] at hsp_k
            rw [hsp_k, h1] at hk
            exact absurd (h0.symm.trans hk) (by decide)
      refine ⟨⟨w₀, j, ⟨Fin.tail u, hw₀⟩⟩, hsw, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [toWord, j, σ]
      · intro r; rfl
    · rintro ⟨⟨w₀, j, ⟨w, hw⟩⟩, hsw, rfl⟩
      let σ := σOf w₀ w hw
      let uCons : Fin (n + 1) → Fin 3 := Fin.cons (σ.symm j) w
      have hsp := stepWord_of_trunc_equiv (fun i : Fin (m + 1) ↦ w ⟨i.val, by omega⟩)
        w₀ σ (hσOf w₀ w hw) (σ.symm j)
      rw [Equiv.apply_symm_apply, hsw] at hsp
      dsimp only at hsp
      have hu_trunc_eq : (fun i : Fin (m + 1) ↦
          if i.val = 0 then σ.symm j else w ⟨i.val - 1, by omega⟩) =
          fun i : Fin (m + 1) ↦ uCons ⟨i.val, by have := i.isLt; omega⟩ := by
        ext i
        refine Fin.cases rfl (fun r ↦ ?_) i
        rfl
      cases v with
      | inl v₀ =>
        rw [hu_trunc_eq] at hsp
        exact ⟨by omega, hsp⟩
      | inr unit_val =>
        refine ⟨by omega, fun i hi ↦ ?_, ?_⟩
        · by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
            exact congrArg uCons hi_eq
          · have hlt : i.val < m + 1 := Nat.lt_succ_of_lt hi
            have hsp_i := hsp ⟨i.val, hlt⟩ (by change i.val < m; exact hi)
            simp only [hi0, ↓reduceIte] at hsp_i
            have hi_succ : i = (⟨i.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
            change uCons i = uCons ⟨0, Nat.zero_lt_succ n⟩
            rw [hi_succ]
            exact hsp_i
        · obtain ⟨k, hk1, hkm, hp, h1⟩ := w₀.2
          have h0_w := hσOf w₀ w hw 0
          have hk_w := hσOf w₀ w hw ⟨k, by omega⟩
          rw [hp 0 (by dsimp; omega)] at h0_w
          rw [h1] at hk_w
          have hne_wk : w (⟨0, by omega⟩ : Fin n) ≠ w (⟨k, by omega⟩ : Fin n) := fun heq ↦
            absurd (h0_w.symm.trans ((congrArg σ heq).trans hk_w)) (by decide)
          have h_m : uCons ⟨m, by omega⟩ = w ⟨m - 1, by omega⟩ := by
            have : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m - 1, by omega⟩ : Fin n).succ :=
              Fin.ext (by dsimp; omega)
            rw [this]
            rfl
          have h_1 : uCons ⟨1, by omega⟩ = w ⟨0, by omega⟩ := rfl
          have h_01 : uCons ⟨1, by omega⟩ = uCons ⟨0, by omega⟩ := by
            have h := hsp (⟨1, by omega⟩ : Fin (m + 1)) (by dsimp; omega)
            simp only [one_ne_zero, ↓reduceIte] at h
            exact h
          change uCons ⟨m, by omega⟩ ≠ uCons ⟨0, by omega⟩
          by_cases hkm1 : k = m - 1
          · subst hkm1
            rw [← h_m, ← h_1, h_01] at hne_wk
            exact Ne.symm hne_wk
          · -- `w` already changed before `m - 1`, contradicting `hsp` at `k + 1 < m`
            exfalso
            have hk1_lt : k + 1 < m := by omega
            have heq_k1 : w ⟨k, by omega⟩ = uCons ⟨0, by omega⟩ := by
              have h := hsp ⟨k + 1, by omega⟩ hk1_lt
              simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at h
              exact h
            rw [← h_01, h_1] at heq_k1
            exact hne_wk heq_k1.symm
  have hinj : Set.InjOn toWord ↑(Finset.univ.filter validTriple) := by
    rintro ⟨w₁, j₁, ⟨u₁, hu₁⟩⟩ _ ⟨w₂, j₂, ⟨u₂, hu₂⟩⟩ _ heq
    have hu_eq : u₁ = u₂ := by
      funext i
      have := congrFun heq i.succ
      simpa only [toWord, Fin.cons_succ] using this
    subst hu_eq
    have hw_eq : w₁ = w₂ :=
      wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm hu₁.2) hu₂.2)
    subst hw_eq
    have hj_eq : j₁ = j₂ := by
      have := congrFun heq 0
      simp only [toWord, Fin.cons_zero] at this
      exact (σOf w₁ u₁ hu₁).symm.injective this
    subst hj_eq
    rfl
  -- Bound each triple `(w₀, j, w)` by `maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) * ...`
  have htriple_le : ∀ t ∈ Finset.univ.filter validTriple,
      wordArea (toWord t) ^ δ * wordDiam (toWord t) ^ (1 - δ) ≤
        maxInvRpow t.1.1 t.2.1 (3 * δ + lambdaConst * (1 - δ)) *
          (wordArea t.2.2.1 ^ δ * wordDiam t.2.2.1 ^ (1 - δ)) := by
    rintro ⟨w₀, j, ⟨w, hw⟩⟩ _
    let σ := σOf w₀ w hw
    let j' := σ.symm j
    let M : ℝ := maxInvRpow w₀.1 j 1
    have hM : 0 ≤ M := (maxInvRpow_pos w₀.1 j 1).le
    have hb : ∀ x ∈ wordSimplex w, (2 - x j')⁻¹ ≤ M := by
      intro x hx
      -- Map `x ∈ wordSimplex w` to `permVec σ x ∈ wordSimplex w₀.1`
      let w_pref : Fin (m + 1) → Fin 3 := fun i ↦ w ⟨i.val, by omega⟩
      have hx_pref : x ∈ wordSimplex w_pref := by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨z, hz_mem, hz_eq⟩ := wordMap_prefix (by omega : m + 1 ≤ n) w y
        exact ⟨z, hz_mem hy, hz_eq.symm⟩
      have hσ_w : (fun i : Fin (m + 1) ↦ σ (w_pref i)) = w₀.1 :=
        funext fun i ↦ hσOf w₀ w hw i
      have hperm_mem : permVec σ x ∈ wordSimplex w₀.1 := by
        rw [← hσ_w, wordSimplex_perm]
        exact ⟨x, hx_pref, rfl⟩
      have hcoord : x j' = permVec σ x j := by
        simp [permVec_apply, j']
      rw [hcoord]
      simpa [M] using le_maxInvRpow w₀.1 j 1 hperm_mem
    have harea := wordArea_cons_le_of_bound j' w hM hb
    have hdiam := wordDiam_cons_le_of_bound j' w hM hb
    have harea_pow : wordArea (Fin.cons j' w) ^ δ ≤ (M ^ 3) ^ δ * wordArea w ^ δ := by
      rw [← Real.mul_rpow (by positivity) (wordArea_pos w).le]
      exact Real.rpow_le_rpow (wordArea_pos _).le harea hδ0.le
    have hdiam_pow : wordDiam (Fin.cons j' w) ^ (1 - δ) ≤
        (M ^ lambdaConst) ^ (1 - δ) * wordDiam w ^ (1 - δ) := by
      rw [← Real.mul_rpow (by positivity) (wordDiam_nonneg w)]
      exact Real.rpow_le_rpow (wordDiam_nonneg _) hdiam (by linarith)
    have hM_rpow : (M ^ 3) ^ δ * (M ^ lambdaConst) ^ (1 - δ) =
        maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) := by
      obtain ⟨y, hy, hy_eq⟩ := exists_eq_maxInvRpow w₀.1 j 1
      have hy_pos : 0 < (2 - y j)⁻¹ :=
        inv_pos.2 (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w₀.1 hy) j)
      have hM_val : M = (2 - y j)⁻¹ := by simpa [M] using hy_eq
      have h_all : maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) =
          M ^ (3 * δ + lambdaConst * (1 - δ)) := by
        rw [hM_val]
        refine le_antisymm ?_ ?_
        · refine csSup_le ((wordSimplex_nonempty w₀.1).image _) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hz_le : (2 - z j)⁻¹ ≤ (2 - y j)⁻¹ := by
            simpa [hM_val, M] using le_maxInvRpow w₀.1 j 1 hz
          have hexp_nonneg : 0 ≤ 3 * δ + lambdaConst * (1 - δ) := by
            have := lambdaConst_pos; nlinarith
          exact Real.rpow_le_rpow
            (inv_nonneg.2 (two_sub_coord_pos (wordSimplex_subset_stdSimplex3 w₀.1 hz) j).le)
            hz_le hexp_nonneg
        · simpa using le_maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) hy
      rw [h_all, ← Real.rpow_natCast M 3, ← Real.rpow_mul hM, ← Real.rpow_mul hM,
        ← Real.rpow_add (hM_val ▸ hy_pos)]
      ring_nf
    calc wordArea (toWord ⟨w₀, j, ⟨w, hw⟩⟩) ^ δ * wordDiam (toWord ⟨w₀, j, ⟨w, hw⟩⟩) ^ (1 - δ)
        ≤ ((M ^ 3) ^ δ * wordArea w ^ δ) *
            ((M ^ lambdaConst) ^ (1 - δ) * wordDiam w ^ (1 - δ)) :=
          mul_le_mul harea_pow hdiam_pow
            (Real.rpow_nonneg (wordDiam_nonneg _) _)
            (mul_nonneg (Real.rpow_natCast M 3 ▸ Real.rpow_nonneg (Real.rpow_nonneg hM 3) δ)
              (Real.rpow_nonneg (wordArea_pos w).le δ))
      _ = ((M ^ 3) ^ δ * (M ^ lambdaConst) ^ (1 - δ)) *
            (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by ring
      _ = maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) *
            (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by rw [hM_rpow]
  calc X_word m (n + 1) δ v
      = ∑ u : Fin (n + 1) → Fin 3 with inTarget u,
          wordArea u ^ δ * wordDiam u ^ (1 - δ) := hLHS_eq
    _ = ∑ t ∈ Finset.univ.filter validTriple,
          wordArea (toWord t) ^ δ * wordDiam (toWord t) ^ (1 - δ) := by
        rw [himg_eq, Finset.sum_image hinj]
    _ ≤ ∑ t ∈ Finset.univ.filter validTriple,
          maxInvRpow t.1.1 t.2.1 (3 * δ + lambdaConst * (1 - δ)) *
            (wordArea t.2.2.1 ^ δ * wordDiam t.2.2.1 ^ (1 - δ)) :=
        Finset.sum_le_sum htriple_le
    _ = ∑ w₀ : VSet m, matrixB m δ v (Sum.inl w₀) * X_word m n δ (Sum.inl w₀) := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
        rw [Fintype.sum_sigma, Finset.sum_comm]
        simp only [matrixB_def, Matrix.of_apply, X_word_def, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_subtype (p := fun w ↦ w ∈ wordCyl m n w₀)
          (Finset.univ.filter fun w : Fin n → Fin 3 ↦ w ∈ wordCyl m n w₀)
          (fun w ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun w ↦ ∑ j : Fin 3,
            (if stepWord m w₀ j = v then
              maxInvRpow w₀.1 j (3 * δ + lambdaConst * (1 - δ)) else 0) *
            (wordArea w ^ δ * wordDiam w ^ (1 - δ)))]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hsw <;> simp

end Papers.arxiv_2110_07264
