module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Papers.arxiv_2105_00179.Defs
import Papers.arxiv_2105_00179.QRAndBenchmark

/-!
# Preliminary Coordinate Estimates and Remark 3.1

This module establishes the general preliminary coordinate bounds for approximate isometries on
subsets of `EuclideanSpace ℝ (Fin n)` containing `standardFrame n`, together with the structural
observations of Remark 3.1 (main.tex:1471):

* `standardFrame_subset_closedBall` and
  `isRoughIsometricEmbedding_abs_norm_sub_le_on_standardFrame`: containment of `standardFrame n` in
  closed balls of radius `d ≥ 1` and restriction of `Metric.IsRoughIsometricEmbedding ε` to
  `standardFrame n`.
* `jungSigma_pos`, `lt_jungEpsUpperBound_iff`, `jungEpsUpperBound_pos`, and
  `jungEpsUpperBound_eq_one_div_jungSigma`: positivity and characterization of `jungSigma` and
  `jungEpsUpperBound`.
* `triangular_norm_sq_bounds` (eq. (3.4), main.tex:846), `triangular_sub_norm_sq_bounds`
  (eq. (3.5), main.tex:852), and `abs_norm_sub_le_on_standardFrame_iff`: squared-norm frame
  inequalities in upper-triangularized coordinates.
* `IsJungCoeffSystem.triangular_coord_bounds`: core inductive coordinate estimate of Theorem 3.1
  (main.tex:783; eq. (3.2), main.tex:807) for an arbitrary `IsJungCoeffSystem ε c`.
* `remark_3_1_i_sufficient_and_necessary`, `subdiag_rhs_lt_nine`,
  `exists_least_subdiag_coeff_le_nine`, `le_diag_quadratic_iff_sqrt_le`, and
  `IsJungCoeffSystem.sqrt_bound_le_diag`: necessity and sufficiency remarks, the `≤ 9` subdiagonal
  bound, and the quadratic-root characterization of the diagonal recurrence inequality.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_00179

/-! ### 1. Standard frame containment and restriction -/

/-- For `d ≥ 1`, `standardFrame n` is contained in the closed ball of radius `d` around `0`. -/
theorem standardFrame_subset_closedBall {n : ℕ} {d : ℝ} (hd : 1 ≤ d) :
    standardFrame n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d := by
  intro x hx
  rw [mem_standardFrame_iff] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · simp [Metric.mem_closedBall, zero_le_one.trans hd]
  · simpa [Metric.mem_closedBall] using hd

/-- Restricting a `Metric.IsRoughIsometricEmbedding ε` on `D` (`standardFrame n ⊆ D`) yields the
pairwise norm-distortion bound `|‖f x - f y‖ - ‖x - y‖| ≤ ε` on `standardFrame n`
(eq. (3.1), main.tex:791). -/
theorem isRoughIsometricEmbedding_abs_norm_sub_le_on_standardFrame {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D) {ε : ℝ}
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε :=
  fun x hx y hy ↦ (isRoughIsometricEmbedding_subtype_iff.mp hf).2 ⟨x, hD hx⟩ ⟨y, hD hy⟩

/-! ### 2. Positivity and characterization of `jungSigma` and `jungEpsUpperBound` -/

/-- When `n ≥ 2` and `c` is positive on and below the diagonal, `jungSigma c` is positive. -/
theorem jungSigma_pos {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : ∀ i j : Fin n, j ≤ i → 0 < c i j) : 0 < jungSigma c := by
  rw [jungSigma_def]
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hk₀_pos : 0 < (c ⟨(k₀ : ℕ) + 1, by omega⟩ ⟨(k₀ : ℕ), by omega⟩) ^ 2 :=
    pow_pos (hc ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.le_def])) 2
  have hle :
      (c ⟨(k₀ : ℕ) + 1, by omega⟩ ⟨(k₀ : ℕ), by omega⟩) ^ 2 ≤
        ∑ k : Fin (n - 1), (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2 :=
    Finset.single_le_sum
      (f := fun k : Fin (n - 1) ↦ (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le hk₀_pos hle

/-- Strict-upper-bound characterization of `jungEpsUpperBound`. -/
@[simp, grind =]
theorem lt_jungEpsUpperBound_iff {n : ℕ} {hn : 2 ≤ n} {c : Fin n → Fin n → ℕ} {ε : ℝ} :
    ε < jungEpsUpperBound hn c ↔
      ε < 1 / (jungSigma c : ℝ) ∧ (∀ i : Fin n, ε < 1 / (2 * (c i i : ℝ))) ∧ ε < 1 / 12 := by
  rw [jungEpsUpperBound_def, lt_min_iff, lt_min_iff, Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- When `n ≥ 2` and `c` is positive on and below the diagonal, `jungEpsUpperBound hn c > 0`. -/
theorem jungEpsUpperBound_pos {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : ∀ i j : Fin n, j ≤ i → 0 < c i j) : 0 < jungEpsUpperBound hn c := by
  rw [lt_jungEpsUpperBound_iff]
  refine ⟨?_, fun i ↦ ?_, by norm_num⟩
  · have hsig : (0 : ℝ) < jungSigma c := Nat.cast_pos.mpr (jungSigma_pos hn hc)
    positivity
  · have hcii : (0 : ℝ) < c i i := Nat.cast_pos.mpr (hc i i le_rfl)
    positivity

/-- Whenever `jungSigma c ≥ 12` and `2 * c i i ≤ jungSigma c` for all `i`,
`jungEpsUpperBound hn c` simplifies to `1 / (jungSigma c : ℝ)`. -/
theorem jungEpsUpperBound_eq_one_div_jungSigma {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : ∀ i j : Fin n, j ≤ i → 0 < c i j) (h12 : 12 ≤ jungSigma c)
    (hdiag : ∀ i : Fin n, 2 * c i i ≤ jungSigma c) :
    jungEpsUpperBound hn c = 1 / (jungSigma c : ℝ) := by
  rw [jungEpsUpperBound_def, min_eq_left_iff, le_min_iff, Finset.le_inf'_iff]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · have hcii : (0 : ℝ) < 2 * (c i i : ℝ) := by
      have hpos : (0 : ℝ) < c i i := Nat.cast_pos.mpr (hc i i le_rfl)
      positivity
    have hle : 2 * (c i i : ℝ) ≤ (jungSigma c : ℝ) := by exact_mod_cast hdiag i
    exact one_div_le_one_div_of_le hcii hle
  · have hle : (12 : ℝ) ≤ (jungSigma c : ℝ) := by exact_mod_cast h12
    exact one_div_le_one_div_of_le (by norm_num) hle

/-! ### 3. Squared-norm frame inequalities and inductive coordinate estimates -/

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp

private lemma norm_single_sub_single_eq_sqrt_two {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
        EuclideanSpace.single l (1 : ℝ)‖ = Real.sqrt 2 := by
  have hinner :
      inner ℝ (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single l (1 : ℝ)) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hkl]
    · simp [hik]
  have hsq :
      ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
          EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_single_one, norm_single_one, hinner]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma sqrt_two_lt_twenty_nine_div_twenty : Real.sqrt 2 < 29 / 20 := by
  calc Real.sqrt 2 < Real.sqrt ((29 / 20 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 29 / 20 := Real.sqrt_sq (by norm_num)

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)

private lemma sum_Iic_eq_add_sum_Iio {n : ℕ} (k : Fin n) (g : Fin n → ℝ) :
    ∑ i ∈ Finset.Iic k, g i = g k + ∑ i ∈ Finset.Iio k, g i := by
  have hset : Finset.Iic k = insert k (Finset.Iio k) := by
    ext i
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hset, Finset.sum_insert Finset.notMem_Iio_self]

private lemma sum_Iio_fin_eq_sum_fin {n : ℕ} (k : Fin n) (g : Fin n → ℝ) :
    ∑ i ∈ Finset.Iio k, g i = ∑ r : Fin k, g ⟨(r : ℕ), r.isLt.trans k.isLt⟩ :=
  Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ), Fin.lt_def.mp (Finset.mem_Iio.mp hi)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r _ ↦ ⟨⟨(r : ℕ), r.isLt.trans k.isLt⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr r.isLt), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma triangular_vec_norm_sq {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    {row : Fin n → ℝ} (hv : ∀ i : Fin n, v.ofLp i = if i ≤ j then row i else 0) :
    ‖v‖ ^ 2 = ∑ i ∈ Finset.Iic j, (row i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin n, ‖v.ofLp i‖ ^ 2) = ∑ i : Fin n, if i ≤ j then (row i) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i]
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter]
  congr 1
  ext i
  simp

private lemma triangular_vec_sub_norm_sq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} {k l : Fin n}
    (hkl : k < l) {rowK rowL : Fin n → ℝ}
    (hu : ∀ i : Fin n, u.ofLp i = if i ≤ k then rowK i else 0)
    (hv : ∀ i : Fin n, v.ofLp i = if i ≤ l then rowL i else 0) :
    ‖u - v‖ ^ 2 =
      (∑ i ∈ Finset.Iic k, (rowK i) ^ 2) -
        (∑ i ∈ Finset.Iic k, 2 * rowK i * rowL i) +
        (∑ i ∈ Finset.Iic l, (rowL i) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpoint :
      ∀ i : Fin n, ‖(u - v).ofLp i‖ ^ 2 =
        (if i ≤ k then (rowK i) ^ 2 else 0) -
          (if i ≤ k then 2 * rowK i * rowL i else 0) +
          (if i ≤ l then (rowL i) ^ 2 else 0) := by
    intro i
    change ‖u.ofLp i - v.ofLp i‖ ^ 2 = _
    rw [hu i, hv i, Real.norm_eq_abs, sq_abs]
    by_cases hik : i ≤ k
    · have hil : i ≤ l := hik.trans hkl.le
      simp only [hik, hil, ↓reduceIte]; ring
    · by_cases hil : i ≤ l
      · simp only [hik, hil, ↓reduceIte]; ring
      · simp [hik, hil]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hfk : Finset.univ.filter (· ≤ k) = Finset.Iic k := by ext i; simp
  have hfl : Finset.univ.filter (· ≤ l) = Finset.Iic l := by ext i; simp
  rw [hfk, hfl]

/-- Squared-norm bounds `(1 - ε)^2 ≤ ∑_{i ≤ j} (e' j i)^2 ≤ (1 + ε)^2` (eq. (3.4), main.tex:846)
for upper-triangularized images of the standard basis vectors under a map fixing `0` and
satisfying the `ε`-isometry bound on `standardFrame n` with `ε ≤ 1`. -/
theorem triangular_norm_sq_bounds {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : standardFrame n ⊆ D) {ε : ℝ} (hε_le : ε ≤ 1) {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (j : Fin n) :
    (1 - ε) ^ 2 ≤ ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ∧
      ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ≤ (1 + ε) ^ 2 := by
  have hdist := hf (EuclideanSpace.single j 1) (single_mem_standardFrame j) 0
    (zero_mem_standardFrame n)
  rw [hf0, sub_zero, sub_zero, norm_single_one] at hdist
  have hnorm_eq :
      ‖Matrix.toEuclideanLin P
          (f ⟨EuclideanSpace.single j 1, hD (single_mem_standardFrame j)⟩)‖ ^ 2 =
        ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 :=
    triangular_vec_norm_sq (he' j)
  rw [norm_toEuclideanLin_of_mem_orthogonalGroup hP] at hnorm_eq
  rw [← hnorm_eq]
  have habs := abs_le.mp hdist
  exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) 2,
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩

/-- Pairwise squared-distance bounds `(√2 - ε)^2 ≤ … ≤ (√2 + ε)^2` (eq. (3.5), main.tex:852) for
`k < l` on upper-triangularized images of the standard basis vectors under a map satisfying the
`ε`-isometry bound on `standardFrame n` with `ε ≤ √2`. -/
theorem triangular_sub_norm_sq_bounds {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : standardFrame n ⊆ D) {ε : ℝ} (hε_le : ε ≤ Real.sqrt 2)
    {f : D → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    {k l : Fin n} (hkl : k < l) :
    (Real.sqrt 2 - ε) ^ 2 ≤
        (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
          (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
          (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ∧
      (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
          (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
          (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ≤
        (Real.sqrt 2 + ε) ^ 2 := by
  have hdist := hf (EuclideanSpace.single k 1) (single_mem_standardFrame k)
    (EuclideanSpace.single l 1) (single_mem_standardFrame l)
  rw [norm_single_sub_single_eq_sqrt_two hkl.ne] at hdist
  have hnorm_eq :
      ‖Matrix.toEuclideanLin P
            (f ⟨EuclideanSpace.single k 1, hD (single_mem_standardFrame k)⟩) -
          Matrix.toEuclideanLin P
            (f ⟨EuclideanSpace.single l 1, hD (single_mem_standardFrame l)⟩)‖ ^ 2 =
        (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
          (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
          (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) :=
    triangular_vec_sub_norm_sq hkl (he' k) (he' l)
  rw [← map_sub, norm_toEuclideanLin_of_mem_orthogonalGroup hP] at hnorm_eq
  rw [← hnorm_eq]
  have habs := abs_le.mp hdist
  exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) 2,
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩

/-- For `0 ≤ ε ≤ 1` and `f(0) = 0`, the pairwise `ε`-isometry inequality on `standardFrame n` is
equivalent to the conjunction of the squared-norm bounds (eqs. (3.4) and (3.5), main.tex:846-852)
in orthogonal triangular coordinates. -/
theorem abs_norm_sub_le_on_standardFrame_iff {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : standardFrame n ⊆ D) {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0) :
    (∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
        |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε) ↔
      (∀ j : Fin n,
        (1 - ε) ^ 2 ≤ ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ∧
          ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ≤ (1 + ε) ^ 2) ∧
      (∀ k l : Fin n, k < l →
        (Real.sqrt 2 - ε) ^ 2 ≤
            (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
              (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
              (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ∧
          (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
              (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
              (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ≤
            (Real.sqrt 2 + ε) ^ 2) := by
  refine ⟨fun hf ↦ ⟨triangular_norm_sq_bounds hD hε_le hf0 hf hP he',
    fun k l hkl ↦ triangular_sub_norm_sq_bounds hD (hε_le.trans one_le_sqrt_two) hf hP he' hkl⟩,
    ?_⟩
  rintro ⟨hel1, helk⟩ x hx y hy
  have hsingle_norm : ∀ j : Fin n,
      |‖f ⟨EuclideanSpace.single j 1, hD (single_mem_standardFrame j)⟩‖ - 1| ≤ ε := by
    intro j
    have hnorm_eq :
        ‖f ⟨EuclideanSpace.single j 1, hD (single_mem_standardFrame j)⟩‖ ^ 2 =
          ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 := by
      rw [← norm_toEuclideanLin_of_mem_orthogonalGroup hP]
      exact triangular_vec_norm_sq (he' j)
    obtain ⟨hlow_sq, hhigh_sq⟩ := hel1 j
    rw [← hnorm_eq] at hlow_sq hhigh_sq
    have hlow := (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp hlow_sq
    have hhigh := (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hhigh_sq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpair_norm : ∀ {k l : Fin n}, k < l →
      |‖f ⟨EuclideanSpace.single k 1, hD (single_mem_standardFrame k)⟩ -
          f ⟨EuclideanSpace.single l 1, hD (single_mem_standardFrame l)⟩‖ - Real.sqrt 2| ≤ ε := by
    intro k l hkl
    have hnorm_eq :
        ‖f ⟨EuclideanSpace.single k 1, hD (single_mem_standardFrame k)⟩ -
            f ⟨EuclideanSpace.single l 1, hD (single_mem_standardFrame l)⟩‖ ^ 2 =
          (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
            (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
            (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) := by
      rw [← norm_toEuclideanLin_of_mem_orthogonalGroup hP, map_sub]
      exact triangular_vec_sub_norm_sq hkl (he' k) (he' l)
    obtain ⟨hlow_sq, hhigh_sq⟩ := helk k l hkl
    rw [← hnorm_eq] at hlow_sq hhigh_sq
    have hsqrt2_ge : 0 ≤ Real.sqrt 2 - ε := sub_nonneg.mpr (hε_le.trans one_le_sqrt_two)
    have hlow := (sq_le_sq₀ hsqrt2_ge (norm_nonneg _)).mp hlow_sq
    have hhigh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hhigh_sq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases mem_standardFrame_iff.mp hx with rfl | ⟨i, rfl⟩ <;>
    rcases mem_standardFrame_iff.mp hy with rfl | ⟨j, rfl⟩
  · simpa [hf0] using hε_nonneg
  · rw [hf0, zero_sub, zero_sub, norm_neg, norm_neg, norm_single_one]
    exact hsingle_norm j
  · rw [hf0, sub_zero, sub_zero, norm_single_one]
    exact hsingle_norm i
  · rcases lt_trichotomy i j with hij | rfl | hji
    · rw [norm_single_sub_single_eq_sqrt_two hij.ne]
      exact hpair_norm hij
    · simpa using hε_nonneg
    · rw [norm_sub_rev (f _), norm_sub_rev (EuclideanSpace.single i (1 : ℝ)),
        norm_single_sub_single_eq_sqrt_two hji.ne]
      exact hpair_norm hji

private lemma diag_step_of_col_bounds {n : ℕ} {ε : ℝ} {e' : Fin n → Fin n → ℝ}
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    (hel1 : ∀ j : Fin n,
      (1 - ε) ^ 2 ≤ ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ∧
        ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ≤ (1 + ε) ^ 2)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_diag : ∀ i : Fin n, ε < 1 / (2 * (c i i : ℝ))) (hε_12 : ε < 1 / 12)
    (k : Fin n)
    (hoff : ∀ r : Fin n, r < k → -(c k r : ℝ) * ε ≤ e' k r ∧ e' k r ≤ (c k r : ℝ) * ε) :
    1 - (c k k : ℝ) * ε ≤ e' k k ∧ e' k k ≤ 1 + ε := by
  obtain ⟨hlow_sum, hhigh_sum⟩ := hel1 k
  rw [sum_Iic_eq_add_sum_Iio] at hlow_sum hhigh_sum
  have htail_nonneg : 0 ≤ ∑ i ∈ Finset.Iio k, (e' k i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have he_upper : e' k k ≤ 1 + ε :=
    (sq_le_sq₀ (hdiag_nonneg k) (by linarith)).mp (by linarith)
  by_cases hk0 : (k : ℕ) = 0
  · have hIio_empty : Finset.Iio k = ∅ := by ext i; simp [Fin.lt_def, hk0]
    rw [hIio_empty, Finset.sum_empty, add_zero] at hlow_sum
    have he_lower1 : 1 - ε ≤ e' k k :=
      (sq_le_sq₀ (by linarith) (hdiag_nonneg k)).mp hlow_sum
    have hckk_ge : (1 : ℝ) ≤ (c k k : ℝ) := by exact_mod_cast hc.pos le_rfl
    exact ⟨by nlinarith, he_upper⟩
  · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk0
    let S : ℕ := ∑ r : Fin k, (c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩) ^ 2
    have htail_bound : ∑ i ∈ Finset.Iio k, (e' k i) ^ 2 ≤ (S : ℝ) * ε ^ 2 := by
      rw [sum_Iio_fin_eq_sum_fin, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      let r' : Fin n := ⟨(r : ℕ), r.isLt.trans k.isLt⟩
      have hrk : r' < k := r.isLt
      have hcol : c k r' = c ⟨(r : ℕ) + 1, by omega⟩ r' :=
        hc.col_eq hrk (by simp [r', Fin.lt_def])
      obtain ⟨hl, hu⟩ := hoff r' hrk
      have habs : |e' k r'| ≤ (c ⟨(r : ℕ) + 1, by omega⟩ r' : ℝ) * ε := by
        rw [← hcol]
        exact abs_le.mpr ⟨by linarith, hu⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      simpa [r', mul_pow] using hsq
    have hckk_pos : 1 ≤ c k k := hc.pos le_rfl
    have hS_le : (S : ℝ) ≤ (3 * (c k k : ℝ) - 1) * ((c k k : ℝ) - 1) := by
      have h1 : 1 ≤ 3 * c k k := by omega
      have hcast :
          (((3 * c k k - 1) * (c k k - 1) : ℕ) : ℝ) =
            (3 * (c k k : ℝ) - 1) * ((c k k : ℝ) - 1) := by
        push_cast [h1, hckk_pos]; rfl
      rw [← hcast]
      exact_mod_cast hc.diag_bound hk_pos
    have h2ckk_eps : 2 * (c k k : ℝ) * ε < 1 := by
      have hpos : (0 : ℝ) < 2 * (c k k : ℝ) := by
        have hcpos : (0 : ℝ) < c k k := by exact_mod_cast hckk_pos
        positivity
      exact (lt_div_iff₀' hpos).mp (hε_diag k)
    have hquad_le : (1 - (c k k : ℝ) * ε) ^ 2 ≤ (1 - ε) ^ 2 - (S : ℝ) * ε ^ 2 := by
      have hid :
          ((1 - ε) ^ 2 - (S : ℝ) * ε ^ 2) - (1 - (c k k : ℝ) * ε) ^ 2 =
            2 * ε * ((c k k : ℝ) - 1) * (1 - 2 * (c k k : ℝ) * ε) +
              ε ^ 2 * ((3 * (c k k : ℝ) - 1) * ((c k k : ℝ) - 1) - (S : ℝ)) := by
        ring
      have hckk_one : (1 : ℝ) ≤ (c k k : ℝ) := by exact_mod_cast hckk_pos
      have hterm1 : 0 ≤ 2 * ε * ((c k k : ℝ) - 1) * (1 - 2 * (c k k : ℝ) * ε) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      have hterm2 : 0 ≤ ε ^ 2 * ((3 * (c k k : ℝ) - 1) * ((c k k : ℝ) - 1) - (S : ℝ)) :=
        mul_nonneg (sq_nonneg ε) (by linarith)
      linarith
    have he_sq_ge : (1 - (c k k : ℝ) * ε) ^ 2 ≤ (e' k k) ^ 2 := by linarith
    have hone_sub_nonneg : 0 ≤ 1 - (c k k : ℝ) * ε := by
      have hc_nonneg : (0 : ℝ) ≤ (c k k : ℝ) * ε := by positivity
      linarith
    exact ⟨(sq_le_sq₀ hone_sub_nonneg (hdiag_nonneg k)).mp he_sq_ge, he_upper⟩

private lemma offdiag_step_of_col_bounds {n : ℕ} {ε : ℝ} {e' : Fin n → Fin n → ℝ}
    (hel1 : ∀ j : Fin n,
      (1 - ε) ^ 2 ≤ ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ∧
        ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 ≤ (1 + ε) ^ 2)
    (helk : ∀ k l : Fin n, k < l →
      (Real.sqrt 2 - ε) ^ 2 ≤
          (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
            (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
            (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ∧
        (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
            (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
            (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ≤
          (Real.sqrt 2 + ε) ^ 2)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c) (hε_pos : 0 < ε)
    {k l : Fin n} (hkl : k < l) (hdiag_k : 1 - (c k k : ℝ) * ε ≤ e' k k)
    (hoff_k : ∀ r : Fin n, r < k → -(c k r : ℝ) * ε ≤ e' k r ∧ e' k r ≤ (c k r : ℝ) * ε)
    (hoff_l : ∀ r : Fin n, r < k → -(c l r : ℝ) * ε ≤ e' l r ∧ e' l r ≤ (c l r : ℝ) * ε) :
    -(c l k : ℝ) * ε ≤ e' l k ∧ e' l k ≤ (c l k : ℝ) * ε := by
  let k' : Fin (n - 1) := ⟨(k : ℕ), by omega⟩
  have hk'_eq : (⟨(k' : ℕ), by omega⟩ : Fin n) = k := Fin.ext rfl
  have hden_pos : 0 < 1 - (c k k : ℝ) * ε := by simpa [hk'_eq] using hc.one_sub_diag_mul_pos k'
  have hekk_pos : 0 < e' k k := lt_of_lt_of_le hden_pos hdiag_k
  obtain ⟨hcross_low, hcross_high⟩ := helk k l hkl
  have hsplit_cross := sum_Iic_eq_add_sum_Iio k fun i ↦ 2 * e' k i * e' l i
  rw [hsplit_cross] at hcross_low hcross_high
  let S_k : ℝ := ∑ r : Fin k', ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)
  have hprev_abs : |∑ i ∈ Finset.Iio k, 2 * e' k i * e' l i| ≤ 2 * S_k * ε ^ 2 := by
    rw [sum_Iio_fin_eq_sum_fin]
    calc |∑ r : Fin k',
            2 * e' k ⟨(r : ℕ), r.isLt.trans k.isLt⟩ * e' l ⟨(r : ℕ), r.isLt.trans k.isLt⟩|
        ≤ ∑ r : Fin k',
            |2 * e' k ⟨(r : ℕ), r.isLt.trans k.isLt⟩ * e' l ⟨(r : ℕ), r.isLt.trans k.isLt⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin k',
            2 * ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2 * ε ^ 2) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          let r' : Fin n := ⟨(r : ℕ), r.isLt.trans k.isLt⟩
          have hrk : r' < k := r.isLt
          have hck : c k r' = c ⟨(r : ℕ) + 1, by omega⟩ r' :=
            hc.col_eq hrk (by simp [r', Fin.lt_def])
          have hcl : c l r' = c ⟨(r : ℕ) + 1, by omega⟩ r' :=
            hc.col_eq (hrk.trans hkl) (by simp [r', Fin.lt_def])
          have habs_k : |e' k r'| ≤ (c ⟨(r : ℕ) + 1, by omega⟩ r' : ℝ) * ε := by
            rw [← hck]
            exact abs_le.mpr ⟨by linarith [(hoff_k r' hrk).1], (hoff_k r' hrk).2⟩
          have habs_l : |e' l r'| ≤ (c ⟨(r : ℕ) + 1, by omega⟩ r' : ℝ) * ε := by
            rw [← hcl]
            exact abs_le.mpr ⟨by linarith [(hoff_l r' hrk).1], (hoff_l r' hrk).2⟩
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc |e' k r'| * |e' l r'|
              ≤ ((c ⟨(r : ℕ) + 1, by omega⟩ r' : ℝ) * ε) *
                  ((c ⟨(r : ℕ) + 1, by omega⟩ r' : ℝ) * ε) :=
                mul_le_mul habs_k habs_l (abs_nonneg _) (le_trans (abs_nonneg _) habs_k)
            _ = (c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2 * ε ^ 2 := by
                simp [r']; ring
      _ = 2 * S_k * ε ^ 2 := by simp [S_k, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  obtain ⟨hprev_low, hprev_high⟩ := abs_le.mp hprev_abs
  obtain ⟨hk_low, hk_high⟩ := hel1 k
  obtain ⟨hl_low, hl_high⟩ := hel1 l
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_minus : (Real.sqrt 2 - ε) ^ 2 = 2 - 2 * Real.sqrt 2 * ε + ε ^ 2 := by nlinarith
  have hsq_plus : (Real.sqrt 2 + ε) ^ 2 = 2 + 2 * Real.sqrt 2 * ε + ε ^ 2 := by nlinarith
  let N : ℝ := 4 + 2 * Real.sqrt 2 + ε + 2 * S_k * ε
  have hS_nonneg : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN_pos : 0 < N := by positivity
  have hprod_upper : 2 * e' k k * e' l k ≤ N * ε := by
    have hid :
        (1 + ε) ^ 2 - (-(2 * S_k * ε ^ 2)) + (1 + ε) ^ 2 - (2 - 2 * Real.sqrt 2 * ε + ε ^ 2) =
          N * ε := by
      simp only [N]; ring
    linarith
  have hprod_lower : -(N * ε) ≤ 2 * e' k k * e' l k := by
    have hid :
        ((1 - ε) ^ 2 - 2 * S_k * ε ^ 2 + (1 - ε) ^ 2 - (2 + 2 * Real.sqrt 2 * ε + ε ^ 2)) -
          (-(N * ε)) = 2 * ε ^ 2 := by
      simp only [N]; ring
    nlinarith [sq_nonneg ε]
  have hsubdiag : N / (2 * (1 - (c k k : ℝ) * ε)) ≤ (c l k : ℝ) := by
    have hcol : c ⟨(k' : ℕ) + 1, by omega⟩ k = c l k :=
      hc.col_eq (by simp [k', Fin.lt_def]) hkl
    simpa [N, S_k, hk'_eq, hcol] using hc.subdiag_bound k'
  have h2den_pos : 0 < 2 * (1 - (c k k : ℝ) * ε) := by positivity
  have h2ekk_pos : 0 < 2 * e' k k := by positivity
  have hquot_le : (N * ε) / (2 * e' k k) ≤ (c l k : ℝ) * ε := by
    calc (N * ε) / (2 * e' k k)
        ≤ (N * ε) / (2 * (1 - (c k k : ℝ) * ε)) :=
          div_le_div_of_nonneg_left (by positivity) h2den_pos (by linarith)
      _ = (N / (2 * (1 - (c k k : ℝ) * ε))) * ε := (div_mul_eq_mul_div N _ ε).symm
      _ ≤ (c l k : ℝ) * ε := mul_le_mul_of_nonneg_right hsubdiag hε_pos.le
  refine ⟨?_, ?_⟩
  · have hlow_div : -(N * ε) / (2 * e' k k) ≤ e' l k := by rw [div_le_iff₀ h2ekk_pos]; linarith
    rw [neg_div] at hlow_div
    linarith
  · have hhigh_div : e' l k ≤ (N * ε) / (2 * e' k k) := by rw [le_div_iff₀ h2ekk_pos]; linarith
    exact hhigh_div.trans hquot_le

/-- Core inductive coordinate estimate of Theorem 3.1 (main.tex:783; eq. (3.2), main.tex:807):
for any `IsJungCoeffSystem ε c` with `0 < ε < jungEpsUpperBound hn c`,
the upper-triangularized basis-image coordinates `e' i j` satisfy
`-(c i j) * ε ≤ e' i j ≤ (c i j) * ε` for `j < i` and `1 - (c i i) * ε ≤ e' i i ≤ 1 + ε`. -/
theorem IsJungCoeffSystem.triangular_coord_bounds {n : ℕ} (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D)
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    (hf : ∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
      |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn c) :
    (∀ i j : Fin n, j < i → -(c i j : ℝ) * ε ≤ e' i j ∧ e' i j ≤ (c i j : ℝ) * ε) ∧
      (∀ i : Fin n, 1 - (c i i : ℝ) * ε ≤ e' i i ∧ e' i i ≤ 1 + ε) := by
  obtain ⟨_, hε_diag, hε_12⟩ := lt_jungEpsUpperBound_iff.mp hε_lt
  have hε_le1 : ε ≤ 1 := by linarith
  have hel1 := triangular_norm_sq_bounds hD hε_le1 hf0 hf hP he'
  have helk : ∀ k l : Fin n, k < l →
      (Real.sqrt 2 - ε) ^ 2 ≤
          (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
            (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
            (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ∧
        (∑ i ∈ Finset.Iic k, (e' k i) ^ 2) -
            (∑ i ∈ Finset.Iic k, 2 * e' k i * e' l i) +
            (∑ i ∈ Finset.Iic l, (e' l i) ^ 2) ≤
          (Real.sqrt 2 + ε) ^ 2 :=
    fun k l hkl ↦ triangular_sub_norm_sq_bounds hD (hε_le1.trans one_le_sqrt_two) hf hP he' hkl
  have hcol : ∀ m : ℕ, (hm : m < n) →
      (1 - (c ⟨m, hm⟩ ⟨m, hm⟩ : ℝ) * ε ≤ e' ⟨m, hm⟩ ⟨m, hm⟩ ∧
        e' ⟨m, hm⟩ ⟨m, hm⟩ ≤ 1 + ε) ∧
      (∀ l : Fin n, ⟨m, hm⟩ < l →
        -(c l ⟨m, hm⟩ : ℝ) * ε ≤ e' l ⟨m, hm⟩ ∧ e' l ⟨m, hm⟩ ≤ (c l ⟨m, hm⟩ : ℝ) * ε) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let k : Fin n := ⟨m, hm⟩
      have hdiag_k : 1 - (c k k : ℝ) * ε ≤ e' k k ∧ e' k k ≤ 1 + ε :=
        diag_step_of_col_bounds hdiag_nonneg hel1 hc hε_pos hε_diag hε_12 k
          fun r hrk ↦ (ih (r : ℕ) hrk r.isLt).2 k hrk
      refine ⟨hdiag_k, fun l hkl ↦ ?_⟩
      exact offdiag_step_of_col_bounds hel1 helk hc hε_pos hkl hdiag_k.1
        (fun r hrk ↦ (ih (r : ℕ) hrk r.isLt).2 k hrk)
        (fun r hrk ↦ (ih (r : ℕ) hrk r.isLt).2 l (hrk.trans hkl))
  exact ⟨fun i j hji ↦ (hcol (j : ℕ) j.isLt).2 i hji, fun i ↦ (hcol (i : ℕ) i.isLt).1⟩

/-! ### 4. Remark 3.1: necessity/sufficiency, subdiagonal `≤ 9` bound, and quadratic root -/

/-- **Remark 3.1 (i)** (main.tex:1471): for fixed `P ∈ Matrix.orthogonalGroup (Fin n) ℝ`,
nonnegative-diagonal triangular coordinates `e'`, and an admissible `IsJungCoeffSystem ε c` with
`0 < ε < jungEpsUpperBound hn c`, the `ε`-isometry condition on `standardFrame n` implies the
linear coordinate bounds (while exact equivalence on `standardFrame n` holds with the squared-norm
inequalities of `abs_norm_sub_le_on_standardFrame_iff`). -/
theorem remark_3_1_i_sufficient_and_necessary {n : ℕ} (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : standardFrame n ⊆ D)
    {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD (zero_mem_standardFrame n)⟩ = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn c) :
    (∀ x (hx : x ∈ standardFrame n) y (hy : y ∈ standardFrame n),
        |‖f ⟨x, hD hx⟩ - f ⟨y, hD hy⟩‖ - ‖x - y‖| ≤ ε) →
      (∀ i j : Fin n, j < i → -(c i j : ℝ) * ε ≤ e' i j ∧ e' i j ≤ (c i j : ℝ) * ε) ∧
        (∀ i : Fin n, 1 - (c i i : ℝ) * ε ≤ e' i i ∧ e' i i ≤ 1 + ε) :=
  fun hf ↦ hc.triangular_coord_bounds hn hD hf0 hf hP he' hdiag_nonneg hε_pos hε_lt

/-- **Remark 3.1 (ii)** (main.tex:1471): for any positive lower-triangular integer matrix `c` on
`Fin n` (`n ≥ 2`) and any `ε` with `0 < ε < jungEpsUpperBound hn c`, the left-hand side of the
subdiagonal recurrence inequality at index `k : Fin (n - 1)` is positive and strictly less than
`9`. -/
theorem subdiag_rhs_lt_nine {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc_pos : ∀ i j : Fin n, j ≤ i → 0 < c i j) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < jungEpsUpperBound hn c) (k : Fin (n - 1)) :
    0 < 1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε ∧
      (4 + 2 * Real.sqrt 2 + ε +
          2 * (∑ r : Fin k,
            ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
        (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) < 9 := by
  obtain ⟨hε_sig, hε_diag, hε_12⟩ := lt_jungEpsUpperBound_iff.mp hε_lt
  let k₀ : Fin n := ⟨(k : ℕ), by omega⟩
  have hckk_pos : (0 : ℝ) < 2 * (c k₀ k₀ : ℝ) := by
    have hp : (0 : ℝ) < c k₀ k₀ := Nat.cast_pos.mpr (hc_pos k₀ k₀ le_rfl)
    positivity
  have hckk_eps : (c k₀ k₀ : ℝ) * ε < 1 / 2 := by
    have hmul := (lt_div_iff₀' hckk_pos).mp (hε_diag k₀)
    linarith
  have hden_pos : 0 < 1 - (c k₀ k₀ : ℝ) * ε := by linarith
  have hsum_le_sig :
      (∑ r : Fin k, (c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩) ^ 2) ≤ jungSigma c := by
    rw [jungSigma_def]
    let emb : Fin k ↪ Fin (n - 1) :=
      ⟨fun r ↦ ⟨(r : ℕ), by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have heq :
        (∑ r : Fin k, (c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩) ^ 2) =
          ∑ x ∈ Finset.univ.map emb, (c ⟨(x : ℕ) + 1, by omega⟩ ⟨(x : ℕ), by omega⟩) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [heq]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsig_pos : (0 : ℝ) < jungSigma c := Nat.cast_pos.mpr (jungSigma_pos hn hc_pos)
  have hsig_eps_lt_one : (jungSigma c : ℝ) * ε < 1 := (lt_div_iff₀' hsig_pos).mp hε_sig
  have hpart_eps_lt_one :
      (∑ r : Fin k, ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε < 1 := by
    have hcast :
        (∑ r : Fin k, ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) ≤
          (jungSigma c : ℝ) := by
      exact_mod_cast hsum_le_sig
    nlinarith
  have hsqrt2 := sqrt_two_lt_twenty_nine_div_twenty
  refine ⟨hden_pos, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Remark 3.1 (ii)** (main.tex:1471): under `0 < ε < jungEpsUpperBound hn c` and
lower-triangular positivity of `c`, the smallest positive integer `m` satisfying the subdiagonal
recurrence inequality at step `k : Fin (n - 1)` exists and satisfies `0 < m ≤ 9`. -/
theorem exists_least_subdiag_coeff_le_nine {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc_pos : ∀ i j : Fin n, j ≤ i → 0 < c i j) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < jungEpsUpperBound hn c) (k : Fin (n - 1)) :
    ∃ m : ℕ,
      0 < m ∧ m ≤ 9 ∧
      (4 + 2 * Real.sqrt 2 + ε +
          2 * (∑ r : Fin k,
            ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
        (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤ (m : ℝ) ∧
      ∀ m' : ℕ, 0 < m' →
        (4 + 2 * Real.sqrt 2 + ε +
            2 * (∑ r : Fin k,
              ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
          (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε)) ≤ (m' : ℝ) →
        m ≤ m' := by
  classical
  let B : ℝ :=
    (4 + 2 * Real.sqrt 2 + ε +
        2 * (∑ r : Fin k,
          ((c ⟨(r : ℕ) + 1, by omega⟩ ⟨(r : ℕ), by omega⟩ : ℝ) ^ 2)) * ε) /
      (2 * (1 - (c ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) * ε))
  have hB9 : B < (9 : ℝ) := by simpa [B] using (subdiag_rhs_lt_nine hn hc_pos hε_pos hε_lt k).2
  have hex : ∃ m : ℕ, 0 < m ∧ B ≤ (m : ℝ) := ⟨9, by decide, hB9.le⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨by decide, hB9.le⟩,
    (Nat.find_spec hex).2, fun m' hm' hBm' ↦ Nat.find_min' hex ⟨hm', hBm'⟩⟩

/-- **Remark 3.1 (iii)** (main.tex:1471): for every positive integer `c` and natural number `S`,
the quadratic recurrence bound `S ≤ (3 * c - 1) * (c - 1)` holds if and only if
`(2 + √(1 + 3 * S)) / 3 ≤ c`. -/
theorem le_diag_quadratic_iff_sqrt_le {c : ℕ} (hc : 0 < c) (S : ℕ) :
    S ≤ (3 * c - 1) * (c - 1) ↔ (2 + Real.sqrt (1 + 3 * (S : ℝ))) / 3 ≤ (c : ℝ) := by
  have hc1 : 1 ≤ c := hc
  have h3c1 : 1 ≤ 3 * c := by omega
  have hcast :
      (((3 * c - 1) * (c - 1) : ℕ) : ℝ) = (3 * (c : ℝ) - 1) * ((c : ℝ) - 1) := by
    push_cast [h3c1, hc1]; rfl
  have hcast_iff : S ≤ (3 * c - 1) * (c - 1) ↔ (S : ℝ) ≤ (3 * (c : ℝ) - 1) * ((c : ℝ) - 1) := by
    rw [← hcast]; exact (Nat.cast_le (α := ℝ)).symm
  rw [hcast_iff]
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have h3c_sub_two : 0 ≤ 3 * (c : ℝ) - 2 := by linarith
  have hid : 1 + 3 * ((3 * (c : ℝ) - 1) * ((c : ℝ) - 1)) = (3 * (c : ℝ) - 2) ^ 2 := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsqrt := (Real.sqrt_le_left h3c_sub_two).mpr (by linarith : 1 + 3 * (S : ℝ) ≤ _)
    linarith
  · have hsq := (Real.sqrt_le_left h3c_sub_two).mp (by linarith : Real.sqrt (1 + 3 * (S : ℝ)) ≤ _)
    linarith

/-- **Remark 3.1 (iii)** (main.tex:1471): every diagonal coefficient `c j j` of an
`IsJungCoeffSystem ε c` satisfies `(2 + √(1 + 3 * ∑_{k < j} c_{k+1, k}^2)) / 3 ≤ c j j`. -/
theorem IsJungCoeffSystem.sqrt_bound_le_diag {n : ℕ} {ε : ℝ} {c : Fin n → Fin n → ℕ}
    (hc : IsJungCoeffSystem ε c) (j : Fin n) :
    (2 + Real.sqrt
        (1 + 3 * ∑ k : Fin j,
          ((c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) ^ 2))) / 3 ≤
      (c j j : ℝ) := by
  let S : ℕ := ∑ k : Fin j, (c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩) ^ 2
  have hS_cast :
      (S : ℝ) = ∑ k : Fin j, ((c ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ : ℝ) ^ 2) := by
    simp [S]
  rw [← hS_cast]
  refine (le_diag_quadratic_iff_sqrt_le (hc.pos le_rfl) S).mp ?_
  by_cases hj0 : (j : ℕ) = 0
  · have hS0 : S = 0 := Finset.sum_eq_zero fun k _ ↦ False.elim (by have := k.isLt; omega)
    rw [hS0]; exact Nat.zero_le _
  · exact hc.diag_bound (Nat.pos_of_ne_zero hj0)

end Papers.arxiv_2105_00179
