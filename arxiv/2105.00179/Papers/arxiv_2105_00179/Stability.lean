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
public import Papers.arxiv_2105_00179.Preliminary
public import Papers.arxiv_2105_00179.Recurrence
import Papers.arxiv_2105_00179.QRAndBenchmark

/-!
# Hyers–Ulam Stability of Isometries on Bounded Euclidean Domains

This module formalizes the Hyers–Ulam stability of isometries on bounded subsets `D` of
`EuclideanSpace ℝ (Fin n)` satisfying `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d` (`d ≥ 1`),
together with explicit dimension-four and dimension-five error-bound evaluations and a non-isometric
radial-dilation benchmark witness.

## Main declarations

* `jungStabilityConst`, `jungStabilityConst_def`, `jungStabilityConst_nonneg`,
  `jungStabilityConst_pos`: explicit Euclidean stability factor
  `√(∑_i (((2 + ∑_{j ≤ i} c_{ij}) d + 4 + ∑_{j ≤ i} c_{ij})^2))`.
* `one_le_of_standardFrame_subset_closedBall`,
  `IsJungCoeffSystem.coord_sub_le_on_bounded_domain`: deduction `1 ≤ d` from
  `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d` (`n ≥ 1`) and coordinatewise bound
  `|x_j - (P (f x))_j| ≤ ((2 + ∑_{i ≤ j} c_{ji}) d + 4 + ∑_{i ≤ j} c_{ji}) ε` in orthogonal
  triangular coordinates (eqs. (4.1)–(4.7), main.tex:1581-1692).
* `IsJungCoeffSystem.exists_orthogonal_approx_bounded`,
  `IsJungCoeffSystem.exists_isometry_approx_bounded`: orthogonal-matrix and general-isometry
  approximation bounds on bounded domains relative to any `IsJungCoeffSystem ε c`.
* `exists_orthogonal_approx_on_bounded_domain`, `exists_isometry_approx_on_bounded_domain`,
  `exists_isometry_approx_of_lt_inv_jungSigma`, `exists_isometry_approx_closedBall`,
  `exists_exact_coeff_isometry_approx_on_bounded_domain`: stability theorems
  (Theorem 4.1, main.tex:1532) for `n ≥ 3` and
  `0 < ε < jungEpsUpperBound _ (jungCoeff n) = 1 / jungSigma (jungCoeff n)` using both
  `jungCoeff n` and the exact smallest-integer recurrence `jungExactCoeff n ε`.
* `exists_hyers_ulam_stability_of_standardFrame_subset_closedBall`,
  `hasIsometryHyersUlamStabilityOn_of_standardFrame_subset_closedBall`: unconditional Hyers–Ulam
  stability (`HasIsometryHyersUlamStabilityOn`, without `f(0) = 0` or smallness of `ε`) for maps
  `D → EuclideanSpace ℝ (Fin n)` whenever `n ≥ 2` and
  `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`.
* `jungCoeff_four_values`, `jungCoeff_five_values`, `jungStabilityConst_jungCoeff_four`,
  `exists_isometry_approx_closedBall_four`, `jungStabilityConst_jungCoeff_five`,
  `exists_isometry_approx_closedBall_five`: explicit coefficient tables and closed-ball stability
  bounds in `ℝ⁴` (`√(1076 d² + 2376 d + 1316) < 33 d + 37`) and `ℝ⁵`
  (`√(1976 d² + 4296 d + 2340) < 45 d + 49`) (Examples 5.1–5.4, main.tex:1752-1906).
* `radial_dilation_closedBall_stability_witness`: concrete non-isometric `ε`-isometry witness
  instantiating all hypotheses of `exists_isometry_approx_on_bounded_domain` simultaneously for
  every `n ≥ 3` and `d ≥ 1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_00179

/-! ### 1. Explicit Hyers–Ulam stability factor -/

/-- Explicit Euclidean stability factor
`√(∑_{i : Fin n} (((2 + ∑_{j ≤ i} c_{ij}) * d + 4 + ∑_{j ≤ i} c_{ij})^2))` associated with an
`n × n` natural-number coefficient matrix `c` and radius bound `d` (Theorem 4.1, main.tex:1532). -/
noncomputable def jungStabilityConst {n : ℕ} (c : Fin n → Fin n → ℕ) (d : ℝ) : ℝ :=
  Real.sqrt
    (∑ i : Fin n,
      (((2 + ∑ j ∈ Finset.Iic i, (c i j : ℝ)) * d + 4 +
          ∑ j ∈ Finset.Iic i, (c i j : ℝ)) ^ 2))

/-- Definitional unfolding of `jungStabilityConst`. -/
theorem jungStabilityConst_def {n : ℕ} (c : Fin n → Fin n → ℕ) (d : ℝ) :
    jungStabilityConst c d =
      Real.sqrt
        (∑ i : Fin n,
          (((2 + ∑ j ∈ Finset.Iic i, (c i j : ℝ)) * d + 4 +
              ∑ j ∈ Finset.Iic i, (c i j : ℝ)) ^ 2)) := by
  rw [jungStabilityConst]

/-- `jungStabilityConst c d` is always nonnegative. -/
theorem jungStabilityConst_nonneg {n : ℕ} (c : Fin n → Fin n → ℕ) (d : ℝ) :
    0 ≤ jungStabilityConst c d := by
  rw [jungStabilityConst_def]
  exact Real.sqrt_nonneg _

/-- When `n ≥ 1` and `d ≥ 0`, `jungStabilityConst c d` is strictly positive. -/
theorem jungStabilityConst_pos {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Fin n → ℕ) {d : ℝ}
    (hd : 0 ≤ d) : 0 < jungStabilityConst c d := by
  rw [jungStabilityConst_def]
  refine Real.sqrt_pos.mpr ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have hrow_nonneg : 0 ≤ ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hterm_pos :
      0 < (((2 + ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ)) * d + 4 +
          ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ)) ^ 2) := by
    have hbase :
        0 < (2 + ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ)) * d + 4 +
          ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ) := by
      nlinarith
    exact sq_pos_of_pos hbase
  have hle :
      (((2 + ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ)) * d + 4 +
          ∑ j ∈ Finset.Iic i₀, (c i₀ j : ℝ)) ^ 2) ≤
        ∑ i : Fin n,
          (((2 + ∑ j ∈ Finset.Iic i, (c i j : ℝ)) * d + 4 +
              ∑ j ∈ Finset.Iic i, (c i j : ℝ)) ^ 2) :=
    Finset.single_le_sum
      (f := fun i : Fin n ↦
        (((2 + ∑ j ∈ Finset.Iic i, (c i j : ℝ)) * d + 4 +
            ∑ j ∈ Finset.Iic i, (c i j : ℝ)) ^ 2))
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm_pos hle

/-! ### 2. Coordinatewise and norm stability estimates on bounded Euclidean domains -/

/-- Any closed ball around `0` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) containing a set `D` that
includes `standardFrame n` has radius `d ≥ 1`. -/
theorem one_le_of_standardFrame_subset_closedBall {n : ℕ} (hn : 1 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) : 1 ≤ d := by
  have hmem := hD_ball (hD_frame (single_mem_standardFrame ⟨0, hn⟩))
  simpa [Metric.mem_closedBall] using hmem

private lemma abs_coord_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v.ofLp i| ≤ ‖v‖ := by
  have hsq : |v.ofLp i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    have hterm : (v.ofLp i) ^ 2 = ‖v.ofLp i‖ ^ 2 := by simp [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.single_le_sum (f := fun k : Fin n ↦ ‖v.ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_sq_sub_le_of_abs_norm_sub_le {a b ε B : ℝ} (hdist : |a - b| ≤ ε)
    (hsum_nonneg : 0 ≤ a + b) (hsum_le : a + b ≤ B) :
    |a ^ 2 - b ^ 2| ≤ B * ε := by
  have hfac : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
  exact mul_le_mul hsum_le hdist (abs_nonneg _) (hsum_nonneg.trans hsum_le)

private lemma inner_triangular_basis_eq {n : ℕ} (y v : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (row : Fin n → ℝ) (hv : ∀ i : Fin n, v.ofLp i = if i ≤ j then row i else 0) :
    inner ℝ y v = row j * y.ofLp j + ∑ i ∈ Finset.Iio j, row i * y.ofLp i := by
  rw [PiLp.inner_apply]
  have hcongr :
      (∑ i : Fin n, v.ofLp i * y.ofLp i) =
        ∑ i : Fin n, if i ≤ j then row i * y.ofLp i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i]
    split_ifs <;> ring
  change (∑ i : Fin n, v.ofLp i * y.ofLp i) = _
  rw [hcongr, ← Finset.sum_filter]
  have hset : Finset.univ.filter (· ≤ j) = insert j (Finset.Iio j) := by
    ext i
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hset, Finset.sum_insert Finset.notMem_Iio_self]

private lemma inner_single_one_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    inner ℝ x (EuclideanSpace.single j (1 : ℝ)) = x.ofLp j := by
  rw [PiLp.inner_apply]
  change (∑ i : Fin n, (EuclideanSpace.single j (1 : ℝ)).ofLp i * x.ofLp i) = x.ofLp j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Coordinatewise approximation bound in orthogonal triangular coordinates
(eqs. (4.1)–(4.7), main.tex:1581-1692): for `n ≥ 2`,
`standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`, `0 < ε < jungEpsUpperBound hn c`, an admissible
`IsJungCoeffSystem ε c`, and a `Metric.IsRoughIsometricEmbedding ε` map
`f : D → EuclideanSpace ℝ (Fin n)` fixing `0` whose basis images satisfy
`(P (f e_i))_j = if j ≤ i then e' i j else 0` with `e' i i ≥ 0`, every `x : D` and coordinate
`j : Fin n` satisfy
`|x_j - (P (f x))_j| ≤ ((2 + ∑_{i ≤ j} c_{ji}) d + 4 + ∑_{i ≤ j} c_{ji}) ε`. -/
theorem IsJungCoeffSystem.coord_sub_le_on_bounded_domain {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {e' : Fin n → Fin n → ℝ}
    (he' : ∀ i j : Fin n,
      (Matrix.toEuclideanLin P
        (f ⟨EuclideanSpace.single i 1, hD_frame (single_mem_standardFrame i)⟩)).ofLp j =
        if j ≤ i then e' i j else 0)
    (hdiag_nonneg : ∀ i : Fin n, 0 ≤ e' i i)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn c)
    (x : D) (j : Fin n) :
    |x.1.ofLp j - (Matrix.toEuclideanLin P (f x)).ofLp j| ≤
      ((2 + ∑ i ∈ Finset.Iic j, (c j i : ℝ)) * d + 4 +
        ∑ i ∈ Finset.Iic j, (c j i : ℝ)) * ε := by
  have hε_12 : ε < 1 / 12 := (lt_jungEpsUpperBound_iff.mp hε_lt).2.2
  have hε_lt_one : ε < 1 := by linarith
  have hframe := isRoughIsometricEmbedding_abs_norm_sub_le_on_standardFrame hD_frame hf
  have hel1 := triangular_norm_sq_bounds hD_frame hε_lt_one.le hf0 hframe hP he'
  obtain ⟨hoff, hdiag⟩ :=
    hc.triangular_coord_bounds hn hD_frame hf0 hframe hP he' hdiag_nonneg hε_pos hε_lt
  let g : D → EuclideanSpace ℝ (Fin n) := fun z ↦ Matrix.toEuclideanLin P (f z)
  have hg : Metric.IsRoughIsometricEmbedding ε g :=
    isRoughIsometricEmbedding_comp_isometry_left hf
      (isometry_toEuclideanLin_of_mem_orthogonalGroup hP)
  let z₀ : D := ⟨0, hD_frame (zero_mem_standardFrame n)⟩
  have hg0 : g z₀ = 0 := by simp [g, z₀, hf0]
  let ej : D := ⟨EuclideanSpace.single j 1, hD_frame (single_mem_standardFrame j)⟩
  have hx_norm : ‖x.1‖ ≤ d := by
    simpa [Metric.mem_closedBall] using hD_ball x.2
  have h5an : |‖g x‖ - ‖x.1‖| ≤ ε := by
    have h := (isRoughIsometricEmbedding_subtype_iff.mp hg).2 x z₀
    simpa [z₀, hg0] using h
  have hgx_norm : ‖g x‖ ≤ d + ε := by
    have habs := (abs_le.mp h5an).2
    linarith
  have h6an : |‖g x‖ ^ 2 - ‖x.1‖ ^ 2| ≤ (2 * d + 1) * ε :=
    norm_sq_sub_le_of_abs_norm_sub_le h5an (by positivity) (by linarith)
  have hej_norm : ‖ej.1‖ = 1 := by simp [ej]
  have hxej_norm : ‖x.1 - ej.1‖ ≤ d + 1 :=
    (norm_sub_le x.1 ej.1).trans (by linarith)
  have h5dn : |‖g x - g ej‖ - ‖x.1 - ej.1‖| ≤ ε :=
    (isRoughIsometricEmbedding_subtype_iff.mp hg).2 x ej
  have hgxej_norm : ‖g x - g ej‖ ≤ d + 1 + ε := by
    have habs := (abs_le.mp h5dn).2
    linarith
  have h6bn : |‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2| ≤ (2 * d + 3) * ε :=
    norm_sq_sub_le_of_abs_norm_sub_le h5dn (by positivity) (by linarith)
  have hgej_sq : ‖g ej‖ ^ 2 = ∑ i ∈ Finset.Iic j, (e' j i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcongr :
        (∑ i : Fin n, ‖(g ej).ofLp i‖ ^ 2) =
          ∑ i : Fin n, if i ≤ j then (e' j i) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he' j i]
      split_ifs <;> simp
    rw [hcongr, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  have h1_sub_gej : |1 - ‖g ej‖ ^ 2| ≤ 3 * ε := by
    obtain ⟨hl, hu⟩ := hel1 j
    rw [← hgej_sq] at hl hu
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hcoord_le : ∀ i : Fin n, |(g x).ofLp i| ≤ d + 1 := fun i ↦
    (abs_coord_le_norm (g x) i).trans (by linarith)
  have htail_abs :
      |∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i| ≤
        2 * (d + 1) * (∑ i ∈ Finset.Iio j, (c j i : ℝ)) * ε := by
    calc |∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i|
        ≤ ∑ i ∈ Finset.Iio j, |2 * e' j i * (g x).ofLp i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iio j, 2 * (d + 1) * (c j i : ℝ) * ε := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i < j := Finset.mem_Iio.mp hi
          have habs_e : |e' j i| ≤ (c j i : ℝ) * ε :=
            abs_le.mpr ⟨by linarith [(hoff j i hij).1], (hoff j i hij).2⟩
          have habs_y : |(g x).ofLp i| ≤ d + 1 := hcoord_le i
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hmul : |e' j i| * |(g x).ofLp i| ≤ ((c j i : ℝ) * ε) * (d + 1) :=
            mul_le_mul habs_e habs_y (abs_nonneg _) (le_trans (abs_nonneg _) habs_e)
          linarith
      _ = 2 * (d + 1) * (∑ i ∈ Finset.Iio j, (c j i : ℝ)) * ε := by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hexp_g :
      ‖g x - g ej‖ ^ 2 =
        ‖g x‖ ^ 2 -
          2 * (e' j j * (g x).ofLp j + ∑ i ∈ Finset.Iio j, e' j i * (g x).ofLp i) +
          ‖g ej‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_triangular_basis_eq (g x) (g ej) j (e' j) (he' j)]
  have hexp_x : ‖x.1 - ej.1‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * x.1.ofLp j + 1 := by
    rw [norm_sub_sq_real, inner_single_one_right x.1 j, hej_norm]
    ring
  have h21_id :
      2 * (x.1.ofLp j - e' j j * (g x).ofLp j) =
        (‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2) - (‖g x‖ ^ 2 - ‖x.1‖ ^ 2) +
          (1 - ‖g ej‖ ^ 2) + ∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i := by
    have htwo_sum :
        (∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i) =
          2 * ∑ i ∈ Finset.Iio j, e' j i * (g x).ofLp i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp_g, hexp_x, htwo_sum]
    ring
  have h21_bound :
      |x.1.ofLp j - e' j j * (g x).ofLp j| ≤
        ((2 + ∑ i ∈ Finset.Iio j, (c j i : ℝ)) * d + 7 / 2 +
          ∑ i ∈ Finset.Iio j, (c j i : ℝ)) * ε := by
    have htri :
        |2 * (x.1.ofLp j - e' j j * (g x).ofLp j)| ≤
          |‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2| + |‖g x‖ ^ 2 - ‖x.1‖ ^ 2| +
            |1 - ‖g ej‖ ^ 2| + |∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i| := by
      rw [h21_id]
      have h1 := abs_add_le
        ((‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2) - (‖g x‖ ^ 2 - ‖x.1‖ ^ 2) + (1 - ‖g ej‖ ^ 2))
        (∑ i ∈ Finset.Iio j, 2 * e' j i * (g x).ofLp i)
      have h2 := abs_add_le
        ((‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2) - (‖g x‖ ^ 2 - ‖x.1‖ ^ 2))
        (1 - ‖g ej‖ ^ 2)
      have h3 := abs_sub (‖g x - g ej‖ ^ 2 - ‖x.1 - ej.1‖ ^ 2) (‖g x‖ ^ 2 - ‖x.1‖ ^ 2)
      linarith
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have hdiag_diff_abs : |1 - e' j j| ≤ (c j j : ℝ) * ε := by
    obtain ⟨hl, hu⟩ := hdiag j
    have hcjj_one : (1 : ℝ) ≤ (c j j : ℝ) := by exact_mod_cast hc.pos le_rfl
    refine abs_le.mpr ⟨?_, by linarith⟩
    nlinarith
  have hdiag_term : |(1 - e' j j) * (g x).ofLp j| ≤ (c j j : ℝ) * (d + 1) * ε := by
    rw [abs_mul]
    have hmul := mul_le_mul hdiag_diff_abs (hcoord_le j) (abs_nonneg _)
      (le_trans (abs_nonneg _) hdiag_diff_abs)
    linarith
  have hsum_Iic :
      ∑ i ∈ Finset.Iic j, (c j i : ℝ) =
        (c j j : ℝ) + ∑ i ∈ Finset.Iio j, (c j i : ℝ) := by
    have hset : Finset.Iic j = insert j (Finset.Iio j) := by
      ext i
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hset, Finset.sum_insert Finset.notMem_Iio_self]
  have hsplit_x :
      x.1.ofLp j - (g x).ofLp j =
        (x.1.ofLp j - e' j j * (g x).ofLp j) - (1 - e' j j) * (g x).ofLp j := by
    ring
  have hfinal_tri :
      |x.1.ofLp j - (g x).ofLp j| ≤
        |x.1.ofLp j - e' j j * (g x).ofLp j| + |(1 - e' j j) * (g x).ofLp j| := by
    rw [hsplit_x]
    exact abs_sub _ _
  rw [hsum_Iic]
  linarith

/-- **Orthogonal approximation on bounded domains (general `IsJungCoeffSystem` form)**: for
`n ≥ 2`, `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`, `0 < ε < jungEpsUpperBound hn c`, an
admissible `IsJungCoeffSystem ε c`, and a `Metric.IsRoughIsometricEmbedding ε`
`f : D → EuclideanSpace ℝ (Fin n)` fixing `0`, there exists an orthogonal matrix
`Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` such that
`‖f x - Matrix.toEuclideanLin Q x.1‖ ≤ jungStabilityConst c d * ε` for all `x : D`. -/
theorem IsJungCoeffSystem.exists_orthogonal_approx_bounded {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn c) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ x : D, ‖f x - Matrix.toEuclideanLin Q x.1‖ ≤ jungStabilityConst c d * ε := by
  obtain ⟨P, hP, e', he', hdiag_nonneg⟩ :=
    exists_orthogonal_basis_images_triangular (fun i ↦ hD_frame (single_mem_standardFrame i)) f
  refine ⟨Pᵀ, transpose_mem_orthogonalGroup hP, fun x ↦ ?_⟩
  have hrot :
      ‖f x - Matrix.toEuclideanLin Pᵀ x.1‖ = ‖Matrix.toEuclideanLin P (f x) - x.1‖ := by
    rw [← norm_toEuclideanLin_of_mem_orthogonalGroup hP, map_sub,
      toEuclideanLin_apply_transpose_self hP]
  rw [hrot]
  have hsq : ‖Matrix.toEuclideanLin P (f x) - x.1‖ ^ 2 ≤ (jungStabilityConst c d * ε) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, jungStabilityConst_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcoord := hc.coord_sub_le_on_bounded_domain hn hD_frame hD_ball hf0 hf hP he'
      hdiag_nonneg hε_pos hε_lt x j
    have habs_eq : ‖(Matrix.toEuclideanLin P (f x) - x.1).ofLp j‖ =
        |x.1.ofLp j - (Matrix.toEuclideanLin P (f x)).ofLp j| := by
      change |(Matrix.toEuclideanLin P (f x)).ofLp j - x.1.ofLp j| = _
      exact abs_sub_comm _ _
    rw [habs_eq, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  have hrhs_nonneg : 0 ≤ jungStabilityConst c d * ε :=
    mul_nonneg (jungStabilityConst_nonneg c d) hε_pos.le
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq

/-- **Hyers–Ulam stability on bounded domains (general `IsJungCoeffSystem` form)**: under the
hypotheses of `IsJungCoeffSystem.exists_orthogonal_approx_bounded`, there exists an isometry
`U : D → EuclideanSpace ℝ (Fin n)` satisfying `‖f x - U x‖ ≤ jungStabilityConst c d * ε` for all
`x : D`. -/
theorem IsJungCoeffSystem.exists_isometry_approx_bounded {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    {c : Fin n → Fin n → ℕ} (hc : IsJungCoeffSystem ε c)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound hn c) :
    ∃ U : D → EuclideanSpace ℝ (Fin n),
      Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ jungStabilityConst c d * ε := by
  obtain ⟨Q, hQ, hbound⟩ :=
    hc.exists_orthogonal_approx_bounded hn hD_frame hD_ball hf0 hf hε_pos hε_lt
  refine ⟨fun x ↦ Matrix.toEuclideanLin Q x.1, ?_, hbound⟩
  exact (isometry_toEuclideanLin_of_mem_orthogonalGroup hQ).comp isometry_subtype_coe

/-- **Orthogonal approximation on bounded domains (`jungCoeff` form, Theorem 4.1, main.tex:1532)**:
for `n ≥ 3`, `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`,
`0 < ε < jungEpsUpperBound _ (jungCoeff n)`, and any `Metric.IsRoughIsometricEmbedding ε`
`f : D → EuclideanSpace ℝ (Fin n)` fixing `0`, there exists an orthogonal matrix `Q` such that
`‖f x - Matrix.toEuclideanLin Q x.1‖ ≤ jungStabilityConst (jungCoeff n) d * ε` for all `x : D`. -/
theorem exists_orthogonal_approx_on_bounded_domain {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n)) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ x : D, ‖f x - Matrix.toEuclideanLin Q x.1‖ ≤ jungStabilityConst (jungCoeff n) d * ε :=
  (isJungCoeffSystem_jungCoeff (by omega) hε_pos hε_lt).exists_orthogonal_approx_bounded
    (by omega) hD_frame hD_ball hf0 hf hε_pos hε_lt

/-- **Hyers–Ulam stability of isometries on bounded Euclidean domains** (Theorem 4.1,
main.tex:1532): for `n ≥ 3`, `standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`,
`0 < ε < jungEpsUpperBound _ (jungCoeff n)`, and any `Metric.IsRoughIsometricEmbedding ε`
`f : D → EuclideanSpace ℝ (Fin n)` fixing `0`, there exists an isometry
`U : D → EuclideanSpace ℝ (Fin n)` satisfying
`‖f x - U x‖ ≤ jungStabilityConst (jungCoeff n) d * ε` for all `x : D`. -/
theorem exists_isometry_approx_on_bounded_domain {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    (hε_pos : 0 < ε) (hε_lt : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n)) :
    ∃ U : D → EuclideanSpace ℝ (Fin n),
      Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ jungStabilityConst (jungCoeff n) d * ε :=
  (isJungCoeffSystem_jungCoeff (by omega) hε_pos hε_lt).exists_isometry_approx_bounded
    (by omega) hD_frame hD_ball hf0 hf hε_pos hε_lt

/-- Simplified-threshold specialization of `exists_isometry_approx_on_bounded_domain` under
`0 < ε < 1 / jungSigma (jungCoeff n)` for `n ≥ 3` (Theorem 4.1, main.tex:1532). -/
theorem exists_isometry_approx_of_lt_inv_jungSigma {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    ∃ U : D → EuclideanSpace ℝ (Fin n),
      Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ jungStabilityConst (jungCoeff n) d * ε := by
  refine exists_isometry_approx_on_bounded_domain hn hD_frame hD_ball hf0 hf hε_pos ?_
  rwa [jungEpsUpperBound_jungCoeff_eq hn]

/-- Specialization of `exists_isometry_approx_on_bounded_domain` to the closed ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` of radius `d ≥ 1` (`n ≥ 3`). -/
theorem exists_isometry_approx_closedBall {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ))
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, (standardFrame_subset_closedBall hd) (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n),
      Isometry U ∧
      ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d,
        ‖f x - U x‖ ≤ jungStabilityConst (jungCoeff n) d * ε :=
  exists_isometry_approx_of_lt_inv_jungSigma hn (standardFrame_subset_closedBall hd)
    Set.Subset.rfl hf0 hf hε_pos hε_lt

/-- Exact-recurrence instantiation of Theorem 4.1 (main.tex:1532): for `3 ≤ n` and
`0 < ε < 1 / jungSigma (jungCoeff n)`, every `Metric.IsRoughIsometricEmbedding ε` `f` fixing `0`
on `D` (`standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`) is within
`jungStabilityConst (jungExactCoeff n ε) d * ε` of an isometry `U : D → EuclideanSpace ℝ (Fin n)`
for the exact smallest-integer recurrence `jungExactCoeff n ε`. -/
theorem exists_exact_coeff_isometry_approx_on_bounded_domain {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) {ε : ℝ} {f : D → EuclideanSpace ℝ (Fin n)}
    (hf0 : f ⟨0, hD_frame (zero_mem_standardFrame n)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / (jungSigma (jungCoeff n) : ℝ)) :
    ∃ U : D → EuclideanSpace ℝ (Fin n),
      Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ jungStabilityConst (jungExactCoeff n ε) d * ε := by
  have hε_bound : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungExactCoeff n ε) := by
    have hcanon : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) := by
      rwa [jungEpsUpperBound_jungCoeff_eq hn]
    exact hcanon.trans_le (jungEpsUpperBound_jungCoeff_le_jungExactCoeff hn hε_pos hε_lt)
  exact (isJungCoeffSystem_jungExactCoeff hn hε_pos hε_lt).exists_isometry_approx_bounded
    (by omega) hD_frame hD_ball hf0 hf hε_pos hε_bound

/-- **Unconditional Hyers–Ulam stability on bounded Euclidean domains containing the standard
frame**: for every `n ≥ 2` and `D ⊆ EuclideanSpace ℝ (Fin n)` with
`standardFrame n ⊆ D ⊆ Metric.closedBall 0 d`, there exists `K > 0` such that for every `ε : ℝ`
and every `Metric.IsRoughIsometricEmbedding ε` `f : D → EuclideanSpace ℝ (Fin n)` (without
requiring `f(0) = 0` or smallness of `ε`), there exists an isometry
`U : D → EuclideanSpace ℝ (Fin n)` with `‖f x - U x‖ ≤ K * ε` for all `x : D`. -/
theorem exists_hyers_ulam_stability_of_standardFrame_subset_closedBall {n : ℕ} (hn : 2 ≤ n)
    {d : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) :
    ∃ K > 0, ∀ (ε : ℝ) (f : D → EuclideanSpace ℝ (Fin n)),
      Metric.IsRoughIsometricEmbedding ε f →
      ∃ U : D → EuclideanSpace ℝ (Fin n), Isometry U ∧ ∀ x : D, ‖f x - U x‖ ≤ K * ε := by
  have hd : 1 ≤ d := one_le_of_standardFrame_subset_closedBall (by omega) hD_frame hD_ball
  let ε₀ : ℝ := jungEpsUpperBound hn (jungCoeff n)
  have hε₀_pos : 0 < ε₀ := jungEpsUpperBound_pos hn fun _ _ hji ↦ jungCoeff_pos hji
  let K₁ : ℝ := jungStabilityConst (jungCoeff n) d
  have hK₁_pos : 0 < K₁ := jungStabilityConst_pos (by omega) (jungCoeff n) (by linarith)
  let K₂ : ℝ := 2 * d / ε₀ + 1
  have hK₂_pos : 0 < K₂ := by positivity
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁_pos, fun ε f hf ↦ ?_⟩
  rcases eq_or_lt_of_le hf.nonneg with rfl | hε_pos
  · refine ⟨f, Isometry.of_dist_eq fun x y ↦ ?_, fun x ↦ by simp⟩
    exact sub_eq_zero.mp (by simpa using (Metric.isRoughIsometricEmbedding_iff_abs.mp hf).2 x y)
  · let z₀ : D := ⟨0, hD_frame (zero_mem_standardFrame n)⟩
    by_cases hlt : ε < ε₀
    · let f₀ : D → EuclideanSpace ℝ (Fin n) := fun x ↦ f x - f z₀
      have hf₀_zero : f₀ z₀ = 0 := sub_self (f z₀)
      have hf₀_eps : Metric.IsRoughIsometricEmbedding ε f₀ := by
        rw [isRoughIsometricEmbedding_subtype_iff]
        refine ⟨hε_pos.le, fun x y ↦ ?_⟩
        have hsub : f₀ x - f₀ y = f x - f y := sub_sub_sub_cancel_right (f x) (f y) (f z₀)
        rw [hsub]
        exact (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x y
      obtain ⟨U₀, hU₀_iso, hU₀_bound⟩ :=
        (isJungCoeffSystem_jungCoeff hn hε_pos hlt).exists_isometry_approx_bounded
          hn hD_frame hD_ball hf₀_zero hf₀_eps hε_pos hlt
      refine ⟨fun x ↦ U₀ x + f z₀, ?_, fun x ↦ ?_⟩
      · refine Isometry.of_dist_eq fun x y ↦ ?_
        rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm, hU₀_iso.dist_eq]
      · have hdiff : f x - (U₀ x + f z₀) = f₀ x - U₀ x := by
          simp only [f₀]
          abel
        rw [hdiff]
        exact (hU₀_bound x).trans
          (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hε_pos.le)
    · have hε₀_le : ε₀ ≤ ε := le_of_not_gt hlt
      refine ⟨fun x ↦ x.1 + f z₀, ?_, fun x ↦ ?_⟩
      · refine Isometry.of_dist_eq fun x y ↦ ?_
        rw [dist_eq_norm, add_sub_add_right_eq_sub, Subtype.dist_eq, dist_eq_norm]
      · have hx_norm : ‖x.1‖ ≤ d := by
          simpa [Metric.mem_closedBall] using hD_ball x.2
        have hfx0 : ‖f x - f z₀‖ ≤ d + ε := by
          have h := (abs_le.mp ((isRoughIsometricEmbedding_subtype_iff.mp hf).2 x z₀)).2
          have hz₀ : ‖x.1 - z₀.1‖ = ‖x.1‖ := by simp [z₀]
          linarith
        have hdiff : f x - (x.1 + f z₀) = (f x - f z₀) - x.1 := by abel
        have hnorm_le : ‖f x - (x.1 + f z₀)‖ ≤ 2 * d + ε := by
          rw [hdiff]
          exact (norm_sub_le _ _).trans (by linarith)
        have h2d_le : 2 * d ≤ (2 * d / ε₀) * ε := by
          calc 2 * d = (2 * d / ε₀) * ε₀ := (div_mul_cancel₀ (2 * d) hε₀_pos.ne').symm
            _ ≤ (2 * d / ε₀) * ε := mul_le_mul_of_nonneg_left hε₀_le (by positivity)
        have hK₂_bound : 2 * d + ε ≤ K₂ * ε := by
          simp only [K₂]
          linarith
        exact hnorm_le.trans (hK₂_bound.trans
          (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hε_pos.le))

/-- Packaging of `exists_hyers_ulam_stability_of_standardFrame_subset_closedBall` as the predicate
`HasIsometryHyersUlamStabilityOn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) D`. -/
theorem hasIsometryHyersUlamStabilityOn_of_standardFrame_subset_closedBall {n : ℕ} (hn : 2 ≤ n)
    {d : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD_frame : standardFrame n ⊆ D)
    (hD_ball : D ⊆ Metric.closedBall 0 d) :
    HasIsometryHyersUlamStabilityOn (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) D := by
  obtain ⟨K, hK, hstab⟩ :=
    exists_hyers_ulam_stability_of_standardFrame_subset_closedBall hn hD_frame hD_ball
  exact hasIsometryHyersUlamStabilityOn_iff.mpr ⟨K, hK, fun ε _ f hf ↦ hstab ε f hf⟩

/-! ### 3. Explicit evaluations and stability bounds in dimensions `4` and `5` -/

/-- Explicit evaluation of all ten lower-triangular entries of `jungCoeff 4`, together with
`jungSigma (jungCoeff 4) = 90` and `jungEpsUpperBound _ (jungCoeff 4) = 1 / 90`
(Example 5.1, main.tex:1752). -/
theorem jungCoeff_four_values :
    jungCoeff 4 0 0 = 1 ∧
    jungCoeff 4 1 0 = 4 ∧ jungCoeff 4 1 1 = 3 ∧
    jungCoeff 4 2 0 = 4 ∧ jungCoeff 4 2 1 = 7 ∧ jungCoeff 4 2 2 = 6 ∧
    jungCoeff 4 3 0 = 4 ∧ jungCoeff 4 3 1 = 7 ∧ jungCoeff 4 3 2 = 5 ∧ jungCoeff 4 3 3 = 7 ∧
    jungSigma (jungCoeff 4) = 90 ∧
    jungEpsUpperBound (by decide : 2 ≤ 4) (jungCoeff 4) = 1 / 90 := by
  refine ⟨by simp, ?_, by simp, ?_, ?_, by simp, ?_, ?_, ?_, by simp,
    jungSigma_jungCoeff_four, jungEpsUpperBound_jungCoeff_four⟩
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_one
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_one
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_two

/-- Explicit evaluation of all fifteen lower-triangular entries of `jungCoeff 5`, together with
`jungSigma (jungCoeff 5) = 115` and `jungEpsUpperBound _ (jungCoeff 5) = 1 / 115`
(Example 5.2, main.tex:1828). -/
theorem jungCoeff_five_values :
    jungCoeff 5 0 0 = 1 ∧
    jungCoeff 5 1 0 = 4 ∧ jungCoeff 5 1 1 = 3 ∧
    jungCoeff 5 2 0 = 4 ∧ jungCoeff 5 2 1 = 7 ∧ jungCoeff 5 2 2 = 6 ∧
    jungCoeff 5 3 0 = 4 ∧ jungCoeff 5 3 1 = 7 ∧ jungCoeff 5 3 2 = 5 ∧ jungCoeff 5 3 3 = 7 ∧
    jungCoeff 5 4 0 = 4 ∧ jungCoeff 5 4 1 = 7 ∧ jungCoeff 5 4 2 = 5 ∧ jungCoeff 5 4 3 = 5 ∧
    jungCoeff 5 4 4 = 7 ∧
    jungSigma (jungCoeff 5) = 115 ∧
    jungEpsUpperBound (by decide : 2 ≤ 5) (jungCoeff 5) = 1 / 115 := by
  refine ⟨by simp, ?_, by simp, ?_, ?_, by simp, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, by simp,
    jungSigma_jungCoeff_five, jungEpsUpperBound_jungCoeff_five⟩
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_one
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_one
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_two
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_zero
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_one
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_two
  · rw [jungCoeff_of_lt (by decide)]; exact jungSubdiag_three

private lemma sum_Iic_jungCoeff_eq_sum_univ {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.Iic i, (jungCoeff n i j : ℝ) = ∑ j : Fin n, (jungCoeff n i j : ℝ) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hij : i < j := lt_of_not_ge fun hji ↦ hj (Finset.mem_Iic.mpr hji)
  simp [jungCoeff_of_gt hij]

/-- In dimension `n = 4`, for `d ≥ 1`, `jungStabilityConst (jungCoeff 4) d` equals
`√(1076 * d^2 + 2376 * d + 1316)` and is strictly bounded above by `33 * d + 37`
(Example 5.3, main.tex:1876). -/
theorem jungStabilityConst_jungCoeff_four {d : ℝ} (hd : 1 ≤ d) :
    jungStabilityConst (jungCoeff 4) d = Real.sqrt (1076 * d ^ 2 + 2376 * d + 1316) ∧
      Real.sqrt (1076 * d ^ 2 + 2376 * d + 1316) < 33 * d + 37 := by
  obtain ⟨hc00, hc10, hc11, hc20, hc21, hc22, hc30, hc31, hc32, hc33, _, _⟩ :=
    jungCoeff_four_values
  have h01 : jungCoeff 4 0 1 = 0 := jungCoeff_of_gt (by decide)
  have h02 : jungCoeff 4 0 2 = 0 := jungCoeff_of_gt (by decide)
  have h03 : jungCoeff 4 0 3 = 0 := jungCoeff_of_gt (by decide)
  have h12 : jungCoeff 4 1 2 = 0 := jungCoeff_of_gt (by decide)
  have h13 : jungCoeff 4 1 3 = 0 := jungCoeff_of_gt (by decide)
  have h23 : jungCoeff 4 2 3 = 0 := jungCoeff_of_gt (by decide)
  have hpoly :
      ∑ i : Fin 4,
        (((2 + ∑ j ∈ Finset.Iic i, (jungCoeff 4 i j : ℝ)) * d + 4 +
            ∑ j ∈ Finset.Iic i, (jungCoeff 4 i j : ℝ)) ^ 2) =
        1076 * d ^ 2 + 2376 * d + 1316 := by
    simp_rw [sum_Iic_jungCoeff_eq_sum_univ]
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, Fin.isValue, hc00, h01, h02, h03, hc10, hc11, h12, h13,
      hc20, hc21, hc22, h23, hc30, hc31, hc32, hc33, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  refine ⟨by rw [jungStabilityConst_def, hpoly], ?_⟩
  have hrhs_pos : 0 < 33 * d + 37 := by linarith
  have hsq_lt : 1076 * d ^ 2 + 2376 * d + 1316 < (33 * d + 37) ^ 2 := by nlinarith
  calc Real.sqrt (1076 * d ^ 2 + 2376 * d + 1316)
      < Real.sqrt ((33 * d + 37) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
    _ = 33 * d + 37 := Real.sqrt_sq hrhs_pos.le

/-- **Hyers–Ulam stability on closed balls in `ℝ⁴`** (Example 5.3, main.tex:1876): for `d ≥ 1`,
`0 < ε < 1 / 90`, and any `Metric.IsRoughIsometricEmbedding ε`
`f : Metric.closedBall 0 d → EuclideanSpace ℝ (Fin 4)` fixing `0`, there exists an isometry
`U : Metric.closedBall 0 d → EuclideanSpace ℝ (Fin 4)` such that for every `x` in the closed ball,
`‖f x - U x‖ ≤ √(1076 * d^2 + 2376 * d + 1316) * ε < (33 * d + 37) * ε`. -/
theorem exists_isometry_approx_closedBall_four {d : ℝ} (hd : 1 ≤ d) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / 90)
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) d → EuclideanSpace ℝ (Fin 4)}
    (hf0 : f ⟨0, (standardFrame_subset_closedBall hd) (zero_mem_standardFrame 4)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) d → EuclideanSpace ℝ (Fin 4),
      Isometry U ∧
      ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) d,
        ‖f x - U x‖ ≤ Real.sqrt (1076 * d ^ 2 + 2376 * d + 1316) * ε ∧
          Real.sqrt (1076 * d ^ 2 + 2376 * d + 1316) * ε < (33 * d + 37) * ε := by
  have hε_bound : ε < jungEpsUpperBound (by decide : 2 ≤ 4) (jungCoeff 4) := by
    rwa [jungEpsUpperBound_jungCoeff_four]
  obtain ⟨U, hU_iso, hU_approx⟩ :=
    exists_isometry_approx_on_bounded_domain (by decide : 3 ≤ 4)
      (standardFrame_subset_closedBall hd) Set.Subset.rfl hf0 hf hε_pos hε_bound
  obtain ⟨hconst_eq, hconst_lt⟩ := jungStabilityConst_jungCoeff_four hd
  refine ⟨U, hU_iso, fun x ↦ ⟨?_, mul_lt_mul_of_pos_right hconst_lt hε_pos⟩⟩
  simpa [hconst_eq] using hU_approx x

/-- In dimension `n = 5`, for `d ≥ 1`, `jungStabilityConst (jungCoeff 5) d` equals
`√(1976 * d^2 + 4296 * d + 2340)` and is strictly bounded above by `45 * d + 49`
(Example 5.4, main.tex:1906). -/
theorem jungStabilityConst_jungCoeff_five {d : ℝ} (hd : 1 ≤ d) :
    jungStabilityConst (jungCoeff 5) d = Real.sqrt (1976 * d ^ 2 + 4296 * d + 2340) ∧
      Real.sqrt (1976 * d ^ 2 + 4296 * d + 2340) < 45 * d + 49 := by
  obtain ⟨hc00, hc10, hc11, hc20, hc21, hc22, hc30, hc31, hc32, hc33,
    hc40, hc41, hc42, hc43, hc44, _, _⟩ := jungCoeff_five_values
  have h01 : jungCoeff 5 0 1 = 0 := jungCoeff_of_gt (by decide)
  have h02 : jungCoeff 5 0 2 = 0 := jungCoeff_of_gt (by decide)
  have h03 : jungCoeff 5 0 3 = 0 := jungCoeff_of_gt (by decide)
  have h04 : jungCoeff 5 0 4 = 0 := jungCoeff_of_gt (by decide)
  have h12 : jungCoeff 5 1 2 = 0 := jungCoeff_of_gt (by decide)
  have h13 : jungCoeff 5 1 3 = 0 := jungCoeff_of_gt (by decide)
  have h14 : jungCoeff 5 1 4 = 0 := jungCoeff_of_gt (by decide)
  have h23 : jungCoeff 5 2 3 = 0 := jungCoeff_of_gt (by decide)
  have h24 : jungCoeff 5 2 4 = 0 := jungCoeff_of_gt (by decide)
  have h34 : jungCoeff 5 3 4 = 0 := jungCoeff_of_gt (by decide)
  have hpoly :
      ∑ i : Fin 5,
        (((2 + ∑ j ∈ Finset.Iic i, (jungCoeff 5 i j : ℝ)) * d + 4 +
            ∑ j ∈ Finset.Iic i, (jungCoeff 5 i j : ℝ)) ^ 2) =
        1976 * d ^ 2 + 4296 * d + 2340 := by
    simp_rw [sum_Iic_jungCoeff_eq_sum_univ]
    rw [Fin.sum_univ_five]
    simp only [Fin.sum_univ_five, Fin.isValue, hc00, h01, h02, h03, h04, hc10, hc11, h12, h13,
      h14, hc20, hc21, hc22, h23, h24, hc30, hc31, hc32, hc33, h34, hc40, hc41, hc42, hc43, hc44,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  refine ⟨by rw [jungStabilityConst_def, hpoly], ?_⟩
  have hrhs_pos : 0 < 45 * d + 49 := by linarith
  have hsq_lt : 1976 * d ^ 2 + 4296 * d + 2340 < (45 * d + 49) ^ 2 := by nlinarith
  calc Real.sqrt (1976 * d ^ 2 + 4296 * d + 2340)
      < Real.sqrt ((45 * d + 49) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
    _ = 45 * d + 49 := Real.sqrt_sq hrhs_pos.le

/-- **Hyers–Ulam stability on closed balls in `ℝ⁵`** (Example 5.4, main.tex:1906): for `d ≥ 1`,
`0 < ε < 1 / 115`, and any `Metric.IsRoughIsometricEmbedding ε`
`f : Metric.closedBall 0 d → EuclideanSpace ℝ (Fin 5)` fixing `0`, there exists an isometry
`U : Metric.closedBall 0 d → EuclideanSpace ℝ (Fin 5)` such that for every `x` in the closed ball,
`‖f x - U x‖ ≤ √(1976 * d^2 + 4296 * d + 2340) * ε < (45 * d + 49) * ε`. -/
theorem exists_isometry_approx_closedBall_five {d : ℝ} (hd : 1 ≤ d) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / 115)
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) d → EuclideanSpace ℝ (Fin 5)}
    (hf0 : f ⟨0, (standardFrame_subset_closedBall hd) (zero_mem_standardFrame 5)⟩ = 0)
    (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) d → EuclideanSpace ℝ (Fin 5),
      Isometry U ∧
      ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) d,
        ‖f x - U x‖ ≤ Real.sqrt (1976 * d ^ 2 + 4296 * d + 2340) * ε ∧
          Real.sqrt (1976 * d ^ 2 + 4296 * d + 2340) * ε < (45 * d + 49) * ε := by
  have hε_bound : ε < jungEpsUpperBound (by decide : 2 ≤ 5) (jungCoeff 5) := by
    rwa [jungEpsUpperBound_jungCoeff_five]
  obtain ⟨U, hU_iso, hU_approx⟩ :=
    exists_isometry_approx_on_bounded_domain (by decide : 3 ≤ 5)
      (standardFrame_subset_closedBall hd) Set.Subset.rfl hf0 hf hε_pos hε_bound
  obtain ⟨hconst_eq, hconst_lt⟩ := jungStabilityConst_jungCoeff_five hd
  refine ⟨U, hU_iso, fun x ↦ ⟨?_, mul_lt_mul_of_pos_right hconst_lt hε_pos⟩⟩
  simpa [hconst_eq] using hU_approx x

/-! ### 4. Concrete non-isometric joint non-vacuity witness -/

/-- For every dimension `n ≥ 3` and closed-ball radius `d ≥ 1`, setting
`ε = 1 / (2 * jungSigma (jungCoeff n))` and considering the radial dilation
`x ↦ (1 + ε / (2 * d)) • x` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` simultaneously
instantiates every hypothesis of `exists_isometry_approx_on_bounded_domain` on a map that is
genuinely not an exact isometry, while producing an approximating isometry `U`. -/
theorem radial_dilation_closedBall_stability_witness {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 1 ≤ d) :
    ∃ (ε : ℝ) (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n)),
      0 < ε ∧
      ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) ∧
      f ⟨0, (standardFrame_subset_closedBall hd) (zero_mem_standardFrame n)⟩ = 0 ∧
      Metric.IsRoughIsometricEmbedding ε f ∧
      ¬ Isometry f ∧
      ∃ U : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n),
        Isometry U ∧
        ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d,
          ‖f x - U x‖ ≤ jungStabilityConst (jungCoeff n) d * ε := by
  have hsig_pos_nat : 0 < jungSigma (jungCoeff n) :=
    jungSigma_pos (by omega) fun _ _ hji ↦ jungCoeff_pos hji
  have hsig_pos : (0 : ℝ) < jungSigma (jungCoeff n) := Nat.cast_pos.mpr hsig_pos_nat
  let ε : ℝ := 1 / (2 * (jungSigma (jungCoeff n) : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < jungEpsUpperBound (by omega : 2 ≤ n) (jungCoeff n) := by
    rw [jungEpsUpperBound_jungCoeff_eq hn]
    exact one_div_lt_one_div_of_lt hsig_pos (by linarith)
  let f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (1 + ε / (2 * d)) • x.1
  obtain ⟨hf_eps, _, hf_not_iso⟩ :=
    isRoughIsometricEmbedding_and_not_isometry_smul_closedBall (by omega : 1 ≤ n) hd hε_pos
  have hf0 : f ⟨0, (standardFrame_subset_closedBall hd) (zero_mem_standardFrame n)⟩ = 0 :=
    smul_zero _
  obtain ⟨U, hU_iso, hU_approx⟩ :=
    exists_isometry_approx_on_bounded_domain hn (standardFrame_subset_closedBall hd)
      Set.Subset.rfl hf0 hf_eps hε_pos hε_lt
  exact ⟨ε, f, hε_pos, hε_lt, hf0, hf_eps, hf_not_iso, U, hU_iso, hU_approx⟩

/-- Global Hyers–Ulam stability on `E` is equivalent to restricted Hyers–Ulam stability on
`Set.univ : Set E`. -/
theorem hasIsometryHyersUlamStabilityOn_univ_iff (E F : Type*) [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] :
    HasIsometryHyersUlamStabilityOn E F Set.univ ↔ HasIsometryHyersUlamStability E F := by
  rw [hasIsometryHyersUlamStabilityOn_iff, hasIsometryHyersUlamStability_iff]
  refine ⟨fun ⟨K, hK, hstab⟩ ↦ ⟨K, hK, fun ε hε f hf ↦ ?_⟩,
    fun ⟨K, hK, hstab⟩ ↦ ⟨K, hK, fun ε hε f hf ↦ ?_⟩⟩
  · let f' : ↑(Set.univ : Set E) → F := fun x ↦ f x.1
    have hf' : Metric.IsRoughIsometricEmbedding ε f' := by
      rw [isRoughIsometricEmbedding_subtype_iff]
      exact ⟨hε, fun x y ↦ (isRoughIsometricEmbedding_iff_norm.mp hf).2 x.1 y.1⟩
    obtain ⟨U', hU'_iso, hU'_bound⟩ := hstab ε hε f' hf'
    refine ⟨fun x ↦ U' ⟨x, Set.mem_univ x⟩, ?_, fun x ↦ hU'_bound ⟨x, Set.mem_univ x⟩⟩
    exact Isometry.of_dist_eq fun x y ↦ hU'_iso.dist_eq ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩
  · let f' : E → F := fun x ↦ f ⟨x, Set.mem_univ x⟩
    have hf' : Metric.IsRoughIsometricEmbedding ε f' := by
      rw [isRoughIsometricEmbedding_iff_norm]
      exact ⟨hε, fun x y ↦
        (isRoughIsometricEmbedding_subtype_iff.mp hf).2 ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩⟩
    obtain ⟨U', hU'_iso, hU'_bound⟩ := hstab ε hε f' hf'
    refine ⟨fun x ↦ U' x.1, hU'_iso.comp isometry_subtype_coe, fun x ↦ hU'_bound x.1⟩

/-- Every subsingleton seminormed additive group satisfies `HasIsometryHyersUlamStability`. -/
theorem hasIsometryHyersUlamStability_of_subsingleton (E F : Type*) [SeminormedAddCommGroup E]
    [Subsingleton E] [SeminormedAddCommGroup F] :
    HasIsometryHyersUlamStability E F := by
  rw [hasIsometryHyersUlamStability_iff]
  refine ⟨1, zero_lt_one, fun ε hε f _ ↦ ⟨f, ?_, fun x ↦ by simp [hε]⟩⟩
  exact Isometry.of_dist_eq fun x y ↦ by rw [Subsingleton.elim x y, dist_self, dist_self]

end Papers.arxiv_2105_00179
