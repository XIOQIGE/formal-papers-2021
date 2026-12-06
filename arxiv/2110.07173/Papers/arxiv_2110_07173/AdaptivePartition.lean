module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07173.PiecewisePadeChebyshev

import Papers.arxiv_2110_07173.PadeChebyshevFlip

/-!
# Singularity Detection, Adaptive Partitioning, and APiPCT Method

Formalization under standard Lean axioms of Section 5 (`APiPCT.sec`) of `arXiv:2110.07173`
(`arXiv:2110.07173v1`) by S. Akansha and S. Baskar.

## Main declarations

* `norm_eval_map_ofReal_eq_exp_arccos`, `exists_delta_unitCircle_norm_eval_lt_iff`,
  `norm_eval_le_of_isRoot`, `exists_delta_unitCircle_norm_eval_lt_of_isRoot`,
  `pct_singularity_indicator_iff_tendsto`, `IsEpsBadCell`, `affineIntervalInv_image_cellIcc`,
  `isEpsBadCell_iff_unitCircle`, `isEpsBadCell_iff_mem_cellIcc`,
  `bisectCells`, `bisectCells_n`, `strictMono_bisectCells`, `range_pts_bisectCells`,
  `adaptiveInitPartition`, `strictMono_adaptiveInitPartition`, `adaptiveRefineStep`,
  `strictMono_adaptiveRefineStep`, `n_adaptiveRefineStep_ge_succ`, `adaptiveIter`,
  `strictMono_adaptiveIter`, `exists_adaptiveIter_stops_le`, `adaptiveStopStep`,
  `adaptivePartition`, `strictMono_adaptivePartition`, `adaptivePartition_stops`,
  `norm_eval_pctDenPoly_diag_eq`, `apipctNumDeg`, `apipctDenDeg`, `apipctOnPartition`,
  `apipctEval`, `continuousOn_pctEvalR_of_not_isEpsBadCell`, `apipct_error_estimate`

## Source correspondence & formalization notes

* `lpca_paper.tex` (`APiPCT.sec`): `res:jumplocate`,
  `Adaptive.Condition.eq`, `eps.bad.cell.def`, `generation.adaptive.partition.ssec`,
  `degree.adaptation.subs`, `subsubsec:choiceofdegree`, and Subsection 5.4 (APiPCT).
* Notes: `res:jumplocate` (fixed-`n` quadrature blindness and `2n`-anti-periodicity collapse,
  repaired via conjugate symmetry, pole bounds, and `pct_singularity_indicator_iff_tendsto`);
  `generation.adaptive.partition.ssec` (add termination when no `ε`-badcells remain).
-/

public section

open Filter MeasureTheory Set Topology
open Complex (ofRealHom)
open Polynomial.Chebyshev (affineIntervalInv affineIntervalMap affineIntervalInv_mem_Icc
  affineIntervalMap_mem_Icc affineIntervalInv_affineIntervalMap continuous_affineIntervalInv)
open scoped Polynomial Real

namespace Papers.arxiv_2110_07173

variable {a b : ℝ}

/-! ### 1. Singularity Indicator -/

private lemma eval_map_ofReal_conj (Q : ℝ[X]) (z : ℂ) :
    (Q.map ofRealHom).eval (starRingEnd ℂ z) = starRingEnd ℂ ((Q.map ofRealHom).eval z) := by
  have hc : (starRingEnd ℂ).comp ofRealHom = ofRealHom := by ext r; simp
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hc]
private lemma re_sq_add_im_sq_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, hz, pow_two] using Complex.normSq_eq_norm_sq z
private lemma re_mem_Icc_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have := re_sq_add_im_sq_eq_one hz; exact ⟨by nlinarith [sq_nonneg z.im], by nlinarith⟩
private lemma norm_exp_I_mul_arccos (x : ℝ) : ‖Complex.exp (Complex.I * Real.arccos x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (Real.arccos x)

/-- On `‖z‖ = 1`, `‖Q(z)‖` for `Q : ℝ[X]` equals `‖Q(exp(I * arccos z.re))‖`. -/
theorem norm_eval_map_ofReal_eq_exp_arccos (Q : ℝ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Q.map ofRealHom).eval z‖ =
      ‖(Q.map ofRealHom).eval (Complex.exp (Complex.I * Real.arccos z.re))‖ := by
  let w : ℂ := Complex.exp (Complex.I * Real.arccos z.re)
  have hzre := re_mem_Icc_of_norm_eq_one hz
  have hwre : w.re = z.re := by
    dsimp [w]; rw [mul_comm, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hzre.1 hzre.2]
  have hsq : z.im ^ 2 = w.im ^ 2 := by
    have h2 := re_sq_add_im_sq_eq_one (norm_exp_I_mul_arccos z.re)
    rw [hwre] at h2; linarith [re_sq_add_im_sq_eq_one hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with him | him
  · exact congrArg (fun c ↦ ‖(Q.map ofRealHom).eval c‖) (Complex.ext hwre.symm him)
  · conv_lhs => rw [show z = starRingEnd ℂ w from Complex.ext (by simp [hwre]) (by simp [him])]
    rw [eval_map_ofReal_conj, Complex.norm_conj]

/-- Uniform unit-circle smallness near `Re z = x₀` iff `‖Q(exp(I * arccos x₀))‖ < ε`. -/
theorem exists_delta_unitCircle_norm_eval_lt_iff (Q : ℝ[X]) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) (ε : ℝ) :
    (∃ δ > 0, ∀ z : ℂ, ‖z‖ = 1 → |x₀ - z.re| < δ → ‖(Q.map ofRealHom).eval z‖ < ε) ↔
      ‖(Q.map ofRealHom).eval (Complex.exp (Complex.I * Real.arccos x₀))‖ < ε := by
  refine ⟨fun ⟨δ, hδ, hlt⟩ ↦ ?_, fun hg0 ↦ ?_⟩
  · have hre : (Complex.exp (Complex.I * Real.arccos x₀)).re = x₀ := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx₀.1 hx₀.2]
    exact hlt _ (norm_exp_I_mul_arccos x₀) (by simpa [hre] using hδ)
  · have hc : Continuous (fun x ↦
        ‖(Q.map ofRealHom).eval (Complex.exp (Complex.I * Real.arccos x))‖) :=
      ((Q.map ofRealHom).continuous.comp (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arccos)))).norm
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) x₀ hg0
    exact ⟨δ, hδ, fun z hz hre ↦ (norm_eval_map_ofReal_eq_exp_arccos Q hz).symm ▸
      hb (by rwa [Metric.mem_ball, Real.dist_eq, abs_sub_comm])⟩

/-- Quantitative Lipschitz pole-proximity bound for `Q : ℝ[X]` around a root `w`. -/
theorem norm_eval_le_of_isRoot (Q : ℝ[X]) {w z : ℂ} (hw : (Q.map ofRealHom).IsRoot w)
    {R : ℝ} (hR : 1 ≤ R) (hzR : ‖z‖ ≤ R) (hwR : ‖w‖ ≤ R) :
    ‖(Q.map ofRealHom).eval z‖ ≤
      (∑ k ∈ Finset.Icc 1 Q.natDegree, (k : ℝ) * |Q.coeff k| * R ^ (k - 1)) * ‖z - w‖ := by
  let Q_ℂ : ℂ[X] := Q.map ofRealHom
  have hsub : Q_ℂ.eval z = ∑ k ∈ Finset.Icc 1 Q.natDegree, (Q.coeff k : ℂ) * (z ^ k - w ^ k) := by
    have hdeg : Q_ℂ.natDegree < Q.natDegree + 1 := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    rw [← sub_zero (Q_ℂ.eval z), ← hw.eq_zero, Polynomial.eval_eq_sum_range' hdeg,
      Polynomial.eval_eq_sum_range' hdeg, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [pow_zero, sub_self, add_zero]
    have hIcc : Finset.image Nat.succ (Finset.range Q.natDegree) = Finset.Icc 1 Q.natDegree := by
      ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by rintro ⟨k', _, rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
    rw [← hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Q_ℂ, mul_sub]
  rw [hsub, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hi : ∀ i ∈ Finset.range k, ‖z ^ i * w ^ (k - 1 - i)‖ ≤ R ^ (k - 1) := fun i hi ↦ by
    have hik : i < k := Finset.mem_range.mp hi; rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzR i)
      (pow_le_pow_left₀ (norm_nonneg w) hwR _) (pow_nonneg (norm_nonneg w) _)
      (pow_nonneg (zero_le_one.trans hR) i)).trans_eq
      (by rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega])
  have hpow : ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * R ^ (k - 1) * ‖z - w‖ := by
    rw [← geom_sum₂_mul z w k, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hi).trans_eq (by simp))) (norm_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (by ring)

/-- Root-proximity criterion for unit-circle smallness near `Re z = x₀`. -/
theorem exists_delta_unitCircle_norm_eval_lt_of_isRoot (Q : ℝ[X]) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) {w : ℂ} (hw : (Q.map ofRealHom).IsRoot w) {ε : ℝ}
    (hbd : (∑ k ∈ Finset.Icc 1 Q.natDegree, (k : ℝ) * |Q.coeff k| * (max 1 ‖w‖) ^ (k - 1)) *
        ‖Complex.exp (Complex.I * Real.arccos x₀) - w‖ < ε) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ = 1 → |x₀ - z.re| < δ → ‖(Q.map ofRealHom).eval z‖ < ε :=
  (exists_delta_unitCircle_norm_eval_lt_iff Q hx₀ ε).mpr <|
    (norm_eval_le_of_isRoot Q hw (le_max_left 1 ‖w‖)
      (by rw [norm_exp_I_mul_arccos]; exact le_max_left 1 ‖w‖) (le_max_right 1 ‖w‖)).trans_lt hbd

/-- Repaired asymptotic singularity indicator on `(-1, 1)` under coupled quadrature `n n_p`. -/
theorem pct_singularity_indicator_iff_tendsto (f : ℝ → ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ → ℕ) :
    (∀ ε > 0, ∃ n_p0 > 0, ∀ n_p ≥ n_p0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ = 1 → |x₀ - z.re| < δ →
        ‖((pctDenPoly (-1) 1 f (n n_p) n_p n_p).map ofRealHom).eval z‖ < ε) ↔
      Tendsto (fun n_p : ℕ ↦ ‖((pctDenPoly (-1) 1 f (n n_p) n_p n_p).map ofRealHom).eval
        (Complex.exp (Complex.I * Real.arccos x₀))‖) atTop (𝓝 0) := by
  simp_rw [exists_delta_unitCircle_norm_eval_lt_iff _ (Set.Ioo_subset_Icc_self hx₀),
    Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, -, hN⟩ := h ε hε
    exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k hk⟩
  · obtain ⟨N, hN⟩ := h ε hε; exact ⟨max N 1, by omega, fun k hk ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k ((le_max_left N 1).trans hk)⟩

/-! ### 2. ε-Badcells -/

/-- Cell `I_j` of `P` is an `ε`-badcell for `(f, m, n)` if `‖Q_{m, j}^n(z)‖ < ε` at some
unit-circle point `z` with `z.re ∈ G_j⁻¹(I_j)`. -/
def IsEpsBadCell (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (j : Fin P.n) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧
    z.re ∈ affineIntervalInv (cellLeftPt P j) (cellRightPt P j) '' cellIcc P j ∧
    ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval z‖ < ε
theorem isEpsBadCell_def (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (j : Fin P.n) :
    IsEpsBadCell P f ε m n j = (∃ z : ℂ, ‖z‖ = 1 ∧
      z.re ∈ affineIntervalInv (cellLeftPt P j) (cellRightPt P j) '' cellIcc P j ∧
      ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval z‖ <
        ε) := by rfl
@[grind =] theorem isEpsBadCell_iff (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (j : Fin P.n) :
    IsEpsBadCell P f ε m n j ↔ ∃ z : ℂ, ‖z‖ = 1 ∧
      z.re ∈ affineIntervalInv (cellLeftPt P j) (cellRightPt P j) '' cellIcc P j ∧
      ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval z‖ <
        ε := by rfl

/-- The affine transplant inverse maps each strict closed cell `I_j` onto `[-1, 1]`. -/
theorem affineIntervalInv_image_cellIcc (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (j : Fin P.n) :
    affineIntervalInv (cellLeftPt P j) (cellRightPt P j) '' cellIcc P j = Set.Icc (-1) 1 := by
  have hlt := cellLeftPt_lt_cellRightPt P hstrict j; ext y; rw [Set.mem_image]
  refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ affineIntervalInv_mem_Icc hlt (cellIcc_def P j ▸ ht),
    fun hy ↦ ⟨affineIntervalMap (cellLeftPt P j) (cellRightPt P j) y,
      cellIcc_def P j ▸ affineIntervalMap_mem_Icc hlt.le hy,
      affineIntervalInv_affineIntervalMap hlt.ne y⟩⟩

/-- Unit-circle characterization of `IsEpsBadCell` without the `G_j⁻¹(I_j)` filter. -/
theorem isEpsBadCell_iff_unitCircle (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ) (j : Fin P.n) :
    IsEpsBadCell P f ε m n j ↔ ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval z‖ < ε := by
  rw [isEpsBadCell_iff, affineIntervalInv_image_cellIcc P hstrict j]
  exact ⟨fun ⟨z, hz, _, hlt⟩ ↦ ⟨z, hz, hlt⟩,
    fun ⟨z, hz, hlt⟩ ↦ ⟨z, hz, re_mem_Icc_of_norm_eq_one hz, hlt⟩⟩

/-- Cell-domain characterization of `IsEpsBadCell` via `t ↦ exp(I * arccos (G_j⁻¹(t)))`. -/
theorem isEpsBadCell_iff_mem_cellIcc (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ) (j : Fin P.n) :
    IsEpsBadCell P f ε m n j ↔ ∃ t ∈ cellIcc P j,
      ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval
        (Complex.exp (Complex.I *
          Real.arccos (affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t)))‖ < ε := by
  rw [isEpsBadCell_iff]; constructor
  · rintro ⟨z, hz, ⟨t, ht, htz⟩, hlt⟩
    exact ⟨t, ht, by rwa [htz, ← norm_eval_map_ofReal_eq_exp_arccos _ hz]⟩
  · rintro ⟨t, ht, hlt⟩; let y := affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t
    have hy : y ∈ Set.Icc (-1 : ℝ) 1 :=
      affineIntervalInv_image_cellIcc P hstrict j ▸ ⟨t, ht, rfl⟩
    have hre : (Complex.exp (Complex.I * Real.arccos y)).re = y := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hy.1 hy.2]
    exact ⟨_, norm_exp_I_mul_arccos y, by rw [hre]; exact ⟨t, ht, rfl⟩, hlt⟩
theorem IsEpsBadCell.mono {P : IntervalSubdivision a b} {f : ℝ → ℝ} {ε₁ ε₂ : ℝ} {m n : ℕ}
    {j : Fin P.n} (hε : ε₁ ≤ ε₂) (h : IsEpsBadCell P f ε₁ m n j) :
    IsEpsBadCell P f ε₂ m n j := by
  obtain ⟨z, hz, hi, hlt⟩ := h; exact ⟨z, hz, hi, hlt.trans_le hε⟩
theorem not_isEpsBadCell_of_nonpos (P : IntervalSubdivision a b) (f : ℝ → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (m n : ℕ) (j : Fin P.n) : ¬ IsEpsBadCell P f ε m n j := by
  rw [isEpsBadCell_iff]; rintro ⟨z, -, -, hlt⟩
  exact absurd (hlt.trans_le hε) (not_lt_of_ge (norm_nonneg _))
theorem le_norm_eval_pctDenPoly_of_not_isEpsBadCell {P : IntervalSubdivision a b}
    (hstrict : StrictMono P.pts) {f : ℝ → ℝ} {ε : ℝ} {m n : ℕ} {j : Fin P.n}
    (h : ¬ IsEpsBadCell P f ε m n j) {z : ℂ} (hz : ‖z‖ = 1) :
    ε ≤ ‖((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map ofRealHom).eval z‖ := by
  by_contra! hlt
  exact h ((isEpsBadCell_iff_unitCircle P hstrict f ε m n j).mpr ⟨z, hz, hlt⟩)

/-! ### 3. Generation of an Adaptive Partition -/

private noncomputable def cellBisectNodes (P : IntervalSubdivision a b)
    (bad : Fin P.n → Bool) (j : Fin P.n) : List ℝ :=
  if bad j then [cellLeftPt P j, (cellLeftPt P j + cellRightPt P j) / 2]
  else [cellLeftPt P j]
private noncomputable def bisectList (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    List ℝ := (List.finRange P.n).flatMap (cellBisectNodes P bad) ++ [b]
private lemma cellBisectNodes_bounds_le (P : IntervalSubdivision a b) (bad : Fin P.n → Bool)
    (j : Fin P.n) {x : ℝ} (hx : x ∈ cellBisectNodes P bad j) :
    cellLeftPt P j ≤ x ∧ x ≤ cellRightPt P j := by
  have := cellLeftPt_le_cellRightPt P j
  cases hb : bad j <;> simp only [cellBisectNodes, hb, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  · exact ⟨hx ▸ le_rfl, hx ▸ this⟩
  · rcases hx with rfl | rfl <;> [exact ⟨le_rfl, this⟩; exact ⟨by linarith, by linarith⟩]
private lemma cellBisectNodes_bounds_lt (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (bad : Fin P.n → Bool) (j : Fin P.n) {x : ℝ} (hx : x ∈ cellBisectNodes P bad j) :
    cellLeftPt P j ≤ x ∧ x < cellRightPt P j := by
  have := cellLeftPt_lt_cellRightPt P hstrict j
  cases hb : bad j <;> simp only [cellBisectNodes, hb, Bool.false_eq_true, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  · exact ⟨hx ▸ le_rfl, hx ▸ this⟩
  · rcases hx with rfl | rfl <;> [exact ⟨le_rfl, this⟩; exact ⟨by linarith, by linarith⟩]
private lemma bisectNodes_pref_length (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    ((List.finRange P.n).flatMap (cellBisectNodes P bad)).length =
      P.n + (Finset.univ.filter fun j ↦ bad j = true).card := by
  have hsum : ∀ l : List (Fin P.n), (l.map fun j ↦ (cellBisectNodes P bad j).length).sum =
      l.length + (l.map fun j ↦ if bad j = true then 1 else 0).sum := fun l ↦ by
    induction l with | nil => simp | cons j js ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, List.sum_cons, ih]
      cases hb : bad j <;> simp [cellBisectNodes, hb] <;> omega
  rw [List.length_flatMap, hsum, List.length_finRange, Finset.card_filter, ← List.ofFn_eq_map,
    List.sum_ofFn]
private lemma bisectList_length (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    (bisectList P bad).length = P.n + (Finset.univ.filter fun j ↦ bad j = true).card + 1 := by
  rw [bisectList, List.length_append, List.length_singleton, bisectNodes_pref_length]
private lemma bisectList_pairwise_le (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    (bisectList P bad).Pairwise (· ≤ ·) := by
  rw [bisectList, List.pairwise_append]
  refine ⟨List.pairwise_flatMap.mpr ⟨fun j _ ↦ ?_, List.Pairwise.imp (fun {i j} hij x hx y hy ↦
      (cellBisectNodes_bounds_le P bad i hx).2.trans
        ((cellRightPt_le_cellLeftPt_of_lt P hij).trans
          (cellBisectNodes_bounds_le P bad j hy).1)) (List.pairwise_lt_finRange P.n)⟩,
    List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
  · cases hb : bad j <;> simp [cellBisectNodes, hb]
    linarith [cellLeftPt_le_cellRightPt P j]
  · rw [List.mem_singleton] at hy; subst hy; obtain ⟨j, -, hxj⟩ := List.mem_flatMap.mp hx
    exact (cellBisectNodes_bounds_le P bad j hxj).2.trans (cellRightPt_le_b P j)
private lemma bisectList_pairwise_lt (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (bad : Fin P.n → Bool) : (bisectList P bad).Pairwise (· < ·) := by
  rw [bisectList, List.pairwise_append]
  refine ⟨List.pairwise_flatMap.mpr ⟨fun j _ ↦ ?_, List.Pairwise.imp (fun {i j} hij x hx y hy ↦
      (cellBisectNodes_bounds_lt P hstrict bad i hx).2.trans_le
        ((cellRightPt_le_cellLeftPt_of_lt P hij).trans
          (cellBisectNodes_bounds_lt P hstrict bad j hy).1))
      (List.pairwise_lt_finRange P.n)⟩,
    List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
  · cases hb : bad j <;> simp [cellBisectNodes, hb]
    linarith [cellLeftPt_lt_cellRightPt P hstrict j]
  · rw [List.mem_singleton] at hy; subst hy; obtain ⟨j, -, hxj⟩ := List.mem_flatMap.mp hx
    exact (cellBisectNodes_bounds_lt P hstrict bad j hxj).2.trans_le (cellRightPt_le_b P j)
private lemma finRange_eq_zero_cons {N : ℕ} (hN : 0 < N) :
    ∃ xs : List (Fin N), List.finRange N = ⟨0, hN⟩ :: xs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ⟨(List.finRange m).map Fin.succ, by simp [List.finRange_succ]⟩
private lemma bisectList_getElem_zero (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    (bisectList P bad)[0]'(by rw [bisectList_length]; omega) = a := by
  have h0 : 0 < (cellBisectNodes P bad ⟨0, P.hn⟩).length := by
    cases hb : bad ⟨0, P.hn⟩ <;> simp [cellBisectNodes, hb]
  obtain ⟨xs, hxs⟩ := finRange_eq_zero_cons P.hn
  have hpre : (bisectList P bad)[0]'(by rw [bisectList_length]; omega) =
      (cellBisectNodes P bad ⟨0, P.hn⟩)[0]'h0 := by
    simp only [bisectList, hxs, List.flatMap_cons, List.append_assoc]
    exact List.getElem_append_left h0
  rw [hpre]
  cases hb : bad ⟨0, P.hn⟩ <;>
    simp only [cellBisectNodes, hb, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero,
      cellLeftPt_def]
  all_goals exact (congrArg P.pts (Fin.ext rfl)).trans P.pts_zero

/-- Cellwise bisection of a subdivision `P` along `bad : Fin P.n → Bool`. -/
noncomputable def bisectCells (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    IntervalSubdivision a b where
  n := P.n + (Finset.univ.filter fun j ↦ bad j = true).card
  hn := Nat.add_pos_left P.hn _
  pts i := (bisectList P bad)[i.1]'(by rw [bisectList_length]; exact i.isLt)
  monotone i j hij := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (bisectList_pairwise_le P bad)) i.1 j.1
        (by rw [bisectList_length]; exact i.isLt)
        (by rw [bisectList_length]; exact j.isLt) hlt
  pts_zero := bisectList_getElem_zero P bad
  pts_last := by
    have hlen := bisectNodes_pref_length P bad
    simp only [Fin.val_last, bisectList, List.getElem_append_right (by omega : hlen ▸ le_rfl)]
    simp [hlen]
@[simp] theorem bisectCells_n (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    (bisectCells P bad).n = P.n + (Finset.univ.filter fun j ↦ bad j = true).card := by rfl

/-- When `P.pts` is strictly monotone, `(bisectCells P bad).pts` is strictly monotone. -/
theorem strictMono_bisectCells (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (bad : Fin P.n → Bool) : StrictMono (bisectCells P bad).pts := fun i j hij ↦
  (List.pairwise_iff_getElem.mp (bisectList_pairwise_lt P hstrict bad)) i.1 j.1
    (by rw [bisectList_length, ← bisectCells_n]; exact i.isLt)
    (by rw [bisectList_length, ← bisectCells_n]; exact j.isLt) hij

/-- Exact union formula `P_{N_{k+1}} = P_{N_k} ∪ P^b_{N_{k+1}}` for `bisectCells P bad`. -/
theorem range_pts_bisectCells (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    Set.range (bisectCells P bad).pts = Set.range P.pts ∪
      ((fun j ↦ (cellLeftPt P j + cellRightPt P j) / 2) '' {j | bad j = true}) := by
  have hmem (x) : x ∈ Set.range (bisectCells P bad).pts ↔ x ∈ bisectList P bad :=
    ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem _, fun hx ↦
      let ⟨k, hk, hk'⟩ := List.mem_iff_getElem.mp hx
      ⟨⟨k, by rw [bisectCells_n, ← bisectList_length]; exact hk⟩, hk'⟩⟩
  ext x; rw [hmem, bisectList, List.mem_append, List.mem_flatMap, List.mem_singleton]; constructor
  · rintro (⟨j, -, hx⟩ | rfl)
    · cases hb : bad j <;> simp only [cellBisectNodes, hb, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      · exact Or.inl ⟨j.castSucc, hx ▸ (cellLeftPt_def P j).symm⟩
      · rcases hx with rfl | rfl <;>
          [exact Or.inl ⟨j.castSucc, (cellLeftPt_def P j).symm⟩; exact Or.inr ⟨j, hb, rfl⟩]
    · exact Or.inl ⟨Fin.last P.n, P.pts_last⟩
  · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine Fin.lastCases (Or.inr P.pts_last) (fun i ↦ Or.inl ⟨i, List.mem_finRange _, ?_⟩) i
      cases hb : bad i <;> simp [cellBisectNodes, hb, cellLeftPt_def]
    · exact Or.inl ⟨j, List.mem_finRange _, by simp [cellBisectNodes, show bad j = true from hj]⟩
theorem subset_range_pts_bisectCells (P : IntervalSubdivision a b) (bad : Fin P.n → Bool) :
    Set.range P.pts ⊆ Set.range (bisectCells P bad).pts := by
  rw [range_pts_bisectCells]; exact Set.subset_union_left
theorem midpoint_mem_range_pts_bisectCells (P : IntervalSubdivision a b) (bad : Fin P.n → Bool)
    {j : Fin P.n} (hj : bad j = true) :
    (cellLeftPt P j + cellRightPt P j) / 2 ∈ Set.range (bisectCells P bad).pts := by
  rw [range_pts_bisectCells]; exact Or.inr ⟨j, hj, rfl⟩

/-- Initial uniform 2-cell partition `{a, (a + b) / 2, b}` of `[a, b]` (`a < b`). -/
@[expose] noncomputable def adaptiveInitPartition (hab : a < b) : IntervalSubdivision a b :=
  IntervalSubdivision.uniform hab.le 2 (by decide)
theorem adaptiveInitPartition_def (hab : a < b) :
    adaptiveInitPartition hab = IntervalSubdivision.uniform hab.le 2 (by decide) := by rfl
@[simp] theorem adaptiveInitPartition_n (hab : a < b) :
    (adaptiveInitPartition hab).n = 2 := by rfl
theorem strictMono_adaptiveInitPartition (hab : a < b) :
    StrictMono (adaptiveInitPartition hab).pts :=
  IntervalSubdivision.strictMono_uniform hab 2 (by decide)
theorem adaptiveInitPartition_pts_zero (hab : a < b) :
    (adaptiveInitPartition hab).pts 0 = a := (adaptiveInitPartition hab).pts_zero
@[simp] theorem adaptiveInitPartition_pts_one (hab : a < b) :
    (adaptiveInitPartition hab).pts 1 = (a + b) / 2 := by
  change (IntervalSubdivision.uniform hab.le 2 (by decide)).pts (1 : Fin 3) = (a + b) / 2
  rw [IntervalSubdivision.uniform_pts]
  norm_num; ring
@[simp] theorem adaptiveInitPartition_pts_two (hab : a < b) :
    (adaptiveInitPartition hab).pts 2 = b := by
  change (adaptiveInitPartition hab).pts (Fin.last 2) = b
  exact (adaptiveInitPartition hab).pts_last
theorem range_pts_adaptiveInitPartition (hab : a < b) :
    Set.range (adaptiveInitPartition hab).pts = {a, (a + b) / 2, b} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · change Fin 3 at i
    fin_cases i
    · exact Or.inl (hi.symm.trans (adaptiveInitPartition_pts_zero hab))
    · exact Or.inr (Or.inl (hi.symm.trans (adaptiveInitPartition_pts_one hab)))
    · exact Or.inr (Or.inr (hi.symm.trans (adaptiveInitPartition_pts_two hab)))
  · rcases h with rfl | rfl | rfl <;> [exact ⟨0, adaptiveInitPartition_pts_zero hab⟩;
      exact ⟨1, adaptiveInitPartition_pts_one hab⟩; exact ⟨2, adaptiveInitPartition_pts_two hab⟩]

/-- One adaptive refinement step: bisect all `ε`-badcells if `τ ≤ l_*` and an `ε`-badcell
exists; otherwise return `P` unchanged. -/
noncomputable def adaptiveRefineStep (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ)
    (P : IntervalSubdivision a b) : IntervalSubdivision a b :=
  @ite _ (τ ≤ minCellLen P ∧ ∃ j, IsEpsBadCell P f ε m n j) (Classical.propDecidable _)
    (bisectCells P fun j ↦ @decide (IsEpsBadCell P f ε m n j) (Classical.propDecidable _)) P
theorem adaptiveRefineStep_def (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ) (P : IntervalSubdivision a b) :
    adaptiveRefineStep f ε τ m n P =
      @ite _ (τ ≤ minCellLen P ∧ ∃ j, IsEpsBadCell P f ε m n j) (Classical.propDecidable _)
        (bisectCells P fun j ↦
          @decide (IsEpsBadCell P f ε m n j) (Classical.propDecidable _)) P := by rfl
theorem adaptiveRefineStep_eq_self (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ) {P : IntervalSubdivision a b}
    (hstop : minCellLen P < τ ∨ ∀ j, ¬ IsEpsBadCell P f ε m n j) :
    adaptiveRefineStep f ε τ m n P = P := by
  rw [adaptiveRefineStep_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun ⟨hle, j, hj⟩ ↦
    hstop.elim (fun hlt ↦ absurd hlt (not_lt.mpr hle)) (fun hno ↦ absurd hj (hno j))
theorem strictMono_adaptiveRefineStep (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ)
    {P : IntervalSubdivision a b} (hstrict : StrictMono P.pts) :
    StrictMono (adaptiveRefineStep f ε τ m n P).pts := by
  rw [adaptiveRefineStep_def]
  by_cases h : τ ≤ minCellLen P ∧ ∃ j, IsEpsBadCell P f ε m n j
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd h hn]
    exact strictMono_bisectCells P hstrict _
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ absurd hp h]
    exact hstrict
theorem n_adaptiveRefineStep_ge_succ (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ) {P : IntervalSubdivision a b}
    (hlen : τ ≤ minCellLen P) (hbad : ∃ j, IsEpsBadCell P f ε m n j) :
    P.n + 1 ≤ (adaptiveRefineStep f ε τ m n P).n := by
  rw [adaptiveRefineStep_def,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd ⟨hlen, hbad⟩ hn,
    bisectCells_n]
  obtain ⟨j, hj⟩ := hbad
  have hc : 0 < (Finset.univ.filter fun i : Fin P.n ↦
      @decide (IsEpsBadCell P f ε m n i) (Classical.propDecidable _) = true).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, @decide_eq_true _ (Classical.propDecidable _) hj⟩⟩
  omega
theorem subset_range_pts_adaptiveRefineStep (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ)
    (P : IntervalSubdivision a b) :
    Set.range P.pts ⊆ Set.range (adaptiveRefineStep f ε τ m n P).pts := by
  rw [adaptiveRefineStep_def]
  by_cases h : τ ≤ minCellLen P ∧ ∃ j, IsEpsBadCell P f ε m n j
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd h hn]
    exact subset_range_pts_bisectCells P _
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ absurd hp h]

/-- The `k`-th iterate of adaptive refinement starting from `adaptiveInitPartition hab`. -/
noncomputable def adaptiveIter (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n k : ℕ) :
    IntervalSubdivision a b :=
  (adaptiveRefineStep f ε τ m n)^[k] (adaptiveInitPartition hab)
theorem adaptiveIter_def (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n k : ℕ) :
    adaptiveIter hab f ε τ m n k =
      (adaptiveRefineStep f ε τ m n)^[k] (adaptiveInitPartition hab) := by rfl
@[simp] theorem adaptiveIter_zero (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ) :
    adaptiveIter hab f ε τ m n 0 = adaptiveInitPartition hab := by rfl
@[simp] theorem adaptiveIter_succ (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n k : ℕ) :
    adaptiveIter hab f ε τ m n (k + 1) =
      adaptiveRefineStep f ε τ m n (adaptiveIter hab f ε τ m n k) := by
  rw [adaptiveIter_def, Function.iterate_succ_apply', ← adaptiveIter_def]
theorem strictMono_adaptiveIter (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n k : ℕ) :
    StrictMono (adaptiveIter hab f ε τ m n k).pts := by
  induction k with
  | zero => exact (adaptiveIter_zero hab f ε τ m n).symm ▸ strictMono_adaptiveInitPartition hab
  | succ k ih => rw [adaptiveIter_succ]; exact strictMono_adaptiveRefineStep f ε τ m n ih

/-- Unconditional finite-step termination in at most `Nat.floor ((b - a) / τ)` steps. -/
theorem exists_adaptiveIter_stops_le (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) :
    minCellLen (adaptiveIter hab f ε τ m n (Nat.floor ((b - a) / τ))) < τ ∨
      ∀ j, ¬ IsEpsBadCell (adaptiveIter hab f ε τ m n (Nat.floor ((b - a) / τ))) f ε m n j := by
  set K := Nat.floor ((b - a) / τ); let B := adaptiveIter hab f ε τ m n
  have hmono {k} (hk : minCellLen (B k) < τ ∨ ∀ j, ¬ IsEpsBadCell (B k) f ε m n j) (d : ℕ) :
      B (k + d) = B k := by
    induction d with | zero => rfl | succ d ih =>
      dsimp only [B]; rw [← Nat.add_assoc, adaptiveIter_succ]
      exact (congrArg _ ih).trans (adaptiveRefineStep_eq_self _ _ _ _ _ hk)
  by_contra hnot
  have hnot_le : ∀ k ≤ K, τ ≤ minCellLen (B k) ∧ ∃ j, IsEpsBadCell (B k) f ε m n j :=
    fun k hk ↦ by
      by_contra hk_stop; push Not at hk_stop
      have hk' : minCellLen (B k) < τ ∨ ∀ j, ¬ IsEpsBadCell (B k) f ε m n j :=
        or_iff_not_imp_left.mpr fun hge ↦ hk_stop (le_of_not_gt hge)
      have hK := hmono hk' (K - k); rw [Nat.add_sub_cancel' hk] at hK
      rw [← hK] at hk'; exact hnot hk'
  have hN_ge : ∀ k ≤ K, 2 + k ≤ (B k).n := fun k hk ↦ by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      have hp := hnot_le k (Nat.le_of_succ_le hk)
      have hs := n_adaptiveRefineStep_ge_succ f ε τ m n hp.1 hp.2
      have hih := ih (Nat.le_of_succ_le hk)
      dsimp only [B] at hs hih ⊢; rw [adaptiveIter_succ]; omega
  have hN_le : ((B K).n : ℝ) ≤ (b - a) / τ := (le_div_iff₀ hτ).mpr <| by
    have hpos : (0 : ℝ) < (B K).n := Nat.cast_pos.mpr (B K).hn
    simpa [div_mul_cancel₀ _ hpos.ne', mul_comm] using
      mul_le_mul_of_nonneg_right ((hnot_le K le_rfl).1.trans (minCellLen_le_div (B K))) hpos.le
  linarith [show (2 : ℝ) + K ≤ (B K).n from by exact_mod_cast hN_ge K le_rfl,
    Nat.lt_floor_add_one ((b - a) / τ)]
theorem exists_adaptiveIter_stops (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : ∃ k : ℕ, minCellLen (adaptiveIter hab f ε τ m n k) < τ ∨
      ∀ j, ¬ IsEpsBadCell (adaptiveIter hab f ε τ m n k) f ε m n j :=
  ⟨Nat.floor ((b - a) / τ), exists_adaptiveIter_stops_le hab hτ f ε m n⟩

/-- Least step index `K` at which `adaptiveIter` terminates. -/
noncomputable def adaptiveStopStep (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : ℕ := @Nat.find (fun k ↦ minCellLen (adaptiveIter hab f ε τ m n k) < τ ∨
    ∀ j, ¬ IsEpsBadCell (adaptiveIter hab f ε τ m n k) f ε m n j)
  (Classical.decPred _) (exists_adaptiveIter_stops hab hτ f ε m n)
theorem adaptiveStopStep_def (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : adaptiveStopStep hab hτ f ε m n = @Nat.find (fun k ↦
    minCellLen (adaptiveIter hab f ε τ m n k) < τ ∨
      ∀ j, ¬ IsEpsBadCell (adaptiveIter hab f ε τ m n k) f ε m n j)
  (Classical.decPred _) (exists_adaptiveIter_stops hab hτ f ε m n) := by rfl
theorem adaptiveStopStep_le_floor (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : adaptiveStopStep hab hτ f ε m n ≤ Nat.floor ((b - a) / τ) :=
  @Nat.find_min' _ (Classical.decPred _) _ _ (exists_adaptiveIter_stops_le hab hτ f ε m n)

/-- The terminal adaptive subdivision `P^*_{N_K}`. -/
noncomputable def adaptivePartition (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : IntervalSubdivision a b :=
  adaptiveIter hab f ε τ m n (adaptiveStopStep hab hτ f ε m n)
theorem adaptivePartition_def (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : adaptivePartition hab hτ f ε m n =
      adaptiveIter hab f ε τ m n (adaptiveStopStep hab hτ f ε m n) := by rfl
theorem strictMono_adaptivePartition (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : StrictMono (adaptivePartition hab hτ f ε m n).pts :=
  strictMono_adaptiveIter hab f ε τ m n (adaptiveStopStep hab hτ f ε m n)
theorem adaptivePartition_stops (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) : minCellLen (adaptivePartition hab hτ f ε m n) < τ ∨
      ∀ j, ¬ IsEpsBadCell (adaptivePartition hab hτ f ε m n) f ε m n j :=
  @Nat.find_spec _ (Classical.decPred _) (exists_adaptiveIter_stops hab hτ f ε m n)

/-- Monotonicity `P_{N_{k₁}} ⊆ P_{N_{k₂}}` of adaptive partition nodes along the iteration. -/
theorem pts_range_mono_adaptiveIter (hab : a < b) (f : ℝ → ℝ) (ε τ : ℝ) (m n : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Set.range (adaptiveIter hab f ε τ m n k₁).pts ⊆
      Set.range (adaptiveIter hab f ε τ m n k₂).pts := by
  induction hk with | refl => exact Subset.rfl | step _ ih =>
    rw [adaptiveIter_succ]; exact ih.trans (subset_range_pts_adaptiveRefineStep _ _ _ _ _ _)

/-! ### 4. Degree Adaptation and APiPCT Method -/

/-- Unit-circle modulus comparison between `Q_m^{[m/m]}` and `Q_m^{[(2n - m - 1)/m]}`. -/
theorem norm_eval_pctDenPoly_diag_eq {f : ℝ → ℝ} {n m : ℕ} (hm : m + 1 < n)
    (hA_diag : (pctAMatrix a b f n m m).det ≠ 0)
    (hA_high : (pctAMatrix a b f n (2 * n - m - 1) m).det ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((pctDenPoly a b f n m m).map ofRealHom).eval z‖ =
      |(pctDenPoly a b f n (2 * n - m - 1) m).coeff m|⁻¹ *
        ‖((pctDenPoly a b f n (2 * n - m - 1) m).map ofRealHom).eval z‖ := by
  let Q_diag := pctDenPoly a b f n m m; let Q_high := pctDenPoly a b f n (2 * n - m - 1) m
  let s : ℂ := starRingEnd ℂ z
  have hcoeff (k) (hk : k ≤ m) : Q_diag.coeff k = (Q_high.coeff m)⁻¹ * Q_high.coeff (m - k) := by
    have hs : n - (n - m - 1) - 1 = m := by omega
    have ha : n + (n - m - 1) = 2 * n - m - 1 := by omega
    have hc := coeff_pctDenPoly_sub_eq (a := a) (b := b) (f := f) (n := n) (n_q := m)
      (j := n - m - 1) (k := k) hm le_rfl hk (by rwa [hs]) (by rwa [ha])
    rwa [hs, ha] at hc
  have hzs : z * s = 1 := by dsimp [s]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hs1 : ‖s‖ = 1 := by dsimp [s]; rw [Complex.norm_conj, hz]
  have heq : (Q_diag.map ofRealHom).eval z * s ^ m =
      ((Q_high.coeff m)⁻¹ : ℂ) * starRingEnd ℂ ((Q_high.map ofRealHom).eval z) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans
      (natDegree_pctDenPoly_le a b f n m m))), Finset.sum_mul]
    have hsum1 : ∑ k ∈ Finset.range (m + 1),
          ((Q_diag.map ofRealHom).coeff k * z ^ k) * s ^ m = ((Q_high.coeff m)⁻¹ : ℂ) *
        ∑ k ∈ Finset.range (m + 1), (Q_high.coeff (m - k) : ℂ) * s ^ (m - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : z ^ k * s ^ m = s ^ (m - k) := by
        rw [show m = k + (m - k) by omega, pow_add, ← mul_assoc, ← mul_pow, hzs, one_pow,
          one_mul, Nat.add_sub_cancel_left]
      rw [Polynomial.coeff_map, show ofRealHom (Q_diag.coeff k) = (Q_diag.coeff k : ℂ) from rfl,
        hcoeff k hkm, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, hpow]; ring
    have hrefl := Finset.sum_range_reflect (fun k ↦ (Q_high.coeff k : ℂ) * s ^ k) (m + 1)
    rw [show m + 1 - 1 = m from rfl] at hrefl; rw [hsum1, hrefl]; congr 1
    rw [← eval_map_ofReal_conj, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_map_le.trans (natDegree_pctDenPoly_le a b f n (2 * n - m - 1) m)))]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [s]; rw [Polynomial.coeff_map]; rfl
  rw [show ‖(Q_diag.map ofRealHom).eval z‖ = ‖(Q_diag.map ofRealHom).eval z * s ^ m‖ by
      simp [hs1], heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]

/-- Adaptive APiPCT numerator degree on cell `j`: `n` on an `ε`-badcell and `m` otherwise. -/
noncomputable def apipctNumDeg (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (j : Fin P.n) : ℕ := @ite ℕ (IsEpsBadCell P f ε m n j) (Classical.propDecidable _) n m
theorem apipctNumDeg_def (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ) :
    apipctNumDeg P f ε m n =
      fun j ↦ @ite ℕ (IsEpsBadCell P f ε m n j) (Classical.propDecidable _) n m := by rfl
@[simp] theorem apipctNumDeg_of_isEpsBadCell {P : IntervalSubdivision a b} {f : ℝ → ℝ}
    {ε : ℝ} {m n : ℕ} {j : Fin P.n} (h : IsEpsBadCell P f ε m n j) :
    apipctNumDeg P f ε m n j = n :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd h hn
@[simp] theorem apipctNumDeg_of_not_isEpsBadCell {P : IntervalSubdivision a b} {f : ℝ → ℝ}
    {ε : ℝ} {m n : ℕ} {j : Fin P.n} (h : ¬ IsEpsBadCell P f ε m n j) :
    apipctNumDeg P f ε m n j = m :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ absurd hp h

/-- Uniform APiPCT denominator degree `m` across all `N` cells. -/
def apipctDenDeg (N m : ℕ) (_ : Fin N) : ℕ := m
theorem apipctDenDeg_def (N m : ℕ) : apipctDenDeg N m = fun _ ↦ m := by rfl
@[simp] theorem apipctDenDeg_apply (N m : ℕ) (j : Fin N) : apipctDenDeg N m j = m := by rfl

/-- APiPCT approximant evaluated on an arbitrary interval subdivision `P`. -/
noncomputable def apipctOnPartition (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) (t : ℝ) : ℝ :=
  pipctEval P f n (apipctNumDeg P f ε m n) (apipctDenDeg P.n m) t
theorem apipctOnPartition_def (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ) :
    apipctOnPartition P f ε m n =
      pipctEval P f n (apipctNumDeg P f ε m n) (apipctDenDeg P.n m) := by rfl
theorem apipctOnPartition_apply (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (t : ℝ) : apipctOnPartition P f ε m n t =
      pipctEval P f n (apipctNumDeg P f ε m n) (apipctDenDeg P.n m) t := by rfl

/-- Complete APiPCT approximant evaluated on `adaptivePartition`. -/
noncomputable def apipctEval (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (t : ℝ) : ℝ := apipctOnPartition (adaptivePartition hab hτ f ε m n) f ε m n t
theorem apipctEval_def (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ) :
    apipctEval hab hτ f ε m n =
      apipctOnPartition (adaptivePartition hab hτ f ε m n) f ε m n := by rfl
theorem apipctEval_apply (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    (t : ℝ) : apipctEval hab hτ f ε m n t =
      apipctOnPartition (adaptivePartition hab hτ f ε m n) f ε m n t := by rfl

/-- Piecewise cell formula for `apipctOnPartition` on `(a_j, b_j]`. -/
theorem apipctOnPartition_of_mem_Ioc (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) {j : Fin P.n} {t : ℝ} (ht : t ∈ Set.Ioc (cellLeftPt P j) (cellRightPt P j)) :
    apipctOnPartition P f ε m n t = @ite ℝ (IsEpsBadCell P f ε m n j)
      (Classical.propDecidable _) (pctEvalR (cellLeftPt P j) (cellRightPt P j) f n n m t)
      (pctEvalR (cellLeftPt P j) (cellRightPt P j) f n m m t) := by
  rw [apipctOnPartition_apply, pipctEval_of_mem_Ioc P f n _ _ ht, apipctDenDeg_apply]
  split_ifs with h <;> simp [h]
theorem apipctOnPartition_of_mem_cellIoo (P : IntervalSubdivision a b) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) {j : Fin P.n} {t : ℝ} (ht : t ∈ cellIoo P j) :
    apipctOnPartition P f ε m n t = @ite ℝ (IsEpsBadCell P f ε m n j)
      (Classical.propDecidable _) (pctEvalR (cellLeftPt P j) (cellRightPt P j) f n n m t)
      (pctEvalR (cellLeftPt P j) (cellRightPt P j) f n m m t) :=
  apipctOnPartition_of_mem_Ioc P f ε m n (Set.Ioo_subset_Ioc_self (cellIoo_def P j ▸ ht))

/-- Piecewise cell formula for `apipctEval` on `(a_j, b_j]`. -/
theorem apipctEval_of_mem_Ioc (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ) (m n : ℕ)
    {j : Fin (adaptivePartition hab hτ f ε m n).n} {t : ℝ}
    (ht : t ∈ Set.Ioc (cellLeftPt (adaptivePartition hab hτ f ε m n) j)
      (cellRightPt (adaptivePartition hab hτ f ε m n) j)) :
    apipctEval hab hτ f ε m n t = @ite ℝ
      (IsEpsBadCell (adaptivePartition hab hτ f ε m n) f ε m n j) (Classical.propDecidable _)
      (pctEvalR (cellLeftPt (adaptivePartition hab hτ f ε m n) j)
        (cellRightPt (adaptivePartition hab hτ f ε m n) j) f n n m t)
      (pctEvalR (cellLeftPt (adaptivePartition hab hτ f ε m n) j)
        (cellRightPt (adaptivePartition hab hτ f ε m n) j) f n m m t) :=
  apipctOnPartition_of_mem_Ioc _ f ε m n ht
theorem apipctEval_of_mem_cellIoo (hab : a < b) {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℝ) (ε : ℝ)
    (m n : ℕ) {j : Fin (adaptivePartition hab hτ f ε m n).n} {t : ℝ}
    (ht : t ∈ cellIoo (adaptivePartition hab hτ f ε m n) j) :
    apipctEval hab hτ f ε m n t = @ite ℝ
      (IsEpsBadCell (adaptivePartition hab hτ f ε m n) f ε m n j) (Classical.propDecidable _)
      (pctEvalR (cellLeftPt (adaptivePartition hab hτ f ε m n) j)
        (cellRightPt (adaptivePartition hab hτ f ε m n) j) f n n m t)
      (pctEvalR (cellLeftPt (adaptivePartition hab hτ f ε m n) j)
        (cellRightPt (adaptivePartition hab hτ f ε m n) j) f n m m t) :=
  apipctOnPartition_of_mem_cellIoo _ f ε m n ht

/-- On a good cell (`0 < ε`, `¬ IsEpsBadCell P f ε m n j`), `pctEvalR ... n m m` is continuous
on `I_j`. -/
theorem continuousOn_pctEvalR_of_not_isEpsBadCell {P : IntervalSubdivision a b}
    (hstrict : StrictMono P.pts) {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m n : ℕ} {j : Fin P.n}
    (hgood : ¬ IsEpsBadCell P f ε m n j) :
    ContinuousOn (pctEvalR (cellLeftPt P j) (cellRightPt P j) f n m m) (cellIcc P j) := by
  have hz : Continuous (fun t ↦ Complex.exp (Complex.I * Real.arccos
      (affineIntervalInv (cellLeftPt P j) (cellRightPt P j) t))) :=
    Complex.continuous_exp.comp <| continuous_const.mul <| Complex.continuous_ofReal.comp <|
      Real.continuous_arccos.comp (continuous_affineIntervalInv _ _)
  exact Complex.continuous_re.comp_continuousOn <|
    ((((pctNumPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map
      ofRealHom).continuous.comp hz).continuousOn).div
      ((((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n m m).map
        ofRealHom).continuous.comp hz).continuousOn) fun t _ ↦ norm_pos_iff.mp (hε.trans_le
          (le_norm_eval_pctDenPoly_of_not_isEpsBadCell hstrict hgood (norm_exp_I_mul_arccos _)))

/-- Consolidated `L^1` error estimate for `apipctOnPartition P f ε m n`. -/
theorem apipct_error_estimate (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    (f : ℝ → ℝ) (ε : ℝ) {k m n₀ n : ℕ} (hk : 1 < k) (hm : k + 1 ≤ m)
    (hn0 : m + k + 1 ≤ n₀) (hn : n₀ ≤ n)
    (hac : ∀ r ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv r f) a b)
    (hint_cell : ∀ j : Fin P.n, IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f)
        (affineIntervalMap (cellLeftPt P j) (cellRightPt P j) (Real.cos θ))) volume 0 Real.pi)
    (hA : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n (apipctNumDeg P f ε m n j) m).det ≠
        0)
    (hA1 : ∀ j : Fin P.n,
      (pctAMatrix (cellLeftPt P j) (cellRightPt P j) f n
        (apipctNumDeg P f ε m n j + 1) m).det ≠ 0) :
    let n_p : Fin P.n → ℕ := apipctNumDeg P f ε m n
    let n_q : Fin P.n → ℕ := apipctDenDeg P.n m
    let η : Fin P.n → ℕ := fun j ↦
      if n_p j + m < n then n_p j else min (n_p j + 1) (2 * n - (n_p j + m))
    let H_sup : Fin P.n → ℝ := fun j ↦
      (((m : ℝ) * max 1 ((m : ℝ) * cellLen P j)) / ((η j : ℝ) - (k : ℝ)) ^ k) ^ (1 / (m : ℝ))
    ∃ K > 0, ∃ (m_c : Fin P.n → ℕ) (_ : ∀ j, 1 ≤ m_c j) (_ : ∀ j, m_c j ≤ m)
      (c : ∀ j, Fin (m_c j) → ℂ) (r : ∀ j, Fin (m_c j) → ℝ),
      (∀ j i, 0 < r j i) ∧ (∀ j, ∑ i, r j i ≤ 2 * Real.exp 1 * H_sup j) ∧
      (∀ j (z : ℂ), ((pctDenPoly (cellLeftPt P j) (cellRightPt P j) f n (n_p j) m).map
          ofRealHom).IsRoot z → ∃ i, z ∈ Metric.closedBall (c j i) (r j i)) ∧
      pipctGoodSet P c r ⊆ Set.Icc a b ∧ MeasurableSet (pipctGoodSet P c r) ∧
      ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∫ t in pipctGoodSet P c r, |f t - apipctOnPartition P f ε m n t| <
          K * (b - a) * pipctDelta P.hn k n₀ n n_p n_q ν *
            (P.mesh / 2) ^ ((k : ℝ) + 1 - ν) := by
  have hnp : ∀ j, k + 1 ≤ apipctNumDeg P f ε m n j := fun j ↦ by
    by_cases h : IsEpsBadCell P f ε m n j <;>
      [rw [apipctNumDeg_of_isEpsBadCell h]; rw [apipctNumDeg_of_not_isEpsBadCell h]] <;> omega
  have hd : ∀ j, apipctNumDeg P f ε m n j + apipctDenDeg P.n m j ≤ n + n₀ - k - 1 := fun j ↦ by
    rw [apipctDenDeg_apply]; by_cases h : IsEpsBadCell P f ε m n j <;>
      [rw [apipctNumDeg_of_isEpsBadCell h]; rw [apipctNumDeg_of_not_isEpsBadCell h]] <;> omega
  simpa only [apipctDenDeg_apply, apipctOnPartition_def] using pipct_error_estimate P hstrict hk
    (by omega) hn hnp (fun _ ↦ by rw [apipctDenDeg_apply]; omega) hd hac hint_cell hA hA1

end Papers.arxiv_2110_07173
