module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07560.Frustration
public import Papers.arxiv_2102_07560.LargestEigenvalue
public import Papers.arxiv_2102_07560.LeastEigenvalueChromatic
public import Papers.arxiv_2102_07560.LeastEigenvalueDegree
public import Papers.arxiv_2102_07560.PrelimMatrix

import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Statement Discrepancies

Formalizes compiling counterexamples on finite connected graphs satisfying every standing
assumption of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*
(`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`), pairing each
disproof with the corresponding repaired statement proved in the preceding modules. Bipartite
counterexamples for Lemma 4.6 and Theorem 4.7 are formalized in
`Papers/arxiv-2102.07560/ErrataBipartite.lean`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Theorem 2.2 equality converse (`\label{theorem:upperbounds-beta_n}`, `line 155`)**:
  `path4Graph`, `path4Graph_connected`, `negOne_path4_maxLapEigenvalue_lt_bounds`.
- **Theorem 2.5 strict open Gershgorin disk (`lines 179–185`)**:
  `completeGraph_fin_two_one_eigenvalue_not_strict_gershgorin`.
- **Lemma 4.1 (`\label{chromres-5}`, `line 264`) & Theorem 4.5 (`\label{chro-ima}`, `line 360`)**:
  `k3SwitchedImagGain`, `k3SwitchedImagGain_minLapEigenvalue_eq_one`,
  `k3SwitchedImagGain_not_le_lemma41_aTheta`, `k3SwitchedImagGain_not_le_chromaticReImBound`.
- **Theorem 4.9(iv) (`\label{theorem:d_s+d_t+d_i-bound}`, `lines 577, 634`)**:
  `diamondGraph`, `diamondGraph_connected`, `diamondGain`,
  `diamondGain_not_le_source_triangle_bc`.
- **Remark 5.1(4) (`\label{rem-inv-mat}`, `line 787`)**:
  `star4Graph`, `star4Graph_connected`, `star4Graph_negOne_maxLapEigenvalue_gt_genTwoDegL_three`.
- **Theorem 5.6 equality condition (`\label{trace-bound}`, `line 839`)**:
  `completeGraph_fin_three_traceVariance_eq_yet_min_ne_max`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`:
Theorem 2.2 (`line 155`), Theorem 2.5 (`lines 179–185`), Lemma 4.1 (`line 264`),
Theorem 4.5 (`line 360`), Theorem 4.9(iv) (`lines 577, 634`), Remark 5.1(4) (`line 787`),
and Theorem 5.6 (`line 839`).

## Formalization notes

See `README.md#formalization-notes` for detailed source references and repaired statements.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

private lemma neg_one_ofAdj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (-1 : G.UnitGain).ofAdj h = -1 := rfl

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma norm_sq_sub_real_mul (a b : ℂ) (c : ℝ) :
    ‖a - (c : ℂ) * b‖ ^ 2 =
      ‖a‖ ^ 2 + c ^ 2 * ‖b‖ ^ 2 - 2 * c * (a.re * b.re + a.im * b.im) := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_sq_sub_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma norm_sq_add_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a.re * b.re + a.im * b.im) := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
  simp only [Complex.add_re, Complex.add_im]
  ring

/-! ### 1. Equality Converse Disproof on `(P₄, -)` -/

section ErratumSignlessUpperConverse

/-- The `4`-vertex path graph `P₄` on `Fin 4` (`0 - 1 - 2 - 3`). -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- `path4Graph` has decidable adjacency. -/
instance instDecidableRelPath4GraphAdj : DecidableRel path4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)))

/-- `path4Graph` is connected. -/
theorem path4Graph_connected : path4Graph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, path4Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (Or.inl rfl)
    · exact (Adj.reachable (Or.inl rfl)).trans
        (Adj.reachable (Or.inl rfl) : path4Graph.Reachable 1 2)
    · exact ((Adj.reachable (Or.inl rfl)).trans
        (Adj.reachable (Or.inl rfl) : path4Graph.Reachable 1 2)).trans
        (Adj.reachable (Or.inl rfl) : path4Graph.Reachable 2 3)
  exact (h0 u).symm.trans (h0 v)

private lemma path4_edge_sum (x : Fin 4 → ℂ) :
    (star x ⬝ᵥ ((-1 : path4Graph.UnitGain).lapMatrix *ᵥ x)).re =
      ‖x 0 + x 1‖ ^ 2 + ‖x 1 + x 2‖ ^ 2 + ‖x 2 + x 3‖ ^ 2 := by
  rw [(-1 : path4Graph.UnitGain).re_dotProduct_star_lapMatrix_mulVec x]
  have hid :
      (∑ u : Fin 4, ∑ v : Fin 4,
        if h : path4Graph.Adj u v then
          ‖x u - ((-1 : path4Graph.UnitGain).ofAdj h : ℂ) * x v‖ ^ 2
        else 0) =
      2 * (‖x 0 + x 1‖ ^ 2 + ‖x 1 + x 2‖ ^ 2 + ‖x 2 + x 3‖ ^ 2) := by
    simp_rw [neg_one_ofAdj]
    simp only [Fin.sum_univ_four, path4Graph,
      Circle.coe_neg, Circle.coe_one, neg_mul, one_mul, sub_neg_eq_add]
    norm_num [add_comm (x 1) (x 0), add_comm (x 2) (x 1), add_comm (x 3) (x 2)]
    ring
  rw [hid]; ring

private lemma path4_cholesky_pos (x : Fin 4 → ℂ) :
    2 * (star x ⬝ᵥ ((-1 : path4Graph.UnitGain).lapMatrix *ᵥ x)).re +
      (5 * ‖x 0 - ((2 / 5 : ℝ) : ℂ) * x 1‖ ^ 2 +
        (11 / 5) * ‖x 1 - ((10 / 11 : ℝ) : ℂ) * x 2‖ ^ 2 +
        (13 / 11) * ‖x 2 - ((22 / 13 : ℝ) : ℂ) * x 3‖ ^ 2 +
        (21 / 13) * ‖x 3‖ ^ 2) =
      7 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) := by
  rw [path4_edge_sum, norm_sq_add_complex, norm_sq_add_complex, norm_sq_add_complex]
  simp only [norm_sq_sub_real_mul]
  ring

/-- On the connected graph `path4Graph`, `(-1 : path4Graph.UnitGain)` is switching equivalent
to `-1`, yet `λₙ(P₄, -) < 7 / 2` and therefore is strictly smaller than all four degree /
average-`2`-degree upper bounds. -/
theorem negOne_path4_maxLapEigenvalue_lt_bounds :
    let φ : path4Graph.UnitGain := -1
    let he : path4Graph.edgeFinset.Nonempty := ⟨s(0, 1), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact Or.inl rfl⟩
    φ.IsSwitchingEquiv (-1) ∧
      φ.maxLapEigenvalue < 2 * (path4Graph.maxDegree : ℝ) ∧
      φ.maxLapEigenvalue <
        (adjPairs path4Graph).sup' (adjPairs_nonempty_of_edgeFinset path4Graph he)
          (fun p ↦ (path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) ∧
      φ.maxLapEigenvalue <
        (adjPairs path4Graph).sup' (adjPairs_nonempty_of_edgeFinset path4Graph he)
          (fun p ↦ (path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ)) ∧
      φ.maxLapEigenvalue <
        (adjPairs path4Graph).sup' (adjPairs_nonempty_of_edgeFinset path4Graph he)
          (fun p ↦ ((path4Graph.degree p.1 : ℝ) *
              ((path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) +
              (path4Graph.degree p.2 : ℝ) *
              ((path4Graph.degree p.2 : ℝ) + avgTwoDegree path4Graph p.2)) /
            ((path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ))) := by
  let φ : path4Graph.UnitGain := -1
  have he : path4Graph.edgeFinset.Nonempty :=
    ⟨s(0, 1), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact Or.inl rfl⟩
  obtain ⟨x, hx1, hx_eig, -⟩ :=
    φ.isHermitian_lapMatrix.exists_unit_eigenvector_eigenvaluesInc_last
  rw [← φ.maxLapEigenvalue_def] at hx_eig
  have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := WithLp.ofLp_injective 2 h0
    simp [this] at hx1
  have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 + ‖x.ofLp 3‖ ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hx1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at h
    exact h
  have hLx : φ.lapMatrix *ᵥ x.ofLp = (φ.maxLapEigenvalue : ℂ) • x.ofLp := by
    have h := congrArg WithLp.ofLp hx_eig
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] at h
    exact h
  have hray : (star x.ofLp ⬝ᵥ (φ.lapMatrix *ᵥ x.ofLp)).re = φ.maxLapEigenvalue := by
    rw [hLx, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hdot : (star x.ofLp ⬝ᵥ x.ofLp).re = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Fin.sum_univ_four, Complex.add_re, Complex.ofReal_re]
      exact hnorm_sq
    rw [hdot, mul_one]
  have hchol := path4_cholesky_pos x.ofLp
  rw [hray, hnorm_sq, mul_one] at hchol
  have hrem_pos :
      0 < 5 * ‖x.ofLp 0 - ((2 / 5 : ℝ) : ℂ) * x.ofLp 1‖ ^ 2 +
        (11 / 5) * ‖x.ofLp 1 - ((10 / 11 : ℝ) : ℂ) * x.ofLp 2‖ ^ 2 +
        (13 / 11) * ‖x.ofLp 2 - ((22 / 13 : ℝ) : ℂ) * x.ofLp 3‖ ^ 2 +
        (21 / 13) * ‖x.ofLp 3‖ ^ 2 := by
    by_contra hle
    have hnn0 := sq_nonneg ‖x.ofLp 0 - ((2 / 5 : ℝ) : ℂ) * x.ofLp 1‖
    have hnn1 := sq_nonneg ‖x.ofLp 1 - ((10 / 11 : ℝ) : ℂ) * x.ofLp 2‖
    have hnn2 := sq_nonneg ‖x.ofLp 2 - ((22 / 13 : ℝ) : ℂ) * x.ofLp 3‖
    have hnn3 := sq_nonneg ‖x.ofLp 3‖
    have hle' : 5 * ‖x.ofLp 0 - ((2 / 5 : ℝ) : ℂ) * x.ofLp 1‖ ^ 2 +
        (11 / 5) * ‖x.ofLp 1 - ((10 / 11 : ℝ) : ℂ) * x.ofLp 2‖ ^ 2 +
        (13 / 11) * ‖x.ofLp 2 - ((22 / 13 : ℝ) : ℂ) * x.ofLp 3‖ ^ 2 +
        (21 / 13) * ‖x.ofLp 3‖ ^ 2 ≤ 0 := not_lt.mp hle
    have ht3 : ‖x.ofLp 3‖ ^ 2 = 0 := by linarith
    have hx3 : x.ofLp 3 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht3)
    have ht2 : ‖x.ofLp 2 - ((22 / 13 : ℝ) : ℂ) * x.ofLp 3‖ ^ 2 = 0 := by linarith
    have hx2 : x.ofLp 2 = 0 := by
      have hsub := norm_eq_zero.mp (sq_eq_zero_iff.mp ht2)
      simpa [hx3] using sub_eq_zero.mp hsub
    have ht1 : ‖x.ofLp 1 - ((10 / 11 : ℝ) : ℂ) * x.ofLp 2‖ ^ 2 = 0 := by linarith
    have hx1' : x.ofLp 1 = 0 := by
      have hsub := norm_eq_zero.mp (sq_eq_zero_iff.mp ht1)
      simpa [hx2] using sub_eq_zero.mp hsub
    have ht0 : ‖x.ofLp 0 - ((2 / 5 : ℝ) : ℂ) * x.ofLp 1‖ ^ 2 = 0 := by linarith
    have hx0' : x.ofLp 0 = 0 := by
      have hsub := norm_eq_zero.mp (sq_eq_zero_iff.mp ht0)
      simpa [hx1'] using sub_eq_zero.mp hsub
    have : x.ofLp = 0 := by ext i; fin_cases i <;> assumption
    exact hx0 this
  have hlt : φ.maxLapEigenvalue < 7 / 2 := by linarith
  have hdeg0 : path4Graph.degree 0 = 1 := by decide
  have hdeg1 : path4Graph.degree 1 = 2 := by decide
  have hdeg2 : path4Graph.degree 2 = 2 := by decide
  have hdeg3 : path4Graph.degree 3 = 1 := by decide
  have hm1 : avgTwoDegree path4Graph 1 = 3 / 2 := by
    rw [avgTwoDegree_def]
    have hN : path4Graph.neighborFinset 1 = {0, 2} := by decide
    rw [hN, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), hdeg0, hdeg2, hdeg1]
    norm_num
  have hmax_deg : 2 ≤ path4Graph.maxDegree := hdeg1 ▸ path4Graph.degree_le_maxDegree 1
  have hb1 : (7 / 2 : ℝ) ≤ 2 * (path4Graph.maxDegree : ℝ) := by
    have : (2 : ℝ) ≤ path4Graph.maxDegree := by exact_mod_cast hmax_deg
    linarith
  have h12 : (1, (2 : Fin 4)) ∈ adjPairs path4Graph :=
    (mem_adjPairs path4Graph).mpr (Or.inl rfl)
  have hb2 : (7 / 2 : ℝ) ≤ (adjPairs path4Graph).sup'
      (adjPairs_nonempty_of_edgeFinset path4Graph he)
      (fun p ↦ (path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) := by
    have hle := Finset.le_sup'
      (fun p : Fin 4 × Fin 4 ↦ (path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) h12
    rw [hdeg1, hm1] at hle
    linarith
  have hb3 : (7 / 2 : ℝ) ≤ (adjPairs path4Graph).sup'
      (adjPairs_nonempty_of_edgeFinset path4Graph he)
      (fun p ↦ (path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ)) := by
    have hle := Finset.le_sup'
      (fun p : Fin 4 × Fin 4 ↦ (path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ)) h12
    rw [hdeg1, hdeg2] at hle
    norm_num at hle
    linarith
  have hb4 : (7 / 2 : ℝ) ≤ (adjPairs path4Graph).sup'
      (adjPairs_nonempty_of_edgeFinset path4Graph he)
      (fun p ↦ ((path4Graph.degree p.1 : ℝ) *
          ((path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) +
          (path4Graph.degree p.2 : ℝ) *
          ((path4Graph.degree p.2 : ℝ) + avgTwoDegree path4Graph p.2)) /
        ((path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ))) := by
    have hm2 : avgTwoDegree path4Graph 2 = 3 / 2 := by
      rw [avgTwoDegree_def]
      have hN : path4Graph.neighborFinset 2 = {1, 3} := by decide
      rw [hN, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), hdeg1, hdeg3, hdeg2]
      norm_num
    have hle := Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦
      ((path4Graph.degree p.1 : ℝ) *
          ((path4Graph.degree p.1 : ℝ) + avgTwoDegree path4Graph p.1) +
          (path4Graph.degree p.2 : ℝ) *
          ((path4Graph.degree p.2 : ℝ) + avgTwoDegree path4Graph p.2)) /
        ((path4Graph.degree p.1 : ℝ) + (path4Graph.degree p.2 : ℝ))) h12
    rw [hdeg1, hdeg2, hm1, hm2] at hle
    norm_num at hle
    exact hle
  exact ⟨IsSwitchingEquiv.refl φ, lt_of_lt_of_le hlt hb1, lt_of_lt_of_le hlt hb2,
    lt_of_lt_of_le hlt hb3, lt_of_lt_of_le hlt hb4⟩

end ErratumSignlessUpperConverse

/-! ### 2. Strict Open Gershgorin Disk Counterexample on `(K₂, 1)` -/

section ErratumGershgorin

/-- On the connected graph `(K₂, 1)` (`Fin 2`), `0` is an eigenvalue of `L(K₂, 1)` lying on the
boundary of every Gershgorin disk (`‖0 - L_{ii}‖ = 1 = ∑_{j ≠ i} ‖L_{ij}‖`), so it belongs to
none of the strict open Gershgorin disks. -/
theorem completeGraph_fin_two_one_eigenvalue_not_strict_gershgorin :
    let φ : (⊤ : SimpleGraph (Fin 2)).UnitGain := 1
    let v : Fin 2 → ℂ := fun _ ↦ 1
    (⊤ : SimpleGraph (Fin 2)).Connected ∧ v ≠ 0 ∧ φ.lapMatrix *ᵥ v = (0 : ℂ) • v ∧
      ∀ i : Fin 2, ¬ (‖(0 : ℂ) - φ.lapMatrix i i‖ <
        ∑ j ∈ Finset.univ.erase i, ‖φ.lapMatrix i j‖) := by
  let φ : (⊤ : SimpleGraph (Fin 2)).UnitGain := 1
  let v : Fin 2 → ℂ := fun _ ↦ 1
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [v] at this
  have hLv : φ.lapMatrix *ᵥ v = (0 : ℂ) • v := by
    rw [zero_smul]
    exact (φ.lapMatrix_mulVec_eq_zero_iff v).mpr fun _ ↦ by simp [φ, v]
  refine ⟨hconn, hv0, hLv, fun i ↦ ?_⟩
  fin_cases i
  · change ¬ (‖(0 : ℂ) - φ.lapMatrix 0 0‖ < ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖φ.lapMatrix 0 j‖)
    rw [φ.lapMatrix_apply_eq 0]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [hdeg, her, Finset.sum_singleton,
      φ.lapMatrix_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    simp only [hadj, ↓reduceDIte, norm_neg, Circle.norm_coe, Nat.cast_one, zero_sub, norm_one,
      lt_self_iff_false, not_false_eq_true]
  · change ¬ (‖(0 : ℂ) - φ.lapMatrix 1 1‖ < ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖φ.lapMatrix 1 j‖)
    rw [φ.lapMatrix_apply_eq 1]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [hdeg, her, Finset.sum_singleton,
      φ.lapMatrix_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    simp only [hadj, ↓reduceDIte, norm_neg, Circle.norm_coe, Nat.cast_one, zero_sub, norm_one,
      lt_self_iff_false, not_false_eq_true]

end ErratumGershgorin

/-! ### 3. Chromatic Imaginary-Part Counterexamples on `(K₃, -)` Switched -/

section ErratumChromatic

private noncomputable def zetaK3Imag : Fin 3 → Circle
  | 0 => 1
  | 1 => ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  | 2 => -1

/-- Switching `(K₃, -)` by `ζ = (1, i, -1)` yields a connected unit gain graph with `λ₁ = 1`,
`a = 2 / 3`, `b = 5 / 3`, and `a_{π/2} = 1 / 3`. -/
noncomputable def k3SwitchedImagGain : (⊤ : SimpleGraph (Fin 3)).UnitGain :=
  (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).switch zetaK3Imag

private lemma k3_negOne_edge_sum (x : Fin 3 → ℂ) :
    (star x ⬝ᵥ ((-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).lapMatrix *ᵥ x)).re =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 0 + x 1 + x 2‖ ^ 2 := by
  rw [(-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).re_dotProduct_star_lapMatrix_mulVec x]
  have hid :
      (∑ u : Fin 3, ∑ v : Fin 3,
        if h : (⊤ : SimpleGraph (Fin 3)).Adj u v then
          ‖x u - ((-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).ofAdj h : ℂ) * x v‖ ^ 2
        else 0) =
      2 * (‖x 0 + x 1‖ ^ 2 + ‖x 0 + x 2‖ ^ 2 + ‖x 1 + x 2‖ ^ 2) := by
    simp_rw [neg_one_ofAdj]
    simp only [Fin.sum_univ_three, top_adj, ne_eq,
      Circle.coe_neg, Circle.coe_one, neg_mul, one_mul, sub_neg_eq_add]
    norm_num [add_comm (x 1) (x 0), add_comm (x 2) (x 0), add_comm (x 2) (x 1)]
    ring
  rw [hid]
  have hsq3 : ‖x 0 + x 1 + x 2‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 +
        2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im +
          ((x 0).re * (x 2).re + (x 0).im * (x 2).im) +
          ((x 1).re * (x 2).re + (x 1).im * (x 2).im)) := by
    rw [norm_sq_add_complex (x 0 + x 1) (x 2), norm_sq_add_complex (x 0) (x 1)]
    simp only [Complex.add_re, Complex.add_im]
    ring
  rw [norm_sq_add_complex (x 0) (x 1), norm_sq_add_complex (x 0) (x 2),
    norm_sq_add_complex (x 1) (x 2), hsq3]
  ring

/-- The switched unit gain graph `k3SwitchedImagGain` satisfies `λ₁ = 1`. -/
theorem k3SwitchedImagGain_minLapEigenvalue_eq_one :
    k3SwitchedImagGain.minLapEigenvalue = 1 := by
  have hsw0 :
      (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).IsSwitchingEquiv k3SwitchedImagGain :=
    ⟨zetaK3Imag, rfl⟩
  have hsw : k3SwitchedImagGain.IsSwitchingEquiv (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) :=
    hsw0.symm
  rw [hsw.minLapEigenvalue_eq]
  have hle : (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue ≤ 1 :=
    completeGraph_fin_three_negOne_minLapEigenvalue_le_one
  obtain ⟨x, hx1, hx_eig, -⟩ :=
    (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).isHermitian_lapMatrix
      |>.exists_unit_eigenvector_eigenvaluesInc_zero
  rw [← (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue_def] at hx_eig
  have hLx : (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).lapMatrix *ᵥ x.ofLp =
      ((-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue : ℂ) • x.ofLp := by
    have h := congrArg WithLp.ofLp hx_eig
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] at h
    exact h
  have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hx1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow] at h
    exact h
  have hray : (star x.ofLp ⬝ᵥ
      ((-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).lapMatrix *ᵥ x.ofLp)).re =
      (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue := by
    rw [hLx, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hdot : (star x.ofLp ⬝ᵥ x.ofLp).re = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re]
      exact hnorm_sq
    rw [hdot, mul_one]
  have hge : 1 ≤ (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue := by
    rw [← hray, k3_negOne_edge_sum, hnorm_sq]
    linarith [sq_nonneg ‖x.ofLp 0 + x.ofLp 1 + x.ofLp 2‖]
  exact le_antisymm hle hge

private lemma zetaK3Imag_coe_zero : (zetaK3Imag 0 : ℂ) = 1 := rfl
private lemma zetaK3Imag_coe_one : (zetaK3Imag 1 : ℂ) = Complex.I := rfl
private lemma zetaK3Imag_coe_two : (zetaK3Imag 2 : ℂ) = -1 := by
  change ((-1 : Circle) : ℂ) = -1
  exact Circle.coe_neg _ ▸ congrArg (- ·) Circle.coe_one

private lemma k3SwitchedImagGain_a_b :
    aGain k3SwitchedImagGain = 2 / 3 ∧ bGain k3SwitchedImagGain = 5 / 3 := by
  have hm : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  have h01 : k3SwitchedImagGain.adjMatrix 0 1 = -Complex.I := by
    rw [k3SwitchedImagGain, UnitGain.adjMatrix_apply_of_adj _ (by decide),
      UnitGain.switch_apply, UnitGain.neg_apply, UnitGain.one_apply]
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, zetaK3Imag_coe_zero,
      zetaK3Imag_coe_one, Circle.coe_neg, Circle.coe_one, map_one]
    ring
  have h02 : k3SwitchedImagGain.adjMatrix 0 2 = 1 := by
    rw [k3SwitchedImagGain, UnitGain.adjMatrix_apply_of_adj _ (by decide),
      UnitGain.switch_apply, UnitGain.neg_apply, UnitGain.one_apply]
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, zetaK3Imag_coe_zero,
      zetaK3Imag_coe_two, Circle.coe_neg, Circle.coe_one, map_one]
    ring
  have h12 : k3SwitchedImagGain.adjMatrix 1 2 = -Complex.I := by
    rw [k3SwitchedImagGain, UnitGain.adjMatrix_apply_of_adj _ (by decide),
      UnitGain.switch_apply, UnitGain.neg_apply, UnitGain.one_apply]
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, zetaK3Imag_coe_one,
      zetaK3Imag_coe_two, Circle.coe_neg, Circle.coe_one, Complex.conj_I]
    ring
  have hfilt : ∀ (θ : ℝ),
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter
        (fun j ↦ i < j ∧ (⊤ : SimpleGraph (Fin 3)).Adj i j),
        (1 - (k3SwitchedImagGain.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) =
      (1 - (k3SwitchedImagGain.adjMatrix 0 1 * Complex.exp (θ * Complex.I)).re) +
        (1 - (k3SwitchedImagGain.adjMatrix 0 2 * Complex.exp (θ * Complex.I)).re) +
        (1 - (k3SwitchedImagGain.adjMatrix 1 2 * Complex.exp (θ * Complex.I)).re) := by
    intro θ
    have hf : ∀ i : Fin 3,
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ (⊤ : SimpleGraph (Fin 3)).Adj i j),
          (1 - (k3SwitchedImagGain.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) =
        ∑ j : Fin 3, if i < j then
          (1 - (k3SwitchedImagGain.adjMatrix i j * Complex.exp (θ * Complex.I)).re) else 0 := by
      intro i
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [hij, SimpleGraph.top_adj, ne_of_lt]
    simp_rw [hf, Fin.sum_univ_three]
    simp only [Fin.isValue, show ¬ ((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show ¬ ((1 : Fin 3) < 0) by decide,
      show ¬ ((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
      show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
      show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte]
    ring
  have ha : aGain k3SwitchedImagGain = 2 / 3 := by
    rw [aGain_def, aTheta_def, hm, hfilt 0]
    have hexp0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [hexp0, h01, h02, h12]
    norm_num
  have hb : bGain k3SwitchedImagGain = 5 / 3 := by
    rw [bGain_def, aTheta_def, hm, hfilt (-Real.pi / 2)]
    have hexp : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_ofReal_mul_I, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two]
      simp
    rw [hexp, h01, h02, h12]
    norm_num
  exact ⟨ha, hb⟩

/-- On the connected graph `(K₃, k3SwitchedImagGain)`, at `θ = π / 2 ∈ [0, 2π]` and `γ = 1`, the
unadjusted `a_θ(Φ)` chromatic expression evaluates to `8 / 9 < 1 = λ₁(Φ)`. -/
theorem k3SwitchedImagGain_not_le_lemma41_aTheta :
    let G : SimpleGraph (Fin 3) := ⊤
    let γ : ℝ := 1
    let θ : ℝ := Real.pi / 2
    G.Connected ∧ 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card (Fin 3) : ℝ)) *
        (aGain k3SwitchedImagGain -
          ((aGain k3SwitchedImagGain - 1) * (γ ^ 2 + 1) -
            2 * γ * (aTheta k3SwitchedImagGain θ - 1)) /
          ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) <
        k3SwitchedImagGain.minLapEigenvalue := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have he : (⊤ : SimpleGraph (Fin 3)).edgeFinset.Nonempty := ⟨s(0, 1), by simp⟩
  have hm : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  have hχ : ((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) = 3 := by
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    norm_num
  obtain ⟨ha, hb⟩ := k3SwitchedImagGain_a_b
  have hθ : aTheta k3SwitchedImagGain (Real.pi / 2) = 1 / 3 := by
    have h := aTheta_sub_one k3SwitchedImagGain he (Real.pi / 2)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, hb] at h
    linarith
  refine ⟨hconn, by positivity, by linarith [Real.pi_pos], ?_⟩
  rw [k3SwitchedImagGain_minLapEigenvalue_eq_one, hm, hχ, Fintype.card_fin, ha, hθ]
  norm_num

/-- On the connected graph `(K₃, k3SwitchedImagGain)`, `chromaticReImBound k3SwitchedImagGain`
evaluates to `(11 - √41) / 6 < 5 / 6 < 1 = λ₁(Φ)`. -/
theorem k3SwitchedImagGain_not_le_chromaticReImBound :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      chromaticReImBound k3SwitchedImagGain < k3SwitchedImagGain.minLapEigenvalue := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hm : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  have hχ : ((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) = 3 := by
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    norm_num
  obtain ⟨ha, hb⟩ := k3SwitchedImagGain_a_b
  refine ⟨hconn, ?_⟩
  rw [k3SwitchedImagGain_minLapEigenvalue_eq_one, chromaticReImBound_def, hm, hχ,
    Fintype.card_fin, ha, hb]
  have hrad : (3 : ℝ) ^ 2 * (2 / 3 - 1) ^ 2 + 4 * (3 - 1) * (5 / 3 - 1) ^ 2 = 41 / 9 := by
    norm_num
  rw [hrad]
  have hsq : 6 < Real.sqrt (41 / 9) * 3 := by
    have hlt : (36 : ℝ) < (41 / 9) * 9 := by norm_num
    have h2 : Real.sqrt 36 < Real.sqrt ((41 / 9) * 9) := Real.sqrt_lt_sqrt (by norm_num) hlt
    have hsq9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (by norm_num), hsq9] at h2
    exact h2
  have hcast : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast]
  linarith

end ErratumChromatic

/-! ### 4. Triangle `b = c` Sign Counterexample on Signed Diamond `(K₄ - e, φ)` -/

section ErratumTriangleBC

/-- The `4`-vertex diamond graph `K₄ - {2, 3}` on `Fin 4`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `diamondGraph` has decidable adjacency. -/
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- `diamondGraph` is connected. -/
theorem diamondGraph_connected : diamondGraph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, diamondGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable ⟨by decide, by decide⟩
    · exact Adj.reachable ⟨by decide, by decide⟩
    · exact Adj.reachable ⟨by decide, by decide⟩
  exact (h0 u).symm.trans (h0 v)

/-- Signed unit gain on `diamondGraph` assigning `+1` to edge `{0, 2}` and `-1` to all other
four edges, so triangle `(2, 0, 1)` has `cos θ = +1` while `λ₁ = 2 - √2`. -/
noncomputable def diamondGain : diamondGraph.UnitGain where
  toFun u v _ := if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else -1
  symm' u v _ := by
    by_cases h : (v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 0)
    · have h' : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by tauto
      simp [h, h']
    · have h' : ¬ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by tauto
      simp [h, h']

private lemma diamondGain_ofAdj {u v : Fin 4} (h : diamondGraph.Adj u v) :
    diamondGain.ofAdj h = if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else -1 := rfl

private lemma diamondGain_ofAdj_coe {u v : Fin 4} (h : diamondGraph.Adj u v) :
    (diamondGain.ofAdj h : ℂ) = if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else -1 := by
  rw [diamondGain_ofAdj]
  split_ifs <;> simp

private lemma diamondGain_edge_sum (x : Fin 4 → ℂ) :
    (star x ⬝ᵥ (diamondGain.lapMatrix *ᵥ x)).re =
      ‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 1 + x 2‖ ^ 2 +
        ‖x 0 + x 3‖ ^ 2 + ‖x 1 + x 3‖ ^ 2 := by
  rw [diamondGain.re_dotProduct_star_lapMatrix_mulVec x]
  have hterm : ∀ {u v : Fin 4} (h : diamondGraph.Adj u v),
      (if h' : diamondGraph.Adj u v then ‖x u - (diamondGain.ofAdj h' : ℂ) * x v‖ ^ 2 else 0) =
        ‖x u - (diamondGain.ofAdj h : ℂ) * x v‖ ^ 2 := fun h ↦ by simp only [h, ↓reduceDIte]
  have hn : ∀ {u v : Fin 4}, ¬ diamondGraph.Adj u v →
      (if h' : diamondGraph.Adj u v then ‖x u - (diamondGain.ofAdj h' : ℂ) * x v‖ ^ 2 else 0) =
        0 := fun h ↦ by simp only [h, ↓reduceDIte]
  have a01 : diamondGraph.Adj 0 1 := ⟨by decide, by decide⟩
  have a02 : diamondGraph.Adj 0 2 := ⟨by decide, by decide⟩
  have a03 : diamondGraph.Adj 0 3 := ⟨by decide, by decide⟩
  have a12 : diamondGraph.Adj 1 2 := ⟨by decide, by decide⟩
  have a13 : diamondGraph.Adj 1 3 := ⟨by decide, by decide⟩
  have hid :
      (∑ u : Fin 4, ∑ v : Fin 4,
        if h : diamondGraph.Adj u v then ‖x u - (diamondGain.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
      2 * (‖x 0 + x 1‖ ^ 2 + ‖x 0 - x 2‖ ^ 2 + ‖x 1 + x 2‖ ^ 2 +
        ‖x 0 + x 3‖ ^ 2 + ‖x 1 + x 3‖ ^ 2) := by
    simp only [Fin.sum_univ_four]
    rw [hn (fun h ↦ h.1 rfl), hterm a01, hterm a02, hterm a03,
      hterm a01.symm, hn (fun h ↦ h.1 rfl), hterm a12, hterm a13,
      hterm a02.symm, hterm a12.symm, hn (fun h ↦ h.1 rfl), hn (fun h ↦ h.2 (Or.inl ⟨rfl, rfl⟩)),
      hterm a03.symm, hterm a13.symm, hn (fun h ↦ h.2 (Or.inr ⟨rfl, rfl⟩)), hn (fun h ↦ h.1 rfl)]
    rw [diamondGain_ofAdj_coe a01, diamondGain_ofAdj_coe a02, diamondGain_ofAdj_coe a03,
      diamondGain_ofAdj_coe a01.symm, diamondGain_ofAdj_coe a12, diamondGain_ofAdj_coe a13,
      diamondGain_ofAdj_coe a02.symm, diamondGain_ofAdj_coe a12.symm,
      diamondGain_ofAdj_coe a03.symm, diamondGain_ofAdj_coe a13.symm]
    norm_num [sub_neg_eq_add, norm_sub_rev (x 2) (x 0), add_comm (x 1) (x 0),
      add_comm (x 2) (x 1), add_comm (x 3) (x 0), add_comm (x 3) (x 1)]
    ring
  rw [hid]; ring

private lemma diamondGain_three_squares (x : Fin 4 → ℂ) :
    (star x ⬝ᵥ (diamondGain.lapMatrix *ᵥ x)).re -
      (2 - Real.sqrt 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) =
      ‖x 0 + x 1‖ ^ 2 +
        Real.sqrt 2 * ‖x 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-x 0 + x 1)‖ ^ 2 +
        Real.sqrt 2 * ‖x 3 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x 0 + x 1)‖ ^ 2 := by
  rw [diamondGain_edge_sum]
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h01 := norm_sq_add_complex (x 0) (x 1)
  have h02 := norm_sq_sub_complex (x 0) (x 2)
  have h12 := norm_sq_add_complex (x 1) (x 2)
  have h03 := norm_sq_add_complex (x 0) (x 3)
  have h13 := norm_sq_add_complex (x 1) (x 3)
  have hsub2 : ‖x 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-x 0 + x 1)‖ ^ 2 =
      ‖x 2‖ ^ 2 + (1 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 -
          2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)) -
        (2 / Real.sqrt 2) * (((x 0).re * (x 2).re + (x 0).im * (x 2).im) -
          ((x 1).re * (x 2).re + (x 1).im * (x 2).im)) := by
    have heq : x 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-x 0 + x 1) =
        x 2 - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x 0 - x 1) := by ring
    rw [heq, norm_sq_sub_real_mul, norm_sq_sub_complex (x 0) (x 1)]
    simp only [Complex.sub_re, Complex.sub_im, one_div, inv_pow, hsq2]
    ring
  have hsub3 : ‖x 3 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x 0 + x 1)‖ ^ 2 =
      ‖x 3‖ ^ 2 + (1 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 +
          2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)) +
        (2 / Real.sqrt 2) * (((x 0).re * (x 3).re + (x 0).im * (x 3).im) +
          ((x 1).re * (x 3).re + (x 1).im * (x 3).im)) := by
    have heq : x 3 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x 0 + x 1) =
        x 3 - ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-(x 0 + x 1)) := by ring
    rw [heq, norm_sq_sub_real_mul, norm_neg, norm_sq_add_complex (x 0) (x 1)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, one_div, inv_pow,
      hsq2]
    ring
  rw [h01, h02, h12, h03, h13, hsub2, hsub3]
  field_simp [hs0]
  ring

/-- On the connected `4`-vertex signed diamond graph `(diamondGraph, diamondGain)`,
`λ₁(Φ) ≥ 2 - √2`, whereas on the triangle `(2, 0, 1) ∈ triangleTriples diamondGraph`, the
unadjusted `- 2 cos θ_{str}` square-root formula evaluates to `2 - √3 < 2 - √2 ≤ λ₁(Φ)`. -/
theorem diamondGain_not_le_source_triangle_bc :
    diamondGraph.Connected ∧ (2, 0, 1) ∈ triangleTriples diamondGraph ∧
      (1 / 4 : ℝ) * (2 * (diamondGraph.degree 2 : ℝ) + (diamondGraph.degree 0 : ℝ) +
          (diamondGraph.degree 1 : ℝ) - 2 * triangleCosGain diamondGain (2, 0, 1) -
          Real.sqrt ((2 * (diamondGraph.degree 2 : ℝ) - (diamondGraph.degree 0 : ℝ) -
            (diamondGraph.degree 1 : ℝ) - 2 * triangleCosGain diamondGain (2, 0, 1)) ^ 2 + 32)) <
        diamondGain.minLapEigenvalue := by
  have a20 : diamondGraph.Adj 2 0 := ⟨by decide, by decide⟩
  have a21 : diamondGraph.Adj 2 1 := ⟨by decide, by decide⟩
  have a01 : diamondGraph.Adj 0 1 := ⟨by decide, by decide⟩
  have htri : (2, 0, 1) ∈ triangleTriples diamondGraph :=
    (mem_triangleTriples diamondGraph).mpr ⟨a20, a21, a01⟩
  have hcos : triangleCosGain diamondGain (2, 0, 1) = 1 := by
    rw [triangleCosGain_of_adj diamondGain a20 a21 a01,
      diamondGain_ofAdj_coe a20, diamondGain_ofAdj_coe a01, diamondGain_ofAdj_coe a21.symm]
    norm_num
  have hdeg0 : diamondGraph.degree 0 = 3 := by decide
  have hdeg1 : diamondGraph.degree 1 = 3 := by decide
  have hdeg2 : diamondGraph.degree 2 = 2 := by decide
  obtain ⟨x, hx1, hx_eig, -⟩ :=
    diamondGain.isHermitian_lapMatrix.exists_unit_eigenvector_eigenvaluesInc_zero
  rw [← diamondGain.minLapEigenvalue_def] at hx_eig
  have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2 + ‖x.ofLp 3‖ ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hx1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at h
    exact h
  have hLx : diamondGain.lapMatrix *ᵥ x.ofLp = (diamondGain.minLapEigenvalue : ℂ) • x.ofLp := by
    have h := congrArg WithLp.ofLp hx_eig
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] at h
    exact h
  have hray : (star x.ofLp ⬝ᵥ (diamondGain.lapMatrix *ᵥ x.ofLp)).re =
      diamondGain.minLapEigenvalue := by
    rw [hLx, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hdot : (star x.ofLp ⬝ᵥ x.ofLp).re = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Fin.sum_univ_four, Complex.add_re, Complex.ofReal_re]
      exact hnorm_sq
    rw [hdot, mul_one]
  have h3sq := diamondGain_three_squares x.ofLp
  rw [hray, hnorm_sq, mul_one] at h3sq
  have hge : 2 - Real.sqrt 2 ≤ diamondGain.minLapEigenvalue := by
    have hnn : 0 ≤ ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 +
        Real.sqrt 2 * ‖x.ofLp 2 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-x.ofLp 0 + x.ofLp 1)‖ ^ 2 +
        Real.sqrt 2 * ‖x.ofLp 3 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x.ofLp 0 + x.ofLp 1)‖ ^ 2 := by
      positivity
    linarith
  refine ⟨diamondGraph_connected, htri, ?_⟩
  rw [hcos, hdeg0, hdeg1, hdeg2]
  have hrad : (2 * ((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 2 * (1 : ℝ)) ^ 2 + 32 =
      4 ^ 2 * 3 := by norm_num
  have hlin : (2 * ((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) - 2 * (1 : ℝ)) = 8 := by norm_num
  rw [hrad, hlin, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end ErratumTriangleBC

/-! ### 5. Weight-Sign Counterexample for `genTwoDegL` on `(K_{1,3}, -)` -/

section ErratumGenTwoDegL

/-- The `4`-vertex star graph `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def star4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- `star4Graph` has decidable adjacency. -/
instance instDecidableRelStar4GraphAdj : DecidableRel star4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- `star4Graph` is connected. -/
theorem star4Graph_connected : star4Graph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, star4Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
  exact (h0 u).symm.trans (h0 v)

/-- On the connected graph `K_{1,3}`, at `k = 3`, the leaf weights `d_j + l_j^2 - l_j^1` are
negative (`-1`), giving `max_i (d_i + l_i^3) = 12 / 5 < 4 ≤ λ₄(K_{1,3}, -)`. -/
theorem star4Graph_negOne_maxLapEigenvalue_gt_genTwoDegL_three :
    star4Graph.Connected ∧
      (Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (star4Graph.degree i : ℝ) + genTwoDegL star4Graph 3 i) <
        (-1 : star4Graph.UnitGain).maxLapEigenvalue := by
  have hN0 : star4Graph.neighborFinset 0 = {1, 2, 3} := by decide
  have hN1 : star4Graph.neighborFinset 1 = {0} := by decide
  have hN2 : star4Graph.neighborFinset 2 = {0} := by decide
  have hN3 : star4Graph.neighborFinset 3 = {0} := by decide
  have hdeg0 : star4Graph.degree 0 = 3 := by decide
  have hdeg1 : star4Graph.degree 1 = 1 := by decide
  have hdeg2 : star4Graph.degree 2 = 1 := by decide
  have hdeg3 : star4Graph.degree 3 = 1 := by decide
  have hl1_0 : genTwoDegL star4Graph 1 0 = 1 := by
    rw [genTwoDegL_one, avgTwoDegree_def, hN0, hdeg0]
    rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), hdeg1, hdeg2, hdeg3]
    norm_num
  have hl1_1 : genTwoDegL star4Graph 1 1 = 3 := by
    rw [genTwoDegL_one, avgTwoDegree_def, hN1, Finset.sum_singleton, hdeg0, hdeg1]; norm_num
  have hl1_2 : genTwoDegL star4Graph 1 2 = 3 := by
    rw [genTwoDegL_one, avgTwoDegree_def, hN2, Finset.sum_singleton, hdeg0, hdeg2]; norm_num
  have hl1_3 : genTwoDegL star4Graph 1 3 = 3 := by
    rw [genTwoDegL_one, avgTwoDegree_def, hN3, Finset.sum_singleton, hdeg0, hdeg3]; norm_num
  have hl2_0 : genTwoDegL star4Graph 2 0 = 3 := by
    rw [genTwoDegL_add_two, hN0, hdeg0]
    rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      hdeg1, hdeg2, hdeg3, hl1_0, hl1_1, hl1_2, hl1_3]
    norm_num
  have hl2_1 : genTwoDegL star4Graph 2 1 = 1 := by
    rw [genTwoDegL_add_two, hN1, Finset.sum_singleton, hdeg0, hdeg1, hl1_0, hl1_1]; norm_num
  have hl2_2 : genTwoDegL star4Graph 2 2 = 1 := by
    rw [genTwoDegL_add_two, hN2, Finset.sum_singleton, hdeg0, hdeg2, hl1_0, hl1_2]; norm_num
  have hl2_3 : genTwoDegL star4Graph 2 3 = 1 := by
    rw [genTwoDegL_add_two, hN3, Finset.sum_singleton, hdeg0, hdeg3, hl1_0, hl1_3]; norm_num
  have hl3_0 : genTwoDegL star4Graph 3 0 = -3 / 5 := by
    rw [genTwoDegL_add_two, hN0, hdeg0]
    rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      hdeg1, hdeg2, hdeg3, hl1_0, hl1_1, hl1_2, hl1_3, hl2_0, hl2_1, hl2_2, hl2_3]
    norm_num
  have hl3_1 : genTwoDegL star4Graph 3 1 = -5 := by
    rw [genTwoDegL_add_two, hN1, Finset.sum_singleton, hdeg0, hdeg1, hl1_0, hl1_1, hl2_0, hl2_1]
    norm_num
  have hl3_2 : genTwoDegL star4Graph 3 2 = -5 := by
    rw [genTwoDegL_add_two, hN2, Finset.sum_singleton, hdeg0, hdeg2, hl1_0, hl1_2, hl2_0, hl2_2]
    norm_num
  have hl3_3 : genTwoDegL star4Graph 3 3 = -5 := by
    rw [genTwoDegL_add_two, hN3, Finset.sum_singleton, hdeg0, hdeg3, hl1_0, hl1_3, hl2_0, hl2_3]
    norm_num
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ (star4Graph.degree i : ℝ) + genTwoDegL star4Graph 3 i) = 12 / 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · change (star4Graph.degree 0 : ℝ) + genTwoDegL star4Graph 3 0 ≤ 12 / 5
        rw [hdeg0, hl3_0]; norm_num
      · change (star4Graph.degree 1 : ℝ) + genTwoDegL star4Graph 3 1 ≤ 12 / 5
        rw [hdeg1, hl3_1]; norm_num
      · change (star4Graph.degree 2 : ℝ) + genTwoDegL star4Graph 3 2 ≤ 12 / 5
        rw [hdeg2, hl3_2]; norm_num
      · change (star4Graph.degree 3 : ℝ) + genTwoDegL star4Graph 3 3 ≤ 12 / 5
        rw [hdeg3, hl3_3]; norm_num
    · have hle := Finset.le_sup' (fun i ↦ (star4Graph.degree i : ℝ) + genTwoDegL star4Graph 3 i)
        (Finset.mem_univ (0 : Fin 4))
      rw [hdeg0, hl3_0] at hle; linarith
  let v : Fin 4 → ℂ := ![3, 1, 1, 1]
  have hQv : (∑ u : Fin 4, ∑ w : Fin 4,
      if h : star4Graph.Adj u w then
        ‖v u - ((-1 : star4Graph.UnitGain).ofAdj h : ℂ) * v w‖ ^ 2
      else 0) / 2 = 48 := by
    have a01 : star4Graph.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
    have a02 : star4Graph.Adj 0 2 := Or.inl ⟨rfl, by decide⟩
    have a03 : star4Graph.Adj 0 3 := Or.inl ⟨rfl, by decide⟩
    have ht : ∀ {u w : Fin 4} (h : star4Graph.Adj u w),
        (if h' : star4Graph.Adj u w then
            ‖v u - ((-1 : star4Graph.UnitGain).ofAdj h' : ℂ) * v w‖ ^ 2
          else 0) = ‖v u + v w‖ ^ 2 := fun h ↦ by
      simp only [h, ↓reduceDIte, neg_one_ofAdj, Circle.coe_neg,
        Circle.coe_one, neg_mul, one_mul, sub_neg_eq_add]
    have hf : ∀ {u w : Fin 4}, ¬ star4Graph.Adj u w →
        (if h' : star4Graph.Adj u w then
            ‖v u - ((-1 : star4Graph.UnitGain).ofAdj h' : ℂ) * v w‖ ^ 2
          else 0) = 0 := fun h ↦ by simp only [h, ↓reduceDIte]
    simp only [Fin.sum_univ_four]
    rw [hf (by simp [star4Graph]), ht a01, ht a02, ht a03,
      ht a01.symm, hf (by simp [star4Graph]), hf (by simp [star4Graph]), hf (by simp [star4Graph]),
      ht a02.symm, hf (by simp [star4Graph]), hf (by simp [star4Graph]), hf (by simp [star4Graph]),
      ht a03.symm, hf (by simp [star4Graph]), hf (by simp [star4Graph]), hf (by simp [star4Graph])]
    simp [v]
    norm_num
  have hge4 : 4 ≤ (-1 : star4Graph.UnitGain).maxLapEigenvalue := by
    have hray := (-1 : star4Graph.UnitGain).rayleigh_le_maxLapEigenvalue_mul v
    have hsum_norm : (∑ u : Fin 4, ‖v u‖ ^ 2) = 12 := by
      simp [v, Fin.sum_univ_four]; norm_num
    rw [hsum_norm, hQv] at hray
    linarith
  exact ⟨star4Graph_connected, by linarith⟩

end ErratumGenTwoDegL

/-! ### 6. Trace-Variance Equality Condition Counterexample on `(K₃, 1)` -/

section ErratumTraceVariance

/-- On the connected graph `(K₃, 1)`, the trace-variance bound equals `λ₃ = 3` for every `k ≥ 1`,
while the smallest eigenvalue satisfies `λ₁ = 0 ≠ 3 = λ₃`, disproving the claim that equality
requires all `n` eigenvalues to coincide. -/
theorem completeGraph_fin_three_traceVariance_eq_yet_min_ne_max {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      Matrix.traceVarianceBound (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).lapMatrix k =
        (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).maxLapEigenvalue ∧
      (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).isHermitian_lapMatrix.eigenvaluesInc ⟨0, by simp⟩ ≠
        (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).maxLapEigenvalue := by
  have ⟨heq, _, h0, hne⟩ := completeGraph_one_traceVarianceBound_eq_maxLapEigenvalue
    (V := Fin 3) (by simp) hk
  rw [completeGraph_one_maxLapEigenvalue (V := Fin 3) (by simp)]
  exact ⟨SimpleGraph.connected_top,
    by simpa [completeGraph_one_maxLapEigenvalue (V := Fin 3) (by simp)] using heq,
    by simpa using h0.trans_ne hne⟩

end ErratumTraceVariance

end Papers.arxiv_2102_07560
