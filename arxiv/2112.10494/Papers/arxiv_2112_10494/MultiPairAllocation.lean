module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Bahonar, Mohammad Javad
   Omidi, "Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D
   Pairs in One Resource Block", arXiv:2112.10494 (v1), https://arxiv.org/abs/2112.10494, DOI:
   https://doi.org/10.1109/ICEE.2018.8472554. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10494.SystemModel
public import Papers.arxiv_2112_10494.SinglePairAllocation
public import PaperLib.LinearAlgebra.Matrix.SmallGain

/-!
# Multi-Pair Power Allocation and Hyperplane Adjustment (`arXiv:2112.10494v1`)

Formalizes Section IV-C and the multi-pair admission loop step of
Algorithm 1 of Bahonar and Omidi (`arXiv:2112.10494v1`).

## Main declarations

* `multiPairMetric`, `selectNextD2DPair`: metric `m'_j` and greedy maximizer `j*`.
* `rbCueSinr`, `rbD2dSinr`: single-RB multi-pair SINRs with global and singleton bridges.
* `rbD2dPower`, `rbQoSMatrix`, `rbQoSRhs`, `rbMinPower`, `IsRbAdmissible`: `(K + 2)`-dim active-QoS
  system on `Unit ⊕ S`, M-matrix equivalence, Pareto-minimality, subset monotonicity, and singleton
  reduction.
* `hyperplaneSlopeDir`, `hyperplane_adjust_exact`, `hyperplane_adjust_pos_of_nonneg`: tangent
  adjustment preserving active QoS equalities in `T`.
* `multiPair_admissible_witness`, `multiPair_not_mmatrix_counterexample`: `n = 2, m = 3`,
  `S = {0, 1}` non-vacuity and Algorithm 1 admissibility counterexample.

## Source correspondence

Compiled `bare_conf.tex` (`arXiv:2112.10494v1`), before
`\end{document}`, excluding `%`-comments:
* `\eqref{Eqm'j}`–`\eqref{EqMaxMin1}` (lines 371–384): `multiPairMetric`, `selectNextD2DPair`.
* Section IV-C (lines 386–395) & Alg. 1 (lines 346–358): `rbCueSinr`, `rbD2dSinr`, `rbQoSMatrix`,
  `rbQoSRhs`, `rbMinPower`, `IsRbAdmissible`.
* Section IV-C (lines 396–400): `hyperplaneSlopeDir`, `hyperplane_adjust_exact`.
-/

namespace Papers.arxiv_2112_10494

@[expose] public section

open Finset
open scoped Matrix

variable {n m : ℕ}

section Network
variable (net : D2DCellularNetwork n m)

/-! ### 1. Power-Normalized Distance Metric and Greedy Pair Selection -/

section Metric
variable (i : Fin n) (S : Finset (Fin m))

/-- Power-normalized minimum distance metric `m'_j` from CUE `i` and transmitters of `S` to
D2D receiver `j`. -/
noncomputable def multiPairMetric (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) : ℝ :=
  (insert (cueD2dRxDist net i j / pC)
    (S.image fun k ↦ d2dTxRxDist net k j / pD k)).inf' (insert_nonempty _ _) id

theorem multiPairMetric_def (pC : ℝ) (pD : Fin m → ℝ) : multiPairMetric net i S pC pD = fun j ↦
    (insert (cueD2dRxDist net i j / pC)
      (S.image fun k ↦ d2dTxRxDist net k j / pD k)).inf' (insert_nonempty _ _) id := rfl

@[simp, grind =]
theorem multiPairMetric_apply (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) :
    multiPairMetric net i S pC pD j = (insert (cueD2dRxDist net i j / pC)
      (S.image fun k ↦ d2dTxRxDist net k j / pD k)).inf' (insert_nonempty _ _) id := rfl

/-- `multiPairMetric` is bounded above by the power-normalized distance from CUE `i`. -/
theorem multiPairMetric_le_cue (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) :
    multiPairMetric net i S pC pD j ≤ cueD2dRxDist net i j / pC :=
  Finset.inf'_le id (mem_insert_self _ _)

/-- `multiPairMetric` is bounded above by the power-normalized distance from `k ∈ S`. -/
theorem multiPairMetric_le_d2d (pC : ℝ) (pD : Fin m → ℝ) {k : Fin m} (hk : k ∈ S) (j : Fin m) :
    multiPairMetric net i S pC pD j ≤ d2dTxRxDist net k j / pD k :=
  Finset.inf'_le id (mem_insert_of_mem (mem_image_of_mem _ hk))

/-- Lower bound characterization for `multiPairMetric`. -/
theorem le_multiPairMetric_iff (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) (c : ℝ) :
    c ≤ multiPairMetric net i S pC pD j ↔
      c ≤ cueD2dRxDist net i j / pC ∧ ∀ k ∈ S, c ≤ d2dTxRxDist net k j / pD k := by
  rw [multiPairMetric_apply, Finset.le_inf'_iff]; simp

/-- Nonnegativity of `multiPairMetric` when `pC ≥ 0` and `pD k ≥ 0` for `k ∈ S`. -/
theorem multiPairMetric_nonneg {pC : ℝ} {pD : Fin m → ℝ} (hpC : 0 ≤ pC) (hpD : ∀ k ∈ S, 0 ≤ pD k)
    (j : Fin m) : 0 ≤ multiPairMetric net i S pC pD j :=
  (le_multiPairMetric_iff net i S pC pD j 0).mpr ⟨div_nonneg (cueD2dRxDist_nonneg net i j) hpC,
    fun k hk ↦ div_nonneg (d2dTxRxDist_nonneg net k j) (hpD k hk)⟩

end Metric

/-- When `S = ∅`, `multiPairMetric` reduces to `cueD2dRxDist net i j / pC`. -/
theorem multiPairMetric_empty (i : Fin n) (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) :
    multiPairMetric net i ∅ pC pD j = cueD2dRxDist net i j / pC := by simp [multiPairMetric_apply]

section Greedy
variable (i : Fin n) (S : Finset (Fin m))

/-- Deterministic greedy selection of a denied D2D pair `j* ∈ D` maximizing `multiPairMetric`. -/
noncomputable def selectNextD2DPair (pC : ℝ) (pD : Fin m → ℝ) (D : Finset (Fin m))
    (hD : D.Nonempty) : Fin m :=
  Classical.choose (Finset.exists_max_image D (multiPairMetric net i S pC pD) hD)

theorem selectNextD2DPair_def (pC : ℝ) (pD : Fin m → ℝ) (D : Finset (Fin m)) (hD : D.Nonempty) :
    selectNextD2DPair net i S pC pD D hD =
      Classical.choose (Finset.exists_max_image D (multiPairMetric net i S pC pD) hD) := rfl

/-- The selected next D2D pair belongs to `D`. -/
theorem selectNextD2DPair_mem (pC : ℝ) (pD : Fin m → ℝ) (D : Finset (Fin m)) (hD : D.Nonempty) :
    selectNextD2DPair net i S pC pD D hD ∈ D :=
  (Classical.choose_spec (Finset.exists_max_image D (multiPairMetric net i S pC pD) hD)).1

/-- Optimality of `selectNextD2DPair`: every `j ∈ D` has metric `≤` that of `selectNextD2DPair`. -/
theorem le_selectNextD2DPair (pC : ℝ) (pD : Fin m → ℝ) (D : Finset (Fin m)) (hD : D.Nonempty) :
    ∀ j ∈ D, multiPairMetric net i S pC pD j ≤
      multiPairMetric net i S pC pD (selectNextD2DPair net i S pC pD D hD) :=
  (Classical.choose_spec (Finset.exists_max_image D (multiPairMetric net i S pC pD) hD)).2

/-- `selectNextD2DPair` attains the maximum of `multiPairMetric net i S pC pD` on `D`. -/
theorem selectNextD2DPair_isMaxOn (pC : ℝ) (pD : Fin m → ℝ) (D : Finset (Fin m)) (hD : D.Nonempty) :
    IsMaxOn (multiPairMetric net i S pC pD) D (selectNextD2DPair net i S pC pD D hD) :=
  fun _ hj ↦ le_selectNextD2DPair net i S pC pD D hD _ hj

end Greedy

/-! ### 2. Single-RB Multi-Pair SINRs and Global Bridges -/

section SinrDefs
variable (i : Fin n) (S : Finset (Fin m))

/-- Single-RB uplink SINR of CUE `i` sharing its resource block with D2D pairs `S`. -/
noncomputable def rbCueSinr (pC : ℝ) (pD : Fin m → ℝ) : ℝ :=
  (pC * net.gCB i) / ((∑ k ∈ S, pD k * net.hDB k) + totalNoise net)

theorem rbCueSinr_def : rbCueSinr net i S =
    fun pC pD ↦ (pC * net.gCB i) / ((∑ k ∈ S, pD k * net.hDB k) + totalNoise net) := rfl

@[simp, grind =]
theorem rbCueSinr_apply (pC : ℝ) (pD : Fin m → ℝ) : rbCueSinr net i S pC pD =
    (pC * net.gCB i) / ((∑ k ∈ S, pD k * net.hDB k) + totalNoise net) := rfl

/-- Single-RB direct-link SINR of D2D pair `j` sharing CUE `i`'s resource block with `S`. -/
noncomputable def rbD2dSinr (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) : ℝ :=
  (pD j * net.gD j) /
    (pC * net.hCD i j + (∑ k ∈ S.erase j, pD k * net.hDD k j) + totalNoise net)

theorem rbD2dSinr_def : rbD2dSinr net i S = fun pC pD j ↦ (pD j * net.gD j) /
    (pC * net.hCD i j + (∑ k ∈ S.erase j, pD k * net.hDD k j) + totalNoise net) := rfl

@[simp, grind =]
theorem rbD2dSinr_apply (pC : ℝ) (pD : Fin m → ℝ) (j : Fin m) : rbD2dSinr net i S pC pD j =
    (pD j * net.gD j) /
      (pC * net.hCD i j + (∑ k ∈ S.erase j, pD k * net.hDD k j) + totalNoise net) := rfl

end SinrDefs

/-- Strict positivity of the denominator of `rbCueSinr` for nonnegative D2D powers on `S`. -/
theorem rbCueSinr_denom_pos [IsWellPosed net] (S : Finset (Fin m)) {pD : Fin m → ℝ}
    (hpD : ∀ k ∈ S, 0 ≤ pD k) : 0 < (∑ k ∈ S, pD k * net.hDB k) + totalNoise net :=
  add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpD k hk) (IsWellPosed.hDB_nonneg k))
    (totalNoise_pos net)

/-- Strict positivity of the denominator of `rbD2dSinr` for nonnegative powers. -/
theorem rbD2dSinr_denom_pos [IsWellPosed net] (i : Fin n) (S : Finset (Fin m)) {pC : ℝ}
    {pD : Fin m → ℝ} (hpC : 0 ≤ pC) (hpD : ∀ k ∈ S, 0 ≤ pD k) (j : Fin m) :
    0 < pC * net.hCD i j + (∑ k ∈ S.erase j, pD k * net.hDD k j) + totalNoise net :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hpC (IsWellPosed.hCD_nonneg i j))
    (Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hpD k (mem_of_mem_erase hk)) (IsWellPosed.hDD_nonneg k j))) (totalNoise_pos net)

/-- Nonnegativity of `rbCueSinr` under nonnegative transmit powers. -/
theorem rbCueSinr_nonneg [IsWellPosed net] (i : Fin n) (S : Finset (Fin m)) {pC : ℝ}
    {pD : Fin m → ℝ} (hpC : 0 ≤ pC) (hpD : ∀ k ∈ S, 0 ≤ pD k) : 0 ≤ rbCueSinr net i S pC pD :=
  div_nonneg (mul_nonneg hpC (IsWellPosed.gCB_pos i).le) (rbCueSinr_denom_pos net S hpD).le

/-- Nonnegativity of `rbD2dSinr` under nonnegative transmit powers. -/
theorem rbD2dSinr_nonneg [IsWellPosed net] (i : Fin n) (S : Finset (Fin m)) {pC : ℝ}
    {pD : Fin m → ℝ} (hpC : 0 ≤ pC) (hpD : ∀ k ∈ S, 0 ≤ pD k) {j : Fin m} (hpDj : 0 ≤ pD j) :
    0 ≤ rbD2dSinr net i S pC pD j :=
  div_nonneg (mul_nonneg hpDj (IsWellPosed.gD_pos j).le) (rbD2dSinr_denom_pos net i S hpC hpD j).le

/-- Under a valid reuse matrix, `rbCueSinr` on `S = {k | ρ i k = 1}` equals `cueSinr`. -/
theorem rbCueSinr_eq_cueSinr (p : PowerAllocation n m) {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (i : Fin n) : rbCueSinr net i (Finset.univ.filter fun k ↦ ρ i k = 1) (p.pC i) p.pD =
      cueSinr net p ρ i := by rw [rbCueSinr_apply, cueSinr_eq_single_rb net p hρ i]

/-- Under a valid reuse matrix with `ρ i j = 1`, `rbD2dSinr` equals `d2dSinr`. -/
theorem rbD2dSinr_eq_d2dSinr (p : PowerAllocation n m) {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    {i : Fin n} {j : Fin m} (hij : ρ i j = 1) :
    rbD2dSinr net i (Finset.univ.filter fun k ↦ ρ i k = 1) (p.pC i) p.pD j =
      d2dSinr net p ρ j := by rw [rbD2dSinr_apply, d2dSinr_eq_single_rb net p hρ hij]

/-- Singleton reduction for `rbCueSinr`. -/
theorem rbCueSinr_singleton (i : Fin n) (j : Fin m) (pC : ℝ) (pD : Fin m → ℝ) :
    rbCueSinr net i {j} pC pD = singlePairCueSinr net i j pC (pD j) := by
  rw [rbCueSinr_apply, Finset.sum_singleton, singlePairCueSinr_apply]

/-- Singleton reduction for `rbD2dSinr`. -/
theorem rbD2dSinr_singleton (i : Fin n) (j : Fin m) (pC : ℝ) (pD : Fin m → ℝ) :
    rbD2dSinr net i {j} pC pD j = singlePairD2dSinr net i j pC (pD j) := by
  rw [rbD2dSinr_apply, Finset.erase_singleton, Finset.sum_empty, add_zero, singlePairD2dSinr_apply]

end Network

/-! ### 3. `(K + 2)`-Dimensional Active-QoS Linear System and M-Matrix Analysis -/

/-- Extension of `x : (Unit ⊕ S) → ℝ` to `Fin m`, assigning `0` outside `S`. -/
def rbD2dPower (S : Finset (Fin m)) (x : (Unit ⊕ S) → ℝ) (k : Fin m) : ℝ :=
  if hk : k ∈ S then x (Sum.inr ⟨k, hk⟩) else 0

theorem rbD2dPower_def (S : Finset (Fin m)) (x : (Unit ⊕ S) → ℝ) :
    rbD2dPower S x = fun k ↦ if hk : k ∈ S then x (Sum.inr ⟨k, hk⟩) else 0 := rfl

@[simp, grind =]
theorem rbD2dPower_apply (S : Finset (Fin m)) (x : (Unit ⊕ S) → ℝ) (k : Fin m) :
    rbD2dPower S x k = if hk : k ∈ S then x (Sum.inr ⟨k, hk⟩) else 0 := rfl

/-- On active indices `k ∈ S`, `rbD2dPower S x k` recovers `x (Sum.inr ⟨k, hk⟩)`. -/
theorem rbD2dPower_of_mem {S : Finset (Fin m)} (x : (Unit ⊕ S) → ℝ) {k : Fin m} (hk : k ∈ S) :
    rbD2dPower S x k = x (Sum.inr ⟨k, hk⟩) := dite_eq_left hk

/-- On inactive indices `k ∉ S`, `rbD2dPower S x k` vanishes. -/
theorem rbD2dPower_of_notMem {S : Finset (Fin m)} (x : (Unit ⊕ S) → ℝ) {k : Fin m} (hk : k ∉ S) :
    rbD2dPower S x k = 0 := dite_eq_right hk

/-- Nonnegativity of `rbD2dPower S x` whenever `x` is entrywise nonnegative. -/
theorem rbD2dPower_nonneg {S : Finset (Fin m)} {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u)
    (k : Fin m) : 0 ≤ rbD2dPower S x k := by
  rw [rbD2dPower_apply]; split_ifs <;> [exact hx _; exact le_rfl]

private lemma inv_nonneg_of_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix) : M⁻¹.IsEntrywiseNonneg := by
  obtain ⟨α, N, _, hN, hρ, hEq⟩ := Matrix.isNonsingularMMatrix_iff.mp hM
  rw [hEq]; exact Matrix.inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ

private lemma inv_mulVec_pos_of_isUnit_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hu : IsUnit M) (hinv : M⁻¹.IsEntrywiseNonneg) {b : ι → ℝ}
    (hb : ∀ u, 0 < b u) (u : ι) : 0 < (M⁻¹ *ᵥ b) u := by
  have hdet : M⁻¹.det ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 : (M * M⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rwa [Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu), Matrix.det_one] at h1
  obtain ⟨v, hv⟩ : ∃ v : ι, M⁻¹ u v ≠ 0 := by
    by_contra hall; push Not at hall; exact hdet (Matrix.det_eq_zero_of_row_eq_zero u hall)
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (hinv.apply u w) (hb w).le)
    ⟨v, Finset.mem_univ v, mul_pos (lt_of_le_of_ne (hinv.apply u v) hv.symm) (hb v)⟩

private lemma isNonsingularMMatrix_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {e : κ → ι} (he : Function.Injective e) : (M.submatrix e e).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hM.isZMatrix.submatrix_of_injective he, hM.isPMatrix.submatrix_injective he⟩

private lemma isNonsingularMMatrix_of_isZMatrix_of_pos_mulVec_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) {v : ι → ℝ} (hv : ∀ u, 0 < v u)
    (hMv : ∀ u, 0 < (M *ᵥ v) u) : M.IsNonsingularMMatrix := by
  let α : ℝ := 1 + ∑ u : ι, max (M u u) 0
  have hα_pos : 0 < α := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun u _ ↦ le_max_right (M u u) 0]
  let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - M
  have hN : N.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun r c ↦ by
    change 0 ≤ α * (1 : Matrix ι ι ℝ) r c - M r c
    by_cases hrc : r = c
    · subst hrc; rw [Matrix.one_apply_eq, mul_one]
      have := (le_max_left (M r r) 0).trans <| Finset.single_le_sum
        (fun w _ ↦ le_max_right (M w w) 0) (Finset.mem_univ r)
      linarith
    · rw [Matrix.one_apply_ne hrc, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hrc
  have hNv : ∀ u, (N *ᵥ v) u < α * v u := fun u ↦ by
    have : (N *ᵥ v) u = α * v u - (M *ᵥ v) u := by
      simp [N, Matrix.sub_mulVec, Matrix.smul_mulVec]
    linarith [hMv u]
  exact Matrix.isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN,
    Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hN hα_pos hv hNv, by simp [N]⟩

section FixedRB
variable (net : D2DCellularNetwork n m) (i : Fin n) (S : Finset (Fin m))

/-- Coefficient matrix of the `(K + 2)`-dimensional active-QoS linear system on `Unit ⊕ S`. -/
noncomputable def rbQoSMatrix : Matrix (Unit ⊕ S) (Unit ⊕ S) ℝ :=
  Matrix.of <| Sum.elim
    (fun _ ↦ Sum.elim (fun _ ↦ net.gCB i) (fun k ↦ -net.gammaCMin i * net.hDB k.1))
    (fun j ↦ Sum.elim (fun _ ↦ -net.gammaDMin j.1 * net.hCD i j.1)
      (fun k ↦ if j = k then net.gD j.1 else -net.gammaDMin j.1 * net.hDD k.1 j.1))

theorem rbQoSMatrix_def : rbQoSMatrix net i S = Matrix.of (Sum.elim
    (fun _ ↦ Sum.elim (fun _ ↦ net.gCB i) (fun k ↦ -net.gammaCMin i * net.hDB k.1))
    (fun j ↦ Sum.elim (fun _ ↦ -net.gammaDMin j.1 * net.hCD i j.1)
      (fun k ↦ if j = k then net.gD j.1 else -net.gammaDMin j.1 * net.hDD k.1 j.1))) := rfl

@[simp, grind =]
theorem rbQoSMatrix_apply (r c : Unit ⊕ S) : rbQoSMatrix net i S r c = Sum.elim
    (fun _ ↦ Sum.elim (fun _ ↦ net.gCB i) (fun k ↦ -net.gammaCMin i * net.hDB k.1))
    (fun j ↦ Sum.elim (fun _ ↦ -net.gammaDMin j.1 * net.hCD i j.1)
      (fun k ↦ if j = k then net.gD j.1 else -net.gammaDMin j.1 * net.hDD k.1 j.1)) r c := rfl

/-- Right-hand side noise-weighted SINR target vector of the active-QoS linear system. -/
noncomputable def rbQoSRhs : (Unit ⊕ S) → ℝ :=
  Sum.elim (fun _ ↦ net.gammaCMin i * totalNoise net)
    (fun j ↦ net.gammaDMin j.1 * totalNoise net)

theorem rbQoSRhs_def : rbQoSRhs net i S = Sum.elim (fun _ ↦ net.gammaCMin i * totalNoise net)
    (fun j ↦ net.gammaDMin j.1 * totalNoise net) := rfl

@[simp, grind =]
theorem rbQoSRhs_apply_inl :
    rbQoSRhs net i S (Sum.inl ()) = net.gammaCMin i * totalNoise net := rfl

@[simp, grind =]
theorem rbQoSRhs_apply_inr (j : S) :
    rbQoSRhs net i S (Sum.inr j) = net.gammaDMin j.1 * totalNoise net := rfl

/-- Minimum QoS-guaranteeing power vector `(rbQoSMatrix net i S)⁻¹ *ᵥ rbQoSRhs net i S`. -/
noncomputable def rbMinPower : (Unit ⊕ S) → ℝ := (rbQoSMatrix net i S)⁻¹ *ᵥ rbQoSRhs net i S

theorem rbMinPower_def : rbMinPower net i S = (rbQoSMatrix net i S)⁻¹ *ᵥ rbQoSRhs net i S := rfl

@[simp, grind =]
theorem rbMinPower_apply (u : Unit ⊕ S) :
    rbMinPower net i S u = ((rbQoSMatrix net i S)⁻¹ *ᵥ rbQoSRhs net i S) u := rfl

/-- Admissibility predicate for admitting D2D set `S` onto CUE `i`'s resource block. -/
def IsRbAdmissible : Prop :=
  (rbQoSMatrix net i S).IsNonsingularMMatrix ∧
    rbMinPower net i S (Sum.inl ()) ≤ net.pCMax ∧
    ∀ j : S, rbMinPower net i S (Sum.inr j) ≤ net.pDMax

theorem isRbAdmissible_def : IsRbAdmissible net i S = ((rbQoSMatrix net i S).IsNonsingularMMatrix ∧
    rbMinPower net i S (Sum.inl ()) ≤ net.pCMax ∧
    ∀ j : S, rbMinPower net i S (Sum.inr j) ≤ net.pDMax) := rfl

@[simp, grind =]
theorem isRbAdmissible_iff : IsRbAdmissible net i S ↔ (rbQoSMatrix net i S).IsNonsingularMMatrix ∧
    rbMinPower net i S (Sum.inl ()) ≤ net.pCMax ∧
    ∀ j : S, rbMinPower net i S (Sum.inr j) ≤ net.pDMax := Iff.rfl

/-- Whenever `rbQoSMatrix` is a nonsingular M-matrix, `rbMinPower` solves
`rbQoSMatrix net i S *ᵥ rbMinPower net i S = rbQoSRhs net i S`. -/
theorem rbMinPower_mulVec_eq (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) :
    rbQoSMatrix net i S *ᵥ rbMinPower net i S = rbQoSRhs net i S := by
  rw [rbMinPower_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec]

private lemma rbMinPower_le_of_mulVec_ge (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {x : (Unit ⊕ S) → ℝ} (hmul : ∀ v, rbQoSRhs net i S v ≤ (rbQoSMatrix net i S *ᵥ x) v)
    (u : Unit ⊕ S) : rbMinPower net i S u ≤ x u := by
  calc rbMinPower net i S u = ((rbQoSMatrix net i S)⁻¹ *ᵥ rbQoSRhs net i S) u := rfl
    _ ≤ ((rbQoSMatrix net i S)⁻¹ *ᵥ (rbQoSMatrix net i S *ᵥ x)) u := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (hmul v) ((inv_nonneg_of_isNonsingularMMatrix hM).apply u v)
    _ = x u := by rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec]

private lemma rbQoSMatrix_mulVec_inl_eq (x : (Unit ⊕ S) → ℝ) :
    (rbQoSMatrix net i S *ᵥ x) (Sum.inl ()) =
      x (Sum.inl ()) * net.gCB i - net.gammaCMin i * ∑ k ∈ S, rbD2dPower S x k * net.hDB k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [PUnit.default_eq_unit, rbQoSMatrix_apply, Sum.elim_inl, Sum.elim_inr]
  have hsum : (∑ k : S, -net.gammaCMin i * net.hDB k.1 * x (Sum.inr k)) =
      -net.gammaCMin i * ∑ k ∈ S, rbD2dPower S x k * net.hDB k := by
    rw [← Finset.sum_coe_sort S (fun k ↦ rbD2dPower S x k * net.hDB k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [rbD2dPower_of_mem x k.2]; ring
  rw [hsum]; ring

private lemma rbQoSMatrix_mulVec_inr_eq (x : (Unit ⊕ S) → ℝ) (j : S) :
    (rbQoSMatrix net i S *ᵥ x) (Sum.inr j) = x (Sum.inr j) * net.gD j.1 - net.gammaDMin j.1 *
      (x (Sum.inl ()) * net.hCD i j.1 + ∑ k ∈ S.erase j.1, rbD2dPower S x k * net.hDD k j.1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [PUnit.default_eq_unit, rbQoSMatrix_apply, Sum.elim_inr, Sum.elim_inl, ↓reduceIte]
  have h1 : (∑ k ∈ Finset.univ.erase j,
      (if j = k then net.gD j.1 else -net.gammaDMin j.1 * net.hDD k.1 j.1) * x (Sum.inr k)) =
      -net.gammaDMin j.1 * ∑ k ∈ S.erase j.1, rbD2dPower S x k * net.hDD k j.1 := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (mem_erase.mp hk).1, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, mem_of_mem_erase hk⟩, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp hk).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      fun k hk ↦ ?_
    rw [ite_eq_right (mem_erase.mp hk).1.symm, rbD2dPower_of_mem x k.2]; ring
  rw [h1]; ring

private lemma rbCueSinr_rbD2dPower_elim (pC : ℝ) (pD : Fin m → ℝ) :
    rbCueSinr net i S pC (rbD2dPower S (Sum.elim (fun _ ↦ pC) (fun j ↦ pD j.1))) =
      rbCueSinr net i S pC pD := by
  rw [rbCueSinr_apply, rbCueSinr_apply]; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by rw [rbD2dPower_of_mem _ hk]; rfl

private lemma rbD2dSinr_rbD2dPower_elim (pC : ℝ) (pD : Fin m → ℝ) {j : Fin m} (hj : j ∈ S) :
    rbD2dSinr net i S pC (rbD2dPower S (Sum.elim (fun _ ↦ pC) (fun k ↦ pD k.1))) j =
      rbD2dSinr net i S pC pD j := by
  rw [rbD2dSinr_apply, rbD2dSinr_apply, rbD2dPower_of_mem _ hj]; congr 3
  exact Finset.sum_congr rfl fun k hk ↦ by rw [rbD2dPower_of_mem _ (mem_of_mem_erase hk)]; rfl

end FixedRB

section WellPosedRB
variable (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n) (S : Finset (Fin m))

/-- Every coordinate of `rbQoSRhs` is strictly positive in a well-posed network. -/
theorem rbQoSRhs_pos (u : Unit ⊕ S) : 0 < rbQoSRhs net i S u := by
  rcases u with ⟨⟩ | j
  · exact mul_pos (IsWellPosed.gammaCMin_pos i) (totalNoise_pos net)
  · exact mul_pos (IsWellPosed.gammaDMin_pos j.1) (totalNoise_pos net)

/-- Every diagonal entry of `rbQoSMatrix` is strictly positive in a well-posed network. -/
theorem rbQoSMatrix_diag_pos (u : Unit ⊕ S) : 0 < rbQoSMatrix net i S u u := by
  rcases u with ⟨⟩ | j <;> simp [rbQoSMatrix_apply, IsWellPosed.gCB_pos, IsWellPosed.gD_pos]

/-- In any well-posed network, `rbQoSMatrix net i S` is a real Z-matrix. -/
theorem rbQoSMatrix_isZMatrix : (rbQoSMatrix net i S).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; rintro (⟨⟩ | j) (⟨⟩ | k) hrc
  · exact absurd rfl hrc
  · simp [rbQoSMatrix_apply, mul_nonneg (IsWellPosed.gammaCMin_pos i).le (IsWellPosed.hDB_nonneg _)]
  · simp [rbQoSMatrix_apply,
      mul_nonneg (IsWellPosed.gammaDMin_pos j.1).le (IsWellPosed.hCD_nonneg i j.1)]
  · rw [rbQoSMatrix_apply, Sum.elim_inr, Sum.elim_inr, ite_eq_right fun h ↦ hrc (congrArg _ h),
      neg_mul, neg_nonpos]
    exact mul_nonneg (IsWellPosed.gammaDMin_pos j.1).le (IsWellPosed.hDD_nonneg k.1 j.1)

/-- Equivalence between `rbQoSRhs ≤ rbQoSMatrix *ᵥ x` and single-RB SINR inequalities. -/
theorem rbQoSMatrix_mulVec_ge_iff_sinr {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u) :
    (∀ u, rbQoSRhs net i S u ≤ (rbQoSMatrix net i S *ᵥ x) u) ↔
      net.gammaCMin i ≤ rbCueSinr net i S (x (Sum.inl ())) (rbD2dPower S x) ∧
      ∀ j : S, net.gammaDMin j.1 ≤ rbD2dSinr net i S (x (Sum.inl ())) (rbD2dPower S x) j.1 := by
  have hpD : ∀ k ∈ S, 0 ≤ rbD2dPower S x k := fun k _ ↦ rbD2dPower_nonneg hx k
  rw [Sum.forall, Unique.forall_iff, rbQoSRhs_apply_inl, rbQoSMatrix_mulVec_inl_eq,
    rbCueSinr_apply, le_div_iff₀ (rbCueSinr_denom_pos net S hpD)]
  refine and_congr (by constructor <;> intro h <;> linarith) (forall_congr' fun j ↦ ?_)
  rw [rbQoSRhs_apply_inr, rbQoSMatrix_mulVec_inr_eq, rbD2dSinr_apply, rbD2dPower_of_mem x j.2,
    le_div_iff₀ (rbD2dSinr_denom_pos net i S (hx (Sum.inl ())) hpD j.1)]
  constructor <;> intro h <;> linarith

/-- Equivalence between `rbQoSMatrix *ᵥ x = rbQoSRhs` and exact single-RB SINR equalities. -/
theorem rbQoSMatrix_mulVec_eq_iff_sinr {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u) :
    rbQoSMatrix net i S *ᵥ x = rbQoSRhs net i S ↔
      rbCueSinr net i S (x (Sum.inl ())) (rbD2dPower S x) = net.gammaCMin i ∧
      ∀ j : S, rbD2dSinr net i S (x (Sum.inl ())) (rbD2dPower S x) j.1 = net.gammaDMin j.1 := by
  have hpD : ∀ k ∈ S, 0 ≤ rbD2dPower S x k := fun k _ ↦ rbD2dPower_nonneg hx k
  rw [funext_iff, Sum.forall, Unique.forall_iff, rbQoSRhs_apply_inl, rbQoSMatrix_mulVec_inl_eq,
    rbCueSinr_apply, div_eq_iff (rbCueSinr_denom_pos net S hpD).ne']
  refine and_congr (by constructor <;> intro h <;> linarith) (forall_congr' fun j ↦ ?_)
  rw [rbQoSRhs_apply_inr, rbQoSMatrix_mulVec_inr_eq, rbD2dSinr_apply, rbD2dPower_of_mem x j.2,
    div_eq_iff (rbD2dSinr_denom_pos net i S (hx (Sum.inl ())) hpD j.1).ne']
  constructor <;> intro h <;> linarith

/-- Every coordinate of `rbMinPower` is strictly positive when `rbQoSMatrix` is a nonsingular
M-matrix. -/
theorem rbMinPower_pos_of_isNonsingularMMatrix (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    (u : Unit ⊕ S) : 0 < rbMinPower net i S u :=
  inv_mulVec_pos_of_isUnit_inv_nonneg hM.isUnit (inv_nonneg_of_isNonsingularMMatrix hM)
    (rbQoSRhs_pos net i S) u

/-- Whenever `rbQoSMatrix` is a nonsingular M-matrix, `rbMinPower` achieves exact SINR equality. -/
theorem rbMinPower_sinr_eq (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) :
    rbCueSinr net i S (rbMinPower net i S (Sum.inl ())) (rbD2dPower S (rbMinPower net i S)) =
      net.gammaCMin i ∧
    ∀ j ∈ S,
      rbD2dSinr net i S (rbMinPower net i S (Sum.inl ())) (rbD2dPower S (rbMinPower net i S)) j =
        net.gammaDMin j := by
  obtain ⟨hc, hd⟩ := (rbQoSMatrix_mulVec_eq_iff_sinr net i S
    (fun u ↦ (rbMinPower_pos_of_isNonsingularMMatrix net i S hM u).le)).mp
    (rbMinPower_mulVec_eq net i S hM)
  exact ⟨hc, fun j hj ↦ hd ⟨j, hj⟩⟩

/-- Nonnegative single-RB QoS feasibility holds iff `rbQoSMatrix net i S` is a nonsingular
M-matrix. -/
theorem exists_nonneg_rbQoS_iff_isNonsingularMMatrix :
    (∃ pC : ℝ, ∃ pD : Fin m → ℝ,
      0 ≤ pC ∧ (∀ j ∈ S, 0 ≤ pD j) ∧ net.gammaCMin i ≤ rbCueSinr net i S pC pD ∧
      ∀ j ∈ S, net.gammaDMin j ≤ rbD2dSinr net i S pC pD j) ↔
    (rbQoSMatrix net i S).IsNonsingularMMatrix := by
  constructor
  · rintro ⟨pC, pD, hpC, hpD, hc, hd⟩
    let x : (Unit ⊕ S) → ℝ := Sum.elim (fun _ ↦ pC) (fun j ↦ pD j.1)
    have hx : ∀ u, 0 ≤ x u := by rintro (⟨⟩ | j); exacts [hpC, hpD j.1 j.2]
    have hmul := (rbQoSMatrix_mulVec_ge_iff_sinr net i S hx).mpr
      ⟨by simpa [x, rbCueSinr_rbD2dPower_elim] using hc,
        fun j ↦ by simpa [x, rbD2dSinr_rbD2dPower_elim net i S pC pD j.2] using hd j.1 j.2⟩
    have hZ := rbQoSMatrix_isZMatrix net i S
    refine isNonsingularMMatrix_of_isZMatrix_of_pos_mulVec_pos hZ (fun u ↦ ?_)
      (fun u ↦ (rbQoSRhs_pos net i S u).trans_le (hmul u))
    have hge := (rbQoSRhs_pos net i S u).trans_le (hmul u)
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hge
    have hoff : ∑ v ∈ Finset.univ.erase u, rbQoSMatrix net i S u v * x v ≤ 0 :=
      Finset.sum_nonpos fun v hv ↦ mul_nonpos_of_nonpos_of_nonneg
        (hZ.offDiag_nonpos (mem_erase.mp hv).1.symm) (hx v)
    exact pos_of_mul_pos_right (by linarith) (rbQoSMatrix_diag_pos net i S u).le
  · intro hM; obtain ⟨hc, hd⟩ := rbMinPower_sinr_eq net i S hM
    exact ⟨rbMinPower net i S (Sum.inl ()), rbD2dPower S (rbMinPower net i S),
      (rbMinPower_pos_of_isNonsingularMMatrix net i S hM _).le, fun j _ ↦ rbD2dPower_nonneg
        (fun u ↦ (rbMinPower_pos_of_isNonsingularMMatrix net i S hM u).le) j,
      hc.ge, fun j hj ↦ (hd j hj).ge⟩

/-- **Pareto-minimality of `rbMinPower`**: any nonnegative QoS-satisfying vector dominates
`rbMinPower` componentwise. -/
theorem rbMinPower_le_of_qos {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u)
    (hc : net.gammaCMin i ≤ rbCueSinr net i S (x (Sum.inl ())) (rbD2dPower S x))
    (hd : ∀ j : S, net.gammaDMin j.1 ≤ rbD2dSinr net i S (x (Sum.inl ())) (rbD2dPower S x) j.1)
    (u : Unit ⊕ S) : rbMinPower net i S u ≤ x u :=
  rbMinPower_le_of_mulVec_ge net i S ((exists_nonneg_rbQoS_iff_isNonsingularMMatrix net i S).mp
    ⟨x (Sum.inl ()), rbD2dPower S x, hx _, fun k _ ↦ rbD2dPower_nonneg hx k, hc,
      fun j hj ↦ hd ⟨j, hj⟩⟩) ((rbQoSMatrix_mulVec_ge_iff_sinr net i S hx).mpr ⟨hc, hd⟩) u

/-- Exact characterization of box-bounded single-RB QoS feasibility. -/
theorem exists_feasible_rbPower_iff :
    (∃ pC : ℝ, ∃ pD : Fin m → ℝ,
      0 ≤ pC ∧ pC ≤ net.pCMax ∧ (∀ j ∈ S, 0 ≤ pD j ∧ pD j ≤ net.pDMax) ∧
      net.gammaCMin i ≤ rbCueSinr net i S pC pD ∧
      ∀ j ∈ S, net.gammaDMin j ≤ rbD2dSinr net i S pC pD j) ↔ IsRbAdmissible net i S := by
  constructor
  · rintro ⟨pC, pD, hpC0, hpCMax, hpD, hc, hd⟩
    have hM := (exists_nonneg_rbQoS_iff_isNonsingularMMatrix net i S).mp
      ⟨pC, pD, hpC0, fun j hj ↦ (hpD j hj).1, hc, hd⟩
    let x : (Unit ⊕ S) → ℝ := Sum.elim (fun _ ↦ pC) (fun j ↦ pD j.1)
    have hle := rbMinPower_le_of_qos net i S (x := x)
      (fun u ↦ by rcases u with ⟨⟩ | j; exacts [hpC0, (hpD j.1 j.2).1])
      (by simpa [x, rbCueSinr_rbD2dPower_elim] using hc)
      (fun j ↦ by simpa [x, rbD2dSinr_rbD2dPower_elim net i S pC pD j.2] using hd j.1 j.2)
    exact ⟨hM, (hle (Sum.inl ())).trans hpCMax, fun j ↦ (hle (Sum.inr j)).trans (hpD j.1 j.2).2⟩
  · rintro ⟨hM, hcMax, hdMax⟩; obtain ⟨hc, hd⟩ := rbMinPower_sinr_eq net i S hM
    refine ⟨rbMinPower net i S (Sum.inl ()), rbD2dPower S (rbMinPower net i S),
      (rbMinPower_pos_of_isNonsingularMMatrix net i S hM _).le, hcMax, fun j hj ↦ ?_,
      hc.ge, fun j hj ↦ (hd j hj).ge⟩
    rw [rbD2dPower_of_mem _ hj]
    exact ⟨(rbMinPower_pos_of_isNonsingularMMatrix net i S hM (Sum.inr ⟨j, hj⟩)).le, hdMax ⟨j, hj⟩⟩

end WellPosedRB

/-- Monotonicity of `rbMinPower` and M-matrix status under subset inclusion `S₁ ⊆ S₂`. -/
theorem rbMinPower_le_of_subset (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n)
    {S₁ S₂ : Finset (Fin m)} (hsub : S₁ ⊆ S₂) (hM₂ : (rbQoSMatrix net i S₂).IsNonsingularMMatrix) :
    (rbQoSMatrix net i S₁).IsNonsingularMMatrix ∧
    rbMinPower net i S₁ (Sum.inl ()) ≤ rbMinPower net i S₂ (Sum.inl ()) ∧
    ∀ j : S₁, rbMinPower net i S₁ (Sum.inr j) ≤ rbMinPower net i S₂ (Sum.inr ⟨j.1, hsub j.2⟩) := by
  let ι₂ : Unit ⊕ S₁ → Unit ⊕ S₂ := Sum.map id (fun j ↦ ⟨j.1, hsub j.2⟩)
  have hι₂ : Function.Injective ι₂ := Sum.map_injective.mpr ⟨Function.injective_id,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S₂ → Fin m) h)⟩
  have hsubM : (rbQoSMatrix net i S₂).submatrix ι₂ ι₂ = rbQoSMatrix net i S₁ := by
    ext (⟨⟩ | j) (⟨⟩ | k) <;> simp only [Matrix.submatrix_apply, ι₂, Sum.map_inl, Sum.map_inr,
      id_eq, rbQoSMatrix_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, show (⟨j.1, hsub j.2⟩ : S₂) ≠ ⟨k.1, hsub k.2⟩ from fun h ↦
        hjk (Subtype.ext (congrArg (Subtype.val : S₂ → Fin m) h))]
  have hM₁ := hsubM ▸ isNonsingularMMatrix_submatrix hM₂ hι₂
  let p₂ := rbMinPower net i S₂
  have hmul₁ : ∀ u, rbQoSRhs net i S₁ u ≤ (rbQoSMatrix net i S₁ *ᵥ (fun u ↦ p₂ (ι₂ u))) u := by
    intro u; have heq := congrFun (rbMinPower_mulVec_eq net i S₂ hM₂) (ι₂ u)
    have hrhs : rbQoSRhs net i S₁ u = rbQoSRhs net i S₂ (ι₂ u) := by rcases u with ⟨⟩ | j <;> rfl
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl (Finset.univ.image ι₂)] at heq
    have hsum1 : ∑ v ∈ Finset.univ.image ι₂, rbQoSMatrix net i S₂ (ι₂ u) v * p₂ v =
        (rbQoSMatrix net i S₁ *ᵥ (fun u ↦ p₂ (ι₂ u))) u := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hι₂ h), Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [show rbQoSMatrix net i S₁ u v = rbQoSMatrix net i S₂ (ι₂ u) (ι₂ v) from
          congrFun (congrFun hsubM.symm u) v]
    have hsum2 : ∑ v ∈ (Finset.univ.image ι₂)ᶜ, rbQoSMatrix net i S₂ (ι₂ u) v * p₂ v ≤ 0 :=
      Finset.sum_nonpos fun v hv ↦ mul_nonpos_of_nonpos_of_nonneg
        ((rbQoSMatrix_isZMatrix net i S₂).offDiag_nonpos fun h ↦
          Finset.mem_compl.mp hv (h ▸ Finset.mem_image_of_mem ι₂ (Finset.mem_univ u)))
        (rbMinPower_pos_of_isNonsingularMMatrix net i S₂ hM₂ v).le
    linarith
  have hle := rbMinPower_le_of_mulVec_ge net i S₁ hM₁ hmul₁
  exact ⟨hM₁, hle (Sum.inl ()), fun j ↦ hle (Sum.inr j)⟩

/-- Hereditary admissibility: any subset `S₁ ⊆ S₂` of an admissible D2D set is admissible. -/
theorem isRbAdmissible_subset (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n)
    {S₁ S₂ : Finset (Fin m)} (hsub : S₁ ⊆ S₂) (hadm : IsRbAdmissible net i S₂) :
    IsRbAdmissible net i S₁ := by
  obtain ⟨hM₁, hc_le, hd_le⟩ := rbMinPower_le_of_subset net i hsub hadm.1
  exact ⟨hM₁, hc_le.trans hadm.2.1, fun j ↦ (hd_le j).trans (hadm.2.2 ⟨j.1, hsub j.2⟩)⟩

/-- Singleton admissibility bridge: `IsRbAdmissible net i {j}` iff `0 < firstPairDet net i j`,
`firstPairCuePower net i j ≤ net.pCMax`, and `firstPairD2dPower net i j ≤ net.pDMax`. -/
theorem isRbAdmissible_singleton_iff (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    IsRbAdmissible net i {j} ↔ 0 < firstPairDet net i j ∧
      firstPairCuePower net i j ≤ net.pCMax ∧ firstPairD2dPower net i j ≤ net.pDMax := by
  let e : Fin 2 ≃ Unit ⊕ ({j} : Finset (Fin m)) :=
    { toFun := fun a ↦ if a = 0 then Sum.inl () else Sum.inr ⟨j, mem_singleton_self j⟩
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := by
        rintro (⟨⟩ | ⟨k, hk⟩); exacts [rfl, by obtain rfl : k = j := mem_singleton.mp hk; rfl] }
  have hsub : (rbQoSMatrix net i {j}).submatrix e e = firstPairMatrix net i j := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.submatrix_apply, e, rbQoSMatrix_apply, firstPairMatrix_apply]
  have hM_iff : (rbQoSMatrix net i {j}).IsNonsingularMMatrix ↔ 0 < firstPairDet net i j := by
    rw [← firstPairMatrix_isNonsingularMMatrix_iff net i j, ← hsub,
      Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
      Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix,
      Matrix.isZMatrix_submatrix_equiv e, Matrix.isPMatrix_submatrix_equiv_iff e]
  rw [isRbAdmissible_iff, hM_iff]; refine and_congr_right fun hdet ↦ ?_
  have hdetU := (Matrix.isUnit_iff_isUnit_det _).mp (hM_iff.mpr hdet).isUnit
  obtain ⟨hsinrC, hsinrD⟩ := firstPairPowers_sinr_eq net hdet.ne'
  let x₀ : (Unit ⊕ ({j} : Finset (Fin m))) → ℝ :=
    Sum.elim (fun _ ↦ firstPairCuePower net i j) (fun _ ↦ firstPairD2dPower net i j)
  have hmul : rbQoSMatrix net i {j} *ᵥ x₀ = rbQoSRhs net i {j} := by
    rw [rbQoSMatrix_mulVec_eq_iff_sinr net i {j} (by rintro (⟨⟩ | _); exacts
      [(firstPairCuePower_pos_of_det_pos net hdet).le,
        (firstPairD2dPower_pos_of_det_pos net hdet).le])]
    have hk : rbD2dPower {j} x₀ j = firstPairD2dPower net i j := by
      rw [rbD2dPower_of_mem _ (mem_singleton_self j)]; rfl
    refine ⟨by rw [rbCueSinr_singleton, hk]; exact hsinrC, fun k ↦ ?_⟩
    rw [mem_singleton.mp k.2, rbD2dSinr_singleton, hk]; exact hsinrD
  have hmin_eq : rbMinPower net i {j} = x₀ := by
    rw [rbMinPower_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU,
      Matrix.one_mulVec]
  rw [hmin_eq]
  exact ⟨fun ⟨hc, hd⟩ ↦ ⟨hc, hd ⟨j, mem_singleton_self j⟩⟩, fun ⟨hc, hd⟩ ↦ ⟨hc, fun _ ↦ hd⟩⟩

/-! ### 4. Hyperplane-Slope Adjustment Direction -/

section Hyperplane
variable (net : D2DCellularNetwork n m) (i : Fin n) (S : Finset (Fin m))

/-- Hyperplane-slope adjustment direction supported on `insert s T`: assigns `1` to `s`, `0`
outside `insert s T`, and solves `(M_{T,T}) *ᵥ d_T = -(M_{T, s})` on `T`. -/
noncomputable def hyperplaneSlopeDir (T : Finset (Unit ⊕ S)) (s : Unit ⊕ S) (u : Unit ⊕ S) : ℝ :=
  if hu : u ∈ T then (((rbQoSMatrix net i S).submatrix (fun v : T ↦ v.1)
    (fun v : T ↦ v.1))⁻¹ *ᵥ fun v : T ↦ -rbQoSMatrix net i S v.1 s) ⟨u, hu⟩
  else if u = s then 1 else 0

theorem hyperplaneSlopeDir_def (T : Finset (Unit ⊕ S)) (s : Unit ⊕ S) :
    hyperplaneSlopeDir net i S T s = fun u ↦ if hu : u ∈ T then
      (((rbQoSMatrix net i S).submatrix (fun v : T ↦ v.1) (fun v : T ↦ v.1))⁻¹ *ᵥ
        fun v : T ↦ -rbQoSMatrix net i S v.1 s) ⟨u, hu⟩
    else if u = s then 1 else 0 := rfl

@[simp, grind =]
theorem hyperplaneSlopeDir_apply (T : Finset (Unit ⊕ S)) (s u : Unit ⊕ S) :
    hyperplaneSlopeDir net i S T s u = if hu : u ∈ T then
      (((rbQoSMatrix net i S).submatrix (fun v : T ↦ v.1) (fun v : T ↦ v.1))⁻¹ *ᵥ
        fun v : T ↦ -rbQoSMatrix net i S v.1 s) ⟨u, hu⟩
    else if u = s then 1 else 0 := rfl

/-- At `s ∉ T`, `hyperplaneSlopeDir` equals `1`. -/
theorem hyperplaneSlopeDir_self {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S} (hs : s ∉ T) :
    hyperplaneSlopeDir net i S T s s = 1 := by simp [hyperplaneSlopeDir_apply, hs]

/-- Outside `insert s T`, `hyperplaneSlopeDir` vanishes. -/
theorem hyperplaneSlopeDir_eq_zero_of_notMem {T : Finset (Unit ⊕ S)} {s u : Unit ⊕ S}
    (hu : u ∉ insert s T) : hyperplaneSlopeDir net i S T s u = 0 := by
  rw [hyperplaneSlopeDir_apply]; split_ifs with h1 h2
  · exact absurd (mem_insert_of_mem h1) hu
  · exact absurd (h2 ▸ mem_insert_self s T) hu
  · rfl

/-- Whenever `rbQoSMatrix net i S` is a nonsingular M-matrix and `s ∉ T`, `hyperplaneSlopeDir`
is entrywise nonnegative. -/
theorem hyperplaneSlopeDir_nonneg (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S} (hs : s ∉ T) (u : Unit ⊕ S) :
    0 ≤ hyperplaneSlopeDir net i S T s u := by
  rw [hyperplaneSlopeDir_apply]; split_ifs with hu
  · exact (inv_nonneg_of_isNonsingularMMatrix (isNonsingularMMatrix_submatrix hM
      (Subtype.val_injective : Function.Injective (Subtype.val : T → Unit ⊕ S)))).mulVec_nonneg
      (fun v : T ↦ neg_nonneg.mpr (hM.isZMatrix.offDiag_nonpos fun (h : v.1 = s) ↦ hs (h ▸ v.2)))
      ⟨u, hu⟩
  · exact zero_le_one
  · exact le_rfl

/-- Moving along `hyperplaneSlopeDir net i S T s` preserves every active QoS equation in `T`. -/
theorem rbQoSMatrix_mulVec_hyperplaneSlopeDir_eq_zero
    (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S}
    (hs : s ∉ T) {u : Unit ⊕ S} (hu : u ∈ T) :
    (rbQoSMatrix net i S *ᵥ hyperplaneSlopeDir net i S T s) u = 0 := by
  let M := rbQoSMatrix net i S
  let MT := M.submatrix (fun v : T ↦ v.1) (fun v : T ↦ v.1)
  have hdetT := (Matrix.isUnit_iff_isUnit_det _).mp (isNonsingularMMatrix_submatrix hM
    (Subtype.val_injective : Function.Injective (Subtype.val : T → Unit ⊕ S))).isUnit
  have hmulT : (MT *ᵥ (MT⁻¹ *ᵥ fun v : T ↦ -M v.1 s)) ⟨u, hu⟩ = -M u s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl T]
  have hsumT : (∑ v ∈ T, M u v * hyperplaneSlopeDir net i S T s v) =
      (MT *ᵥ (MT⁻¹ *ᵥ fun v : T ↦ -M v.1 s)) ⟨u, hu⟩ := by
    rw [← Finset.sum_coe_sort T (fun v ↦ M u v * hyperplaneSlopeDir net i S T s v)]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hyperplaneSlopeDir_apply, dite_eq_left v.2]; rfl
  have hsumC : (∑ v ∈ Tᶜ, M u v * hyperplaneSlopeDir net i S T s v) = M u s := by
    rw [Finset.sum_eq_single s (fun v hv hvs ↦ mul_eq_zero_of_right _ <|
        hyperplaneSlopeDir_eq_zero_of_notMem net i S fun hmem ↦ by
          rcases mem_insert.mp hmem with rfl | hvT; exacts [hvs rfl, (Finset.mem_compl.mp hv) hvT])
      (fun hsc ↦ False.elim (hsc (Finset.mem_compl.mpr hs))), hyperplaneSlopeDir_self net i S hs,
      mul_one]
  rw [hsumT, hsumC, hmulT, neg_add_cancel]

/-- Moving positively along `hyperplaneSlopeDir net i S T s` strictly increases
`(rbQoSMatrix *ᵥ ·) s` at `s ∉ T`. -/
theorem rbQoSMatrix_mulVec_hyperplaneSlopeDir_pos
    (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S}
    (hs : s ∉ T) : 0 < (rbQoSMatrix net i S *ᵥ hyperplaneSlopeDir net i S T s) s := by
  let d := hyperplaneSlopeDir net i S T s
  have hd_ne : d ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 : d s = 0 := congrFun h0 s
    dsimp only [d] at h1; rwa [hyperplaneSlopeDir_self net i S hs] at h1
  obtain ⟨v, hv⟩ := hM.isPMatrix.exists_mul_mulVec_pos hd_ne
  by_cases hvT : v ∈ T
  · rw [rbQoSMatrix_mulVec_hyperplaneSlopeDir_eq_zero net i S hM hs hvT, mul_zero] at hv
    exact False.elim (lt_irrefl 0 hv)
  · by_cases hvs : v = s
    · subst hvs; dsimp only [d] at hv; rwa [hyperplaneSlopeDir_self net i S hs, one_mul] at hv
    · have hv0 : d v = 0 := hyperplaneSlopeDir_eq_zero_of_notMem net i S fun hmem ↦ by
        rcases mem_insert.mp hmem with rfl | hv'; exacts [hvs rfl, hvT hv']
      rw [hv0, zero_mul] at hv; exact False.elim (lt_irrefl 0 hv)

/-- **One-step hyperplane adjustment**: if `p` satisfies all QoS equalities in `T`, then
`p + t • d` makes all constraints in `insert s T` exact QoS equalities while fixing coordinates
outside `insert s T`. -/
theorem hyperplane_adjust_exact (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S} (hs : s ∉ T) (p : (Unit ⊕ S) → ℝ)
    (hp : ∀ u ∈ T, (rbQoSMatrix net i S *ᵥ p) u = rbQoSRhs net i S u) :
    let d := hyperplaneSlopeDir net i S T s
    let t := (rbQoSRhs net i S s - (rbQoSMatrix net i S *ᵥ p) s) / (rbQoSMatrix net i S *ᵥ d) s
    (∀ u ∈ insert s T, (rbQoSMatrix net i S *ᵥ (p + t • d)) u = rbQoSRhs net i S u) ∧
    (∀ u ∉ insert s T, (p + t • d) u = p u) := by
  dsimp only
  set d := hyperplaneSlopeDir net i S T s
  set t := (rbQoSRhs net i S s - (rbQoSMatrix net i S *ᵥ p) s) / (rbQoSMatrix net i S *ᵥ d) s
  have hpos := (rbQoSMatrix_mulVec_hyperplaneSlopeDir_pos net i S hM hs).ne'
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases mem_insert.mp hu with rfl | huT
    · dsimp only [t]; rw [div_mul_cancel₀ _ hpos]; ring
    · rw [hp u huT, rbQoSMatrix_mulVec_hyperplaneSlopeDir_eq_zero net i S hM hs huT,
        mul_zero, add_zero]
  · change p u + t * hyperplaneSlopeDir net i S T s u = p u
    rw [hyperplaneSlopeDir_eq_zero_of_notMem net i S hu, mul_zero, add_zero]

end Hyperplane

/-- Positivity preservation for the hyperplane adjustment step: when `p` is nonnegative outside
`insert s T`, all adjusted coordinates in `insert s T` are strictly positive. -/
theorem hyperplane_adjust_pos_of_nonneg (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (S : Finset (Fin m)) (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {T : Finset (Unit ⊕ S)} {s : Unit ⊕ S} (hs : s ∉ T) (p : (Unit ⊕ S) → ℝ)
    (hp : ∀ u ∈ T, (rbQoSMatrix net i S *ᵥ p) u = rbQoSRhs net i S u)
    (hp0 : ∀ u ∉ insert s T, 0 ≤ p u) :
    let d := hyperplaneSlopeDir net i S T s
    let t := (rbQoSRhs net i S s - (rbQoSMatrix net i S *ᵥ p) s) / (rbQoSMatrix net i S *ᵥ d) s
    ∀ u ∈ insert s T, 0 < (p + t • d) u := by
  dsimp only
  set d := hyperplaneSlopeDir net i S T s
  set t := (rbQoSRhs net i S s - (rbQoSMatrix net i S *ᵥ p) s) / (rbQoSMatrix net i S *ᵥ d) s
  set p' : (Unit ⊕ S) → ℝ := p + t • d
  obtain ⟨heq, hfix⟩ := hyperplane_adjust_exact net i S hM hs p hp
  let T' := insert s T
  let M' := (rbQoSMatrix net i S).submatrix (fun v : T' ↦ v.1) (fun v : T' ↦ v.1)
  have hMT' := isNonsingularMMatrix_submatrix hM
    (Subtype.val_injective : Function.Injective (Subtype.val : T' → Unit ⊕ S))
  let b' : T' → ℝ := fun u ↦ (M' *ᵥ (fun v : T' ↦ p' v.1)) u
  have hb'_pos : ∀ u : T', 0 < b' u := fun u ↦ by
    have hu_eq := heq u.1 u.2
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl T'] at hu_eq
    have hsum1 : (∑ v ∈ T', rbQoSMatrix net i S u.1 v * p' v) = b' u := by
      rw [← Finset.sum_coe_sort T' (fun v ↦ rbQoSMatrix net i S u.1 v * p' v)]; rfl
    have hsum2 : ∑ v ∈ T'ᶜ, rbQoSMatrix net i S u.1 v * p' v ≤ 0 := Finset.sum_nonpos fun v hv ↦ by
      have hvn := Finset.mem_compl.mp hv
      have hfixv : p' v = p v := hfix v hvn
      rw [hfixv]
      exact mul_nonpos_of_nonpos_of_nonneg (hM.isZMatrix.offDiag_nonpos fun h ↦ hvn (h ▸ u.2))
        (hp0 v hvn)
    linarith [rbQoSRhs_pos net i S u.1]
  have hp'_eq : (fun v : T' ↦ p' v.1) = M'⁻¹ *ᵥ b' := by
    dsimp only [b']; rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT'.isUnit), Matrix.one_mulVec]
  exact fun u hu ↦ (congrFun hp'_eq ⟨u, hu⟩).symm ▸ inv_mulVec_pos_of_isUnit_inv_nonneg
    hMT'.isUnit (inv_nonneg_of_isNonsingularMMatrix hMT') hb'_pos ⟨u, hu⟩

/-! ### 5. Intended-Domain Non-Vacuity Witness and Negative M-Matrix Counterexample -/

private noncomputable def multiPairTestNet (hCross pMax : ℝ) : D2DCellularNetwork 2 3 where
  bsPos := !₂[0, 0]; cuePos := ![!₂[100, 0], !₂[0, 150]]
  d2dTxPos := ![!₂[200, 0], !₂[0, 200], !₂[-200, 0]]
  d2dRxPos := ![!₂[210, 0], !₂[0, 210], !₂[-210, 0]]
  gCB := fun _ ↦ 1; gD := ![2, hCross, 2]; hDB := fun _ ↦ 1 / 4; hCD := fun _ _ ↦ 1 / 4
  hDD := fun a b ↦ if a = b then 0 else if hCross = 1 then 2 else 1 / 4
  awgnNoise := 1; procNoise := 1; pCMax := pMax; pDMax := pMax / 2
  gammaCMin := fun _ ↦ 1; gammaDMin := fun _ ↦ 1; bandwidth := 10

private lemma multiPairTestNet_isWellPosed {hCross pMax : ℝ} (hh : 0 < hCross) (hp : 0 < pMax) :
    IsWellPosed (multiPairTestNet hCross pMax) where
  awgnNoise_pos := by norm_num [multiPairTestNet]
  procNoise_nonneg := by norm_num [multiPairTestNet]
  gCB_pos := fun _ ↦ by norm_num [multiPairTestNet]
  gD_pos := fun j ↦ by fin_cases j <;> simp [multiPairTestNet, hh]
  hDB_nonneg := fun _ ↦ by norm_num [multiPairTestNet]
  hCD_nonneg := fun _ _ ↦ by norm_num [multiPairTestNet]
  hDD_nonneg := fun a b ↦ by dsimp [multiPairTestNet]; split_ifs <;> norm_num
  pCMax_pos := hp
  pDMax_pos := by simpa [multiPairTestNet] using half_pos hp
  gammaCMin_pos := fun _ ↦ by norm_num [multiPairTestNet]
  gammaDMin_pos := fun _ ↦ by norm_num [multiPairTestNet]
  bandwidth_pos := by norm_num [multiPairTestNet]

/-- Intended-domain non-vacuity witness on a `n = 2, m = 3` network with `S = {0, 1}`
(`K + 1 = 2` D2D pairs in a `K + 2 = 3`-dimensional space). -/
theorem multiPair_admissible_witness :
    ∃ net : D2DCellularNetwork 2 3, IsWellPosed net ∧ ({0, 1} : Finset (Fin 3)).card = 2 ∧
      Fintype.card (Unit ⊕ ({0, 1} : Finset (Fin 3))) = 3 ∧
      (rbQoSMatrix net 0 {0, 1}).IsNonsingularMMatrix ∧ IsRbAdmissible net 0 {0, 1} ∧
      (∀ u : Unit ⊕ ({0, 1} : Finset (Fin 3)), 0 < rbMinPower net 0 {0, 1} u) ∧
      (∃ pC : ℝ, ∃ pD : Fin 3 → ℝ, 0 ≤ pC ∧ pC ≤ net.pCMax ∧
        (∀ j ∈ ({0, 1} : Finset (Fin 3)), 0 ≤ pD j ∧ pD j ≤ net.pDMax) ∧
        net.gammaCMin 0 ≤ rbCueSinr net 0 {0, 1} pC pD ∧
        ∀ j ∈ ({0, 1} : Finset (Fin 3)), net.gammaDMin j ≤ rbD2dSinr net 0 {0, 1} pC pD j) := by
  let net := multiPairTestNet 2 4
  have hwp : IsWellPosed net := multiPairTestNet_isWellPosed (by norm_num) (by norm_num)
  let S : Finset (Fin 3) := {0, 1}
  let pD : Fin 3 → ℝ := fun _ ↦ 20 / 13
  have hfeas : 0 ≤ (36 / 13 : ℝ) ∧ (36 / 13 : ℝ) ≤ net.pCMax ∧
      (∀ j ∈ S, 0 ≤ pD j ∧ pD j ≤ net.pDMax) ∧
      net.gammaCMin 0 ≤ rbCueSinr net 0 S (36 / 13) pD ∧
      ∀ j ∈ S, net.gammaDMin j ≤ rbD2dSinr net 0 S (36 / 13) pD j := by
    refine ⟨by norm_num, by norm_num [net, multiPairTestNet],
      fun _ _ ↦ by simp only [pD, net, multiPairTestNet]; norm_num, ?_, fun j hj ↦ ?_⟩
    · rw [rbCueSinr_apply, totalNoise_apply, show ∑ k ∈ S, pD k * net.hDB k = 10 / 13 by
        simp only [S, pD, net, multiPairTestNet, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        norm_num]
      simp only [net, multiPairTestNet]; norm_num
    · rw [rbD2dSinr_apply, totalNoise_apply]
      rcases mem_insert.mp hj with rfl | hj1
      · rw [show S.erase 0 = {1} by decide, Finset.sum_singleton]
        simp only [pD, net, multiPairTestNet, Fin.isValue]; norm_num
      · rw [mem_singleton.mp hj1, show S.erase 1 = {0} by decide, Finset.sum_singleton]
        simp only [pD, net, multiPairTestNet, Fin.isValue]; norm_num
  have hadm := (exists_feasible_rbPower_iff net 0 S).mp ⟨36 / 13, pD, hfeas⟩
  exact ⟨net, hwp, by decide, by decide, hadm.1, hadm,
    rbMinPower_pos_of_isNonsingularMMatrix net 0 S hadm.1, 36 / 13, pD, hfeas⟩

/-- Counterexample to the Algorithm 1 loop upper-bound test: `{0}` is admissible, and for
`S = {0, 1}` `rbQoSMatrix net 0 S` is invertible with `rbMinPower ≤ pMax`, yet `rbQoSMatrix` fails
`IsNonsingularMMatrix`, `rbMinPower` has negative entries, and no nonnegative QoS-feasible
allocation exists on `{0, 1}`. -/
theorem multiPair_not_mmatrix_counterexample :
    ∃ net : D2DCellularNetwork 2 3, IsWellPosed net ∧ IsRbAdmissible net 0 {0} ∧
      IsUnit (rbQoSMatrix net 0 {0, 1}) ∧ ¬ (rbQoSMatrix net 0 {0, 1}).IsNonsingularMMatrix ∧
      rbMinPower net 0 {0, 1} (Sum.inl ()) ≤ net.pCMax ∧
      (∀ j : ({0, 1} : Finset (Fin 3)), rbMinPower net 0 {0, 1} (Sum.inr j) ≤ net.pDMax) ∧
      rbMinPower net 0 {0, 1} (Sum.inr ⟨0, by decide⟩) < 0 ∧ ¬ ∃ pC : ℝ, ∃ pD : Fin 3 → ℝ,
        0 ≤ pC ∧ (∀ j ∈ ({0, 1} : Finset (Fin 3)), 0 ≤ pD j) ∧
        net.gammaCMin 0 ≤ rbCueSinr net 0 {0, 1} pC pD ∧
        ∀ j ∈ ({0, 1} : Finset (Fin 3)), net.gammaDMin j ≤ rbD2dSinr net 0 {0, 1} pC pD j := by
  let net := multiPairTestNet 1 20
  have hwp : IsWellPosed net := multiPairTestNet_isWellPosed (by norm_num) (by norm_num)
  let S : Finset (Fin 3) := {0, 1}
  have hadm0 : IsRbAdmissible net 0 {0} := by
    rw [isRbAdmissible_singleton_iff, firstPairDet_apply, firstPairCuePower_apply,
      firstPairD2dPower_apply, totalNoise_apply]
    simp only [net, multiPairTestNet, Fin.isValue, Matrix.cons_val_zero]; norm_num
  let xneg : (Unit ⊕ S) → ℝ :=
    Sum.elim (fun _ ↦ 8 / 39) (fun j ↦ if j.1 = 0 then -40 / 13 else -160 / 39)
  let e : Fin 3 ≃ Unit ⊕ S :=
    { toFun := ![Sum.inl (), Sum.inr ⟨0, by decide⟩, Sum.inr ⟨1, by decide⟩]
      invFun := Sum.elim (fun _ ↦ 0) (fun k ↦ if k.1 = 0 then 1 else 2)
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := by
        rintro (⟨⟩ | ⟨k, hk⟩)
        · exact rfl
        · rcases mem_insert.mp hk with rfl | hk1
          · rfl
          · have hk1' : k = 1 := mem_singleton.mp hk1; subst hk1'; rfl }
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := (rbQoSMatrix net 0 S).submatrix e e
  have hM3 : M3 = Matrix.of ![![(1 : ℝ), -1 / 4, -1 / 4], ![-1 / 4, 2, -2], ![-1 / 4, -2, 1]] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [M3, e, rbQoSMatrix_apply, net, multiPairTestNet] <;> norm_num
  have hdet_ne : (rbQoSMatrix net 0 S).det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self e (rbQoSMatrix net 0 S),
      show (rbQoSMatrix net 0 S).submatrix e e = M3 from rfl, hM3, Matrix.det_fin_three]; norm_num
  have hsub_mul : M3 *ᵥ (xneg ∘ e) = rbQoSRhs net 0 S ∘ e := by
    rw [hM3]; ext k; fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, xneg, net, multiPairTestNet,
        rbQoSRhs_def, totalNoise_apply] <;> norm_num
  have hmul : rbQoSMatrix net 0 S *ᵥ xneg = rbQoSRhs net 0 S := by
    ext u; obtain ⟨k, rfl⟩ := e.surjective u
    simpa only [Function.comp_apply, Matrix.mulVec, dotProduct, M3, Matrix.submatrix_apply,
      ← e.sum_comp] using congrFun hsub_mul k
  have hmin : rbMinPower net 0 S = xneg := by
    rw [rbMinPower_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_ne.isUnit,
      Matrix.one_mulVec]
  have hneg0 : rbMinPower net 0 S (Sum.inr ⟨0, by decide⟩) < 0 := by
    rw [hmin]; simp only [xneg, Sum.elim_inr, ite_true]; norm_num
  refine ⟨net, hwp, hadm0, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit,
    fun hM ↦ hneg0.not_ge (rbMinPower_pos_of_isNonsingularMMatrix net 0 S hM _).le, ?_, fun j ↦ ?_,
    hneg0, (exists_nonneg_rbQoS_iff_isNonsingularMMatrix net 0 S).not.mpr fun hM ↦
      hneg0.not_ge (rbMinPower_pos_of_isNonsingularMMatrix net 0 S hM _).le⟩
  · rw [hmin]; simp only [xneg, Sum.elim_inl, net, multiPairTestNet]; norm_num
  · rw [hmin]
    have hj : j.1 = 0 ∨ j.1 = 1 := by
      have hmem := j.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    rcases hj with h | h <;>
      simp [xneg, h, net, multiPairTestNet] <;> norm_num

end

end Papers.arxiv_2112_10494
