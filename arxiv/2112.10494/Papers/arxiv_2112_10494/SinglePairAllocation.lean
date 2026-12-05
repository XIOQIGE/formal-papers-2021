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
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# First Admitted D2D Pair Power and Resource Allocation (`arXiv:2112.10494v1`)

This module formalizes Section IV-B and the corresponding initialization step
of Algorithm 1 of Mohammad Hossein Bahonar and Mohammad Javad Omidi,
*Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D Pairs in One
Resource Block* (`arXiv:2112.10494v1`).

## Main declarations

* `cuePriorityPerm`: descending CUE-to-BS distance priority permutation, with
  `cuePriorityPerm_antitone` and `cuePriorityPerm_strictAnti_of_injective`.
* `firstPairMetric` and `selectFirstD2DPair`: distance metric `m_j` from a selected CUE to each
  denied D2D receiver and deterministic maximizer selection `j*`, with `firstPairMetric_nonneg`,
  `selectFirstD2DPair_mem`, `le_selectFirstD2DPair`, and `selectFirstD2DPair_isMaxOn`.
* `singlePairCueSinr` and `singlePairD2dSinr`: single-RB two-user SINR expressions, bridged to
  `cueSinr` and `d2dSinr` via `singlePairCueSinr_eq_cueSinr` and `singlePairD2dSinr_eq_d2dSinr`.
* `firstPairDet`, `firstPairCuePower`, and `firstPairD2dPower`: closed-form Cramer power
  allocation solving the active-QoS linear system.
* `firstPairMatrix`: `2 × 2` active-QoS coefficient matrix, with Z-matrix property
  `firstPairMatrix_isZMatrix`, determinant identity `firstPairMatrix_det_eq`, and nonsingular
  M-matrix characterization `firstPairMatrix_isNonsingularMMatrix_iff`.
* Sign, SINR-equality, Pareto-minimality, and admissibility theorems:
  `firstPairCuePower_pos_of_det_pos`, `firstPairD2dPower_pos_of_det_pos`,
  `firstPairCuePower_neg_of_det_neg`, `firstPairD2dPower_neg_of_det_neg`,
  `firstPairPowers_sinr_eq`, `firstPairPowers_le_of_qos`,
  `exists_nonneg_firstPair_qos_iff_det_pos`, `exists_feasible_firstPair_iff`,
  `firstPair_positive_det_witness`, and `firstPair_negative_det_counterexample`.

## Source correspondence

All references are to `bare_conf.tex` (`arXiv:2112.10494v1`),
stopping before `\end{document}` and ignoring all `%`-commented blocks:
* Section IV-B, `\eqref{EqAlphaCompute}` (lines 226–235): `cuePriorityPerm`,
  `cuePriorityPerm_antitone`, and `cuePriorityPerm_strictAnti_of_injective`.
* Section IV-B, `\eqref{Eqmj}`–`\eqref{EqmjMax}` (lines 263–273): `firstPairMetric`,
  `firstPairMetric_nonneg`, `selectFirstD2DPair`, `selectFirstD2DPair_mem`,
  `le_selectFirstD2DPair`, and `selectFirstD2DPair_isMaxOn`.
* Section IV-B, `\eqref{EqFirstD2DAns}` (lines 275–277 and 309–321): `singlePairCueSinr`,
  `singlePairD2dSinr`, `singlePairCueSinr_eq_cueSinr`, `singlePairD2dSinr_eq_d2dSinr`,
  `firstPairDet`, `firstPairCuePower`, `firstPairD2dPower`, `firstPairMatrix`,
  `firstPairMatrix_isZMatrix`, `firstPairMatrix_det_eq`,
  `firstPairMatrix_isNonsingularMMatrix_iff`, `firstPairPowers_sinr_eq`, and
  `firstPairPowers_le_of_qos`.
* Section IV-B (line 326) and Algorithm 1 (`\label{Alg_MulD2D}`, lines 335–341 and 359–361):
  `exists_nonneg_firstPair_qos_iff_det_pos`, `exists_feasible_firstPair_iff`, and
  `firstPair_negative_det_counterexample`.

## Formalization Notes

Two statement discrepancies in `bare_conf.tex` (`arXiv:2112.10494v1`)
within Section IV-B (lines 226–327) and Algorithm 1 (line 340) are addressed:
1. **First-pair admissibility criterion (line 326 and Algorithm 1 line 340)**: Line 326 states
   that if $P_{C_{\alpha_i}}^* > P_{C,\mathrm{max}}$ or $P_{D_{j^*}}^* > P_{D,\mathrm{max}}$,
   then the power allocation problem has no feasible solution (and Algorithm 1 line 340 tests
   only $P_{\alpha_i} < P_{C,\mathrm{max}}$ and $P_{D_{j^*}} < P_{D,\mathrm{max}}$). When the
   $2 \times 2$ QoS system determinant
   $\Delta = g_{C_{\alpha_i},B} g_{D_{j^*}} -
   \gamma_{C_{\alpha_i},\mathrm{min}} \gamma_{D_{j^*},\mathrm{min}}
   h_{C_{\alpha_i},D_{j^*}} h_{D_{j^*},B}$
   is negative ($\Delta < 0$), both closed-form Cramer expressions $P_{C_{\alpha_i}}^*$ and
   $P_{D_{j^*}}^*$ in `\eqref{EqFirstD2DAns}` are strictly negative
   (`firstPairCuePower_neg_of_det_neg`, `firstPairD2dPower_neg_of_det_neg`), so they satisfy
   $P_{C_{\alpha_i}}^* \le P_{C,\mathrm{max}}$ and $P_{D_{j^*}}^* \le P_{D,\mathrm{max}}$ even
   though no nonnegative power pair satisfies the QoS constraints
   (`firstPair_negative_det_counterexample`). Similarly, when $\Delta = 0$, the denominator in
   `\eqref{EqFirstD2DAns}` vanishes. The exact necessary and sufficient condition for existence of
   a feasible power pair is
   $\Delta > 0 \wedge P_{C_{\alpha_i}}^* \le P_{C,\mathrm{max}} \wedge
   P_{D_{j^*}}^* \le P_{D,\mathrm{max}}$ (`exists_feasible_firstPair_iff`).
2. **CUE priority ordering under distance ties (`\eqref{EqAlphaCompute}`, line 232)**:
   `\eqref{EqAlphaCompute}` writes strict inequalities
   $s(C_{\alpha_1}, \mathrm{BS}) > \dots > s(C_{\alpha_N}, \mathrm{BS})$, which holds when
   CUE-to-BS distances are pairwise distinct (`cuePriorityPerm_strictAnti_of_injective`); in
   general planar geometries where distinct CUEs may be equidistant from the BS, descending
   sorting yields non-strict antitone ordering
   $s(C_{\alpha_1}, \mathrm{BS}) \ge \dots \ge s(C_{\alpha_N}, \mathrm{BS})$
   (`cuePriorityPerm_antitone`).
-/

namespace Papers.arxiv_2112_10494

@[expose] public section

open Finset

variable {n m : ℕ}

/-! ### 1. CUE Distance Priority Ordering -/

/-- Priority permutation of CUE indices sorting CUE-to-BS distances in descending order. -/
noncomputable def cuePriorityPerm (net : D2DCellularNetwork n m) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc (cueBsDist net)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.cuePriorityPerm`. -/
theorem cuePriorityPerm_def (net : D2DCellularNetwork n m) :
    cuePriorityPerm net = Tuple.sortDesc (cueBsDist net) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.cuePriorityPerm`. -/
@[simp, grind =]
theorem cuePriorityPerm_apply (net : D2DCellularNetwork n m) (k : Fin n) :
    cuePriorityPerm net k = Tuple.sortDesc (cueBsDist net) k :=
  rfl

/-- Under `cuePriorityPerm net`, CUE-to-BS distances are antitone (non-increasing). -/
theorem cuePriorityPerm_antitone (net : D2DCellularNetwork n m) :
    Antitone (fun k ↦ cueBsDist net (cuePriorityPerm net k)) := by
  rw [cuePriorityPerm_def]
  exact Tuple.antitone_sortDesc (cueBsDist net)

/-- When CUE-to-BS distances are pairwise distinct, `cuePriorityPerm net` orders them in
strictly descending order. -/
theorem cuePriorityPerm_strictAnti_of_injective (net : D2DCellularNetwork n m)
    (hinj : Function.Injective (cueBsDist net)) :
    StrictAnti (fun k ↦ cueBsDist net (cuePriorityPerm net k)) :=
  (cuePriorityPerm_antitone net).strictAnti_of_injective
    (hinj.comp (cuePriorityPerm net).injective)

/-! ### 2. First Admitted D2D Pair Metric and Selection -/

/-- Selection metric `m_j` for admitting the first D2D pair on CUE `i`'s resource block, given
by the Euclidean distance from CUE `i` to the receiver of D2D pair `j`. -/
noncomputable def firstPairMetric (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) : ℝ :=
  cueD2dRxDist net i j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.firstPairMetric`. -/
theorem firstPairMetric_def (net : D2DCellularNetwork n m) (i : Fin n) :
    firstPairMetric net i = fun j ↦ cueD2dRxDist net i j :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.firstPairMetric`. -/
@[simp, grind =]
theorem firstPairMetric_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairMetric net i j = cueD2dRxDist net i j :=
  rfl

/-- Nonnegativity of the first-pair selection metric `firstPairMetric`. -/
theorem firstPairMetric_nonneg (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    0 ≤ firstPairMetric net i j := by
  rw [firstPairMetric_apply]
  exact cueD2dRxDist_nonneg net i j

/-- Deterministic selection of a denied D2D pair `j* ∈ D` maximizing `firstPairMetric net i`. -/
noncomputable def selectFirstD2DPair (net : D2DCellularNetwork n m) (i : Fin n)
    (D : Finset (Fin m)) (hD : D.Nonempty) : Fin m :=
  Classical.choose (Finset.exists_max_image D (firstPairMetric net i) hD)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.selectFirstD2DPair`. -/
theorem selectFirstD2DPair_def (net : D2DCellularNetwork n m) (i : Fin n)
    (D : Finset (Fin m)) (hD : D.Nonempty) :
    selectFirstD2DPair net i D hD =
      Classical.choose (Finset.exists_max_image D (firstPairMetric net i) hD) :=
  rfl

/-- The selected first D2D pair belongs to the candidate set `D`. -/
theorem selectFirstD2DPair_mem (net : D2DCellularNetwork n m) (i : Fin n)
    (D : Finset (Fin m)) (hD : D.Nonempty) :
    selectFirstD2DPair net i D hD ∈ D :=
  (Classical.choose_spec (Finset.exists_max_image D (firstPairMetric net i) hD)).1

/-- Optimality of `selectFirstD2DPair`: no candidate pair in `D` has a larger
`firstPairMetric net i` value. -/
theorem le_selectFirstD2DPair (net : D2DCellularNetwork n m) (i : Fin n)
    (D : Finset (Fin m)) (hD : D.Nonempty) :
    ∀ j ∈ D, firstPairMetric net i j ≤ firstPairMetric net i (selectFirstD2DPair net i D hD) :=
  (Classical.choose_spec (Finset.exists_max_image D (firstPairMetric net i) hD)).2

/-- `selectFirstD2DPair net i D hD` attains the maximum of `firstPairMetric net i` on `D`. -/
theorem selectFirstD2DPair_isMaxOn (net : D2DCellularNetwork n m) (i : Fin n)
    (D : Finset (Fin m)) (hD : D.Nonempty) :
    IsMaxOn (firstPairMetric net i) D (selectFirstD2DPair net i D hD) :=
  fun _ hj ↦ le_selectFirstD2DPair net i D hD _ hj

/-! ### 3. Single-RB Two-User SINR and Closed-Form Cramer Power Allocation -/

/-- Uplink SINR of CUE `i` when sharing its resource block solely with D2D pair `j` at transmit
powers `pC` and `pD`. -/
noncomputable def singlePairCueSinr (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m)
    (pC pD : ℝ) : ℝ :=
  (pC * net.gCB i) / (pD * net.hDB j + totalNoise net)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.singlePairCueSinr`. -/
theorem singlePairCueSinr_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    singlePairCueSinr net i j =
      fun pC pD ↦ (pC * net.gCB i) / (pD * net.hDB j + totalNoise net) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.singlePairCueSinr`. -/
@[simp, grind =]
theorem singlePairCueSinr_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m)
    (pC pD : ℝ) :
    singlePairCueSinr net i j pC pD =
      (pC * net.gCB i) / (pD * net.hDB j + totalNoise net) :=
  rfl

/-- Direct-link SINR of D2D pair `j` when sharing CUE `i`'s resource block with no other D2D
pairs at transmit powers `pC` and `pD`. -/
noncomputable def singlePairD2dSinr (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m)
    (pC pD : ℝ) : ℝ :=
  (pD * net.gD j) / (pC * net.hCD i j + totalNoise net)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.singlePairD2dSinr`. -/
theorem singlePairD2dSinr_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    singlePairD2dSinr net i j =
      fun pC pD ↦ (pD * net.gD j) / (pC * net.hCD i j + totalNoise net) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.singlePairD2dSinr`. -/
@[simp, grind =]
theorem singlePairD2dSinr_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m)
    (pC pD : ℝ) :
    singlePairD2dSinr net i j pC pD =
      (pD * net.gD j) / (pC * net.hCD i j + totalNoise net) :=
  rfl

private lemma filter_eq_singleton_of_single_rb {ρ : ReuseMatrix n m} {i : Fin n} {j : Fin m}
    (hij : ρ i j = 1) (honly : ∀ k, ρ i k = 1 → k = j) :
    Finset.univ.filter (fun k ↦ ρ i k = 1) = {j} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨honly k, fun h ↦ h ▸ hij⟩

/-- When a valid reuse matrix assigns only D2D pair `j` to CUE `i`'s resource block,
`singlePairCueSinr` agrees with `cueSinr`. -/
theorem singlePairCueSinr_eq_cueSinr (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) {i : Fin n} {j : Fin m}
    (hij : ρ i j = 1) (honly : ∀ k, ρ i k = 1 → k = j) :
    singlePairCueSinr net i j (p.pC i) (p.pD j) = cueSinr net p ρ i := by
  rw [cueSinr_eq_single_rb net p hρ i, filter_eq_singleton_of_single_rb hij honly,
    Finset.sum_singleton, singlePairCueSinr_apply]

/-- When a valid reuse matrix assigns only D2D pair `j` to CUE `i`'s resource block,
`singlePairD2dSinr` agrees with `d2dSinr`. -/
theorem singlePairD2dSinr_eq_d2dSinr (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) {i : Fin n} {j : Fin m}
    (hij : ρ i j = 1) (honly : ∀ k, ρ i k = 1 → k = j) :
    singlePairD2dSinr net i j (p.pC i) (p.pD j) = d2dSinr net p ρ j := by
  rw [d2dSinr_eq_single_rb net p hρ hij, filter_eq_singleton_of_single_rb hij honly,
    Finset.erase_singleton, Finset.sum_empty, add_zero, singlePairD2dSinr_apply]

/-- Determinant of the `2 × 2` active-QoS linear system for CUE `i` and first D2D pair `j`. -/
noncomputable def firstPairDet (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) : ℝ :=
  net.gCB i * net.gD j - net.gammaCMin i * net.gammaDMin j * net.hCD i j * net.hDB j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.firstPairDet`. -/
theorem firstPairDet_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairDet net i j =
      net.gCB i * net.gD j - net.gammaCMin i * net.gammaDMin j * net.hCD i j * net.hDB j :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.firstPairDet`. -/
@[simp, grind =]
theorem firstPairDet_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairDet net i j =
      net.gCB i * net.gD j - net.gammaCMin i * net.gammaDMin j * net.hCD i j * net.hDB j :=
  rfl

/-- Closed-form Cramer CUE transmit power `P_{C_i}^*` solving the active-QoS system for CUE `i`
and first D2D pair `j`. -/
noncomputable def firstPairCuePower (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) : ℝ :=
  ((net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
    totalNoise net) / firstPairDet net i j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.firstPairCuePower`. -/
theorem firstPairCuePower_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairCuePower net i j =
      ((net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
        totalNoise net) / firstPairDet net i j :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.firstPairCuePower`. -/
@[simp, grind =]
theorem firstPairCuePower_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairCuePower net i j =
      ((net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
        totalNoise net) / firstPairDet net i j :=
  rfl

/-- Closed-form Cramer D2D transmit power `P_{D_j}^*` solving the active-QoS system for CUE `i`
and first D2D pair `j`. -/
noncomputable def firstPairD2dPower (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) : ℝ :=
  ((net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
    totalNoise net) / firstPairDet net i j

/-- Definitional unfolding of `Papers.arxiv_2112_10494.firstPairD2dPower`. -/
theorem firstPairD2dPower_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairD2dPower net i j =
      ((net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
        totalNoise net) / firstPairDet net i j :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.firstPairD2dPower`. -/
@[simp, grind =]
theorem firstPairD2dPower_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairD2dPower net i j =
      ((net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
        totalNoise net) / firstPairDet net i j :=
  rfl

/-! ### 4. `2 × 2` Active-QoS M-Matrix Characterization -/

/-- Coefficient `2 × 2` matrix of the active-QoS linear system for CUE `i` and D2D pair `j`. -/
noncomputable def firstPairMatrix (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then net.gCB i else -net.gammaCMin i * net.hDB j)
    else (if b = 0 then -net.gammaDMin j * net.hCD i j else net.gD j)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.firstPairMatrix`. -/
theorem firstPairMatrix_def (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    firstPairMatrix net i j = Matrix.of fun a b ↦
      if a = 0 then (if b = 0 then net.gCB i else -net.gammaCMin i * net.hDB j)
      else (if b = 0 then -net.gammaDMin j * net.hCD i j else net.gD j) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.firstPairMatrix`. -/
@[simp, grind =]
theorem firstPairMatrix_apply (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m)
    (a b : Fin 2) :
    firstPairMatrix net i j a b =
      if a = 0 then (if b = 0 then net.gCB i else -net.gammaCMin i * net.hDB j)
      else (if b = 0 then -net.gammaDMin j * net.hCD i j else net.gD j) :=
  rfl

/-- In any well-posed network, `firstPairMatrix net i j` is a `2 × 2` real Z-matrix. -/
theorem firstPairMatrix_isZMatrix (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) : (firstPairMatrix net i j).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro a b hab
  rw [firstPairMatrix_apply]
  split_ifs with ha hb
  · exact absurd (ha.trans hb.symm) hab
  · rw [neg_mul, neg_nonpos]
    exact mul_nonneg (IsWellPosed.gammaCMin_pos (net := net) i).le
      (IsWellPosed.hDB_nonneg (net := net) j)
  · rw [neg_mul, neg_nonpos]
    exact mul_nonneg (IsWellPosed.gammaDMin_pos (net := net) j).le
      (IsWellPosed.hCD_nonneg (net := net) i j)
  · have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    exact absurd (ha1.trans hb1.symm) hab

/-- The determinant of `firstPairMatrix net i j` equals `firstPairDet net i j`. -/
theorem firstPairMatrix_det_eq (net : D2DCellularNetwork n m) (i : Fin n) (j : Fin m) :
    (firstPairMatrix net i j).det = firstPairDet net i j := by
  rw [Matrix.det_fin_two, firstPairDet_apply]
  simp only [firstPairMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- In any well-posed network, `firstPairMatrix net i j` is a nonsingular M-matrix if and only
if `0 < firstPairDet net i j`. -/
theorem firstPairMatrix_isNonsingularMMatrix_iff (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    (firstPairMatrix net i j).IsNonsingularMMatrix ↔ 0 < firstPairDet net i j := by
  have htfae :=
    (Matrix.isNonsingularMMatrix_finTwo_tfae (firstPairMatrix_isZMatrix net i j)).out 1 3
  rw [htfae, firstPairMatrix_det_eq]
  simp only [firstPairMatrix_apply, ↓reduceIte, IsWellPosed.gCB_pos i, true_and]

/-! ### 5. Positivity, SINR Equality, Pareto-Minimality, and Admissibility -/

private lemma firstPairCueNum_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    0 < (net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
      totalNoise net := by
  have h1 : 0 ≤ net.gammaCMin i * net.gammaDMin j * net.hDB j :=
    mul_nonneg (mul_nonneg (IsWellPosed.gammaCMin_pos i).le (IsWellPosed.gammaDMin_pos j).le)
      (IsWellPosed.hDB_nonneg j)
  have h2 : 0 < net.gammaCMin i * net.gD j :=
    mul_pos (IsWellPosed.gammaCMin_pos i) (IsWellPosed.gD_pos j)
  exact mul_pos (add_pos_of_nonneg_of_pos h1 h2) (totalNoise_pos net)

private lemma firstPairD2dNum_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    0 < (net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
      totalNoise net := by
  have h1 : 0 ≤ net.gammaCMin i * net.gammaDMin j * net.hCD i j :=
    mul_nonneg (mul_nonneg (IsWellPosed.gammaCMin_pos i).le (IsWellPosed.gammaDMin_pos j).le)
      (IsWellPosed.hCD_nonneg i j)
  have h2 : 0 < net.gammaDMin j * net.gCB i :=
    mul_pos (IsWellPosed.gammaDMin_pos j) (IsWellPosed.gCB_pos i)
  exact mul_pos (add_pos_of_nonneg_of_pos h1 h2) (totalNoise_pos net)

/-- When `0 < firstPairDet net i j` in a well-posed network, `firstPairCuePower net i j` is
strictly positive. -/
theorem firstPairCuePower_pos_of_det_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} (hdet : 0 < firstPairDet net i j) :
    0 < firstPairCuePower net i j := by
  rw [firstPairCuePower_apply]
  exact div_pos (firstPairCueNum_pos net i j) hdet

/-- When `0 < firstPairDet net i j` in a well-posed network, `firstPairD2dPower net i j` is
strictly positive. -/
theorem firstPairD2dPower_pos_of_det_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} (hdet : 0 < firstPairDet net i j) :
    0 < firstPairD2dPower net i j := by
  rw [firstPairD2dPower_apply]
  exact div_pos (firstPairD2dNum_pos net i j) hdet

/-- When `firstPairDet net i j < 0` in a well-posed network, `firstPairCuePower net i j` is
strictly negative. -/
theorem firstPairCuePower_neg_of_det_neg (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} (hdet : firstPairDet net i j < 0) :
    firstPairCuePower net i j < 0 := by
  rw [firstPairCuePower_apply]
  exact div_neg_of_pos_of_neg (firstPairCueNum_pos net i j) hdet

/-- When `firstPairDet net i j < 0` in a well-posed network, `firstPairD2dPower net i j` is
strictly negative. -/
theorem firstPairD2dPower_neg_of_det_neg (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} (hdet : firstPairDet net i j < 0) :
    firstPairD2dPower net i j < 0 := by
  rw [firstPairD2dPower_apply]
  exact div_neg_of_pos_of_neg (firstPairD2dNum_pos net i j) hdet

/-- Whenever `firstPairDet net i j ≠ 0` in a well-posed network, the closed-form powers
`(firstPairCuePower net i j, firstPairD2dPower net i j)` achieve exact SINR equality
`singlePairCueSinr = net.gammaCMin i` and `singlePairD2dSinr = net.gammaDMin j`. -/
theorem firstPairPowers_sinr_eq (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} (hdet : firstPairDet net i j ≠ 0) :
    singlePairCueSinr net i j (firstPairCuePower net i j) (firstPairD2dPower net i j) =
      net.gammaCMin i ∧
    singlePairD2dSinr net i j (firstPairCuePower net i j) (firstPairD2dPower net i j) =
      net.gammaDMin j := by
  have hgCB : net.gCB i ≠ 0 := (IsWellPosed.gCB_pos i).ne'
  have hgD : net.gD j ≠ 0 := (IsWellPosed.gD_pos j).ne'
  have hnoise : totalNoise net ≠ 0 := (totalNoise_pos net).ne'
  have hgD_pos : 0 < net.gD j := IsWellPosed.gD_pos j
  have hgCB_pos : 0 < net.gCB i := IsWellPosed.gCB_pos i
  have hsumD : net.gammaDMin j * net.hDB j + net.gD j ≠ 0 := by
    have h1 : 0 ≤ net.gammaDMin j * net.hDB j :=
      mul_nonneg (IsWellPosed.gammaDMin_pos j).le (IsWellPosed.hDB_nonneg j)
    linarith
  have hsumC : net.gammaCMin i * net.hCD i j + net.gCB i ≠ 0 := by
    have h1 : 0 ≤ net.gammaCMin i * net.hCD i j :=
      mul_nonneg (IsWellPosed.gammaCMin_pos i).le (IsWellPosed.hCD_nonneg i j)
    linarith
  refine ⟨?_, ?_⟩
  · rw [singlePairCueSinr_apply, firstPairCuePower_apply, firstPairD2dPower_apply]
    set denC := net.gCB i * (net.gammaDMin j * net.hDB j + net.gD j) * totalNoise net
    have hdenC_ne : denC ≠ 0 := mul_ne_zero (mul_ne_zero hgCB hsumD) hnoise
    have hdenom :
        ((net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
          totalNoise net) / firstPairDet net i j * net.hDB j + totalNoise net =
        denC / firstPairDet net i j := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ hdet]
      congr 1
      rw [firstPairDet_apply]
      ring
    have hnum :
        ((net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
          totalNoise net) / firstPairDet net i j * net.gCB i =
        (net.gammaCMin i * denC) / firstPairDet net i j := by
      rw [div_mul_eq_mul_div]
      congr 1
      ring
    rw [hdenom, hnum, div_div_div_cancel_right₀ hdet, mul_div_cancel_right₀ _ hdenC_ne]
  · rw [singlePairD2dSinr_apply, firstPairCuePower_apply, firstPairD2dPower_apply]
    set denD := net.gD j * (net.gammaCMin i * net.hCD i j + net.gCB i) * totalNoise net
    have hdenD_ne : denD ≠ 0 := mul_ne_zero (mul_ne_zero hgD hsumC) hnoise
    have hdenom :
        ((net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
          totalNoise net) / firstPairDet net i j * net.hCD i j + totalNoise net =
        denD / firstPairDet net i j := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ hdet]
      congr 1
      rw [firstPairDet_apply]
      ring
    have hnum :
        ((net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
          totalNoise net) / firstPairDet net i j * net.gD j =
        (net.gammaDMin j * denD) / firstPairDet net i j := by
      rw [div_mul_eq_mul_div]
      congr 1
      ring
    rw [hdenom, hnum, div_div_div_cancel_right₀ hdet, mul_div_cancel_right₀ _ hdenD_ne]

/-- **Pareto-minimality and positive-determinant necessity**: any nonnegative power pair `(pC, pD)`
satisfying both single-RB QoS constraints in a well-posed network forces `0 < firstPairDet net i j`,
`firstPairCuePower net i j ≤ pC`, and `firstPairD2dPower net i j ≤ pD`. -/
theorem firstPairPowers_le_of_qos (net : D2DCellularNetwork n m) [IsWellPosed net]
    {i : Fin n} {j : Fin m} {pC pD : ℝ} (hpC : 0 ≤ pC) (hpD : 0 ≤ pD)
    (hc : net.gammaCMin i ≤ singlePairCueSinr net i j pC pD)
    (hd : net.gammaDMin j ≤ singlePairD2dSinr net i j pC pD) :
    0 < firstPairDet net i j ∧
      firstPairCuePower net i j ≤ pC ∧
      firstPairD2dPower net i j ≤ pD := by
  have hdenomC : 0 < pD * net.hDB j + totalNoise net :=
    add_pos_of_nonneg_of_pos (mul_nonneg hpD (IsWellPosed.hDB_nonneg j)) (totalNoise_pos net)
  have hdenomD : 0 < pC * net.hCD i j + totalNoise net :=
    add_pos_of_nonneg_of_pos (mul_nonneg hpC (IsWellPosed.hCD_nonneg i j)) (totalNoise_pos net)
  rw [singlePairCueSinr_apply, le_div_iff₀ hdenomC] at hc
  rw [singlePairD2dSinr_apply, le_div_iff₀ hdenomD] at hd
  have hlinC : net.gammaCMin i * totalNoise net ≤
      pC * net.gCB i - net.gammaCMin i * net.hDB j * pD := by
    linarith
  have hlinD : net.gammaDMin j * totalNoise net ≤
      pD * net.gD j - net.gammaDMin j * net.hCD i j * pC := by
    linarith
  have hcoeffC : 0 ≤ net.gammaCMin i * net.hDB j :=
    mul_nonneg (IsWellPosed.gammaCMin_pos i).le (IsWellPosed.hDB_nonneg j)
  have hcoeffD : 0 ≤ net.gammaDMin j * net.hCD i j :=
    mul_nonneg (IsWellPosed.gammaDMin_pos j).le (IsWellPosed.hCD_nonneg i j)
  have hmulC : (net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
      totalNoise net ≤ pC * firstPairDet net i j := by
    have hterm1 := mul_le_mul_of_nonneg_left hlinC (IsWellPosed.gD_pos (net := net) j).le
    have hterm2 := mul_le_mul_of_nonneg_left hlinD hcoeffC
    calc
      (net.gammaCMin i * net.gammaDMin j * net.hDB j + net.gammaCMin i * net.gD j) *
          totalNoise net
        = net.gD j * (net.gammaCMin i * totalNoise net) +
            (net.gammaCMin i * net.hDB j) * (net.gammaDMin j * totalNoise net) := by ring
      _ ≤ net.gD j * (pC * net.gCB i - net.gammaCMin i * net.hDB j * pD) +
            (net.gammaCMin i * net.hDB j) *
              (pD * net.gD j - net.gammaDMin j * net.hCD i j * pC) := add_le_add hterm1 hterm2
      _ = pC * firstPairDet net i j := by rw [firstPairDet_apply]; ring
  have hdet : 0 < firstPairDet net i j :=
    pos_of_mul_pos_right (lt_of_lt_of_le (firstPairCueNum_pos net i j) hmulC) hpC
  have hmulD : (net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
      totalNoise net ≤ pD * firstPairDet net i j := by
    have hterm1 := mul_le_mul_of_nonneg_left hlinD (IsWellPosed.gCB_pos (net := net) i).le
    have hterm2 := mul_le_mul_of_nonneg_left hlinC hcoeffD
    calc
      (net.gammaCMin i * net.gammaDMin j * net.hCD i j + net.gammaDMin j * net.gCB i) *
          totalNoise net
        = net.gCB i * (net.gammaDMin j * totalNoise net) +
            (net.gammaDMin j * net.hCD i j) * (net.gammaCMin i * totalNoise net) := by ring
      _ ≤ net.gCB i * (pD * net.gD j - net.gammaDMin j * net.hCD i j * pC) +
            (net.gammaDMin j * net.hCD i j) *
              (pC * net.gCB i - net.gammaCMin i * net.hDB j * pD) := add_le_add hterm1 hterm2
      _ = pD * firstPairDet net i j := by rw [firstPairDet_apply]; ring
  refine ⟨hdet, ?_, ?_⟩
  · rw [firstPairCuePower_apply, div_le_iff₀ hdet]
    exact hmulC
  · rw [firstPairD2dPower_apply, div_le_iff₀ hdet]
    exact hmulD

/-- In a well-posed network, there exists a nonnegative power pair `(pC, pD)` satisfying both
single-RB QoS constraints if and only if `0 < firstPairDet net i j`. -/
theorem exists_nonneg_firstPair_qos_iff_det_pos (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    (∃ pC pD : ℝ, 0 ≤ pC ∧ 0 ≤ pD ∧
      net.gammaCMin i ≤ singlePairCueSinr net i j pC pD ∧
      net.gammaDMin j ≤ singlePairD2dSinr net i j pC pD) ↔
    0 < firstPairDet net i j := by
  refine ⟨?_, fun hdet ↦ ?_⟩
  · rintro ⟨pC, pD, hpC, hpD, hc, hd⟩
    exact (firstPairPowers_le_of_qos net hpC hpD hc hd).1
  · obtain ⟨hsinrC, hsinrD⟩ := firstPairPowers_sinr_eq net hdet.ne'
    exact ⟨firstPairCuePower net i j, firstPairD2dPower net i j,
      (firstPairCuePower_pos_of_det_pos net hdet).le,
      (firstPairD2dPower_pos_of_det_pos net hdet).le,
      hsinrC.ge, hsinrD.ge⟩

/-- **Exact repaired admissibility criterion for the first D2D pair**: in a well-posed network,
there exists a box-bounded QoS-feasible power pair `(pC, pD)` if and only if
`0 < firstPairDet net i j`, `firstPairCuePower net i j ≤ net.pCMax`, and
`firstPairD2dPower net i j ≤ net.pDMax`. -/
theorem exists_feasible_firstPair_iff (net : D2DCellularNetwork n m) [IsWellPosed net]
    (i : Fin n) (j : Fin m) :
    (∃ pC pD : ℝ, 0 ≤ pC ∧ pC ≤ net.pCMax ∧ 0 ≤ pD ∧ pD ≤ net.pDMax ∧
      net.gammaCMin i ≤ singlePairCueSinr net i j pC pD ∧
      net.gammaDMin j ≤ singlePairD2dSinr net i j pC pD) ↔
    0 < firstPairDet net i j ∧
      firstPairCuePower net i j ≤ net.pCMax ∧
      firstPairD2dPower net i j ≤ net.pDMax := by
  refine ⟨?_, ?_⟩
  · rintro ⟨pC, pD, hpC0, hpCMax, hpD0, hpDMax, hc, hd⟩
    obtain ⟨hdet, hleC, hleD⟩ := firstPairPowers_le_of_qos net hpC0 hpD0 hc hd
    exact ⟨hdet, hleC.trans hpCMax, hleD.trans hpDMax⟩
  · rintro ⟨hdet, hleC, hleD⟩
    obtain ⟨hsinrC, hsinrD⟩ := firstPairPowers_sinr_eq net hdet.ne'
    exact ⟨firstPairCuePower net i j, firstPairD2dPower net i j,
      (firstPairCuePower_pos_of_det_pos net hdet).le, hleC,
      (firstPairD2dPower_pos_of_det_pos net hdet).le, hleD,
      hsinrC.ge, hsinrD.ge⟩

/-! ### 6. Intended-Domain Non-Vacuity and Negative-Determinant Counterexample -/

private noncomputable def wellPosedOneByOne (hCross pMax : ℝ) : D2DCellularNetwork 1 1 where
  bsPos := !₂[0, 0]
  cuePos := fun _ ↦ !₂[100, 0]
  d2dTxPos := fun _ ↦ !₂[200, 0]
  d2dRxPos := fun _ ↦ !₂[210, 0]
  gCB := fun _ ↦ 1
  gD := fun _ ↦ 1
  hDB := fun _ ↦ hCross
  hCD := fun _ _ ↦ hCross
  hDD := fun _ _ ↦ 1
  awgnNoise := 1
  procNoise := 1
  pCMax := pMax
  pDMax := pMax
  gammaCMin := fun _ ↦ 1
  gammaDMin := fun _ ↦ 1
  bandwidth := 1

private lemma wellPosedOneByOne_isWellPosed {hCross pMax : ℝ} (hh : 0 ≤ hCross) (hp : 0 < pMax) :
    IsWellPosed (wellPosedOneByOne hCross pMax) where
  awgnNoise_pos := by norm_num [wellPosedOneByOne]
  procNoise_nonneg := by norm_num [wellPosedOneByOne]
  gCB_pos := fun _ ↦ by norm_num [wellPosedOneByOne]
  gD_pos := fun _ ↦ by norm_num [wellPosedOneByOne]
  hDB_nonneg := fun _ ↦ hh
  hCD_nonneg := fun _ _ ↦ hh
  hDD_nonneg := fun _ _ ↦ by norm_num [wellPosedOneByOne]
  pCMax_pos := hp
  pDMax_pos := hp
  gammaCMin_pos := fun _ ↦ by norm_num [wellPosedOneByOne]
  gammaDMin_pos := fun _ ↦ by norm_num [wellPosedOneByOne]
  bandwidth_pos := by norm_num [wellPosedOneByOne]

/-- Joint non-vacuity witness on a multi-CUE, multi-D2D-per-RB network (`n = 2, m = 3`):
`firstPairMatrix net 0 0` is a nonsingular M-matrix (`0 < firstPairDet net 0 0`), the closed-form
Cramer powers are strictly positive and within the power budgets, and a feasible power allocation
exists. -/
theorem firstPair_positive_det_witness :
    ∃ net : D2DCellularNetwork 2 3,
      IsWellPosed net ∧
      (firstPairMatrix net 0 0).IsNonsingularMMatrix ∧
      0 < firstPairDet net 0 0 ∧
      0 < firstPairCuePower net 0 0 ∧
      0 < firstPairD2dPower net 0 0 ∧
      firstPairCuePower net 0 0 ≤ net.pCMax ∧
      firstPairD2dPower net 0 0 ≤ net.pDMax ∧
      (∃ pC pD : ℝ, 0 ≤ pC ∧ pC ≤ net.pCMax ∧ 0 ≤ pD ∧ pD ≤ net.pDMax ∧
        net.gammaCMin 0 ≤ singlePairCueSinr net 0 0 pC pD ∧
        net.gammaDMin 0 ≤ singlePairD2dSinr net 0 0 pC pD) := by
  let net : D2DCellularNetwork 2 3 := {
    bsPos := !₂[0, 0]
    cuePos := ![!₂[100, 0], !₂[0, 150]]
    d2dTxPos := ![!₂[200, 0], !₂[0, 200], !₂[-200, 0]]
    d2dRxPos := ![!₂[210, 0], !₂[0, 210], !₂[-210, 0]]
    gCB := fun _ ↦ 1
    gD := fun _ ↦ 2
    hDB := fun _ ↦ 1 / 4
    hCD := fun _ _ ↦ 1 / 4
    hDD := fun _ _ ↦ 1 / 4
    awgnNoise := 1
    procNoise := 1
    pCMax := 4
    pDMax := 2
    gammaCMin := fun _ ↦ 1
    gammaDMin := fun _ ↦ 1
    bandwidth := 10
  }
  have hwp : IsWellPosed net := {
    awgnNoise_pos := by norm_num [net]
    procNoise_nonneg := by norm_num [net]
    gCB_pos := fun _ ↦ by norm_num [net]
    gD_pos := fun _ ↦ by norm_num [net]
    hDB_nonneg := fun _ ↦ by norm_num [net]
    hCD_nonneg := fun _ _ ↦ by norm_num [net]
    hDD_nonneg := fun _ _ ↦ by norm_num [net]
    pCMax_pos := by norm_num [net]
    pDMax_pos := by norm_num [net]
    gammaCMin_pos := fun _ ↦ by norm_num [net]
    gammaDMin_pos := fun _ ↦ by norm_num [net]
    bandwidth_pos := by norm_num [net]
  }
  have hdet : 0 < firstPairDet net 0 0 := by
    simp only [firstPairDet_apply, net]
    norm_num
  have hcMax : firstPairCuePower net 0 0 ≤ net.pCMax := by
    simp only [firstPairCuePower_apply, firstPairDet_apply, totalNoise_apply, net]
    norm_num
  have hdMax : firstPairD2dPower net 0 0 ≤ net.pDMax := by
    simp only [firstPairD2dPower_apply, firstPairDet_apply, totalNoise_apply, net]
    norm_num
  refine ⟨net, hwp, ?_, hdet, ?_, ?_, hcMax, hdMax, ?_⟩
  · exact (firstPairMatrix_isNonsingularMMatrix_iff net 0 0).mpr hdet
  · exact firstPairCuePower_pos_of_det_pos net hdet
  · exact firstPairD2dPower_pos_of_det_pos net hdet
  · exact (exists_feasible_firstPair_iff net 0 0).mpr ⟨hdet, hcMax, hdMax⟩

/-- Counterexample to the raw upper-bound admissibility test (`bare_conf.tex:326` and Algorithm 1
line 340): on a concrete well-posed `n = 1, m = 1` network with strong cross-channel interference
(`firstPairDet net 0 0 < 0`), both closed-form Cramer powers `firstPairCuePower net 0 0` and
`firstPairD2dPower net 0 0` are strictly negative—hence satisfy `≤ net.pCMax` and `≤ net.pDMax`—yet
no nonnegative QoS-feasible power pair exists. -/
theorem firstPair_negative_det_counterexample :
    ∃ net : D2DCellularNetwork 1 1,
      IsWellPosed net ∧
      firstPairDet net 0 0 < 0 ∧
      firstPairCuePower net 0 0 < 0 ∧
      firstPairD2dPower net 0 0 < 0 ∧
      firstPairCuePower net 0 0 ≤ net.pCMax ∧
      firstPairD2dPower net 0 0 ≤ net.pDMax ∧
      ¬ ∃ pC pD : ℝ, 0 ≤ pC ∧ 0 ≤ pD ∧
        net.gammaCMin 0 ≤ singlePairCueSinr net 0 0 pC pD ∧
        net.gammaDMin 0 ≤ singlePairD2dSinr net 0 0 pC pD := by
  let net : D2DCellularNetwork 1 1 := wellPosedOneByOne 2 10
  have hwp : IsWellPosed net := wellPosedOneByOne_isWellPosed (by norm_num) (by norm_num)
  have hdet : firstPairDet net 0 0 < 0 := by
    simp only [firstPairDet_apply, net, wellPosedOneByOne]
    norm_num
  have hcNeg : firstPairCuePower net 0 0 < 0 := firstPairCuePower_neg_of_det_neg net hdet
  have hdNeg : firstPairD2dPower net 0 0 < 0 := firstPairD2dPower_neg_of_det_neg net hdet
  have hcMax : firstPairCuePower net 0 0 ≤ net.pCMax := hcNeg.le.trans hwp.pCMax_pos.le
  have hdMax : firstPairD2dPower net 0 0 ≤ net.pDMax := hdNeg.le.trans hwp.pDMax_pos.le
  refine ⟨net, hwp, hdet, hcNeg, hdNeg, hcMax, hdMax, ?_⟩
  rw [exists_nonneg_firstPair_qos_iff_det_pos net 0 0]
  exact hdet.not_gt

end

end Papers.arxiv_2112_10494
