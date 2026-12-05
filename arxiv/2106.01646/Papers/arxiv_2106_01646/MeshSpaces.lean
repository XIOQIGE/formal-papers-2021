module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.EnergySpaces

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Boundary Element Meshes, Piecewise-Constant Spaces `S_h^0`, and Piecewise-Linear Spaces `S_h^1`

Time-interval meshes on `(0, T)`, quasi-uniformity, piecewise-constant spaces `S_h^0(0, T)` and
`S_h^0(\Sigma)` with `L^2` projections `P_h`, and the continuous left-zero piecewise-linear space
`S_h^1(0, T)` with `L^2` projection `Q_h` from Sections 4–5 of Steinbach, Urzúa-Torres, and Zank
(`arXiv:2106.01646v1`), using standard Lean axioms.

## Main declarations

* `TimeIntervalMesh`, `uniformTimeMesh`, `IsQuasiUniformMesh`: mesh and quasi-uniformity.
* `piecewiseConstSubmoduleL2`, `l2ProjPiecewiseConst`, `l2ProjPiecewiseConstSigma`,
  `piecewiseConstSpaceSigma`: piecewise-constant spaces `S_h^0` and projections `P_h`.
* `piecewiseLinLeftZeroHatFun`, `piecewiseLinLeftZeroSubmoduleH1`, `l2ProjPiecewiseLin`: `S_h^1`.

## Source correspondence & errata

`paper.tex`, Sections 4–5 (`lines 960–1025`). Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

private lemma coeFn_finset_sum_l2 {T : ℝ} {ι : Type*} (s : Finset ι) (f : ι → L2Interval T) :
    ((∑ i ∈ s, f i : L2Interval T) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ ∑ i ∈ s, (f i : ℝ → ℝ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 T))] with t ht
             rw [Finset.sum_empty, ht, Finset.sum_empty, Pi.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma eqOn_Icc_of_ae_eq {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hae : f =ᵐ[volume.restrict (Set.Ioo 0 T)] g)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    Set.EqOn f g (Set.Icc 0 T) :=
  (Measure.eqOn_Ioo_of_ae_eq volume hae (hf.mono Set.Ioo_subset_Icc_self)
    (hg.mono Set.Ioo_subset_Icc_self)).of_subset_closure hf hg Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])

private lemma norm_sub_le_of_inner_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u p v : E} (h : ⟪u - p, p - v⟫_ℝ = 0) : ‖u - p‖ ≤ ‖u - v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [show u - v = (u - p) + (p - v) from by abel, norm_add_sq_real, h]
    linarith [sq_nonneg ‖p - v‖]

/-! ### 1. Boundary Element Mesh and Quasi-Uniformity -/

/-- Partition `0 = t_0 < t_1 < \dots < t_N = T` of `(0, T)` into `N` open boundary elements. -/
structure TimeIntervalMesh (T : ℝ) (N : ℕ) where
  /-- Strictly increasing mesh nodes `t_0 < t_1 < \dots < t_N`. -/
  nodes : Fin (N + 1) → ℝ
  /-- Left endpoint condition `t_0 = 0`. -/
  nodes_zero : nodes 0 = 0
  /-- Right endpoint condition `t_N = T`. -/
  nodes_last : nodes (Fin.last N) = T
  /-- Strict monotonicity `i < j \implies t_i < t_j`. -/
  strictMono_nodes : StrictMono nodes

/-- Length `|\tau_i| = t_{i+1} - t_i` of the `i`-th element of a `TimeIntervalMesh`. -/
def TimeIntervalMesh.elemLen {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) : ℝ :=
  M.nodes i.succ - M.nodes i.castSucc
/-- Definitional expansion of `TimeIntervalMesh.elemLen`. -/
theorem TimeIntervalMesh.elemLen_def {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    M.elemLen i = M.nodes i.succ - M.nodes i.castSucc := by rfl
/-- Positivity `|\tau_i| > 0` of every element length in `TimeIntervalMesh`. -/
theorem TimeIntervalMesh.elemLen_pos {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    0 < M.elemLen i := sub_pos.mpr (M.strictMono_nodes (Fin.castSucc_lt_succ (i := i)))
/-- Any `TimeIntervalMesh` on `(0, T)` with `T > 0` has at least one element (`N > 0`). -/
theorem TimeIntervalMesh.numElem_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N) :
    0 < N := Nat.pos_of_ne_zero fun h ↦ by
  subst h; linarith [M.nodes_last, M.nodes_zero, show M.nodes (Fin.last 0) = M.nodes 0 from rfl]
/-- Every node `t_k` of a `TimeIntervalMesh` lies in `[0, T]`. -/
theorem TimeIntervalMesh.nodes_mem_Icc {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (k : Fin (N + 1)) : M.nodes k ∈ Set.Icc 0 T :=
  ⟨le_trans (le_of_eq M.nodes_zero.symm) (M.strictMono_nodes.monotone (Fin.zero_le k)),
   le_trans (M.strictMono_nodes.monotone (Fin.le_last k)) (le_of_eq M.nodes_last)⟩
/-- Open element interval `\tau_i = (t_i, t_{i+1})` of a `TimeIntervalMesh`. -/
def TimeIntervalMesh.elemInterval {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    Set ℝ := Set.Ioo (M.nodes i.castSucc) (M.nodes i.succ)
/-- Definitional expansion of `TimeIntervalMesh.elemInterval`. -/
theorem TimeIntervalMesh.elemInterval_def {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    M.elemInterval i = Set.Ioo (M.nodes i.castSucc) (M.nodes i.succ) := by rfl
/-- Every element interval `\tau_i` is contained in `(0, T)`. -/
theorem TimeIntervalMesh.elemInterval_subset_Ioo {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : M.elemInterval i ⊆ Set.Ioo 0 T := fun _ ht ↦
  ⟨lt_of_le_of_lt (M.nodes_mem_Icc i.castSucc).1 ht.1,
   lt_of_lt_of_le ht.2 (M.nodes_mem_Icc i.succ).2⟩
/-- Distinct elements `\tau_i` and `\tau_j` (`i \ne j`) of a `TimeIntervalMesh` are disjoint. -/
theorem TimeIntervalMesh.pairwiseDisjoint_elemInterval {T : ℝ} {N : ℕ}
    (M : TimeIntervalMesh T N) : Pairwise (Function.onFun Disjoint M.elemInterval) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro t hti htj
  rcases lt_or_gt_of_ne hij with h | h <;>
    have := M.strictMono_nodes.monotone (Fin.succ_le_castSucc_iff.mpr h) <;>
    linarith [hti.1, hti.2, htj.1, htj.2]
/-- Almost every point of `(0, T)` belongs to some open mesh element `\tau_i`. -/
theorem TimeIntervalMesh.elemInterval_ae_partition {T : ℝ} (_hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∃ i : Fin N, t ∈ M.elemInterval i := by
  have hnull : ∀ᵐ t ∂volume, t ∉ Set.range M.nodes := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using
      (Set.finite_range M.nodes).measure_zero volume
  filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem measurableSet_Ioo] with t ht_node ht
  let A := Finset.univ.filter (fun k ↦ M.nodes k < t)
  let k₀ := A.max' ⟨0, by simp [A, M.nodes_zero, ht.1]⟩
  have hk₀_lt : M.nodes k₀ < t := (Finset.mem_filter.mp (Finset.max'_mem A _)).2
  have hk₀_N : k₀.1 < N := by_contra fun hge ↦ by
    have : k₀ = Fin.last N := Fin.ext (by have := k₀.isLt; simp; omega)
    rw [this, M.nodes_last] at hk₀_lt; linarith [ht.2]
  let i : Fin N := ⟨k₀.1, hk₀_N⟩
  have hle : t ≤ M.nodes i.succ := by_contra fun hlt ↦
    (not_le.mpr (Fin.castSucc_lt_succ (i := i)))
      (Finset.le_max' A i.succ (by simp [A, not_le.mp hlt]))
  exact ⟨i, ⟨hk₀_lt, lt_of_le_of_ne hle fun heq ↦ ht_node ⟨i.succ, heq.symm⟩⟩⟩
/-- Maximal mesh size `h = \max_i |\tau_i|` of a non-empty `TimeIntervalMesh`. -/
def TimeIntervalMesh.maxMeshSize {T : ℝ} {N : ℕ} (hN : 0 < N) (M : TimeIntervalMesh T N) : ℝ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  Finset.univ.sup' Finset.univ_nonempty M.elemLen
/-- Every element length is bounded above by `TimeIntervalMesh.maxMeshSize`. -/
theorem TimeIntervalMesh.elemLen_le_maxMeshSize {T : ℝ} {N : ℕ} (hN : 0 < N)
    (M : TimeIntervalMesh T N) (i : Fin N) : M.elemLen i ≤ M.maxMeshSize hN :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  Finset.le_sup' M.elemLen (Finset.mem_univ i)
/-- Positivity `h > 0` of `TimeIntervalMesh.maxMeshSize`. -/
theorem TimeIntervalMesh.maxMeshSize_pos {T : ℝ} {N : ℕ} (hN : 0 < N) (M : TimeIntervalMesh T N) :
    0 < M.maxMeshSize hN := (M.elemLen_pos ⟨0, hN⟩).trans_le (M.elemLen_le_maxMeshSize hN ⟨0, hN⟩)

/-- Uniform partition of `(0, T)` into `N` equal subintervals of length `T / N`. -/
def uniformTimeMesh {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) : TimeIntervalMesh T N where
  nodes := fun k ↦ (k : ℝ) * (T / (N : ℝ))
  nodes_zero := by simp
  nodes_last := by simp only [Fin.val_last]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  strictMono_nodes := fun _ _ h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (by positivity)
/-- Uniform node values `t_k = k (T / N)`. -/
theorem uniformTimeMesh_nodes {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (k : Fin (N + 1)) :
    (uniformTimeMesh hT N hN).nodes k = (k : ℝ) * (T / (N : ℝ)) := by rfl
/-- Uniform element length `|\tau_i| = T / N`. -/
@[simp] theorem uniformTimeMesh_elemLen {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniformTimeMesh hT N hN).elemLen i = T / (N : ℝ) := by
  simp only [TimeIntervalMesh.elemLen_def, uniformTimeMesh_nodes, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]; ring
/-- Uniform maximal mesh size `h = T / N`. -/
@[simp] theorem uniformTimeMesh_maxMeshSize {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    (uniformTimeMesh hT N hN).maxMeshSize hN = T / (N : ℝ) :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by rw [uniformTimeMesh_elemLen])
    (by simpa only [uniformTimeMesh_elemLen] using
      (uniformTimeMesh hT N hN).elemLen_le_maxMeshSize hN ⟨0, hN⟩)

/-- Quasi-uniformity condition `c_{\mathrm{qu}} h \le |\tau_i|` on a boundary element mesh. -/
structure IsQuasiUniformMesh {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)
    (c_qu : ℝ) : Prop where
  /-- Positivity of the quasi-uniformity constant `c_{\mathrm{qu}}`. -/
  pos : 0 < c_qu
  /-- Element-wise lower bound `c_{\mathrm{qu}} h \le |\tau_i|`. -/
  le_elemLen : ∀ i : Fin N, c_qu * M.maxMeshSize (M.numElem_pos hT) ≤ M.elemLen i
/-- Every uniform mesh `uniformTimeMesh` is quasi-uniform with constant `c_{\mathrm{qu}} = 1`. -/
theorem isQuasiUniformMesh_uniformTimeMesh {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    IsQuasiUniformMesh hT (uniformTimeMesh hT N hN) 1 where
  pos := zero_lt_one
  le_elemLen := fun i ↦ by rw [one_mul, uniformTimeMesh_maxMeshSize, uniformTimeMesh_elemLen]

/-! ### 2. Piecewise-Constant BEM Spaces `S_h^0` and `L^2`-Projection `P_h` -/

private lemma integral_elemInterval_const {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N)
    {s : Set ℝ} (hsub : M.elemInterval i ⊆ s) :
    ∫ t in s, (M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = M.elemLen i := by
  rw [TimeIntervalMesh.elemInterval_def, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, ← TimeIntervalMesh.elemInterval_def,
    Set.inter_eq_left.mpr hsub, TimeIntervalMesh.elemInterval_def, setIntegral_const, Measure.real,
    Real.volume_Ioo, ← TimeIntervalMesh.elemLen_def, ENNReal.toReal_ofReal (M.elemLen_pos i).le,
    smul_eq_mul, mul_one]

private lemma memLp_piecewiseConstBasis {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    MemLp ((M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
      (volume.restrict (Set.Ioo 0 T)) :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  (memLp_const (1 : ℝ)).indicator
    (by rw [TimeIntervalMesh.elemInterval_def]; exact measurableSet_Ioo.nullMeasurableSet)

/-- Piecewise-constant basis function `\varphi_i = \mathbf{1}_{\tau_i}` in `L^2(0, T)`. -/
def piecewiseConstBasisL2 {T : ℝ} (_hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    L2Interval T :=
  (memLp_piecewiseConstBasis M i).toLp ((M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)))

section PiecewiseConstInterval
variable {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)

/-- Almost-everywhere pointwise representation of `piecewiseConstBasisL2`. -/
theorem coeFn_piecewiseConstBasisL2 (i : Fin N) :
    (piecewiseConstBasisL2 hT M i : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      (M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp (memLp_piecewiseConstBasis M i)

private lemma coeFn_smul_piecewiseConstBasis (c : ℝ) (i : Fin N) :
    ((c • piecewiseConstBasisL2 hT M i : L2Interval T) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 T)]
      fun s ↦ c * (M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s := by
  filter_upwards [Lp.coeFn_smul c (piecewiseConstBasisL2 hT M i),
    coeFn_piecewiseConstBasisL2 hT M i] with s h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]

/-- `L^2` orthogonality `\langle \varphi_i, \varphi_j \rangle = \delta_{ij}|\tau_i|`. -/
theorem inner_piecewiseConstBasisL2 (i j : Fin N) :
    ⟪piecewiseConstBasisL2 hT M i, piecewiseConstBasisL2 hT M j⟫_ℝ =
      if i = j then M.elemLen i else 0 := by
  have hpt : (fun t ↦ (M.elemInterval j).indicator (fun _ ↦ (1 : ℝ)) t *
      (M.elemInterval i).indicator (fun _ ↦ (1 : ℝ)) t) =
      (M.elemInterval j ∩ M.elemInterval i).indicator (fun _ ↦ (1 : ℝ)) := funext fun t ↦ by
    by_cases hj : t ∈ M.elemInterval j <;> by_cases hi : t ∈ M.elemInterval i <;> simp [hj, hi]
  rw [inner_l2Interval, integral_congr_ae (by
    filter_upwards [coeFn_piecewiseConstBasisL2 hT M i, coeFn_piecewiseConstBasisL2 hT M j] with
      t h1 h2; rw [h1, h2]), hpt]
  by_cases hij : i = j
  · subst hij; simpa only [↓reduceIte, Set.inter_self] using
      integral_elemInterval_const M i (M.elemInterval_subset_Ioo i)
  · simp [hij, (M.pairwiseDisjoint_elemInterval (Ne.symm hij)).inter_eq]

/-- Linear independence of `\varphi_0, \dots, \varphi_{N-1}` in `L^2(0, T)`. -/
theorem linearIndependent_piecewiseConstBasisL2 :
    LinearIndependent ℝ (piecewiseConstBasisL2 hT M) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h := congr_arg (fun x ↦ ⟪x, piecewiseConstBasisL2 hT M j⟫_ℝ) hc
  simp only [inner_zero_left, sum_inner, inner_smul_left, RCLike.conj_to_real,
    inner_piecewiseConstBasisL2] at h
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij]) (by simp)] at h
  simp only [↓reduceIte] at h; exact (mul_eq_zero.mp h).resolve_right (M.elemLen_pos j).ne'

/-- Inner product of `u \in L^2(0, T)` with `\varphi_i` equals `\int_{t_i}^{t_{i+1}} u(s)\,ds`. -/
theorem inner_piecewiseConstBasisL2_eq_integral (u : L2Interval T) (i : Fin N) :
    ⟪u, piecewiseConstBasisL2 hT M i⟫_ℝ =
      ∫ s in M.nodes i.castSucc..M.nodes i.succ, (u : ℝ → ℝ) s := by
  rw [inner_l2Interval, integral_congr_ae (by
    filter_upwards [coeFn_piecewiseConstBasisL2 hT M i] with s hs
    rw [hs]; by_cases hsi : s ∈ M.elemInterval i <;> simp [hsi] :
    (fun s ↦ (piecewiseConstBasisL2 hT M i : ℝ → ℝ) s * (u : ℝ → ℝ) s) =ᵐ[volume.restrict
      (Set.Ioo 0 T)] fun s ↦ (M.elemInterval i).indicator (u : ℝ → ℝ) s),
    TimeIntervalMesh.elemInterval_def, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, ← TimeIntervalMesh.elemInterval_def,
    Set.inter_eq_left.mpr (M.elemInterval_subset_Ioo i), TimeIntervalMesh.elemInterval_def,
    intervalIntegral.integral_of_le (M.strictMono_nodes (Fin.castSucc_lt_succ)).le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Piecewise-constant space `S_h^0(0, T) \subset L^2(0, T)`. -/
def piecewiseConstSubmoduleL2 : Submodule ℝ (L2Interval T) :=
  Submodule.span ℝ (Set.range (piecewiseConstBasisL2 hT M))
/-- Definitional expansion of `piecewiseConstSubmoduleL2`. -/
theorem piecewiseConstSubmoduleL2_def : piecewiseConstSubmoduleL2 hT M =
    Submodule.span ℝ (Set.range (piecewiseConstBasisL2 hT M)) := by rfl
/-- Finite-dimensionality of `S_h^0(0, T) \subset L^2(0, T)`. -/
instance finiteDimensional_piecewiseConstSubmoduleL2 :
    FiniteDimensional ℝ (piecewiseConstSubmoduleL2 hT M) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- Completeness of `S_h^0(0, T) \subset L^2(0, T)`. -/
instance completeSpace_piecewiseConstSubmoduleL2 :
    CompleteSpace (piecewiseConstSubmoduleL2 hT M) := FiniteDimensional.completeSpace ℝ _
/-- `L^2(0, T)` orthogonal projection `P_h : L^2(0, T) \to S_h^0(0, T)`. -/
def l2ProjPiecewiseConst : L2Interval T →L[ℝ] L2Interval T :=
  ∑ i : Fin N, ((M.elemLen i)⁻¹ • innerSL ℝ (piecewiseConstBasisL2 hT M i)).smulRight
    (piecewiseConstBasisL2 hT M i)
/-- Definitional expansion of `l2ProjPiecewiseConst`. -/
theorem l2ProjPiecewiseConst_def : l2ProjPiecewiseConst hT M =
    ∑ i : Fin N, ((M.elemLen i)⁻¹ • innerSL ℝ (piecewiseConstBasisL2 hT M i)).smulRight
      (piecewiseConstBasisL2 hT M i) := by rfl
/-- Evaluation formula for `l2ProjPiecewiseConst`. -/
@[simp] theorem l2ProjPiecewiseConst_apply (u : L2Interval T) :
    l2ProjPiecewiseConst hT M u = ∑ i : Fin N,
      (⟪u, piecewiseConstBasisL2 hT M i⟫_ℝ / M.elemLen i) • piecewiseConstBasisL2 hT M i := by
  simp only [l2ProjPiecewiseConst_def, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm _ u, div_eq_inv_mul]
/-- The image of `l2ProjPiecewiseConst hT M` lies in `S_h^0(0, T)`. -/
theorem l2ProjPiecewiseConst_mem (u : L2Interval T) :
    l2ProjPiecewiseConst hT M u ∈ piecewiseConstSubmoduleL2 hT M := by
  rw [l2ProjPiecewiseConst_apply, piecewiseConstSubmoduleL2_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- Orthogonality of `u - P_h u` to `S_h^0(0, T)` in `L^2(0, T)`. -/
theorem inner_sub_l2ProjPiecewiseConst (u : L2Interval T) :
    ∀ v_h ∈ piecewiseConstSubmoduleL2 hT M, ⟪u - l2ProjPiecewiseConst hT M u, v_h⟫_ℝ = 0 := by
  have hle : piecewiseConstSubmoduleL2 hT M ≤
      LinearMap.ker (innerSL ℝ (u - l2ProjPiecewiseConst hT M u)).toLinearMap := by
    rw [piecewiseConstSubmoduleL2_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, inner_sub_right, l2ProjPiecewiseConst_apply, inner_sum, inner_smul_right,
      inner_piecewiseConstBasisL2, real_inner_comm]
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [Ne.symm hij]) (by simp)]
    simp only [↓reduceIte]; rw [div_mul_cancel₀ _ (M.elemLen_pos j).ne', sub_self]
  exact fun v_h hv_h ↦ hle hv_h
private lemma l2ProjPiecewiseConst_eq_starProjection (u : L2Interval T) :
    l2ProjPiecewiseConst hT M u = (piecewiseConstSubmoduleL2 hT M).starProjection u :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (l2ProjPiecewiseConst_mem hT M u)
    (inner_sub_l2ProjPiecewiseConst hT M u)).symm
/-- Projection identity `P_h u_h = u_h` for `u_h \in S_h^0(0, T)`. -/
theorem l2ProjPiecewiseConst_eq_self {u_h : L2Interval T}
    (hu_h : u_h ∈ piecewiseConstSubmoduleL2 hT M) : l2ProjPiecewiseConst hT M u_h = u_h := by
  rw [l2ProjPiecewiseConst_eq_starProjection, Submodule.starProjection_eq_self_iff.mpr hu_h]
/-- Contraction property `‖P_h u‖_{L^2(0, T)} \le ‖u‖_{L^2(0, T)}`. -/
theorem norm_l2ProjPiecewiseConst_le (u : L2Interval T) : ‖l2ProjPiecewiseConst hT M u‖ ≤ ‖u‖ := by
  rw [l2ProjPiecewiseConst_eq_starProjection]; exact Submodule.norm_starProjection_apply_le _ u
/-- Best-approximation property `‖u - P_h u‖ \le ‖u - v_h‖` for all `v_h \in S_h^0(0, T)`. -/
theorem norm_sub_l2ProjPiecewiseConst_le_of_mem (u : L2Interval T) {v_h : L2Interval T}
    (hv_h : v_h ∈ piecewiseConstSubmoduleL2 hT M) : ‖u - l2ProjPiecewiseConst hT M u‖ ≤ ‖u - v_h‖ :=
  norm_sub_le_of_inner_sub_eq_zero (inner_sub_l2ProjPiecewiseConst hT M u _
    (Submodule.sub_mem _ (l2ProjPiecewiseConst_mem hT M u) hv_h))
/-- Almost-everywhere evaluation `(P_h u)(t) = |\tau_i|^{-1} \int_{t_i}^{t_{i+1}} u(s)\,ds`. -/
theorem coeFn_l2ProjPiecewiseConst_on_elem (u : L2Interval T) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (M.elemInterval i), (l2ProjPiecewiseConst hT M u : ℝ → ℝ) t =
      (M.elemLen i)⁻¹ * ∫ s in M.nodes i.castSucc..M.nodes i.succ, (u : ℝ → ℝ) s := by
  filter_upwards [ae_mono (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl)
      (coeFn_finset_sum_l2 Finset.univ fun j ↦
        (⟪u, piecewiseConstBasisL2 hT M j⟫_ℝ / M.elemLen j) • piecewiseConstBasisL2 hT M j),
    ae_mono (Measure.restrict_mono (M.elemInterval_subset_Ioo i) le_rfl)
      (ae_all_iff.mpr fun j ↦ coeFn_smul_piecewiseConstBasis hT M _ j),
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (M.elemInterval i))] with t h1 h2 hti
  rw [l2ProjPiecewiseConst_apply, h1, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [h2 j, Set.indicator_of_notMem (Set.disjoint_left.mp
      (M.pairwiseDisjoint_elemInterval hji.symm) hti), mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), h2 i,
    inner_piecewiseConstBasisL2_eq_integral hT M u i, div_eq_inv_mul,
    Set.indicator_of_mem hti, mul_one]

end PiecewiseConstInterval

private lemma l2ToHHalfRightZeroSigmaDual_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (l2ToHHalfRightZeroSigmaDual hT) := fun u v huv ↦ by
  have h1 : WithLp.fst u = WithLp.fst v := volterraL2_injective hT (by
    rw [← volterraSigma_fst, ← volterraSigma_fst,
      ← volterraHHalf_l2_fst_val, ← volterraHHalf_l2_fst_val, huv])
  have h2 : WithLp.snd u = WithLp.snd v := volterraL2_injective hT (by
    rw [← volterraSigma_snd, ← volterraSigma_snd,
      ← volterraHHalf_l2_snd_val, ← volterraHHalf_l2_snd_val, huv])
  exact WithLp.ofLp_injective (p := 2) (Prod.ext h1 h2)

section PiecewiseConstSigma
variable {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
variable (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)

/-- Global piecewise-constant basis `\varphi_k \in L^2(\Sigma)` for `k : Fin (N₀ + NL)`. -/
def piecewiseConstBasisSigmaL2 (k : Fin (N₀ + NL)) : L2Sigma T := Fin.addCases
  (fun i : Fin N₀ ↦ WithLp.toLp 2 (piecewiseConstBasisL2 hT M₀ i, (0 : L2Interval T)))
  (fun j : Fin NL ↦ WithLp.toLp 2 ((0 : L2Interval T), piecewiseConstBasisL2 hT ML j)) k
/-- Definitional expansion of `piecewiseConstBasisSigmaL2`. -/
theorem piecewiseConstBasisSigmaL2_def (k : Fin (N₀ + NL)) : piecewiseConstBasisSigmaL2 hT M₀ ML k =
    Fin.addCases
      (fun i : Fin N₀ ↦ WithLp.toLp 2 (piecewiseConstBasisL2 hT M₀ i, (0 : L2Interval T)))
      (fun j : Fin NL ↦ WithLp.toLp 2 ((0 : L2Interval T), piecewiseConstBasisL2 hT ML j)) k := by
  rfl
private lemma sum_piecewiseConstBasisSigmaL2 (c : Fin (N₀ + NL) → ℝ) :
    ∑ k, c k • piecewiseConstBasisSigmaL2 hT M₀ ML k = WithLp.toLp 2
      (∑ i, c (Fin.castAdd NL i) • piecewiseConstBasisL2 hT M₀ i,
       ∑ j, c (Fin.natAdd N₀ j) • piecewiseConstBasisL2 hT ML j) := by
  apply WithLp.ofLp_injective (p := 2); ext1 <;>
    simp [Fin.sum_univ_add, piecewiseConstBasisSigmaL2_def, Prod.fst_sum, Prod.snd_sum]
/-- Linear independence of the global piecewise-constant basis in `L^2(\Sigma)`. -/
theorem linearIndependent_piecewiseConstBasisSigmaL2 :
    LinearIndependent ℝ (piecewiseConstBasisSigmaL2 hT M₀ ML) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [sum_piecewiseConstBasisSigmaL2] at hc
  exact Fin.addCases
    (Fintype.linearIndependent_iff.mp (linearIndependent_piecewiseConstBasisL2 hT M₀) _
      (congr_arg (fun z : L2Sigma T ↦ (WithLp.ofLp z).1) hc))
    (Fintype.linearIndependent_iff.mp (linearIndependent_piecewiseConstBasisL2 hT ML) _
      (congr_arg (fun z : L2Sigma T ↦ (WithLp.ofLp z).2) hc))
/-- Piecewise-constant space `S_h^0(\Sigma) \subset L^2(\Sigma)`. -/
def piecewiseConstSubmoduleSigmaL2 : Submodule ℝ (L2Sigma T) :=
  Submodule.span ℝ (Set.range (piecewiseConstBasisSigmaL2 hT M₀ ML))
/-- Definitional expansion of `piecewiseConstSubmoduleSigmaL2`. -/
theorem piecewiseConstSubmoduleSigmaL2_def : piecewiseConstSubmoduleSigmaL2 hT M₀ ML =
    Submodule.span ℝ (Set.range (piecewiseConstBasisSigmaL2 hT M₀ ML)) := by rfl
/-- Finite-dimensionality of `S_h^0(\Sigma) \subset L^2(\Sigma)`. -/
instance finiteDimensional_piecewiseConstSubmoduleSigmaL2 :
    FiniteDimensional ℝ (piecewiseConstSubmoduleSigmaL2 hT M₀ ML) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- Completeness of `S_h^0(\Sigma) \subset L^2(\Sigma)`. -/
instance completeSpace_piecewiseConstSubmoduleSigmaL2 :
    CompleteSpace (piecewiseConstSubmoduleSigmaL2 hT M₀ ML) := FiniteDimensional.completeSpace ℝ _

/-- Componentwise membership characterization in `S_h^0(\Sigma) \subset L^2(\Sigma)`. -/
theorem mem_piecewiseConstSubmoduleSigmaL2_iff (z : L2Sigma T) :
    z ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML ↔
      WithLp.fst z ∈ piecewiseConstSubmoduleL2 hT M₀ ∧
        WithLp.snd z ∈ piecewiseConstSubmoduleL2 hT ML := by
  simp only [piecewiseConstSubmoduleSigmaL2_def, piecewiseConstSubmoduleL2_def,
    Submodule.mem_span_range_iff_exists_fun, sum_piecewiseConstBasisSigmaL2]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨⟨c ∘ Fin.castAdd NL, rfl⟩, ⟨c ∘ Fin.natAdd N₀, rfl⟩⟩
  · rintro ⟨⟨c₀, hc₀⟩, ⟨cL, hcL⟩⟩
    exact ⟨Fin.addCases c₀ cL, by simp only [Fin.addCases_left, Fin.addCases_right, hc₀, hcL]; rfl⟩

/-- Componentwise `L^2(\Sigma)` orthogonal projection `P_h = (P_{h,0}, P_{h,L})`. -/
def l2ProjPiecewiseConstSigma : L2Sigma T →L[ℝ] L2Sigma T :=
  prodMapL2Sigma (l2ProjPiecewiseConst hT M₀) (l2ProjPiecewiseConst hT ML)
/-- Definitional expansion of `l2ProjPiecewiseConstSigma`. -/
theorem l2ProjPiecewiseConstSigma_def : l2ProjPiecewiseConstSigma hT M₀ ML =
    prodMapL2Sigma (l2ProjPiecewiseConst hT M₀) (l2ProjPiecewiseConst hT ML) := by rfl
/-- First component of `l2ProjPiecewiseConstSigma`. -/
@[simp] theorem l2ProjPiecewiseConstSigma_fst (u : L2Sigma T) :
    WithLp.fst (l2ProjPiecewiseConstSigma hT M₀ ML u) =
      l2ProjPiecewiseConst hT M₀ (WithLp.fst u) := by
  rw [l2ProjPiecewiseConstSigma_def, prodMapL2Sigma_fst]
/-- Second component of `l2ProjPiecewiseConstSigma`. -/
@[simp] theorem l2ProjPiecewiseConstSigma_snd (u : L2Sigma T) :
    WithLp.snd (l2ProjPiecewiseConstSigma hT M₀ ML u) =
      l2ProjPiecewiseConst hT ML (WithLp.snd u) := by
  rw [l2ProjPiecewiseConstSigma_def, prodMapL2Sigma_snd]
/-- The image of `l2ProjPiecewiseConstSigma` lies in `S_h^0(\Sigma)`. -/
theorem l2ProjPiecewiseConstSigma_mem (u : L2Sigma T) :
    l2ProjPiecewiseConstSigma hT M₀ ML u ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML := by
  rw [mem_piecewiseConstSubmoduleSigmaL2_iff, l2ProjPiecewiseConstSigma_fst,
    l2ProjPiecewiseConstSigma_snd]
  exact ⟨l2ProjPiecewiseConst_mem hT M₀ _, l2ProjPiecewiseConst_mem hT ML _⟩
/-- Orthogonality of `u - P_h u` to `S_h^0(\Sigma)` in `L^2(\Sigma)`. -/
theorem inner_sub_l2ProjPiecewiseConstSigma (u : L2Sigma T) :
    ∀ v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML,
      ⟪u - l2ProjPiecewiseConstSigma hT M₀ ML u, v_h⟫_ℝ = 0 := fun v_h hv_h ↦ by
  obtain ⟨hv₀, hvL⟩ := (mem_piecewiseConstSubmoduleSigmaL2_iff hT M₀ ML v_h).mp hv_h
  rw [inner_l2Sigma]
  change ⟪WithLp.fst u - WithLp.fst (l2ProjPiecewiseConstSigma hT M₀ ML u), WithLp.fst v_h⟫_ℝ +
    ⟪WithLp.snd u - WithLp.snd (l2ProjPiecewiseConstSigma hT M₀ ML u), WithLp.snd v_h⟫_ℝ = 0
  rw [l2ProjPiecewiseConstSigma_fst, l2ProjPiecewiseConstSigma_snd,
    inner_sub_l2ProjPiecewiseConst hT M₀ _ _ hv₀,
    inner_sub_l2ProjPiecewiseConst hT ML _ _ hvL, add_zero]
/-- Best-approximation property `‖u - P_h u‖ \le ‖u - v_h‖` in `L^2(\Sigma)`. -/
theorem norm_sub_l2ProjPiecewiseConstSigma_le_of_mem (u : L2Sigma T) {v_h : L2Sigma T}
    (hv_h : v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML) :
    ‖u - l2ProjPiecewiseConstSigma hT M₀ ML u‖ ≤ ‖u - v_h‖ :=
  norm_sub_le_of_inner_sub_eq_zero (inner_sub_l2ProjPiecewiseConstSigma hT M₀ ML u _
    (Submodule.sub_mem _ (l2ProjPiecewiseConstSigma_mem hT M₀ ML u) hv_h))

/-- Global piecewise-constant basis function embedded into `[H^{1/2}_{,0}(\Sigma)]'`. -/
def piecewiseConstBasisDual (k : Fin (N₀ + NL)) : StrongDual ℝ (HHalfRightZeroSigma hT) :=
  l2ToHHalfRightZeroSigmaDual hT (piecewiseConstBasisSigmaL2 hT M₀ ML k)
/-- Definitional expansion of `piecewiseConstBasisDual`. -/
theorem piecewiseConstBasisDual_def (k : Fin (N₀ + NL)) : piecewiseConstBasisDual hT M₀ ML k =
    l2ToHHalfRightZeroSigmaDual hT (piecewiseConstBasisSigmaL2 hT M₀ ML k) := by rfl
/-- Linear independence of `piecewiseConstBasisDual` inside `[H^{1/2}_{,0}(\Sigma)]'`. -/
theorem linearIndependent_piecewiseConstBasisDual :
    LinearIndependent ℝ (piecewiseConstBasisDual hT M₀ ML) :=
  (linearIndependent_piecewiseConstBasisSigmaL2 hT M₀ ML).map'
    (l2ToHHalfRightZeroSigmaDual hT).toLinearMap
    (LinearMap.ker_eq_bot_of_injective (l2ToHHalfRightZeroSigmaDual_injective hT))
/-- Conforming boundary element space `S_h^0(\Sigma) \subset [H^{1/2}_{,0}(\Sigma)]'`. -/
def piecewiseConstSpaceSigma : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT)) :=
  Submodule.span ℝ (Set.range (piecewiseConstBasisDual hT M₀ ML))
/-- Definitional expansion of `piecewiseConstSpaceSigma`. -/
theorem piecewiseConstSpaceSigma_def : piecewiseConstSpaceSigma hT M₀ ML =
    Submodule.span ℝ (Set.range (piecewiseConstBasisDual hT M₀ ML)) := by rfl
/-- Every basis function `piecewiseConstBasisDual hT M₀ ML k` lies in `S_h^0(\Sigma)`. -/
theorem piecewiseConstBasisDual_mem_space (k : Fin (N₀ + NL)) :
    piecewiseConstBasisDual hT M₀ ML k ∈ piecewiseConstSpaceSigma hT M₀ ML := by
  rw [piecewiseConstSpaceSigma_def]; exact Submodule.subset_span (Set.mem_range_self k)
/-- Finite-dimensionality of `S_h^0(\Sigma)`. -/
instance finiteDimensional_piecewiseConstSpaceSigma :
    FiniteDimensional ℝ (piecewiseConstSpaceSigma hT M₀ ML) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end PiecewiseConstSigma

/-! ### 3. Piecewise-Linear Continuous Left-Zero Space `S_h^1(0, T)` and Projection `Q_h` -/

section HatFunctions
variable {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)

private def hatDerivRaw (j : Fin N) (s : ℝ) : ℝ :=
  (M.elemLen j)⁻¹ * (M.elemInterval j).indicator (fun _ : ℝ ↦ (1 : ℝ)) s -
    (if h : j.1 + 1 < N then (M.elemLen ⟨j.1 + 1, h⟩)⁻¹ *
      (M.elemInterval ⟨j.1 + 1, h⟩).indicator (fun _ : ℝ ↦ (1 : ℝ)) s else 0)

private lemma integrable_elemIndicator_const (i : Fin N) (c : ℝ) :
    Integrable (fun s ↦ c * (M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) volume :=
  ((integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioo).const_mul c

private lemma integral_elemIndicator_to_node (i : Fin N) (k : Fin (N + 1)) :
    ∫ s in (0 : ℝ)..M.nodes k, (M.elemLen i)⁻¹ * (M.elemInterval i).indicator
      (fun _ : ℝ ↦ (1 : ℝ)) s = if i.1 < k.1 then 1 else 0 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (M.nodes_mem_Icc k).1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  split_ifs with hik
  · rw [integral_elemInterval_const M i (s := Set.Ioo 0 (M.nodes k)) fun _ hs ↦
        ⟨lt_of_le_of_lt (M.nodes_mem_Icc i.castSucc).1 hs.1,
         lt_of_lt_of_le hs.2 (M.strictMono_nodes.monotone (Nat.succ_le_of_lt hik))⟩,
      inv_mul_cancel₀ (M.elemLen_pos i).ne']
  · rw [TimeIntervalMesh.elemInterval_def, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, ← TimeIntervalMesh.elemInterval_def,
      (Set.disjoint_left.mpr fun s hsi hs ↦ by
        linarith [hsi.1, hs.2, M.strictMono_nodes.monotone
          (Fin.le_def.mpr (not_lt.mp hik) : k ≤ i.castSucc)]).inter_eq,
      setIntegral_empty, mul_zero]

/-- Continuous piecewise-linear hat function `\psi_j` at `t_{j+1}` with `\psi_j(0) = 0`. -/
def piecewiseLinLeftZeroHatFun (j : Fin N) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, hatDerivRaw M j s
/-- Definitional expansion of `piecewiseLinLeftZeroHatFun`. -/
theorem piecewiseLinLeftZeroHatFun_def (j : Fin N) (t : ℝ) : piecewiseLinLeftZeroHatFun M j t =
    ∫ s in (0 : ℝ)..t, ((M.elemLen j)⁻¹ * (M.elemInterval j).indicator (fun _ : ℝ ↦ (1 : ℝ)) s -
      (if h : j.1 + 1 < N then (M.elemLen ⟨j.1 + 1, h⟩)⁻¹ *
        (M.elemInterval ⟨j.1 + 1, h⟩).indicator (fun _ : ℝ ↦ (1 : ℝ)) s else 0)) := by rfl
/-- Left endpoint condition `\psi_j(0) = 0`. -/
@[simp] theorem piecewiseLinLeftZeroHatFun_zero (j : Fin N) :
    piecewiseLinLeftZeroHatFun M j 0 = 0 := by simp [piecewiseLinLeftZeroHatFun]
/-- Global continuity of the hat function `piecewiseLinLeftZeroHatFun M j`. -/
theorem continuous_piecewiseLinLeftZeroHatFun (j : Fin N) :
    Continuous (piecewiseLinLeftZeroHatFun M j) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ Integrable.intervalIntegrable (by
    unfold hatDerivRaw; split_ifs with h
    · exact (integrable_elemIndicator_const M j _).sub
        (integrable_elemIndicator_const M ⟨j.1 + 1, h⟩ _)
    · simpa using integrable_elemIndicator_const M j _)) 0

/-- Nodal interpolation property `\psi_j(t_k) = \delta_{k, j+1}`. -/
theorem piecewiseLinLeftZeroHatFun_nodes (j : Fin N) (k : Fin (N + 1)) :
    piecewiseLinLeftZeroHatFun M j (M.nodes k) = if k = j.succ then 1 else 0 := by
  rw [piecewiseLinLeftZeroHatFun_def]; have hk := k.isLt
  by_cases h : j.1 + 1 < N
  · simp only [h, ↓reduceDIte]
    rw [intervalIntegral.integral_sub (integrable_elemIndicator_const M j _).intervalIntegrable
        (integrable_elemIndicator_const M ⟨j.1 + 1, h⟩ _).intervalIntegrable,
      integral_elemIndicator_to_node M j k, integral_elemIndicator_to_node M ⟨j.1 + 1, h⟩ k]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ] at * <;>
      first | (norm_num; done) | (exfalso; omega)
  · simp only [h, ↓reduceDIte, sub_zero, integral_elemIndicator_to_node M j k]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ] at * <;> exfalso <;> omega

end HatFunctions

private lemma contRep_finset_sum_smul {T : ℝ} {hT : 0 < T} {ι : Type*} [Countable ι]
    (s : Finset ι) (c : ι → ℝ) (f : ι → H1LeftZero hT) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ j ∈ s, c j • f j).contRep t = ∑ j ∈ s, c j * (f j).contRep t :=
  eqOn_Icc_of_ae_eq hT (by
    have hval : (∑ j ∈ s, c j • f j).val = ∑ j ∈ s, c j • (f j).val := by
      simp only [← H1LeftZero.coeL2_apply, map_sum, map_smul]
    filter_upwards [(∑ j ∈ s, c j • f j).contRep_ae_eq, coeFn_finset_sum_l2 s _,
      ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (c j) (f j).val,
      ae_all_iff.mpr fun j ↦ (f j).contRep_ae_eq] with x hx hsum hsm hfj
    rw [hx, hval, hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hsm j, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hfj j])
    (H1LeftZero.continuousOn_contRep _) (continuousOn_finsetSum s fun j _ ↦
      continuousOn_const.mul (H1LeftZero.continuousOn_contRep (f j))) ht

/-- Injectivity of `H1LeftZero.coeL2 : H^1_{0,}(0, T) \to L^2(0, T)`. -/
theorem H1LeftZero.coeL2_injective {T : ℝ} {hT : 0 < T} :
    Function.Injective (H1LeftZero.coeL2 (hT := hT)) := fun u v huv ↦ by
  rw [H1LeftZero.coeL2_apply, H1LeftZero.coeL2_apply, u.val_eq, v.val_eq] at huv
  exact H1LeftZero.derivVal_injective (volterraL2_injective hT huv)

section PiecewiseLinH1
variable {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)

/-- Weak time derivative in `L^2(0, T)` of the piecewise-linear hat function `\psi_j`. -/
def piecewiseLinLeftZeroHatDerivL2 (j : Fin N) : L2Interval T :=
  (M.elemLen j)⁻¹ • piecewiseConstBasisL2 hT M j - (if h : j.1 + 1 < N then
    (M.elemLen ⟨j.1 + 1, h⟩)⁻¹ • piecewiseConstBasisL2 hT M ⟨j.1 + 1, h⟩ else 0)
/-- Definitional expansion of `piecewiseLinLeftZeroHatDerivL2`. -/
theorem piecewiseLinLeftZeroHatDerivL2_def (j : Fin N) :
    piecewiseLinLeftZeroHatDerivL2 hT M j = (M.elemLen j)⁻¹ • piecewiseConstBasisL2 hT M j -
      (if h : j.1 + 1 < N then
        (M.elemLen ⟨j.1 + 1, h⟩)⁻¹ • piecewiseConstBasisL2 hT M ⟨j.1 + 1, h⟩ else 0) := by rfl
/-- Piecewise-linear hat basis function `\psi_j` inside `H^1_{0,}(0, T)`. -/
def piecewiseLinLeftZeroBasisH1 (j : Fin N) : H1LeftZero hT :=
  (H1LeftZero.timeDeriv (hT := hT)).symm (piecewiseLinLeftZeroHatDerivL2 hT M j)
/-- Definitional expansion of `piecewiseLinLeftZeroBasisH1`. -/
theorem piecewiseLinLeftZeroBasisH1_def (j : Fin N) : piecewiseLinLeftZeroBasisH1 hT M j =
    (H1LeftZero.timeDeriv (hT := hT)).symm (piecewiseLinLeftZeroHatDerivL2 hT M j) := by rfl
/-- Weak time derivative of `piecewiseLinLeftZeroBasisH1 hT M j`. -/
@[simp] theorem piecewiseLinLeftZeroBasisH1_derivVal (j : Fin N) :
    (piecewiseLinLeftZeroBasisH1 hT M j).derivVal = piecewiseLinLeftZeroHatDerivL2 hT M j := by
  rw [piecewiseLinLeftZeroBasisH1_def, H1LeftZero.timeDeriv_symm_derivVal]

/-- On `[0, T]`, `(piecewiseLinLeftZeroBasisH1 hT M j).contRep` equals the hat function. -/
theorem piecewiseLinLeftZeroBasisH1_contRep_eq_hatFun (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (piecewiseLinLeftZeroBasisH1 hT M j).contRep t = piecewiseLinLeftZeroHatFun M j t := by
  have hae_deriv : (piecewiseLinLeftZeroHatDerivL2 hT M j : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo 0 T)] hatDerivRaw M j := by
    rw [piecewiseLinLeftZeroHatDerivL2_def]; unfold hatDerivRaw
    by_cases h : j.1 + 1 < N
    · simp only [h, ↓reduceDIte]
      filter_upwards [Lp.coeFn_sub ((M.elemLen j)⁻¹ • piecewiseConstBasisL2 hT M j) _,
        coeFn_smul_piecewiseConstBasis hT M _ j,
        coeFn_smul_piecewiseConstBasis hT M _ ⟨j.1 + 1, h⟩] with s hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    · simp only [h, ↓reduceDIte, sub_zero]; exact coeFn_smul_piecewiseConstBasis hT M _ j
  refine eqOn_Icc_of_ae_eq hT (by
    filter_upwards [(piecewiseLinLeftZeroBasisH1 hT M j).contRep_ae_eq,
      coeFn_volterraL2 hT (piecewiseLinLeftZeroHatDerivL2 hT M j),
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hs_mem
    rw [hs1, piecewiseLinLeftZeroBasisH1_def, H1LeftZero.timeDeriv_symm_val, hs2,
      piecewiseLinLeftZeroHatFun, intervalIntegral.integral_of_le hs_mem.1.le,
      intervalIntegral.integral_of_le hs_mem.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono
      (show Set.Ioo 0 s ⊆ Set.Ioo 0 T from fun _ hx ↦ ⟨hx.1, hx.2.trans_le hs_mem.2.le⟩)
      le_rfl) hae_deriv)) (H1LeftZero.continuousOn_contRep _)
    (continuous_piecewiseLinLeftZeroHatFun M j).continuousOn ht
/-- Nodal evaluation `(piecewiseLinLeftZeroBasisH1 hT M j).contRep (M.nodes k) = \delta_{k,j+1}`. -/
theorem piecewiseLinLeftZeroBasisH1_contRep_nodes (j : Fin N) (k : Fin (N + 1)) :
    (piecewiseLinLeftZeroBasisH1 hT M j).contRep (M.nodes k) = if k = j.succ then 1 else 0 := by
  rw [piecewiseLinLeftZeroBasisH1_contRep_eq_hatFun hT M j (M.nodes_mem_Icc k),
    piecewiseLinLeftZeroHatFun_nodes M j k]
/-- Linear independence of `\psi_0, \dots, \psi_{N-1}` in `H^1_{0,}(0, T)`. -/
theorem linearIndependent_piecewiseLinLeftZeroBasisH1 :
    LinearIndependent ℝ (piecewiseLinLeftZeroBasisH1 hT M) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hzero := congr_arg (fun u : H1LeftZero hT ↦ u.contRep (M.nodes k.succ)) hc
  rw [contRep_finset_sum_smul _ _ _ (M.nodes_mem_Icc k.succ),
    show (0 : H1LeftZero hT).contRep (M.nodes k.succ) = 0 from by
      simpa using contRep_finset_sum_smul (∅ : Finset (Fin N)) c
        (piecewiseLinLeftZeroBasisH1 hT M) (M.nodes_mem_Icc k.succ),
    Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [piecewiseLinLeftZeroBasisH1_contRep_nodes]
      simp [show k.succ ≠ j.succ from fun h ↦ hjk (Fin.succ_inj.mp h).symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    piecewiseLinLeftZeroBasisH1_contRep_nodes] at hzero
  simpa using hzero

/-- Piecewise-linear continuous left-zero space `S_h^1(0, T) \subset H^1_{0,}(0, T)`. -/
def piecewiseLinLeftZeroSubmoduleH1 : Submodule ℝ (H1LeftZero hT) :=
  Submodule.span ℝ (Set.range (piecewiseLinLeftZeroBasisH1 hT M))
/-- Definitional expansion of `piecewiseLinLeftZeroSubmoduleH1`. -/
theorem piecewiseLinLeftZeroSubmoduleH1_def : piecewiseLinLeftZeroSubmoduleH1 hT M =
    Submodule.span ℝ (Set.range (piecewiseLinLeftZeroBasisH1 hT M)) := by rfl
/-- Finite-dimensionality of `S_h^1(0, T) \subset H^1_{0,}(0, T)`. -/
instance finiteDimensional_piecewiseLinLeftZeroSubmoduleH1 :
    FiniteDimensional ℝ (piecewiseLinLeftZeroSubmoduleH1 hT M) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- Image of `S_h^1(0, T)` inside `L^2(0, T)`. -/
def piecewiseLinLeftZeroSubmoduleL2 : Submodule ℝ (L2Interval T) :=
  (piecewiseLinLeftZeroSubmoduleH1 hT M).map H1LeftZero.coeL2.toLinearMap
/-- Definitional expansion of `piecewiseLinLeftZeroSubmoduleL2`. -/
theorem piecewiseLinLeftZeroSubmoduleL2_def : piecewiseLinLeftZeroSubmoduleL2 hT M =
    (piecewiseLinLeftZeroSubmoduleH1 hT M).map H1LeftZero.coeL2.toLinearMap := by rfl
/-- Finite-dimensionality of `S_h^1(0, T)` viewed as a subspace of `L^2(0, T)`. -/
instance finiteDimensional_piecewiseLinLeftZeroSubmoduleL2 :
    FiniteDimensional ℝ (piecewiseLinLeftZeroSubmoduleL2 hT M) :=
  Module.Finite.map (piecewiseLinLeftZeroSubmoduleH1 hT M) H1LeftZero.coeL2.toLinearMap
/-- Completeness of `S_h^1(0, T)` viewed as a subspace of `L^2(0, T)`. -/
instance completeSpace_piecewiseLinLeftZeroSubmoduleL2 :
    CompleteSpace (piecewiseLinLeftZeroSubmoduleL2 hT M) := FiniteDimensional.completeSpace ℝ _

/-- Characterization of `S_h^1(0, T)`: `u \in S_h^1(0, T)` iff `\partial_t u \in S_h^0(0, T)`. -/
theorem mem_piecewiseLinLeftZeroSubmoduleH1_iff {u : H1LeftZero hT} :
    u ∈ piecewiseLinLeftZeroSubmoduleH1 hT M ↔ u.derivVal ∈ piecewiseConstSubmoduleL2 hT M := by
  rw [piecewiseLinLeftZeroSubmoduleH1_def, piecewiseConstSubmoduleL2_def]; constructor
  · intro hu; induction hu using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨j, rfl⟩
      rw [piecewiseLinLeftZeroBasisH1_derivVal, piecewiseLinLeftZeroHatDerivL2_def]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) ?_
      split_ifs with h <;>
        [exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1 + 1, h⟩, rfl⟩);
         exact Submodule.zero_mem _]
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => exact Submodule.smul_mem _ c hx
  · intro hderiv
    have hbasis : ∀ d (i : Fin N), N - 1 - i.1 = d →
        (H1LeftZero.timeDeriv (hT := hT)).symm (piecewiseConstBasisL2 hT M i) ∈
          Submodule.span ℝ (Set.range (piecewiseLinLeftZeroBasisH1 hT M)) := fun d ↦ by
      induction d using Nat.strong_induction_on with | ind d ih =>
        intro i hi
        rw [show piecewiseConstBasisL2 hT M i = M.elemLen i •
            (piecewiseLinLeftZeroHatDerivL2 hT M i + if h : i.1 + 1 < N then
              (M.elemLen ⟨i.1 + 1, h⟩)⁻¹ • piecewiseConstBasisL2 hT M ⟨i.1 + 1, h⟩ else 0)
          from by rw [piecewiseLinLeftZeroHatDerivL2_def, sub_add_cancel, smul_smul,
            mul_inv_cancel₀ (M.elemLen_pos i).ne', one_smul], map_smul, map_add]
        refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩) ?_)
        split_ifs with h
        · rw [map_smul]
          exact Submodule.smul_mem _ _ (ih (N - 1 - (i.1 + 1)) (by omega) ⟨i.1 + 1, h⟩ rfl)
        · rw [map_zero]; exact Submodule.zero_mem _
    have hmem : (H1LeftZero.timeDeriv (hT := hT)).symm u.derivVal ∈
        Submodule.span ℝ (Set.range (piecewiseLinLeftZeroBasisH1 hT M)) :=
      (Submodule.span_le (p := (Submodule.span ℝ (Set.range
        (piecewiseLinLeftZeroBasisH1 hT M))).comap
        (H1LeftZero.timeDeriv (hT := hT)).symm.toLinearMap)).mpr
        (by rintro _ ⟨i, rfl⟩; exact hbasis _ i rfl) hderiv
    rwa [← H1LeftZero.timeDeriv_apply u, LinearIsometryEquiv.symm_apply_apply] at hmem

/-- Topological linear equivalence between `S_h^1(0, T)` and its `L^2(0, T)` image. -/
def piecewiseLinLeftZeroCoeL2CLE :
    piecewiseLinLeftZeroSubmoduleH1 hT M ≃L[ℝ] piecewiseLinLeftZeroSubmoduleL2 hT M :=
  ((piecewiseLinLeftZeroSubmoduleH1 hT M).equivMapOfInjective
    H1LeftZero.coeL2.toLinearMap H1LeftZero.coeL2_injective).toContinuousLinearEquiv
/-- `L^2(0, T)` orthogonal projection `Q_h : L^2(0, T) \to S_h^1(0, T)`. -/
def l2ProjPiecewiseLin : L2Interval T →L[ℝ] H1LeftZero hT :=
  (piecewiseLinLeftZeroSubmoduleH1 hT M).subtypeL ∘L
    (piecewiseLinLeftZeroCoeL2CLE hT M).symm.toContinuousLinearMap ∘L
    (piecewiseLinLeftZeroSubmoduleL2 hT M).orthogonalProjectionOnto
/-- Definitional expansion of `l2ProjPiecewiseLin`. -/
theorem l2ProjPiecewiseLin_def : l2ProjPiecewiseLin hT M =
    (piecewiseLinLeftZeroSubmoduleH1 hT M).subtypeL ∘L
      (piecewiseLinLeftZeroCoeL2CLE hT M).symm.toContinuousLinearMap ∘L
      (piecewiseLinLeftZeroSubmoduleL2 hT M).orthogonalProjectionOnto := by rfl
/-- The `L^2` value `(Q_h g).val` is the orthogonal projection onto `S_h^1(0, T)`. -/
theorem l2ProjPiecewiseLin_val (g : L2Interval T) :
    (l2ProjPiecewiseLin hT M g).val = (piecewiseLinLeftZeroSubmoduleL2 hT M).starProjection g := by
  have hcoe : H1LeftZero.coeL2 (l2ProjPiecewiseLin hT M g) =
      (piecewiseLinLeftZeroSubmoduleL2 hT M).starProjection g := congr_arg Subtype.val
    ((piecewiseLinLeftZeroCoeL2CLE hT M).apply_symm_apply
      ((piecewiseLinLeftZeroSubmoduleL2 hT M).orthogonalProjectionOnto g))
  rwa [H1LeftZero.coeL2_apply] at hcoe
/-- The image of `l2ProjPiecewiseLin` lies in `S_h^1(0, T)`. -/
theorem l2ProjPiecewiseLin_mem (g : L2Interval T) :
    l2ProjPiecewiseLin hT M g ∈ piecewiseLinLeftZeroSubmoduleH1 hT M :=
  SetLike.coe_mem ((piecewiseLinLeftZeroCoeL2CLE hT M).symm
    ((piecewiseLinLeftZeroSubmoduleL2 hT M).orthogonalProjectionOnto g))
/-- Orthogonality of `g - Q_h g` to `S_h^1(0, T)` in `L^2(0, T)`. -/
theorem inner_sub_l2ProjPiecewiseLin (g : L2Interval T) :
    ∀ v_h ∈ piecewiseLinLeftZeroSubmoduleH1 hT M,
      ⟪g - (l2ProjPiecewiseLin hT M g).val, v_h.val⟫_ℝ = 0 := fun v_h hv_h ↦ by
  rw [l2ProjPiecewiseLin_val]
  exact Submodule.starProjection_inner_eq_zero g v_h.val ⟨v_h, hv_h, H1LeftZero.coeL2_apply v_h⟩
/-- Initial value `(Q_h g)(0) = 0` for the continuous representative of `Q_h g`. -/
theorem l2ProjPiecewiseLin_contRep_zero (g : L2Interval T) :
    (l2ProjPiecewiseLin hT M g).contRep 0 = 0 := H1LeftZero.contRep_zero (l2ProjPiecewiseLin hT M g)
/-- Projection identity `Q_h g_h = g_h` for `g_h \in S_h^1(0, T)`. -/
theorem l2ProjPiecewiseLin_eq_self {g_h : H1LeftZero hT}
    (hg_h : g_h ∈ piecewiseLinLeftZeroSubmoduleH1 hT M) :
    l2ProjPiecewiseLin hT M g_h.val = g_h := H1LeftZero.coeL2_injective (by
  rw [H1LeftZero.coeL2_apply, H1LeftZero.coeL2_apply, l2ProjPiecewiseLin_val]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨g_h, hg_h, H1LeftZero.coeL2_apply g_h⟩)

end PiecewiseLinH1

end Papers.arxiv_2106_01646
