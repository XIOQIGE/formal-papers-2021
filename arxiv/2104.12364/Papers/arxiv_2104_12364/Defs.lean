module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Jacob, Hans Zwart, "Observability
   for port-Hamiltonian systems", arXiv:2104.12364, https://arxiv.org/abs/2104.12364. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BoundaryControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Instances.Matrix

/-!
# Port-Hamiltonian Systems, Energy Hilbert Space, and Differential Operator

Core definitions and foundational properties for linear first-order port-Hamiltonian systems on
`[0, 1]` from Jacob–Zwart ("Observability for port-Hamiltonian systems"):

1. `PortHamiltonianSystem` and `PortHamiltonianSystem.Hsmooth`: system data, `C¹` representative
   `P₁⁻¹ S(ζ)⁻¹ Δ(ζ) S(ζ)` of `H(ζ)`, a.e. equality with `H`, coercivity, uniform positive
   definiteness on `[0, 1]`, and real nonzero eigenvalues `Δ_kk(ζ)`.
2. `EnergyVec`: weighted energy Hilbert space `L²(0, 1; ℂⁿ)` with inner product
   `⟪x, y⟫ = (1 / 2) ∫₀¹ ⟪x(ζ), Hsmooth(ζ) y(ζ)⟫ dζ`, completeness, and equivalence with `L²`.
3. `PortHamiltonianSystem.phDomain`, `phOperator`, `phOutput`: differential operator
   `A x = (P₁ d/dζ + G₀)(H x)` on `H¹(0, 1; ℂⁿ)` boundary-constrained by `[W_{B,1} W_{B,0}]`,
   boundary observation `C x = W_{C,1} (H x)(1) + W_{C,0} (H x)(0)`, and graph-norm boundedness.
4. `PortHamiltonianSemigroup` and `PortHamiltonianSystem.phPerturbedOperator`: standing
   `C₀`-semigroup assumption and skew-part perturbed operator `A - (Re G₀) H`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal
  Topology

namespace Papers.arxiv_2104_12364
open SemigroupTheory TauCeti TauCeti.Semigroups

/-! ### 1. Port-Hamiltonian system data and smooth Hamiltonian density -/

/-- A linear first-order port-Hamiltonian system on `(0, 1)` with `n`-dimensional state fiber.
Matrix norms and `C¹` regularity on `Matrix (Fin n) (Fin n) ℂ` use `Matrix.Norms.Elementwise`. -/
structure PortHamiltonianSystem (n : ℕ) where
  /-- Leading Hermitian invertible differential coefficient matrix `P₁`. -/
  P₁ : Matrix (Fin n) (Fin n) ℂ
  hP₁_herm : P₁.IsHermitian
  hP₁_unit : IsUnit P₁
  /-- Zero-order matrix coefficient `G₀`. -/
  G₀ : Matrix (Fin n) (Fin n) ℂ
  /-- Right boundary condition block `W_{B,1}`. -/
  WB₁ : Matrix (Fin n) (Fin n) ℂ
  /-- Left boundary condition block `W_{B,0}`. -/
  WB₀ : Matrix (Fin n) (Fin n) ℂ
  /-- Right boundary observation block `W_{C,1}`. -/
  WC₁ : Matrix (Fin n) (Fin n) ℂ
  /-- Left boundary observation block `W_{C,0}`. -/
  WC₀ : Matrix (Fin n) (Fin n) ℂ
  hWB_full : Function.Surjective (Matrix.fromCols WB₁ WB₀).mulVecLin
  hWC_full : Function.Surjective (Matrix.fromCols WC₁ WC₀).mulVecLin
  /-- Hamiltonian density matrix `H(ζ)`. -/
  H : ℝ → Matrix (Fin n) (Fin n) ℂ
  hH_pos : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1), (H ζ).PosDef
  hH_meas : AEStronglyMeasurable H (volume.restrict (Ioo (0 : ℝ) 1))
  /-- Uniform essential upper bound for `‖H(ζ)‖`. -/
  CH_bound : ℝ
  /-- Uniform essential upper bound for `‖H(ζ)⁻¹‖`. -/
  CHinv_bound : ℝ
  hCH_bound_nonneg : 0 ≤ CH_bound
  hCHinv_bound_nonneg : 0 ≤ CHinv_bound
  hH_le : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1), ‖H ζ‖ ≤ CH_bound
  hHinv_le : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1), ‖(H ζ)⁻¹‖ ≤ CHinv_bound
  /-- Smooth diagonalizing similarity `S(ζ)` for `P₁ H(ζ)`. -/
  Smat : ℝ → Matrix (Fin n) (Fin n) ℂ
  /-- Smooth diagonal factor `Δ(ζ)` in `P₁ H(ζ) = S(ζ)⁻¹ Δ(ζ) S(ζ)`. -/
  Δ : ℝ → Matrix (Fin n) (Fin n) ℂ
  hSmat_unit : ∀ ζ ∈ Icc (0 : ℝ) 1, IsUnit (Smat ζ)
  hΔ_diag : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ i j : Fin n, i ≠ j → Δ ζ i j = 0
  hSmat_c1 : ContDiffOn ℝ 1 Smat (Icc (0 : ℝ) 1)
  hSmatInv_c1 : ContDiffOn ℝ 1 (fun ζ ↦ (Smat ζ)⁻¹) (Icc (0 : ℝ) 1)
  hΔ_c1 : ContDiffOn ℝ 1 Δ (Icc (0 : ℝ) 1)
  hdiag_ae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1), P₁ * H ζ = (Smat ζ)⁻¹ * Δ ζ * Smat ζ

namespace PortHamiltonianSystem
variable {n : ℕ} (sys : PortHamiltonianSystem n)

/-- Combined `2n × 2n` boundary/observation matrix `W_{BC} = [W_{B,1} W_{B,0}; W_{C,1} W_{C,0}]`. -/
def W_BC : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks sys.WB₁ sys.WB₀ sys.WC₁ sys.WC₀
theorem W_BC_def : sys.W_BC = Matrix.fromBlocks sys.WB₁ sys.WB₀ sys.WC₁ sys.WC₀ := by rw [W_BC]
@[simp, grind =] theorem W_BC_mulVec (v₁ v₀ : Fin n → ℂ) :
    sys.W_BC *ᵥ Sum.elim v₁ v₀ =
      Sum.elim (sys.WB₁ *ᵥ v₁ + sys.WB₀ *ᵥ v₀) (sys.WC₁ *ᵥ v₁ + sys.WC₀ *ᵥ v₀) := by
  ext i; cases i <;> simp [W_BC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Real part `(1/2)(G₀ + G₀ᴴ)` of the zero-order matrix `G₀`. -/
def reG₀ : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (sys.G₀ + sys.G₀ᴴ)
theorem reG₀_def : sys.reG₀ = (1 / 2 : ℂ) • (sys.G₀ + sys.G₀ᴴ) := by rw [reG₀]
@[simp, grind =] theorem reG₀_apply (i j : Fin n) :
    sys.reG₀ i j = (1 / 2 : ℂ) * (sys.G₀ i j + star (sys.G₀ j i)) := by rw [reG₀]; rfl
@[simp] theorem reG₀_isHermitian : sys.reG₀.IsHermitian := by
  simp [Matrix.IsHermitian, reG₀, add_comm]

/-- Smooth `C¹` representative `P₁⁻¹ S(ζ)⁻¹ Δ(ζ) S(ζ)` of `H(ζ)` on `[0, 1]`. -/
def Hsmooth (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  sys.P₁⁻¹ * (sys.Smat ζ)⁻¹ * sys.Δ ζ * sys.Smat ζ
theorem Hsmooth_def : sys.Hsmooth = fun ζ ↦ sys.P₁⁻¹ * (sys.Smat ζ)⁻¹ * sys.Δ ζ * sys.Smat ζ :=
  by ext ζ i j; rw [Hsmooth]
@[simp, grind =] theorem Hsmooth_apply (ζ : ℝ) :
    sys.Hsmooth ζ = sys.P₁⁻¹ * (sys.Smat ζ)⁻¹ * sys.Δ ζ * sys.Smat ζ := by rw [Hsmooth]

private lemma isUnit_det_P₁ : IsUnit sys.P₁.det := (Matrix.isUnit_iff_isUnit_det _).mp sys.hP₁_unit
theorem P₁_mul_Hsmooth (ζ : ℝ) :
    sys.P₁ * sys.Hsmooth ζ = (sys.Smat ζ)⁻¹ * sys.Δ ζ * sys.Smat ζ := by
  simp only [Hsmooth_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc sys.P₁ sys.P₁⁻¹, Matrix.mul_nonsing_inv _ sys.isUnit_det_P₁,
    Matrix.one_mul, ← Matrix.mul_assoc]
theorem Hsmooth_ae_eq : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1), sys.Hsmooth ζ = sys.H ζ := by
  filter_upwards [sys.hdiag_ae] with ζ hζ
  simp only [Hsmooth_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sys.Smat ζ)⁻¹ (sys.Δ ζ) (sys.Smat ζ), ← hζ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁, Matrix.one_mul]
private lemma contDiffOn_matrix_mul {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {k : ℕ∞ω}
    (hA : ContDiffOn ℝ k A s) (hB : ContDiffOn ℝ k B s) :
    ContDiffOn ℝ k (fun ζ ↦ A ζ * B ζ) s :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
    simpa [Matrix.mul_apply] using ContDiffOn.sum fun l _ ↦
      (contDiffOn_pi.mp (contDiffOn_pi.mp hA i) l).mul
        (contDiffOn_pi.mp (contDiffOn_pi.mp hB l) j)
theorem Hsmooth_contDiffOn : ContDiffOn ℝ 1 sys.Hsmooth (Icc (0 : ℝ) 1) :=
  (contDiffOn_matrix_mul (contDiffOn_matrix_mul (contDiffOn_matrix_mul
    (contDiffOn_const (c := sys.P₁⁻¹)) sys.hSmatInv_c1) sys.hΔ_c1) sys.hSmat_c1).congr
    fun _ _ ↦ (sys.Hsmooth_apply _).symm
theorem Hsmooth_continuousOn : ContinuousOn sys.Hsmooth (Icc (0 : ℝ) 1) :=
  sys.Hsmooth_contDiffOn.continuousOn
theorem Hsmooth_aestronglyMeasurable :
    AEStronglyMeasurable sys.Hsmooth (volume.restrict (Ioo (0 : ℝ) 1)) :=
  sys.hH_meas.congr (Filter.EventuallyEq.symm sys.Hsmooth_ae_eq)

private lemma toEuclideanCLM_norm_le (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ (n : ℝ) * ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.norm_toEuclideanLin_le_of_entry_le_square (fun _ _ ↦ Matrix.norm_apply_le_norm M) v
private lemma inner_toLp_toEuclideanCLM (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ⟪WithLp.toLp 2 x, Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 x)⟫_ℂ =
      star x ⬝ᵥ (M *ᵥ x) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.mulVec, mul_comm]
private lemma im_dotProduct_hermitian {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (w : Fin n → ℂ) : (star w ⬝ᵥ (M *ᵥ w)).im = 0 := by
  rw [← inner_toLp_toEuclideanCLM]; refine Complex.conj_eq_iff_im.mp ?_
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    Matrix.adjoint_toEuclideanCLM, hM.eq]
private def goodSet : Set ℝ := {ζ ∈ Ioo (0 : ℝ) 1 | (sys.H ζ).PosDef ∧
  sys.Hsmooth ζ = sys.H ζ ∧ ‖sys.H ζ‖ ≤ sys.CH_bound ∧ ‖(sys.H ζ)⁻¹‖ ≤ sys.CHinv_bound}
private lemma neBot_goodSet {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : (𝓝[sys.goodSet] ζ).NeBot := by
  have hnull : volume (Ioo (0 : ℝ) 1 \ sys.goodSet) = 0 := measure_mono_null
    (t := {t : ℝ | ¬(t ∈ Ioo (0 : ℝ) 1 → t ∈ sys.goodSet)}) (fun _ ht h ↦ ht.2 (h ht.1))
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp <| (ae_restrict_mem measurableSet_Ioo).and
      <| sys.hH_pos.and <| sys.Hsmooth_ae_eq.and <| sys.hH_le.and sys.hHinv_le))
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨y, hy, hyb⟩ := Metric.mem_closure_iff.mp
    ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).ge hζ) ε hε
  by_contra hnone; push Not at hnone
  have hsub : Metric.ball ζ ε ∩ Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 \ sys.goodSet := fun t ht ↦
    ⟨ht.2, fun htg ↦ (hnone t htg).not_gt (by simpa [dist_comm] using ht.1)⟩
  exact ((Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume
    ⟨y, by simpa [dist_comm] using hyb, hy⟩).not_ge ((measure_mono hsub).trans_eq hnull)
private lemma tendsto_goodSet_le {f : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousWithinAt f (Icc (0 : ℝ) 1) ζ) {b : ℝ} (hb : ∀ t ∈ sys.goodSet, f t ≤ b) :
    f ζ ≤ b := by
  have _ := sys.neBot_goodSet hζ
  have hsub : sys.goodSet ⊆ Icc (0 : ℝ) 1 := fun _ hy ↦ Ioo_subset_Icc_self hy.1
  exact le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_mono ζ hsub))
    (eventually_nhdsWithin_of_forall hb)
private lemma posDef_coercive_on_goodSet {ζ : ℝ} (hζ : ζ ∈ sys.goodSet)
    (v : EuclideanSpace ℂ (Fin n)) : ((n : ℝ) * sys.CHinv_bound + 1)⁻¹ * ‖v‖ ^ 2 ≤
      (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) v⟫_ℂ).re := by
  obtain ⟨_, hA, heq, _, hinv_le⟩ := hζ; rw [heq]
  let u := hA.1.eigenvectorBasis; let ev := hA.1.eigenvalues
  have hev_lower : ∀ i : Fin n, ((n : ℝ) * sys.CHinv_bound + 1)⁻¹ ≤ ev i := fun i ↦ by
    have hevi : 0 < ev i := hA.eigenvalues_pos i
    have hinv_eig : (ev i : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ)⁻¹ (u i) = u i := by
      have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ) (u i) = (ev i : ℂ) • u i :=
        (Matrix.toEuclideanCLM_apply _ _).trans (hA.1.toEuclideanLin_eigenvectorBasis i)
      rw [← map_smul, ← heig, ← mul_apply_eq_comp, ← map_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
        map_one, one_apply_eq_self]
    have hnorm_eq : ev i * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ)⁻¹ (u i)‖ = 1 := by
      rw [← Real.norm_of_nonneg hevi.le, ← Complex.norm_real, ← norm_smul, hinv_eig,
        u.orthonormal.1 i]
    have hnorm_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ)⁻¹ (u i)‖ ≤
        (n : ℝ) * sys.CHinv_bound := (ContinuousLinearMap.le_opNorm _ _).trans <| by
      rw [u.orthonormal.1 i, mul_one]
      exact (toEuclideanCLM_norm_le _).trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    exact (inv_le_iff_one_le_mul₀
      (by have := sys.hCHinv_bound_nonneg; positivity)).mpr (by nlinarith)
  have hre : (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ) v⟫_ℂ).re =
      ∑ i : Fin n, ev i * ‖u.repr v i‖ ^ 2 := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.H ζ) v⟫_ℂ =
        ∑ i : Fin n, (ev i : ℂ) * (‖u.repr v i‖ : ℂ) ^ 2 from by
      conv_lhs => rw [← u.sum_repr v, Matrix.toEuclideanCLM_apply]
      exact hA.1.inner_toEuclideanLin_sum_smul_eigenvectorBasis _, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by norm_cast
  rw [hre, ← u.repr.norm_map v, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hev_lower i) (sq_nonneg _)

theorem Hsmooth_coercive : ∃ c > 0, ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℂ (Fin n),
    c * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) v⟫_ℂ).re := by
  refine ⟨((n : ℝ) * sys.CHinv_bound + 1)⁻¹,
    inv_pos.mpr (by have := sys.hCHinv_bound_nonneg; positivity), fun ζ hζ v ↦ ?_⟩
  have hcont : ContinuousWithinAt
      (fun t ↦ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t) v⟫_ℂ).re) (Icc (0 : ℝ) 1) ζ :=
    Complex.reCLM.continuous.continuousAt.comp_continuousWithinAt <|
      continuousWithinAt_const.inner <|
        ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n)) v).continuous.comp
          Matrix.continuous_toEuclideanCLM).continuousAt.comp_continuousWithinAt
          (sys.Hsmooth_continuousOn ζ hζ)
  exact neg_le_neg_iff.mp <| sys.tendsto_goodSet_le hζ hcont.neg fun t ht ↦
    neg_le_neg (sys.posDef_coercive_on_goodSet ht v)
theorem Hsmooth_isHermitian : ∀ ζ ∈ Icc (0 : ℝ) 1, (sys.Hsmooth ζ).IsHermitian := fun ζ hζ ↦ by
  have _ := sys.neBot_goodSet hζ
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Mᴴ) := by fun_prop
  have hsub : sys.goodSet ⊆ Icc (0 : ℝ) 1 := fun _ hy ↦ Ioo_subset_Icc_self hy.1
  exact tendsto_nhds_unique (((hc.continuousAt.comp_continuousWithinAt
    (sys.Hsmooth_continuousOn ζ hζ)).tendsto.mono_left (nhdsWithin_mono ζ hsub)).congr'
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      dsimp only [Function.comp_def]; rw [ht.2.2.1]; exact ht.2.1.isHermitian))
    ((sys.Hsmooth_continuousOn ζ hζ).tendsto.mono_left (nhdsWithin_mono ζ hsub))
theorem Hsmooth_norm_le : ∀ ζ ∈ Icc (0 : ℝ) 1, ‖sys.Hsmooth ζ‖ ≤ sys.CH_bound := fun ζ hζ ↦
  sys.tendsto_goodSet_le hζ (continuous_norm.continuousAt.comp_continuousWithinAt
    (sys.Hsmooth_continuousOn ζ hζ)) fun t ht ↦ by dsimp; rw [ht.2.2.1]; exact ht.2.2.2.1
theorem Hsmooth_posDef : ∀ ζ ∈ Icc (0 : ℝ) 1, (sys.Hsmooth ζ).PosDef := fun ζ hζ ↦ by
  obtain ⟨c, hc_pos, hcoer⟩ := sys.Hsmooth_coercive; have hherm := sys.Hsmooth_isHermitian ζ hζ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ Complex.pos_iff.mpr ⟨?_, ?_⟩
  · have hv : (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n)) ≠ 0 :=
      fun h ↦ hx (congrArg WithLp.ofLp h)
    have h1 := mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have h2 := hcoer ζ hζ (WithLp.toLp 2 x); rw [inner_toLp_toEuclideanCLM] at h2; linarith
  · exact (im_dotProduct_hermitian hherm x).symm
theorem Hsmooth_isUnit : ∀ ζ ∈ Icc (0 : ℝ) 1, IsUnit (sys.Hsmooth ζ) :=
  fun ζ hζ ↦ (sys.Hsmooth_posDef ζ hζ).isUnit
theorem Hsmooth_inv_continuousOn :
    ContinuousOn (fun ζ ↦ (sys.Hsmooth ζ)⁻¹) (Icc (0 : ℝ) 1) := fun ζ hζ ↦ by
  refine (continuousAt_matrix_inv _ <| by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀
      ((Matrix.isUnit_iff_isUnit_det _).mp (sys.Hsmooth_isUnit ζ hζ)).ne_zero
  ).comp_continuousWithinAt (sys.Hsmooth_continuousOn ζ hζ)
theorem Hsmooth_inv_norm_le : ∀ ζ ∈ Icc (0 : ℝ) 1, ‖(sys.Hsmooth ζ)⁻¹‖ ≤ sys.CHinv_bound :=
  fun ζ hζ ↦ sys.tendsto_goodSet_le hζ (continuous_norm.continuousAt.comp_continuousWithinAt
    (sys.Hsmooth_inv_continuousOn ζ hζ)) fun t ht ↦ by dsimp; rw [ht.2.2.1]; exact ht.2.2.2.2
theorem toEuclideanCLM_Hsmooth_norm_le (ζ : ℝ) (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)‖ ≤ (n : ℝ) * sys.CH_bound :=
  (toEuclideanCLM_norm_le _).trans (mul_le_mul_of_nonneg_left (sys.Hsmooth_norm_le ζ hζ) (by simp))
theorem toEuclideanCLM_Hsmooth_inv_norm_le (ζ : ℝ) (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹‖ ≤ (n : ℝ) * sys.CHinv_bound :=
  (toEuclideanCLM_norm_le _).trans
    (mul_le_mul_of_nonneg_left (sys.Hsmooth_inv_norm_le ζ hζ) (by simp))
private lemma norm_toEuclideanCLM_Hsmooth_le {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) v‖ ≤ (n : ℝ) * sys.CH_bound * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (sys.toEuclideanCLM_Hsmooth_norm_le ζ (Ioo_subset_Icc_self hζ)) (norm_nonneg _))

/-- Every diagonal entry `Δ_kk(ζ)` of `P₁ H(ζ) = S(ζ)⁻¹ Δ(ζ) S(ζ)` is real and nonzero on
`[0, 1]`. -/
theorem Δ_real_and_nonzero :
    ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ k : Fin n, (sys.Δ ζ k k).im = 0 ∧ sys.Δ ζ k k ≠ 0 := fun ζ hζ k ↦ by
  let e : Fin n → ℂ := Pi.single k 1; let w : Fin n → ℂ := (sys.Smat ζ)⁻¹ *ᵥ e
  have hSw : sys.Smat ζ *ᵥ w = e := by
    simp [w, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (sys.hSmat_unit ζ hζ))]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    simpa [e] using congrFun (by rw [← hSw, hw0, Matrix.mulVec_zero] : e = 0) k
  have hΔe : sys.Δ ζ *ᵥ e = sys.Δ ζ k k • e := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hik : i = k; · subst hik; simp
    · simp [hik, sys.hΔ_diag ζ hζ i k hik]
  have heig : (sys.P₁ * sys.Hsmooth ζ) *ᵥ w = sys.Δ ζ k k • w := by
    rw [sys.P₁_mul_Hsmooth, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hSw, hΔe, Matrix.mulVec_smul]
  have hHpos := sys.Hsmooth_posDef ζ hζ; have hHw_pos := hHpos.dotProduct_mulVec_pos hw_ne
  have him_zero := im_dotProduct_hermitian (M := sys.Hsmooth ζ * sys.P₁ * sys.Hsmooth ζ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hHpos.isHermitian.eq, sys.hP₁_herm.eq, Matrix.mul_assoc]) w
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, Complex.mul_im, (Complex.pos_iff.mp hHw_pos).2.symm, mul_zero,
    zero_add] at him_zero
  refine ⟨(mul_eq_zero.mp him_zero).resolve_right (Complex.pos_iff.mp hHw_pos).1.ne',
    fun h0 ↦ hw_ne ?_⟩
  have hPH0 : (sys.P₁ * sys.Hsmooth ζ) *ᵥ w = 0 := by rw [heig, h0, zero_smul]
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (sys.hP₁_unit.mul (sys.Hsmooth_isUnit ζ hζ))), Matrix.one_mulVec,
    Matrix.mulVec_zero] using congrArg ((sys.P₁ * sys.Hsmooth ζ)⁻¹ *ᵥ ·) hPH0

end PortHamiltonianSystem

/-! ### 2. Energy Hilbert space `EnergyVec` -/

/-- State space `L²(0, 1; ℂⁿ)` equipped with the weighted energy inner product
`⟪x, y⟫ = (1 / 2) ∫₀¹ ⟪x(ζ), Hsmooth(ζ) y(ζ)⟫ dζ`. -/
@[ext]
structure EnergyVec {n : ℕ} (sys : PortHamiltonianSystem n) where
  /-- Underlying `L²(0, 1; ℂⁿ)` equivalence class. -/
  toLp : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1))

namespace EnergyVec
variable {n : ℕ} {sys : PortHamiltonianSystem n}

noncomputable instance instZero : Zero (EnergyVec sys) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (EnergyVec sys) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩
noncomputable instance instNeg : Neg (EnergyVec sys) := ⟨fun x ↦ ⟨-x.toLp⟩⟩
noncomputable instance instSub : Sub (EnergyVec sys) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩
noncomputable instance instSMulNat : SMul ℕ (EnergyVec sys) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩
noncomputable instance instSMulInt : SMul ℤ (EnergyVec sys) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩
noncomputable instance instSMulComplex : SMul ℂ (EnergyVec sys) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩
lemma toLp_injective : Function.Injective (toLp : EnergyVec sys → _) := fun _ _ h ↦ EnergyVec.ext h
@[simp, grind =] lemma toLp_zero : (0 : EnergyVec sys).toLp = 0 := (rfl)
@[simp, grind =] lemma toLp_add (x y : EnergyVec sys) : (x + y).toLp = x.toLp + y.toLp := (rfl)
@[simp, grind =] lemma toLp_neg (x : EnergyVec sys) : (-x).toLp = -x.toLp := (rfl)
@[simp, grind =] lemma toLp_sub (x y : EnergyVec sys) : (x - y).toLp = x.toLp - y.toLp := (rfl)
@[simp, grind =] lemma toLp_smul (c : ℂ) (x : EnergyVec sys) : (c • x).toLp = c • x.toLp := (rfl)
noncomputable instance instAddCommGroup : AddCommGroup (EnergyVec sys) :=
  toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModuleComplex : Module ℂ (EnergyVec sys) :=
  toLp_injective.module ℂ ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

theorem memLp_Hsmooth_apply (sys : PortHamiltonianSystem n)
    (y : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (y ζ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine (Lp.memLp y).of_le_mul (c := (n : ℝ) * sys.CH_bound)
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable
        sys.Hsmooth_aestronglyMeasurable).prodMk (Lp.aestronglyMeasurable y))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
  exact sys.norm_toEuclideanCLM_Hsmooth_le hζ (y ζ)
theorem integrable_inner_Hsmooth (x y : EnergyVec sys) :
    Integrable (fun ζ ↦ ⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (y.toLp ζ)⟫_ℂ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hy := memLp_Hsmooth_apply sys y.toLp
  refine (L2.integrable_inner x.toLp (hy.toLp _)).congr ?_
  filter_upwards [hy.coeFn_toLp] with ζ hζ; rw [hζ]
noncomputable instance instInner : Inner ℂ (EnergyVec sys) where
  inner x y := (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
    ⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (y.toLp ζ)⟫_ℂ
theorem inner_def (x y : EnergyVec sys) : ⟪x, y⟫_ℂ = (1 / 2 : ℂ) * ∫ ζ in Ioo (0 : ℝ) 1,
    ⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (y.toLp ζ)⟫_ℂ := (rfl)
noncomputable instance instNorm : Norm (EnergyVec sys) where norm x := Real.sqrt (⟪x, x⟫_ℂ).re
theorem norm_def (x : EnergyVec sys) : ‖x‖ = Real.sqrt (⟪x, x⟫_ℂ).re := (rfl)
private lemma inner_re_eq (x : EnergyVec sys) :
    (⟪x, x⟫_ℂ).re = (1 / 2 : ℝ) * ∫ ζ in Ioo (0 : ℝ) 1,
      (⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)⟫_ℂ).re := by
  rw [inner_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Complex.reCLM.integral_comp_comm (integrable_inner_Hsmooth x x)).symm
theorem inner_conj_symm (x y : EnergyVec sys) : (starRingEnd ℂ) ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_def, inner_def, map_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.conj_ofReal, ← integral_conj]
  refine congrArg (((1 / 2 : ℝ) : ℂ) * ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
  rw [_root_.inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    Matrix.adjoint_toEuclideanCLM, (sys.Hsmooth_isHermitian ζ (Ioo_subset_Icc_self hζ)).eq]
theorem re_inner_nonneg (x : EnergyVec sys) : 0 ≤ (⟪x, x⟫_ℂ).re := by
  obtain ⟨c, hc_pos, hcoer⟩ := sys.Hsmooth_coercive
  rw [inner_re_eq]; exact mul_nonneg (by positivity) (integral_nonneg_of_ae <|
    (ae_restrict_mem measurableSet_Ioo).mono fun ζ hζ ↦
      (mul_nonneg hc_pos.le (sq_nonneg _)).trans (hcoer ζ (Ioo_subset_Icc_self hζ) (x.toLp ζ)))
theorem inner_definite (x : EnergyVec sys) (hx : ⟪x, x⟫_ℂ = 0) : x = 0 := by
  obtain ⟨c, hc_pos, hcoer⟩ := sys.Hsmooth_coercive
  have hre0 : ∫ ζ in Ioo (0 : ℝ) 1,
      (⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)⟫_ℂ).re = 0 :=
    (mul_eq_zero.mp <| by rw [← inner_re_eq, hx, Complex.zero_re]).resolve_left (by norm_num)
  have hle : c * ‖x.toLp‖ ^ 2 ≤ 0 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq x.toLp, ← integral_const_mul]
    exact le_of_le_of_eq (integral_mono_ae ((Lp.memLp x.toLp).integrable_norm_pow two_ne_zero
      |>.const_mul c) (Complex.reCLM.integrable_comp (integrable_inner_Hsmooth x x)) <|
      (ae_restrict_mem measurableSet_Ioo).mono fun ζ hζ ↦
        hcoer ζ (Ioo_subset_Icc_self hζ) (x.toLp ζ)) hre0
  exact EnergyVec.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hc_pos) (sq_nonneg _))))
theorem inner_add_left (x y z : EnergyVec sys) : ⟪x + y, z⟫_ℂ = ⟪x, z⟫_ℂ + ⟪y, z⟫_ℂ := by
  simp only [inner_def, ← mul_add, ← integral_add (integrable_inner_Hsmooth x z)
    (integrable_inner_Hsmooth y z)]
  refine congrArg ((1 / 2 : ℂ) * ·) (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_add x.toLp y.toLp] with ζ hζ
  rw [toLp_add, hζ, Pi.add_apply, _root_.inner_add_left]
theorem inner_smul_left (x y : EnergyVec sys) (r : ℂ) :
    ⟪r • x, y⟫_ℂ = (starRingEnd ℂ) r * ⟪x, y⟫_ℂ := by
  simp only [inner_def]; rw [mul_left_comm ((starRingEnd ℂ) r) (1 / 2 : ℂ)]
  refine congrArg ((1 / 2 : ℂ) * ·) ((integral_congr_ae ?_).trans (integral_const_mul _ _))
  filter_upwards [Lp.coeFn_smul r x.toLp] with ζ hζ
  rw [toLp_smul, hζ, Pi.smul_apply, _root_.inner_smul_left]
theorem norm_smul_eq (r : ℂ) (x : EnergyVec sys) : ‖r • x‖ = ‖r‖ * ‖x‖ := by
  have h1 : ⟪r • x, r • x⟫_ℂ = ((‖r‖ ^ 2 : ℝ) : ℂ) * ⟪x, x⟫_ℂ := by
    rw [inner_smul_left, ← inner_conj_symm x (r • x), inner_smul_left, map_mul,
      starRingEnd_self_apply, inner_conj_symm, ← mul_assoc, mul_comm _ r, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [norm_def, norm_def, h1, Complex.re_ofReal_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg r)]
theorem norm_add_le_aux (x y : EnergyVec sys) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  (InnerProductSpace.Core.toSeminormedSpaceCore
    { inner := fun a b ↦ ⟪a, b⟫_ℂ, conj_inner_symm := inner_conj_symm,
      re_inner_nonneg := re_inner_nonneg, add_left := inner_add_left,
      smul_left := inner_smul_left }).norm_triangle x y

theorem normedCore (sys : PortHamiltonianSystem n) : NormedSpace.Core ℂ (EnergyVec sys) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_eq_zero_iff x := ⟨fun hx ↦ inner_definite x (Complex.ext (by
      have hsq : Real.sqrt (⟪x, x⟫_ℂ).re ^ 2 = 0 := by rw [← norm_def, hx, zero_pow two_ne_zero]
      rwa [Real.sq_sqrt (re_inner_nonneg x)] at hsq)
    (Complex.conj_eq_iff_im.mp (inner_conj_symm x x))), fun h ↦ by
      subst h; rw [norm_def, show ⟪(0 : EnergyVec sys), 0⟫_ℂ = 0 by
        simpa using inner_smul_left (0 : EnergyVec sys) 0 0, Complex.zero_re, Real.sqrt_zero]⟩
  norm_smul := norm_smul_eq
  norm_triangle := norm_add_le_aux
noncomputable instance instNormedAddCommGroup (sys : PortHamiltonianSystem n) :
    NormedAddCommGroup (EnergyVec sys) := NormedAddCommGroup.ofCore (normedCore sys)
noncomputable instance instInnerProductSpace (sys : PortHamiltonianSystem n) :
    InnerProductSpace ℂ (EnergyVec sys) where
  norm_smul_le c x := (norm_smul_eq c x).le
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ; rw [norm_def, Real.sq_sqrt (re_inner_nonneg x)]; rfl
  conj_inner_symm := inner_conj_symm
  add_left := inner_add_left
  smul_left := inner_smul_left

theorem exists_norm_equiv (sys : PortHamiltonianSystem n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ x : EnergyVec sys, c₁ * ‖x.toLp‖ ≤ ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖x.toLp‖) := by
  obtain ⟨c, hc_pos, hcoer⟩ := sys.Hsmooth_coercive; let M := (n : ℝ) * sys.CH_bound + 1
  have hM : 0 < M := by have := sys.hCH_bound_nonneg; positivity
  refine ⟨Real.sqrt ((1 / 2 : ℝ) * c), Real.sqrt ((1 / 2 : ℝ) * M),
    Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity), fun x ↦ ?_⟩
  have hsq := (Lp.memLp x.toLp).integrable_norm_pow two_ne_zero
  have hint := Complex.reCLM.integrable_comp (integrable_inner_Hsmooth x x)
  have hnsq : ‖x‖ ^ 2 = (1 / 2 : ℝ) * ∫ ζ in Ioo (0 : ℝ) 1,
      (⟪x.toLp ζ, Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)⟫_ℂ).re := by
    rw [norm_def, Real.sq_sqrt (re_inner_nonneg x), inner_re_eq]
  have hlow : ((1 / 2 : ℝ) * c) * ‖x.toLp‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq x.toLp, hnsq, mul_assoc, ← integral_const_mul c]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (hsq.const_mul c) hint <|
      (ae_restrict_mem measurableSet_Ioo).mono fun ζ hζ ↦
        hcoer ζ (Ioo_subset_Icc_self hζ) (x.toLp ζ)) (by positivity)
  have hup : ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) * M) * ‖x.toLp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq x.toLp, hnsq, mul_assoc, ← integral_const_mul M]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hint (hsq.const_mul M) <|
      (ae_restrict_mem measurableSet_Ioo).mono fun ζ hζ ↦ ?_) (by positivity)
    have hbd := (sys.norm_toEuclideanCLM_Hsmooth_le hζ (x.toLp ζ)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      ((mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans_eq (by ring))
  constructor <;> refine (sq_le_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; first | exact hlow | exact hup)

/-- Continuous linear equivalence between `EnergyVec sys` and `L²(0, 1; ℂⁿ)`. -/
noncomputable def energyEquiv (sys : PortHamiltonianSystem n) :
    EnergyVec sys ≃L[ℂ] Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let h := exists_norm_equiv sys
  let fwdL : EnergyVec sys →ₗ[ℂ] _ := ⟨⟨EnergyVec.toLp, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let bwdL : _ →ₗ[ℂ] EnergyVec sys := ⟨⟨EnergyVec.mk, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let fwd := fwdL.mkContinuous h.choose⁻¹ fun x ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' h.choose_spec.choose_spec.1]
    exact (h.choose_spec.choose_spec.2.2 x).1
  let bwd := bwdL.mkContinuous h.choose_spec.choose fun f ↦
    (h.choose_spec.choose_spec.2.2 ⟨f⟩).2
  { toFun := fwd, invFun := bwd, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fwd.map_add, map_smul' := fwd.map_smul,
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }
@[simp, grind =] theorem energyEquiv_apply (x : EnergyVec sys) : energyEquiv sys x = x.toLp := by
  rw [energyEquiv]; rfl
@[simp, grind =] theorem energyEquiv_symm_apply
    (f : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (energyEquiv sys).symm f = ⟨f⟩ := by rw [energyEquiv]; rfl
noncomputable instance instCompleteSpace (sys : PortHamiltonianSystem n) :
    CompleteSpace (EnergyVec sys) :=
  let e := energyEquiv sys
  (completeSpace_congr (e.toLinearEquiv.toEquiv.isUniformEmbedding
    e.toContinuousLinearMap.uniformContinuous
    e.symm.toContinuousLinearMap.uniformContinuous)).mpr inferInstance

end EnergyVec

/-! ### 3. Differential operator `phOperator`, domain `phDomain`, and output operator `phOutput` -/

namespace PortHamiltonianSystem
variable {n : ℕ} (sys : PortHamiltonianSystem n)

private lemma exists_witness_unique (x : EnergyVec sys)
    {u₁ u₁' u₂ u₂' : ℝ → EuclideanSpace ℂ (Fin n)} (hu₁ : IsW1pInterval 2 1 u₁ u₁')
    (hu₂ : IsW1pInterval 2 1 u₂ u₂')
    (hae₁ : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u₁ ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ))
    (hae₂ : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u₂ ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)) :
    EqOn u₁ u₂ (Icc (0 : ℝ) 1) ∧ u₁' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₂' := by
  have hae_u : u₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₂ := by
    filter_upwards [hae₁, hae₂] with ζ h₁ h₂; exact h₁.trans h₂.symm
  refine ⟨(Measure.eqOn_open_of_ae_eq hae_u isOpen_Ioo (hu₁.continuousOn.mono
    Ioo_subset_Icc_self) (hu₂.continuousOn.mono Ioo_subset_Icc_self)).of_subset_closure
    hu₁.continuousOn hu₂.continuousOn Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge,
    (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [hu₁.hasWeakLineDerivOn.ae_hasDerivAt (hu₁.continuousOn.mono Ioo_subset_Icc_self)
    EventuallyEq.rfl zero_le_one, hu₂.hasWeakLineDerivOn.ae_hasDerivAt
    (hu₁.continuousOn.mono Ioo_subset_Icc_self) (Filter.EventuallyEq.symm hae_u) zero_le_one]
    with ζ h₁ h₂ hζ
  have hm : ζ ∈ uIoc 0 1 := (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ⟨hζ.1, hζ.2.le⟩
  exact (h₁ hm).deriv.symm.trans (h₂ hm).deriv
private lemma isW1pInterval_smul (c : ℂ) {u u' : ℝ → EuclideanSpace ℂ (Fin n)}
    (hu : IsW1pInterval 2 1 u u') :
    IsW1pInterval 2 1 (fun ζ ↦ c • u ζ) (fun ζ ↦ c • u' ζ) := by
  simpa using
    hu.clm_comp ((c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).restrictScalars ℝ)

/-- Domain `D(A)` of the port-Hamiltonian differential operator on `EnergyVec sys`. -/
def phDomain : Submodule ℂ (EnergyVec sys) where
  carrier := {x : EnergyVec sys | ∃ u u' : ℝ → EuclideanSpace ℂ (Fin n),
    IsW1pInterval 2 1 u u' ∧ (∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)) ∧
    sys.WB₁ *ᵥ (u 1).ofLp + sys.WB₀ *ᵥ (u 0).ofLp = 0}
  zero_mem' := ⟨0, 0, isW1pInterval_zero 2 1,
    (Lp.coeFn_zero (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1))).mono
      fun _ h ↦ by rw [EnergyVec.toLp_zero, h, Pi.zero_apply, map_zero], by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨u₁, u₁', hu₁, hae₁, hb₁⟩; rcases hy with ⟨u₂, u₂', hu₂, hae₂, hb₂⟩
    refine ⟨u₁ + u₂, u₁' + u₂', hu₁.add hu₂, ?_, by
      simp only [Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add]
      rw [add_add_add_comm, hb₁, hb₂, add_zero]⟩
    filter_upwards [hae₁, hae₂, Lp.coeFn_add x.toLp y.toLp] with ζ h₁ h₂ ha
    simp only [Pi.add_apply, EnergyVec.toLp_add, ha, map_add, h₁, h₂]
  smul_mem' c {x} hx := by
    rcases hx with ⟨u, u', hu, hae, hb⟩
    refine ⟨fun ζ ↦ c • u ζ, fun ζ ↦ c • u' ζ, isW1pInterval_smul c hu, ?_, by
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, ← smul_add, hb, smul_zero]⟩
    filter_upwards [hae, Lp.coeFn_smul c x.toLp] with ζ hζ hs
    rw [EnergyVec.toLp_smul, hs, Pi.smul_apply, map_smul, hζ]
@[simp, grind =] theorem mem_phDomain_iff (x : EnergyVec sys) :
    x ∈ sys.phDomain ↔ ∃ u u' : ℝ → EuclideanSpace ℂ (Fin n),
      IsW1pInterval 2 1 u u' ∧ (∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
        u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)) ∧
      sys.WB₁ *ᵥ (u 1).ofLp + sys.WB₀ *ᵥ (u 0).ofLp = 0 := Iff.rfl

/-- Canonical continuous representative `u` of `Hsmooth * x` on `[0, 1]` for `x ∈ phDomain`. -/
def phRep (x : sys.phDomain) : ℝ → EuclideanSpace ℂ (Fin n) :=
  ((sys.mem_phDomain_iff x.1).mp x.2).choose
/-- Weak derivative `u'` of `phRep x` on `(0, 1)`. -/
def phRepDeriv (x : sys.phDomain) : ℝ → EuclideanSpace ℂ (Fin n) :=
  ((sys.mem_phDomain_iff x.1).mp x.2).choose_spec.choose
theorem phRep_isW1pInterval (x : sys.phDomain) :
    IsW1pInterval 2 1 (sys.phRep x) (sys.phRepDeriv x) :=
  ((sys.mem_phDomain_iff x.1).mp x.2).choose_spec.choose_spec.1
theorem phRep_continuousOn (x : sys.phDomain) : ContinuousOn (sys.phRep x) (Icc (0 : ℝ) 1) :=
  (sys.phRep_isW1pInterval x).continuousOn
theorem phRep_ae_eq (x : sys.phDomain) : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
    sys.phRep x ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.1.toLp ζ) :=
  ((sys.mem_phDomain_iff x.1).mp x.2).choose_spec.choose_spec.2.1
theorem phRep_boundary_zero (x : sys.phDomain) :
    sys.WB₁ *ᵥ (sys.phRep x 1).ofLp + sys.WB₀ *ᵥ (sys.phRep x 0).ofLp = 0 :=
  ((sys.mem_phDomain_iff x.1).mp x.2).choose_spec.choose_spec.2.2
theorem eqOn_phRep_of_witness (x : sys.phDomain) {u u' : ℝ → EuclideanSpace ℂ (Fin n)}
    (hu : IsW1pInterval 2 1 u u') (hae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.1.toLp ζ)) :
    EqOn u (sys.phRep x) (Icc (0 : ℝ) 1) :=
  (sys.exists_witness_unique x.1 hu (sys.phRep_isW1pInterval x) hae (sys.phRep_ae_eq x)).1
theorem ae_eq_phRepDeriv_of_witness (x : sys.phDomain) {u u' : ℝ → EuclideanSpace ℂ (Fin n)}
    (hu : IsW1pInterval 2 1 u u') (hae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.1.toLp ζ)) :
    u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] sys.phRepDeriv x :=
  (sys.exists_witness_unique x.1 hu (sys.phRep_isW1pInterval x) hae (sys.phRep_ae_eq x)).2
private lemma phRep_add_ae (x y : sys.phDomain) : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
    (sys.phRep x + sys.phRep y) ζ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) ((x + y).1.toLp ζ) := by
  filter_upwards [sys.phRep_ae_eq x, sys.phRep_ae_eq y, Lp.coeFn_add x.1.toLp y.1.toLp]
    with ζ hx hy ha
  simp only [Pi.add_apply, Submodule.coe_add, EnergyVec.toLp_add, ha, map_add, hx, hy]
private lemma phRep_smul_ae (c : ℂ) (x : sys.phDomain) : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
    c • sys.phRep x ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) ((c • x).1.toLp ζ) := by
  filter_upwards [sys.phRep_ae_eq x, Lp.coeFn_smul c x.1.toLp] with ζ hx hs
  rw [Submodule.coe_smul, EnergyVec.toLp_smul, hs, Pi.smul_apply, map_smul, hx]
theorem phRep_add_eqOn (x y : sys.phDomain) :
    EqOn (sys.phRep x + sys.phRep y) (sys.phRep (x + y)) (Icc (0 : ℝ) 1) :=
  sys.eqOn_phRep_of_witness (x + y) ((sys.phRep_isW1pInterval x).add (sys.phRep_isW1pInterval y))
    (sys.phRep_add_ae x y)
theorem phRepDeriv_add_ae (x y : sys.phDomain) :
    sys.phRepDeriv x + sys.phRepDeriv y =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      sys.phRepDeriv (x + y) :=
  sys.ae_eq_phRepDeriv_of_witness (x + y)
    ((sys.phRep_isW1pInterval x).add (sys.phRep_isW1pInterval y)) (sys.phRep_add_ae x y)
theorem phRep_smul_eqOn (c : ℂ) (x : sys.phDomain) :
    EqOn (fun ζ ↦ c • sys.phRep x ζ) (sys.phRep (c • x)) (Icc (0 : ℝ) 1) :=
  sys.eqOn_phRep_of_witness (c • x) (isW1pInterval_smul c (sys.phRep_isW1pInterval x))
    (sys.phRep_smul_ae c x)
theorem phRepDeriv_smul_ae (c : ℂ) (x : sys.phDomain) :
    (fun ζ ↦ c • sys.phRepDeriv x ζ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      sys.phRepDeriv (c • x) :=
  sys.ae_eq_phRepDeriv_of_witness (c • x) (isW1pInterval_smul c (sys.phRep_isW1pInterval x))
    (sys.phRep_smul_ae c x)

private lemma memLp_phOperator_rhs (x : sys.phDomain) :
    MemLp (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (sys.phRepDeriv x ζ) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (sys.phRep x ζ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((sys.phRep_isW1pInterval x).memLp_deriv.continuousLinearMap_comp
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁).restrictScalars ℝ)).add
    ((sys.phRep_isW1pInterval x).memLp.continuousLinearMap_comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀).restrictScalars ℝ))

/-- Port-Hamiltonian differential operator `A x = (P₁ d/dζ + G₀)(H x)` on `EnergyVec sys`. -/
def phOperator : EnergyVec sys →ₗ.[ℂ] EnergyVec sys where
  domain := sys.phDomain
  toFun := let m (z : sys.phDomain) := sys.memLp_phOperator_rhs z
    { toFun := fun x ↦ ⟨(m x).toLp _⟩
      map_add' := fun x y ↦ EnergyVec.ext <| Lp.ext <| by
        filter_upwards [(m (x + y)).coeFn_toLp, Lp.coeFn_add ((m x).toLp _) ((m y).toLp _),
          (m x).coeFn_toLp, (m y).coeFn_toLp, ae_restrict_mem measurableSet_Ioo,
          sys.phRepDeriv_add_ae x y] with ζ hxy ha hx hy hζ hd
        rw [hxy, EnergyVec.toLp_add, ha, Pi.add_apply, hx, hy,
          (sys.phRep_add_eqOn x y (Ioo_subset_Icc_self hζ)).symm, ← hd]
        simp only [Pi.add_apply, map_add]; abel
      map_smul' := fun c x ↦ EnergyVec.ext <| Lp.ext <| by
        filter_upwards [(m (c • x)).coeFn_toLp, Lp.coeFn_smul c ((m x).toLp _), (m x).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo, sys.phRepDeriv_smul_ae c x] with ζ hcx hs hx hζ hd
        rw [RingHom.id_apply, hcx, EnergyVec.toLp_smul, hs, Pi.smul_apply, hx,
          (sys.phRep_smul_eqOn c x (Ioo_subset_Icc_self hζ)).symm, ← hd]
        simp only [map_smul, smul_add] }
@[simp, grind =] theorem phOperator_domain : sys.phOperator.domain = sys.phDomain := (rfl)
theorem phOperator_apply_toLp (x : sys.phOperator.domain) :
    (sys.phOperator x).toLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁
          (sys.phRepDeriv ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
          (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ ζ) :=
  (sys.memLp_phOperator_rhs ⟨x.1, sys.phOperator_domain ▸ x.2⟩).coeFn_toLp
theorem phOperator_eq_of_witness {x : EnergyVec sys} {u u' : ℝ → EuclideanSpace ℂ (Fin n)}
    (hu : IsW1pInterval 2 1 u u') (hae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ))
    (hb : sys.WB₁ *ᵥ (u 1).ofLp + sys.WB₀ *ᵥ (u 0).ofLp = 0) :
    ∃ hx : x ∈ sys.phOperator.domain,
      (sys.phOperator ⟨x, hx⟩).toLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ) := by
  refine ⟨sys.phOperator_domain.symm ▸ ⟨u, u', hu, hae, hb⟩, ?_⟩
  filter_upwards [sys.phOperator_apply_toLp ⟨x, _⟩, ae_restrict_mem measurableSet_Ioo,
    sys.ae_eq_phRepDeriv_of_witness ⟨x, _⟩ hu hae] with ζ hAx hζ hd
  rw [hAx, (sys.eqOn_phRep_of_witness ⟨x, _⟩ hu hae (Ioo_subset_Icc_self hζ)).symm, hd]

/-- Boundary observation operator `C x = W_{C,1} (H x)(1) + W_{C,0} (H x)(0)` on `D(A)`. -/
def phOutput : sys.phOperator.domain →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (sys.WC₁ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 1).ofLp +
    sys.WC₀ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 0).ofLp)
  map_add' x y := by
    have h1 : sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 1 +
        sys.phRep ⟨y.1, sys.phOperator_domain ▸ y.2⟩ 1 =
        sys.phRep ⟨(x + y).1, sys.phOperator_domain ▸ (x + y).2⟩ 1 :=
      sys.phRep_add_eqOn _ _ (right_mem_Icc.mpr zero_le_one)
    have h0 : sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 0 +
        sys.phRep ⟨y.1, sys.phOperator_domain ▸ y.2⟩ 0 =
        sys.phRep ⟨(x + y).1, sys.phOperator_domain ▸ (x + y).2⟩ 0 :=
      sys.phRep_add_eqOn _ _ (left_mem_Icc.mpr zero_le_one)
    apply WithLp.ofLp_injective; rw [← h1, ← h0]; simp only [WithLp.ofLp_add, Matrix.mulVec_add]
    abel
  map_smul' c x := by
    have h1 : c • sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 1 =
        sys.phRep ⟨(c • x).1, sys.phOperator_domain ▸ (c • x).2⟩ 1 :=
      sys.phRep_smul_eqOn c _ (right_mem_Icc.mpr zero_le_one)
    have h0 : c • sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 0 =
        sys.phRep ⟨(c • x).1, sys.phOperator_domain ▸ (c • x).2⟩ 0 :=
      sys.phRep_smul_eqOn c _ (left_mem_Icc.mpr zero_le_one)
    apply WithLp.ofLp_injective; rw [← h1, ← h0]
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_add]
@[simp, grind =] theorem phOutput_apply (x : sys.phOperator.domain) : sys.phOutput x =
    WithLp.toLp 2 (sys.WC₁ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 1).ofLp +
      sys.WC₀ *ᵥ (sys.phRep ⟨x.1, sys.phOperator_domain ▸ x.2⟩ 0).ofLp) := (rfl)
theorem phOutput_eq_of_witness (x : sys.phOperator.domain)
    {u u' : ℝ → EuclideanSpace ℂ (Fin n)} (hu : IsW1pInterval 2 1 u u')
    (hae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      u ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.1.toLp ζ)) :
    sys.phOutput x = WithLp.toLp 2 (sys.WC₁ *ᵥ (u 1).ofLp + sys.WC₀ *ᵥ (u 0).ofLp) := by
  rw [phOutput_apply, sys.eqOn_phRep_of_witness ⟨x.1, sys.phOperator_domain ▸ x.2⟩ hu hae
    (right_mem_Icc.mpr zero_le_one), sys.eqOn_phRep_of_witness ⟨x.1, sys.phOperator_domain ▸ x.2⟩
    hu hae (left_mem_Icc.mpr zero_le_one)]
private lemma integral_norm_Lp_le {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ∫ ζ in Ioo (0 : ℝ) 1, ‖f ζ‖ ≤ ‖f‖ :=
  have _ := Real.isFiniteMeasure_restrict_Ioo 0 1
  by simpa [Measure.restrict_apply_univ, Real.volume_Ioo] using Lp.integral_norm_le_mul_norm f

/-- Graph-norm boundedness of the boundary observation operator `phOutput : D(A) → ℂⁿ`. -/
theorem phOutput_graphBounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : sys.phOperator.domain,
    ‖sys.phOutput x‖ ≤ K * (‖(x : EnergyVec sys)‖ + ‖sys.phOperator x‖) := by
  obtain ⟨c₁, _, hc₁_pos, _, hbd⟩ := EnergyVec.exists_norm_equiv sys
  let clm (M : Matrix (Fin n) (Fin n) ℂ) := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  let CH_op := (n : ℝ) * sys.CH_bound; let CP₁_op := ‖clm sys.P₁⁻¹‖; let CG₀_op := ‖clm sys.G₀‖
  let C_x := CH_op * c₁⁻¹ + CP₁_op * (CG₀_op * CH_op * c₁⁻¹); let C_Ax := CP₁_op * c₁⁻¹
  let K := (‖clm sys.WC₁‖ + ‖clm sys.WC₀‖) * max C_x C_Ax
  have hL1 : ∀ z : EnergyVec sys, ∫ ζ in Ioo (0 : ℝ) 1, ‖z.toLp ζ‖ ≤ c₁⁻¹ * ‖z‖ := fun z ↦
    (integral_norm_Lp_le z.toLp).trans
      (by rw [inv_mul_eq_div, le_div_iff₀' hc₁_pos]; exact (hbd z).1)
  refine ⟨K, mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_of_le_right
    (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hc₁_pos.le))), fun x ↦ ?_⟩
  let xD : sys.phDomain := ⟨x.1, sys.phOperator_domain ▸ x.2⟩; have hu := sys.phRep_isW1pInterval xD
  have hu_int : IntegrableOn (fun ζ ↦ ‖sys.phRep xD ζ‖) (Ioo (0 : ℝ) 1) volume :=
    (hu.continuousOn.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hu_le : ∫ ζ in Ioo (0 : ℝ) 1, ‖sys.phRep xD ζ‖ ≤
      CH_op * c₁⁻¹ * ‖(x : EnergyVec sys)‖ :=
    ((integral_mono_ae hu_int (((Lp.memLp x.1.toLp).integrable one_le_two).norm.const_mul
      CH_op) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, sys.phRep_ae_eq xD] with ζ hζ heq
      rw [heq]; exact sys.norm_toEuclideanCLM_Hsmooth_le hζ (x.1.toLp ζ)).trans_eq
      (integral_const_mul _ _)).trans <| (mul_le_mul_of_nonneg_left (hL1 x.1)
      (mul_nonneg (Nat.cast_nonneg n) sys.hCH_bound_nonneg)).trans_eq (by ring)
  have hu'_le : ∫ ζ in Ioo (0 : ℝ) 1, ‖sys.phRepDeriv xD ζ‖ ≤
      CP₁_op * (CG₀_op * CH_op * c₁⁻¹) * ‖(x : EnergyVec sys)‖ + C_Ax * ‖sys.phOperator x‖ := by
    have hae : (fun ζ ↦ ‖sys.phRepDeriv xD ζ‖) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun ζ ↦ CP₁_op * (‖(sys.phOperator x).toLp ζ‖ + CG₀_op * ‖sys.phRep xD ζ‖) := by
      filter_upwards [sys.phOperator_apply_toLp x] with ζ hAx
      rw [show sys.phRepDeriv xD ζ = Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
          ((sys.phOperator x).toLp ζ -
            Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (sys.phRep xD ζ)) from by
        rw [hAx, add_sub_cancel_right, ← mul_apply_eq_comp, ← map_mul,
          Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁, map_one, one_apply_eq_self]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)))
        (norm_nonneg _))
    have hint_Ax := ((Lp.memLp (sys.phOperator x).toLp).integrable one_le_two).norm
    calc ∫ ζ in Ioo (0 : ℝ) 1, ‖sys.phRepDeriv xD ζ‖
        ≤ ∫ ζ in Ioo (0 : ℝ) 1,
            CP₁_op * (‖(sys.phOperator x).toLp ζ‖ + CG₀_op * ‖sys.phRep xD ζ‖) :=
          integral_mono_ae (hu.integrableOn_deriv one_le_two).norm
            ((hint_Ax.add (hu_int.const_mul CG₀_op)).const_mul CP₁_op) hae
      _ ≤ CP₁_op * (c₁⁻¹ * ‖sys.phOperator x‖ +
            CG₀_op * (CH_op * c₁⁻¹ * ‖(x : EnergyVec sys)‖)) := by
          rw [integral_const_mul, integral_add hint_Ax (hu_int.const_mul CG₀_op),
            integral_const_mul]; gcongr; exact hL1 (sys.phOperator x)
      _ = CP₁_op * (CG₀_op * CH_op * c₁⁻¹) * ‖(x : EnergyVec sys)‖ +
            C_Ax * ‖sys.phOperator x‖ := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖sys.phRep xD t‖ ≤
      max C_x C_Ax * (‖(x : EnergyVec sys)‖ + ‖sys.phOperator x‖) := fun t ht ↦ by
    have hsob := hu.hasWeakLineDerivOn.norm_le_setAverage_add_integral zero_lt_one
      (hu.integrableOn_deriv one_le_two) hu.continuousOn EventuallyEq.rfl ht
    rw [setAverage_eq, Measure.real, Real.volume_Ioo] at hsob; norm_num at hsob
    have h2 := add_le_add (mul_le_mul_of_nonneg_right (le_max_left C_x C_Ax) (norm_nonneg x.1))
      (mul_le_mul_of_nonneg_right (le_max_right C_x C_Ax) (norm_nonneg (sys.phOperator x)))
    linarith
  have hC : ‖sys.phOutput x‖ ≤ ‖clm sys.WC₁‖ * ‖sys.phRep xD 1‖ +
      ‖clm sys.WC₀‖ * ‖sys.phRep xD 0‖ := by
    rw [phOutput_apply]
    change ‖clm sys.WC₁ (sys.phRep xD 1) + clm sys.WC₀ (sys.phRep xD 0)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (ContinuousLinearMap.le_opNorm _ _))
  exact hC.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (hpt 1 (right_mem_Icc.mpr zero_le_one)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hpt 0 (left_mem_Icc.mpr zero_le_one)) (norm_nonneg _))).trans_eq
    (by dsimp only [K]; rw [mul_assoc, add_mul]))

end PortHamiltonianSystem

/-! ### 4. Port-Hamiltonian semigroup and `A - (Re G₀) H` perturbation -/

/-- Standing well-posedness hypothesis: the port-Hamiltonian differential operator `sys.phOperator`
generates a complex-linear `C₀`-semigroup on `EnergyVec sys`. -/
structure PortHamiltonianSemigroup {n : ℕ} (sys : PortHamiltonianSystem n) where
  /-- Strongly continuous semigroup generated by `sys.phOperator`. -/
  S : StronglyContinuousSemigroup (EnergyVec sys)
  /-- Complex linearity of the semigroup. -/
  hS_lin : S.IsComplexLinear
  /-- Identification of the complex generator with `sys.phOperator`. -/
  hgen : S.complexGenerator hS_lin = sys.phOperator

namespace PortHamiltonianSemigroup
variable {n : ℕ} {sys : PortHamiltonianSystem n} (sem : PortHamiltonianSemigroup sys)
theorem mem_domain_iff (x : EnergyVec sys) : x ∈ sem.S.domain ↔ x ∈ sys.phDomain := by
  rw [← sem.S.mem_complexDomain_iff sem.hS_lin, ← sem.S.complexGenerator_domain sem.hS_lin,
    sem.hgen, sys.phOperator_domain]
theorem generator_eq_restrictScalars : sem.S.generator = sys.phOperator.restrictScalars ℝ := by
  rw [← sem.hgen, sem.S.complexGenerator_restrictScalars]
end PortHamiltonianSemigroup

namespace PortHamiltonianSystem
variable {n : ℕ} (sys : PortHamiltonianSystem n)

private lemma memLp_reG₀H
    (f : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.reG₀ * sys.Hsmooth ζ) (f ζ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa [map_mul] using (EnergyVec.memLp_Hsmooth_apply sys f).continuousLinearMap_comp
    (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀)
private def reG₀H_lm : EnergyVec sys →ₗ[ℂ] EnergyVec sys :=
  let m (z : EnergyVec sys) := sys.memLp_reG₀H z.toLp
  { toFun := fun x ↦ ⟨(m x).toLp _⟩
    map_add' := fun x y ↦ EnergyVec.ext <| Lp.ext <| by
      filter_upwards [(m (x + y)).coeFn_toLp, Lp.coeFn_add ((m x).toLp _) ((m y).toLp _),
        (m x).coeFn_toLp, (m y).coeFn_toLp, Lp.coeFn_add x.toLp y.toLp] with ζ hxy ha hx hy hf
      conv_rhs => rw [EnergyVec.toLp_add]
      rw [hxy, EnergyVec.toLp_add, hf, Pi.add_apply, map_add, ← hx, ← hy, ← Pi.add_apply, ← ha]
    map_smul' := fun c x ↦ EnergyVec.ext <| Lp.ext <| by
      filter_upwards [(m (c • x)).coeFn_toLp, Lp.coeFn_smul c ((m x).toLp _), (m x).coeFn_toLp,
        Lp.coeFn_smul c x.toLp] with ζ hcx hs hx hf
      conv_rhs => rw [RingHom.id_apply, EnergyVec.toLp_smul]
      rw [hcx, EnergyVec.toLp_smul, hf, Pi.smul_apply, map_smul, ← hx, ← Pi.smul_apply, ← hs] }

/-- Bounded linear operator `(Re G₀) H` on `EnergyVec sys`. -/
def reG₀H : EnergyVec sys →L[ℂ] EnergyVec sys :=
  let h := EnergyVec.exists_norm_equiv sys
  let Cre := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀‖ * ((n : ℝ) * sys.CH_bound)
  LinearMap.mkContinuous sys.reG₀H_lm (h.choose_spec.choose * Cre * h.choose⁻¹) fun x ↦ by
    have hbd := h.choose_spec.choose_spec.2.2
    have hLp : ‖(sys.reG₀H_lm x).toLp‖ ≤ Cre * ‖x.toLp‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(sys.memLp_reG₀H x.toLp).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with ζ hζ hIoo
      rw [show (sys.reG₀H_lm x).toLp = (sys.memLp_reG₀H x.toLp).toLp _ from rfl,
        hζ, map_mul, mul_apply_eq_comp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul_of_nonneg_left
        (sys.norm_toEuclideanCLM_Hsmooth_le hIoo (x.toLp ζ)) (norm_nonneg _)).trans_eq (by ring)
    have hx_le : ‖x.toLp‖ ≤ h.choose⁻¹ * ‖x‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' h.choose_spec.choose_spec.1]; exact (hbd x).1
    have := sys.hCH_bound_nonneg
    exact (hbd (sys.reG₀H_lm x)).2.trans <| (mul_le_mul_of_nonneg_left (hLp.trans
      (mul_le_mul_of_nonneg_left hx_le (by positivity)))
      h.choose_spec.choose_spec.2.1.le).trans_eq (by ring)
theorem reG₀H_toLp_ae (x : EnergyVec sys) :
    (sys.reG₀H x).toLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.reG₀ * sys.Hsmooth ζ) (x.toLp ζ) := by
  rw [reG₀H, LinearMap.mkContinuous_apply]; exact (sys.memLp_reG₀H x.toLp).coeFn_toLp
theorem reG₀H_toLp_ae' (x : EnergyVec sys) :
    (sys.reG₀H x).toLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.reG₀
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) (x.toLp ζ)) :=
  (sys.reG₀H_toLp_ae x).mono fun _ h ↦ by simpa [map_mul] using h

/-- Skew-part perturbed port-Hamiltonian operator `A - (Re G₀) H` on `EnergyVec sys`. -/
def phPerturbedOperator : EnergyVec sys →ₗ.[ℂ] EnergyVec sys :=
  (-(sys.reG₀H.toLinearMap)) +ᵥ sys.phOperator
theorem phPerturbedOperator_def :
    sys.phPerturbedOperator = (-(sys.reG₀H.toLinearMap)) +ᵥ sys.phOperator := (rfl)
@[simp, grind =]
theorem phPerturbedOperator_domain : sys.phPerturbedOperator.domain = sys.phOperator.domain := by
  rw [phPerturbedOperator, LinearPMap.vadd_domain]
private lemma linearPMap_congr_fun {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : E →ₗ.[ℂ] E} (h : f = g) {x : E} (hx : x ∈ f.domain) (hy : x ∈ g.domain) :
    f ⟨x, hx⟩ = g ⟨x, hy⟩ := by subst h; rfl
theorem phPerturbedOperator_apply (x : sys.phPerturbedOperator.domain) :
    sys.phPerturbedOperator x =
      sys.phOperator ⟨(x : EnergyVec sys), sys.phPerturbedOperator_domain ▸ x.2⟩ -
        sys.reG₀H (x : EnergyVec sys) := by
  have hx' : (x : EnergyVec sys) ∈ (-(sys.reG₀H.toLinearMap) +ᵥ sys.phOperator).domain := by
    rw [LinearPMap.vadd_domain, ← sys.phPerturbedOperator_domain]; exact x.2
  rw [linearPMap_congr_fun sys.phPerturbedOperator_def x.2 hx', LinearPMap.vadd_apply,
    LinearMap.neg_apply, ContinuousLinearMap.coe_coe, neg_add_eq_sub]
theorem phPerturbedOperator_apply_toLp (x : sys.phPerturbedOperator.domain) :
    (sys.phPerturbedOperator x).toLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁
          (sys.phRepDeriv ⟨(x : EnergyVec sys),
            sys.phOperator_domain ▸ sys.phPerturbedOperator_domain ▸ x.2⟩ ζ) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.G₀ - sys.reG₀)
          (sys.phRep ⟨(x : EnergyVec sys),
            sys.phOperator_domain ▸ sys.phPerturbedOperator_domain ▸ x.2⟩ ζ) := by
  have hx' : (x : EnergyVec sys) ∈ sys.phOperator.domain := by
    rw [← sys.phPerturbedOperator_domain]; exact x.2
  filter_upwards [Lp.coeFn_sub (sys.phOperator ⟨(x : EnergyVec sys), hx'⟩).toLp
      (sys.reG₀H (x : EnergyVec sys)).toLp, sys.phOperator_apply_toLp ⟨(x : EnergyVec sys), hx'⟩,
    sys.reG₀H_toLp_ae' (x : EnergyVec sys),
    sys.phRep_ae_eq ⟨(x : EnergyVec sys), sys.phOperator_domain ▸ hx'⟩] with ζ hsub hAx hre hu
  rw [sys.phPerturbedOperator_apply x, EnergyVec.toLp_sub, hsub, Pi.sub_apply, hAx, hre, ← hu]
  simp only [map_sub, sub_apply]; abel

end PortHamiltonianSystem

end Papers.arxiv_2104_12364

end
