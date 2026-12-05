/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Jianyun
   Zhang, "Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted
   Sum-Rate vs Probing Power Tradeoff", arXiv:2101.11957 (v1), https://arxiv.org/abs/2101.11957,
   DOI: https://doi.org/10.1109/ACCESS.2020.3025156. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Matrix

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Radar-Communication System Models and Problem Formulations

This module formalizes the system models, performance metrics, and transmission optimization
problems for multi-antenna joint radar-communication (RadCom) platforms under separated and shared
antenna deployments, following Sections II and III of Chengcheng Xu, Bruno Clerckx, and Jianyun
Zhang, *Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted Sum-Rate
vs Probing Power Tradeoff* (`arXiv:2101.11957v1`).

## Main declarations

* **ULA steering vectors**:
  `Papers.arxiv_2101_11957.ulaSteeringVec`, `Papers.arxiv_2101_11957.ulaSteeringRadar`,
  `Papers.arxiv_2101_11957.ulaSteeringComm`, `Papers.arxiv_2101_11957.ulaSteeringVec_ne_zero`,
  `Papers.arxiv_2101_11957.ulaSteeringComm_ne_zero`,
  `Papers.arxiv_2101_11957.norm_ulaSteeringVec_apply`,
  `Papers.arxiv_2101_11957.sum_normSq_ulaSteeringVec`,
  `Papers.arxiv_2101_11957.ulaSteeringVec_finSumFinEquiv`.
* **Separated deployment model and Problem (9)**:
  `Papers.arxiv_2101_11957.sepTransmitCov`, `Papers.arxiv_2101_11957.posSemidef_sepTransmitCov`,
  `Papers.arxiv_2101_11957.sepRadarProbingPower`, `Papers.arxiv_2101_11957.sepCommProbingPower`,
  `Papers.arxiv_2101_11957.sepProbingPower`, `Papers.arxiv_2101_11957.sepInterfNoise`,
  `Papers.arxiv_2101_11957.sepSINR`, `Papers.arxiv_2101_11957.sepRate`,
  `Papers.arxiv_2101_11957.sepWSR`, `Papers.arxiv_2101_11957.sepObjective`,
  `Papers.arxiv_2101_11957.IsSepFeasible`,
  `Papers.arxiv_2101_11957.hermQuadForm_sepTransmitCov_eq`,
  `Papers.arxiv_2101_11957.hermQuadForm_sepTransmitCov_ula`,
  `Papers.arxiv_2101_11957.sepCommProbingPower_eq_sum_col`,
  `Papers.arxiv_2101_11957.re_trace_mul_conjTranspose_eq_sum_normSq`,
  `Papers.arxiv_2101_11957.isSepFeasible_zero_smul_one`,
  `Papers.arxiv_2101_11957.isCompact_sepFeasible`,
  `Papers.arxiv_2101_11957.continuousOn_sepObjective_of_posSemidef`,
  `Papers.arxiv_2101_11957.exists_isMaxOn_sepObjective`,
  `Papers.arxiv_2101_11957.re_trace_eq_of_isMaxOn_sepObjective`.
* **Shared deployment model and Problem (10)**:
  `Papers.arxiv_2101_11957.sharedInterfNoise`, `Papers.arxiv_2101_11957.sharedSINR`,
  `Papers.arxiv_2101_11957.sharedRate`, `Papers.arxiv_2101_11957.sharedWSR`,
  `Papers.arxiv_2101_11957.sharedProbingPower`, `Papers.arxiv_2101_11957.sharedObjective`,
  `Papers.arxiv_2101_11957.IsSharedFeasible`,
  `Papers.arxiv_2101_11957.isSharedFeasible_iff_rowSum`,
  `Papers.arxiv_2101_11957.re_trace_eq_of_isSharedFeasible`,
  `Papers.arxiv_2101_11957.exists_isSharedFeasible`,
  `Papers.arxiv_2101_11957.isCompact_sharedFeasible`,
  `Papers.arxiv_2101_11957.continuous_sharedObjective`,
  `Papers.arxiv_2101_11957.exists_isMaxOn_sharedObjective`.

## Source correspondence

Anchored to `access.tex` (`arXiv:2101.11957v1`), Sections II–III:

* Section II.A (Eqs. (2)–(5)): `ulaSteeringVec`, `ulaSteeringRadar`,
  `ulaSteeringComm`, `sepInterfNoise`, `sepSINR`, `sepRate`, `sepWSR`, `sepTransmitCov`,
  `sepProbingPower`, `hermQuadForm_sepTransmitCov_eq`, `hermQuadForm_sepTransmitCov_ula`.
* Section II.B (Eqs. (6)–(8)): `sharedInterfNoise`, `sharedSINR`, `sharedRate`, `sharedWSR`,
  `sharedProbingPower`. Note that `sharedWSR` uses `sharedRate` per Eq. (10) rather than the
  notation slip printing `R^{\text{S}}_k(\mathbf{P}, \mathbf{R}_{\text{x}})` in Section II.B prose.
* Section III (Eqs. (9)–(10)): `sepObjective`, `IsSepFeasible`, `exists_isMaxOn_sepObjective`,
  `re_trace_eq_of_isMaxOn_sepObjective`, `sharedObjective`, `IsSharedFeasible`,
  `re_trace_eq_of_isSharedFeasible`, `exists_isMaxOn_sharedObjective`.
-/

public section

namespace Papers.arxiv_2101_11957

open Matrix PaperLib
open scoped ComplexConjugate ComplexOrder

/-! ### Uniform Linear Array (ULA) steering vectors -/

section ULA

/-- Transmit steering vector of an `N`-element uniform linear array (ULA) with normalized
adjacent-element spacing `δ` (in wavelengths) at target azimuth angle `θm`. -/
noncomputable def ulaSteeringVec (N : ℕ) (δ θm : ℝ) (n : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * δ * Real.sin θm : ℝ) : ℂ))

/-- Elementwise evaluation of `ulaSteeringVec`. -/
@[simp, grind =]
theorem ulaSteeringVec_apply (N : ℕ) (δ θm : ℝ) (n : Fin N) :
    ulaSteeringVec N δ θm n =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * δ * Real.sin θm : ℝ) : ℂ)) := by
  rw [ulaSteeringVec]

/-- Definitional formula for `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (N : ℕ) (δ θm : ℝ) :
    ulaSteeringVec N δ θm =
      fun n : Fin N ↦
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * δ * Real.sin θm : ℝ) : ℂ)) := by
  funext n
  exact ulaSteeringVec_apply N δ θm n

/-- Radar subarray ULA steering vector `a₁(θm)` on the first `Ntr` antennas. -/
noncomputable def ulaSteeringRadar (Ntr : ℕ) (δ θm : ℝ) : Fin Ntr → ℂ :=
  ulaSteeringVec Ntr δ θm

/-- Definitional formula for `ulaSteeringRadar`. -/
theorem ulaSteeringRadar_def (Ntr : ℕ) (δ θm : ℝ) :
    ulaSteeringRadar Ntr δ θm = ulaSteeringVec Ntr δ θm := by rw [ulaSteeringRadar]

/-- Elementwise evaluation of `ulaSteeringRadar`. -/
@[simp, grind =]
theorem ulaSteeringRadar_apply (Ntr : ℕ) (δ θm : ℝ) (n : Fin Ntr) :
    ulaSteeringRadar Ntr δ θm n = ulaSteeringVec Ntr δ θm n := by rw [ulaSteeringRadar_def]

/-- Communication subarray ULA steering vector `a₂(θm)` on the trailing `Ntc` antennas indexed
`Ntr, …, Ntr + Ntc - 1`. -/
noncomputable def ulaSteeringComm (Ntr Ntc : ℕ) (δ θm : ℝ) (m : Fin Ntc) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * ((Ntr + m : ℕ) : ℝ) * δ * Real.sin θm : ℝ) : ℂ))

/-- Elementwise evaluation of `ulaSteeringComm`. -/
@[simp, grind =]
theorem ulaSteeringComm_apply (Ntr Ntc : ℕ) (δ θm : ℝ) (m : Fin Ntc) :
    ulaSteeringComm Ntr Ntc δ θm m =
      Complex.exp
        (Complex.I * ((2 * Real.pi * ((Ntr + m : ℕ) : ℝ) * δ * Real.sin θm : ℝ) : ℂ)) := by
  rw [ulaSteeringComm]

/-- Definitional formula for `ulaSteeringComm`. -/
theorem ulaSteeringComm_def (Ntr Ntc : ℕ) (δ θm : ℝ) :
    ulaSteeringComm Ntr Ntc δ θm =
      fun m : Fin Ntc ↦
        Complex.exp
          (Complex.I * ((2 * Real.pi * ((Ntr + m : ℕ) : ℝ) * δ * Real.sin θm : ℝ) : ℂ)) := by
  funext m; exact ulaSteeringComm_apply Ntr Ntc δ θm m

/-- Every entry of `ulaSteeringVec` has unit modulus. -/
theorem norm_ulaSteeringVec_apply (N : ℕ) (δ θm : ℝ) (n : Fin N) :
    ‖ulaSteeringVec N δ θm n‖ = 1 := by
  rw [ulaSteeringVec_apply, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of `ulaSteeringVec` has squared modulus `1`. -/
theorem normSq_ulaSteeringVec_apply (N : ℕ) (δ θm : ℝ) (n : Fin N) :
    ‖ulaSteeringVec N δ θm n‖ ^ 2 = 1 := by rw [norm_ulaSteeringVec_apply, one_pow]

/-- Every entry of `ulaSteeringRadar` has unit modulus. -/
theorem norm_ulaSteeringRadar_apply (Ntr : ℕ) (δ θm : ℝ) (n : Fin Ntr) :
    ‖ulaSteeringRadar Ntr δ θm n‖ = 1 := by
  rw [ulaSteeringRadar_apply, norm_ulaSteeringVec_apply]

/-- Every entry of `ulaSteeringRadar` has squared modulus `1`. -/
theorem normSq_ulaSteeringRadar_apply (Ntr : ℕ) (δ θm : ℝ) (n : Fin Ntr) :
    ‖ulaSteeringRadar Ntr δ θm n‖ ^ 2 = 1 := by rw [norm_ulaSteeringRadar_apply, one_pow]

/-- Every entry of `ulaSteeringComm` has unit modulus. -/
theorem norm_ulaSteeringComm_apply (Ntr Ntc : ℕ) (δ θm : ℝ) (m : Fin Ntc) :
    ‖ulaSteeringComm Ntr Ntc δ θm m‖ = 1 := by
  rw [ulaSteeringComm_apply, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of `ulaSteeringComm` has squared modulus `1`. -/
theorem normSq_ulaSteeringComm_apply (Ntr Ntc : ℕ) (δ θm : ℝ) (m : Fin Ntc) :
    ‖ulaSteeringComm Ntr Ntc δ θm m‖ ^ 2 = 1 := by rw [norm_ulaSteeringComm_apply, one_pow]

/-- The squared Euclidean norm of `ulaSteeringVec N δ θm` equals `N`. -/
theorem sum_normSq_ulaSteeringVec (N : ℕ) (δ θm : ℝ) :
    ∑ n : Fin N, ‖ulaSteeringVec N δ θm n‖ ^ 2 = (N : ℝ) := by
  simp only [normSq_ulaSteeringVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- The squared Euclidean norm of `ulaSteeringRadar Ntr δ θm` equals `Ntr`. -/
theorem sum_normSq_ulaSteeringRadar (Ntr : ℕ) (δ θm : ℝ) :
    ∑ n : Fin Ntr, ‖ulaSteeringRadar Ntr δ θm n‖ ^ 2 = (Ntr : ℝ) := by
  simp only [normSq_ulaSteeringRadar_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]

/-- The squared Euclidean norm of `ulaSteeringComm Ntr Ntc δ θm` equals `Ntc`. -/
theorem sum_normSq_ulaSteeringComm (Ntr Ntc : ℕ) (δ θm : ℝ) :
    ∑ m : Fin Ntc, ‖ulaSteeringComm Ntr Ntc δ θm m‖ ^ 2 = (Ntc : ℝ) := by
  simp only [normSq_ulaSteeringComm_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]

/-- Splitting the full `(Ntr + Ntc)`-element ULA steering vector along `finSumFinEquiv` recovers
the radar subarray steering vector on the left block and the communication subarray steering
vector on the right block. -/
theorem ulaSteeringVec_finSumFinEquiv (Ntr Ntc : ℕ) (δ θm : ℝ) (i : Fin Ntr ⊕ Fin Ntc) :
    ulaSteeringVec (Ntr + Ntc) δ θm (finSumFinEquiv i) =
      Sum.elim (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) i := by
  rcases i with i | j
  · simp [ulaSteeringVec_apply, ulaSteeringRadar_apply]
  · simp [ulaSteeringVec_apply, ulaSteeringComm_apply]

/-- For `0 < N`, the ULA steering vector `ulaSteeringVec N δ θm` is nonzero. -/
theorem ulaSteeringVec_ne_zero {N : ℕ} (hN : 0 < N) (δ θm : ℝ) :
    ulaSteeringVec N δ θm ≠ 0 := by
  intro h
  have h0 : ‖ulaSteeringVec N δ θm ⟨0, hN⟩‖ = ‖(0 : Fin N → ℂ) ⟨0, hN⟩‖ :=
    congrArg (fun v ↦ ‖v ⟨0, hN⟩‖) h
  rw [norm_ulaSteeringVec_apply, Pi.zero_apply, norm_zero] at h0
  exact one_ne_zero h0

/-- For `0 < Ntc`, the communication subarray ULA steering vector `ulaSteeringComm Ntr Ntc δ θm`
is nonzero. -/
theorem ulaSteeringComm_ne_zero (Ntr : ℕ) {Ntc : ℕ} (hNtc : 0 < Ntc) (δ θm : ℝ) :
    ulaSteeringComm Ntr Ntc δ θm ≠ 0 := by
  intro h
  have h0 : ‖ulaSteeringComm Ntr Ntc δ θm ⟨0, hNtc⟩‖ = ‖(0 : Fin Ntc → ℂ) ⟨0, hNtc⟩‖ :=
    congrArg (fun v ↦ ‖v ⟨0, hNtc⟩‖) h
  rw [norm_ulaSteeringComm_apply, Pi.zero_apply, norm_zero] at h0
  exact one_ne_zero h0

end ULA

/-! ### Private matrix and continuity helpers -/

section Helpers

private theorem hermQuadForm_mul_conjTranspose_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (a : m → ℂ) (P : Matrix m n ℂ) :
    Matrix.hermQuadForm (P * Pᴴ) a = ∑ k : n, ‖star a ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 := by
  rw [Matrix.hermQuadForm_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hleft : (star a ᵥ* P) k = star a ⬝ᵥ (fun i ↦ P i k) := by
    simp [Matrix.vecMul, dotProduct]
  have hright : (Pᴴ *ᵥ a) k = star (star a ⬝ᵥ (fun i ↦ P i k)) := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hleft, hright, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
  rfl

private theorem continuous_hermQuadForm {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    Continuous (fun A : Matrix ι ι ℂ ↦ Matrix.hermQuadForm A x) := by
  simp_rw [Matrix.hermQuadForm_def]
  change Continuous (fun A : Matrix ι ι ℂ ↦ Complex.re (star x ⬝ᵥ A *ᵥ x))
  exact Complex.continuous_re.comp
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

private theorem continuous_colNormSq {m n : Type*} [Fintype m] (v : m → ℂ) (k : n) :
    Continuous (fun P : Matrix m n ℂ ↦ ‖star v ⬝ᵥ (fun i ↦ P i k)‖ ^ 2) := by
  have hcol : Continuous (fun P : Matrix m n ℂ ↦ (fun i : m ↦ P i k)) :=
    continuous_pi fun i ↦ (continuous_apply k).comp ((continuous_apply i).comp continuous_id)
  exact ((continuous_const.dotProduct hcol).norm).pow 2

private theorem hermQuadForm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℂ) (e : α ≃ β) (v : β → ℂ) :
    Matrix.hermQuadForm (M.submatrix e.symm e.symm) v = Matrix.hermQuadForm M (v ∘ e) := by
  rw [Matrix.hermQuadForm_def, Matrix.hermQuadForm_def]
  congr 1
  rw [dotProduct, dotProduct, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, Pi.star_apply, mulVec, submatrix_apply, dotProduct,
    Equiv.symm_apply_apply]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ ↦ by simp

end Helpers

/-! ### Separated deployment (Section II.A and Problem (9)) -/

section Separated

/-- Overall transmit covariance matrix `Cₜ = \mathrm{diag}(Rₓ, P Pᴴ)` in the separated
deployment (`Ntr` radar antennas and `Ntc` communication antennas). -/
def sepTransmitCov {Ntr Ntc K : ℕ} (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) : Matrix (Fin Ntr ⊕ Fin Ntc) (Fin Ntr ⊕ Fin Ntc) ℂ :=
  Matrix.fromBlocks Rx 0 0 (P * Pᴴ)

/-- Definitional formula for `sepTransmitCov`. -/
theorem sepTransmitCov_def {Ntr Ntc K : ℕ} (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    sepTransmitCov Rx P = Matrix.fromBlocks Rx 0 0 (P * Pᴴ) := by rw [sepTransmitCov]

/-- When the radar covariance matrix `Rx` is positive semidefinite, the overall separated
transmit covariance matrix `sepTransmitCov Rx P` is also positive semidefinite. -/
theorem posSemidef_sepTransmitCov {Ntr Ntc K : ℕ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hRx : Rx.PosSemidef) (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    (sepTransmitCov Rx P).PosSemidef := by
  have hH : (sepTransmitCov Rx P).IsHermitian := by
    simp only [sepTransmitCov_def, IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
      hRx.isHermitian.eq, (isHermitian_mul_conjTranspose_self P).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [sepTransmitCov_def, fromBlocks_mulVec, dotProduct_block, zero_mulVec, add_zero, zero_mulVec,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hRx.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    ((posSemidef_self_mul_conjTranspose P).dotProduct_mulVec_nonneg (x ∘ Sum.inr))

/-- Radar probing power contribution `a₁ᴴ Rₓ a₁` in the separated deployment. -/
noncomputable def sepRadarProbingPower {Ntr : ℕ} (a₁ : Fin Ntr → ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) : ℝ :=
  Matrix.hermQuadForm Rx a₁

/-- Definitional formula for `sepRadarProbingPower`. -/
theorem sepRadarProbingPower_def {Ntr : ℕ} (a₁ : Fin Ntr → ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    sepRadarProbingPower a₁ Rx = Matrix.hermQuadForm Rx a₁ := by rw [sepRadarProbingPower]

/-- Communication probing power contribution `a₂ᴴ P Pᴴ a₂` in the separated deployment. -/
noncomputable def sepCommProbingPower {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) : ℝ :=
  Matrix.hermQuadForm (P * Pᴴ) a₂

/-- Definitional formula for `sepCommProbingPower`. -/
theorem sepCommProbingPower_def {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    sepCommProbingPower a₂ P = Matrix.hermQuadForm (P * Pᴴ) a₂ := by rw [sepCommProbingPower]

/-- Total target probing power `a₁ᴴ Rₓ a₁ + a₂ᴴ P Pᴴ a₂` in the separated deployment. -/
noncomputable def sepProbingPower {Ntr Ntc K : ℕ} (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ) : ℝ :=
  sepRadarProbingPower a₁ Rx + sepCommProbingPower a₂ P

/-- Definitional formula for `sepProbingPower`. -/
theorem sepProbingPower_def {Ntr Ntc K : ℕ} (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    sepProbingPower a₁ a₂ Rx P = sepRadarProbingPower a₁ Rx + sepCommProbingPower a₂ P := by
  rw [sepProbingPower]

/-- Block-matrix probing-power decomposition: evaluating `aᴴ Cₜ a` on `Sum.elim a₁ a₂` equals
`sepProbingPower a₁ a₂ Rx P`. -/
theorem hermQuadForm_sepTransmitCov_eq {Ntr Ntc K : ℕ} (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    Matrix.hermQuadForm (sepTransmitCov Rx P) (Sum.elim a₁ a₂) = sepProbingPower a₁ a₂ Rx P := by
  rw [Matrix.hermQuadForm_def, sepTransmitCov_def, fromBlocks_mulVec, dotProduct_block,
    zero_mulVec, add_zero, zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hstar_l : star (Sum.elim a₁ a₂) ∘ Sum.inl = star a₁ := by ext i; rfl
  have hstar_r : star (Sum.elim a₁ a₂) ∘ Sum.inr = star a₂ := by ext i; rfl
  rw [hstar_l, hstar_r, map_add, sepProbingPower_def, sepRadarProbingPower_def,
    sepCommProbingPower_def, Matrix.hermQuadForm_def, Matrix.hermQuadForm_def]

/-- Total ULA probing power identity connecting the `(Ntr + Ntc)`-antenna steering vector
`ulaSteeringVec (Ntr + Ntc) δ θm` to `sepProbingPower` via `finSumFinEquiv`. -/
theorem hermQuadForm_sepTransmitCov_ula {Ntr Ntc K : ℕ} (δ θm : ℝ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    Matrix.hermQuadForm ((sepTransmitCov Rx P).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        (ulaSteeringVec (Ntr + Ntc) δ θm) =
      sepProbingPower (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) Rx P := by
  rw [hermQuadForm_submatrix_equiv]
  have hvec : ulaSteeringVec (Ntr + Ntc) δ θm ∘ finSumFinEquiv =
      Sum.elim (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) :=
    funext (ulaSteeringVec_finSumFinEquiv Ntr Ntc δ θm)
  rw [hvec, hermQuadForm_sepTransmitCov_eq]

/-- Column-wise expansion of the communication probing power:
`a₂ᴴ P Pᴴ a₂ = ∑ k, ‖a₂ᴴ p_k‖²`. -/
theorem sepCommProbingPower_eq_sum_col {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) :
    sepCommProbingPower a₂ P = ∑ k : Fin K, ‖star a₂ ⬝ᵥ fun i ↦ P i k‖ ^ 2 := by
  rw [sepCommProbingPower_def, hermQuadForm_mul_conjTranspose_eq_sum_col]

/-- Communication probing power is always nonnegative. -/
theorem sepCommProbingPower_nonneg {Ntc K : ℕ} (a₂ : Fin Ntc → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) : 0 ≤ sepCommProbingPower a₂ P := by
  rw [sepCommProbingPower_eq_sum_col]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Radar probing power is nonnegative when `Rx` is positive semidefinite. -/
theorem sepRadarProbingPower_nonneg {Ntr : ℕ} (a₁ : Fin Ntr → ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) :
    0 ≤ sepRadarProbingPower a₁ Rx :=
  hRx.hermQuadForm_nonneg a₁

/-- Total probing power in the separated deployment is nonnegative when `Rx` is positive
semidefinite. -/
theorem sepProbingPower_nonneg {Ntr Ntc K : ℕ} (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) : 0 ≤ sepProbingPower a₁ a₂ Rx P :=
  add_nonneg (sepRadarProbingPower_nonneg a₁ hRx) (sepCommProbingPower_nonneg a₂ P)

/-- Real part of `tr(P Pᴴ)` equals the Frobenius norm squared `∑ i, ∑ k, ‖P i k‖²`. -/
theorem re_trace_mul_conjTranspose_eq_sum_normSq {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℂ) : ((P * Pᴴ).trace).re = ∑ i : m, ∑ k : n, ‖P i k‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]; rfl

/-- The real part of `tr(P Pᴴ)` is always nonnegative. -/
theorem re_trace_mul_conjTranspose_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℂ) : 0 ≤ ((P * Pᴴ).trace).re := by
  rw [re_trace_mul_conjTranspose_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Scaling a matrix `P` by a real scalar `(c : ℂ)` scales `((P * Pᴴ).trace).re` by `c²`. -/
theorem re_trace_mul_conjTranspose_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (P : Matrix m n ℂ) :
    ((((c : ℂ) • P) * ((c : ℂ) • P)ᴴ).trace).re = c ^ 2 * ((P * Pᴴ).trace).re := by
  simp only [re_trace_mul_conjTranspose_eq_sum_normSq, Matrix.smul_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Interference-plus-noise denominator for user `k` in the separated deployment:
`∑_{j ≠ k} |hₖᴴ pⱼ|² + fₖᴴ Rₓ fₖ + 1`. -/
noncomputable def sepInterfNoise {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2) +
    Matrix.hermQuadForm Rx (f k) + 1

/-- Definitional formula for `sepInterfNoise`. -/
theorem sepInterfNoise_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepInterfNoise h f P Rx k =
      (∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2) +
        Matrix.hermQuadForm Rx (f k) + 1 := by rw [sepInterfNoise]

/-- For positive semidefinite `Rx`, the separated interference-plus-noise term is at least `1`. -/
theorem one_le_sepInterfNoise {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    1 ≤ sepInterfNoise h f P Rx k := by
  rw [sepInterfNoise_def]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ Matrix.hermQuadForm Rx (f k) := hRx.hermQuadForm_nonneg (f k)
  linarith

/-- For positive semidefinite `Rx`, the separated interference-plus-noise term is strictly
positive. -/
theorem sepInterfNoise_pos {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 < sepInterfNoise h f P Rx k :=
  lt_of_lt_of_le zero_lt_one (one_le_sepInterfNoise h f P hRx k)

/-- Downlink SINR `γₖ^S(P, Rₓ)` at user `k` in the separated deployment. -/
noncomputable def sepSINR {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  ‖star (h k) ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 / sepInterfNoise h f P Rx k

/-- Definitional formula for `sepSINR`. -/
theorem sepSINR_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepSINR h f P Rx k =
      ‖star (h k) ⬝ᵥ (fun i ↦ P i k)‖ ^ 2 / sepInterfNoise h f P Rx k := by rw [sepSINR]

/-- For positive semidefinite `Rx`, `sepSINR` is nonnegative. -/
theorem sepSINR_nonneg {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 ≤ sepSINR h f P Rx k := by
  rw [sepSINR_def]; exact div_nonneg (sq_nonneg _) (sepInterfNoise_pos h f P hRx k).le

/-- Achievable rate `Rₖ^S(P, Rₓ) = \log₂(1 + γₖ^S(P, Rₓ))` at user `k` in the separated
deployment. -/
noncomputable def sepRate {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sepSINR h f P Rx k)

/-- Definitional formula for `sepRate`. -/
theorem sepRate_def {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) (k : Fin K) :
    sepRate h f P Rx k = Real.logb 2 (1 + sepSINR h f P Rx k) := by rw [sepRate]

/-- For positive semidefinite `Rx`, `sepRate` is nonnegative. -/
theorem sepRate_nonneg {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) (k : Fin K) :
    0 ≤ sepRate h f P Rx k := by
  rw [sepRate_def]; exact Real.logb_nonneg one_lt_two (by linarith [sepSINR_nonneg h f P hRx k])

/-- Weighted sum rate (WSR) `∑_{k ∈ K} μₖ Rₖ^S(P, Rₓ)` in the separated deployment. -/
noncomputable def sepWSR {Ntr Ntc K : ℕ} (μ : Fin K → ℝ) (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) : ℝ :=
  ∑ k : Fin K, μ k * sepRate h f P Rx k

/-- Definitional formula for `sepWSR`. -/
theorem sepWSR_def {Ntr Ntc K : ℕ} (μ : Fin K → ℝ) (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    sepWSR μ h f P Rx = ∑ k : Fin K, μ k * sepRate h f P Rx k := by rw [sepWSR]

/-- For positive semidefinite `Rx` and nonnegative weights `μ`, `sepWSR` is nonnegative. -/
theorem sepWSR_nonneg {Ntr Ntc K : ℕ} {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) : 0 ≤ sepWSR μ h f P Rx := by
  rw [sepWSR_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (sepRate_nonneg h f P hRx k)

/-- Objective function of the separated deployment transmission design problem:
`ρ ⋅ sepWSR + sepProbingPower`. -/
noncomputable def sepObjective {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) : ℝ :=
  ρ * sepWSR μ h f P Rx + sepProbingPower a₁ a₂ Rx P

/-- Definitional formula for `sepObjective`. -/
theorem sepObjective_def {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    sepObjective ρ μ h f a₁ a₂ P Rx =
      ρ * sepWSR μ h f P Rx + sepProbingPower a₁ a₂ Rx P := by rw [sepObjective]

/-- Feasibility predicate for the separated deployment optimization problem: uniform radar
per-antenna power `(Pr / Ntr)`, total communication power `tr(P Pᴴ) ≤ Pc`, and positive
semidefiniteness `Rx ⪰ 0`. -/
def IsSepFeasible (Ntr Ntc K : ℕ) (Pr Pc : ℝ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) : Prop :=
  (∀ i : Fin Ntr, Rx i i = ((Pr / (Ntr : ℝ) : ℝ) : ℂ)) ∧
    ((P * Pᴴ).trace).re ≤ Pc ∧ Rx.PosSemidef

/-- Definitional formula for `IsSepFeasible`. -/
theorem isSepFeasible_def (Ntr Ntc K : ℕ) (Pr Pc : ℝ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ) :
    IsSepFeasible Ntr Ntc K Pr Pc P Rx =
      ((∀ i : Fin Ntr, Rx i i = ((Pr / (Ntr : ℝ) : ℝ) : ℂ)) ∧
        ((P * Pᴴ).trace).re ≤ Pc ∧ Rx.PosSemidef) := by rw [IsSepFeasible]

/-- Unfolding equivalence for `IsSepFeasible`. -/
@[simp, grind =]
theorem isSepFeasible_iff {Ntr Ntc K : ℕ} {Pr Pc : ℝ} {P : Matrix (Fin Ntc) (Fin K) ℂ}
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} :
    IsSepFeasible Ntr Ntc K Pr Pc P Rx ↔
      (∀ i : Fin Ntr, Rx i i = ((Pr / (Ntr : ℝ) : ℝ) : ℂ)) ∧
        ((P * Pᴴ).trace).re ≤ Pc ∧ Rx.PosSemidef := by
  rw [isSepFeasible_def]

/-- For `0 ≤ Pr` and `0 ≤ Pc`, the zero communication precoder `0` and uniform diagonal radar
covariance `((Pr / Ntr : ℝ) : ℂ) • 1` form a feasible point for the separated problem. -/
theorem isSepFeasible_zero_smul_one {Ntr Ntc K : ℕ} {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) :
    IsSepFeasible Ntr Ntc K Pr Pc (0 : Matrix (Fin Ntc) (Fin K) ℂ)
      (((Pr / (Ntr : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin Ntr) (Fin Ntr) ℂ)) := by
  refine ⟨fun i ↦ by simp, by simpa using hPc, ?_⟩
  exact Matrix.PosSemidef.one.smul (a := ((Pr / (Ntr : ℝ) : ℝ) : ℂ))
    (RCLike.ofReal_nonneg.mpr (div_nonneg hPr (Nat.cast_nonneg Ntr)))

/-- The feasible set of the separated deployment optimization problem is compact in
`Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ`. -/
theorem isCompact_sepFeasible (Ntr Ntc K : ℕ) (Pr Pc : ℝ) :
    IsCompact
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} := by
  let Rp : ℝ := Real.sqrt (max Pc 0)
  let Rr : ℝ := |Pr / (Ntr : ℝ)|
  have hbox : IsCompact
      ((Metric.closedBall (0 : ℂ) Rp).matrix ×ˢ (Metric.closedBall (0 : ℂ) Rr).matrix :
        Set (Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ)) :=
    (isCompact_closedBall (0 : ℂ) Rp).matrix.prod (isCompact_closedBall (0 : ℂ) Rr).matrix
  have hsub :
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} ⊆
        (Metric.closedBall (0 : ℂ) Rp).matrix ×ˢ (Metric.closedBall (0 : ℂ) Rr).matrix := by
    rintro ⟨P, Rx⟩ ⟨hdiag, htr, hpsd⟩
    refine ⟨fun i k ↦ ?_, fun a b ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsum : ∑ i' : Fin Ntc, ∑ k' : Fin K, ‖P i' k'‖ ^ 2 ≤ max Pc 0 := by
        rw [← re_trace_mul_conjTranspose_eq_sum_normSq]
        exact htr.trans (le_max_left Pc 0)
      have hsingle : ‖P i k‖ ^ 2 ≤ ∑ i' : Fin Ntc, ∑ k' : Fin K, ‖P i' k'‖ ^ 2 :=
        (Finset.single_le_sum (f := fun k' ↦ ‖P i k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun i' ↦ ∑ k' : Fin K, ‖P i' k'‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      exact Real.le_sqrt_of_sq_le (hsingle.trans hsum)
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine hpsd.norm_le_of_norm_apply_self_le (fun i ↦ ?_) a b
      rw [hdiag i, Complex.norm_real, Real.norm_eq_abs]
  have hclosed : IsClosed
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} := by
    have hset :
        {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
          IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} =
          (⋂ i : Fin Ntr,
            {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
              x.2 i i = ((Pr / (Ntr : ℝ) : ℝ) : ℂ)}) ∩
            {x | ((x.1 * x.1ᴴ).trace).re ≤ Pc} ∩
            (Prod.snd ⁻¹' {A : Matrix (Fin Ntr) (Fin Ntr) ℂ | A.PosSemidef}) := by
      ext x
      simp [isSepFeasible_iff, and_assoc]
    rw [hset]
    refine ((isClosed_iInter fun i ↦ isClosed_eq
      ((continuous_snd.matrix_elem i i)) continuous_const).inter ?_).inter
      (isClosed_setOfPred_posSemidef.preimage continuous_snd)
    have htr_cont : Continuous
        (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
          ((x.1 * x.1ᴴ).trace).re) :=
      Complex.continuous_re.comp
        ((continuous_fst.matrix_mul continuous_fst.matrix_conjTranspose).matrix_trace)
    exact isClosed_le htr_cont continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-- On the set of pairs `(P, Rx)` with `Rx.PosSemidef`, the separated objective function
`sepObjective` is continuous. -/
theorem continuousOn_sepObjective_of_posSemidef {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) :
    ContinuousOn
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepObjective ρ μ h f a₁ a₂ x.1 x.2)
      {x | x.2.PosSemidef} := by
  have hrate : ∀ k : Fin K, ContinuousOn
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepRate h f x.1 x.2 k)
      {x | x.2.PosSemidef} := by
    intro k
    have hnum : Continuous
        (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
          ‖star (h k) ⬝ᵥ (fun i ↦ x.1 i k)‖ ^ 2) :=
      (continuous_colNormSq (h k) k).comp continuous_fst
    have hden : Continuous
        (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
          sepInterfNoise h f x.1 x.2 k) := by
      simp_rw [sepInterfNoise_def]
      refine ((continuous_finsetSum _ fun j _ ↦
        (continuous_colNormSq (h k) j).comp continuous_fst).add
        ((continuous_hermQuadForm (f k)).comp continuous_snd)).add continuous_const
    have hsinr : ContinuousOn
        (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
          sepSINR h f x.1 x.2 k)
        {x | x.2.PosSemidef} := by
      simp_rw [sepSINR_def]
      exact hnum.continuousOn.div hden.continuousOn fun x hx ↦
        (sepInterfNoise_pos h f x.1 hx k).ne'
    simp_rw [sepRate_def]
    refine (continuousOn_const.add hsinr).logb fun x hx ↦ ?_
    change 1 + sepSINR h f x.1 x.2 k ≠ 0
    linarith [sepSINR_nonneg h f x.1 hx k]
  have hwsr : ContinuousOn
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepWSR μ h f x.1 x.2)
      {x | x.2.PosSemidef} := by
    simp_rw [sepWSR_def]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.mul (hrate k)
  have hpow : Continuous
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepProbingPower a₁ a₂ x.2 x.1) := by
    simp_rw [sepProbingPower_def, sepRadarProbingPower_def, sepCommProbingPower_def]
    exact ((continuous_hermQuadForm a₁).comp continuous_snd).add
      ((continuous_hermQuadForm a₂).comp
        (continuous_fst.matrix_mul continuous_fst.matrix_conjTranspose))
  simp_rw [sepObjective_def]
  exact (continuousOn_const.mul hwsr).add hpow.continuousOn

/-- Global attainment for the separated deployment optimization problem whenever `0 ≤ Pr` and
`0 ≤ Pc`. -/
theorem exists_isMaxOn_sepObjective {Ntr Ntc K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (a₁ : Fin Ntr → ℂ) (a₂ : Fin Ntc → ℂ) {Pr Pc : ℝ} (hPr : 0 ≤ Pr) (hPc : 0 ≤ Pc) :
    ∃ x ∈ {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2},
      IsMaxOn (fun x ↦ sepObjective ρ μ h f a₁ a₂ x.1 x.2)
        {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} x := by
  have hne :
      {x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ |
        IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2}.Nonempty :=
    ⟨(0, ((Pr / (Ntr : ℝ) : ℝ) : ℂ) • 1), isSepFeasible_zero_smul_one hPr hPc⟩
  have hcont : ContinuousOn
      (fun x : Matrix (Fin Ntc) (Fin K) ℂ × Matrix (Fin Ntr) (Fin Ntr) ℂ ↦
        sepObjective ρ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} :=
    (continuousOn_sepObjective_of_posSemidef ρ μ h f a₁ a₂).mono fun _ hx ↦ hx.2.2
  exact (isCompact_sepFeasible Ntr Ntc K Pr Pc).exists_isMaxOn hne hcont

private lemma sepSINR_smul {Ntr Ntc K : ℕ} (h : Fin K → Fin Ntc → ℂ)
    (f : Fin K → Fin Ntr → ℂ) (P : Matrix (Fin Ntc) (Fin K) ℂ)
    {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ} (hRx : Rx.PosSemidef) {c : ℝ} (hc : 1 ≤ c) (k : Fin K) :
    sepSINR h f P Rx k ≤ sepSINR h f ((c : ℂ) • P) Rx k ∧
      (1 < c → star (h k) ⬝ᵥ (fun i ↦ P i k) ≠ 0 →
        sepSINR h f P Rx k < sepSINR h f ((c : ℂ) • P) Rx k) := by
  set S : ℝ := ‖star (h k) ⬝ᵥ (fun i ↦ P i k)‖ ^ 2
  set I : ℝ := ∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2
  set N₀ : ℝ := Matrix.hermQuadForm Rx (f k) + 1
  have hS : 0 ≤ S := sq_nonneg _
  have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN₀ : 1 ≤ N₀ := by have := hRx.hermQuadForm_nonneg (f k); linarith
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hcol : ∀ j : Fin K, ‖star (h k) ⬝ᵥ (fun i ↦ ((c : ℂ) • P) i j)‖ ^ 2 =
      c ^ 2 * ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2 := by
    intro j
    have hdot : star (h k) ⬝ᵥ (fun i ↦ ((c : ℂ) • P) i j) =
        (c : ℂ) * (star (h k) ⬝ᵥ (fun i ↦ P i j)) := by
      simp [dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hdot, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsinr_orig : sepSINR h f P Rx k = S / (I + N₀) := by
    rw [sepSINR_def, sepInterfNoise_def, add_assoc]
  have hsinr_scaled : sepSINR h f ((c : ℂ) • P) Rx k = (c ^ 2 * S) / (c ^ 2 * I + N₀) := by
    rw [sepSINR_def, sepInterfNoise_def, hcol k, add_assoc]
    have hsum : ∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ ((c : ℂ) • P) i j)‖ ^ 2 =
        c ^ 2 * I := by
      calc ∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ (fun i ↦ ((c : ℂ) • P) i j)‖ ^ 2
          = ∑ j ∈ Finset.univ.erase k, c ^ 2 * ‖star (h k) ⬝ᵥ (fun i ↦ P i j)‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = c ^ 2 * I := by rw [← Finset.mul_sum]
    rw [hsum]
  have hden1 : 0 < I + N₀ := by linarith
  have hden2 : 0 < c ^ 2 * I + N₀ := by nlinarith
  have hdiff : (c ^ 2 * S) / (c ^ 2 * I + N₀) - S / (I + N₀) =
      S * N₀ * (c ^ 2 - 1) / ((c ^ 2 * I + N₀) * (I + N₀)) := by field_simp; ring
  rw [hsinr_orig, hsinr_scaled]
  refine ⟨?_, fun hc_gt hsig ↦ ?_⟩
  · rw [← sub_nonneg, hdiff]
    exact div_nonneg (mul_nonneg (mul_nonneg hS (by linarith)) (by linarith))
      (mul_pos hden2 hden1).le
  · rw [← sub_pos, hdiff]
    have hSpos : 0 < S := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hsig)
    have hc2_gt : 1 < c ^ 2 := by nlinarith
    exact div_pos (mul_pos (mul_pos hSpos (by linarith)) (by linarith)) (mul_pos hden2 hden1)

private lemma sep_rankOne_contradiction {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    {h : Fin K → Fin Ntc → ℂ} {f : Fin K → Fin Ntr → ℂ} {a₁ : Fin Ntr → ℂ} {a₂ : Fin Ntc → ℂ}
    {Pr Pc : ℝ} {Popt : Matrix (Fin Ntc) (Fin K) ℂ} {Rxopt : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hK : 0 < K) (hPc : 0 < Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (ha₂ : a₂ ≠ 0)
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc Popt Rxopt)
    (hmax : IsMaxOn (fun x ↦ sepObjective ρ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (Popt, Rxopt))
    (hzero : ρ * sepWSR μ h f Popt Rxopt + sepCommProbingPower a₂ Popt = 0) : False := by
  classical
  have ha₂_sum_pos : 0 < ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    intro heq
    apply ha₂
    ext i
    have hi : ‖a₂ i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp heq.symm i (Finset.mem_univ i)
    simpa using sq_eq_zero_iff.mp hi
  let k₀ : Fin K := ⟨0, hK⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (Pc / ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨P', hP'_def⟩ : ∃ P' : Matrix (Fin Ntc) (Fin K) ℂ,
      P' = Matrix.of fun i k ↦ if k = k₀ then (s : ℂ) * a₂ i else 0 := ⟨_, rfl⟩
  have hs_sq : s ^ 2 = Pc / ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 :=
    hs_def ▸ Real.sq_sqrt (div_nonneg hPc.le ha₂_sum_pos.le)
  have hP'_tr : ((P' * P'ᴴ).trace).re = Pc := by
    rw [re_trace_mul_conjTranspose_eq_sum_normSq]
    have hrow : ∀ i : Fin Ntc, ∑ k : Fin K, ‖P' i k‖ ^ 2 = s ^ 2 * ‖a₂ i‖ ^ 2 := by
      intro i; rw [Finset.sum_eq_single k₀]
      · simp [hP'_def, mul_pow, sq_abs]
      · intro k _ hk; simp [hP'_def, hk]
      · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
    calc ∑ i : Fin Ntc, ∑ k : Fin K, ‖P' i k‖ ^ 2
        = ∑ i : Fin Ntc, s ^ 2 * ‖a₂ i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = s ^ 2 * ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = Pc := by rw [hs_sq]; field_simp [ha₂_sum_pos.ne']
  have hP'_feas : IsSepFeasible Ntr Ntc K Pr Pc P' Rxopt := ⟨hfeas.1, hP'_tr.le, hfeas.2.2⟩
  have hP'_pow : sepCommProbingPower a₂ P' = Pc * ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 := by
    rw [sepCommProbingPower_eq_sum_col, Finset.sum_eq_single k₀]
    · have hdot : star a₂ ⬝ᵥ (fun i ↦ P' i k₀) = ((s * ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [hP'_def, Matrix.of_apply, ite_true, dotProduct]
        calc ∑ i : Fin Ntc, star (a₂ i) * ((s : ℂ) * a₂ i)
            = ∑ i : Fin Ntc, (s : ℂ) * (a₂ i * star (a₂ i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (s : ℂ) * ∑ i : Fin Ntc, (a₂ i * star (a₂ i)) := by rw [← Finset.mul_sum]
          _ = (s : ℂ) * ∑ i : Fin Ntc, ((‖a₂ i‖ ^ 2 : ℝ) : ℂ) := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]; rfl
          _ = ((s * ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hs_sq]
      field_simp [ha₂_sum_pos.ne']
    · intro k _ hk; have hcol0 : (fun i ↦ P' i k) = 0 := by ext i; simp [hP'_def, hk]
      simp [hcol0]
    · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
  have hwsr_nonneg : 0 ≤ ρ * sepWSR μ h f P' Rxopt :=
    mul_nonneg hρ (sepWSR_nonneg hμ h f P' hfeas.2.2)
  have hobj_lt : sepObjective ρ μ h f a₁ a₂ Popt Rxopt < sepObjective ρ μ h f a₁ a₂ P' Rxopt := by
    rw [sepObjective_def, sepProbingPower_def, sepObjective_def, sepProbingPower_def]
    have hpos : 0 < Pc * ∑ i : Fin Ntc, ‖a₂ i‖ ^ 2 := mul_pos hPc ha₂_sum_pos
    linarith
  exact hobj_lt.not_ge (@hmax (P', Rxopt) hP'_feas)

/-- Power-constraint saturation for the separated deployment optimization problem: when `0 < K`,
`0 < Pc`, `0 ≤ ρ`, `∀ k, 0 ≤ μ k`, and `a₂ ≠ 0`, any global maximizer `(Popt, Rxopt)` of
`sepObjective` on `IsSepFeasible` saturates the communication power budget
`((Popt * Poptᴴ).trace).re = Pc`. -/
theorem re_trace_eq_of_isMaxOn_sepObjective {Ntr Ntc K : ℕ} {ρ : ℝ} {μ : Fin K → ℝ}
    {h : Fin K → Fin Ntc → ℂ} {f : Fin K → Fin Ntr → ℂ} {a₁ : Fin Ntr → ℂ} {a₂ : Fin Ntc → ℂ}
    {Pr Pc : ℝ} {Popt : Matrix (Fin Ntc) (Fin K) ℂ} {Rxopt : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hK : 0 < K) (hPc : 0 < Pc) (hρ : 0 ≤ ρ) (hμ : ∀ k, 0 ≤ μ k) (ha₂ : a₂ ≠ 0)
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc Popt Rxopt)
    (hmax : IsMaxOn (fun x ↦ sepObjective ρ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (Popt, Rxopt)) :
    ((Popt * Poptᴴ).trace).re = Pc := by
  classical
  set tr : ℝ := ((Popt * Poptᴴ).trace).re
  rcases eq_or_lt_of_le hfeas.2.1 with h_eq | h_lt
  · exact h_eq
  exfalso
  have htr_nonneg : 0 ≤ tr := re_trace_mul_conjTranspose_nonneg Popt
  rcases htr_nonneg.eq_or_lt with htr0 | htr_pos
  · have hPmat0 : Popt = 0 := by
      ext i k
      have hsum0 : ∑ i' : Fin Ntc, ∑ k' : Fin K, ‖Popt i' k'‖ ^ 2 = 0 := by
        rw [← re_trace_mul_conjTranspose_eq_sum_normSq]; exact htr0.symm
      have hi0 : ∑ k' : Fin K, ‖Popt i k'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
          hsum0 i (Finset.mem_univ i)
      have hik0 : ‖Popt i k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi0 k (Finset.mem_univ k)
      simpa using sq_eq_zero_iff.mp hik0
    have hcol0 : ∀ j : Fin K, (fun i : Fin Ntc ↦ (0 : Matrix (Fin Ntc) (Fin K) ℂ) i j) = 0 :=
      fun _ ↦ rfl
    refine sep_rankOne_contradiction hK hPc hρ hμ ha₂ hfeas hmax ?_
    have hwsr0 : sepWSR μ h f Popt Rxopt = 0 := by
      rw [hPmat0, sepWSR_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [sepRate_def, sepSINR_def, hcol0 k, dotProduct_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
        Real.logb_one, mul_zero]
    have hpow0 : sepCommProbingPower a₂ Popt = 0 := by
      rw [hPmat0, sepCommProbingPower_eq_sum_col]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hcol0 k, dotProduct_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hwsr0, hpow0, mul_zero, add_zero]
  · obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = Real.sqrt (Pc / tr) := ⟨_, rfl⟩
    have hc_gt : 1 < c := by
      have hc1 : 1 < Pc / tr := (one_lt_div htr_pos).mpr h_lt
      rw [hc_def]; exact Real.lt_sqrt_of_sq_lt (by simpa using hc1)
    obtain ⟨P', hP'_def⟩ : ∃ P' : Matrix (Fin Ntc) (Fin K) ℂ, P' = (c : ℂ) • Popt := ⟨_, rfl⟩
    have hc_sq : c ^ 2 = Pc / tr := hc_def ▸ Real.sq_sqrt (div_nonneg hPc.le htr_pos.le)
    have hP'_tr : ((P' * P'ᴴ).trace).re = Pc := by
      rw [hP'_def, re_trace_mul_conjTranspose_smul, hc_sq]
      change Pc / tr * tr = Pc; field_simp [htr_pos.ne']
    have hP'_feas : IsSepFeasible Ntr Ntc K Pr Pc P' Rxopt := ⟨hfeas.1, hP'_tr.le, hfeas.2.2⟩
    have hmax' : sepObjective ρ μ h f a₁ a₂ P' Rxopt ≤ sepObjective ρ μ h f a₁ a₂ Popt Rxopt :=
      @hmax (P', Rxopt) hP'_feas
    have hrate_le : ∀ k : Fin K, sepRate h f Popt Rxopt k ≤ sepRate h f P' Rxopt k := by
      intro k; rw [sepRate_def, sepRate_def, hP'_def]
      refine Real.logb_le_logb_of_le one_lt_two
        (by linarith [sepSINR_nonneg h f Popt hfeas.2.2 k]) ?_
      linarith [(sepSINR_smul h f Popt hfeas.2.2 hc_gt.le k).1]
    have hwsr_le : ρ * sepWSR μ h f Popt Rxopt ≤ ρ * sepWSR μ h f P' Rxopt := by
      refine mul_le_mul_of_nonneg_left ?_ hρ; rw [sepWSR_def, sepWSR_def]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrate_le k) (hμ k)
    have hpow_scaled : sepCommProbingPower a₂ P' = c ^ 2 * sepCommProbingPower a₂ Popt := by
      rw [sepCommProbingPower_eq_sum_col, sepCommProbingPower_eq_sum_col]
      calc ∑ k : Fin K, ‖star a₂ ⬝ᵥ (fun i ↦ P' i k)‖ ^ 2
          = ∑ k : Fin K, c ^ 2 * ‖star a₂ ⬝ᵥ (fun i ↦ Popt i k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hdot :
                star a₂ ⬝ᵥ (fun i ↦ P' i k) = (c : ℂ) * (star a₂ ⬝ᵥ (fun i ↦ Popt i k)) := by
              simp [hP'_def, dotProduct, Finset.mul_sum, mul_left_comm]
            rw [hdot, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        _ = c ^ 2 * ∑ k : Fin K, ‖star a₂ ⬝ᵥ (fun i ↦ Popt i k)‖ ^ 2 := by rw [← Finset.mul_sum]
    have hpow_zero : sepCommProbingPower a₂ Popt = 0 := by
      have hpow_le : sepCommProbingPower a₂ P' ≤ sepCommProbingPower a₂ Popt := by
        rw [sepObjective_def, sepObjective_def, sepProbingPower_def, sepProbingPower_def] at hmax'
        linarith
      rw [hpow_scaled] at hpow_le
      have hpow_nn := sepCommProbingPower_nonneg a₂ Popt
      have hc2_gt : 1 < c ^ 2 := by nlinarith
      nlinarith
    have hwsr_term_zero : ∀ k : Fin K, ρ * (μ k * sepRate h f Popt Rxopt k) = 0 := by
      intro k
      by_cases hrm : ρ * μ k = 0
      · calc ρ * (μ k * sepRate h f Popt Rxopt k) = (ρ * μ k) * sepRate h f Popt Rxopt k := by ring
          _ = 0 := by rw [hrm, zero_mul]
      · have hrm_pos : 0 < ρ * μ k := lt_of_le_of_ne (mul_nonneg hρ (hμ k)) (Ne.symm hrm)
        by_cases hsig : star (h k) ⬝ᵥ (fun i ↦ Popt i k) = 0
        · have hr0 : sepRate h f Popt Rxopt k = 0 := by simp [sepRate_def, sepSINR_def, hsig]
          simp [hr0]
        · exfalso
          have hsinr_lt := (sepSINR_smul h f Popt hfeas.2.2 hc_gt.le k).2 hc_gt hsig
          have hrate_lt : sepRate h f Popt Rxopt k < sepRate h f P' Rxopt k := by
            rw [sepRate_def, sepRate_def, hP'_def]
            exact Real.logb_lt_logb one_lt_two
              (by linarith [sepSINR_nonneg h f Popt hfeas.2.2 k]) (by linarith)
          have hterm_lt : μ k * sepRate h f Popt Rxopt k < μ k * sepRate h f P' Rxopt k := by
            have hμ_pos : 0 < μ k := by
              by_contra hle; have hμ0 : μ k = 0 := le_antisymm (not_lt.mp hle) (hμ k)
              simp [hμ0] at hrm_pos
            exact mul_lt_mul_of_pos_left hrate_lt hμ_pos
          have hwsr_lt : sepWSR μ h f Popt Rxopt < sepWSR μ h f P' Rxopt := by
            rw [sepWSR_def, sepWSR_def]
            exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hrate_le j) (hμ j))
              ⟨k, Finset.mem_univ k, hterm_lt⟩
          have hρ_pos : 0 < ρ := by
            by_contra hle; have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ
            simp [hρ0] at hrm_pos
          have hobj_lt :
              sepObjective ρ μ h f a₁ a₂ Popt Rxopt < sepObjective ρ μ h f a₁ a₂ P' Rxopt := by
            rw [sepObjective_def, sepProbingPower_def, sepObjective_def, sepProbingPower_def]
            have hp_eq : sepCommProbingPower a₂ P' = sepCommProbingPower a₂ Popt := by
              rw [hpow_scaled, hpow_zero, mul_zero]
            nlinarith
          exact hobj_lt.not_ge hmax'
    refine sep_rankOne_contradiction hK hPc hρ hμ ha₂ hfeas hmax ?_
    have hwsr0 : ρ * sepWSR μ h f Popt Rxopt = 0 := by
      rw [sepWSR_def, Finset.mul_sum]; exact Finset.sum_eq_zero fun k _ ↦ hwsr_term_zero k
    linarith

end Separated

/-! ### Shared deployment (Section II.B and Problem (10)) -/

section Shared

/-- Interference-plus-noise denominator for user `k` in the shared deployment:
`∑_{j ≠ k} |ȟₖᴴ p̌ⱼ|² + 1`. -/
noncomputable def sharedInterfNoise {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2) + 1

/-- Definitional formula for `sharedInterfNoise`. -/
theorem sharedInterfNoise_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedInterfNoise hcheck Pcheck k =
      (∑ j ∈ Finset.univ.erase k, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2) + 1 := by
  rw [sharedInterfNoise]

/-- The shared interference-plus-noise term is always at least `1`. -/
theorem one_le_sharedInterfNoise {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    1 ≤ sharedInterfNoise hcheck Pcheck k := by
  rw [sharedInterfNoise_def]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- The shared interference-plus-noise term is strictly positive. -/
theorem sharedInterfNoise_pos {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    0 < sharedInterfNoise hcheck Pcheck k :=
  lt_of_lt_of_le zero_lt_one (one_le_sharedInterfNoise hcheck Pcheck k)

/-- Downlink SINR `γₖ^J(P̌)` at user `k` in the shared deployment. -/
noncomputable def sharedSINR {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)‖ ^ 2 / sharedInterfNoise hcheck Pcheck k

/-- Definitional formula for `sharedSINR`. -/
theorem sharedSINR_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedSINR hcheck Pcheck k =
      ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pcheck i k)‖ ^ 2 / sharedInterfNoise hcheck Pcheck k := by
  rw [sharedSINR]

/-- `sharedSINR` is always nonnegative. -/
theorem sharedSINR_nonneg {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : 0 ≤ sharedSINR hcheck Pcheck k := by
  rw [sharedSINR_def]; exact div_nonneg (sq_nonneg _) (sharedInterfNoise_pos hcheck Pcheck k).le

/-- Achievable rate `Rₖ^J(P̌) = \log₂(1 + γₖ^J(P̌))` at user `k` in the shared deployment. -/
noncomputable def sharedRate {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sharedSINR hcheck Pcheck k)

/-- Definitional formula for `sharedRate`. -/
theorem sharedRate_def {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) :
    sharedRate hcheck Pcheck k = Real.logb 2 (1 + sharedSINR hcheck Pcheck k) := by rw [sharedRate]

/-- `sharedRate` is always nonnegative. -/
theorem sharedRate_nonneg {Nt K : ℕ} (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) (k : Fin K) : 0 ≤ sharedRate hcheck Pcheck k := by
  rw [sharedRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [sharedSINR_nonneg hcheck Pcheck k])

/-- Weighted sum rate `∑_{k ∈ K} μₖ Rₖ^J(P̌)` in the shared deployment. -/
noncomputable def sharedWSR {Nt K : ℕ} (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  ∑ k : Fin K, μ k * sharedRate hcheck Pcheck k

/-- Definitional formula for `sharedWSR`. -/
theorem sharedWSR_def {Nt K : ℕ} (μ : Fin K → ℝ) (hcheck : Fin K → Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    sharedWSR μ hcheck Pcheck = ∑ k : Fin K, μ k * sharedRate hcheck Pcheck k := by rw [sharedWSR]

/-- For nonnegative weights `μ`, `sharedWSR` is nonnegative. -/
theorem sharedWSR_nonneg {Nt K : ℕ} {μ : Fin K → ℝ} (hμ : ∀ k, 0 ≤ μ k)
    (hcheck : Fin K → Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    0 ≤ sharedWSR μ hcheck Pcheck := by
  rw [sharedWSR_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (sharedRate_nonneg hcheck Pcheck k)

/-- Target probing power `aᴴ P̌ P̌ᴴ a` in the shared deployment. -/
noncomputable def sharedProbingPower {Nt K : ℕ} (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  Matrix.hermQuadForm (Pcheck * Pcheckᴴ) a

/-- Definitional formula for `sharedProbingPower`. -/
theorem sharedProbingPower_def {Nt K : ℕ} (a : Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    sharedProbingPower a Pcheck = Matrix.hermQuadForm (Pcheck * Pcheckᴴ) a := by
  rw [sharedProbingPower]

/-- Column-wise expansion of shared probing power: `aᴴ P̌ P̌ᴴ a = ∑ k, ‖aᴴ p̌ₖ‖²`. -/
theorem sharedProbingPower_eq_sum_col {Nt K : ℕ} (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    sharedProbingPower a Pcheck = ∑ k : Fin K, ‖star a ⬝ᵥ fun i ↦ Pcheck i k‖ ^ 2 := by
  rw [sharedProbingPower_def, hermQuadForm_mul_conjTranspose_eq_sum_col]

/-- Shared probing power is always nonnegative. -/
theorem sharedProbingPower_nonneg {Nt K : ℕ} (a : Fin Nt → ℂ)
    (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : 0 ≤ sharedProbingPower a Pcheck := by
  rw [sharedProbingPower_eq_sum_col]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Objective function of the shared deployment transmission design problem:
`ρ ⋅ sharedWSR + sharedProbingPower`. -/
noncomputable def sharedObjective {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  ρ * sharedWSR μ hcheck Pcheck + sharedProbingPower a Pcheck

/-- Definitional formula for `sharedObjective`. -/
theorem sharedObjective_def {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    sharedObjective ρ μ hcheck a Pcheck =
      ρ * sharedWSR μ hcheck Pcheck + sharedProbingPower a Pcheck := by rw [sharedObjective]

/-- Uniform per-antenna power feasibility predicate for the shared deployment optimization
problem: `diag(P̌ P̌ᴴ) = (Pt / Nt) 1`. -/
def IsSharedFeasible (Nt K : ℕ) (Pt : ℝ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) : Prop :=
  ∀ i : Fin Nt, (Pcheck * Pcheckᴴ) i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)

/-- Definitional formula for `IsSharedFeasible`. -/
theorem isSharedFeasible_def (Nt K : ℕ) (Pt : ℝ) (Pcheck : Matrix (Fin Nt) (Fin K) ℂ) :
    IsSharedFeasible Nt K Pt Pcheck =
      (∀ i : Fin Nt, (Pcheck * Pcheckᴴ) i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)) := by
  rw [IsSharedFeasible]

/-- Unfolding equivalence for `IsSharedFeasible`. -/
@[simp, grind =]
theorem isSharedFeasible_iff {Nt K : ℕ} {Pt : ℝ} {Pcheck : Matrix (Fin Nt) (Fin K) ℂ} :
    IsSharedFeasible Nt K Pt Pcheck ↔
      ∀ i : Fin Nt, (Pcheck * Pcheckᴴ) i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ) := by
  rw [isSharedFeasible_def]

/-- Row-wise characterization of shared deployment feasibility: each antenna `i` satisfies
`∑ k, ‖P̌_{i,k}‖² = Pt / Nt`. -/
theorem isSharedFeasible_iff_rowSum {Nt K : ℕ} {Pt : ℝ} {Pcheck : Matrix (Fin Nt) (Fin K) ℂ} :
    IsSharedFeasible Nt K Pt Pcheck ↔
      ∀ i : Fin Nt, ∑ k : Fin K, ‖Pcheck i k‖ ^ 2 = Pt / (Nt : ℝ) := by
  rw [isSharedFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  have hdiag : (Pcheck * Pcheckᴴ) i i = ((∑ k : Fin K, ‖Pcheck i k‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (Pcheck * Pcheckᴴ) i i
          = ∑ k : Fin K, Pcheck i k * star (Pcheck i k) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ k : Fin K, ((‖Pcheck i k‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
            rfl
      _ = ((∑ k : Fin K, ‖Pcheck i k‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
  rw [hdiag, Complex.ofReal_inj]

/-- For `0 < Nt`, the per-antenna power constraint `IsSharedFeasible` implies exact saturation of
the total transmit power budget `((P̌ P̌ᴴ).trace).re = Pt`. -/
theorem re_trace_eq_of_isSharedFeasible {Nt K : ℕ} {Pt : ℝ} {Pcheck : Matrix (Fin Nt) (Fin K) ℂ}
    (hNt : 0 < Nt) (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    ((Pcheck * Pcheckᴴ).trace).re = Pt := by
  rw [re_trace_mul_conjTranspose_eq_sum_normSq]
  have hrow := isSharedFeasible_iff_rowSum.mp hfeas
  calc
    ∑ i : Fin Nt, ∑ k : Fin K, ‖Pcheck i k‖ ^ 2
        = ∑ _i : Fin Nt, (Pt / (Nt : ℝ)) := Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = (Nt : ℝ) * (Pt / (Nt : ℝ)) := by simp
    _ = Pt := mul_div_cancel₀ Pt (Nat.cast_ne_zero.mpr hNt.ne')

/-- For `0 ≤ Pt`, any shared-feasible precoder satisfies `((P̌ P̌ᴴ).trace).re ≤ Pt` (even for
`Nt = 0`). -/
theorem re_trace_le_of_isSharedFeasible {Nt K : ℕ} {Pt : ℝ} {Pcheck : Matrix (Fin Nt) (Fin K) ℂ}
    (hPt : 0 ≤ Pt) (hfeas : IsSharedFeasible Nt K Pt Pcheck) :
    ((Pcheck * Pcheckᴴ).trace).re ≤ Pt := by
  rcases Nat.eq_zero_or_pos Nt with rfl | hNt
  · simp only [mul_empty, trace_eq_zero_of_isEmpty, Complex.zero_re]
    exact hPt
  · exact (re_trace_eq_of_isSharedFeasible hNt hfeas).le

/-- Whenever `0 < K` and `0 ≤ Pt`, the shared-deployment feasible set is nonempty. -/
theorem exists_isSharedFeasible {Nt K : ℕ} {Pt : ℝ} (hK : 0 < K) (hPt : 0 ≤ Pt) :
    ∃ Pcheck : Matrix (Fin Nt) (Fin K) ℂ, IsSharedFeasible Nt K Pt Pcheck := by
  let k₀ : Fin K := ⟨0, hK⟩
  let Pcheck : Matrix (Fin Nt) (Fin K) ℂ :=
    Matrix.of fun _ k ↦ if k = k₀ then ((Real.sqrt (Pt / (Nt : ℝ)) : ℝ) : ℂ) else 0
  refine ⟨Pcheck, isSharedFeasible_iff_rowSum.mpr fun i ↦ ?_⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [Pcheck, Matrix.of_apply, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg hPt (Nat.cast_nonneg Nt))]
  · intro k _ hk
    simp [Pcheck, hk]
  · intro hk0
    exact absurd (Finset.mem_univ k₀) hk0

/-- The feasible set of the shared deployment optimization problem is compact in
`Matrix (Fin Nt) (Fin K) ℂ`. -/
theorem isCompact_sharedFeasible (Nt K : ℕ) (Pt : ℝ) :
    IsCompact {Pcheck : Matrix (Fin Nt) (Fin K) ℂ | IsSharedFeasible Nt K Pt Pcheck} := by
  let R : ℝ := Real.sqrt (max (Pt / (Nt : ℝ)) 0)
  have hbox : IsCompact ((Metric.closedBall (0 : ℂ) R).matrix : Set (Matrix (Fin Nt) (Fin K) ℂ)) :=
    (isCompact_closedBall (0 : ℂ) R).matrix
  have hsub :
      {Pcheck : Matrix (Fin Nt) (Fin K) ℂ | IsSharedFeasible Nt K Pt Pcheck} ⊆
        (Metric.closedBall (0 : ℂ) R).matrix := by
    intro Pcheck hfeas i k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hrow : ∑ k' : Fin K, ‖Pcheck i k'‖ ^ 2 = Pt / (Nt : ℝ) :=
      isSharedFeasible_iff_rowSum.mp hfeas i
    have hle : ‖Pcheck i k‖ ^ 2 ≤ max (Pt / (Nt : ℝ)) 0 := by
      have hsingle : ‖Pcheck i k‖ ^ 2 ≤ ∑ k' : Fin K, ‖Pcheck i k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' ↦ ‖Pcheck i k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith [le_max_left (Pt / (Nt : ℝ)) 0]
    exact Real.le_sqrt_of_sq_le hle
  have hclosed :
      IsClosed {Pcheck : Matrix (Fin Nt) (Fin K) ℂ | IsSharedFeasible Nt K Pt Pcheck} := by
    have hset :
        {Pcheck : Matrix (Fin Nt) (Fin K) ℂ | IsSharedFeasible Nt K Pt Pcheck} =
          ⋂ i : Fin Nt,
            {Pcheck : Matrix (Fin Nt) (Fin K) ℂ |
              (Pcheck * Pcheckᴴ) i i = ((Pt / (Nt : ℝ) : ℝ) : ℂ)} := by
      ext Pcheck
      simp [isSharedFeasible_iff]
    rw [hset]
    exact isClosed_iInter fun i ↦ isClosed_eq
      ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_elem i i)
      continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-- The shared deployment objective function `sharedObjective` is continuous everywhere on
`Matrix (Fin Nt) (Fin K) ℂ`. -/
theorem continuous_sharedObjective {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) :
    Continuous (sharedObjective ρ μ hcheck a) := by
  have hrate : ∀ k : Fin K, Continuous (fun Pcheck : Matrix (Fin Nt) (Fin K) ℂ ↦
      sharedRate hcheck Pcheck k) := by
    intro k
    have hsinr : Continuous (fun Pcheck : Matrix (Fin Nt) (Fin K) ℂ ↦
        sharedSINR hcheck Pcheck k) := by
      simp_rw [sharedSINR_def]
      refine (continuous_colNormSq (hcheck k) k).div ?_ fun Pcheck ↦
        (sharedInterfNoise_pos hcheck Pcheck k).ne'
      simp_rw [sharedInterfNoise_def]
      exact (continuous_finsetSum _ fun j _ ↦ continuous_colNormSq (hcheck k) j).add
        continuous_const
    simp_rw [sharedRate_def]
    refine (continuous_const.add hsinr).logb fun Pcheck ↦ ?_
    change 1 + sharedSINR hcheck Pcheck k ≠ 0
    linarith [sharedSINR_nonneg hcheck Pcheck k]
  have hwsr : Continuous (fun Pcheck : Matrix (Fin Nt) (Fin K) ℂ ↦
      sharedWSR μ hcheck Pcheck) := by
    simp_rw [sharedWSR_def]
    exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hrate k)
  have hpow : Continuous (fun Pcheck : Matrix (Fin Nt) (Fin K) ℂ ↦
      sharedProbingPower a Pcheck) := by
    simp_rw [sharedProbingPower_def]
    exact (continuous_hermQuadForm a).comp
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
  change Continuous (fun Pcheck : Matrix (Fin Nt) (Fin K) ℂ ↦
    sharedObjective ρ μ hcheck a Pcheck)
  simp_rw [sharedObjective_def]
  exact (continuous_const.mul hwsr).add hpow

/-- Global attainment for the shared deployment optimization problem whenever `0 < K` and
`0 ≤ Pt`. -/
theorem exists_isMaxOn_sharedObjective {Nt K : ℕ} (ρ : ℝ) (μ : Fin K → ℝ)
    (hcheck : Fin K → Fin Nt → ℂ) (a : Fin Nt → ℂ) {Pt : ℝ} (hK : 0 < K) (hPt : 0 ≤ Pt) :
    ∃ Pcheck ∈ {Pcheck : Matrix (Fin Nt) (Fin K) ℂ | IsSharedFeasible Nt K Pt Pcheck},
      IsMaxOn (sharedObjective ρ μ hcheck a)
        {Pcheck | IsSharedFeasible Nt K Pt Pcheck} Pcheck := by
  obtain ⟨P₀, hP₀⟩ := exists_isSharedFeasible (Nt := Nt) hK hPt
  exact (isCompact_sharedFeasible Nt K Pt).exists_isMaxOn ⟨P₀, hP₀⟩
    (continuous_sharedObjective ρ μ hcheck a).continuousOn

end Shared

end Papers.arxiv_2101_11957
