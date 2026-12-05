module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2102_12989.WeightMatrix

import PaperLib.Optimization.FirstOrder.InexactAcceleratedGradient.ProximalSmoothness
import PaperLib.Optimization.OnlineConvex.VirtualQueue
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.Extrema

/-!
# IPLUX Surrogates, P-EXTRA Equivalence, and Strong Convexity

Formalizes Sections 3.1–3.4 of Wu, Wang, and Lu (`arXiv:2102.12989`) up to the strong convexity
of the primal update objective `\mathcal{L}^k`:

1. **Step-size parameters and surrogate blocks (`ssec:proximalsparse`, `ssec:proximaldense`,
   `ssec:virtualqueue`, `ssec:alg`)**: `IpluxParams`, `Delta1`, `Delta2`, `Delta3`, `Delta`,
   `tildeDelta2`, `tildeDelta3`, `ipluxSmoothPart`, `ipluxObjReal`, and `ipluxObj`.
2. **P-EXTRA equivalence (`ssec:proximaldense`, `(17)`–`(20)`)**:
   `pextra_subproblem_isMinOn` and `pextra_dual_update_isMinOn`.
3. **Strong convexity of `(22)` (`eq:finalupdatey`)**: `strongConvexOn_ipluxObjReal`.

## Main declarations

- `Papers.«arxiv-2102.12989».IpluxParams`, `Papers.«arxiv-2102.12989».IpluxParams.alpha`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.Delta1`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.Delta2`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.Delta3`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.Delta`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.tildeDelta2`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.tildeDelta3`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.ipluxSmoothPart`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.ipluxObjReal`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.ipluxObj`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.pextra_subproblem_isMinOn`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.pextra_dual_update_isMinOn`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.strongConvexOn_ipluxObjReal_sub_denseQuad`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.strongConvexOn_ipluxObjReal`.

## Source correspondence

- `ssec:proximalsparse` (`nonseparable_JL08_arxiv.tex:333-341`): `Delta1`.
- `ssec:proximaldense` (`nonseparable_JL08_arxiv.tex:393-436`): `Delta2`,
  `pextra_subproblem_isMinOn`, `pextra_dual_update_isMinOn`.
- `ssec:virtualqueue` (`nonseparable_JL08_arxiv.tex:448-452`): `Delta3`.
- `ssec:alg` (`nonseparable_JL08_arxiv.tex:462-477`): `Delta`, `ipluxObj`,
  `strongConvexOn_ipluxObjReal`.

## Formalization notes

None. Minor source typo silently resolved: line 466 writes `\Delta—_2^k` for `\Delta_2^k`.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. IPLUX Parameters and Surrogate Objective Terms -/

section Surrogates

/-- Positive step-size and proximal parameters `(γ, λ, ρ, α₁, α₂, α₃)` for IPLUX
(`nonseparable_JL08_arxiv.tex:476,561`). -/
structure IpluxParams where
  /-- Sparse-equality dual step-size parameter `γ > 0`. -/
  gamma : ℝ
  /-- Sparse-equality proximal scaling parameter `λ > 0`. -/
  lam : ℝ
  /-- Dense-equality P-EXTRA step-size parameter `ρ > 0`. -/
  rho : ℝ
  /-- Proximal weight `α₁ > 0` for the dense-equality block. -/
  alpha1 : ℝ
  /-- Proximal weight `α₂ > 0` for the virtual-queue block. -/
  alpha2 : ℝ
  /-- Proximal weight `α₃ > 0` for smooth gradient descent on `f`. -/
  alpha3 : ℝ
  gamma_pos : 0 < gamma
  lam_pos : 0 < lam
  rho_pos : 0 < rho
  alpha1_pos : 0 < alpha1
  alpha2_pos : 0 < alpha2
  alpha3_pos : 0 < alpha3

/-- Combined proximal parameter `α = α₁ + α₂ + α₃` (`nonseparable_JL08_arxiv.tex:561`). -/
def IpluxParams.alpha (params : IpluxParams) : ℝ :=
  params.alpha1 + params.alpha2 + params.alpha3

theorem IpluxParams.alpha_def (params : IpluxParams) :
    params.alpha = params.alpha1 + params.alpha2 + params.alpha3 := by
  rw [IpluxParams.alpha]

theorem IpluxParams.alpha_pos (params : IpluxParams) : 0 < params.alpha := by
  rw [IpluxParams.alpha_def]
  linarith [params.alpha1_pos, params.alpha2_pos, params.alpha3_pos]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Sparse equality proximal term `Δ₁^k(y)` (`nonseparable_JL08_arxiv.tex:336,857`). -/
noncomputable def SeparatedProblem.Delta1 (gamma lam : ℝ)
    (v yk y : YSpace V d pTilde) : ℝ :=
  ⟪v, y⟫_ℝ +
    ((gamma * lam ^ 2) / 2) *
      ‖y - yk + (lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2

theorem SeparatedProblem.delta1_def (gamma lam : ℝ) (v yk y : YSpace V d pTilde) :
    P.Delta1 gamma lam v yk y =
      ⟪v, y⟫_ℝ + ((gamma * lam ^ 2) / 2) *
        ‖y - yk + (lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2 := by
  rw [SeparatedProblem.Delta1]

/-- Dense equality proximal term `Δ₂^k(y)` (`nonseparable_JL08_arxiv.tex:434`). -/
noncomputable def SeparatedProblem.Delta2 {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (rho alpha1 : ℝ) (uk zk : USpace V mTilde pTilde) (yk y : YSpace V d pTilde) : ℝ :=
  (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
    ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ +
    (alpha1 / 2) * ‖y - yk‖ ^ 2

theorem SeparatedProblem.delta2_def {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (rho alpha1 : ℝ) (uk zk : USpace V mTilde pTilde) (yk y : YSpace V d pTilde) :
    P.Delta2 WA rho alpha1 uk zk yk y =
      (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
        ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ +
        (alpha1 / 2) * ‖y - yk‖ ^ 2 := by
  rw [SeparatedProblem.Delta2]

/-- Virtual-queue inequality proximal term `Δ₃^k(y)` (`nonseparable_JL08_arxiv.tex:452`). -/
noncomputable def SeparatedProblem.Delta3 (alpha2 : ℝ)
    (qk : QSpace V P.V_in pTilde pS) (yk y : YSpace V d pTilde) : ℝ :=
  ⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (alpha2 / 2) * ‖y - yk‖ ^ 2

theorem SeparatedProblem.delta3_def (alpha2 : ℝ) (qk : QSpace V P.V_in pTilde pS)
    (yk y : YSpace V d pTilde) :
    P.Delta3 alpha2 qk yk y = ⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (alpha2 / 2) * ‖y - yk‖ ^ 2 := by
  rw [SeparatedProblem.Delta3]

/-- Combined surrogate `Δ^k(y) = Δ₁^k(y) + Δ₂^k(y) + Δ₃^k(y)` (`(21)`, line 466). -/
noncomputable def SeparatedProblem.Delta {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (y : YSpace V d pTilde) : ℝ :=
  P.Delta1 params.gamma params.lam vk yk y +
    P.Delta2 WA params.rho params.alpha1 uk zk yk y +
    P.Delta3 params.alpha2 qk yk y

theorem SeparatedProblem.delta_def {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (y : YSpace V d pTilde) :
    P.Delta WA params yk vk uk zk qk y =
      P.Delta1 params.gamma params.lam vk yk y +
        P.Delta2 WA params.rho params.alpha1 uk zk yk y +
        P.Delta3 params.alpha2 qk yk y := by
  rw [SeparatedProblem.Delta]

/-- Appendix split term `\tilde{Δ}_2^ℓ(y)` without `(α₁/2) ‖y - y(ℓ)‖²` (line 857). -/
noncomputable def SeparatedProblem.tildeDelta2 {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (rho : ℝ) (uk zk : USpace V mTilde pTilde) (y : YSpace V d pTilde) : ℝ :=
  ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ +
    (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2

/-- Appendix split term `\tilde{Δ}_3^ℓ(y)` absorbing `(α/2) ‖y - y(ℓ)‖²` (line 857). -/
noncomputable def SeparatedProblem.tildeDelta3 (alpha : ℝ)
    (qk : QSpace V P.V_in pTilde pS) (yk y : YSpace V d pTilde) : ℝ :=
  ⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (alpha / 2) * ‖y - yk‖ ^ 2

theorem SeparatedProblem.tildeDelta2_def {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (rho : ℝ) (uk zk : USpace V mTilde pTilde) (y : YSpace V d pTilde) :
    P.tildeDelta2 WA rho uk zk y =
      ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ +
        (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 := by
  rw [SeparatedProblem.tildeDelta2]

theorem SeparatedProblem.tildeDelta3_def (alpha : ℝ) (qk : QSpace V P.V_in pTilde pS)
    (yk y : YSpace V d pTilde) :
    P.tildeDelta3 alpha qk yk y =
      ⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (alpha / 2) * ‖y - yk‖ ^ 2 := by
  rw [SeparatedProblem.tildeDelta3]

/-- Smooth and surrogate part of `\mathcal{L}^k(y)` (`eq:finalupdatey`, line 474). -/
noncomputable def SeparatedProblem.ipluxSmoothPart {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) : ℝ :=
  (∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) +
    P.Delta WA params yk vk uk zk qk y + (params.alpha3 / 2) * ‖y - yk‖ ^ 2

theorem SeparatedProblem.ipluxSmoothPart_def {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) :
    P.ipluxSmoothPart WA params yk vk uk zk qk y =
      (∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) +
        P.Delta WA params yk vk uk zk qk y + (params.alpha3 / 2) * ‖y - yk‖ ^ 2 := by
  rw [SeparatedProblem.ipluxSmoothPart]

/-- Real-valued subproblem objective `\mathcal{L}^k(y)` on `dom(h)` (`eq:finalupdatey`). -/
noncomputable def SeparatedProblem.ipluxObjReal {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) : ℝ :=
  P.ipluxSmoothPart WA params yk vk uk zk qk y + (P.liftH y).toReal

theorem SeparatedProblem.ipluxObjReal_def {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) :
    P.ipluxObjReal WA params yk vk uk zk qk y =
      P.ipluxSmoothPart WA params yk vk uk zk qk y + (P.liftH y).toReal := by
  rw [SeparatedProblem.ipluxObjReal]

/-- Extended-real subproblem objective `\mathcal{L}^k(y)` on `YSpace` (`eq:finalupdatey`). -/
noncomputable def SeparatedProblem.ipluxObj {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) : EReal :=
  (P.ipluxSmoothPart WA params yk vk uk zk qk y : EReal) + P.liftH y

theorem SeparatedProblem.ipluxObj_def {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) :
    P.ipluxObj WA params yk vk uk zk qk y =
      (P.ipluxSmoothPart WA params yk vk uk zk qk y : EReal) + P.liftH y := by
  rw [SeparatedProblem.ipluxObj]

theorem SeparatedProblem.continuousOn_ipluxSmoothPart {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) {s : Set (YSpace V d pTilde)}
    (hG_cont : ContinuousOn P.liftG s) :
    ContinuousOn (P.ipluxSmoothPart WA params yk vk uk zk qk) s := by
  have hfn : P.ipluxSmoothPart WA params yk vk uk zk qk =
      fun y ↦ (∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) +
        (P.Delta1 params.gamma params.lam vk yk y +
          P.Delta2 WA params.rho params.alpha1 uk zk yk y +
          (⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (params.alpha2 / 2) * ‖y - yk‖ ^ 2)) +
        (params.alpha3 / 2) * ‖y - yk‖ ^ 2 := by
    ext y; simp only [ipluxSmoothPart, Delta, Delta3]
  rw [hfn]
  refine ((by fun_prop : Continuous fun y ↦
    ∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ).continuousOn.add ?_).add
      (by fun_prop)
  refine ContinuousOn.add (by
    simp only [Delta1, Delta2]
    exact (Continuous.add (by fun_prop) (by fun_prop)).continuousOn) ?_
  exact (continuousOn_const.inner hG_cont).add (by fun_prop)

theorem SeparatedProblem.ipluxSmoothPart_eq_tildeDelta {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (y : YSpace V d pTilde) :
    P.ipluxSmoothPart WA params yk vk uk zk qk y =
      (∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) +
        P.Delta1 params.gamma params.lam vk yk y +
        P.tildeDelta2 WA params.rho uk zk y +
        P.tildeDelta3 params.alpha qk yk y := by
  simp only [ipluxSmoothPart, Delta, Delta1, Delta2, Delta3, tildeDelta2, tildeDelta3,
    IpluxParams.alpha]
  ring

theorem SeparatedProblem.ipluxObj_eq_coe {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (hbot : ∀ i x, P.h i x ≠ ⊥) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) {y : YSpace V d pTilde} (hy : y ∈ P.liftDom) :
    P.ipluxObj WA params yk vk uk zk qk y =
      (P.ipluxObjReal WA params yk vk uk zk qk y : EReal) := by
  have hne : P.liftH y ≠ ⊤ := (P.liftH_ne_top_iff hbot y).2 hy
  rw [ipluxObj, ipluxObjReal, EReal.coe_add, EReal.coe_toReal hne (P.liftH_ne_bot hbot y)]

theorem SeparatedProblem.ipluxObj_eq_top_of_notMem {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥)
    (params : IpluxParams) (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) {y : YSpace V d pTilde} (hy : y ∉ P.liftDom) :
    P.ipluxObj WA params yk vk uk zk qk y = ⊤ := by
  have htop : P.liftH y = ⊤ := not_not.1 (mt (P.liftH_ne_top_iff hbot y).1 hy)
  rw [ipluxObj, htop, EReal.coe_add_top]

theorem SeparatedProblem.isMinOn_ipluxObj_iff_isMinOn_ipluxObjReal {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥) (params : IpluxParams)
    (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) {yNew : YSpace V d pTilde} (hy : yNew ∈ P.liftDom) :
    IsMinOn (P.ipluxObj WA params yk vk uk zk qk) Set.univ yNew ↔
      IsMinOn (P.ipluxObjReal WA params yk vk uk zk qk) P.liftDom yNew := by
  constructor
  · intro h y hyD
    have hle := h (Set.mem_univ y)
    change P.ipluxObj WA params yk vk uk zk qk yNew ≤ P.ipluxObj WA params yk vk uk zk qk y at hle
    change P.ipluxObjReal WA params yk vk uk zk qk yNew ≤
      P.ipluxObjReal WA params yk vk uk zk qk y
    rw [P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy,
      P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hyD] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · intro h y _
    by_cases hyD : y ∈ P.liftDom
    · change P.ipluxObj WA params yk vk uk zk qk yNew ≤ P.ipluxObj WA params yk vk uk zk qk y
      rw [P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hy,
        P.ipluxObj_eq_coe WA hbot params yk vk uk zk qk hyD, EReal.coe_le_coe_iff]
      exact h hyD
    · change P.ipluxObj WA params yk vk uk zk qk yNew ≤ P.ipluxObj WA params yk vk uk zk qk y
      rw [P.ipluxObj_eq_top_of_notMem WA hbot params yk vk uk zk qk hyD]
      exact le_top

end Surrogates

/-! ### 2. P-EXTRA Dual Equivalence (`(17)`–`(20)`) -/

section PExtraEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

private lemma hasFDerivAt_half_norm_sq_sub {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : E →L[ℝ] F) (c : F) (x : E) :
    HasFDerivAt (fun y : E ↦ (2 : ℝ)⁻¹ * ‖B y - c‖ ^ 2)
      ((innerSL ℝ (B x - c)).comp B) x := by
  have hcomp0 : HasFDerivAt (fun y : E ↦ ‖B y - c‖ ^ 2)
      ((2 • innerSL ℝ (B x - c)).comp B) x :=
    (TauCeti.hasFDerivAt_norm_sq_sub c (B x)).comp x B.hasFDerivAt
  have hcomp := hcomp0.const_mul (2 : ℝ)⁻¹
  convert hcomp using 1
  ext v
  simp [smul_eq_mul, nsmul_eq_mul]

/-- Equivalence `(18)` & `(19)` ⇒ `(20)` (`eq:yk1isminimizer`, line 420): if `yNew` minimizes
the implementable primal subproblem `(18)`, then it minimizes the Augmented-Lagrangian objective
against `uNew = W u_k + ρ⁻¹ (B yNew - c - z_k)`. -/
theorem SeparatedProblem.pextra_subproblem_isMinOn {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hconv : ConvexOn ℝ P.liftDom P.liftObjReal)
    {rho : ℝ} (_ : 0 < rho) (uk zk : USpace V mTilde pTilde)
    {yNew : YSpace V d pTilde} (hyNew : yNew ∈ P.liftDom)
    (hmin : IsMinOn (fun y ↦ P.liftObjReal y + (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
      ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ) P.liftDom yNew) :
    let uNew := WA.WMat mTilde pTilde uk + rho⁻¹ • (P.denseB yNew - P.denseC - zk)
    IsMinOn (fun y ↦ P.liftObjReal y + ⟪uNew, P.denseB y - P.denseC⟫_ℝ) P.liftDom yNew := by
  intro uNew
  let g : YSpace V d pTilde → ℝ := fun y ↦
    -((2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
      ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ)
  have hg1 : HasFDerivAt (fun y ↦ (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2)
      (rho⁻¹ • ((innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB)) yNew := by
    have h0 := (hasFDerivAt_half_norm_sq_sub P.denseB P.denseC yNew).const_mul rho⁻¹
    convert h0 using 1
    ext y; simp [mul_inv_rev, mul_assoc, mul_comm]
  have hg2 : HasFDerivAt
      (fun y ↦ ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ)
      ((innerSL ℝ (WA.WMat mTilde pTilde uk - rho⁻¹ • zk)).comp P.denseB) yNew :=
    ((innerSL ℝ (WA.WMat mTilde pTilde uk - rho⁻¹ • zk)).hasFDerivAt).comp yNew
      (P.denseB.hasFDerivAt.sub_const P.denseC)
  have hg : HasFDerivAt g
      (-(rho⁻¹ • ((innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB) +
        (innerSL ℝ (WA.WMat mTilde pTilde uk - rho⁻¹ • zk)).comp P.denseB)) yNew :=
    (hg1.add hg2).neg
  have hloc : IsLocalMinOn (fun y ↦ P.liftObjReal y - g y) P.liftDom yNew := by
    have hfun : (fun y ↦ P.liftObjReal y - g y) =
        fun y ↦ P.liftObjReal y + (2 * rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
          ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ := by
      ext y; simp only [g]; ring
    rw [hfun]
    exact hmin.isLocalMinOn
  have hsup := hconv.add_le_of_isLocalMinOn_sub hyNew hg.hasFDerivWithinAt hloc
  intro y hy
  have hle := hsup y hy
  have hder : (-(rho⁻¹ • ((innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB) +
      (innerSL ℝ (WA.WMat mTilde pTilde uk - rho⁻¹ • zk)).comp P.denseB)) (y - yNew) =
      -⟪uNew, P.denseB (y - yNew)⟫_ℝ := by
    change -(rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (y - yNew)⟫_ℝ +
      ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB (y - yNew)⟫_ℝ) =
      -⟪uNew, P.denseB (y - yNew)⟫_ℝ
    have hlin : ⟪rho⁻¹ • (P.denseB yNew - P.denseC) + (WA.WMat mTilde pTilde uk - rho⁻¹ • zk),
        P.denseB (y - yNew)⟫_ℝ =
        rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (y - yNew)⟫_ℝ +
          ⟪WA.WMat mTilde pTilde uk - rho⁻¹ • zk, P.denseB (y - yNew)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left]
    have hu : uNew = rho⁻¹ • (P.denseB yNew - P.denseC) +
        (WA.WMat mTilde pTilde uk - rho⁻¹ • zk) := by
      dsimp only [uNew]; rw [smul_sub]; abel
    rw [hu, hlin]
  rw [hder] at hle
  have hBsub : P.denseB (y - yNew) = (P.denseB y - P.denseC) - (P.denseB yNew - P.denseC) := by
    rw [map_sub]; abel
  rw [hBsub, inner_sub_right] at hle
  change P.liftObjReal yNew + ⟪uNew, P.denseB yNew - P.denseC⟫_ℝ ≤
    P.liftObjReal y + ⟪uNew, P.denseB y - P.denseC⟫_ℝ
  linarith

/-- Equivalence `(19)` & `(20)` ⇒ `(17)` (`eq:pextrauupdate`, line 424): under `(19)` and
`(20)`, `uNew` minimizes `-D_e(u) + ⟪u, z_k⟫ + (ρ/2) ‖u - W u_k‖^2`. -/
theorem SeparatedProblem.pextra_dual_update_isMinOn {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) {rho : ℝ} (hrho : 0 < rho) (uk zk : USpace V mTilde pTilde)
    {yNew : YSpace V d pTilde} (hyNew : yNew ∈ P.liftDom)
    (uNew : USpace V mTilde pTilde)
    (huNew : uNew = WA.WMat mTilde pTilde uk + rho⁻¹ • (P.denseB yNew - P.denseC - zk))
    (u : USpace V mTilde pTilde) (dVal : ℝ)
    (hdVal : ∀ y ∈ P.liftDom, dVal ≤ P.liftObjReal y + ⟪u, P.denseB y - P.denseC⟫_ℝ) :
    -(P.liftObjReal yNew + ⟪uNew, P.denseB yNew - P.denseC⟫_ℝ) +
        ⟪uNew, zk⟫_ℝ + (rho / 2) * ‖uNew - WA.WMat mTilde pTilde uk‖ ^ 2 ≤
      -dVal + ⟪u, zk⟫_ℝ + (rho / 2) * ‖u - WA.WMat mTilde pTilde uk‖ ^ 2 := by
  have hd_le := hdVal yNew hyNew
  have hB : P.denseB yNew - P.denseC = zk + rho • (uNew - WA.WMat mTilde pTilde uk) := by
    rw [huNew, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrho.ne', one_smul]
    abel
  have hnorm : ‖u - WA.WMat mTilde pTilde uk‖ ^ 2 - ‖uNew - WA.WMat mTilde pTilde uk‖ ^ 2 =
      2 * ⟪uNew - WA.WMat mTilde pTilde uk, u - uNew⟫_ℝ + ‖u - uNew‖ ^ 2 := by
    have hsplit : u - WA.WMat mTilde pTilde uk =
        (uNew - WA.WMat mTilde pTilde uk) + (u - uNew) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hcancel : ⟪uNew - u, P.denseB yNew - P.denseC⟫_ℝ + ⟪u - uNew, zk⟫_ℝ =
      -rho * ⟪uNew - WA.WMat mTilde pTilde uk, u - uNew⟫_ℝ := by
    rw [hB, inner_add_right, inner_smul_right]
    have hneg : ⟪uNew - u, zk⟫_ℝ = -⟪u - uNew, zk⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    have hneg2 : ⟪uNew - u, uNew - WA.WMat mTilde pTilde uk⟫_ℝ =
        -⟪uNew - WA.WMat mTilde pTilde uk, u - uNew⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right]; congr 1; abel
    rw [hneg, hneg2]
    ring
  have hmul : (rho / 2) * (2 * ⟪uNew - WA.WMat mTilde pTilde uk, u - uNew⟫_ℝ + ‖u - uNew‖ ^ 2) =
      rho * ⟪uNew - WA.WMat mTilde pTilde uk, u - uNew⟫_ℝ + (rho / 2) * ‖u - uNew‖ ^ 2 := by
    ring
  have hrhs : ⟪u - uNew, zk⟫_ℝ + ⟪uNew - u, P.denseB yNew - P.denseC⟫_ℝ +
      (rho / 2) * (‖u - WA.WMat mTilde pTilde uk‖ ^ 2 -
        ‖uNew - WA.WMat mTilde pTilde uk‖ ^ 2) = (rho / 2) * ‖u - uNew‖ ^ 2 := by
    rw [hnorm, hmul]
    linarith [hcancel]
  have hsub : ⟪uNew - u, P.denseB yNew - P.denseC⟫_ℝ =
      ⟪uNew, P.denseB yNew - P.denseC⟫_ℝ - ⟪u, P.denseB yNew - P.denseC⟫_ℝ := inner_sub_left _ _ _
  have hzk : ⟪u - uNew, zk⟫_ℝ = ⟪u, zk⟫_ℝ - ⟪uNew, zk⟫_ℝ := inner_sub_left _ _ _
  rw [hsub, hzk] at hrhs
  have hnn : 0 ≤ (rho / 2) * ‖u - uNew‖ ^ 2 := by positivity
  linarith

end PExtraEquivalence

/-! ### 3. Strong Convexity of `ipluxObjReal` (`eq:finalupdatey`) -/

private noncomputable def projXLin (V : Type*) (d : V → ℕ) (pTilde : ℕ) (i : V) :
    YSpace V d pTilde →ₗ[ℝ] EuclideanSpace ℝ (Fin (d i)) where
  toFun y := yToX y i
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

private noncomputable def projTLin (V : Type*) (d : V → ℕ) (pTilde : ℕ) (i : V) :
    YSpace V d pTilde →ₗ[ℝ] EuclideanSpace ℝ (Fin pTilde) where
  toFun y := yToT y i
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

section PrimalStrongConvexity

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | insert a u ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a u, f i x) =
        fun x ↦ f a x + ∑ i ∈ u, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_add_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : ConvexOn ℝ s f) (hg : StrongConvexOn s m g) :
    StrongConvexOn s m (fun x ↦ f x + g x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf2 := hf.2 hx hy ha hb hab
  have hg2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hf2 hg2 ⊢
  linarith

private lemma strongConvexOn_add_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {m₁ m₂ : ℝ} {f g : E → ℝ}
    (hf : StrongConvexOn s m₁ f) (hg : StrongConvexOn s m₂ g) :
    StrongConvexOn s (m₁ + m₂) (fun x ↦ f x + g x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hf2 := hf.2 hx hy ha hb hab
  have hg2 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hf2 hg2 ⊢
  linarith

omit [Fintype V] in
private lemma convex_liftDom_of_dom (hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤}) :
    Convex ℝ P.liftDom := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [SeparatedProblem.mem_liftDom_iff] at hy₁ hy₂ ⊢
  intro i
  have hmem := hdom i (hy₁ i) (hy₂ i) ha hb hab
  simpa only [Set.mem_ofPred_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply] using hmem

private lemma convexOn_liftH_real (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤})
    (hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal)) :
    ConvexOn ℝ P.liftDom (fun y ↦ (P.liftH y).toReal) := by
  have hD := convex_liftDom_of_dom P hdom
  have heq : EqOn (fun y ↦ (P.liftH y).toReal)
      (fun y ↦ ∑ i : V, (P.h i (yToX y i)).toReal) P.liftDom := fun y hy ↦
    P.liftH_toReal_eq_sum hbot hy
  refine ConvexOn.congr ?_ fun y hy ↦ (heq hy).symm
  refine convexOn_finset_sum hD Finset.univ fun i _ ↦ ?_
  have hcomp := (hh i).comp_linearMap (projXLin V d pTilde i)
  refine hcomp.subset (fun y hy ↦ ?_) hD
  exact P.mem_liftDom_iff.1 hy i

private lemma strongConvexOn_delta1 (hD : Convex ℝ P.liftDom) (params : IpluxParams)
    (vk yk : YSpace V d pTilde) :
    StrongConvexOn P.liftDom (params.gamma * params.lam ^ 2)
      (fun y ↦ P.Delta1 params.gamma params.lam vk yk y) := by
  have hsq := Optimization.strongConvexOn_norm_sub_sq hD
    (yk - (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC))
  have hc_nn : 0 ≤ params.gamma * params.lam ^ 2 / 2 :=
    div_nonneg (mul_nonneg params.gamma_pos.le (sq_nonneg _)) (by norm_num)
  have hmul : StrongConvexOn P.liftDom ((params.gamma * params.lam ^ 2 / 2) * 2)
      (fun y ↦ (params.gamma * params.lam ^ 2 / 2) *
        ‖y - (yk - (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC))‖ ^ 2) :=
    PaperLib.Optimization.strongConvexOn_const_mul
      (c := params.gamma * params.lam ^ 2 / 2) hc_nn hsq
  have hmul' : StrongConvexOn P.liftDom (params.gamma * params.lam ^ 2)
      (fun y ↦ (params.gamma * params.lam ^ 2 / 2) *
        ‖y - yk + (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2) := by
    convert hmul using 1
    · ring
    · ext y; congr 2; abel_nf
  have hlin : ConvexOn ℝ P.liftDom (fun y ↦ ⟪vk, y⟫_ℝ) :=
    (innerSL ℝ vk).toLinearMap.convexOn hD
  have heq1 : (fun y ↦ P.Delta1 params.gamma params.lam vk yk y) =
      fun y ↦ ⟪vk, y⟫_ℝ + ((params.gamma * params.lam ^ 2 / 2) *
        ‖y - yk + (params.lam ^ 2)⁻¹ • P.sparseB.adjoint (P.sparseB yk - P.sparseC)‖ ^ 2) := by
    ext y; rw [SeparatedProblem.delta1_def]
  rw [heq1]
  exact convexOn_add_strongConvexOn hlin hmul'

private lemma convexOn_tildeDelta2_lin {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (hD : Convex ℝ P.liftDom) (params : IpluxParams) (uk zk : USpace V mTilde pTilde) :
    ConvexOn ℝ P.liftDom
      (fun y ↦ ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ) := by
  have haff : (fun y ↦ ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk,
        P.denseB y - P.denseC⟫_ℝ) =
      fun y ↦ ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB y⟫_ℝ +
        (-⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseC⟫_ℝ) := by
    ext y; rw [inner_sub_right]; ring
  rw [haff]
  exact (((innerSL ℝ (WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk)).toLinearMap.comp
    P.denseB.toLinearMap).convexOn hD).add_const _

private lemma convexOn_denseQuad (hD : Convex ℝ P.liftDom) (params : IpluxParams) :
    ConvexOn ℝ P.liftDom (fun y ↦ (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2) := by
  have hrho2 : 0 ≤ (2 * params.rho)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (by norm_num) params.rho_pos.le)
  have hsq : ConvexOn ℝ Set.univ (fun z : USpace V mTilde pTilde ↦
      (2 * params.rho)⁻¹ * ‖z - P.denseC‖ ^ 2) :=
    ((Optimization.strongConvexOn_norm_sub_sq convex_univ P.denseC).convexOn
      (fun _ ↦ by positivity)).smul hrho2
  exact (hsq.comp_linearMap P.denseB.toLinearMap).subset (Set.subset_univ _) hD

private lemma convexOn_inner_liftG (hD : Convex ℝ P.liftDom)
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (w : QSpace V P.V_in pTilde pS) (hw : QSpace.le 0 w) :
    ConvexOn ℝ P.liftDom (fun y ↦ ⟪w, P.liftG y⟫_ℝ) := by
  have heq : (fun y ↦ ⟪w, P.liftG y⟫_ℝ) =
      fun y ↦ ∑ i : V, ((∑ ℓ : Fin pTilde, (w i).fst.ofLp ℓ *
        ((P.g i (yToX y i)).ofLp ℓ - (yToT y i).ofLp ℓ)) +
        (if hi : i ∈ P.V_in then
          ∑ ℓ : Fin (qExtraDim P.V_in pS i), (w i).snd.ofLp ℓ *
            (∑ j ∈ P.S_in i, (P.gS i j (yToX y j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ))
        else 0)) := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd, P.liftG_apply, P.liftGi_fst]
    congr 1
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [PiLp.sub_apply, mul_comm]
      rfl
    · by_cases hi : i ∈ P.V_in
      · simp only [hi, ↓reduceDIte]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [P.liftGi_snd_of_mem hi y ℓ, WithLp.ofLp_sum, Finset.sum_apply, mul_comm]
        rfl
      · simp only [hi, ↓reduceDIte, P.liftGi_snd_of_notMem hi y, inner_zero_right]
  rw [heq]
  have hwi := QSpace.le_iff.1 hw
  refine convexOn_finset_sum hD Finset.univ fun i _ ↦ ?_
  have hf1 : ConvexOn ℝ P.liftDom (fun y ↦ ∑ ℓ : Fin pTilde,
      (w i).fst.ofLp ℓ * ((P.g i (yToX y i)).ofLp ℓ - (yToT y i).ofLp ℓ)) := by
    refine convexOn_finset_sum hD Finset.univ fun ℓ _ ↦ ?_
    have hw1 : 0 ≤ (w i).fst.ofLp ℓ := by simpa using coordLE_iff.1 (hwi i).1 ℓ
    refine ConvexOn.smul hw1 ?_
    have hg_comp := (hg_conv i ℓ).comp_linearMap (projXLin V d pTilde i)
    have hg_dom : ConvexOn ℝ P.liftDom (fun y ↦ (P.g i (yToX y i)).ofLp ℓ) :=
      hg_comp.subset (fun y hy ↦ P.mem_liftDom_iff.1 hy i) hD
    have ht_aff : ConvexOn ℝ P.liftDom (fun y ↦ -(yToT y i).ofLp ℓ) := by
      let ψ : YSpace V d pTilde →ₗ[ℝ] ℝ :=
        -(EuclideanSpace.proj (𝕜 := ℝ) ℓ).toLinearMap.comp (projTLin V d pTilde i)
      exact ψ.convexOn hD
    have hsum : ConvexOn ℝ P.liftDom
        (fun y ↦ (P.g i (yToX y i)).ofLp ℓ + -(yToT y i).ofLp ℓ) := by
      convert hg_dom.add ht_aff
    simpa only [sub_eq_add_neg] using hsum
  have hf2 : ConvexOn ℝ P.liftDom (fun y ↦
      if hi : i ∈ P.V_in then
        ∑ ℓ : Fin (qExtraDim P.V_in pS i), (w i).snd.ofLp ℓ *
          (∑ j ∈ P.S_in i, (P.gS i j (yToX y j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ))
      else 0) := by
    by_cases hi : i ∈ P.V_in
    · simp only [hi, ↓reduceDIte]
      refine convexOn_finset_sum hD Finset.univ fun ℓ _ ↦ ?_
      have hw2 : 0 ≤ (w i).snd.ofLp ℓ := by simpa using coordLE_iff.1 (hwi i).2 ℓ
      refine ConvexOn.smul hw2 ?_
      refine convexOn_finset_sum hD (P.S_in i) fun j hj ↦ ?_
      have hgs_comp := (hgS_conv i hi j hj (Fin.cast (qExtraDim_of_mem hi) ℓ)).comp_linearMap
        (projXLin V d pTilde j)
      exact hgs_comp.subset (fun y hy ↦ P.mem_liftDom_iff.1 hy j) hD
    · simp only [hi, ↓reduceDIte]
      exact convexOn_const 0 hD
  exact hf1.add hf2

/-- `\mathcal{L}^k(y) - (2ρ)^{-1} ‖B y - c‖²` is `(α + γ λ²)`-strongly convex on `dom(h)`
(`nonseparable_JL08_arxiv.tex:861`). -/
theorem SeparatedProblem.strongConvexOn_ipluxObjReal_sub_denseQuad {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤})
    (hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (hq : QSpace.le 0 (qk + P.liftG yk)) :
    StrongConvexOn P.liftDom (params.alpha + params.gamma * params.lam ^ 2)
      (fun y ↦ P.ipluxObjReal WA params yk vk uk zk qk y -
        (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2) := by
  have hD := convex_liftDom_of_dom P hdom
  have hH_conv := convexOn_liftH_real P hbot hdom hh
  have hlin_conv : ConvexOn ℝ P.liftDom
      (fun y ↦ ∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) := by
    refine convexOn_finset_sum hD Finset.univ fun i _ ↦ ?_
    have haff : (fun y : YSpace V d pTilde ↦
          ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) =
        fun y : YSpace V d pTilde ↦ ⟪∇ (P.f i) (yToX yk i), yToX y i⟫_ℝ +
          (-⟪∇ (P.f i) (yToX yk i), yToX yk i⟫_ℝ) := by
      ext y; rw [inner_sub_right]; ring
    rw [haff]
    let φ : YSpace V d pTilde →ₗ[ℝ] ℝ :=
      (innerSL ℝ (∇ (P.f i) (yToX yk i))).toLinearMap.comp (projXLin V d pTilde i)
    exact (φ.convexOn hD).add_const _
  have hD1_strong := strongConvexOn_delta1 P hD params vk yk
  have hD2_lin := convexOn_tildeDelta2_lin P WA hD params uk zk
  have hG_conv := convexOn_inner_liftG P hD hg_conv hgS_conv (qk + P.liftG yk) hq
  have hD3_strong : StrongConvexOn P.liftDom params.alpha
      (fun y ↦ P.tildeDelta3 params.alpha qk yk y) := by
    have hsq := Optimization.strongConvexOn_norm_sub_sq hD yk
    have hα_nn : 0 ≤ params.alpha / 2 := div_nonneg params.alpha_pos.le (by norm_num)
    have hmul : StrongConvexOn P.liftDom ((params.alpha / 2) * 2)
        (fun y ↦ (params.alpha / 2) * ‖y - yk‖ ^ 2) :=
      PaperLib.Optimization.strongConvexOn_const_mul (c := params.alpha / 2) hα_nn hsq
    have hmul' : StrongConvexOn P.liftDom params.alpha
        (fun y ↦ (params.alpha / 2) * ‖y - yk‖ ^ 2) := by
      convert hmul using 1; ring
    have heq3 : (fun y ↦ P.tildeDelta3 params.alpha qk yk y) =
        fun y ↦ ⟪qk + P.liftG yk, P.liftG y⟫_ℝ + (params.alpha / 2) * ‖y - yk‖ ^ 2 := by
      ext y; rw [SeparatedProblem.tildeDelta3_def]
    rw [heq3]
    exact convexOn_add_strongConvexOn hG_conv hmul'
  have heq : (fun y ↦ P.ipluxObjReal WA params yk vk uk zk qk y -
        (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2) =
      fun y ↦ ((∑ i : V, ⟪∇ (P.f i) (yToX yk i), yToX y i - yToX yk i⟫_ℝ) +
        ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB y - P.denseC⟫_ℝ +
        (P.liftH y).toReal) +
        (P.tildeDelta3 params.alpha qk yk y + P.Delta1 params.gamma params.lam vk yk y) := by
    ext y
    rw [ipluxObjReal, P.ipluxSmoothPart_eq_tildeDelta, P.tildeDelta2_def]
    ring
  rw [heq]
  have h12 := (hlin_conv.add hD2_lin).add hH_conv
  have h34 : StrongConvexOn P.liftDom (params.alpha + params.gamma * params.lam ^ 2)
      (fun y ↦ P.tildeDelta3 params.alpha qk yk y + P.Delta1 params.gamma params.lam vk yk y) :=
    strongConvexOn_add_strongConvexOn hD3_strong hD1_strong
  exact convexOn_add_strongConvexOn h12 h34

/-- `ipluxObjReal` is `(α + γ λ²)`-strongly convex on `dom(h)` when `q_k + G(y_k) ≥ 0`
(`nonseparable_JL08_arxiv.tex:861`). -/
theorem SeparatedProblem.strongConvexOn_ipluxObjReal {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤})
    (hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (params : IpluxParams) (yk vk : YSpace V d pTilde)
    (uk zk : USpace V mTilde pTilde) (qk : QSpace V P.V_in pTilde pS)
    (hq : QSpace.le 0 (qk + P.liftG yk)) :
    StrongConvexOn P.liftDom (params.alpha + params.gamma * params.lam ^ 2)
      (P.ipluxObjReal WA params yk vk uk zk qk) := by
  have hD := convex_liftDom_of_dom P hdom
  have hquad := convexOn_denseQuad P hD params
  have hsub := P.strongConvexOn_ipluxObjReal_sub_denseQuad WA hbot hdom hh hg_conv hgS_conv
    params yk vk uk zk qk hq
  have heq : P.ipluxObjReal WA params yk vk uk zk qk =
      fun y ↦ (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2 +
        (P.ipluxObjReal WA params yk vk uk zk qk y -
          (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2) := by
    ext y; ring
  rw [heq]
  exact convexOn_add_strongConvexOn hquad hsub

end PrimalStrongConvexity

end Papers.arxiv_2102_12989
