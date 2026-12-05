module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.GibbonsHawkingG2
public import Papers.arxiv_2102_05578.Heisenberg7
public import Papers.arxiv_2102_05578.InstantonTensorT
public import Papers.arxiv_2102_05578.LocalG2Frame
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Section 2: Errata 1–2, Cartan Structural Equation, and Sharp Repaired Theorem `\ref{nko}`

Completes Section 2 (`main.tex` L308–310, L466–510, L912–915) of Hu–Zong (`arXiv:2102.05578v1`)
under standard Lean axioms, building on `InstantonTensorT` (U(1) instantons, tensor $T_{ij}^{kl}$,
$\mathfrak{g}_2$ bridge) and `LocalG2Frame` (unconditional smooth local oriented $G_2$-frames):

1. Erratum 1 (literal `1/6` in `\eqref{g5}` forces flatness): `IsLiteralASDInstantonManifold`,
   `mlieBracket_eq_zero_of_literal_g5`, `curvatureTensor_eq_zero_of_isLiteralASDInstantonManifold`,
   `not_isLiteralASDInstantonManifold_ghDomain`, `not_isLiteralASDInstantonManifold_ghDomain_all`.
2. Erratum 2 (repaired `1/2` Lie-bracket equation vs. $G_2$-manifolds):
   `IsRepairedBracketASDManifold`, `repairedBracket_eq_iff_satisfiesPaperASDEqs`,
   `isRepairedBracketASDManifold_heis7`, `heis7_counterexample_repaired_nko`,
   `ghFrame_not_repairedBracketASD`.
3. Cartan first structural equation (`\eqref{lo}`) and sharp repaired Theorem `\ref{nko}`:
   `spinConn_skew_localOrthonormalFrame`, `cartan_first_structural_eq`, `HasASDSpinConnG2Frames`,
   `isParallelG2_iff_spinConn_asd_on_frame`,
   `isParallelG2_iff_spinConn_mem_g2LieSubalgebra_on_frame`,
   `isParallelG2_of_hasASDSpinConnG2Frames`, `satisfiesPaperASDEqs_spinConn_of_isParallelG2`,
   `isParallelG2_iff_hasASDSpinConnG2Frames`, `theorem_nko_repaired`,
   `hasASDSpinConnG2Frames_ghDomain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

/-! ### 1. Erratum 1: Literal coefficient `1/6` forces flatness (`main.tex` L474–509) -/

section ErratumLiteralSixth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Literal Definition `\ref{g5}` (`main.tex` L503–509): covered by smooth local oriented
orthonormal frames satisfying $[E_i, E_j] = \frac{1}{6} \sum_{k,l} T_{ij}{}^{kl} [E_k, E_l]$. -/
def IsLiteralASDInstantonManifold (o : Manifold.Orientation I M (Fin 7)) : Prop :=
  ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
    x ∈ u ∧ IsLocalOrientedOrthonormalFrame7 o u frame ∧
    ∀ y ∈ u, ∀ i j : Fin 7,
      VectorField.mlieBracket I (frame i) (frame j) y =
        (1 / 6 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isLiteralASDInstantonManifold_def (o : Manifold.Orientation I M (Fin 7)) :
    IsLiteralASDInstantonManifold o ↔
      ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
        x ∈ u ∧ IsLocalOrientedOrthonormalFrame7 o u frame ∧
        ∀ y ∈ u, ∀ i j : Fin 7,
          VectorField.mlieBracket I (frame i) (frame j) y =
            (1 / 6 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
              paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y := Iff.rfl

/-- Literal `\eqref{g5}` forces flatness: vanishing Lie brackets, vanishing Levi-Civita
connection coefficients, and (when `[T2Space M]`) vanishing Riemann curvature on `u`. -/
theorem mlieBracket_eq_zero_of_literal_g5 [T2Space M] {o : Manifold.Orientation I M (Fin 7)}
    {u : Set M} {frame : Fin 7 → Π y : M, TangentSpace I y}
    (hframe : IsLocalOrientedOrthonormalFrame7 o u frame)
    (hg5 : ∀ y ∈ u, ∀ i j : Fin 7,
      VectorField.mlieBracket I (frame i) (frame j) y =
        (1 / 6 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y) :
    (∀ y ∈ u, ∀ i j : Fin 7, VectorField.mlieBracket I (frame i) (frame j) y = 0) ∧
    (∀ y ∈ u, ∀ i j k : Fin 7,
      inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
        (frame k y) = 0) ∧
    (∀ y ∈ u, (CovariantDerivative.leviCivitaConnection I M).curvatureTensor y = 0) := by
  rcases (isLocalOrientedOrthonormalFrame7_def o u frame).1 hframe with ⟨hu, hcmd, horth, _⟩
  have hbr : ∀ y ∈ u, ∀ i j : Fin 7, VectorField.mlieBracket I (frame i) (frame j) y = 0 := by
    intro y hy
    have hcomp (s : Fin 7) :
        (fun i j : Fin 7 ↦ inner ℝ (VectorField.mlieBracket I (frame i) (frame j) y)
          (frame s y)) = 0 := by
      refine skew_eq_zero_of_tensorT_sixth _
        (fun i j ↦ by rw [VectorField.mlieBracket_swap_apply, inner_neg_left]) fun i j ↦ ?_
      rw [hg5 y hy i j, real_inner_smul_left, sum_inner]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_inner]; exact Finset.sum_congr rfl fun l _ ↦ real_inner_smul_left ..
    intro i j
    rw [tangent_eq_sum_orthonormal (fun s ↦ frame s y) (finrank_eq_seven_of_orientation o y)
      (horth y hy) (VectorField.mlieBracket I (frame i) (frame j) y)]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [congrFun (congrFun (hcomp s) i) j]
  have hconn : ∀ y ∈ u, ∀ i j k : Fin 7,
      inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
        (frame k y) = 0 := fun y hy i j k ↦ by
    have hk := two_inner_leviCivitaConnection_localOrthonormalFrame hu hy frame
      (fun r ↦ ((hcmd r).contMDiffAt (hu.mem_nhds hy)).mdifferentiableAt (by simp)) horth i j k
    rw [hbr y hy i j, hbr y hy i k, hbr y hy j k, inner_zero_left, inner_zero_left,
      inner_zero_left] at hk; linarith
  have hconn_vec : ∀ y ∈ u, ∀ i j : Fin 7,
      (CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y) = 0 := by
    intro y hy i j
    rw [tangent_eq_sum_orthonormal (fun k ↦ frame k y) (finrank_eq_seven_of_orientation o y)
      (horth y hy) ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hconn y hy i j k, zero_smul]
  refine ⟨hbr, hconn, fun x hx ↦ ?_⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  have hnhds : u ∈ 𝓝 x := hu.mem_nhds hx
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let F : Fin 7 → Π y : M, TangentSpace I y := fun i ↦ (ρ : M → ℝ) • frame i
  have hF_cmd (i : Fin 7) : CMDiff ∞ (T% (F i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hu hρ (hcmd i)
  have hF_ev (i : Fin 7) : F i =ᶠ[𝓝 x] frame i := by
    filter_upwards [ρ.eventuallyEq_one] with y hy; change ρ y • frame i y = _; simp [hy]
  have hcurv_basis (i j k : Fin 7) :
      cov.curvatureTensor x (frame i x) (frame j x) (frame k x) = 0 := by
    rw [← (hF_ev i).self_of_nhds, ← (hF_ev j).self_of_nhds, ← (hF_ev k).self_of_nhds,
      cov.curvatureTensor_apply x (hF_cmd i) (hF_cmd j) (hF_cmd k), cov.curvatureOperator_apply]
    have hcov0 (a b : Fin 7) : cov (fun y ↦ cov (F b) y (F a y)) x = 0 := by
      have hsec0 : (fun y ↦ cov (F b) y (F a y)) =ᶠ[𝓝 x] 0 := by
        obtain ⟨v, hv_sub, hv_open, hxv⟩ :=
          mem_nhds_iff.1 (Filter.inter_mem hnhds ρ.eventuallyEq_one)
        filter_upwards [hv_open.mem_nhds hxv] with y hy
        have hFeq : ∀ r : Fin 7, F r =ᶠ[𝓝 y] frame r := fun r ↦ by
          filter_upwards [hv_open.mem_nhds hy] with z hz
          change ρ z • frame r z = _; rw [(hv_sub hz).2, Pi.one_apply, one_smul]
        rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            ((hF_cmd b y).mdifferentiableAt (by simp))
            (((hcmd b).contMDiffAt (hu.mem_nhds (hv_sub hy).1)).mdifferentiableAt (by simp))
            Filter.univ_mem (hFeq b), (hFeq a).self_of_nhds, hconn_vec y (hv_sub hy).1 a b]; rfl
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((CovariantDerivative.contMDiff_apply cov (hF_cmd a) (hF_cmd b)) x).mdifferentiableAt
          (by simp)) (mdifferentiableAt_zeroSection ..) Filter.univ_mem hsec0]
      exact congrFun cov.zero x
    have hbr_x : VectorField.mlieBracket I (F i) (F j) x = 0 := by
      rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (hF_ev i) (hF_ev j)]; exact hbr x hx i j
    rw [hcov0 j k, hcov0 i k, hbr_x]; simp
  change cov.curvatureTensor x = 0; ext u₁ u₂ u₃
  have hdim := finrank_eq_seven_of_orientation o x
  rw [tangent_eq_sum_orthonormal (fun i ↦ frame i x) hdim (horth x hx) u₁,
    tangent_eq_sum_orthonormal (fun j ↦ frame j x) hdim (horth x hx) u₂,
    tangent_eq_sum_orthonormal (fun k ↦ frame k x) hdim (horth x hx) u₃]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    hcurv_basis, smul_zero, Finset.sum_const_zero]

/-- Any oriented Riemannian $7$-manifold satisfying literal `\ref{g5}` is Riemann-flat (`R = 0`). -/
theorem curvatureTensor_eq_zero_of_isLiteralASDInstantonManifold [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} (h : IsLiteralASDInstantonManifold o) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x = 0 := by
  obtain ⟨u, frame, hx, hframe, hg5⟩ := h x
  exact (mlieBracket_eq_zero_of_literal_g5 hframe hg5).2.2 x hx

/-- Disproof of the converse of literal Theorem `\ref{nko}` on curved `GHDomain`. -/
theorem not_isLiteralASDInstantonManifold_ghDomain :
    ¬ IsLiteralASDInstantonManifold ghOrientation := fun h ↦
  curvatureTensor_ghDomain_ne_zero (curvatureTensor_eq_zero_of_isLiteralASDInstantonManifold h 0)

/-- Stronger disproof: `GHDomain` fails literal Definition `\ref{g5}` for every orientation `o`. -/
theorem not_isLiteralASDInstantonManifold_ghDomain_all
    (o : Manifold.Orientation 𝓘(ℝ, V₇) GHDomain (Fin 7)) :
    ¬ IsLiteralASDInstantonManifold o := fun h ↦
  curvatureTensor_ghDomain_ne_zero (curvatureTensor_eq_zero_of_isLiteralASDInstantonManifold h 0)

end ErratumLiteralSixth

/-! ### 2. Erratum 2: Repaired `1/2` bracket equation vs. $G_2$-manifolds (`main.tex` L474–510) -/

section ErratumBracketEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Repaired bracket-equation predicate replacing `1/6` by `1/2` in `\eqref{g5}`:
$[E_i, E_j] = \frac{1}{2} \sum_{k,l} T_{ij}{}^{kl} [E_k, E_l]$. -/
def IsRepairedBracketASDManifold (o : Manifold.Orientation I M (Fin 7)) : Prop :=
  ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
    x ∈ u ∧ IsLocalOrientedOrthonormalFrame7 o u frame ∧
    ∀ y ∈ u, ∀ i j : Fin 7,
      VectorField.mlieBracket I (frame i) (frame j) y =
        (1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem isRepairedBracketASDManifold_def (o : Manifold.Orientation I M (Fin 7)) :
    IsRepairedBracketASDManifold o ↔
      ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
        x ∈ u ∧ IsLocalOrientedOrthonormalFrame7 o u frame ∧
        ∀ y ∈ u, ∀ i j : Fin 7,
          VectorField.mlieBracket I (frame i) (frame j) y =
            (1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
              paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y := Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise equivalence between the repaired `1/2` Lie-bracket equation and `SatisfiesPaperASDEqs`
for every frame index `s : Fin 7`. -/
theorem repairedBracket_eq_iff_satisfiesPaperASDEqs {y : M}
    (hdim : finrank ℝ E = 7) (frame : Fin 7 → Π z : M, TangentSpace I z)
    (horth : ∀ i j : Fin 7, inner ℝ (frame i y) (frame j y) = if i = j then 1 else 0) :
    (∀ i j : Fin 7, VectorField.mlieBracket I (frame i) (frame j) y =
      (1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
        paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y) ↔
    ∀ s : Fin 7, SatisfiesPaperASDEqs
      (fun i j ↦ inner ℝ (VectorField.mlieBracket I (frame i) (frame j) y) (frame s y)) := by
  have hinner (i j s : Fin 7) :
      inner ℝ ((1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
        paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y) (frame s y) =
      (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7, paperTensorT i j k l *
        inner ℝ (VectorField.mlieBracket I (frame k) (frame l) y) (frame s y) := by
    rw [real_inner_smul_left, sum_inner]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_inner]; exact Finset.sum_congr rfl fun l _ ↦ real_inner_smul_left ..
  constructor
  · intro h s
    refine (satisfiesPaperASDEqs_iff_tensorT_half _
      (fun i j ↦ by rw [VectorField.mlieBracket_swap_apply, inner_neg_left])).2 fun i j ↦ ?_
    rw [h i j, hinner]
  · intro h i j
    rw [tangent_eq_sum_orthonormal (fun s ↦ frame s y) hdim horth
      (VectorField.mlieBracket I (frame i) (frame j) y),
      tangent_eq_sum_orthonormal (fun s ↦ frame s y) hdim horth
        ((1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l • VectorField.mlieBracket I (frame k) (frame l) y)]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (· • frame s y) ?_
    rw [hinner]
    exact (satisfiesPaperASDEqs_iff_tensorT_half _
      (fun a b ↦ by rw [VectorField.mlieBracket_swap_apply, inner_neg_left])).1 (h s) i j

/-- Counterexample to the forward implication of Theorem `\ref{nko}` even with `1/6` repaired to
`1/2`: `Heis7` satisfies `IsRepairedBracketASDManifold heisOrientation` via `heisFrame`. -/
theorem isRepairedBracketASDManifold_heis7 : IsRepairedBracketASDManifold heisOrientation := by
  intro _; refine ⟨Set.univ, heisFrame, Set.mem_univ _, ?_, fun y _ ↦ ?_⟩
  · refine (isLocalOrientedOrthonormalFrame7_def heisOrientation Set.univ heisFrame).2
      ⟨isOpen_univ, fun i ↦ (contMDiff_heisFrame i).contMDiffOn,
        fun y _ i j ↦ inner_heisFrame y i j, fun y _ ↦ ?_⟩
    have hfeq : (fun i : Fin 7 ↦ heisFrame i y) =
        fun i : Fin 7 ↦ (heisCoframeIso y).symm (stdBasis7 i) := funext fun i ↦
      (heisCoframeIso y).injective <| by
        rw [LinearIsometryEquiv.apply_symm_apply, heisCoframeIso_apply, heisFrame_def,
          ContinuousLinearEquiv.apply_symm_apply, heisCoframeCLM_heisFrameCLM]
    rw [hfeq]; exact riemannianVolumeForm_eq_one_of_coframeIso (heisCoframeIso y)
      (heisCoframeIso_map_orientation y)
  · refine (repairedBracket_eq_iff_satisfiesPaperASDEqs (by simp) heisFrame
      (inner_heisFrame y)).2 fun s ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := heisBracketZ_satisfies_repaired_eqs s
    rw [satisfiesPaperASDEqs_def]; simp only [inner_mlieBracket_heisFrame]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7⟩

/-- Complete disproof of the forward implication of repaired bracket-level Theorem `\ref{nko}`:
`Heis7` satisfies `IsRepairedBracketASDManifold heisOrientation`, yet admits no parallel
$G_2$-structure for any orientation or smooth $3$-form. -/
theorem heis7_counterexample_repaired_nko :
    IsRepairedBracketASDManifold heisOrientation ∧
      ¬ ∃ (o : Manifold.Orientation 𝓘(ℝ, V₇) Heis7 (Fin 7))
        (φ : SmoothForm 𝓘(ℝ, V₇) Heis7 ℝ 3), IsParallelG2 o φ :=
  ⟨isRepairedBracketASDManifold_heis7, not_exists_isParallelG2_heis7⟩

/-- On curved `GHDomain`, the canonical parallel $G_2$-frame `ghFrame` fails the repaired `1/2`
Lie-bracket equation at every point (`0 ≠ -2 - (-1) = -1`), demonstrating that the spin connection
$\omega^j{}_k(E_i)$ rather than the anholonomy is the true geometric invariant. -/
theorem ghFrame_not_repairedBracketASD (x : GHDomain) :
    ¬ ∀ i j : Fin 7, VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame i) (ghFrame j) x =
      (1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
        paperTensorT i j k l • VectorField.mlieBracket 𝓘(ℝ, V₇) (ghFrame k) (ghFrame l) x := by
  intro h
  have h3 := ((satisfiesPaperASDEqs_def _).1
    ((repairedBracket_eq_iff_satisfiesPaperASDEqs (by simp) ghFrame
      (inner_ghFrame x)).1 h 3)).2.2.2.2.2.2
  simp only [inner_mlieBracket_ghFrame, ghBracketZ_def] at h3
  have hpos : 0 < (Real.sqrt (ghPotential x) ^ 3)⁻¹ :=
    inv_pos.2 (pow_pos (Real.sqrt_pos.2 (ghPotential_pos x)) 3)
  norm_num at h3; linarith

end ErratumBracketEquation

/-! ### 3. Cartan structural equation and sharp repaired Theorem `\ref{nko}`
(`main.tex` L308–310, L466–488, L912–915) -/

section CartanAndRepairedNKO

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Skew-symmetry of the Levi-Civita spin connection $\omega^k{}_{ij} = \langle \nabla_{E_i} E_j,
E_k \rangle$ in any smooth local orthonormal $7$-frame (`main.tex` `\eqref{lo}`, L468). -/
theorem spinConn_skew_localOrthonormalFrame {u : Set M} (hu : IsOpen u) {y : M} (hy : y ∈ u)
    (frame : Fin 7 → Π z : M, TangentSpace I z)
    (hmd : ∀ r : Fin 7, MDiffAt (T% (frame r)) y)
    (horth : ∀ z ∈ u, ∀ a b : Fin 7, inner ℝ (frame a z) (frame b z) = if a = b then 1 else 0)
    (i j k : Fin 7) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y)) (frame k y) +
      inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame k) y (frame i y)) (frame j y) =
    0 := by
  have h1 := two_inner_leviCivitaConnection_localOrthonormalFrame hu hy frame hmd horth i j k
  have h2 := two_inner_leviCivitaConnection_localOrthonormalFrame hu hy frame hmd horth i k j
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := frame k) (W := frame j) (x := y),
    inner_neg_left] at h2
  linarith

/-- Cartan first structural equation (`main.tex` `\eqref{lo}`, L468–488): for a smooth local
oriented orthonormal frame `{Eᵢ}` with dual $1$-forms `{Eˢ}` on `u ⊆ M`,
$(dE^s)(E_i, E_j) = -\langle [E_i, E_j], E_s \rangle = -(\omega^s{}_{ij} - \omega^s{}_{ji})$. -/
theorem cartan_first_structural_eq {o : Manifold.Orientation I M (Fin 7)}
    {u : Set M} {frame : Fin 7 → Π z : M, TangentSpace I z}
    (hframe : IsLocalOrientedOrthonormalFrame7 o u frame)
    (coframe : Fin 7 → SmoothForm I M ℝ 1)
    (hdual : ∀ y ∈ u, ∀ r s : Fin 7, (coframe r).1 y ![frame s y] = if r = s then 1 else 0)
    {y : M} (hy : y ∈ u) (i j s : Fin 7) :
    mextDeriv (coframe s).1 y ![frame i y, frame j y] =
      -inner ℝ (VectorField.mlieBracket I (frame i) (frame j) y) (frame s y) ∧
    mextDeriv (coframe s).1 y ![frame i y, frame j y] =
      -(inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
          (frame s y) -
        inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame i) y (frame j y))
          (frame s y)) := by
  rcases (isLocalOrientedOrthonormalFrame7_def o u frame).1 hframe with ⟨hu, hcmd, horth, _⟩
  have hmd (r : Fin 7) : MDiffAt (T% (frame r)) y :=
    ((hcmd r).contMDiffAt (hu.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd := SmoothForm.mextDeriv_apply_one (φ := coframe s) (hmd i) (hmd j)
  have hmv (a : Fin 7) (v : TangentSpace I y) :
      mvfderiv I (fun z ↦ (coframe s).1 z ![frame a z]) y v = 0 := by
    have hev : (fun z ↦ (coframe s).1 z ![frame a z]) =ᶠ[𝓝 y]
        fun _ ↦ if s = a then (1 : ℝ) else 0 := by
      filter_upwards [hu.mem_nhds hy] with z hz using hdual z hz s a
    rw [mvfderiv, hev.mfderiv_eq]; simp
  rw [hmv j, hmv i, sub_self, zero_sub] at hd
  have heval : (coframe s).1 y ![VectorField.mlieBracket I (frame i) (frame j) y] =
      inner ℝ (VectorField.mlieBracket I (frame i) (frame j) y) (frame s y) := by
    let L : TangentSpace I y →L[ℝ] ℝ := ((coframe s).1 y).toContinuousLinearMap ![0] 0
    have hL (w : TangentSpace I y) : L w = (coframe s).1 y ![w] := by
      change (coframe s).1 y (Function.update ![0] 0 w) = _
      congr 1; funext r; fin_cases r; rfl
    conv_lhs =>
      rw [← hL, tangent_eq_sum_orthonormal (fun r ↦ frame r y)
        (finrank_eq_seven_of_orientation o y) (horth y hy)
        (VectorField.mlieBracket I (frame i) (frame j) y)]
    rw [map_sum]; simp_rw [map_smul, smul_eq_mul, hL, hdual y hy s]
    rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [hr.symm]) (by simp)]; simp
  rw [heval] at hd
  have hk1 := two_inner_leviCivitaConnection_localOrthonormalFrame hu hy frame hmd horth i j s
  have hk2 := two_inner_leviCivitaConnection_localOrthonormalFrame hu hy frame hmd horth j i s
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := frame j) (W := frame i) (x := y),
    inner_neg_left] at hk2
  exact ⟨hd, by linarith⟩

/-- Sharp repaired Definition `\ref{g5}`: around every point there is a smooth local oriented
$G_2$-frame `{Eᵢ}` whose Levi-Civita spin connection $\omega_i(j, k) = \langle \nabla_{E_i} E_j,
E_k \rangle$ satisfies the anti-self-dual $U(1)$-instanton equations `\eqref{yu}`–`\eqref{yui}`. -/
def HasASDSpinConnG2Frames (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    Prop :=
  ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
    x ∈ u ∧ IsLocalG2Frame o φ u frame ∧
    ∀ y ∈ u, ∀ i : Fin 7, SatisfiesPaperASDEqs
      (fun j k ↦ inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
        (frame k y))

theorem hasASDSpinConnG2Frames_def (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) :
    HasASDSpinConnG2Frames o φ ↔
      ∀ x : M, ∃ (u : Set M) (frame : Fin 7 → Π y : M, TangentSpace I y),
        x ∈ u ∧ IsLocalG2Frame o φ u frame ∧
        ∀ y ∈ u, ∀ i : Fin 7, SatisfiesPaperASDEqs
          (fun j k ↦ inner ℝ ((CovariantDerivative.leviCivitaConnection I M)
            (frame j) y (frame i y)) (frame k y)) := Iff.rfl

/-- Pointwise/local repaired Theorem `\ref{nko}`: in any smooth local oriented $G_2$-frame `{Eᵢ}`
for `(o, φ)` on an open set `u ⊆ M`, `∇φ = 0` holds on `u` if and only if the Levi-Civita spin
connection $\omega_i(j, k) = \langle \nabla_{E_i} E_j, E_k \rangle$ satisfies
`SatisfiesPaperASDEqs` for every `i : Fin 7` and `y ∈ u`. -/
theorem isParallelG2_iff_spinConn_asd_on_frame [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} {u : Set M}
    {frame : Fin 7 → Π y : M, TangentSpace I y} (hframe : IsLocalG2Frame o φ u frame) :
    (∀ y ∈ u, ∀ (X Y Z W : Π z : M, TangentSpace I z),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
      covariantDerivForm3 (CovariantDerivative.leviCivitaConnection I M) φ X Y Z W y = 0) ↔
    (∀ y ∈ u, ∀ i : Fin 7, SatisfiesPaperASDEqs
      (fun j k ↦ inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
        (frame k y))) := by
  rcases (isLocalG2Frame_def o φ u frame).1 hframe with ⟨hlo, hφf⟩
  rcases (isLocalOrientedOrthonormalFrame7_def o u frame).1 hlo with ⟨hu, hcmd, horth, _⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hs1 (y : M) (hy : y ∈ u) (w₁ w₂ w₃ : TangentSpace I y) :
      φ.1 y ![w₁, w₂, w₃] = ∑ a : Fin 7, inner ℝ w₁ (frame a y) * φ.1 y ![frame a y, w₂, w₃] := by
    conv_lhs => rw [tangent_eq_sum_orthonormal (fun a ↦ frame a y)
      (finrank_eq_seven_of_orientation o y) (horth y hy) w₁]
    have hup (z : TangentSpace I y) : ![z, w₂, w₃] = Function.update ![w₁, w₂, w₃] 0 z := by
      funext r; fin_cases r <;> rfl
    rw [hup]; change (φ.1 y).toAlternatingMap (Function.update _ 0 _) = _
    rw [(φ.1 y).toAlternatingMap.map_update_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [(φ.1 y).toAlternatingMap.map_update_smul, ← hup]; rfl
  have hs2 (y : M) (hy : y ∈ u) (w₁ w₂ w₃ : TangentSpace I y) :
      φ.1 y ![w₁, w₂, w₃] = ∑ b : Fin 7, inner ℝ w₂ (frame b y) * φ.1 y ![w₁, frame b y, w₃] := by
    conv_lhs => rw [tangent_eq_sum_orthonormal (fun b ↦ frame b y)
      (finrank_eq_seven_of_orientation o y) (horth y hy) w₂]
    have hup (z : TangentSpace I y) : ![w₁, z, w₃] = Function.update ![w₁, w₂, w₃] 1 z := by
      funext r; fin_cases r <;> rfl
    rw [hup]; change (φ.1 y).toAlternatingMap (Function.update _ 1 _) = _
    rw [(φ.1 y).toAlternatingMap.map_update_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [(φ.1 y).toAlternatingMap.map_update_smul, ← hup]; rfl
  have hs3 (y : M) (hy : y ∈ u) (w₁ w₂ w₃ : TangentSpace I y) :
      φ.1 y ![w₁, w₂, w₃] = ∑ c : Fin 7, inner ℝ w₃ (frame c y) * φ.1 y ![w₁, w₂, frame c y] := by
    conv_lhs => rw [tangent_eq_sum_orthonormal (fun c ↦ frame c y)
      (finrank_eq_seven_of_orientation o y) (horth y hy) w₃]
    have hup (z : TangentSpace I y) : ![w₁, w₂, z] = Function.update ![w₁, w₂, w₃] 2 z := by
      funext r; fin_cases r <;> rfl
    rw [hup]; change (φ.1 y).toAlternatingMap (Function.update _ 2 _) = _
    rw [(φ.1 y).toAlternatingMap.map_update_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [(φ.1 y).toAlternatingMap.map_update_smul, ← hup]; rfl
  have heval3 (y : M) (hy : y ∈ u) (v₁ v₂ v₃ : TangentSpace I y) :
      φ.1 y ![v₁, v₂, v₃] = ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
        inner ℝ v₁ (frame a y) * inner ℝ v₂ (frame b y) * inner ℝ v₃ (frame c y) *
          paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
    rw [hs1 y hy]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hs2 y hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hs3 y hy, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hφf y hy a b c]; ring
  have hpoint (y : M) (hy : y ∈ u) :
      (∀ (X Y Z W : Π z : M, TangentSpace I z),
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        covariantDerivForm3 cov φ X Y Z W y = 0) ↔
      (∀ i : Fin 7, SatisfiesPaperASDEqs
        (fun j k ↦ inner ℝ (cov (frame j) y (frame i y)) (frame k y))) := by
    have hnhds : u ∈ 𝓝 y := hu.mem_nhds hy
    obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
    let F : Fin 7 → Π z : M, TangentSpace I z := fun r ↦ (ρ : M → ℝ) • frame r
    have hF_cmd (r : Fin 7) : CMDiff ∞ (T% (F r)) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hu hρ (hcmd r)
    have hF_ev (r : Fin 7) : F r =ᶠ[𝓝 y] frame r := by
      filter_upwards [ρ.eventuallyEq_one] with z hz; change ρ z • frame r z = _; simp [hz]
    have hmd_f (r : Fin 7) : MDiffAt (T% (frame r)) y :=
      ((hcmd r).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hcov_F (r : Fin 7) : cov (F r) y = cov (frame r) y :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hF_cmd r y).mdifferentiableAt (by simp)) (hmd_f r) Filter.univ_mem (hF_ev r)
    have hskew (i j k : Fin 7) :
        inner ℝ (cov (frame k) y (frame i y)) (frame j y) =
          -inner ℝ (cov (frame j) y (frame i y)) (frame k y) := by
      linarith [spinConn_skew_localOrthonormalFrame hu hy frame hmd_f horth i j k]
    constructor
    · intro h i
      refine (deriv_phi0_eq_zero_iff_satisfiesPaperASDEqs _ (hskew i)).1 fun a b c ↦ ?_
      have hz := h (F i) (F a) (F b) (F c) (hF_cmd i) (hF_cmd a) (hF_cmd b) (hF_cmd c)
      rw [covariantDerivForm3_def] at hz
      have hmv : mvfderiv I (fun z ↦ φ.1 z ![F a z, F b z, F c z]) y (F i y) = 0 := by
        have hev : (fun z ↦ φ.1 z ![F a z, F b z, F c z]) =ᶠ[𝓝 y]
            fun _ ↦ paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
          filter_upwards [hnhds, hF_ev a, hF_ev b, hF_ev c] with z hz ha hb hc
          rw [ha, hb, hc, hφf z hz a b c]
        rw [mvfderiv, hev.mfderiv_eq]; simp
      rw [hmv, hcov_F a, hcov_F b, hcov_F c, (hF_ev i).self_of_nhds, (hF_ev a).self_of_nhds,
        (hF_ev b).self_of_nhds, (hF_ev c).self_of_nhds,
        hs1 y hy (cov (frame a) y (frame i y)), hs2 y hy (frame a y) (cov (frame b) y (frame i y)),
        hs3 y hy (frame a y) (frame b y) (cov (frame c) y (frame i y))] at hz
      simp_rw [hφf y hy] at hz
      simp only [Finset.sum_add_distrib]; linarith
    · intro hasd X Y Z W _ hY hZ hW
      let c (U : Π z : M, TangentSpace I z) (r : Fin 7) (z : M) : ℝ := inner ℝ (U z) (F r z)
      have hc_cmd {U : Π z : M, TangentSpace I z} (hU : CMDiff ∞ (T% U)) (r : Fin 7) :
          ContMDiff I 𝓘(ℝ) ∞ (c U r) :=
        ContMDiff.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun z : M ↦ TangentSpace I z)
          hU (hF_cmd r)
      have hcov_U {U : Π z : M, TangentSpace I z} (hU : CMDiff ∞ (T% U)) (k : Fin 7) :
          inner ℝ (cov U y (X y)) (frame k y) = mvfderiv I (c U k) y (X y) +
            ∑ r : Fin 7, c U r y * inner ℝ (cov (frame r) y (X y)) (frame k y) := by
        let U' : Π z : M, TangentSpace I z := fun z ↦ ∑ r : Fin 7, c U r z • F r z
        have hevU : U =ᶠ[𝓝 y] U' := by
          filter_upwards [hnhds, ρ.eventuallyEq_one] with z hz hρz
          have hFz (r : Fin 7) : F r z = frame r z := by change ρ z • frame r z = _; simp [hρz]
          dsimp only [U', c]; simp_rw [hFz]
          exact tangent_eq_sum_orthonormal (fun r ↦ frame r z)
            (finrank_eq_seven_of_orientation o z) (horth z hz) (U z)
        have hsum_cmd (s : Finset (Fin 7)) :
            CMDiff ∞ (T% (fun z ↦ ∑ r ∈ s, (c U r • F r) z)) :=
          ContMDiff.sum_section fun r _ ↦ (hc_cmd hU r).smul_section (hF_cmd r)
        have hsum_cov (s : Finset (Fin 7)) :
            cov (fun z ↦ ∑ r ∈ s, (c U r • F r) z) y (X y) =
              ∑ r ∈ s, (c U r y • cov (F r) y (X y) + mvfderiv I (c U r) y (X y) • F r y) := by
          classical induction s using Finset.induction with
          | empty =>
            have h0 : (fun z : M ↦ ∑ r ∈ (∅ : Finset (Fin 7)), (c U r • F r) z) = 0 := by
              funext z; simp
            rw [h0, Finset.sum_empty]; simp [congrFun cov.zero y]
          | insert a s ha ih =>
            have hs1' : (fun z ↦ ∑ r ∈ insert a s, (c U r • F r) z) =
                (c U a • F a) + fun z ↦ ∑ r ∈ s, (c U r • F r) z := by
              funext z; exact Finset.sum_insert ha
            have hma : MDiffAt (T% (c U a • F a)) y :=
              (((hc_cmd hU a).smul_section (hF_cmd a)) y).mdifferentiableAt (by simp)
            have hms : MDiffAt (T% (fun z ↦ ∑ r ∈ s, (c U r • F r) z)) y :=
              (hsum_cmd s y).mdifferentiableAt (by simp)
            rw [hs1', Finset.sum_insert ha]
            have hadd := congrArg (fun L ↦ L (X y))
              (cov.isCovariantDerivativeOnUniv.add hma hms)
            have hleib := congrArg (fun L ↦ L (X y))
              (cov.isCovariantDerivativeOnUniv.leibniz ((hF_cmd a y).mdifferentiableAt (by simp))
                ((hc_cmd hU a y).mdifferentiableAt (by simp)))
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hadd hleib
            rw [hadd, hleib, ih]
        have hU'eq : cov U y (X y) = cov (fun z ↦ ∑ r : Fin 7, (c U r • F r) z) y (X y) :=
          congrArg (fun L ↦ L (X y)) (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            ((hU y).mdifferentiableAt (by simp))
            ((hsum_cmd Finset.univ y).mdifferentiableAt (by simp)) Filter.univ_mem hevU)
        rw [hU'eq, hsum_cov Finset.univ, sum_inner]
        simp only [inner_add_left, real_inner_smul_left, hcov_F, (hF_ev _).self_of_nhds, horth y hy,
          mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, add_comm]
      rw [covariantDerivForm3_def]
      have hmv_eq : mvfderiv I (fun z ↦ φ.1 z ![Y z, Z z, W z]) y (X y) =
          ∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            (mvfderiv I (c Y a) y (X y) * c Z b y * c W d y +
             c Y a y * mvfderiv I (c Z b) y (X y) * c W d y +
             c Y a y * c Z b y * mvfderiv I (c W d) y (X y)) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d] := by
        have hevφ : (fun z ↦ φ.1 z ![Y z, Z z, W z]) =ᶠ[𝓝 y] fun z ↦
            ∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
              (c Y a z * c Z b z * c W d z) *
                paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d] := by
          filter_upwards [hnhds, ρ.eventuallyEq_one] with z hz hρz
          have hFz (r : Fin 7) : F r z = frame r z := by change ρ z • frame r z = _; simp [hρz]
          simp only [c, hFz]; exact heval3 z hz (Y z) (Z z) (W z)
        rw [mvfderiv, hevφ.mfderiv_eq]
        change mvfderiv I (fun z ↦ ∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            (c Y a z * c Z b z * c W d z) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y (X y) = _
        have hmd_c {U : Π z : M, TangentSpace I z} (hU : CMDiff ∞ (T% U)) (r : Fin 7) :
            MDiffAt (c U r) y := ((hc_cmd hU r) y).mdifferentiableAt (by simp)
        have hterm (a b d : Fin 7) :
            mvfderiv I (fun z ↦ (c Y a z * c Z b z * c W d z) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y (X y) =
            (mvfderiv I (c Y a) y (X y) * c Z b y * c W d y +
             c Y a y * mvfderiv I (c Z b) y (X y) * c W d y +
             c Y a y * c Z b y * mvfderiv I (c W d) y (X y)) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d] := by
          have h1 := congrArg (fun L ↦ L (X y))
            (mvfderiv_mul (((hmd_c hY a).mul (hmd_c hZ b)).mul (hmd_c hW d))
              (mdifferentiableAt_const
                (c := paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d])))
          have h2 := congrArg (fun L ↦ L (X y))
            (mvfderiv_mul ((hmd_c hY a).mul (hmd_c hZ b)) (hmd_c hW d))
          have h3 := congrArg (fun L ↦ L (X y)) (mvfderiv_mul (hmd_c hY a) (hmd_c hZ b))
          change (mvfderiv I (((c Y a * c Z b) * c W d) *
            fun _ ↦ paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y) (X y) = _
          rw [h1]
          simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, mvfderiv_const,
            zero_apply, h2, h3]
          ring
        have hmd_sum (s : Finset (Fin 7)) {g : Fin 7 → M → ℝ}
            (hg : ∀ i ∈ s, MDiffAt (g i) y) : MDiffAt (fun z ↦ ∑ i ∈ s, g i z) y := by
          classical induction s using Finset.induction with
          | empty => simpa using (mdifferentiableAt_const (c := (0 : ℝ)))
          | insert r s hr ih =>
            have heq : (fun z ↦ ∑ i ∈ insert r s, g i z) = g r + fun z ↦ ∑ i ∈ s, g i z := by
              funext z; exact Finset.sum_insert hr
            rw [heq]
            exact (hg r (Finset.mem_insert_self r s)).add
              (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        have hmd_t (a b d : Fin 7) :
            MDiffAt (fun z ↦ c Y a z * c Z b z * c W d z *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y :=
          (((hmd_c hY a).mul (hmd_c hZ b)).mul (hmd_c hW d)).mul mdifferentiableAt_const
        have hmd_b (a b : Fin 7) :
            MDiffAt (fun z ↦ ∑ d : Fin 7, c Y a z * c Z b z * c W d z *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y :=
          hmd_sum Finset.univ fun d _ ↦ hmd_t a b d
        have hmd_a (a : Fin 7) :
            MDiffAt (fun z ↦ ∑ b : Fin 7, ∑ d : Fin 7, c Y a z * c Z b z * c W d z *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) y :=
          hmd_sum Finset.univ fun b _ ↦ hmd_b a b
        rw [mvfderiv_fun_sum (u := Finset.univ) fun a _ ↦ hmd_a a]
        simp only [sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mvfderiv_fun_sum (u := Finset.univ) fun b _ ↦ hmd_b a b]
        simp only [sum_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mvfderiv_fun_sum (u := Finset.univ) fun d _ ↦ hmd_t a b d]
        simp only [sum_apply]
        exact Finset.sum_congr rfl fun d _ ↦ hterm a b d
      have hc_eq (U : Π z : M, TangentSpace I z) (r : Fin 7) :
          inner ℝ (U y) (frame r y) = c U r y := by simp [c, (hF_ev r).self_of_nhds]
      rw [hmv_eq, heval3 y hy (cov Y y (X y)), heval3 y hy (Y y) (cov Z y (X y)),
        heval3 y hy (Y y) (Z y) (cov W y (X y))]
      simp_rw [hcov_U hY, hcov_U hZ, hcov_U hW, hc_eq]
      have hderiv_X (a b d : Fin 7) :
          ∑ k : Fin 7,
            (inner ℝ (cov (frame a) y (X y)) (frame k y) *
                paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 d] +
             inner ℝ (cov (frame b) y (X y)) (frame k y) *
                paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 d] +
             inner ℝ (cov (frame d) y (X y)) (frame k y) *
                paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k]) = 0 := by
        have hX := tangent_eq_sum_orthonormal (fun i ↦ frame i y)
          (finrank_eq_seven_of_orientation o y) (horth y hy) (X y)
        have hlin (r k : Fin 7) : inner ℝ (cov (frame r) y (X y)) (frame k y) =
            ∑ i : Fin 7, inner ℝ (X y) (frame i y) *
              inner ℝ (cov (frame r) y (frame i y)) (frame k y) := by
          conv_lhs => rw [hX]
          rw [map_sum, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, real_inner_smul_left]
        simp_rw [hlin, Finset.sum_mul, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 := (deriv_phi0_eq_zero_iff_satisfiesPaperASDEqs _ (hskew i)).2 (hasd i) a b d
        trans inner ℝ (X y) (frame i y) * ∑ k : Fin 7,
          (inner ℝ (cov (frame a) y (frame i y)) (frame k y) *
              paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 d] +
           inner ℝ (cov (frame b) y (frame i y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 d] +
           inner ℝ (cov (frame d) y (frame i y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k])
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        · rw [h0, mul_zero]
      have hsplit1 :
          (∑ k : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            (mvfderiv I (c Y k) y (X y) + ∑ a : Fin 7, c Y a y *
              inner ℝ (cov (frame a) y (X y)) (frame k y)) * c Z b y * c W d y *
              paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 d]) =
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            mvfderiv I (c Y a) y (X y) * c Z b y * c W d y *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) +
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame a) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 d]) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => enter [2, k, 2, b]; rw [Finset.sum_comm]
        conv_lhs => enter [2, k]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hsplit2 :
          (∑ a : Fin 7, ∑ k : Fin 7, ∑ d : Fin 7,
            c Y a y * (mvfderiv I (c Z k) y (X y) + ∑ b : Fin 7, c Z b y *
              inner ℝ (cov (frame b) y (X y)) (frame k y)) * c W d y *
              paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 d]) =
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            c Y a y * mvfderiv I (c Z b) y (X y) * c W d y *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) +
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame b) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 d]) := by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, k]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hsplit3 :
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ k : Fin 7,
            c Y a y * c Z b y * (mvfderiv I (c W k) y (X y) + ∑ d : Fin 7, c W d y *
              inner ℝ (cov (frame d) y (X y)) (frame k y)) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k]) =
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            c Y a y * c Z b y * mvfderiv I (c W d) y (X y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) +
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame d) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k]) := by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit1, hsplit2, hsplit3]
      have hcancel :
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            (mvfderiv I (c Y a) y (X y) * c Z b y * c W d y +
             c Y a y * mvfderiv I (c Z b) y (X y) * c W d y +
             c Y a y * c Z b y * mvfderiv I (c W d) y (X y)) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) -
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            mvfderiv I (c Y a) y (X y) * c Z b y * c W d y *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) -
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            c Y a y * mvfderiv I (c Z b) y (X y) * c W d y *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) -
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7,
            c Y a y * c Z b y * mvfderiv I (c W d) y (X y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 d]) = 0 := by
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      have hrem :
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame a) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 d]) +
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame b) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 d]) +
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ d : Fin 7, c Y a y * c Z b y * c W d y *
            ∑ k : Fin 7, inner ℝ (cov (frame d) y (X y)) (frame k y) *
              paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k]) = 0 := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun d _ ↦ by rw [hderiv_X a b d, mul_zero]
      linarith
  exact ⟨fun h y hy ↦ (hpoint y hy).1 (h y hy), fun h y hy ↦ (hpoint y hy).2 (h y hy)⟩

/-- Spinor $\mathfrak{g}_2$-Lie-subalgebra form of `isParallelG2_iff_spinConn_asd_on_frame`. -/
theorem isParallelG2_iff_spinConn_mem_g2LieSubalgebra_on_frame [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} {u : Set M}
    {frame : Fin 7 → Π y : M, TangentSpace I y} (hframe : IsLocalG2Frame o φ u frame) :
    (∀ y ∈ u, ∀ (X Y Z W : Π z : M, TangentSpace I z),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
      covariantDerivForm3 (CovariantDerivative.leviCivitaConnection I M) φ X Y Z W y = 0) ↔
    (∀ y ∈ u, ∀ i : Fin 7,
      ((1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7,
        (inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
          (frame k y) : ℂ) • spin7Sigma j k) ∈ g2LieSubalgebra) := by
  rcases (isLocalG2Frame_def o φ u frame).1 hframe with ⟨hlo, _⟩
  rcases (isLocalOrientedOrthonormalFrame7_def o u frame).1 hlo with ⟨hu, hcmd, horth, _⟩
  rw [isParallelG2_iff_spinConn_asd_on_frame hframe]
  refine forall₂_congr fun y hy ↦ forall_congr' fun i ↦
    spin7Sum_mem_g2LieSubalgebra_iff _ fun j k ↦ ?_
  have hmd (r : Fin 7) : MDiffAt (T% (frame r)) y :=
    ((hcmd r).contMDiffAt (hu.mem_nhds hy)).mdifferentiableAt (by simp)
  linarith [spinConn_skew_localOrthonormalFrame hu hy frame hmd horth i j k]

/-- Sufficiency direction of sharp repaired Theorem `\ref{nko}`: `HasASDSpinConnG2Frames o φ`
implies `IsParallelG2 o φ`. -/
theorem isParallelG2_of_hasASDSpinConnG2Frames [T2Space M] {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (h : HasASDSpinConnG2Frames o φ) : IsParallelG2 o φ := by
  rw [isParallelG2_def]
  refine ⟨(isG2Structure_def o φ).2 fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨u, frame, hx, hframe, _⟩ := h x; exact isG2Form_of_localG2Frame hframe hx
  · obtain ⟨u, frame, hx, hframe, hasd⟩ := h x
    exact (isParallelG2_iff_spinConn_asd_on_frame hframe).2 hasd x hx

/-- Necessity direction on any smooth local oriented $G_2$-frame: if `IsParallelG2 o φ`, every
smooth local $G_2$-frame satisfies `SatisfiesPaperASDEqs` (and `∈ g2LieSubalgebra`) for its
Levi-Civita spin connection. -/
theorem satisfiesPaperASDEqs_spinConn_of_isParallelG2 [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} (hφ : IsParallelG2 o φ)
    {u : Set M} {frame : Fin 7 → Π y : M, TangentSpace I y} (hframe : IsLocalG2Frame o φ u frame) :
    ∀ y ∈ u, ∀ i : Fin 7, SatisfiesPaperASDEqs
      (fun j k ↦ inner ℝ ((CovariantDerivative.leviCivitaConnection I M) (frame j) y (frame i y))
        (frame k y)) :=
  (isParallelG2_iff_spinConn_asd_on_frame hframe).1 fun y _ ↦ (isParallelG2_def o φ).1 hφ |>.2 y

/-- **Sharp Repaired Theorem `\ref{nko}`** (`main.tex` L308–310, L912–915): unconditionally on
every Hausdorff smooth oriented Riemannian $7$-manifold `(M, g, o)`, a smooth $3$-form `φ` defines
a parallel $G_2$-structure (`∇φ = 0`) if and only if around every point there is a smooth local
oriented $G_2$-frame whose Levi-Civita spin connection satisfies the ASD $U(1)$-instanton
equations `\eqref{yu}`–`\eqref{yui}`. -/
theorem isParallelG2_iff_hasASDSpinConnG2Frames [T2Space M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsParallelG2 o φ ↔ HasASDSpinConnG2Frames o φ := by
  refine ⟨fun hφ x ↦ ?_, isParallelG2_of_hasASDSpinConnG2Frames⟩
  obtain ⟨u, frame, hx, hframe⟩ := exists_local_g2Frame ((isParallelG2_def o φ).1 hφ).1 x
  exact ⟨u, frame, hx, hframe, satisfiesPaperASDEqs_spinConn_of_isParallelG2 hφ hframe⟩

/-- Alias for the sharp repaired characterization of parallel $G_2$-manifolds
(`main.tex` Theorem `\ref{nko}`). -/
theorem theorem_nko_repaired [T2Space M]
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) :
    IsParallelG2 o φ ↔ HasASDSpinConnG2Frames o φ :=
  isParallelG2_iff_hasASDSpinConnG2Frames o φ

/-- Non-degenerate curved instantiation of the repaired Theorem `\ref{nko}` on the Gibbons–Hawking
parallel $G_2$-manifold `GHDomain` (which has non-vanishing Riemann curvature at `0`). -/
theorem hasASDSpinConnG2Frames_ghDomain : HasASDSpinConnG2Frames ghOrientation ghG2Form :=
  (isParallelG2_iff_hasASDSpinConnG2Frames ghOrientation ghG2Form).1 isParallelG2_ghG2Form

end CartanAndRepairedNKO

end Papers.arxiv_2102_05578
end
end
