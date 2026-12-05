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

public import Papers.arxiv_2102_05578.Defs
public import Papers.arxiv_2102_05578.Spin7Dirac
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# $U(1)$-Yang–Mills Instantons, Tensor $T_{ij}^{kl}$, and $\mathfrak{g}_2$ Component Equations

Formalizes the $U(1)$-Yang–Mills instanton equation, the eigenvalue dichotomy, the explicit tensor
$T_{ij}^{kl}$, the seven anti-self-dual component equations, the $\mathfrak{g}_2$ Lie-subalgebra
bridge, and the pointwise algebraic obstruction to the literal `1/6` coefficient from Section 2
(`main.tex` L404–502, L513–583) of Hu–Zong (`arXiv:2102.05578v1`) under standard Lean axioms.

## Main declarations

- $U(1)$-Yang–Mills instanton equation & eigenvalue dichotomy (`\eqref{tr}`):
  `smoothForm_wedge_two_three_comm`, `hodgeStar_eq_smul_wedge_iff`,
  `mextDeriv_hodgeStar_eq_zero_of_closed_instantonEq`,
  `mextDeriv_hodgeStar_eq_zero_of_instantonEq`,
  `mextDeriv_hodgeStar_eq_zero_of_instantonEq_exact`, `instanton_eigenvalue_dichotomy`,
  `hodgeStar_eq_neg_half_wedge_iff_mem_lambdaTwo1`, `hodgeStar_eq_wedge_iff_mem_lambdaTwo2`.
- Explicit tensor $T_{ij}^{kl}$ (`\eqref{8}`), component equations (`\eqref{yu}`–`\eqref{yui}`),
  and $\mathfrak{g}_2$ bridge: `leviCivita7`, `paperTensorT`, `paperTensorT_eq_leviCivita`,
  `paperTensorT_contract_eq_wedgeStar`, `mem_paperLambdaTwo1_iff_tensorT`,
  `mem_paperLambdaTwo2_iff_tensorT`, `SatisfiesPaperASDEqs`,
  `satisfiesPaperASDEqs_iff_tensorT_half`, `deriv_phi0_eq_zero_iff_satisfiesPaperASDEqs`,
  `spin7Sum_mem_g2LieSubalgebra_iff`, `skew_eq_zero_of_tensorT_sixth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

/-! ### 1. $U(1)$-Yang–Mills instantons and eigenvalue dichotomy (`main.tex` L404–452) -/

section YangMillsInstanton

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On any smooth manifold, $2$-forms and $3$-forms commute under the wedge product. -/
theorem smoothForm_wedge_two_three_comm (F : SmoothForm I M ℝ 2) (φ : SmoothForm I M ℝ 3) :
    SmoothForm.wedge F φ = SmoothForm.wedge φ F := by
  apply Subtype.ext; funext x; ext v
  simpa [show (-1 : ℝ) ^ (2 * 3) = 1 by norm_num] using SmoothForm.wedge_comm F φ x v

/-- On an oriented Riemannian $7$-manifold, `⋆F = c • (F ∧ φ)` iff `F = c • ⋆(φ ∧ F)`. -/
theorem hodgeStar_eq_smul_wedge_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) (c : ℝ) :
    SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F = c • SmoothForm.wedge F φ ↔
      F = c • wedgeStarTwo o φ F := by
  have h25 (α : SmoothForm I M ℝ 2) :
      SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7)
        (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) α) = α := by
    rw [SmoothForm.hodgeStar_hodgeStar]; norm_num
  have h52 (β : SmoothForm I M ℝ 5) :
      SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7)
        (SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7) β) = β := by
    rw [SmoothForm.hodgeStar_hodgeStar]; norm_num
  constructor <;> intro h
  · have h' := congrArg (SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7)) h
    rw [h25, map_smul, smoothForm_wedge_two_three_comm, ← wedgeStarTwo_apply] at h'; exact h'
  · have h' := congrArg (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7)) h
    rw [map_smul, wedgeStarTwo_apply, h52, ← smoothForm_wedge_two_three_comm] at h'; exact h'

/-- Any closed $2$-form `F` satisfying `⋆F = c • (F ∧ φ)` with `dφ = 0` satisfies `d(⋆F) = 0`. -/
theorem mextDeriv_hodgeStar_eq_zero_of_closed_instantonEq
    (o : Manifold.Orientation I M (Fin 7)) {φ : SmoothForm I M ℝ 3} {F : SmoothForm I M ℝ 2}
    (hφ : mextDerivₗ I 3 φ = 0) (hF : mextDerivₗ I 2 F = 0) {c : ℝ}
    (hinst : SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F = c • SmoothForm.wedge F φ) :
    mextDerivₗ I 5 (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [hinst, map_smul]
  change c • mextDerivₗ I (2 + 3) (SmoothForm.wedge F φ) = 0
  rw [SmoothForm.mextDerivₗ_wedge, hF, hφ]; simp

/-- On flat $\mathbb{R}^7$, any closed $2$-form `F` satisfying `*_{g_0} F = c • (F ∧ φ₀)`
(`main.tex` `\eqref{tr}`) satisfies the $U(1)$-Yang–Mills equation `d(*_{g_0} F) = 0`. -/
theorem mextDeriv_hodgeStar_eq_zero_of_instantonEq
    {F : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 2} (hF : mextDerivₗ 𝓘(ℝ, V₇) 2 F = 0) {c : ℝ}
    (hinst : SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 2 + 5 = 7) F =
      c • SmoothForm.wedge F stdFlatG2Form) :
    mextDerivₗ 𝓘(ℝ, V₇) 5
      (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 2 + 5 = 7) F) = 0 :=
  mextDeriv_hodgeStar_eq_zero_of_closed_instantonEq stdFlatOrientation7
    ((isClosedG2Structure_def stdFlatOrientation7 stdFlatG2Form).1
      isClosedG2Structure_stdFlatG2Form).2 hF hinst

/-- Exact-curvature specialization of `mextDeriv_hodgeStar_eq_zero_of_instantonEq` for `F = dA`. -/
theorem mextDeriv_hodgeStar_eq_zero_of_instantonEq_exact
    (A : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 1) {c : ℝ}
    (hinst : SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 2 + 5 = 7)
        (mextDerivₗ 𝓘(ℝ, V₇) 1 A) =
      c • SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 A) stdFlatG2Form) :
    mextDerivₗ 𝓘(ℝ, V₇) 5
      (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 2 + 5 = 7)
        (mextDerivₗ 𝓘(ℝ, V₇) 1 A)) = 0 :=
  mextDeriv_hodgeStar_eq_zero_of_instantonEq
    ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (SmoothForm.isClosed_mextDerivₗ A)) hinst

/-- Eigenvalue dichotomy (`main.tex` L422–439): on any manifold with a $G_2$-structure `(o, φ)`,
a nonzero smooth $2$-form `F` satisfying `⋆F = c • (F ∧ φ)` forces `c = -1/2` or `c = 1`. -/
theorem instanton_eigenvalue_dichotomy {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) {F : SmoothForm I M ℝ 2} (hF : F ≠ 0)
    {c : ℝ} (heq : SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F = c • SmoothForm.wedge F φ) :
    c = -(1 / 2 : ℝ) ∨ c = 1 := by
  have hT := (hodgeStar_eq_smul_wedge_iff o φ F c).1 heq
  have hc0 : c ≠ 0 := by intro h0; subst h0; simp only [zero_smul] at hT; exact hF hT
  have hTF : wedgeStarTwo o φ F = c⁻¹ • F := by
    simpa [smul_smul, inv_mul_cancel₀ hc0] using congrArg (c⁻¹ • ·) hT.symm
  have hsq := wedgeStarTwo_sq hφ F
  rw [hTF, map_smul, hTF, smul_smul] at hsq
  have hzero : (c⁻¹ * c⁻¹ + c⁻¹ - 2) • F = 0 :=
    (show (c⁻¹ * c⁻¹ + c⁻¹ - 2) • F = (c⁻¹ * c⁻¹) • F - (-(c⁻¹ • F) + (2 : ℝ) • F) by
      module).trans (sub_eq_zero.2 hsq)
  have hpoly : c⁻¹ * c⁻¹ + c⁻¹ - 2 = 0 := (smul_eq_zero.1 hzero).resolve_right hF
  have hmul : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  rcases mul_eq_zero.1 (show (c⁻¹ + 2) * (c⁻¹ - 1) = 0 by linear_combination hpoly) with h1 | h2
  · left; rw [show c⁻¹ = -2 by linarith] at hmul; linarith
  · right; rw [show c⁻¹ = 1 by linarith] at hmul; linarith

/-- Self-dual $U(1)$-instanton characterization: `⋆F = -(1/2) • (F ∧ φ)` iff
`F ∈ lambdaTwo1 o φ`. -/
theorem hodgeStar_eq_neg_half_wedge_iff_mem_lambdaTwo1
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F = -(1 / 2 : ℝ) • SmoothForm.wedge F φ ↔
      F ∈ lambdaTwo1 o φ := by
  rw [hodgeStar_eq_smul_wedge_iff, mem_lambdaTwo1_iff]
  exact ⟨fun h ↦ by simpa [smul_smul] using congrArg ((-2 : ℝ) • ·) h.symm,
    fun h ↦ by simpa [smul_smul] using congrArg ((-(1 / 2 : ℝ)) • ·) h.symm⟩

/-- Anti-self-dual $U(1)$-instanton characterization: `⋆F = F ∧ φ` iff `F ∈ lambdaTwo2 o φ`. -/
theorem hodgeStar_eq_wedge_iff_mem_lambdaTwo2
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F = SmoothForm.wedge F φ ↔
      F ∈ lambdaTwo2 o φ := by
  have h1 := hodgeStar_eq_smul_wedge_iff o φ F 1
  rw [one_smul, one_smul] at h1; rw [h1, mem_lambdaTwo2_iff, eq_comm]

end YangMillsInstanton

/-! ### 2. Explicit tensor $T_{ij}^{kl}$, component equations, and $\mathfrak{g}_2$ bridge
(`main.tex` L441–452, L474–502, L513–583) -/

section TensorTAndASDEquations

attribute [local instance 100] LieRing.ofAssociativeRing

private def sign6Z (i : Fin 7) : ℤ := if i = 6 then -1 else 1

private def paperPhiZ (a b c : Fin 7) : ℤ :=
  det3Int 0 1 2 a b c + det3Int 0 3 4 a b c + det3Int 1 3 5 a b c + det3Int 2 3 6 a b c -
    det3Int 0 5 6 a b c + det3Int 1 4 6 a b c - det3Int 2 4 5 a b c

private def paperTensorTZ (i j k l : Fin 7) : ℤ :=
  -(sign6Z i * sign6Z j * sign6Z k * sign6Z l * g2QuadSign i j k l)

private lemma paperStdG2Form_apply_stdBasis7 (a b c : Fin 7) :
    paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] = (paperPhiZ a b c : ℝ) := by
  rw [paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three, paperPhiZ, Int.cast_add, Int.cast_sub]

private lemma paperStdG2DualForm_apply_stdBasis7 (a b c d : Fin 7) :
    paperStdG2DualForm ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] =
      (paperTensorTZ a b c d : ℝ) := by
  rw [paperStdG2DualForm_eq_neg_comp_flip, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let idx : Fin 4 → Fin 7 := ![a, b, c, d]
  let s : Fin 4 → ℝ := fun r ↦ (sign6Z (idx r) : ℝ)
  have harg : (fun r ↦ stdBasis7 (idx r)) = ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] :=
    funext fun r ↦ by fin_cases r <;> rfl
  have hcomp : paperFlip7.toLinearIsometry.toContinuousLinearMap ∘
      ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] = fun r ↦ s r • stdBasis7 (idx r) := by
    rw [← harg]; funext r; change paperFlip7 (stdBasis7 (idx r)) = s r • stdBasis7 (idx r)
    rw [paperFlip7_stdBasis7]; dsimp only [s, sign6Z]; split_ifs <;> simp
  rw [hcomp]
  change -(stdG2DualForm.toMultilinearMap (fun r ↦ s r • stdBasis7 (idx r))) = _
  rw [MultilinearMap.map_smul_univ, Fin.prod_univ_four]
  change -((s 0 * s 1 * s 2 * s 3) * stdG2DualForm (fun r ↦ stdBasis7 (idx r))) = _
  rw [harg, stdG2DualForm_apply_basis]
  simp only [paperTensorTZ, s, idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_neg, Int.cast_mul, mul_assoc]

/-- The $7$-dimensional Levi-Civita symbol $\varepsilon(f(0), \dots, f(6))$ via `stdVol7`. -/
def leviCivita7 (f : Fin 7 → Fin 7) : ℝ := stdVol7 (fun r ↦ stdBasis7 (f r))

theorem leviCivita7_def (f : Fin 7 → Fin 7) :
    leviCivita7 f = stdVol7 (fun r ↦ stdBasis7 (f r)) := leviCivita7.eq_def f

/-- The Levi-Civita symbol vanishes whenever two indices coincide. -/
theorem leviCivita7_of_not_injective {f : Fin 7 → Fin 7} (hf : ¬ Function.Injective f) :
    leviCivita7 f = 0 := by
  rw [leviCivita7_def]; simp only [Function.Injective, not_forall] at hf
  obtain ⟨a, b, hab, hne⟩ := hf
  exact stdVol7.map_eq_zero_of_eq (fun r ↦ stdBasis7 (f r)) (congrArg stdBasis7 hab) hne

/-- On a permutation `σ : Equiv.Perm (Fin 7)`, `leviCivita7 σ` equals the permutation sign. -/
theorem leviCivita7_perm (σ : Equiv.Perm (Fin 7)) : leviCivita7 σ = (Equiv.Perm.sign σ : ℝ) := by
  rw [leviCivita7_def]
  have h1 : stdVol7.toAlternatingMap (⇑stdBasis7) = 1 := by
    simpa [stdVol7_def] using
      stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm
  change stdVol7.toAlternatingMap (⇑stdBasis7 ∘ σ) = (Equiv.Perm.sign σ : ℝ)
  rw [stdVol7.toAlternatingMap.map_perm (⇑stdBasis7) σ, h1]; simp [Units.smul_def, zsmul_eq_mul]

/-- The explicit $G_2$ instanton tensor $T_{ij}{}^{kl} = (\star\varphi_0)(e_i, e_j, e_k, e_l)$
(`main.tex` `\eqref{8}`). -/
def paperTensorT (i j k l : Fin 7) : ℝ :=
  paperStdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l]

theorem paperTensorT_def (i j k l : Fin 7) :
    paperTensorT i j k l =
      paperStdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l] :=
  paperTensorT.eq_def i j k l

private lemma paperTensorT_eq_int (i j k l : Fin 7) :
    paperTensorT i j k l = (paperTensorTZ i j k l : ℝ) := by
  rw [paperTensorT_def, paperStdG2DualForm_apply_stdBasis7]

private lemma alternatingFormInner_stdBasisForm {k : ℕ} (f : Fin k → Fin 7) (α : Ω[k]) :
    alternatingFormInner V₇ k (stdBasisForm f) α = α (stdBasis7 ∘ f) := by
  rw [stdBasisForm_def]; obtain ⟨x, rfl⟩ := (alternatingFormEquiv V₇ k).surjective α
  rw [alternatingFormInner_alternatingFormEquiv, real_inner_comm]
  simpa only [LinearEquiv.symm_apply_apply] using
    inner_alternatingFormEquiv_symm_ιMulti (V := V₇) (alternatingFormEquiv V₇ k x) (stdBasis7 ∘ f)

private lemma stdVol7_stdBasis7 : stdOrientation7.volumeForm (⇑stdBasis7) = 1 := by
  simpa [_root_.Orientation.volumeFormL_apply] using
    stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm

private lemma stdBasisForm_seven_apply_stdBasis7 (f : Fin 7 → Fin 7) :
    stdBasisForm f (⇑stdBasis7) = leviCivita7 f := by
  by_cases hinj : Function.Injective f
  · let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    rw [show f = σ from rfl, leviCivita7_perm, stdBasisForm_def]
    have hperm : ιMulti ℝ 7 (⇑stdBasis7 ∘ ⇑σ) = (Equiv.Perm.sign σ : ℤ) • ιMulti ℝ 7 (⇑stdBasis7) :=
      (ιMulti ℝ 7).map_perm (⇑stdBasis7) σ
    rw [hperm, map_zsmul]
    change (Equiv.Perm.sign σ : ℤ) •
        (alternatingFormEquiv V₇ 7 (ιMulti ℝ 7 (⇑stdBasis7))) (⇑stdBasis7) = _
    rw [alternatingFormEquiv_ιMulti_apply]
    have hid : (Matrix.of fun i j : Fin 7 ↦ inner ℝ (stdBasis7 j) (stdBasis7 i)) = 1 := by
      ext i j; simp [Matrix.one_apply, orthonormal_iff_ite.1 stdBasis7.orthonormal, eq_comm]
    rw [hid, Matrix.det_one]; simp [zsmul_eq_mul]
  · rw [leviCivita7_of_not_injective hinj, stdBasisForm_def]
    simp only [Function.Injective, not_forall] at hinj; obtain ⟨a, b, hab, hne⟩ := hinj
    rw [(ιMulti ℝ 7).map_eq_zero_of_eq (⇑stdBasis7 ∘ f) (congrArg stdBasis7 hab) hne, map_zero]; rfl

private lemma eq_of_apply_stdBasis7_local {k : ℕ} {α β : Ω[k]}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → α (stdBasis7 ∘ f) = β (stdBasis7 ∘ f)) : α = β := by
  apply (alternatingFormEquiv V₇ k).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower k) fun s ↦ ?_
  have hs : stdBasis7.toBasis.exteriorPower k s =
      ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono

private lemma stdBasisForm_two_apply (a b i j : Fin 7) :
    stdBasisForm ![a, b] ![stdBasis7 i, stdBasis7 j] =
      (if a = i then 1 else 0) * (if b = j then 1 else 0) -
        (if a = j then 1 else 0) * (if b = i then 1 else 0) := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    orthonormal_iff_ite.1 stdBasis7.orthonormal]; ring

private lemma sum_skew_stdBasisForm_two (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ i j : Fin 7, Ω j i = -Ω i j) (i j : Fin 7) :
    ((1 / 2 : ℝ) • ∑ a : Fin 7, ∑ b : Fin 7, Ω a b • stdBasisForm ![a, b])
        ![stdBasis7 i, stdBasis7 j] = Ω i j := by
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    smul_eq_mul, stdBasisForm_two_apply, mul_sub, Finset.sum_sub_distrib]
  have hsum (u v : Fin 7) :
      (∑ a : Fin 7, ∑ b : Fin 7, Ω a b * ((if a = u then (1 : ℝ) else 0) *
        (if b = v then 1 else 0))) = Ω u v := by
    rw [Finset.sum_eq_single u (fun a _ ha ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  rw [hsum i j, hsum j i, hskew i j]; ring

private lemma twoForm_eq_half_sum_stdBasisForm (F : Ω[2]) :
    F = (1 / 2 : ℝ) • ∑ k : Fin 7, ∑ l : Fin 7,
      F ![stdBasis7 k, stdBasis7 l] • stdBasisForm ![k, l] := by
  refine eq_of_apply_stdBasis7_local fun f _ ↦ ?_
  rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1)] by funext r; fin_cases r <;> rfl]
  symm
  refine sum_skew_stdBasisForm_two (fun a b ↦ F ![stdBasis7 a, stdBasis7 b]) (fun a b ↦ ?_) _ _
  have hs := F.map_swap ![stdBasis7 a, stdBasis7 b] (by decide : (0 : Fin 2) ≠ 1)
  rwa [show ![stdBasis7 a, stdBasis7 b] ∘ Equiv.swap (0 : Fin 2) 1 = ![stdBasis7 b, stdBasis7 a] by
    funext r; fin_cases r <;> rfl] at hs

private lemma det3Int_cast_eq (a b c u v w : Fin 7) :
    (det3Int a b c u v w : ℝ) =
      let δ : Fin 7 → Fin 7 → ℝ := fun x y ↦ if x = y then 1 else 0
      δ a u * (δ b v * δ c w - δ b w * δ c v) - δ b u * (δ a v * δ c w - δ a w * δ c v) +
      δ c u * (δ a v * δ b w - δ a w * δ b v) := by
  simp only [det3Int_def, det2Int_def, kDelta_def, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ite, Int.cast_one, Int.cast_zero]; ring

private lemma six_mul_stdBasisForm_three (a b c : Fin 7) :
    (6 : ℝ) • stdBasisForm ![a, b, c] =
      ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
        (det3Int a b c p q r : ℝ) • stdBasisForm ![p, q, r] := by
  refine eq_of_apply_stdBasis7_local fun f _ ↦ ?_
  rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] by
    funext s; fin_cases s <;> rfl]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    smul_eq_mul, stdBasisForm_apply_three]
  let δ : Fin 7 → Fin 7 → ℝ := fun x y ↦ if x = y then 1 else 0
  have hperm (u v w : Fin 7) (s : ℝ) :
      (∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
        s * ((det3Int a b c p q r : ℝ) * (δ p u * δ q v * δ r w))) =
        s * (det3Int a b c u v w : ℝ) := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single u (fun p _ hp ↦ by simp [δ, hp]) (by simp),
      Finset.sum_eq_single v (fun q _ hq ↦ by simp [δ, hq]) (by simp),
      Finset.sum_eq_single w (fun r _ hr ↦ by simp [δ, hr]) (by simp)]; simp [δ]
  have hre (p q r : Fin 7) : (det3Int a b c p q r : ℝ) * (det3Int p q r (f 0) (f 1) (f 2) : ℝ) =
      (1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 0) * δ q (f 1) * δ r (f 2))) +
      (-1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 0) * δ q (f 2) * δ r (f 1))) +
      (-1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 1) * δ q (f 0) * δ r (f 2))) +
      (1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 1) * δ q (f 2) * δ r (f 0))) +
      (1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 2) * δ q (f 0) * δ r (f 1))) +
      (-1 : ℝ) * ((det3Int a b c p q r : ℝ) * (δ p (f 2) * δ q (f 1) * δ r (f 0))) := by
    rw [det3Int_cast_eq p q r (f 0) (f 1) (f 2)]; dsimp only [δ]; ring
  simp_rw [hre, Finset.sum_add_distrib, hperm]; simp only [det3Int_cast_eq]; ring

private lemma paperStdG2Form_eq_sixth_sum_stdBasisForm :
    paperStdG2Form = (1 / 6 : ℝ) • ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
      paperStdG2Form ![stdBasis7 p, stdBasis7 q, stdBasis7 r] • stdBasisForm ![p, q, r] := by
  have h6 : (6 : ℝ) • paperStdG2Form = ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
      paperStdG2Form ![stdBasis7 p, stdBasis7 q, stdBasis7 r] • stdBasisForm ![p, q, r] := by
    conv_lhs => rw [paperStdG2Form_eq]
    simp only [smul_add, smul_sub, six_mul_stdBasisForm_three, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ congrArg (· • _) ?_
    rw [paperStdG2Form_apply_stdBasis7]; simp [paperPhiZ]
  rw [← h6, smul_smul]; norm_num

private lemma stdBasisForm_four_wedge_paperStdG2Form (i j k l : Fin 7) :
    ((stdBasisForm ![i, j, k, l]).wedge paperStdG2Form) (⇑stdBasis7) = paperTensorT i j k l := by
  have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 4 + 3 = finrank ℝ V₇)
    (stdBasisForm ![i, j, k, l]) paperStdG2DualForm (⇑stdBasis7)
  rw [formHodgeStar_paperStdG2DualForm, alternatingFormInner_stdBasisForm,
    show stdBasis7 ∘ ![i, j, k, l] = ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l] by
      funext s; fin_cases s <;> rfl, ← paperTensorT_def] at hw
  have hvol : stdOrientation7.volumeForm (⇑stdBasis7 ∘ finCongr (by simp)) = 1 := by
    simpa using stdVol7_stdBasis7
  rwa [hvol, mul_one] at hw

/-- Explicit Levi-Civita formula `\eqref{8}` (`main.tex` L450):
$T_{ij}{}^{kl} = \frac{1}{6} \sum_{p,q,r} \varepsilon_{ijklpqr} (\varphi_0)_{pqr}$. -/
theorem paperTensorT_eq_leviCivita (i j k l : Fin 7) :
    paperTensorT i j k l =
      (1 / 6 : ℝ) * ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
        leviCivita7 ![i, j, k, l, p, q, r] *
          paperStdG2Form ![stdBasis7 p, stdBasis7 q, stdBasis7 r] := by
  rw [← stdBasisForm_four_wedge_paperStdG2Form i j k l]
  conv_lhs => rw [paperStdG2Form_eq_sixth_sum_stdBasisForm]
  rw [ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  have hlin (s : Finset (Fin 7)) (g : Fin 7 → Ω[3]) :
      ((stdBasisForm ![i, j, k, l]).wedge (∑ x ∈ s, g x)) (⇑stdBasis7) =
        ∑ x ∈ s, ((stdBasisForm ![i, j, k, l]).wedge (g x)) (⇑stdBasis7) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : Ω[3]),
        ContinuousAlternatingMap.wedge_smul_right, zero_smul]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.add_apply, ih]
  rw [hlin]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hlin]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hlin]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    stdBasisForm_wedge,
    show Fin.append ![i, j, k, l] ![p, q, r] = ![i, j, k, l, p, q, r] by
      funext s; fin_cases s <;> rfl,
    stdBasisForm_seven_apply_stdBasis7, mul_comm]

/-- Contraction of a $2$-form `F` with $T_{ij}{}^{kl}$ equals `paperWedgeStarTwo F`:
$\frac{1}{2} \sum_{k,l} T_{ij}{}^{kl} F_{kl} = (\star(\varphi_0 \wedge F))_{ij}$. -/
theorem paperTensorT_contract_eq_wedgeStar (F : Ω[2]) (i j : Fin 7) :
    (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7,
        paperTensorT i j k l * F ![stdBasis7 k, stdBasis7 l] =
      (paperWedgeStarTwo F) ![stdBasis7 i, stdBasis7 j] := by
  have hbasis (a b : Fin 7) :
      (paperWedgeStarTwo (stdBasisForm ![a, b])) ![stdBasis7 i, stdBasis7 j] =
        paperTensorT i j a b := by
    have h1 : (paperWedgeStarTwo (stdBasisForm ![a, b])) ![stdBasis7 i, stdBasis7 j] =
        alternatingFormInner V₇ 2 (stdBasisForm ![i, j])
          (paperWedgeStarTwo (stdBasisForm ![a, b])) := by
      rw [alternatingFormInner_stdBasisForm]; congr 1; funext r; fin_cases r <;> rfl
    have h2 : alternatingFormInner V₇ 2 (stdBasisForm ![i, j])
          (paperWedgeStarTwo (stdBasisForm ![a, b])) =
        ((stdBasisForm ![i, j]).wedge
          (paperStdG2Form.wedge (stdBasisForm ![a, b]))) (⇑stdBasis7) := by
      have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 2 + 5 = finrank ℝ V₇)
        (stdBasisForm ![i, j]) (paperWedgeStarTwo (stdBasisForm ![a, b])) (⇑stdBasis7)
      rw [paperWedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp),
        ← paperWedgeStarTwo_apply,
        show stdOrientation7.volumeForm (⇑stdBasis7 ∘ finCongr (by simp)) = 1 by
          simpa using stdVol7_stdBasis7, mul_one] at hw
      exact hw.symm
    have h3 : ((stdBasisForm ![i, j]).wedge (paperStdG2Form.wedge (stdBasisForm ![a, b])))
          (⇑stdBasis7) = ((stdBasisForm ![i, j, a, b]).wedge paperStdG2Form) (⇑stdBasis7) := by
      have ha1 := ContinuousAlternatingMap.wedge_assoc (stdBasisForm ![i, j]) paperStdG2Form
        (stdBasisForm ![a, b]) (⇑stdBasis7)
      have hc23 : (stdBasisForm ![i, j]).wedge paperStdG2Form =
          paperStdG2Form.wedge (stdBasisForm ![i, j]) := by
        ext v; simpa [show (-1 : ℝ) ^ (2 * 3) = 1 by norm_num] using
          (stdBasisForm ![i, j]).wedge_comm paperStdG2Form v
      have ha2 := ContinuousAlternatingMap.wedge_assoc paperStdG2Form (stdBasisForm ![i, j])
        (stdBasisForm ![a, b]) (⇑stdBasis7)
      have h4 :
          (stdBasisForm ![i, j]).wedge (stdBasisForm ![a, b]) = stdBasisForm ![i, j, a, b] := by
        rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl
      have hc34 : (paperStdG2Form.wedge (stdBasisForm ![i, j, a, b])) (⇑stdBasis7) =
          ((stdBasisForm ![i, j, a, b]).wedge paperStdG2Form) (⇑stdBasis7) := by
        simpa [show (-1 : ℝ) ^ (3 * 4) = 1 by norm_num] using
          paperStdG2Form.wedge_comm (stdBasisForm ![i, j, a, b]) (⇑stdBasis7)
      rw [show (⇑stdBasis7 ∘ Fin.cast (by omega : 2 + (3 + 2) = 2 + 3 + 2)) = ⇑stdBasis7 from
        funext fun _ ↦ rfl] at ha1
      rw [show (⇑stdBasis7 ∘ Fin.cast (by omega : 3 + (2 + 2) = 3 + 2 + 2)) = ⇑stdBasis7 from
        funext fun _ ↦ rfl] at ha2
      rw [← ha1, hc23, ha2, h4, hc34]
    rw [h1, h2, h3, stdBasisForm_four_wedge_paperStdG2Form]
  conv_rhs => rw [twoForm_eq_half_sum_stdBasisForm F]
  rw [map_smul, map_sum]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    map_sum, map_smul, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hbasis k l, mul_comm]

/-- Self-dual $2$-form component characterization (`main.tex` L444):
`F ∈ Λ²_{(1)}` iff $F_{ij} = -\frac{1}{4} \sum_{k,l} T_{ij}{}^{kl} F_{kl}$ for all $i, j$. -/
theorem mem_paperLambdaTwo1_iff_tensorT (F : Ω[2]) :
    F ∈ paperLambdaTwo1 ↔
      ∀ i j : Fin 7, F ![stdBasis7 i, stdBasis7 j] =
        -(1 / 4 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l * F ![stdBasis7 k, stdBasis7 l] := by
  rw [mem_paperLambdaTwo1_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ eq_of_apply_stdBasis7_local fun f _ ↦ ?_⟩
  · have hij := congrArg (fun α : Ω[2] ↦ α ![stdBasis7 i, stdBasis7 j]) h
    rw [← paperTensorT_contract_eq_wedgeStar] at hij
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hij; linarith
  · rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1)] by funext r; fin_cases r <;> rfl,
      ← paperTensorT_contract_eq_wedgeStar]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; linarith [h (f 0) (f 1)]

/-- Anti-self-dual $2$-form component characterization (`main.tex` L445):
`F ∈ Λ²_{(2)}` iff $F_{ij} = \frac{1}{2} \sum_{k,l} T_{ij}{}^{kl} F_{kl}$ for all $i, j$. -/
theorem mem_paperLambdaTwo2_iff_tensorT (F : Ω[2]) :
    F ∈ paperLambdaTwo2 ↔
      ∀ i j : Fin 7, F ![stdBasis7 i, stdBasis7 j] =
        (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7,
          paperTensorT i j k l * F ![stdBasis7 k, stdBasis7 l] := by
  rw [mem_paperLambdaTwo2_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ eq_of_apply_stdBasis7_local fun f _ ↦ ?_⟩
  · have hij := congrArg (fun α : Ω[2] ↦ α ![stdBasis7 i, stdBasis7 j]) h
    rw [← paperTensorT_contract_eq_wedgeStar] at hij; exact hij.symm
  · rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1)] by funext r; fin_cases r <;> rfl,
      ← paperTensorT_contract_eq_wedgeStar]
    exact (h (f 0) (f 1)).symm

/-- The seven explicit anti-self-dual $G_2$-instanton component equations (`main.tex`
`\eqref{yu}`–`\eqref{yui}`, `0`-indexed `0..6`). -/
def SatisfiesPaperASDEqs (Ω : Fin 7 → Fin 7 → ℝ) : Prop :=
  Ω 0 1 = Ω 4 5 - Ω 3 6 ∧ Ω 0 2 = Ω 4 6 + Ω 3 5 ∧ Ω 0 3 = -Ω 2 5 + Ω 1 6 ∧
  Ω 0 4 = -Ω 2 6 - Ω 1 5 ∧ Ω 0 5 = Ω 1 4 + Ω 2 3 ∧ Ω 0 6 = Ω 2 4 - Ω 1 3 ∧
  Ω 1 2 = Ω 5 6 - Ω 3 4

theorem satisfiesPaperASDEqs_def (Ω : Fin 7 → Fin 7 → ℝ) :
    SatisfiesPaperASDEqs Ω ↔
      Ω 0 1 = Ω 4 5 - Ω 3 6 ∧ Ω 0 2 = Ω 4 6 + Ω 3 5 ∧ Ω 0 3 = -Ω 2 5 + Ω 1 6 ∧
      Ω 0 4 = -Ω 2 6 - Ω 1 5 ∧ Ω 0 5 = Ω 1 4 + Ω 2 3 ∧ Ω 0 6 = Ω 2 4 - Ω 1 3 ∧
      Ω 1 2 = Ω 5 6 - Ω 3 4 := Iff.rfl

private def skewElemZ (a b i j : Fin 7) : ℤ :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

private def g2SkewBasisZ (m : Fin 14) (i j : Fin 7) : ℤ :=
  match m with
  | 0  => skewElemZ 4 5 i j + skewElemZ 0 1 i j | 1  => skewElemZ 3 6 i j - skewElemZ 0 1 i j
  | 2  => skewElemZ 4 6 i j + skewElemZ 0 2 i j | 3  => skewElemZ 3 5 i j + skewElemZ 0 2 i j
  | 4  => skewElemZ 2 5 i j - skewElemZ 0 3 i j | 5  => skewElemZ 1 6 i j + skewElemZ 0 3 i j
  | 6  => skewElemZ 2 6 i j - skewElemZ 0 4 i j | 7  => skewElemZ 1 5 i j - skewElemZ 0 4 i j
  | 8  => skewElemZ 1 4 i j + skewElemZ 0 5 i j | 9  => skewElemZ 2 3 i j + skewElemZ 0 5 i j
  | 10 => skewElemZ 2 4 i j + skewElemZ 0 6 i j | 11 => skewElemZ 1 3 i j - skewElemZ 0 6 i j
  | 12 => skewElemZ 5 6 i j + skewElemZ 1 2 i j | 13 => skewElemZ 3 4 i j - skewElemZ 1 2 i j

private def g2Coeff (Ω : Fin 7 → Fin 7 → ℝ) : Fin 14 → ℝ :=
  ![Ω 4 5, Ω 3 6, Ω 4 6, Ω 3 5, Ω 2 5, Ω 1 6, Ω 2 6,
    Ω 1 5, Ω 1 4, Ω 2 3, Ω 2 4, Ω 1 3, Ω 5 6, Ω 3 4]

private lemma sum_fin14 (f : Fin 14 → ℝ) :
    ∑ m : Fin 14, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have h : (Finset.univ : Finset (Fin 14)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma skew_eq_sum_g2SkewBasisZ (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ i j : Fin 7, Ω j i = -Ω i j) (hasd : SatisfiesPaperASDEqs Ω) (i j : Fin 7) :
    Ω i j = ∑ m : Fin 14, g2Coeff Ω m * (g2SkewBasisZ m i j : ℝ) := by
  rcases hasd with ⟨h01, h02, h03, h04, h05, h06, h12⟩
  have hdiag (a : Fin 7) : Ω a a = 0 := by linarith [hskew a a]
  rw [sum_fin14]
  fin_cases i <;> fin_cases j <;>
    simp only [g2Coeff, g2SkewBasisZ, skewElemZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, ite_true, ite_false, Int.cast_zero, Int.cast_one,
      Int.cast_neg, neg_neg, add_zero, sub_zero, zero_sub, zero_add, mul_zero, mul_one,
      mul_neg] <;>
    linarith [hskew 0 1, hskew 0 2, hskew 0 3, hskew 0 4, hskew 0 5, hskew 0 6, hskew 1 2,
      hskew 1 3, hskew 1 4, hskew 1 5, hskew 1 6, hskew 2 3, hskew 2 4, hskew 2 5, hskew 2 6,
      hskew 3 4, hskew 3 5, hskew 3 6, hskew 4 5, hskew 4 6, hskew 5 6, hdiag 0, hdiag 1,
      hdiag 2, hdiag 3, hdiag 4, hdiag 5, hdiag 6]

private lemma g2SkewBasisZ_tensorT_half (m : Fin 14) (i j : Fin 7) :
    2 * g2SkewBasisZ m i j =
      ∑ k : Fin 7, ∑ l : Fin 7, paperTensorTZ i j k l * g2SkewBasisZ m k l := by
  decide +revert

private lemma paperTensorT_half_eval_row (Ω : Fin 7 → Fin 7 → ℝ) (i j k₁ l₁ k₂ l₂ : Fin 7)
    (s₁ s₂ : ℤ) (hskew : ∀ a b : Fin 7, Ω b a = -Ω a b)
    (htab : ∀ k l : Fin 7, paperTensorTZ i j k l =
      s₁ * skewElemZ k₁ l₁ k l + s₂ * skewElemZ k₂ l₂ k l) :
    (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7, paperTensorT i j k l * Ω k l =
      (s₁ : ℝ) * Ω k₁ l₁ + (s₂ : ℝ) * Ω k₂ l₂ := by
  have hsum (u v : Fin 7) :
      (∑ k : Fin 7, ∑ l : Fin 7, (skewElemZ u v k l : ℝ) * Ω k l) = 2 * Ω u v := by
    simp only [skewElemZ, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
      Finset.sum_sub_distrib]
    have hs (a b : Fin 7) :
        (∑ k : Fin 7, ∑ l : Fin 7, (if k = a ∧ l = b then (1 : ℝ) else 0) * Ω k l) = Ω a b := by
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk]) (by simp),
        Finset.sum_eq_single b (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
    rw [hs u v, hs v u, hskew u v]; ring
  simp_rw [paperTensorT_eq_int, htab, Int.cast_add, Int.cast_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, hsum]; ring

/-- Equivalence of the seven component equations `\eqref{yu}`–`\eqref{yui}` and
$\Omega_{ij} = \frac{1}{2} \sum_{k,l} T_{ij}{}^{kl} \Omega_{kl}$ for skew-symmetric `Ω`. -/
theorem satisfiesPaperASDEqs_iff_tensorT_half (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ i j : Fin 7, Ω j i = -Ω i j) :
    SatisfiesPaperASDEqs Ω ↔
      ∀ i j : Fin 7, Ω i j =
        (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7, paperTensorT i j k l * Ω k l := by
  constructor
  · intro hasd i j; rw [skew_eq_sum_g2SkewBasisZ Ω hskew hasd i j]
    have hR : (1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7, paperTensorT i j k l * Ω k l =
        ∑ m : Fin 14, g2Coeff Ω m * ((1 / 2 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7,
          (paperTensorTZ i j k l : ℝ) * (g2SkewBasisZ m k l : ℝ)) := by
      simp_rw [skew_eq_sum_g2SkewBasisZ Ω hskew hasd, paperTensorT_eq_int, Finset.mul_sum]
      trans ∑ k : Fin 7, ∑ m : Fin 14, ∑ l : Fin 7,
        (1 / 2 : ℝ) * ((paperTensorTZ i j k l : ℝ) * (g2Coeff Ω m * (g2SkewBasisZ m k l : ℝ)))
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hR]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hz : ((2 * g2SkewBasisZ m i j : ℤ) : ℝ) =
        ((∑ k : Fin 7, ∑ l : Fin 7, paperTensorTZ i j k l * g2SkewBasisZ m k l : ℤ) : ℝ) :=
      congrArg Int.cast (g2SkewBasisZ_tensorT_half m i j)
    push_cast at hz; congr 1; linarith
  · intro h
    have e01 := paperTensorT_half_eval_row Ω 0 1 4 5 3 6 1 (-1) hskew (by decide)
    have e02 := paperTensorT_half_eval_row Ω 0 2 4 6 3 5 1 1 hskew (by decide)
    have e03 := paperTensorT_half_eval_row Ω 0 3 2 5 1 6 (-1) 1 hskew (by decide)
    have e04 := paperTensorT_half_eval_row Ω 0 4 2 6 1 5 (-1) (-1) hskew (by decide)
    have e05 := paperTensorT_half_eval_row Ω 0 5 1 4 2 3 1 1 hskew (by decide)
    have e06 := paperTensorT_half_eval_row Ω 0 6 2 4 1 3 1 (-1) hskew (by decide)
    have e12 := paperTensorT_half_eval_row Ω 1 2 5 6 3 4 1 (-1) hskew (by decide)
    norm_num at e01 e02 e03 e04 e05 e06 e12
    exact ⟨by linarith [h 0 1, e01], by linarith [h 0 2, e02], by linarith [h 0 3, e03],
      by linarith [h 0 4, e04], by linarith [h 0 5, e05], by linarith [h 0 6, e06],
      by linarith [h 1 2, e12]⟩

private lemma g2SkewBasisZ_deriv_phiZ (m : Fin 14) (a b c : Fin 7) :
    ∑ k : Fin 7, (g2SkewBasisZ m a k * paperPhiZ k b c +
      g2SkewBasisZ m b k * paperPhiZ a k c + g2SkewBasisZ m c k * paperPhiZ a b k) = 0 := by
  decide +revert

/-- Lie-algebra characterization of $\mathfrak{g}_2 \subset \mathfrak{so}(7)$: a skew-symmetric
array `A` annihilates `paperStdG2Form` as a derivation iff it satisfies
`\eqref{yu}`–`\eqref{yui}`. -/
theorem deriv_phi0_eq_zero_iff_satisfiesPaperASDEqs (A : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ j k : Fin 7, A k j = -A j k) :
    (∀ a b c : Fin 7, ∑ k : Fin 7,
      (A a k * paperStdG2Form ![stdBasis7 k, stdBasis7 b, stdBasis7 c] +
       A b k * paperStdG2Form ![stdBasis7 a, stdBasis7 k, stdBasis7 c] +
       A c k * paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 k]) = 0) ↔
    SatisfiesPaperASDEqs A := by
  simp_rw [paperStdG2Form_apply_stdBasis7]
  constructor
  · intro h
    have h01 := h 0 3 5; have h02 := h 0 3 6; have h03 := h 0 1 5; have h04 := h 0 1 6
    have h05 := h 0 1 3; have h06 := h 0 1 4; have h12 := h 1 3 6
    simp only [Fin.sum_univ_seven, paperPhiZ, det3Int_def, det2Int_def, kDelta_def, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
      Int.cast_sub, mul_zero, mul_one, zero_mul, one_mul, mul_neg, add_zero, zero_add, sub_zero,
      zero_sub] at h01 h02 h03 h04 h05 h06 h12
    exact ⟨by linarith [hskew 0 1, hskew 3 6, hskew 4 5],
      by linarith [hskew 0 2, hskew 3 5, hskew 4 6],
      by linarith [hskew 0 3, hskew 1 6, hskew 2 5],
      by linarith [hskew 0 4, hskew 1 5, hskew 2 6],
      by linarith [hskew 0 5, hskew 1 4, hskew 2 3],
      by linarith [hskew 0 6, hskew 1 3, hskew 2 4],
      by linarith [hskew 1 2, hskew 3 4, hskew 5 6]⟩
  · intro hasd a b c
    simp_rw [skew_eq_sum_g2SkewBasisZ A hskew hasd]
    trans ∑ m : Fin 14, g2Coeff A m * ∑ k : Fin 7,
      ((g2SkewBasisZ m a k : ℝ) * (paperPhiZ k b c : ℝ) +
       (g2SkewBasisZ m b k : ℝ) * (paperPhiZ a k c : ℝ) +
       (g2SkewBasisZ m c k : ℝ) * (paperPhiZ a b k : ℝ))
    · simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hz : ((∑ k : Fin 7, (g2SkewBasisZ m a k * paperPhiZ k b c +
          g2SkewBasisZ m b k * paperPhiZ a k c +
          g2SkewBasisZ m c k * paperPhiZ a b k) : ℤ) : ℝ) = 0 := by
        exact_mod_cast g2SkewBasisZ_deriv_phiZ m a b c
      push_cast at hz; rw [hz, mul_zero]

private def complementSigma : Fin 7 → Matrix (Fin 8) (Fin 8) ℂ
  | 0 => spin7Sigma 0 1 | 1 => spin7Sigma 0 2 | 2 => spin7Sigma 0 3
  | 3 => spin7Sigma 0 4 | 4 => spin7Sigma 0 5 | 5 => spin7Sigma 0 6 | 6 => spin7Sigma 1 2

private def projASD (Ω : Fin 7 → Fin 7 → ℝ) : Fin 7 → Fin 7 → ℂ
  | 0, 1 => ((Ω 4 5 - Ω 3 6 : ℝ) : ℂ)   | 1, 0 => -((Ω 4 5 - Ω 3 6 : ℝ) : ℂ)
  | 0, 2 => ((Ω 4 6 + Ω 3 5 : ℝ) : ℂ)   | 2, 0 => -((Ω 4 6 + Ω 3 5 : ℝ) : ℂ)
  | 0, 3 => ((-Ω 2 5 + Ω 1 6 : ℝ) : ℂ)  | 3, 0 => -((-Ω 2 5 + Ω 1 6 : ℝ) : ℂ)
  | 0, 4 => ((-Ω 2 6 - Ω 1 5 : ℝ) : ℂ)  | 4, 0 => -((-Ω 2 6 - Ω 1 5 : ℝ) : ℂ)
  | 0, 5 => ((Ω 1 4 + Ω 2 3 : ℝ) : ℂ)   | 5, 0 => -((Ω 1 4 + Ω 2 3 : ℝ) : ℂ)
  | 0, 6 => ((Ω 2 4 - Ω 1 3 : ℝ) : ℂ)   | 6, 0 => -((Ω 2 4 - Ω 1 3 : ℝ) : ℂ)
  | 1, 2 => ((Ω 5 6 - Ω 3 4 : ℝ) : ℂ)   | 2, 1 => -((Ω 5 6 - Ω 3 4 : ℝ) : ℂ)
  | i, j => (Ω i j : ℂ)

private def asdDefect (Ω : Fin 7 → Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![Ω 0 1 - (Ω 4 5 - Ω 3 6), Ω 0 2 - (Ω 4 6 + Ω 3 5), Ω 0 3 - (-Ω 2 5 + Ω 1 6),
    Ω 0 4 - (-Ω 2 6 - Ω 1 5), Ω 0 5 - (Ω 1 4 + Ω 2 3), Ω 0 6 - (Ω 2 4 - Ω 1 3),
    Ω 1 2 - (Ω 5 6 - Ω 3 4)]

private lemma spin7Sum_eq_g2Part_add_complement (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ j k : Fin 7, Ω k j = -Ω j k) :
    ∃ Y ∈ g2LieSubalgebra,
      ((1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, (Ω j k : ℂ) • spin7Sigma j k) =
        Y + ∑ r : Fin 7, asdDefect Ω r • complementSigma r := by
  let Ω' : Fin 7 → Fin 7 → ℂ := projASD Ω
  have hskewC (j k : Fin 7) : (Ω k j : ℂ) = -(Ω j k : ℂ) := by exact_mod_cast hskew j k
  have hΩ'_skew : ∀ j k : Fin 7, Ω' k j = -Ω' j k := fun j k ↦ by
    fin_cases j <;> fin_cases k <;>
      simp only [Ω', projASD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact hskewC _ _ | ring
  have hYeq := spin7Connection_eq_g2_sum Ω' hΩ'_skew
    (by simp [Ω', projASD]) (by simp [Ω', projASD]) (by simp [Ω', projASD])
    (by simp [Ω', projASD]) (by simp [Ω', projASD]) (by simp [Ω', projASD]) (by simp [Ω', projASD])
  let Y : Matrix (Fin 8) (Fin 8) ℂ :=
    (1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, Ω' j k • spin7Sigma j k
  have hsmul (r : ℝ) (M : Matrix (Fin 8) (Fin 8) ℂ) : r • M = (r : ℂ) • M := by
    ext a b; simp [Complex.real_smul]
  have hYmem : Y ∈ g2LieSubalgebra := by
    have hV (k : Fin 7) : g2V k ∈ g2LieSubalgebra :=
      (mem_g2LieSubalgebra_iff).2 (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
    have hW (k : Fin 7) : g2W k ∈ g2LieSubalgebra :=
      (mem_g2LieSubalgebra_iff).2 (Submodule.subset_span (Or.inr ⟨k, rfl⟩))
    have hsm (r : ℝ) {M : Matrix (Fin 8) (Fin 8) ℂ} (hM : M ∈ g2LieSubalgebra) :
        (r : ℂ) • M ∈ g2LieSubalgebra := by rw [← hsmul]; exact g2LieSubalgebra.smul_mem r hM
    rw [show Y = _ from hYeq]; simp only [Ω', projASD]
    repeat apply g2LieSubalgebra.add_mem
    all_goals exact hsm _ (by first | exact hV _ | exact hW _)
  refine ⟨Y, hYmem, eq_add_of_sub_eq' ?_⟩
  rw [show ((1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, (Ω j k : ℂ) • spin7Sigma j k) - Y =
      (1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, ((Ω j k : ℂ) - Ω' j k) • spin7Sigma j k by
    simp only [Y, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]]
  simp only [Ω', projASD, asdDefect, complementSigma, hsmul, Fin.sum_univ_seven, sub_self,
    zero_smul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hskewC 0 1, hskewC 0 2, hskewC 0 3, hskewC 0 4, hskewC 0 5, hskewC 0 6, hskewC 1 2,
    spin7Sigma_swap 0 1, spin7Sigma_swap 0 2, spin7Sigma_swap 0 3, spin7Sigma_swap 0 4,
    spin7Sigma_swap 0 5, spin7Sigma_swap 0 6, spin7Sigma_swap 1 2,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg]
  module

private lemma complementSigma_linearIndependent_and_disjoint :
    LinearIndependent ℝ complementSigma ∧
      Disjoint (Submodule.span ℝ (Set.range complementSigma))
        (g2LieSubalgebra : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ)) := by
  let C := Submodule.span ℝ (Set.range complementSigma)
  let G : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ) := g2LieSubalgebra
  let S : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ) := spin7LieSubalgebra
  have hC_le : C ≤ S := Submodule.span_le.2 fun x ⟨k, hk⟩ ↦ by
    subst hk
    fin_cases k <;> exact (mem_spin7LieSubalgebra_iff).2 (Submodule.subset_span ⟨(_, _), rfl⟩)
  have hG_le : G ≤ S :=
    (LieSubalgebra.toSubmodule_le_toSubmodule g2LieSubalgebra spin7LieSubalgebra).2
      g2LieSubalgebra_le_spin7LieSubalgebra
  have hsup : C ⊔ G = S := by
    refine le_antisymm (sup_le hC_le hG_le) fun X hX ↦ ?_
    refine (Submodule.span_le.2 ?_) ((mem_spin7LieSubalgebra_iff).1 hX)
    rintro _ ⟨⟨a, b⟩, rfl⟩; dsimp only
    let Ω : Fin 7 → Fin 7 → ℝ := fun i j ↦ (skewElemZ a b i j : ℝ)
    obtain ⟨Y, hY, heq⟩ := spin7Sum_eq_g2Part_add_complement Ω fun j k ↦ by
      simp only [Ω, skewElemZ, Int.cast_sub, and_comm]; ring
    have hlhs : ((1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, (Ω j k : ℂ) • spin7Sigma j k) =
        spin7Sigma a b := by
      have hcast (j k : Fin 7) : (Ω j k : ℂ) =
          (if j = a ∧ k = b then (1 : ℂ) else 0) - (if j = b ∧ k = a then 1 else 0) := by
        simp only [Ω, skewElemZ, Int.cast_sub, Complex.ofReal_sub]; congr 1 <;> split_ifs <;> simp
      simp_rw [hcast, sub_smul, Finset.sum_sub_distrib]
      have hs (u v : Fin 7) :
          (∑ j : Fin 7, ∑ k : Fin 7, (if j = u ∧ k = v then (1 : ℂ) else 0) • spin7Sigma j k) =
            spin7Sigma u v := by
        rw [Finset.sum_eq_single u (fun j _ hj ↦ by simp [hj]) (by simp),
          Finset.sum_eq_single v (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
      rw [hs a b, hs b a, spin7Sigma_swap a b]; module
    rw [hlhs] at heq; rw [heq, add_comm]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)) hY
  have hdim_sup : Module.finrank ℝ ↥(C ⊔ G) = 21 := by rw [hsup]; exact finrank_spin7LieSubalgebra
  have hdim_G : Module.finrank ℝ ↥G = 14 := finrank_g2LieSubalgebra
  have hdim_C_le : Module.finrank ℝ ↥C ≤ 7 :=
    (finrank_span_le_card (R := ℝ) (Set.range complementSigma)).trans <| by
      rw [Set.toFinset_range]
      exact (Finset.card_image_le (s := Finset.univ) (f := complementSigma)).trans_eq
        (Fintype.card_fin 7)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C G
  have hdim_C : Module.finrank ℝ ↥C = 7 := by omega
  have hdim_inf : Module.finrank ℝ ↥(C ⊓ G) = 0 := by omega
  exact ⟨linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin]; exact hdim_C.symm),
    disjoint_iff.2 (Submodule.finrank_eq_zero.1 hdim_inf)⟩

/-- Bridge to `Spin7Dirac.g2LieSubalgebra` (`main.tex` L513–583): a skew-symmetric real array
`Ω` satisfies `\eqref{yu}`–`\eqref{yui}` iff $\frac{1}{2} \sum_{j,k} \Omega_{jk} \Sigma_{jk} \in
\mathfrak{g}_2$. -/
theorem spin7Sum_mem_g2LieSubalgebra_iff (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ j k : Fin 7, Ω k j = -Ω j k) :
    SatisfiesPaperASDEqs Ω ↔
      ((1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, (Ω j k : ℂ) • spin7Sigma j k) ∈
        g2LieSubalgebra := by
  obtain ⟨Y, hYmem, heq⟩ := spin7Sum_eq_g2Part_add_complement Ω hskew; rw [heq]
  constructor
  · rintro ⟨h01, h02, h03, h04, h05, h06, h12⟩
    have h0 : ∑ r : Fin 7, asdDefect Ω r • complementSigma r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        fin_cases r <;> simp [asdDefect, h01, h02, h03, h04, h05, h06, h12]
    rw [h0, add_zero]; exact hYmem
  · intro hmem
    have hdm : (∑ r : Fin 7, asdDefect Ω r • complementSigma r) ∈ g2LieSubalgebra := by
      simpa using g2LieSubalgebra.sub_mem hmem hYmem
    have hcmem : (∑ r : Fin 7, asdDefect Ω r • complementSigma r) ∈
        Submodule.span ℝ (Set.range complementSigma) :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    obtain ⟨hli, hdisj⟩ := complementSigma_linearIndependent_and_disjoint
    have hd0 : ∀ r : Fin 7, asdDefect Ω r = 0 :=
      Fintype.linearIndependent_iff.1 hli _ (Submodule.disjoint_def.1 hdisj _ hcmem hdm)
    have h0' := hd0 0; have h1' := hd0 1; have h2' := hd0 2; have h3' := hd0 3
    have h4' := hd0 4; have h5' := hd0 5; have h6' := hd0 6
    simp only [asdDefect, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0' h1' h2' h3' h4' h5' h6'
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- Pointwise algebraic obstruction to literal `\eqref{g}`, `\eqref{o}`, `\eqref{ty}`: since
$\frac{1}{6} T$ has eigenvalues $-2/3$ and $1/3$, $\Omega = \frac{1}{6} T \Omega$ forces
$\Omega = 0$. -/
theorem skew_eq_zero_of_tensorT_sixth (Ω : Fin 7 → Fin 7 → ℝ)
    (hskew : ∀ i j : Fin 7, Ω j i = -Ω i j)
    (h : ∀ i j : Fin 7, Ω i j =
      (1 / 6 : ℝ) * ∑ k : Fin 7, ∑ l : Fin 7, paperTensorT i j k l * Ω k l) :
    Ω = 0 := by
  let F : Ω[2] := (1 / 2 : ℝ) • ∑ a : Fin 7, ∑ b : Fin 7, Ω a b • stdBasisForm ![a, b]
  have hF_eval (i j : Fin 7) : F ![stdBasis7 i, stdBasis7 j] = Ω i j :=
    sum_skew_stdBasisForm_two Ω hskew i j
  have hTF : paperWedgeStarTwo F = (3 : ℝ) • F := by
    refine eq_of_apply_stdBasis7_local fun f _ ↦ ?_
    rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1)] by funext r; fin_cases r <;> rfl,
      ← paperTensorT_contract_eq_wedgeStar]
    simp only [hF_eval, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; linarith [h (f 0) (f 1)]
  have hsq := paperWedgeStarTwo_sq F; rw [hTF, map_smul, hTF, smul_smul] at hsq
  have h10 : (10 : ℝ) • F = 0 :=
    (show (10 : ℝ) • F = (3 * 3 : ℝ) • F - (-((3 : ℝ) • F) + (2 : ℝ) • F) by module).trans
      (sub_eq_zero.2 hsq)
  have hF0 : F = 0 := (smul_eq_zero.1 h10).resolve_left (by norm_num)
  funext i j; rw [← hF_eval i j, hF0]; rfl

end TensorTAndASDEquations

end Papers.arxiv_2102_05578
end
end
