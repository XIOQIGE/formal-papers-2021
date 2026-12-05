module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2110_13108.ProjectionLattice

import PaperLib.Analysis.VonNeumannAlgebra.FactorType

/-!
# Strict Elements, Polar Factorizations, Halving Projections, and Corner Algebras

This module develops strict elements in a concrete von Neumann algebra $\mathcal{M}$, their
kernel and functional-calculus characterizations, isometric and unitary polar factorizations
(together with a unilateral-shift counterexample on $\mathcal{B}(\ell^2(\mathbb{N}))$), halving
projections, and corner von Neumann algebras $p \mathcal{M} p$ on `cornerSubspace`.

## Main declarations

- `IsStrict`, `isStrict_iff_ker_eq_bot`, `IsStrict.one_sub`,
  `IsStrict.mul_eq_zero_left`, `IsStrict.mul_eq_zero_right`,
  `isStrict_sq_iff`, `isStrict_sqrt_iff`, `IsStrict.mul_of_commute`,
  `isStrict_conjStarAlgEquiv_iff`.
- `IsStrict.exists_isometry_mul_abs`,
  `IsAbelian.exists_unitary_mul_abs_of_isStrict`,
  `not_forall_exists_unitary_mul_abs_of_isStrict`.
- `IsHalvingProjection`, `isHalvingProjection_iff_murrayVonNeumannEquiv`,
  `isStrict_compressOp_iff`, `isStrict_compressOp_iff_of_nonneg`.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 1, lines 77–79, 95,
  and Section 2, line 131):
  * Lines 77–79: `IsStrict`, `IsStrict.one_sub`,
    `IsStrict.exists_isometry_mul_abs`,
    `IsAbelian.exists_unitary_mul_abs_of_isStrict`.
  * Lines 95 & 131: `IsHalvingProjection`, `isStrict_compressOp_iff`.

## Formalization notes

* **Section 1, line 79 (polar unitary remark for general strict elements)**: The introductory remark
  notes that if $a \in \mathcal{M}$ is strict (meaning $|a|$ is strict in $[0, 1]_{\mathcal{M}}$),
  then one can find a unitary $u \in \mathcal{M}$ such that $a = u |a|$. Since $|a|$ is strict,
  $\ker a = \ker |a| = \{0\}$, so the canonical polar factor $u \in \mathcal{M}$ satisfies
  $u^* u = 1$ (an isometry in $\mathcal{M}$), formalized in
  `IsStrict.exists_isometry_mul_abs`. On abelian (or more generally
  projection-finite) von Neumann algebras—which is the setting in which polar unitaries are
  invoked in Sections 2–3 (lines 161, 174)—every isometry in $\mathcal{M}$ is indeed unitary
  (`IsAbelian.exists_unitary_mul_abs_of_isStrict`). On general infinite von
  Neumann algebras, however, a strict element can have proper closed range so no unitary
  $u \in \mathcal{M}$ can satisfy $a = u |a|$;
  `not_forall_exists_unitary_mul_abs_of_isStrict` exhibits the concrete
  counterexample $a = \frac{1}{2} S$ on $\mathcal{B}(\ell^2(\mathbb{N}))$, where $S$ is the
  unilateral right shift ($|a| = \frac{1}{2} \cdot 1$ is strict, whereas any
  $u \in \mathcal{B}(\ell^2(\mathbb{N}))$ with $a = u |a|$ equals $S$, which is non-surjective).
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra ContinuousLinearMap

scoped instance instSMulCommClassRealCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : SMulCommClass ℝ (E →L[ℂ] E) (E →L[ℂ] E) where
  smul_comm r T S := by
    ext x
    change r • T (S x) = T (r • S x)
    rw [← IsScalarTower.algebraMap_smul ℂ r (T (S x)), ← map_smul,
      IsScalarTower.algebraMap_smul]

section StrictElements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma abs_mem {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) : CFC.abs a ∈ M := by
  rw [← a.modulus_eq_abs]; exact M.modulus_mem ha

private lemma apply_eq_zero_iff_inner_eq_zero {T : H →L[ℂ] H} (hpos : 0 ≤ T) {ξ : H} :
    T ξ = 0 ↔ ⟪T ξ, ξ⟫_ℂ = 0 := by
  refine ⟨fun h ↦ by rw [h, inner_zero_left], fun h ↦ ?_⟩
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsq_ξ : (CFC.sqrt T * CFC.sqrt T) ξ = T ξ :=
    congrArg (fun S : H →L[ℂ] H ↦ S ξ) (CFC.sqrt_mul_sqrt_self T hpos)
  have hnorm : ‖CFC.sqrt T ξ‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hsqrt_sa.star_eq]
    change RCLike.re ⟪(CFC.sqrt T * CFC.sqrt T) ξ, ξ⟫_ℂ = 0
    rw [hsq_ξ, h, map_zero]
  rw [← hsq_ξ]
  change CFC.sqrt T (CFC.sqrt T ξ) = 0
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), map_zero]

private lemma le_one_of_sq_le_one {x : H →L[ℂ] H} (hx0 : 0 ≤ x) (hsq : x ^ 2 ≤ 1) : x ≤ 1 := by
  have hsa : IsSelfAdjoint x := hx0.isSelfAdjoint
  rw [CFC.le_one_iff (R := ℝ) x hsa]
  have hcfc : cfc (fun t : ℝ ↦ t ^ 2) x ≤ cfc (fun _ : ℝ ↦ (1 : ℝ)) x := by
    rw [cfc_pow_id (R := ℝ) x 2 hsa, cfc_const 1 x hsa]
    simpa [Algebra.algebraMap_eq_smul_one] using hsq
  rw [cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) x] at hcfc
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hx0 ht
  have htsq : t ^ 2 ≤ 1 := hcfc t ht
  nlinarith

/-- An element $a$ is **strict** in $\mathcal{M}$ if $a \in \mathcal{M}$, $|a| \le 1$,
$s(|a|) = 0$, and $n(|a|) = 0$. -/
def IsStrict (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) : Prop :=
  a ∈ M ∧ CFC.abs a ≤ 1 ∧ supportBelowProj M (CFC.abs a) = 0 ∧ nullProj M (CFC.abs a) = 0

/-- Definitional unfolding of `IsStrict`. -/
theorem isStrict_def (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    IsStrict M a =
      (a ∈ M ∧ CFC.abs a ≤ 1 ∧
        supportBelowProj M (CFC.abs a) = 0 ∧ nullProj M (CFC.abs a) = 0) := by rfl

/-- Characterization of `IsStrict`. -/
@[grind =] theorem isStrict_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} :
    IsStrict M a ↔
      a ∈ M ∧ CFC.abs a ≤ 1 ∧
        supportBelowProj M (CFC.abs a) = 0 ∧ nullProj M (CFC.abs a) = 0 := by rfl

/-- Membership $a \in \mathcal{M}$ for a strict element. -/
theorem IsStrict.mem {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (h : IsStrict M a) : a ∈ M := h.1

/-- Bound $|a| \le 1$ for a strict element. -/
theorem IsStrict.abs_le_one {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (h : IsStrict M a) :
    CFC.abs a ≤ 1 := h.2.1

/-- Bound $a \le 1$ for a positive strict element. -/
theorem IsStrict.le_one {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha0 : 0 ≤ a)
    (h : IsStrict M a) : a ≤ 1 := by simpa only [CFC.abs_of_nonneg a ha0] using h.abs_le_one

/-- Norm bound $\|a\| \le 1$ for a strict element. -/
theorem IsStrict.norm_le_one {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (h : IsStrict M a) :
    ‖a‖ ≤ 1 := by
  rw [← CFC.norm_abs]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (CFC.abs a) (CFC.abs_nonneg a)).mpr h.abs_le_one

/-- Vanishing $s(|a|) = 0$ for a strict element. -/
theorem IsStrict.supportBelowProj_abs {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (h : IsStrict M a) : supportBelowProj M (CFC.abs a) = 0 := h.2.2.1

/-- Vanishing $n(|a|) = 0$ for a strict element. -/
theorem IsStrict.nullProj_abs {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (h : IsStrict M a) : nullProj M (CFC.abs a) = 0 := h.2.2.2

/-- If $a$ is strict in $\mathcal{M}$, then $|a|$ is strict in $\mathcal{M}$. -/
theorem IsStrict.isStrict_abs {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (h : IsStrict M a) :
    IsStrict M (CFC.abs a) := by
  rw [isStrict_iff, CFC.cfcAbs_cfcAbs]
  exact ⟨abs_mem h.mem, h.abs_le_one, h.supportBelowProj_abs, h.nullProj_abs⟩

/-- For $a \in \mathcal{M}$, $|a|$ is strict iff $a$ is strict. -/
@[simp] theorem isStrict_abs_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) :
    IsStrict M (CFC.abs a) ↔ IsStrict M a := by
  refine ⟨fun h ↦ ?_, IsStrict.isStrict_abs⟩
  rw [isStrict_iff, CFC.cfcAbs_cfcAbs] at h; exact ⟨ha, h.2.1, h.2.2.1, h.2.2.2⟩

/-- For $a \in \mathcal{M}$, $a$ is strict iff $s(|a|) = 0$ and $n(|a|) = 0$. -/
theorem isStrict_iff_of_mem {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) :
    IsStrict M a ↔ supportBelowProj M (CFC.abs a) = 0 ∧ nullProj M (CFC.abs a) = 0 := by
  rw [isStrict_iff]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    fun ⟨hs, hn⟩ ↦ ⟨ha, le_one_of_supportBelowProj_eq_zero (abs_mem ha) (CFC.abs_nonneg a) hs,
      hs, hn⟩⟩

/-- Intrinsic kernel characterization: for $a \in \mathcal{M}$, $a$ is strict iff $|a| \le 1$,
$\ker a = \bot$, and $\ker(1 - |a|) = \bot$. -/
theorem isStrict_iff_ker_eq_bot {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) :
    IsStrict M a ↔ CFC.abs a ≤ 1 ∧ a.ker = ⊥ ∧ (1 - CFC.abs a).ker = ⊥ := by
  have habs_M : CFC.abs a ∈ M := abs_mem ha
  have habs_sa : IsSelfAdjoint (CFC.abs a) := (CFC.abs_nonneg a).isSelfAdjoint
  have hker_abs : (CFC.abs a).ker = a.ker := by rw [← a.modulus_eq_abs, a.ker_modulus]
  have : (CFC.abs a).ker.HasOrthogonalProjection :=
    have : CompleteSpace (CFC.abs a).ker := (CFC.abs a).isClosed_ker.completeSpace_coe
    inferInstance
  have : (1 - CFC.abs a).ker.HasOrthogonalProjection :=
    have : CompleteSpace (1 - CFC.abs a).ker := (1 - CFC.abs a).isClosed_ker.completeSpace_coe
    inferInstance
  refine ⟨fun ⟨_, hle1, hs, hn⟩ ↦ ⟨hle1, ?_, ?_⟩, fun ⟨hle1, hker1, hker2⟩ ↦ ⟨ha, hle1, ?_, ?_⟩⟩
  · rw [nullProj_eq_starProjection_ker habs_M habs_sa, ← Submodule.starProjection_bot,
      Submodule.starProjection_inj] at hn
    exact hker_abs.symm.trans hn
  · rw [supportBelowProj_eq_nullProj_one_sub (CFC.abs_nonneg a) hle1,
      nullProj_eq_starProjection_ker (sub_mem (one_mem M) habs_M)
        ((IsSelfAdjoint.one _).sub habs_sa),
      ← Submodule.starProjection_bot, Submodule.starProjection_inj] at hs
    exact hs
  · rw [supportBelowProj_eq_nullProj_one_sub (CFC.abs_nonneg a) hle1,
      nullProj_eq_starProjection_ker (sub_mem (one_mem M) habs_M)
        ((IsSelfAdjoint.one _).sub habs_sa), ← Submodule.starProjection_bot]
    exact Submodule.starProjection_inj.mpr hker2
  · rw [nullProj_eq_starProjection_ker habs_M habs_sa, ← Submodule.starProjection_bot]
    exact Submodule.starProjection_inj.mpr (hker_abs.trans hker1)

/-- Subalgebra invariance: if $\mathcal{M} \le \mathcal{N}$ and $a \in \mathcal{M}$, then
$\mathcal{N}.\mathrm{IsStrict}\,a \iff \mathcal{M}.\mathrm{IsStrict}\,a$. -/
theorem isStrict_iff_of_le {M N : VonNeumannAlgebra H} (hMN : M ≤ N) {a : H →L[ℂ] H}
    (ha : a ∈ M) : IsStrict N a ↔ IsStrict M a := by
  rw [isStrict_iff_ker_eq_bot (hMN ha), isStrict_iff_ker_eq_bot ha]

/-- Positive-element kernel characterization of strictness. -/
theorem isStrict_iff_ker_eq_bot_of_nonneg {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha0 : 0 ≤ a) : IsStrict M a ↔ a ≤ 1 ∧ a.ker = ⊥ ∧ (1 - a).ker = ⊥ := by
  rw [isStrict_iff_ker_eq_bot ha, CFC.abs_of_nonneg a ha0]

/-- If $0 \le a$ and $a$ is strict in $\mathcal{M}$, then $1 - a$ is strict in $\mathcal{M}$. -/
theorem IsStrict.one_sub {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha0 : 0 ≤ a)
    (h : IsStrict M a) : IsStrict M (1 - a) := by
  obtain ⟨ha1, hk1, hk2⟩ := (isStrict_iff_ker_eq_bot_of_nonneg h.mem ha0).mp h
  rw [isStrict_iff_ker_eq_bot_of_nonneg (sub_mem (one_mem M) h.mem) (sub_nonneg.mpr ha1),
    sub_sub_cancel]
  exact ⟨sub_le_self 1 ha0, hk2, hk1⟩

/-- If $0 \le a$ and $a$ is strict in $\mathcal{M}$, then $r(a) = 1$. -/
theorem IsStrict.opRangeProj_eq_one {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha0 : 0 ≤ a) (h : IsStrict M a) : opRangeProj M a = 1 := by
  have hn : nullProj M a = 0 := by simpa only [CFC.abs_of_nonneg a ha0] using h.nullProj_abs
  exact (sub_eq_zero.mp
    ((nullProj_eq_one_sub_opRangeProj (M := M) ha0.isSelfAdjoint).symm.trans hn)).symm

/-- Left cancellation: if $a$ is strict in $\mathcal{M}$ and $a x = 0$, then $x = 0$. -/
theorem IsStrict.mul_eq_zero_left {M : VonNeumannAlgebra H} {a x : H →L[ℂ] H}
    (ha : IsStrict M a) (hax : a * x = 0) : x = 0 := by
  obtain ⟨_, hker, _⟩ := (isStrict_iff_ker_eq_bot ha.mem).mp ha
  exact ContinuousLinearMap.ext fun v ↦
    (Submodule.eq_bot_iff _).mp hker (x v) (DFunLike.congr_fun hax v)

/-- Right cancellation: if $a$ is self-adjoint and strict in $\mathcal{M}$ and $x a = 0$, then
$x = 0$. -/
theorem IsStrict.mul_eq_zero_right {M : VonNeumannAlgebra H} {a x : H →L[ℂ] H}
    (ha_sa : IsSelfAdjoint a) (ha : IsStrict M a) (hxa : x * a = 0) : x = 0 :=
  star_eq_zero.mp <| ha.mul_eq_zero_left
    (by simpa only [star_mul, ha_sa.star_eq, star_zero] using congrArg star hxa)

/-- Negation preserves and reflects strictness. -/
@[simp] theorem isStrict_neg_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} :
    IsStrict M (-a) ↔ IsStrict M a := by simp only [isStrict_iff, neg_mem_iff, CFC.abs_neg]

/-- Taking adjoints preserves and reflects strictness for normal operators. -/
theorem isStrict_star_iff_of_isStarNormal {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : IsStarNormal a) : IsStrict M (star a) ↔ IsStrict M a := by
  simp only [isStrict_iff, star_mem_iff, CFC.abs_star a ha]

/-- Taking adjoints preserves and reflects strictness in an abelian von Neumann algebra. -/
theorem IsAbelian.isStrict_star_iff {M : VonNeumannAlgebra H} (hM : M.IsAbelian) {a : H →L[ℂ] H}
    (ha : a ∈ M) : IsStrict M (star a) ↔ IsStrict M a :=
  isStrict_star_iff_of_isStarNormal ⟨hM.comm (star_mem ha) ha⟩

/-- Left multiplication by an isometry $u \in \mathcal{M}$ ($u^* u = 1$) preserves strictness. -/
theorem isStrict_mul_of_star_mul_self_eq_one {M : VonNeumannAlgebra H} {u a : H →L[ℂ] H}
    (huM : u ∈ M) (hu : star u * u = 1) (ha : IsStrict M a) : IsStrict M (u * a) := by
  have habs_ua : CFC.abs (u * a) = CFC.abs a := by
    rw [CFC.abs, star_mul, mul_assoc, ← mul_assoc (star u) u a, hu, one_mul, ← CFC.abs]
  rw [isStrict_iff, habs_ua]
  exact ⟨mul_mem huM ha.mem, ha.abs_le_one, ha.supportBelowProj_abs, ha.nullProj_abs⟩

/-- Left multiplication by a unitary in $\mathcal{M}$ preserves and reflects strictness. -/
@[simp] theorem isStrict_unitary_mul_iff {M : VonNeumannAlgebra H}
    (u : unitary M.toStarSubalgebra) {a : H →L[ℂ] H} :
    IsStrict M ((u : H →L[ℂ] H) * a) ↔ IsStrict M a := by
  have huM : (u : H →L[ℂ] H) ∈ M := (u : M.toStarSubalgebra).2
  have hu1 : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 :=
    congrArg Subtype.val (Unitary.coe_star_mul_self u)
  have hu2 : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 :=
    congrArg Subtype.val (Unitary.coe_mul_star_self u)
  refine ⟨fun h ↦ ?_, isStrict_mul_of_star_mul_self_eq_one huM hu1⟩
  simpa only [← mul_assoc, hu1, one_mul] using
    isStrict_mul_of_star_mul_self_eq_one (star_mem huM) (by rw [star_star, hu2]) h

/-- In an abelian von Neumann algebra, right multiplication by a unitary preserves and reflects
strictness. -/
theorem IsAbelian.isStrict_mul_unitary_iff {M : VonNeumannAlgebra H} (hM : M.IsAbelian)
    (u : unitary M.toStarSubalgebra) {a : H →L[ℂ] H} (ha : a ∈ M) :
    IsStrict M (a * (u : H →L[ℂ] H)) ↔ IsStrict M a := by
  rw [← hM.comm (u : M.toStarSubalgebra).2 ha, isStrict_unitary_mul_iff]

/-- For $a \in \mathcal{M}$ with $0 \le a \le 1$, $a^2$ is strict iff $a$ is strict. -/
theorem isStrict_sq_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsStrict M (a ^ 2) ↔ IsStrict M a := by
  have ha2_M : a ^ 2 ∈ M := by rw [sq]; exact mul_mem ha ha
  have ha2_0 : 0 ≤ a ^ 2 := CStarAlgebra.pow_nonneg a 2 ha0
  have ha2_1 : a ^ 2 ≤ 1 := by simpa using CStarAlgebra.pow_antitone ha1 ha0 (Nat.zero_le 2)
  rw [isStrict_iff_ker_eq_bot_of_nonneg ha2_M ha2_0, isStrict_iff_ker_eq_bot_of_nonneg ha ha0]
  have hker_sq : (a ^ 2).ker = a.ker := by
    ext ξ; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sq]
    refine ⟨fun h ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_, fun h ↦ ?_⟩
    · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ha0.isSelfAdjoint.star_eq]
      change RCLike.re ⟪(a * a) ξ, ξ⟫_ℂ = 0
      rw [h, inner_zero_left, map_zero]
    · change a (a ξ) = 0; rw [h, map_zero]
  have hker_one_sub : (1 - a ^ 2).ker = (1 - a).ker := by
    ext ξ; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq_le : a ^ 2 ≤ a := by
        simpa [sq] using CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha0
          ((CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mpr ha1)
      have hle : 1 - a ≤ 1 - a ^ 2 := sub_le_sub_left hsq_le 1
      have hpos1 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
      have hpos_diff : 0 ≤ (1 - a ^ 2) - (1 - a) := sub_nonneg.mpr hle
      have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos1).inner_nonneg_left ξ
      have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos_diff).inner_nonneg_left ξ
      have hsum_inner : ⟪(1 - a) ξ, ξ⟫_ℂ + ⟪((1 - a ^ 2 : H →L[ℂ] H) - (1 - a)) ξ, ξ⟫_ℂ =
          ⟪(1 - a ^ 2 : H →L[ℂ] H) ξ, ξ⟫_ℂ := by
        rw [← inner_add_left]
        exact congrArg (fun S : H →L[ℂ] H ↦ ⟪S ξ, ξ⟫_ℂ) (add_sub_cancel (1 - a) (1 - a ^ 2))
      refine (apply_eq_zero_iff_inner_eq_zero hpos1).mpr <| le_antisymm (calc
        ⟪(1 - a) ξ, ξ⟫_ℂ ≤ ⟪(1 - a) ξ, ξ⟫_ℂ + ⟪((1 - a ^ 2 : H →L[ℂ] H) - (1 - a)) ξ, ξ⟫_ℂ :=
          le_add_of_nonneg_right h2
        _ = ⟪(1 - a ^ 2 : H →L[ℂ] H) ξ, ξ⟫_ℂ := hsum_inner
        _ = 0 := by rw [h, inner_zero_left]) h1
    · have hfac : 1 - a ^ 2 = (1 + a) * (1 - a) := by noncomm_ring
      rw [hfac]; change (1 + a) ((1 - a) ξ) = 0; rw [h, map_zero]
  rw [hker_sq, hker_one_sub]
  exact ⟨fun ⟨_, hk1, hk2⟩ ↦ ⟨ha1, hk1, hk2⟩, fun ⟨_, hk1, hk2⟩ ↦ ⟨ha2_1, hk1, hk2⟩⟩

/-- For $a \in \mathcal{M}$ with $0 \le a \le 1$, $a^{1/2}$ is strict iff $a$ is strict. -/
theorem isStrict_sqrt_iff {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsStrict M (CFC.sqrt a) ↔ IsStrict M a := by
  have hsqrt_M : CFC.sqrt a ∈ M := by
    rw [CFC.sqrt_eq_real_sqrt a ha0, cfcₙ_eq_cfc]; exact M.cfc_mem Real.sqrt ha
  have hsqrt_1 : CFC.sqrt a ≤ 1 :=
    le_one_of_sq_le_one (CFC.sqrt_nonneg a) (by rw [sq, CFC.sqrt_mul_sqrt_self a ha0]; exact ha1)
  exact (isStrict_sq_iff hsqrt_M (CFC.sqrt_nonneg a) hsqrt_1).symm.trans
    (by rw [sq, CFC.sqrt_mul_sqrt_self a ha0])

/-- The product of two commuting positive strict elements in $\mathcal{M}$ is strict. -/
theorem IsStrict.mul_of_commute {M : VonNeumannAlgebra H} {a b : H →L[ℂ] H}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hcomm : Commute a b)
    (ha : IsStrict M a) (hb : IsStrict M b) : IsStrict M (a * b) := by
  obtain ⟨ha1, hka1, hka2⟩ := (isStrict_iff_ker_eq_bot_of_nonneg ha.mem ha0).mp ha
  obtain ⟨hb1, hkb1, _⟩ := (isStrict_iff_ker_eq_bot_of_nonneg hb.mem hb0).mp hb
  have hab_le_a : a * b ≤ a := by
    simpa [mul_sub] using
      ((Commute.one_right a).sub_right hcomm).mul_nonneg ha0 (sub_nonneg.mpr hb1)
  rw [isStrict_iff_ker_eq_bot_of_nonneg (mul_mem ha.mem hb.mem) (hcomm.mul_nonneg ha0 hb0)]
  refine ⟨hab_le_a.trans ha1, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; intro ξ hξ
    exact (Submodule.eq_bot_iff _).mp hkb1 ξ ((Submodule.eq_bot_iff _).mp hka1 (b ξ) hξ)
  · rw [Submodule.eq_bot_iff]; intro ξ hξ
    have hpos1 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    have hpos_diff : 0 ≤ (1 - a * b) - (1 - a) := sub_nonneg.mpr (sub_le_sub_left hab_le_a 1)
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos1).inner_nonneg_left ξ
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos_diff).inner_nonneg_left ξ
    have hsum_ξ : (1 - a) ξ + ((1 - a * b) - (1 - a)) ξ = (1 - a * b) ξ :=
      congrArg (fun S : H →L[ℂ] H ↦ S ξ) (add_sub_cancel _ _)
    refine (Submodule.eq_bot_iff _).mp hka2 ξ <|
      (apply_eq_zero_iff_inner_eq_zero hpos1).mpr <| le_antisymm (calc
        ⟪(1 - a) ξ, ξ⟫_ℂ ≤ ⟪(1 - a) ξ, ξ⟫_ℂ + ⟪((1 - a * b) - (1 - a)) ξ, ξ⟫_ℂ :=
          le_add_of_nonneg_right h2
        _ = ⟪(1 - a) ξ + ((1 - a * b) - (1 - a)) ξ, ξ⟫_ℂ := (inner_add_left _ _ _).symm
        _ = ⟪(1 - a * b) ξ, ξ⟫_ℂ := by rw [hsum_ξ]
        _ = 0 := by rw [show (1 - a * b) ξ = 0 from hξ, inner_zero_left]) h1

/-- Spatial conjugation by a unitary equivalence preserves and reflects strictness. -/
theorem isStrict_conjStarAlgEquiv_iff
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) (x : H₁ →L[ℂ] H₁) :
    IsStrict (M.mapLinearIsometryEquiv U) (U.conjStarAlgEquiv x) ↔ IsStrict M x := by
  have habs_map : CFC.abs (U.conjStarAlgEquiv x) = U.conjStarAlgEquiv (CFC.abs x) := by
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_
      (OrderHomClass.mono U.conjStarAlgEquiv (CFC.abs_nonneg x) |> fun h ↦ by
        simpa only [map_zero] using h)
    rw [← map_mul, CFC.abs_mul_abs, map_mul, map_star]
  have hker_conj (y : H₁ →L[ℂ] H₁) : (U.conjStarAlgEquiv y).ker = ⊥ ↔ y.ker = ⊥ := by
    rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
    refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
    · have hu0 : U.conjStarAlgEquiv y (U v) = 0 := by
        simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply] using congrArg U hv
      exact U.injective ((h (U v) hu0).trans (map_zero U).symm)
    · have hy0 : y (U.symm w) = 0 := U.injective (by
        simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply] using hw)
      simpa using congrArg U (h (U.symm w) hy0)
  by_cases hx : x ∈ M
  · have hxU : U.conjStarAlgEquiv x ∈ M.mapLinearIsometryEquiv U := by
      rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]; exact hx
    rw [isStrict_iff_ker_eq_bot hxU, isStrict_iff_ker_eq_bot hx, habs_map, hker_conj x,
      ← map_one U.conjStarAlgEquiv, ← map_sub U.conjStarAlgEquiv, hker_conj (1 - CFC.abs x)]
    refine and_congr_left fun _ ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hle' := OrderHomClass.mono U.conjStarAlgEquiv.symm hle
      simpa only [map_one, StarAlgEquiv.symm_apply_apply] using hle'
    · have hle' := OrderHomClass.mono U.conjStarAlgEquiv hle
      simpa only [map_one] using hle'
  · have hxU : U.conjStarAlgEquiv x ∉ M.mapLinearIsometryEquiv U := by
      rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]; exact hx
    exact iff_of_false (fun h ↦ hxU h.mem) (fun h ↦ hx h.mem)

end StrictElements

section PolarAndCounterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every strict element $a \in \mathcal{M}$ admits an isometric polar factorization $a = u |a|$
with $u \in \mathcal{M}$ and $u^* u = 1$. -/
theorem IsStrict.exists_isometry_mul_abs {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : IsStrict M a) : ∃ u ∈ M, star u * u = 1 ∧ a = u * CFC.abs a := by
  obtain ⟨_, hker, _⟩ := (isStrict_iff_ker_eq_bot ha.mem).mp ha
  refine ⟨a.polarFactor, M.polarFactor_mem ha.mem, ?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      a.adjoint_polarFactor_comp_polarFactor, ← Submodule.starProjection_top']
    exact Submodule.starProjection_inj.mpr (by rw [hker, Submodule.bot_orthogonal_eq_top])
  · rw [← a.modulus_eq_abs, ContinuousLinearMap.mul_def, a.polarFactor_comp_modulus]

/-- On an abelian von Neumann algebra $\mathcal{M}$, every strict element $a \in \mathcal{M}$ admits
a unitary polar factorization $a = u |a|$ with $u \in \mathrm{unitary}\,\mathcal{M}$. -/
theorem IsAbelian.exists_unitary_mul_abs_of_isStrict {M : VonNeumannAlgebra H} (hM : M.IsAbelian)
    {a : H →L[ℂ] H} (ha : IsStrict M a) :
    ∃ u ∈ unitary M.toStarSubalgebra, a = (u : H →L[ℂ] H) * CFC.abs a := by
  obtain ⟨u, huM, hu_iso, ha_eq⟩ := ha.exists_isometry_mul_abs
  refine ⟨⟨u, huM⟩, Unitary.mem_iff.mpr ⟨Subtype.ext hu_iso, Subtype.ext ?_⟩, ha_eq⟩
  change u * star u = 1; rw [← hM.comm (star_mem huM) huM, hu_iso]

private lemma half_isometry_strict_not_unitary_polar {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {S : H₀ →L[ℂ] H₀}
    (hS_iso : star S * S = 1) (hS_not_coiso : S * star S ≠ 1) :
    IsStrict (⊤ : VonNeumannAlgebra H₀) ((1 / 2 : ℝ) • S) ∧
      ¬ ∃ u ∈ unitary (⊤ : VonNeumannAlgebra H₀).toStarSubalgebra,
        (1 / 2 : ℝ) • S = (u : H₀ →L[ℂ] H₀) * CFC.abs ((1 / 2 : ℝ) • S) := by
  let a : H₀ →L[ℂ] H₀ := (1 / 2 : ℝ) • S
  have habs_a : CFC.abs a = (1 / 2 : ℝ) • (1 : H₀ →L[ℂ] H₀) := by
    rw [CFC.abs]; refine CFC.sqrt_unique ?_ (smul_nonneg (by positivity) zero_le_one)
    have hstar_a : star a = (1 / 2 : ℝ) • star S := star_smul (1 / 2 : ℝ) S
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, hstar_a]
    dsimp only [a]
    rw [smul_mul_assoc, mul_smul_comm, hS_iso, smul_smul]
  have hsub_half : (1 : H₀ →L[ℂ] H₀) - (1 / 2 : ℝ) • (1 : H₀ →L[ℂ] H₀) =
      (1 / 2 : ℝ) • (1 : H₀ →L[ℂ] H₀) := by
    ext v; simp [sub_eq_add_neg]; module
  have ha_strict : IsStrict (⊤ : VonNeumannAlgebra H₀) a := by
    rw [isStrict_iff_ker_eq_bot (mem_top : a ∈ (⊤ : VonNeumannAlgebra H₀)), habs_a, hsub_half]
    refine ⟨sub_nonneg.mp (by rw [hsub_half]; exact smul_nonneg (by positivity) zero_le_one),
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_, (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_⟩
    · have hSv : S v = 0 := by simpa [a, smul_smul] using congrArg ((2 : ℝ) • ·) hv
      have h1 : (star S * S) v = 0 := by
        change star S (S v) = 0; rw [hSv, map_zero]
      rwa [hS_iso, one_apply_eq_self] at h1
    · simpa [smul_smul] using congrArg ((2 : ℝ) • ·) hv
  refine ⟨ha_strict, ?_⟩
  rintro ⟨u, hu, hu_eq⟩; rw [habs_a] at hu_eq
  have huS : (u : H₀ →L[ℂ] H₀) = S := by
    simpa [a, mul_smul_comm, smul_smul] using congrArg ((2 : ℝ) • ·) hu_eq.symm
  exact hS_not_coiso (huS ▸ congrArg Subtype.val (Unitary.coe_mul_star_self ⟨u, hu⟩))

/-- Counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$ showing that the polar factor of a strict
element in an arbitrary von Neumann algebra cannot in general be chosen unitary: for
$\mathcal{M} = \top$ and $a = \frac{1}{2} S$ ($S$ the unilateral right shift), $a$ is strict in
$\mathcal{M}$, yet no unitary $u \in \mathcal{M}$ satisfies $a = u |a|$. -/
theorem not_forall_exists_unitary_mul_abs_of_isStrict :
    ∃ (M : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
      (a : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      IsStrict M a ∧ ¬ ∃ u ∈ unitary M.toStarSubalgebra,
        a = (u : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) * CFC.abs a := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.rightShift.toContinuousLinearMap
  have hS_iso : star S * S = 1 := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact lp.rightShift.inner_map_map x y
  have hS_not_coiso : S * star S ≠ 1 := fun h ↦ by
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have hst : star S e0 = 0 := ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_zero_right, lp.inner_eq_tsum]
      have hterm : ∀ i : ℕ, ⟪S y i, e0 i⟫_ℂ = 0 := by
        rintro (_ | n)
        · change ⟪lp.rightShift y 0, e0 0⟫_ℂ = 0
          rw [lp.rightShift_apply_zero, inner_zero_left]
        · simp [e0]
      simp_rw [hterm, tsum_zero]
    have h10 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0)
      (h ▸ show (S * star S) e0 = 0 by
        change S (star S e0) = 0; rw [hst, map_zero])
    simp [e0] at h10
  exact ⟨⊤, (1 / 2 : ℝ) • S, half_isometry_strict_not_unitary_polar hS_iso hS_not_coiso⟩

end PolarAndCounterexample

section HalvingAndCorners

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A projection $p \in \mathcal{M}$ is a **halving projection** in $\mathcal{M}$ if
$p \in \mathcal{M}$, $p$ is a $*$-projection, and there exists $u \in \mathcal{M}$ with
$u^* u = p$ and $u u^* = 1 - p$. -/
def IsHalvingProjection (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ ∃ u ∈ M, star u * u = p ∧ u * star u = 1 - p

/-- Definitional unfolding of `IsHalvingProjection`. -/
theorem isHalvingProjection_def (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) :
    IsHalvingProjection M p =
      (p ∈ M ∧ IsStarProjection p ∧ ∃ u ∈ M, star u * u = p ∧ u * star u = 1 - p) := by rfl

/-- Characterization of `IsHalvingProjection`. -/
@[grind =] theorem isHalvingProjection_iff {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} :
    IsHalvingProjection M p ↔
      p ∈ M ∧ IsStarProjection p ∧ ∃ u ∈ M, star u * u = p ∧ u * star u = 1 - p := by rfl

/-- Equivalence between `IsHalvingProjection` and Murray–von Neumann equivalence
$p \sim_{\mathcal{M}} 1 - p$ inside the subtype $\mathcal{M}$. -/
theorem isHalvingProjection_iff_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) :
    IsHalvingProjection M p ↔
      StarProjection.MurrayVonNeumannEquiv (⟨p, hpM⟩ : M)
        (⟨1 - p, sub_mem (one_mem M) hpM⟩ : M) := by
  rw [isHalvingProjection_iff, StarProjection.murrayVonNeumannEquiv_iff]
  exact ⟨fun ⟨_, _, u, huM, h1, h2⟩ ↦ ⟨⟨u, huM⟩, Subtype.ext h1, Subtype.ext h2⟩,
    fun ⟨u, h1, h2⟩ ↦ ⟨hpM, hp, u.1, u.2, congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩

/-- If $p$ is a halving projection in $\mathcal{M}$, then $1 - p$ is a halving projection. -/
theorem IsHalvingProjection.one_sub {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (h : IsHalvingProjection M p) : IsHalvingProjection M (1 - p) := by
  obtain ⟨hpM, hp, u, huM, hu1, hu2⟩ := h
  exact ⟨sub_mem (one_mem M) hpM, hp.one_sub, star u, star_mem huM,
    by rw [star_star, hu2], by rw [star_star, sub_sub_cancel, hu1]⟩

/-- For a $*$-projection $p$, `LinearMap.range (p : H →ₗ[ℂ] H)` coincides with
`VonNeumannAlgebra.cornerSubspace p`. -/
theorem range_eq_cornerSubspace {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    LinearMap.range (p : H →ₗ[ℂ] H) = cornerSubspace p := by
  ext x; rw [LinearMap.mem_range, mem_cornerSubspace_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨x, h⟩⟩
  rw [← hy]; change p (p y) = p y; rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]

/-- For a $*$-projection $p$, `p.kerᗮ` coincides with `VonNeumannAlgebra.cornerSubspace p`. -/
theorem ker_orthogonal_eq_cornerSubspace {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    p.kerᗮ = cornerSubspace p :=
  (ker_orthogonal_eq_range_of_isStarProjection hp).trans (range_eq_cornerSubspace hp)

/-- For a $*$-projection $p$,
`(cornerSubspace p).subtypeL ∘L adjoint (cornerSubspace p).subtypeL = p`. -/
theorem cornerSubspace_subtypeL_comp_adjoint {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    (cornerSubspace p).subtypeL ∘L ContinuousLinearMap.adjoint (cornerSubspace p).subtypeL =
      p := by
  rw [Submodule.adjoint_subtypeL]; exact starProjection_cornerSubspace_eq hp

/-- Compressing `0` gives `0`. -/
theorem compressOp_zero (p : H →L[ℂ] H) : compressOp p 0 = 0 := by ext v; simp

/-- Compressing commutes with negation. -/
theorem compressOp_neg (p x : H →L[ℂ] H) : compressOp p (-x) = -compressOp p x := by ext v; simp

/-- Compressing preserves addition. -/
theorem compressOp_add (p x₁ x₂ : H →L[ℂ] H) :
    compressOp p (x₁ + x₂) = compressOp p x₁ + compressOp p x₂ := by ext v; simp

/-- Compressing preserves subtraction. -/
theorem compressOp_sub (p x₁ x₂ : H →L[ℂ] H) :
    compressOp p (x₁ - x₂) = compressOp p x₁ - compressOp p x₂ := by ext v; simp

/-- Compressing preserves scalar multiplication. -/
theorem compressOp_smul (p : H →L[ℂ] H) (c : ℂ) (x : H →L[ℂ] H) :
    compressOp p (c • x) = c • compressOp p x := by ext v; simp

/-- Extending commutes with negation. -/
theorem liftCornerOp_neg (p : H →L[ℂ] H) (y : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (-y) = -liftCornerOp p y := by ext v; simp

/-- Extending preserves subtraction. -/
theorem liftCornerOp_sub (p : H →L[ℂ] H) (y₁ y₂ : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (y₁ - y₂) = liftCornerOp p y₁ - liftCornerOp p y₂ := by ext v; simp

/-- Compressing commutes with `star`. -/
theorem compressOp_star (p x : H →L[ℂ] H) : compressOp p (star x) = star (compressOp p x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    compressOp_def, compressOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]; rfl

/-- Compressing two operators supported in $p$ preserves multiplication. -/
theorem compressOp_mul_of_mul_eq {p x₁ x₂ : H →L[ℂ] H} (hp : IsStarProjection p)
    (hx₁ : x₁ * p = x₁) (hx₂ : p * x₂ = x₂) :
    compressOp p (x₁ * x₂) = compressOp p x₁ * compressOp p x₂ := by
  have hext : liftCornerOp p (compressOp p (x₁ * x₂)) =
      liftCornerOp p (compressOp p x₁ * compressOp p x₂) := by
    calc liftCornerOp p (compressOp p (x₁ * x₂))
        = p * (x₁ * x₂) * p := liftCornerOp_compressOp hp (x₁ * x₂)
      _ = (p * x₁) * (x₂ * p) := by simp only [mul_assoc]
      _ = (p * x₁ * p) * (p * x₂ * p) := by rw [hx₂]; nth_rw 1 [← hx₁]; simp only [mul_assoc]
      _ = liftCornerOp p (compressOp p x₁ * compressOp p x₂) := by
          rw [liftCornerOp_mul, liftCornerOp_compressOp hp, liftCornerOp_compressOp hp]
  simpa only [compressOp_liftCornerOp] using congrArg (compressOp p) hext

/-- Positivity of `compressOp p x` when $0 \le x$. -/
theorem compressOp_nonneg {p x : H →L[ℂ] H} (hx : 0 ≤ x) : 0 ≤ compressOp p x := by
  have h' := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).adjoint_conj
    (cornerSubspace p).subtypeL
  rw [Submodule.adjoint_subtypeL] at h'
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h'

/-- `liftCornerOp p` preserves and reflects positivity. -/
theorem liftCornerOp_nonneg_iff (p : H →L[ℂ] H) {y : cornerSubspace p →L[ℂ] cornerSubspace p} :
    0 ≤ liftCornerOp p y ↔ 0 ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := compressOp_nonneg (p := p) h
    rwa [compressOp_liftCornerOp] at hc
  · have h' := (ContinuousLinearMap.nonneg_iff_isPositive.mp h).adjoint_conj
      (cornerSubspace p).orthogonalProjectionOnto
    rw [Submodule.adjoint_orthogonalProjectionOnto] at h'
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h'

/-- `liftCornerOp p` is an order embedding with respect to the Loewner order. -/
theorem liftCornerOp_le_liftCornerOp_iff (p : H →L[ℂ] H)
    {y₁ y₂ : cornerSubspace p →L[ℂ] cornerSubspace p} :
    liftCornerOp p y₁ ≤ liftCornerOp p y₂ ↔ y₁ ≤ y₂ := by
  rw [← sub_nonneg, ← liftCornerOp_sub, liftCornerOp_nonneg_iff, sub_nonneg]

/-- Extending commutes with `CFC.sqrt` on positive corner operators. -/
theorem liftCornerOp_sqrt (p : H →L[ℂ] H) {y : cornerSubspace p →L[ℂ] cornerSubspace p}
    (hy : 0 ≤ y) : liftCornerOp p (CFC.sqrt y) = CFC.sqrt (liftCornerOp p y) :=
  (CFC.sqrt_unique (by rw [← liftCornerOp_mul, CFC.sqrt_mul_sqrt_self y hy])
    ((liftCornerOp_nonneg_iff p).mpr (CFC.sqrt_nonneg y))).symm

/-- Compressing `CFC.sqrt x` commutes with `compressOp p` when $0 \le x$ and $p x p = x$. -/
theorem compressOp_sqrt_of_nonneg {p x : H →L[ℂ] H} (hp : IsStarProjection p)
    (hx0 : 0 ≤ x) (hpxp : p * x * p = x) :
    compressOp p (CFC.sqrt x) = CFC.sqrt (compressOp p x) := by
  have hext : liftCornerOp p (CFC.sqrt (compressOp p x)) = CFC.sqrt x := by
    rw [liftCornerOp_sqrt p (compressOp_nonneg hx0), liftCornerOp_compressOp hp, hpxp]
  simpa only [compressOp_liftCornerOp] using congrArg (compressOp p) hext.symm

/-- Extending commutes with `CFC.abs`. -/
theorem liftCornerOp_abs (p : H →L[ℂ] H) (y : cornerSubspace p →L[ℂ] cornerSubspace p) :
    liftCornerOp p (CFC.abs y) = CFC.abs (liftCornerOp p y) := by
  rw [CFC.abs, liftCornerOp_sqrt p (star_mul_self_nonneg y), liftCornerOp_mul,
    liftCornerOp_star, ← CFC.abs]

/-- Compressing `CFC.abs x` commutes with `compressOp p` when $p x p = x$. -/
theorem compressOp_abs_of_corner {p x : H →L[ℂ] H} (hp : IsStarProjection p)
    (hpxp : p * x * p = x) : compressOp p (CFC.abs x) = CFC.abs (compressOp p x) := by
  have hext : liftCornerOp p (CFC.abs (compressOp p x)) = CFC.abs x := by
    rw [liftCornerOp_abs p, liftCornerOp_compressOp hp, hpxp]
  simpa only [compressOp_liftCornerOp] using congrArg (compressOp p) hext.symm

/-- Spatial characterization of strictness in $p \mathcal{M} p$ (`cornerVonNeumannAlgebra M hpM hp`)
for $x \in \mathcal{M}$ with $p x p = x$. -/
theorem isStrict_compressOp_iff {M : VonNeumannAlgebra H} {p x : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hxM : x ∈ M) (hpxp : p * x * p = x) :
    IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p x) ↔
      CFC.abs x ≤ p ∧ (∀ v ∈ cornerSubspace p, x v = 0 → v = 0) ∧
        (∀ v ∈ cornerSubspace p, (p - CFC.abs x) v = 0 → v = 0) := by
  have hmem : compressOp p x ∈ cornerVonNeumannAlgebra M hpM hp :=
    compressOp_mem_cornerVonNeumannAlgebra hpM hp hxM
  have habs_ext : liftCornerOp p (CFC.abs (compressOp p x)) = CFC.abs x := by
    rw [liftCornerOp_abs p, liftCornerOp_compressOp hp, hpxp]
  have habs_p : p * CFC.abs x * p = CFC.abs x := by
    rw [← habs_ext, (mul_liftCornerOp_eq hp _).1, (mul_liftCornerOp_eq hp _).2]
  rw [isStrict_iff_ker_eq_bot hmem]
  have hle_iff : CFC.abs (compressOp p x) ≤ 1 ↔ CFC.abs x ≤ p := by
    rw [← liftCornerOp_le_liftCornerOp_iff p, habs_ext, liftCornerOp_one hp]
  have hker_helper {z : H →L[ℂ] H} (hz : p * z * p = z) :
      (compressOp p z).ker = ⊥ ↔ ∀ v ∈ cornerSubspace p, z v = 0 → v = 0 := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h v hv hzv ↦ congrArg Subtype.val
      (h ⟨v, hv⟩ ?_), fun h ⟨v, hv⟩ hcv ↦ Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compressOp_apply, hzv, map_zero]
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compressOp_apply] at hcv
      have hzv_mem : z v ∈ cornerSubspace p := by
        rw [mem_cornerSubspace_iff]
        have hpv : p v = v := mem_cornerSubspace_iff.mp hv
        calc p (z v) = p (z (p v)) := by rw [hpv]
          _ = (p * z * p) v := rfl
          _ = z v := congrArg (fun S : H →L[ℂ] H ↦ S v) hz
      have hproj : (cornerSubspace p).starProjection (z v) = 0 := congrArg Subtype.val hcv
      exact h v hv ((Submodule.starProjection_eq_self_iff.mpr hzv_mem) ▸ hproj)
  have hp_sub_abs : p * (p - CFC.abs x) * p = p - CFC.abs x := by
    noncomm_ring [hp.isIdempotentElem.eq, habs_p]
  have h1_sub : 1 - CFC.abs (compressOp p x) = compressOp p (p - CFC.abs x) := by
    rw [compressOp_sub, compressOp_self p, compressOp_abs_of_corner hp hpxp]
  rw [hle_iff, hker_helper hpxp, h1_sub, hker_helper hp_sub_abs]

/-- Positive-element specialization of `isStrict_compressOp_iff`. -/
theorem isStrict_compressOp_iff_of_nonneg {M : VonNeumannAlgebra H} {p x : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hxM : x ∈ M) (hx0 : 0 ≤ x) (hpxp : p * x * p = x) :
    IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p x) ↔
      x ≤ p ∧ (∀ v ∈ cornerSubspace p, x v = 0 → v = 0) ∧
        (∀ v ∈ cornerSubspace p, (p - x) v = 0 → v = 0) := by
  have h := isStrict_compressOp_iff hpM hp hxM hpxp
  rwa [CFC.abs_of_nonneg x hx0] at h

/-- **Section 1 (`main.tex` line 87).** For projections $p, q \in \mathcal{P}(\mathcal{M})$ and
$t \in [0, 1]$, if $p \wedge q \ne 0$, then $(1 - t) p + t q$ is not strict in $\mathcal{M}$. -/
theorem not_isStrict_convex_combination_of_projInf_ne_zero {M : VonNeumannAlgebra H}
    {p q : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p)
    (hqM : q ∈ M) (hq : IsStarProjection q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpq : projInf M {p, q} ≠ 0) :
    ¬ IsStrict M ((1 - t) • p + t • q) := by
  intro ha_st
  set a : H →L[ℂ] H := (1 - t) • p + t • q
  set r : H →L[ℂ] H := projInf M {p, q}
  have hrM : r ∈ M := projInf_mem M {p, q}
  have hr : IsStarProjection r := isStarProjection_projInf M {p, q}
  have hrp : r ≤ p := projInf_le (Set.mem_insert p {q}) hpM hp
  have hrq : r ≤ q := projInf_le (Set.mem_insert_of_mem p (Set.mem_singleton q)) hqM hq
  have ha0 : 0 ≤ a := add_nonneg (smul_nonneg (sub_nonneg.mpr ht1) hp.nonneg)
    (smul_nonneg ht0 hq.nonneg)
  have hra : r ≤ CFC.abs a := by
    rw [CFC.abs_of_nonneg a ha0]
    calc r = (1 - t) • r + t • r := by rw [← add_smul, sub_add_cancel, one_smul]
      _ ≤ (1 - t) • p + t • q := add_le_add
          (smul_le_smul_of_nonneg_left hrp (sub_nonneg.mpr ht1))
          (smul_le_smul_of_nonneg_left hrq ht0)
  have hr_le_sup : r ≤ supportBelowProj M (CFC.abs a) := by
    rw [supportBelowProj_def]; exact le_projSup hra hrM hr
  have hr0 : r = 0 := le_antisymm (hr_le_sup.trans ha_st.supportBelowProj_abs.le) hr.nonneg
  exact hpq hr0

/-- At $t = 0$, the convex combination $(1 - t) p + t q$ reduces to the projection $p$. -/
private lemma isStarProjection_convex_combination_zero {p q : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsStarProjection ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) := by
  simpa using hp

/-- At $t = 1$, the convex combination $(1 - t) p + t q$ reduces to the projection $q$. -/
private lemma isStarProjection_convex_combination_one {p q : H →L[ℂ] H} (hq : IsStarProjection q) :
    IsStarProjection ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) := by
  simpa using hq

end HalvingAndCorners

end Papers.arxiv_2110_13108
