module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Saeid Hashemi Karouei,
Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, "On Reversing Operator
Choi-Davis-Jensen inequality", arXiv:2104.02350 (v1), https://arxiv.org/abs/2104.02350.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.ChoiDavisJensen
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Quadratic-Form Spectral Bounds, Unital Positive Maps, and Multiplicative Reverse Bounds

This module formalizes the operator-theoretic preliminaries and two-sided multiplicative reverse
Choi–Davis–Jensen bounds in Section 1 (lines 76–138) of Seyyed Saeid Hashemi Karouei, Mohammad
Sadegh Asgari, and Mohsen Shah Hosseini, *On Reversing Operator Choi-Davis-Jensen inequality*
(arXiv:2104.02350v1):

1. **Quadratic-form scalar sandwich, operator convexity, unital positive maps, and
   Davis–Choi–Jensen inequality**: equivalence between the Loewner scalar bounds
   $m \mathbf{1}_{\mathcal{H}} \le A \le M \mathbf{1}_{\mathcal{H}}$ and the pointwise
   quadratic-form inequalities $m \mathrm{Re}\langle x, x \rangle \le
   \mathrm{Re}\langle A x, x \rangle \le M \mathrm{Re}\langle x, x \rangle$ for self-adjoint
   $A \in \mathcal{B}(\mathcal{H})$
   (`Papers.arxiv_2104_02350.scalar_le_and_le_scalar_iff_re_inner`),
   transparent recall of operator convexity on an interval
   (`Papers.arxiv_2104_02350.IsOperatorConvexOn`), construction of a bundled `PositiveLinearMap`
   from a positivity-preserving $\mathbb{C}$-linear map between bounded operator algebras
   (`Papers.arxiv_2104_02350.mkOfMapNonneg`), recall of the Davis–Choi–Jensen inequality
   (`Papers.arxiv_2104_02350.davis_choi_jensen_le`), and a concrete
   $3 \times 3 \to 2 \times 2$ compression witness showing that $f(\Phi(A)) \le \Phi(f(A))$ fails in
   general when $f$ is merely scalar-convex
   (`Papers.arxiv_2104_02350.exists_not_cfc_apply_le_of_convexOn`).
2. **Two-sided multiplicative reverse Choi–Davis–Jensen inequality and sharpness counterexamples**:
   the repaired two-sided multiplicative estimate
   $\frac{1}{\alpha} \Phi(f(A)) \le f(\Phi(A)) \le \alpha \Phi(f(A))$ with secant denominator
   $M - m$ for continuous strictly positive convex $f$ on $[m, M]$
   (`Papers.arxiv_2104_02350.inv_sSup_smul_apply_cfc_le_and_le_sSup_smul`), together with two
   concrete $2 \times 2$ counterexamples refuting the printed $M + m$ denominator
   (`Papers.arxiv_2104_02350.not_theorem_C_printed_denom`, showing
   $0 < \alpha_{\mathrm{printed}} < 1$ while the upper bound fails) and showing that relaxing strict
   positivity $f > 0$ to non-negativity $f \ge 0$ rules out any positive multiplicative constant
   $\alpha > 0$ (`Papers.arxiv_2104_02350.not_exists_pos_const_reverse_cdj_of_nonneg`).

## Main declarations

- `Papers.arxiv_2104_02350.scalar_le_and_le_scalar_iff_re_inner`: quadratic-form characterization
  of $m \mathbf{1}_{\mathcal{H}} \le A \le M \mathbf{1}_{\mathcal{H}}$ for self-adjoint $A$.
- `Papers.arxiv_2104_02350.IsOperatorConvexOn`: transparent recall of
  `ContinuousLinearMap.IsOperatorConvexOn` for operator convex functions on an interval $J$.
- `Papers.arxiv_2104_02350.mkOfMapNonneg`, `Papers.arxiv_2104_02350.mkOfMapNonneg_def`,
  `Papers.arxiv_2104_02350.mkOfMapNonneg_apply`,
  `Papers.arxiv_2104_02350.toLinearMap_mkOfMapNonneg`,
  `Papers.arxiv_2104_02350.mkOfMapNonneg_one_eq_one_iff`: bundling a positivity-preserving
  $\mathbb{C}$-linear map $\Phi_0 \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$ as
  a `PositiveLinearMap` and characterizing unitality $\Phi(\mathbf{1}_{\mathcal{H}}) =
  \mathbf{1}_{\mathcal{K}}$.
- `Papers.arxiv_2104_02350.davis_choi_jensen_le`: recall of the Davis–Choi–Jensen inequality
  $f(\Phi(A)) \le \Phi(f(A))$ for a unital positive map $\Phi$, a self-adjoint operator $A$ with
  $\sigma_{\mathbb{R}}(A) \subseteq J$, and an operator convex function $f$ on a convex set $J$.
- `Papers.arxiv_2104_02350.exists_not_cfc_apply_le_of_convexOn`: concrete isometric compression
  $\Phi \colon \mathcal{B}(\mathbb{C}^3) \to \mathcal{B}(\mathbb{C}^2)$ and strictly positive
  operator $A$ for which $f(t) = t^3$ violates $f(\Phi(A)) \le \Phi(f(A))$.
- `Papers.arxiv_2104_02350.inv_sSup_smul_apply_cfc_le_and_le_sSup_smul`: repaired two-sided
  multiplicative reverse Choi–Davis–Jensen inequality on $[m, M]$.
- `Papers.arxiv_2104_02350.not_theorem_C_printed_denom`: $2 \times 2$ counterexample refuting the
  printed $M + m$ denominator in the multiplicative reverse constant, establishing
  $0 < \alpha_{\mathrm{printed}} < 1$ and the failure of the upper operator bound.
- `Papers.arxiv_2104_02350.not_exists_pos_const_reverse_cdj_of_nonneg`: $2 \times 2$
  normalized-trace counterexample showing that non-negativity $f \ge 0$ (without $f > 0$) admits no
  positive multiplicative reverse constant $\alpha > 0$.

## Source correspondence

Read against `main.tex` (arXiv:2104.02350v1):

- Section 1, scalar Loewner sandwich (lines 94–96):
  `Papers.arxiv_2104_02350.scalar_le_and_le_scalar_iff_re_inner` (alongside
  `ContinuousLinearMap.spectrum_subset_Icc_iff` and `ContinuousLinearMap.le_iff_re_inner_le` in
  `PaperLib.Analysis.OperatorConvex.Basic`).
- Section 1, Definition 1.1 (``, lines 98–102):
  `Papers.arxiv_2104_02350.IsOperatorConvexOn` (transparent recall of
  `ContinuousLinearMap.IsOperatorConvexOn` in `PaperLib.Analysis.OperatorConvex.Basic`).
- Section 1, Definition 1.2 (``, lines 103–106):
  `Papers.arxiv_2104_02350.mkOfMapNonneg`, `Papers.arxiv_2104_02350.mkOfMapNonneg_def`,
  `Papers.arxiv_2104_02350.mkOfMapNonneg_apply`,
  `Papers.arxiv_2104_02350.toLinearMap_mkOfMapNonneg`,
  `Papers.arxiv_2104_02350.mkOfMapNonneg_one_eq_one_iff`.
- Section 1, Theorem B (``, lines 110–115):
  `Papers.arxiv_2104_02350.davis_choi_jensen_le` (recalling `PositiveLinearMap.cfc_apply_le` in
  `PaperLib.Analysis.OperatorConvex.ChoiDavisJensen`) and
  `Papers.arxiv_2104_02350.exists_not_cfc_apply_le_of_convexOn` (formalizing line 115, that
  inequality `(1.2)` does not hold in general for scalar-convex functions).
- Section 1, Theorem C (``, lines 118–125):
  `Papers.arxiv_2104_02350.inv_sSup_smul_apply_cfc_le_and_le_sSup_smul`,
  `Papers.arxiv_2104_02350.not_theorem_C_printed_denom` (showing
  $0 < \alpha_{\mathrm{printed}} < 1$ and refuting the printed upper bound),
  `Papers.arxiv_2104_02350.not_exists_pos_const_reverse_cdj_of_nonneg`.

## Formalization Notes

- **Statement discrepancies in Section 1, Theorem C (``, lines 118–125) of
  arXiv:2104.02350v1**:
  1. *Secant denominator $M + m$ vs. $M - m$*: Line 124 defines $\alpha$ using
     $\frac{M - t}{M + m} f(m) + \frac{t - m}{M + m} f(M)$ with denominator $M + m$ instead of the
     secant chord denominator $M - m$ on $[m, M]$ (`\cite[Remark 4.14]{micic}`). On $\mathbb{C}^2$
     with $m = 2$, $M = 3$, $f = \exp$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$, and
     $\Phi = \mathrm{id}$, all hypotheses hold while the printed formula gives
     $0 < \alpha_{\mathrm{printed}} < 1$ and violates $f(\Phi(A)) \le \alpha_{\mathrm{printed}}
     \Phi(f(A))$ (`Papers.arxiv_2104_02350.not_theorem_C_printed_denom`).
  2. *Non-negativity $f \ge 0$ vs. strict positivity $f > 0$*: Line 120 assumes only that $f$ is a
     "non-negative convex function" while dividing by $f(t)$ across $t \in [m, M]$ at line 124 (and
     endpoint continuity on $[m, M]$ is needed for the continuous functional calculus). When $f$ is
     allowed to vanish on $[m, M]$, no positive reverse constant $\alpha > 0$ can exist regardless
     of division-by-zero conventions: for $m = 0$, $M = 2$, $f(t) = (t - 1)^2$, $A =
     \mathrm{diag}(0, 2)$ on $\mathbb{C}^2$, and normalized trace $\Phi \colon
     \mathcal{B}(\mathbb{C}^2) \to \mathcal{B}(\mathbb{C})$, one has $\Phi(f(A)) =
     \mathbf{1}_{\mathbb{C}}$ and $f(\Phi(A)) = 0$, refuting $(1 / \alpha) \Phi(f(A)) \le
     f(\Phi(A))$ for every $\alpha > 0$
     (`Papers.arxiv_2104_02350.not_exists_pos_const_reverse_cdj_of_nonneg`).
     `Papers.arxiv_2104_02350.inv_sSup_smul_apply_cfc_le_and_le_sSup_smul` restores the secant
     denominator $M - m$ together with `ContinuousOn f (Set.Icc m M)` and strict positivity
     `∀ t ∈ Set.Icc m M, 0 < f t`.
-/

public section

namespace Papers.arxiv_2104_02350

open PaperLib
open scoped InnerProductSpace ComplexOrder ComplexConjugate

/-! ### Scalar quadratic-form sandwich for self-adjoint operators -/

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (u v : E) : RCLike.re ⟪r • u, v⟫_ℂ = r * RCLike.re ⟪u, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
  simp

section ScalarSandwich

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint bounded operator $A \in \mathcal{B}(\mathcal{H})$ and real scalars $m, M \in
\mathbb{R}$, the Loewner order sandwich $m \mathbf{1}_{\mathcal{H}} \le A \le M
\mathbf{1}_{\mathcal{H}}$ holds if and only if
$m \mathrm{Re}\langle x, x \rangle \le \mathrm{Re}\langle A x, x \rangle \le M \mathrm{Re}\langle x,
x \rangle$ for every vector $x \in \mathcal{H}$. -/
theorem scalar_le_and_le_scalar_iff_re_inner {A : H →L[ℂ] H} {m M : ℝ} (hA : IsSelfAdjoint A) :
    m • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ M • (1 : H →L[ℂ] H) ↔
      ∀ x : H,
        m * RCLike.re ⟪x, x⟫_ℂ ≤ RCLike.re ⟪A x, x⟫_ℂ ∧
          RCLike.re ⟪A x, x⟫_ℂ ≤ M * RCLike.re ⟪x, x⟫_ℂ := by
  have hm_sa : IsSelfAdjoint (m • (1 : H →L[ℂ] H)) :=
    (IsSelfAdjoint.all m).smul (IsSelfAdjoint.one (H →L[ℂ] H))
  have hM_sa : IsSelfAdjoint (M • (1 : H →L[ℂ] H)) :=
    (IsSelfAdjoint.all M).smul (IsSelfAdjoint.one (H →L[ℂ] H))
  rw [ContinuousLinearMap.le_iff_re_inner_le hm_sa hA,
    ContinuousLinearMap.le_iff_re_inner_le hA hM_sa, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [smul_apply, smul_apply, one_apply_eq_self, re_inner_real_smul_left, re_inner_real_smul_left]

end ScalarSandwich

/-! ### Operator convexity -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator convex** on a set
$J \subseteq \mathbb{R}$ (at Hilbert-space universe level `u`) if $f$ is continuous on $J$ and
satisfies $f((1 - v) A + v B) \le (1 - v) f(A) + v f(B)$ in the Loewner partial order for every
complex Hilbert space $E$ in `Type u`, all self-adjoint bounded operators $A, B \in \mathcal{B}(E)$
with $\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq J$, and all $v \in (0, 1)$. -/
public abbrev IsOperatorConvexOn.{u} := ContinuousLinearMap.IsOperatorConvexOn.{u}

/-! ### Positive linear map constructor and Davis–Choi–Jensen inequality -/

section Constructor

variable {H : Type*} {K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Bundle a $\mathbb{C}$-linear map $\Phi_0 \colon \mathcal{B}(\mathcal{H}) \to
\mathcal{B}(\mathcal{K})$ between algebras of bounded inner-product-space operators that maps
positive operators to positive operators as a `PositiveLinearMap`. -/
noncomputable def mkOfMapNonneg (Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ Φ₀ A) :
    (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K) :=
  PositiveLinearMap.mk₀ Φ₀ hpos

/-- Definitional unfolding of `Papers.arxiv_2104_02350.mkOfMapNonneg` in terms of
`PositiveLinearMap.mk₀`. -/
theorem mkOfMapNonneg_def (Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ Φ₀ A) :
    mkOfMapNonneg Φ₀ hpos = PositiveLinearMap.mk₀ Φ₀ hpos := by
  rfl

@[simp, grind =]
theorem mkOfMapNonneg_apply (Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ Φ₀ A) (A : H →L[ℂ] H) :
    mkOfMapNonneg Φ₀ hpos A = Φ₀ A := by
  rfl

@[simp, grind =]
theorem toLinearMap_mkOfMapNonneg (Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ Φ₀ A) :
    (mkOfMapNonneg Φ₀ hpos).toLinearMap = Φ₀ := by
  rfl

/-- A positive linear map constructed via `Papers.arxiv_2104_02350.mkOfMapNonneg` is unital if
and only if the underlying $\mathbb{C}$-linear map sends $\mathbf{1}_{\mathcal{H}}$ to
$\mathbf{1}_{\mathcal{K}}$. -/
@[grind =]
theorem mkOfMapNonneg_one_eq_one_iff (Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K))
    (hpos : ∀ A : H →L[ℂ] H, 0 ≤ A → 0 ≤ Φ₀ A) :
    mkOfMapNonneg Φ₀ hpos 1 = 1 ↔ Φ₀ 1 = 1 := by
  rw [mkOfMapNonneg_apply]

end Constructor

section DavisChoiJensen

universe u v

/-- **Davis–Choi–Jensen inequality**: for a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$
with $\sigma_{\mathbb{R}}(A) \subseteq J$, a unital positive $\mathbb{C}$-linear map
$\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$, and an operator convex
function $f$ on a convex set $J \subseteq \mathbb{R}$, one has $f(\Phi(A)) \le \Phi(f(A))$. -/
theorem davis_choi_jensen_le
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : IsOperatorConvexOn.{v} J f)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ J) :
    cfc f (Φ A) ≤ Φ (cfc f A) :=
  PositiveLinearMap.cfc_apply_le Φ hΦ hJ hf hA hspec

end DavisChoiJensen

section NonOperatorConvexWitness

private noncomputable def embedFin2ToFin3 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
    if i.val = j.val then (1 : ℂ) else 0).toEuclideanLin.toContinuousLinearMap

private lemma embedFin2ToFin3_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    embedFin2ToFin3 x 0 = x 0 := by
  simp [embedFin2ToFin3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma embedFin2ToFin3_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    embedFin2ToFin3 x 1 = x 1 := by
  simp [embedFin2ToFin3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma embedFin2ToFin3_apply_two (x : EuclideanSpace ℂ (Fin 2)) :
    embedFin2ToFin3 x 2 = 0 := by
  simp [embedFin2ToFin3, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma inner_embedFin2ToFin3 (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪embedFin2ToFin3 x, embedFin2ToFin3 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    embedFin2ToFin3_apply_zero, embedFin2ToFin3_apply_one, embedFin2ToFin3_apply_two,
    embedFin2ToFin3_apply_zero, embedFin2ToFin3_apply_one, embedFin2ToFin3_apply_two]
  simp

private lemma adjoint_comp_embedFin2ToFin3 :
    embedFin2ToFin3.adjoint.comp embedFin2ToFin3 = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_embedFin2ToFin3, one_apply_eq_self]

private lemma adjoint_embedFin2ToFin3_apply (z : EuclideanSpace ℂ (Fin 3)) :
    embedFin2ToFin3.adjoint z = WithLp.toLp 2 ![z 0, z 1] := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, embedFin2ToFin3_apply_zero, embedFin2ToFin3_apply_one,
    embedFin2ToFin3_apply_two]
  simp

private lemma rankOne_nonneg_and_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : E) :
    0 ≤ (innerSL ℂ u).smulRight u ∧ (innerSL ℂ u).smulRight u ≤ (‖u‖ ^ 2) • (1 : E →L[ℂ] E) := by
  let P : E →L[ℂ] E := (innerSL ℂ u).smulRight u
  have hP_pos : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
      dsimp only [P]
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm x u, mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      dsimp only [P]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_mul]
      exact mod_cast sq_nonneg ‖⟪u, x⟫_ℂ‖
  refine ⟨hP_pos, ?_⟩
  have hP_sa : IsSelfAdjoint P := .of_nonneg hP_pos
  have h1_sa : IsSelfAdjoint ((‖u‖ ^ 2) • (1 : E →L[ℂ] E)) :=
    (IsSelfAdjoint.all _).smul (.one _)
  rw [ContinuousLinearMap.le_iff_re_inner_le hP_sa h1_sa]
  intro x
  have hPx : RCLike.re ⟪P x, x⟫_ℂ = ‖⟪u, x⟫_ℂ‖ ^ 2 := by
    dsimp only [P]
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_mul]
    norm_cast
  rw [hPx, smul_apply, one_apply_eq_self,
    re_inner_real_smul_left, inner_self_eq_norm_sq]
  calc ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u x) 2
    _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

private lemma convexOn_cube_Icc_one_five :
    ConvexOn ℝ (Set.Icc (1 : ℝ) 5) (fun t : ℝ ↦ t ^ 3) := by
  refine ⟨convex_Icc 1 5, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hid : a * x ^ 3 + b * y ^ 3 - (a * x + b * y) ^ 3 =
      a * b * (x - y) ^ 2 * ((1 + a) * x + (1 + b) * y) := by
    rw [hb_eq]
    ring
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 * ((1 + a) * x + (1 + b) * y) := by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hy0 : 0 ≤ y := by linarith [hy.1]
    positivity
  linarith

/-- Scalar convexity does not imply the Choi–Davis–Jensen operator inequality: there exist a unital
positive $\mathbb{C}$-linear map $\Phi \colon \mathcal{B}(\mathbb{C}^3) \to
\mathcal{B}(\mathbb{C}^2)$ and a self-adjoint positive operator $A \in \mathcal{B}(\mathbb{C}^3)$
with $\sigma_{\mathbb{R}}(A) \subseteq [1, 5]$ such that the smooth strictly positive convex
function $f(t) = t^3$ satisfies $f(\Phi(A)) \not\le \Phi(f(A))$. -/
theorem exists_not_cfc_apply_le_of_convexOn :
    ∃ (Φ : (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →ₚ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      Φ 1 = 1 ∧
      IsSelfAdjoint A ∧
      0 ≤ A ∧
      spectrum ℝ A ⊆ Set.Icc (1 : ℝ) 5 ∧
      ContinuousOn (fun t : ℝ ↦ t ^ 3) (Set.Icc (1 : ℝ) 5) ∧
      ConvexOn ℝ (Set.Icc (1 : ℝ) 5) (fun t : ℝ ↦ t ^ 3) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 5, 0 < t ^ 3) ∧
      ¬ (cfc (fun t : ℝ ↦ t ^ 3) (Φ A) ≤ Φ (cfc (fun t : ℝ ↦ t ^ 3) A)) := by
  let H := EuclideanSpace ℂ (Fin 3)
  let K := EuclideanSpace ℂ (Fin 2)
  let V : K →L[ℂ] H := embedFin2ToFin3
  let Φ₀ : (H →L[ℂ] H) →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun T ↦ ContinuousLinearMap.conjAdjointPositiveLinearMap V T
      map_add' := fun S T ↦ map_add (ContinuousLinearMap.conjAdjointPositiveLinearMap V) S T
      map_smul' := fun c T ↦ map_smul (ContinuousLinearMap.conjAdjointPositiveLinearMap V) c T }
  let Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K) :=
    mkOfMapNonneg Φ₀ fun T hT ↦ (ContinuousLinearMap.conjAdjointPositiveLinearMap V).map_nonneg hT
  have hΦ_apply (T : H →L[ℂ] H) : Φ T = V.adjoint.comp (T.comp V) := rfl
  have hΦ_one : Φ 1 = 1 := by
    rw [mkOfMapNonneg_one_eq_one_iff]
    change V.adjoint.comp ((1 : H →L[ℂ] H).comp V) = 1
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact adjoint_comp_embedFin2ToFin3
  let v : H := WithLp.toLp 2 ![1, 0, 1]
  let w : H := WithLp.toLp 2 ![1, 1, 0]
  let Pv : H →L[ℂ] H := (innerSL ℂ v).smulRight v
  let Pw : H →L[ℂ] H := (innerSL ℂ w).smulRight w
  let A : H →L[ℂ] H := 1 + Pv + Pw
  obtain ⟨hPv₀, hPv_le⟩ := rankOne_nonneg_and_le v
  obtain ⟨hPw₀, hPw_le⟩ := rankOne_nonneg_and_le w
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    have hvv : ⟪v, v⟫_ℂ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [v]
      norm_num
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hvv]
    simp
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    have hww : ⟪w, w⟫_ℂ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w]
      norm_num
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hww]
    simp
  rw [hv_sq] at hPv_le
  rw [hw_sq] at hPw_le
  have hA_nonneg : 0 ≤ A := add_nonneg (add_nonneg zero_le_one hPv₀) hPw₀
  have hA_sa : IsSelfAdjoint A := .of_nonneg hA_nonneg
  have h1_le_A : (1 : ℝ) • (1 : H →L[ℂ] H) ≤ A := by
    rw [one_smul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hPv₀) hPw₀
  have hA_le_5 : A ≤ (5 : ℝ) • (1 : H →L[ℂ] H) := by
    have h5 : (5 : ℝ) • (1 : H →L[ℂ] H) = 1 + (2 : ℝ) • 1 + (2 : ℝ) • 1 := by
      calc (5 : ℝ) • (1 : H →L[ℂ] H)
          = ((1 : ℝ) + 2 + 2) • (1 : H →L[ℂ] H) := by norm_num
        _ = (1 : ℝ) • 1 + (2 : ℝ) • 1 + (2 : ℝ) • 1 := by rw [add_smul, add_smul]
        _ = 1 + (2 : ℝ) • 1 + (2 : ℝ) • 1 := by rw [one_smul]
    rw [h5]
    exact add_le_add (add_le_add le_rfl hPv_le) hPw_le
  have hspec : spectrum ℝ A ⊆ Set.Icc (1 : ℝ) 5 :=
    (ContinuousLinearMap.spectrum_subset_Icc_iff hA_sa).mpr ⟨h1_le_A, hA_le_5⟩
  refine ⟨Φ, A, hΦ_one, hA_sa, hA_nonneg, hspec, (continuous_pow 3).continuousOn,
    convexOn_cube_Icc_one_five, fun t ht ↦ pow_pos (by linarith [ht.1]) 3, ?_⟩
  intro hle
  let B : K →L[ℂ] K := Φ A
  have hB_sa : IsSelfAdjoint B := PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ hA_sa
  change cfc (fun t : ℝ ↦ t ^ 3) B ≤ Φ (cfc (fun t : ℝ ↦ t ^ 3) A) at hle
  rw [cfc_pow_id B 3 hB_sa, cfc_pow_id A 3 hA_sa] at hle
  let x : K := WithLp.toLp 2 ![1, -5]
  have hineq := (ContinuousLinearMap.le_iff_re_inner_le (hB_sa.pow 3)
    (PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ (hA_sa.pow 3))).mp hle x
  have hA_vec (z : H) :
      A z = WithLp.toLp 2 ![3 * z 0 + z 1 + z 2, z 0 + 2 * z 1, z 0 + 2 * z 2] := by
    have hvz : ⟪v, z⟫_ℂ = z 0 + z 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [v]
    have hwz : ⟪w, z⟫_ℂ = z 0 + z 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w]
    dsimp only [A, Pv, Pw]
    rw [add_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply, hvz, hwz]
    apply PiLp.ext
    intro i
    dsimp only [H, v, w]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
        ring
  have hB_vec (u : K) : B u = WithLp.toLp 2 ![3 * u 0 + u 1, u 0 + 2 * u 1] := by
    change V.adjoint (A (V u)) = _
    rw [hA_vec (V u), adjoint_embedFin2ToFin3_apply, embedFin2ToFin3_apply_zero,
      embedFin2ToFin3_apply_one, embedFin2ToFin3_apply_two]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  have hVx : V x = WithLp.toLp 2 ![1, -5, 0] := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [V, x, Fin.zero_eta] using embedFin2ToFin3_apply_zero x
    · simpa [V, x, Fin.mk_one] using embedFin2ToFin3_apply_one x
    · simpa [V, Fin.reduceFinMk] using embedFin2ToFin3_apply_two x
  have hAVx : A (V x) = WithLp.toLp 2 ![-2, -9, 1] := by
    rw [hVx, hA_vec]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [WithLp.ofLp_toLp]
  have hA2Vx : A (A (V x)) = WithLp.toLp 2 ![-14, -20, 0] := by
    rw [hAVx, hA_vec]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [WithLp.ofLp_toLp]
  have hBx : B x = WithLp.toLp 2 ![-2, -9] := by
    rw [hB_vec]
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · simp [x]
        norm_num
  have hB2x : B (B x) = WithLp.toLp 2 ![-15, -20] := by
    rw [hBx, hB_vec]
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · simp
        norm_num
  have hlhs_val : RCLike.re ⟪(B ^ 3) x, x⟫_ℂ = 210 := by
    have hsymm : ⟪(B ^ 3) x, x⟫_ℂ = ⟪B (B x), B x⟫_ℂ := by
      rw [pow_three, mul_apply_eq_comp, mul_apply_eq_comp]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB_sa (B (B x)) x
    rw [hsymm, hB2x, hBx, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    norm_num
  have hrhs_val : RCLike.re ⟪Φ (A ^ 3) x, x⟫_ℂ = 208 := by
    have hsymm : ⟪Φ (A ^ 3) x, x⟫_ℂ = ⟪A (A (V x)), A (V x)⟫_ℂ := by
      rw [hΦ_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left, pow_three, mul_apply_eq_comp, mul_apply_eq_comp]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa (A (A (V x))) (V x)
    rw [hsymm, hA2Vx, hAVx, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    norm_num
  rw [hlhs_val, hrhs_val] at hineq
  norm_num at hineq

end NonOperatorConvexWitness

/-! ### Two-sided multiplicative reverse Choi–Davis–Jensen estimate and sharpness -/

section MultiplicativeReverseBounds

variable {H : Type*} {K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two-sided multiplicative reverse Choi–Davis–Jensen inequality: for a self-adjoint operator
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$), a unital
positive $\mathbb{C}$-linear map $\Phi \colon \mathcal{B}(\mathcal{H}) \to
\mathcal{B}(\mathcal{K})$, and a continuous strictly positive convex function
$f \colon [m, M] \to (0, \infty)$, letting
$\alpha = \sup_{t \in [m, M]} \frac{1}{f(t)} \bigl(\frac{M - t}{M - m} f(m) + \frac{t - m}{M - m}
f(M)\bigr)$, one has $\frac{1}{\alpha} \Phi(f(A)) \le f(\Phi(A)) \le \alpha \Phi(f(A))$. -/
theorem inv_sSup_smul_apply_cfc_le_and_le_sSup_smul
    {A : H →L[ℂ] H} {m M : ℝ} {f : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (hf_cont : ContinuousOn f (Set.Icc m M)) (hf_conv : ConvexOn ℝ (Set.Icc m M) f)
    (hf_pos : ∀ t ∈ Set.Icc m M, 0 < f t) :
    let α : ℝ := sSup ((fun t : ℝ ↦
      (1 / f t) * (((M - t) / (M - m)) * f m + ((t - m) / (M - m)) * f M)) '' Set.Icc m M)
    (1 / α) • Φ (cfc f A) ≤ cfc f (Φ A) ∧ cfc f (Φ A) ≤ α • Φ (cfc f A) := by
  intro α
  have hfun : (fun t : ℝ ↦
      (1 / f t) * (((M - t) / (M - m)) * f m + ((t - m) / (M - m)) * f M)) =
    fun t : ℝ ↦ (((M - t) / (M - m)) * f m + ((t - m) / (M - m)) * f M) / f t := by
    ext t
    exact one_div_mul_eq_div _ _
  have hbounds :=
    (PaperLib.PositiveLinearMap.micic_pecaric_bounds Φ hΦ hmM hf_cont hf_conv hf_pos hA hspec).2
  dsimp only [α]
  rwa [hfun]

end MultiplicativeReverseBounds

section CounterexamplesFin2

private noncomputable def diagOpFin2 (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (d₀ : ℂ) else (d₁ : ℂ))
    else 0).toEuclideanLin.toContinuousLinearMap

private lemma diagOpFin2_apply_zero (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 d₀ d₁ x 0 = (d₀ : ℂ) * x 0 := by
  simp [diagOpFin2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma diagOpFin2_apply_one (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 d₀ d₁ x 1 = (d₁ : ℂ) * x 1 := by
  simp [diagOpFin2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma isSelfAdjoint_diagOpFin2 (d₀ d₁ : ℝ) : IsSelfAdjoint (diagOpFin2 d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagOpFin2 d₀ d₁ x, y⟫_ℂ = ⟪x, diagOpFin2 d₀ d₁ y⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    diagOpFin2_apply_zero, diagOpFin2_apply_one, diagOpFin2_apply_zero, diagOpFin2_apply_one]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

private lemma diagOpFin2_ne_smul_one {d₀ d₁ : ℝ} (hne : d₀ ≠ d₁) (c : ℂ) :
    diagOpFin2 d₀ d₁ ≠ c • 1 := by
  intro h
  have h0 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 0 (1 : ℂ)) 0) h
  have h1 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 1 (1 : ℂ)) 1) h
  simp only [diagOpFin2_apply_zero, diagOpFin2_apply_one, smul_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one] at h0 h1
  exact hne (Complex.ofReal_injective (h0.trans h1.symm))

private lemma spectrum_diagOpFin2_subset_Icc {d₀ d₁ m M : ℝ}
    (h₀ : d₀ ∈ Set.Icc m M) (h₁ : d₁ ∈ Set.Icc m M) :
    spectrum ℝ (diagOpFin2 d₀ d₁) ⊆ Set.Icc m M := by
  rw [ContinuousLinearMap.spectrum_subset_Icc_iff (isSelfAdjoint_diagOpFin2 d₀ d₁),
    scalar_le_and_le_scalar_iff_re_inner (isSelfAdjoint_diagOpFin2 d₀ d₁)]
  intro x
  have hquad :
      RCLike.re ⟪diagOpFin2 d₀ d₁ x, x⟫_ℂ =
        d₀ * ((x 0).re ^ 2 + (x 0).im ^ 2) + d₁ * ((x 1).re ^ 2 + (x 1).im ^ 2) ∧
      RCLike.re ⟪x, x⟫_ℂ =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      diagOpFin2_apply_zero, diagOpFin2_apply_one]
    simp only [RCLike.inner_apply', RCLike.re_eq_complex_re, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    constructor <;> ring
  rw [hquad.1, hquad.2]
  exact ⟨by nlinarith [h₀.1, h₁.1, sq_nonneg (x 0).re, sq_nonneg (x 0).im,
    sq_nonneg (x 1).re, sq_nonneg (x 1).im],
    by nlinarith [h₀.2, h₁.2, sq_nonneg (x 0).re, sq_nonneg (x 0).im,
      sq_nonneg (x 1).re, sq_nonneg (x 1).im]⟩

private lemma diagOpFin2_single_zero (d₀ d₁ : ℝ) :
    diagOpFin2 d₀ d₁ (EuclideanSpace.single 0 (1 : ℂ)) =
      d₀ • EuclideanSpace.single 0 (1 : ℂ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, diagOpFin2_apply_zero, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, diagOpFin2_apply_one, PiLp.smul_apply,
      PiLp.single_apply, one_ne_zero, ↓reduceIte, mul_zero, smul_zero]

private lemma diagOpFin2_single_one (d₀ d₁ : ℝ) :
    diagOpFin2 d₀ d₁ (EuclideanSpace.single 1 (1 : ℂ)) =
      d₁ • EuclideanSpace.single 1 (1 : ℂ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, diagOpFin2_apply_zero, PiLp.smul_apply,
      PiLp.single_apply, zero_ne_one, ↓reduceIte, mul_zero, smul_zero]
  · simp only [Fin.mk_one, Fin.isValue, diagOpFin2_apply_one, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    rfl

private lemma exp_three_le_four_mul_exp_two : Real.exp 3 ≤ 4 * Real.exp 2 := by
  have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_half : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have hexp_one : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_three : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos 2]

/-- Counterexample showing that replacing the secant denominator $M - m$ by $M + m$ in the
multiplicative reverse Choi–Davis–Jensen constant makes the supremum lie strictly in $(0, 1)$
($0 < \alpha_{\mathrm{printed}} < 1$) and refutes the upper operator bound
$f(\Phi(A)) \le \alpha_{\mathrm{printed}} \Phi(f(A))$ on $\mathbb{C}^2$ ($m = 2$, $M = 3$,
$f = \exp$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$, and $\Phi = \mathrm{id}$). -/
theorem not_theorem_C_printed_denom :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      spectrum ℝ A ⊆ Set.Icc (2 : ℝ) 3 ∧
      (2 : ℝ) < 3 ∧
      (PositiveLinearMap.id ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 = 1 ∧
      ContinuousOn Real.exp (Set.Icc (2 : ℝ) 3) ∧
      ConvexOn ℝ (Set.Icc (2 : ℝ) 3) Real.exp ∧
      (∀ t ∈ Set.Icc (2 : ℝ) 3, 0 < Real.exp t) ∧
      0 < sSup ((fun t : ℝ ↦
        (1 / Real.exp t) *
          (((3 - t) / (3 + 2)) * Real.exp 2 +
            ((t - 2) / (3 + 2)) * Real.exp 3)) '' Set.Icc (2 : ℝ) 3) ∧
      sSup ((fun t : ℝ ↦
        (1 / Real.exp t) *
          (((3 - t) / (3 + 2)) * Real.exp 2 +
            ((t - 2) / (3 + 2)) * Real.exp 3)) '' Set.Icc (2 : ℝ) 3) < 1 ∧
      ¬ (cfc Real.exp
          ((PositiveLinearMap.id ℂ
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) A) ≤
        (sSup ((fun t : ℝ ↦
          (1 / Real.exp t) *
            (((3 - t) / (3 + 2)) * Real.exp 2 +
              ((t - 2) / (3 + 2)) * Real.exp 3)) '' Set.Icc (2 : ℝ) 3)) •
          (PositiveLinearMap.id ℂ
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (cfc Real.exp A)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let A : E →L[ℂ] E := diagOpFin2 2 3
  let Φ : (E →L[ℂ] E) →ₚ[ℂ] (E →L[ℂ] E) := PositiveLinearMap.id ℂ (E →L[ℂ] E)
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagOpFin2 2 3
  have hspec : spectrum ℝ A ⊆ Set.Icc (2 : ℝ) 3 :=
    spectrum_diagOpFin2_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  let q_p : ℝ → ℝ := fun t ↦
    (1 / Real.exp t) * (((3 - t) / (3 + 2)) * Real.exp 2 + ((t - 2) / (3 + 2)) * Real.exp 3)
  let α_p : ℝ := sSup (q_p '' Set.Icc (2 : ℝ) 3)
  have hub : ∀ y ∈ q_p '' Set.Icc (2 : ℝ) 3, y ≤ 4 / 5 := by
    rintro _ ⟨t, ht, rfl⟩
    have hexp_t : 0 < Real.exp t := Real.exp_pos t
    have hw₁ : 0 ≤ (3 - t) / 5 := div_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
    have hw₂ : 0 ≤ (t - 2) / 5 := div_nonneg (sub_nonneg.mpr ht.1) (by norm_num)
    have hsec : ((3 - t) / (3 + 2)) * Real.exp 2 + ((t - 2) / (3 + 2)) * Real.exp 3 ≤
        (4 / 5) * Real.exp t := by
      have h1 : ((3 - t) / (3 + 2)) * Real.exp 2 ≤ ((3 - t) / 5) * (4 * Real.exp 2) := by
        rw [show (3 : ℝ) + 2 = 5 by norm_num]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos 2]) hw₁
      have h2 : ((t - 2) / (3 + 2)) * Real.exp 3 ≤ ((t - 2) / 5) * (4 * Real.exp 2) := by
        rw [show (3 : ℝ) + 2 = 5 by norm_num]
        exact mul_le_mul_of_nonneg_left exp_three_le_four_mul_exp_two hw₂
      have h2t : Real.exp 2 ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      linarith
    dsimp only [q_p]
    calc (1 / Real.exp t) *
          (((3 - t) / (3 + 2)) * Real.exp 2 + ((t - 2) / (3 + 2)) * Real.exp 3)
        ≤ (1 / Real.exp t) * ((4 / 5) * Real.exp t) :=
          mul_le_mul_of_nonneg_left hsec (one_div_nonneg.mpr hexp_t.le)
      _ = 4 / 5 := by field_simp [hexp_t.ne']
  have hmem2 : q_p 2 ∈ q_p '' Set.Icc (2 : ℝ) 3 := ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hα_pos : 0 < α_p := by
    have hq2 : q_p 2 = 1 / 5 := by
      dsimp only [q_p]
      have hexp2 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
      field_simp [hexp2]
      norm_num
    have hle : q_p 2 ≤ α_p := le_csSup ⟨4 / 5, hub⟩ hmem2
    linarith
  have hα_lt_one : α_p < 1 := by
    have hle : α_p ≤ 4 / 5 := csSup_le ⟨q_p 2, hmem2⟩ hub
    linarith
  refine ⟨A, hA, diagOpFin2_ne_smul_one (by norm_num), hspec, by norm_num, rfl,
    Real.continuous_exp.continuousOn, convexOn_exp.subset (Set.subset_univ _) (convex_Icc 2 3),
    fun t _ ↦ Real.exp_pos t, hα_pos, hα_lt_one, ?_⟩
  intro hbad
  change cfc Real.exp A ≤ α_p • cfc Real.exp A at hbad
  let e₀ : E := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_re : RCLike.re ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have hcfc_e₀ : cfc Real.exp A e₀ = Real.exp 2 • e₀ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA Real.continuous_exp.continuousOn
      (diagOpFin2_single_zero 2 3)
  have hrhs_sa : IsSelfAdjoint (α_p • cfc Real.exp A) :=
    (IsSelfAdjoint.all α_p).smul (cfc_predicate Real.exp A)
  have hvec := (ContinuousLinearMap.le_iff_re_inner_le (cfc_predicate Real.exp A) hrhs_sa).mp
    hbad e₀
  rw [smul_apply, hcfc_e₀, re_inner_real_smul_left,
    re_inner_real_smul_left, re_inner_real_smul_left,
    he₀_re, mul_one] at hvec
  nlinarith [Real.exp_pos 2]

private noncomputable def traceAvgMap :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ] (ℂ →L[ℂ] ℂ) :=
  mkOfMapNonneg
    { toFun := fun T ↦
        ((2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), T (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), T (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)) •
          (1 : ℂ →L[ℂ] ℂ)
      map_add' := fun S T ↦ by
        simp only [add_apply, inner_add_right]
        rw [← add_smul]
        congr 1
        ring
      map_smul' := fun c T ↦ by
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_smul]
        congr 1
        ring }
    fun T hT ↦ by
      have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
      let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
      have he₀ : ⟪e₀, T e₀⟫_ℂ = ((RCLike.re ⟪T e₀, e₀⟫_ℂ : ℝ) : ℂ) :=
        (hpos.1 e₀ e₀).symm.trans (hpos.1.coe_re_inner_apply_self e₀).symm
      have he₁ : ⟪e₁, T e₁⟫_ℂ = ((RCLike.re ⟪T e₁, e₁⟫_ℂ : ℝ) : ℂ) :=
        (hpos.1 e₁ e₁).symm.trans (hpos.1.coe_re_inner_apply_self e₁).symm
      have hre₀ : 0 ≤ RCLike.re ⟪T e₀, e₀⟫_ℂ := hpos.2 e₀
      have hre₁ : 0 ≤ RCLike.re ⟪T e₁, e₁⟫_ℂ := hpos.2 e₁
      have hscalar :
          (2⁻¹ : ℂ) * (⟪e₀, T e₀⟫_ℂ + ⟪e₁, T e₁⟫_ℂ) =
            (((RCLike.re ⟪T e₀, e₀⟫_ℂ + RCLike.re ⟪T e₁, e₁⟫_ℂ) / 2 : ℝ) : ℂ) := by
        rw [he₀, he₁]
        push_cast
        ring
      have hcoe (r : ℝ) : (r : ℂ) • (1 : ℂ →L[ℂ] ℂ) = r • (1 : ℂ →L[ℂ] ℂ) :=
        (RCLike.real_smul_eq_coe_smul (K := ℂ) r (1 : ℂ →L[ℂ] ℂ)).symm
      change 0 ≤ ((2⁻¹ : ℂ) * (⟪e₀, T e₀⟫_ℂ + ⟪e₁, T e₁⟫_ℂ)) • (1 : ℂ →L[ℂ] ℂ)
      rw [hscalar, hcoe]
      exact smul_nonneg (by positivity) zero_le_one

private lemma cfc_one_real (f : ℝ → ℝ) :
    cfc f (1 : ℂ →L[ℂ] ℂ) = f 1 • (1 : ℂ →L[ℂ] ℂ) := by
  have hsub : spectrum ℝ (1 : ℂ →L[ℂ] ℂ) ⊆ {1} := by
    rw [← map_one (algebraMap ℝ (ℂ →L[ℂ] ℂ))]
    intro x hx
    rw [spectrum.mem_iff] at hx
    rw [Set.mem_singleton_iff]
    by_contra hne
    apply hx
    rw [← map_sub]
    exact (IsUnit.mk0 (x - 1) (sub_ne_zero.mpr hne)).map (algebraMap ℝ (ℂ →L[ℂ] ℂ))
  have heq : (spectrum ℝ (1 : ℂ →L[ℂ] ℂ)).EqOn f (fun _ ↦ f 1) :=
    fun x hx ↦ congr_arg f (Set.mem_singleton_iff.mp (hsub hx))
  rw [cfc_congr heq, cfc_const (f 1) _ (.one _), Algebra.algebraMap_eq_smul_one]

/-- Counterexample showing that weakening strict positivity $f > 0$ to non-negativity $f \ge 0$ on
$[m, M]$ rules out any positive multiplicative reverse constant $\alpha > 0$: for $m = 0$,
$M = 2$, the smooth non-negative convex function $f(t) = (t - 1)^2$, the non-scalar self-adjoint
operator $A = \mathrm{diag}(0, 2)$ on $\mathbb{C}^2$, and the unital positive normalized-trace map
$\Phi \colon \mathcal{B}(\mathbb{C}^2) \to \mathcal{B}(\mathbb{C})$, one has
$\Phi(f(A)) = \mathbf{1}_{\mathbb{C}}$ while $f(\Phi(A)) = 0$, so
$(1 / \alpha) \Phi(f(A)) \not\le f(\Phi(A))$ for every real scalar $\alpha > 0$. -/
theorem not_exists_pos_const_reverse_cdj_of_nonneg :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ] (ℂ →L[ℂ] ℂ)),
      IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 2 ∧
      (0 : ℝ) < 2 ∧
      Φ 1 = 1 ∧
      ContinuousOn (fun t : ℝ ↦ (t - 1) ^ 2) (Set.Icc (0 : ℝ) 2) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun t : ℝ ↦ (t - 1) ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ (t - 1) ^ 2) ∧
      Φ (cfc (fun t : ℝ ↦ (t - 1) ^ 2) A) = 1 ∧
      cfc (fun t : ℝ ↦ (t - 1) ^ 2) (Φ A) = 0 ∧
      ∀ α : ℝ, 0 < α →
        ¬ ((1 / α) • Φ (cfc (fun t : ℝ ↦ (t - 1) ^ 2) A) ≤
          cfc (fun t : ℝ ↦ (t - 1) ^ 2) (Φ A)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let A : E →L[ℂ] E := diagOpFin2 0 2
  let Φ : (E →L[ℂ] E) →ₚ[ℂ] (ℂ →L[ℂ] ℂ) := traceAvgMap
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagOpFin2 0 2
  have hspec : spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 2 :=
    spectrum_diagOpFin2_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ, traceAvgMap]
    rw [mkOfMapNonneg_one_eq_one_iff]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self,
      EuclideanSpace.inner_single_left, PiLp.single_apply, ↓reduceIte]
    norm_num
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 2) := by
    dsimp only [f]
    fun_prop
  have hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) f := by
    refine ⟨convex_Icc 0 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hb_eq]
      ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  let e₀ : E := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : E := EuclideanSpace.single 1 (1 : ℂ)
  have hΦA : Φ A = 1 := by
    dsimp only [Φ, traceAvgMap, A]
    rw [mkOfMapNonneg_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_single_left,
      diagOpFin2_apply_zero, diagOpFin2_apply_one, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    norm_num
  have hcfc_ΦA : cfc f (Φ A) = 0 := by
    rw [hΦA, cfc_one_real]
    dsimp only [f]
    norm_num
  have hcfc_e₀ : cfc f A e₀ = f 0 • e₀ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA (by dsimp only [f]; fun_prop)
      (diagOpFin2_single_zero 0 2)
  have hcfc_e₁ : cfc f A e₁ = f 2 • e₁ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA (by dsimp only [f]; fun_prop)
      (diagOpFin2_single_one 0 2)
  have hΦ_cfcA : Φ (cfc f A) = 1 := by
    dsimp only [Φ, traceAvgMap]
    rw [mkOfMapNonneg_apply]
    change ((2⁻¹ : ℂ) * (⟪e₀, cfc f A e₀⟫_ℂ + ⟪e₁, cfc f A e₁⟫_ℂ)) • (1 : ℂ →L[ℂ] ℂ) = 1
    rw [hcfc_e₀, hcfc_e₁]
    have hf0 : f 0 = 1 := by dsimp only [f]; norm_num
    have hf2 : f 2 = 1 := by dsimp only [f]; norm_num
    rw [hf0, hf2, one_smul, one_smul, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp only [e₀, e₁, PiLp.single_apply, Fin.isValue, ↓reduceIte]
    norm_num
  refine ⟨A, Φ, hA, diagOpFin2_ne_smul_one (by norm_num), hspec, by norm_num, hΦ_one,
    hf_cont, hf_conv, fun t _ ↦ sq_nonneg (t - 1), hΦ_cfcA, hcfc_ΦA, ?_⟩
  intro α hα hle
  rw [hΦ_cfcA, hcfc_ΦA] at hle
  have hlhs_sa : IsSelfAdjoint ((1 / α) • (1 : ℂ →L[ℂ] ℂ)) :=
    (IsSelfAdjoint.all (1 / α)).smul (.one _)
  have hvec := (ContinuousLinearMap.le_iff_re_inner_le hlhs_sa
    (IsSelfAdjoint.zero (ℂ →L[ℂ] ℂ))).mp hle (1 : ℂ)
  rw [smul_apply, one_apply_eq_self, zero_apply,
    inner_zero_left, map_zero, re_inner_real_smul_left,
    inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at hvec
  linarith [one_div_pos.mpr hα]

end CounterexamplesFin2

end Papers.arxiv_2104_02350
