module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05389.Section2Conformal

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lightlike Recurrence 1-Form Case on Conformally Flat `(GR)_n` Pseudo-Riemannian Manifolds

Analysis of the lightlike recurrence 1-form regime (`g(A♯, A♯) = 0`) on locally conformally flat
generalized Ricci recurrent pseudo-Riemannian manifolds of dimension `n ≥ 3`, formalized under
standard Lean axioms:

1. **Pointwise lightlike algebraic and differential identities**: transvection of the conformally
   flat `(GR)_n` Ricci identity with `A♯`, proportionality `B = -λ A` for `λ = B(k)` along a
   conjugate null vector `k` (`g(k, k) = 0`, `A(k) = -1`), vanishing differential of scalar
   curvature with `R = n λ`, rank-one perturbation decomposition `Ric = λ g + τ A ⊗ A` where
   `τ = Ric(k, k)`, explicit `(1, 3)` curvature decomposition, and `∇_u Ric(v, w) = τ A(u)A(v)A(w)`.
2. **Local smooth conjugate null vector field and Ricci-commutation refutation of `τ ≠ 0`**:
   construction of a global `C^∞` vector field `K` satisfying `g(K, K) = 0` and `A(K) = -1` near
   any point where `A_x ≠ 0` and `A♯` is locally lightlike, vanishing differential `dλ = 0`, the
   Ricci commutation identity for `∇_h A_k` when `τ_x ≠ 0`, and its null-trace contradiction
   `1 = n - 1` against `n ≥ 3` whenever `λ_x ≠ 0`.
3. **Pointwise Einstein reduction**: whenever `A_x ≠ 0`, `A♯` is lightlike on a neighborhood of `x`,
   and `B_x ≠ 0 ∨ R(x) ≠ 0`, the Ricci tensor at `x` satisfies `Ric_x = (R(x) / n) g_x`.

## Main declarations

- `Papers.arxiv_2107_05389.lightlike_transvection_eq_zero`,
  `lightlike_oneForm_mul_comm`, `oneForm_B_eq_neg_lambda_smul_of_lightlike`,
  `scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike`,
  `oneForm_ricciTensor_sub_eq_of_lightlike`, `ricciTensor_conjNull_eq`,
  `ricciTensor_eq_lambda_add_tau_of_lightlike`, `curvatureTensor_eq_of_lightlike`, and
  `derivRicciTensor_eq_tau_mul_of_lightlike`.
- `Papers.arxiv_2107_05389.exists_contMDiff_conjugateNull_nhds`,
  `mvfderiv_lambda_eq_zero_of_lightlike`, `lightlike_covDeriv_commutator_eq`, and
  `ricciTensor_conjNull_self_eq_zero_of_lightlike`.
- `Papers.arxiv_2107_05389.ricciTensor_eq_scalarCurvature_div_of_eventually_lightlike`.

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`), Section 2, Case (II),
  lines 215--302:
  - Line 218: `exists_contMDiff_conjugateNull_nhds`.
  - Eq. (16) and line 227: `lightlike_transvection_eq_zero` and
    `lightlike_oneForm_mul_comm`.
  - Eq. (17): `oneForm_B_eq_neg_lambda_smul_of_lightlike`.
  - Eq. (18): `scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike`.
  - Eq. (19): `mvfderiv_lambda_eq_zero_of_lightlike`.
  - Eq. (20): `oneForm_ricciTensor_sub_eq_of_lightlike`.
  - Line 244 and Eq. (21): `ricciTensor_conjNull_eq` and
    `ricciTensor_eq_lambda_add_tau_of_lightlike`.
  - Eq. (23): `curvatureTensor_eq_of_lightlike`.
  - Eq. (24): `derivRicciTensor_eq_tau_mul_of_lightlike`.
  - Lines 261--285, Eq. (25): `lightlike_covDeriv_commutator_eq`.
  - Lines 286--302: `ricciTensor_conjNull_self_eq_zero_of_lightlike` and
    `ricciTensor_eq_scalarCurvature_div_of_eventually_lightlike`.
-/

public section

open Bundle FiberBundle Filter Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology Papers.arxiv_2107_05389

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Pointwise Lightlike Algebraic and Curvature Identities -/

section PointwiseLightlike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- If `g.sharp x α` is null at `x`, then `α` vanishes on `g.sharp x α`. -/
private theorem apply_sharp_self_eq_zero_of_null
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {α : TangentSpace I x →L[ℝ] ℝ} (hnull : g x (g.sharp x α) (g.sharp x α) = 0) :
    α (g.sharp x α) = 0 := by
  simpa only [ContinuousLinearMap.coe_coe] using
    (g.apply_sharp_apply x α (g.sharp x α)).symm.trans hnull

/-- **Transvection identity in the lightlike case**: on a locally conformally flat `(GR)_n`
pseudo-Riemannian manifold of dimension `n ≥ 3`, if `A♯` is null at `x`, then
`-B(A♯) g(v, w) + R A(v) A(w) + A(w) B(v) + (n - 1) A(v) B(w) = 0`. -/
theorem lightlike_transvection_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    (v w : TangentSpace I x) :
    -B x (g.sharp x (A x)) * g x v w +
        g.scalarCurvature g.leviCivitaConnection x * A x v * A x w +
        A x w * B x v +
        ((Module.finrank ℝ E : ℝ) - 1) * A x v * B x w = 0 := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hAA : A x (g.sharp x (A x)) = 0 := apply_sharp_self_eq_zero_of_null hnull
  have hgA : g x (g.sharp x (A x)) w = A x w := g.apply_sharp_apply x (A x) w
  have h8 := two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq hgr x w
  have h9 := oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat hcf hn hgr x
    (g.sharp x (A x)) v w
  rw [hAA, hgA] at h9
  have hprod :
      ((Module.finrank ℝ E : ℝ) - 2) *
        (-B x (g.sharp x (A x)) * g x v w +
          g.scalarCurvature g.leviCivitaConnection x * A x v * A x w +
          A x w * B x v +
          ((Module.finrank ℝ E : ℝ) - 1) * A x v * B x w) = 0 := by
    linear_combination -h9 - ((Module.finrank ℝ E : ℝ) - 1) * A x v * h8
  exact (mul_eq_zero.mp hprod).resolve_left hn2

/-- **Collinearity of `A_x` and `B_x` in the lightlike case**: if `A♯` is null at `x` on a locally
conformally flat `(GR)_n` manifold of dimension `n ≥ 3`, then `A(w) B(v) = A(v) B(w)`. -/
theorem lightlike_oneForm_mul_comm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    (v w : TangentSpace I x) :
    A x w * B x v = A x v * B x w := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hvw := lightlike_transvection_eq_zero hcf hn hgr hnull v w
  have hwv := lightlike_transvection_eq_zero hcf hn hgr hnull w v
  rw [g.apply_comm x w v] at hwv
  have hdiff : ((Module.finrank ℝ E : ℝ) - 2) * (A x w * B x v - A x v * B x w) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hn2)

/-- **Proportionality of `B_x` and `A_x` in the lightlike case**: given `k` with `A_x(k) = -1` at a
point `x` where `A♯` is null, `B_x(A♯) = 0` and `B_x = (-B_x(k)) • A_x`. -/
theorem oneForm_B_eq_neg_lambda_smul_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hAk : A x k = -1) :
    B x (g.sharp x (A x)) = 0 ∧ B x = (-B x k) • A x := by
  have hAA : A x (g.sharp x (A x)) = 0 := apply_sharp_self_eq_zero_of_null hnull
  have hBA : B x (g.sharp x (A x)) = 0 := by
    have hcomm := lightlike_oneForm_mul_comm hcf hn hgr hnull k (g.sharp x (A x))
    rw [hAA, hAk] at hcomm
    linarith
  refine ⟨hBA, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have hcomm := lightlike_oneForm_mul_comm hcf hn hgr hnull k w
  rw [hAk] at hcomm
  simp only [smul_apply, smul_eq_mul]
  linarith

/-- **Scalar curvature and its differential in the lightlike case**: at a point `x` where `A♯` is
null and `A_x(k) = -1`, the scalar curvature satisfies `R(x) = n B_x(k)` and `dR_x = 0`. -/
theorem scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hAk : A x k = -1) :
    g.scalarCurvature g.leviCivitaConnection x = (Module.finrank ℝ E : ℝ) * B x k ∧
      ∀ u : TangentSpace I x,
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u = 0 := by
  obtain ⟨hBA, hB⟩ := oneForm_B_eq_neg_lambda_smul_of_lightlike hcf hn hgr hnull hAk
  have hR : g.scalarCurvature g.leviCivitaConnection x = (Module.finrank ℝ E : ℝ) * B x k := by
    have h30 := lightlike_transvection_eq_zero hcf hn hgr hnull k k
    rw [hBA, hAk] at h30
    linarith
  refine ⟨hR, fun u ↦ ?_⟩
  have h6 := mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x u
  have hBu : B x u = -B x k * A x u := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun α ↦ α u) hB
  rw [h6, hR, hBu]
  ring

/-- **Simplified antisymmetrized Ricci recurrence identity in the lightlike case**:
`A(u) Ric(v, w) - A(v) Ric(u, w) = B(k) A(u) g(v, w) - B(k) A(v) g(u, w)`. -/
theorem oneForm_ricciTensor_sub_eq_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hAk : A x k = -1) (u v w : TangentSpace I x) :
    A x u * g.leviCivitaConnection.ricciTensor x v w -
        A x v * g.leviCivitaConnection.ricciTensor x u w =
      B x k * A x u * g x v w - B x k * A x v * g x u w := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have h2n1 : 2 * ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by linarith
  obtain ⟨-, hB⟩ := oneForm_B_eq_neg_lambda_smul_of_lightlike hcf hn hgr hnull hAk
  have hR := (scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike hcf hn hgr hnull hAk).1
  have hBu : B x u = -B x k * A x u := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun α ↦ α u) hB
  have hBv : B x v = -B x k * A x v := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun α ↦ α v) hB
  have h9 := oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat hcf hn hgr x u v w
  rw [hR, hBu, hBv] at h9
  have hdiff :
      2 * ((Module.finrank ℝ E : ℝ) - 1) *
        ((A x u * g.leviCivitaConnection.ricciTensor x v w -
            A x v * g.leviCivitaConnection.ricciTensor x u w) -
          (B x k * A x u * g x v w - B x k * A x v * g x u w)) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2n1)

/-- **Contraction of the Ricci tensor with a conjugate null vector `k`** (`g(k, k) = 0`,
`A(k) = -1`) in the lightlike case:
`Ric(k, w) = -Ric(k, k) A(w) + B(k) g(k, w)`. -/
theorem ricciTensor_conjNull_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hk_null : g x k k = 0) (hAk : A x k = -1)
    (w : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x k w =
      -g.leviCivitaConnection.ricciTensor x k k * A x w + B x k * g x k w := by
  have h33 := oneForm_ricciTensor_sub_eq_of_lightlike hcf hn hgr hnull hAk k w k
  rw [hAk, hk_null, g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x w k,
    g.apply_comm x w k] at h33
  linarith

/-- **Rank-one perturbation decomposition of the Ricci tensor in the lightlike case**:
given a conjugate null vector `k` (`g(k, k) = 0`, `A(k) = -1`),
`Ric(v, w) = B(k) g(v, w) + Ric(k, k) A(v) A(w)`. -/
theorem ricciTensor_eq_lambda_add_tau_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hk_null : g x k k = 0) (hAk : A x k = -1)
    (v w : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v w =
      B x k * g x v w + g.leviCivitaConnection.ricciTensor x k k * A x v * A x w := by
  have h33 := oneForm_ricciTensor_sub_eq_of_lightlike hcf hn hgr hnull hAk k v w
  have hkw := ricciTensor_conjNull_eq hcf hn hgr hnull hk_null hAk w
  rw [hAk, hkw] at h33
  linarith

/-- **Curvature tensor decomposition in the lightlike case**: substituting `R(x) = n B_x(k)` and
`Ric_x = B_x(k) g_x + Ric_x(k, k) A_x ⊗ A_x` into the locally conformally flat curvature formula
expresses `R(u, v)w` purely in terms of `g_x`, `A_x`, `A♯`, `B_x(k)`, and `Ric_x(k, k)`. -/
theorem curvatureTensor_eq_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hk_null : g x k k = 0) (hAk : A x k = -1)
    (u v w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v w =
      (B x k / ((Module.finrank ℝ E : ℝ) - 1)) • (g x v w • u - g x u w • v) +
        (g.leviCivitaConnection.ricciTensor x k k / ((Module.finrank ℝ E : ℝ) - 2)) •
          ((A x v * A x w) • u - (A x u * A x w) • v +
            (g x v w * A x u) • g.sharp x (A x) - (g x u w * A x v) • g.sharp x (A x)) := by
  let cov := g.leviCivitaConnection
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hScal := (scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike hcf hn hgr hnull hAk).1
  have hRic := ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnull hk_null hAk
  have hQ (a : TangentSpace I x) :
      g.ricciOp cov x a =
        B x k • a + (cov.ricciTensor x k k * A x a) • g.sharp x (A x) := by
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 _ fun z ↦ ?_
    change g x (g.ricciOp cov x a -
      (B x k • a + (cov.ricciTensor x k k * A x a) • g.sharp x (A x))) z = 0
    rw [map_sub, map_add, map_smul, map_smul, sub_apply, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, g.apply_ricciOp_apply, g.apply_sharp_apply,
      ContinuousLinearMap.coe_coe, hRic a z]
    dsimp only [cov]
    ring
  have heq := curvatureTensor_eq_of_isLocallyConformallyFlat g hcf hn x u v w
  dsimp only at heq
  rw [heq, hRic v w, hRic u w, hQ u, hQ v, hScal]
  simp only [smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- **Covariant derivative of the Ricci tensor in the lightlike case**:
`(∇_u Ric)(v, w) = Ric(k, k) A(u) A(v) A(w)`. -/
theorem derivRicciTensor_eq_tau_mul_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : g x (g.sharp x (A x)) (g.sharp x (A x)) = 0)
    {k : TangentSpace I x} (hk_null : g x k k = 0) (hAk : A x k = -1)
    (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x v w u =
      g.leviCivitaConnection.ricciTensor x k k * A x u * A x v * A x w := by
  have hgr' := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr x u v w
  obtain ⟨-, hB⟩ := oneForm_B_eq_neg_lambda_smul_of_lightlike hcf hn hgr hnull hAk
  have hBu : B x u = -B x k * A x u := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun α ↦ α u) hB
  rw [hgr', ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnull hk_null hAk v w, hBu]
  ring

end PointwiseLightlike

/-! ### 2. Local Smooth Conjugate Null Field and Refutation of `τ ≠ 0` -/

section LocalLightlikeAndEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Existence of a local smooth conjugate null vector field**: if `A x ≠ 0` and `g.sharp y (A y)`
is lightlike on a neighborhood of `x`, there exists a globally smooth (`C^∞`) vector field `K` on
`M` satisfying `g y (K y) (K y) = 0` and `A y (K y) = -1` on a neighborhood of `x`. -/
theorem exists_contMDiff_conjugateNull_nhds
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    {x : M} (hAx : A x ≠ 0)
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0) :
    ∃ K : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% K) ∧ ∀ᶠ y in 𝓝 x, g y (K y) (K y) = 0 ∧ A y (K y) = -1 := by
  have hex : ∃ w₀ : TangentSpace I x, A x w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAx (ContinuousLinearMap.ext hall)
  obtain ⟨w₀, hw₀⟩ := hex
  let v₀ : TangentSpace I x := (-(A x w₀)⁻¹) • w₀
  have hAv₀ : A x v₀ = -1 := by
    simp [v₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  obtain ⟨V₀, hV₀, hV₀x⟩ := exists_contMDiff_section_eq I E ∞ v₀
  let f₀ : M → ℝ := fun y ↦ -A y (V₀ y)
  have hf₀ : ContMDiff I 𝓘(ℝ) ∞ f₀ := (contMDiff_oneForm_apply A hV₀).neg
  have hf₀x : 0 < f₀ x := by simp [f₀, hV₀x, hAv₀]
  let U₀ : Set M := {y : M | 0 < f₀ y}
  have hU₀ : U₀ ∈ 𝓝 x := (isOpen_lt continuous_const hf₀.continuous).mem_nhds hf₀x
  obtain ⟨β, -, hβ_tsupp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU₀
  let denom : M → ℝ := fun y ↦ β y * f₀ y + (1 - β y)
  have hdenom : ContMDiff I 𝓘(ℝ) ∞ denom :=
    (β.contMDiff.mul hf₀).add (contMDiff_const.sub β.contMDiff)
  have hdenom_pos (y : M) : 0 < denom y := by
    by_cases hβy : β y = 0
    · simp [denom, hβy]
    · have hyU₀ : 0 < f₀ y := hβ_tsupp (subset_tsupport β (Function.mem_support.mpr hβy))
      have hβ_pos : 0 < β y := lt_of_le_of_ne β.nonneg (Ne.symm hβy)
      have hβ_le : β y ≤ 1 := β.le_one
      have hprod : 0 < β y * f₀ y := mul_pos hβ_pos hyU₀
      dsimp only [denom]
      linarith
  let V₁ : Π y : M, TangentSpace I y := fun y ↦ (denom y)⁻¹ • V₀ y
  have hV₁ : CMDiff ∞ (T% V₁) :=
    (hdenom.inv₀ fun y ↦ (hdenom_pos y).ne').smul_section hV₀
  have hAV₁ : ∀ᶠ y in 𝓝 x, A y (V₁ y) = -1 := by
    filter_upwards [β.eventuallyEq_one, hU₀] with y hβ1 hyU₀
    have hf₀_ne : A y (V₀ y) ≠ 0 := by
      have : 0 < -A y (V₀ y) := hyU₀
      linarith
    have hd : denom y = -A y (V₀ y) := by simp [denom, f₀, hβ1]
    simp only [V₁, hd, map_smul, smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ hf₀_ne]
  have hgV₁ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (V₁ y) (V₁ y)) := fun y ↦ by
    simpa using
      (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hV₁ y) (hV₁ y))).2
  let K : Π y : M, TangentSpace I y :=
    fun y ↦ V₁ y + ((1 / 2 : ℝ) * g y (V₁ y) (V₁ y)) • g.sharp y (A y)
  have hK : CMDiff ∞ (T% K) :=
    hV₁.add_section ((contMDiff_const.mul hgV₁).smul_section (contMDiff_sharp_oneForm g A))
  refine ⟨K, hK, ?_⟩
  filter_upwards [hAV₁, hnull] with y hAV₁y hnully
  have hAA : A y (g.sharp y (A y)) = 0 := apply_sharp_self_eq_zero_of_null hnully
  have hAKy : A y (K y) = -1 := by
    simp only [K, map_add, map_smul, smul_eq_mul, hAV₁y, hAA, mul_zero, add_zero]
  have hgVA : g y (V₁ y) (g.sharp y (A y)) = -1 := by
    rw [g.apply_comm y, g.apply_sharp_apply y (A y) (V₁ y), ContinuousLinearMap.coe_coe, hAV₁y]
  have hgAV : g y (g.sharp y (A y)) (V₁ y) = -1 := by
    rw [g.apply_sharp_apply y (A y) (V₁ y), ContinuousLinearMap.coe_coe, hAV₁y]
  refine ⟨?_, hAKy⟩
  simp only [K, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgVA, hgAV, hnully]
  ring

/-- **Vanishing differential of `λ = B(K)` in the lightlike case**: if `A♯` is lightlike near `x`
and `A(K) = -1` near `x`, then `mvfderiv I (fun y ↦ B y (K y)) x u = 0` for all `u`. -/
theorem mvfderiv_lambda_eq_zero_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0)
    {K : Π y : M, TangentSpace I y} (hAK : ∀ᶠ y in 𝓝 x, A y (K y) = -1)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ B y (K y)) x u = 0 := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  have heq :
      (fun y ↦ B y (K y)) =ᶠ[𝓝 x]
        ((Module.finrank ℝ E : ℝ)⁻¹ • g.scalarCurvature g.leviCivitaConnection) := by
    filter_upwards [hnull, hAK] with y hnully hAKy
    have hRy := (scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike hcf hn hgr hnully hAKy).1
    simp only [Pi.smul_apply, smul_eq_mul, hRy, inv_mul_cancel_left₀ hn0]
  have hdR0 :=
    (scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike hcf hn hgr
      hnull.self_of_nhds hAK.self_of_nhds).2 u
  rw [heq.mvfderiv_eq, TauCeti.mvfderiv_const_smul_field, smul_apply, hdR0, smul_zero]

omit [T2Space M] in
/-- Metric-compatibility expansion of `mvfderiv I (fun y ↦ A y (Z y)) x d` via `g.sharp y (A y)`. -/
private theorem mvfderiv_oneForm_apply_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (x : M) (d : TangentSpace I x) :
    mvfderiv I (fun y ↦ A y (Z y)) x d =
      g x (g.leviCivitaConnection (fun y ↦ g.sharp y (A y)) x d) (Z x) +
        A x (g.leviCivitaConnection Z x d) := by
  have hfun : (fun y ↦ A y (Z y)) = fun y ↦ g y (g.sharp y (A y)) (Z y) :=
    funext fun y ↦ (g.apply_sharp_apply y (A y) (Z y)).symm
  have hAsh : MDiffAt (T% (fun y ↦ g.sharp y (A y))) x :=
    (contMDiff_sharp_oneForm g A).mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  rw [hfun,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hAsh hZd d,
    g.apply_sharp_apply x (A x), ContinuousLinearMap.coe_coe]

/-- Directional derivative of `y ↦ τ(y) A_y(U₁ y) A_y(U₂ y)` at `x`, obtained by rewriting it as
`Ric_y(U₁ y, U₂ y) - λ(y) g_y(U₁ y, U₂ y)` near `x` and using `dλ_x = 0`. -/
private theorem mvfderiv_tau_mul_oneForm_mul_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0)
    {K : Π y : M, TangentSpace I y} (hK_smooth : CMDiff ∞ (T% K))
    (hK : ∀ᶠ y in 𝓝 x, g y (K y) (K y) = 0 ∧ A y (K y) = -1)
    {U₁ U₂ : Π y : M, TangentSpace I y} (hU₁ : CMDiff ∞ (T% U₁)) (hU₂ : CMDiff ∞ (T% U₂))
    (d : TangentSpace I x) :
    let cov := g.leviCivitaConnection
    mvfderiv I (fun y ↦ cov.ricciTensor y (K y) (K y) * A y (U₁ y) * A y (U₂ y)) x d =
      cov.ricciTensor x (K x) (K x) * A x d * A x (U₁ x) * A x (U₂ x) +
        cov.ricciTensor x (K x) (K x) * A x (cov U₁ x d) * A x (U₂ x) +
        cov.ricciTensor x (K x) (K x) * A x (U₁ x) * A x (cov U₂ x d) := by
  intro cov
  let lam : M → ℝ := fun y ↦ B y (K y)
  have hlam : MDiffAt lam x := (contMDiff_oneForm_apply B hK_smooth).mdifferentiableAt (by simp)
  have hU₁d : MDiffAt (T% U₁) x := hU₁.mdifferentiableAt (by simp)
  have hU₂d : MDiffAt (T% U₂) x := hU₂.mdifferentiableAt (by simp)
  have hRic_d : MDiffAt (fun y ↦ cov.ricciTensor y (U₁ y) (U₂ y)) x :=
    cov.mdifferentiableAt_ricciTensor_apply hU₁d hU₂d
  have hg_d : MDiffAt (fun y ↦ g y (U₁ y) (U₂ y)) x := g.mdifferentiableAt_apply hU₁d hU₂d
  have heq :
      (fun y ↦ cov.ricciTensor y (K y) (K y) * A y (U₁ y) * A y (U₂ y)) =ᶠ[𝓝 x]
        ((fun y ↦ cov.ricciTensor y (U₁ y) (U₂ y)) - lam * fun y ↦ g y (U₁ y) (U₂ y)) := by
    filter_upwards [hnull, hK] with y hnully ⟨hKny, hKAy⟩
    have h34 := ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnully hKny hKAy (U₁ y) (U₂ y)
    simp only [Pi.sub_apply, Pi.mul_apply, lam]
    linarith
  have hd_lam0 : mvfderiv I lam x d = 0 :=
    mvfderiv_lambda_eq_zero_of_lightlike hcf hn hgr hnull (hK.mono fun _ hy ↦ hy.2) d
  have hKx := hK.self_of_nhds
  have hnullx := hnull.self_of_nhds
  have hRic_x := ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
  have h36_x := derivRicciTensor_eq_tau_mul_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
    d (U₁ x) (U₂ x)
  have hd_Ric := cov.derivRicciTensor_apply hU₁d hU₂d d
  rw [heq.mvfderiv_eq, mvfderiv_sub hRic_d (hlam.mul hg_d), mvfderiv_mul hlam hg_d]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hd_lam0,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hU₁d hU₂d d]
  have hmv_Ric :
      mvfderiv I (fun y ↦ cov.ricciTensor y (U₁ y) (U₂ y)) x d =
        cov.derivRicciTensor x (U₁ x) (U₂ x) d + cov.ricciTensor x (cov U₁ x d) (U₂ x) +
          cov.ricciTensor x (U₁ x) (cov U₂ x d) := by linarith
  rw [hmv_Ric, h36_x, hRic_x (cov U₁ x d) (U₂ x), hRic_x (U₁ x) (cov U₂ x d)]
  dsimp only [lam]
  ring

/-- **Ricci-commutation constraint on `∇ A` in the lightlike case when `τ_x ≠ 0`**:
if `A♯` is lightlike near `x`, `K` is a smooth conjugate null vector field near `x`, and
`τ_x = Ric_x(K_x, K_x) ≠ 0`, then for all `h, u, v, w ∈ T_x M`,
`A(v) A(u) ((∇_h A)_w - (λ / (n - 1)) g(h, w)) - A(v) A(h) ((∇_u A)_w - (λ / (n - 1)) g(u, w))`
`= (λ / (n - 1)) (-g(u, v) A(h) + g(h, v) A(u)) A(w)`. -/
theorem lightlike_covDeriv_commutator_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0)
    {K : Π y : M, TangentSpace I y} (hK_smooth : CMDiff ∞ (T% K))
    (hK : ∀ᶠ y in 𝓝 x, g y (K y) (K y) = 0 ∧ A y (K y) = -1)
    (htau : g.leviCivitaConnection.ricciTensor x (K x) (K x) ≠ 0)
    (h u v w : TangentSpace I x) :
    let cov := g.leviCivitaConnection
    let Ash : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (A y)
    let c : ℝ := B x (K x) / ((Module.finrank ℝ E : ℝ) - 1)
    A x v * A x u * (g x (cov Ash x h) w - c * g x h w) -
        A x v * A x h * (g x (cov Ash x u) w - c * g x u w) =
      c * (-g x u v * A x h + g x h v * A x u) * A x w := by
  intro cov Ash c
  obtain ⟨H, hH, rfl⟩ := exists_contMDiff_section_eq I E ∞ h
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hKx := hK.self_of_nhds
  have hnullx := hnull.self_of_nhds
  have hAAx : A x (g.sharp x (A x)) = 0 := apply_sharp_self_eq_zero_of_null hnullx
  have htau_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.ricciTensor y (K y) (K y)) :=
    fun y ↦ cov.contMDiffAt_ricciTensor_apply (hK_smooth y) (hK_smooth y)
  have hAZ_d : MDiffAt (fun y ↦ A y (Z y)) x :=
    (contMDiff_oneForm_apply A hZ).mdifferentiableAt (by simp)
  -- Expand each of the two second-derivative blocks `D(H, W)` and `D(W, H)`.
  have hblock (P Q : Π y : M, TangentSpace I y) (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q)) :
      mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (Q y)) x (P x) -
          cov.derivRicciTensor x (Y x) (Z x) (cov Q x (P x)) -
          cov.derivRicciTensor x (cov Y x (P x)) (Z x) (Q x) -
          cov.derivRicciTensor x (Y x) (cov Z x (P x)) (Q x) =
        cov.ricciTensor x (K x) (K x) * A x (P x) * A x (Q x) * A x (Y x) * A x (Z x) +
          cov.ricciTensor x (K x) (K x) * A x (Y x) * A x (Q x) *
            g x (cov Ash x (P x)) (Z x) := by
    have heqQ :
        (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (Q y)) =ᶠ[𝓝 x]
          ((fun y ↦ cov.ricciTensor y (K y) (K y) * A y (Q y) * A y (Y y)) *
            fun y ↦ A y (Z y)) := by
      filter_upwards [hnull, hK] with y hnully ⟨hKny, hKAy⟩
      have h36 := derivRicciTensor_eq_tau_mul_of_lightlike hcf hn hgr hnully hKny hKAy
        (Q y) (Y y) (Z y)
      dsimp only [cov, Pi.mul_apply]
      exact h36
    have hP_QY : MDiffAt (fun y ↦ cov.ricciTensor y (K y) (K y) * A y (Q y) * A y (Y y)) x :=
      ((htau_smooth.mul (contMDiff_oneForm_apply A hQ)).mul
        (contMDiff_oneForm_apply A hY)).mdifferentiableAt (by simp)
    have hd_prod := mvfderiv_tau_mul_oneForm_mul_eq hcf hn hgr hnull hK_smooth hK hQ hY (P x)
    have hd_AZ := mvfderiv_oneForm_apply_eq g A hZ x (P x)
    have h36_1 := derivRicciTensor_eq_tau_mul_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
      (cov Q x (P x)) (Y x) (Z x)
    have h36_2 := derivRicciTensor_eq_tau_mul_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
      (Q x) (cov Y x (P x)) (Z x)
    have h36_3 := derivRicciTensor_eq_tau_mul_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
      (Q x) (Y x) (cov Z x (P x))
    rw [heqQ.mvfderiv_eq, mvfderiv_mul hP_QY hAZ_d]
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp only at hd_prod
    rw [hd_prod, hd_AZ, h36_1, h36_2, h36_3]
    dsimp only [cov, Ash]
    ring
  have hcomm := secondDerivRicci_sub_swap g hH hW hY hZ x
  dsimp only at hcomm
  rw [hblock H W hH hW, hblock W H hW hH] at hcomm
  -- Evaluate `A x (cov.curvatureTensor x (H x) (W x) p)` via `curvatureTensor_eq_of_lightlike`.
  have hAR (p : TangentSpace I x) :
      A x (cov.curvatureTensor x (H x) (W x) p) =
        c * (g x (W x) p * A x (H x) - g x (H x) p * A x (W x)) := by
    rw [curvatureTensor_eq_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2 (H x) (W x) p]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hAAx, mul_zero, sub_zero, add_zero]
    dsimp only [c]
    ring
  have hRic := ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2
  have hskew :
      g x (cov.curvatureTensor x (H x) (W x) (Y x)) (Z x) +
        g x (Y x) (cov.curvatureTensor x (H x) (W x) (Z x)) = 0 := by
    have hs := g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x
      (H x) (W x) (Y x) (Z x)
    dsimp only [cov]
    linarith
  rw [hRic (cov.curvatureTensor x (H x) (W x) (Y x)) (Z x),
    hRic (Y x) (cov.curvatureTensor x (H x) (W x) (Z x)),
    hAR (Y x), hAR (Z x)] at hcomm
  have hprod :
      cov.ricciTensor x (K x) (K x) *
        ((A x (Y x) * A x (W x) * (g x (cov Ash x (H x)) (Z x) - c * g x (H x) (Z x)) -
            A x (Y x) * A x (H x) * (g x (cov Ash x (W x)) (Z x) - c * g x (W x) (Z x))) -
          c * (-g x (W x) (Y x) * A x (H x) + g x (H x) (Y x) * A x (W x)) * A x (Z x)) = 0 := by
    dsimp only [cov] at hcomm hskew ⊢
    linear_combination hcomm - B x (K x) * hskew
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left htau)

/-- **Vanishing of `τ_x = Ric_x(K_x, K_x)` when `λ_x = B_x(K_x) ≠ 0`**: transvecting the lightlike
Ricci-commutation identity with `K_x` and taking the metric trace yields `n = 2`, contradicting
`3 ≤ Module.finrank ℝ E`. -/
theorem ricciTensor_conjNull_self_eq_zero_of_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0)
    {K : Π y : M, TangentSpace I y} (hK_smooth : CMDiff ∞ (T% K))
    (hK : ∀ᶠ y in 𝓝 x, g y (K y) (K y) = 0 ∧ A y (K y) = -1)
    (hlam : B x (K x) ≠ 0) :
    g.leviCivitaConnection.ricciTensor x (K x) (K x) = 0 := by
  by_contra htau
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  let cov := g.leviCivitaConnection
  let Ash : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (A y)
  let c : ℝ := B x (K x) / ((Module.finrank ℝ E : ℝ) - 1)
  have hc : c ≠ 0 := div_ne_zero hlam hn1
  have hKx := hK.self_of_nhds
  let S (a b : TangentSpace I x) : ℝ := g x (cov Ash x a) b - c * g x a b
  have h37 (h u v w : TangentSpace I x) :
      A x v * A x u * S h w - A x v * A x h * S u w =
        c * (-g x u v * A x h + g x h v * A x u) * A x w :=
    lightlike_covDeriv_commutator_eq hcf hn hgr hnull hK_smooth hK htau h u v w
  -- Transvect `h37` with `u = K x, v = K x` to solve for `S h w`.
  have hS_eq (h w : TangentSpace I x) :
      S h w = -A x h * S (K x) w - c * g x h (K x) * A x w := by
    have hKK := h37 h (K x) (K x) w
    rw [hKx.1, hKx.2] at hKK
    linarith
  -- Substitute `hS_eq` back into `h37` at `w = K x` and cancel `c ≠ 0` and `A x (K x) = -1`.
  have hdesc (h u v : TangentSpace I x) :
      -A x v * A x u * g x h (K x) + A x v * A x h * g x u (K x) =
        -g x u v * A x h + g x h v * A x u := by
    have hK_w := h37 h u v (K x)
    rw [hS_eq h (K x), hS_eq u (K x), hKx.2] at hK_w
    have hmul :
        c * ((-A x v * A x u * g x h (K x) + A x v * A x h * g x u (K x)) -
          (-g x u v * A x h + g x h v * A x u)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)
  -- Set `h = K x` to express `g x u v` as a rank-two bilinear form.
  have hg_eq (u v : TangentSpace I x) :
      g x u v = -A x v * g x u (K x) - g x (K x) v * A x u := by
    have hspec := hdesc (K x) u v
    rw [hKx.1, hKx.2] at hspec
    linarith
  -- Take the metric trace over `(u, v)` in a dual basis `(d, b)` of `TangentSpace I x`.
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let d' := (g x).toBilinForm.dualBasis (g.nondegenerate x) d
  have htr : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    have hm := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis
      (g x).toBilinForm (g.nondegenerate x) (g x).toBilinForm b
    rw [LinearMap.BilinForm.metricTrace_self] at hm
    conv_lhs at hm => rw [TauCeti.finrank_tangentSpace]
    exact hm.symm
  have hexp_d : K x = ∑ i, g x (b i) (K x) • d i := by
    conv_lhs => rw [← d.sum_repr (K x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm x (b i) (K x)]
  have hexp_b : K x = ∑ i, g x (d i) (K x) • b i := by
    have hd' (i : Fin (Module.finrank ℝ (TangentSpace I x))) : d' i = b i := by
      simp only [d', d, LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b]
    conv_lhs => rw [← d'.sum_repr (K x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm x (d i) (K x), hd' i]
  have hsum1 : ∑ i, A x (b i) * g x (d i) (K x) = -1 := by
    have hAK : A x (K x) = ∑ i, g x (d i) (K x) * A x (b i) := by
      conv_lhs => rw [hexp_b]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hKx.2] at hAK
    linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ mul_comm (A x (b i))
      (g x (d i) (K x))]
  have hsum2 : ∑ i, g x (K x) (b i) * A x (d i) = -1 := by
    have hAK : A x (K x) = ∑ i, g x (b i) (K x) * A x (d i) := by
      conv_lhs => rw [hexp_d]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hKx.2] at hAK
    have hcomm_sum :
        ∑ i, g x (K x) (b i) * A x (d i) = ∑ i, g x (b i) (K x) * A x (d i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [g.apply_comm x (K x) (b i)]
    linarith
  have hsum_g :
      ∑ i, g x (d i) (b i) =
        -(∑ i, A x (b i) * g x (d i) (K x)) - ∑ i, g x (K x) (b i) * A x (d i) := by
    simp only [hg_eq (d _) (b _), sub_eq_add_neg, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  rw [htr, hsum1, hsum2] at hsum_g
  linarith

/-- **Pointwise Einstein reduction in the locally lightlike regime**: on a locally conformally flat
`(GR)_n` pseudo-Riemannian manifold of dimension `n ≥ 3`, if `A_x ≠ 0`, `A♯` is lightlike on a
neighborhood of `x`, and `B_x ≠ 0 ∨ R(x) ≠ 0`, then
`Ric_x(u, v) = (R(x) / n) g_x(u, v)` for all `u, v ∈ T_x M`. -/
theorem ricciTensor_eq_scalarCurvature_div_of_eventually_lightlike
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) {x : M}
    (hAx : A x ≠ 0)
    (hnull : ∀ᶠ y in 𝓝 x, g y (g.sharp y (A y)) (g.sharp y (A y)) = 0)
    (hBR : B x ≠ 0 ∨ g.scalarCurvature g.leviCivitaConnection x ≠ 0)
    (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      (g.scalarCurvature g.leviCivitaConnection x / (Module.finrank ℝ E : ℝ)) * g x u v := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  obtain ⟨K, hK_smooth, hK⟩ := exists_contMDiff_conjugateNull_nhds hAx hnull
  have hKx := hK.self_of_nhds
  have hnullx := hnull.self_of_nhds
  have hScal := (scalarCurvature_eq_and_mvfderiv_eq_zero_of_lightlike hcf hn hgr hnullx hKx.2).1
  have hB_eq := (oneForm_B_eq_neg_lambda_smul_of_lightlike hcf hn hgr hnullx hKx.2).2
  have hlam : B x (K x) ≠ 0 := by
    intro hlam0
    rcases hBR with hBx | hRx
    · refine hBx ?_
      rw [hB_eq, hlam0, neg_zero, zero_smul]
    · refine hRx ?_
      rw [hScal, hlam0, mul_zero]
  have htau0 : g.leviCivitaConnection.ricciTensor x (K x) (K x) = 0 :=
    ricciTensor_conjNull_self_eq_zero_of_lightlike hcf hn hgr hnull hK_smooth hK hlam
  rw [ricciTensor_eq_lambda_add_tau_of_lightlike hcf hn hgr hnullx hKx.1 hKx.2 u v,
    htau0, hScal, mul_div_cancel_left₀ _ hn0]
  ring

end LocalLightlikeAndEinstein

end Papers.arxiv_2107_05389
