module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "The Schwarzian
   derivative and Euler--Lagrange equations", arXiv:2112.08712 (v1),
   https://arxiv.org/abs/2112.08712, DOI: https://doi.org/10.1016/j.geomphys.2022.104665.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Papers.arxiv_2112_08712.LinearizedEquation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotient Jet Projection, Projective Tangent Curves, and Osculating Duality

This module formalizes the differential-geometric construction of the field of curves in the
projective tangent bundle $P(T\mathcal{M})$ of the solution space $\mathcal{M} =
J^3(\mathbb{R}, \mathbb{R}) / X_F$ and its osculating-hyperplane projective duality for §2.3 of
Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange equations* (`arXiv:2112.08712v1`)
under standard Lean axioms.

## Main declarations

- `totalJet3Equiv`, `totalJet3Equiv_jetAt`: canonical equivalence between the manifold 3-jet total
  space `(t : ℝ) × Manifold.JetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 t` and `Jet3`.
- `jetVecQ`, `jetVecR`, `jetTangentVertProj`, `quotientTangentProj`,
  `ker_quotientTangentProj_eq_span_totalDerivVec`, `quotientTangentEquiv`: coordinate jet vectors
  $\partial_q, \partial_r$, quotient tangent projection $\pi_* \colon T_{j^3 u(t)} J^3(\mathbb{R},
  \mathbb{R}) \to T_u \mathcal{M}$ with kernel $\mathbb{R} X_F(j^3 u(t))$, and induced quotient
  linear equivalence $(T_{j^3 u(t)} J^3 / \mathbb{R} X_F) \simeq_{\mathbb{R}} T_u \mathcal{M}$.
- `fundamentalProjCurve`, `fundamentalProjCurve_subspace_eq_map_span`,
  `mem_fundamentalProjCurve_subspace_iff`: canonical curve $t \mapsto
  \mathbb{P}(\pi_*(\mathrm{span}(\partial_r|_{j^3 u(t)})))$ in $\mathbb{P}(T_u \mathcal{M})$ and
  characterization via $v(t) = v'(t) = v''(t) = 0$.
- `IsOsculatingDualVec`, `mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating`,
  `expModelBasisCurve`, `isOsculatingDualVec_expModelBasisCurve`,
  `tanModelBasisCurve`, `isOsculatingDualVec_tanModelBasisCurve`,
  `idModelBasisCurve`, `isOsculatingDualVec_idModelBasisCurve`: projective duality bridge between
  `fundamentalProjCurve` and osculating hyperplanes of fundamental solution curves.

## Source correspondence

- §2.3, Proof of Theorem 2.4 (`line 210`): `totalJet3Equiv`, `quotientTangentProj`,
  `ker_quotientTangentProj_eq_span_totalDerivVec`, `quotientTangentEquiv`, `fundamentalProjCurve`,
  `fundamentalProjCurve_subspace_eq_map_span`, `mem_fundamentalProjCurve_subspace_iff`.
- §2.3, Proof of Theorem 2.4 (`line 226`): `IsOsculatingDualVec`,
  `mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating`, `expModelBasisCurve`,
  `isOsculatingDualVec_expModelBasisCurve`, `tanModelBasisCurve`,
  `isOsculatingDualVec_tanModelBasisCurve`, `idModelBasisCurve`,
  `isOsculatingDualVec_idModelBasisCurve`.

## Formalization Notes

In `main.tex` (`arXiv:2112.08712v1`, §2.3, `line 210`), the vertical
fiber generator of $J^3(\mathbb{R}, \mathbb{R}) \to J^2(\mathbb{R}, \mathbb{R})$ is printed as
$\partial_q$ in $\pi_*(\mathrm{span}(\partial_q))$, whereas for fourth-order equations (and for the
osculating-hyperplane dual curves on `line 226` and Theorem 2.4(a)–(c)) the highest-derivative
vertical generator is $\partial_r$ (`jetVecR`); see `README.md#formalization-notes` and
`partialQ_projCurve_not_equiv_rationalNormalCurve` in `ProjectiveClassification.lean`.
-/

public section

open Filter Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace Papers.arxiv_2112_08712

section ManifoldJetBridge

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k m : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hkm : k + m ≤ n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (Nat.cast_le.mpr (by omega))
  | succ k ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [iteratedDeriv_succ']
    exact ih (n := n') (hf.derivWithin (m := (n' : WithTop ℕ∞)) (by exact_mod_cast le_rfl))
      (by omega)

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv hf hk).differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hn : 2 ≤ n) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (k := 1) hn

private lemma continuousMultilinearMap_fin_real_ext {k : ℕ}
    {A B : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ}
    (h : A (fun _ ↦ 1) = B (fun _ ↦ 1)) : A = B := by
  ext
  exact h

private lemma hasSameJetAt_three_real_iff (t : ℝ)
    (φ ψ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    Manifold.HasSameJetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 t φ ψ ↔
      jet3Prolong φ t = jet3Prolong ψ t := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (φ : ℝ → ℝ) := φ.contMDiff
  have hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (ψ : ℝ → ℝ) := ψ.contMDiff
  rw [Manifold.hasSameJetAt_iff_extChartAt hφ hψ]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    Function.id_comp, Function.comp_id, id_eq]
  constructor
  · rintro ⟨h0, hk⟩
    have h_it : ∀ k ≤ 3, iteratedDeriv k (φ : ℝ → ℝ) t = iteratedDeriv k (ψ : ℝ → ℝ) t := by
      intro k hk3
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, hk k hk3]
    have h1 : deriv (φ : ℝ → ℝ) t = deriv (ψ : ℝ → ℝ) t := by
      simpa only [iteratedDeriv_one] using h_it 1 (by omega)
    rw [jet3Prolong_def, jet3Prolong_def, h0, h1, h_it 2 (by omega), h_it 3 (by omega)]
  · intro hj
    have h0 : φ t = ψ t := by simpa using congrArg (fun z : Jet3 ↦ z.2.1) hj
    have h1 : deriv (φ : ℝ → ℝ) t = deriv (ψ : ℝ → ℝ) t := by
      simpa using congrArg (fun z : Jet3 ↦ z.2.2.1) hj
    have h2 : iteratedDeriv 2 (φ : ℝ → ℝ) t = iteratedDeriv 2 (ψ : ℝ → ℝ) t := by
      simpa using congrArg (fun z : Jet3 ↦ z.2.2.2.1) hj
    have h3 : iteratedDeriv 3 (φ : ℝ → ℝ) t = iteratedDeriv 3 (ψ : ℝ → ℝ) t := by
      simpa using congrArg (fun z : Jet3 ↦ z.2.2.2.2) hj
    refine ⟨h0, fun k hk ↦ continuousMultilinearMap_fin_real_ext ?_⟩
    rw [← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv]
    interval_cases k
    · simpa using h0
    · simpa [iteratedDeriv_one] using h1
    · exact h2
    · exact h3

private noncomputable def taylorJet3Map (z : Jet3) : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun τ ↦ z.2.1 + z.2.2.1 * (τ - z.1) + (z.2.2.2.1 / 2) * (τ - z.1) ^ 2 +
      (z.2.2.2.2 / 6) * (τ - z.1) ^ 3,
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) _).contMDiff⟩

private lemma jet3Prolong_taylorJet3Map (z : Jet3) :
    jet3Prolong (taylorJet3Map z) z.1 = z := by
  rcases z with ⟨t, x, p, q, r⟩
  let g : ℝ → ℝ := fun τ ↦ x + p * (τ - t) + (q / 2) * (τ - t) ^ 2 + (r / 6) * (τ - t) ^ 3
  have hg_eq : (taylorJet3Map (t, x, p, q, r) : ℝ → ℝ) = g := rfl
  have hd1 : deriv g = fun τ ↦ p + q * (τ - t) + (r / 2) * (τ - t) ^ 2 := by
    ext τ
    exact ((((((hasDerivAt_const τ x).fun_add
      (((hasDerivAt_id' τ).sub_const t).const_mul p)).fun_add
      ((((hasDerivAt_id' τ).sub_const t).fun_pow 2).const_mul (q / 2))).fun_add
      ((((hasDerivAt_id' τ).sub_const t).fun_pow 3).const_mul (r / 6)))).congr_deriv
      (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun τ ↦ q + r * (τ - t) := by
    ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((((hasDerivAt_const τ p).fun_add
      (((hasDerivAt_id' τ).sub_const t).const_mul q)).fun_add
      ((((hasDerivAt_id' τ).sub_const t).fun_pow 2).const_mul (r / 2)))).congr_deriv
      (by ring)).deriv
  have hd3 : iteratedDeriv 3 g t = r := by
    rw [iteratedDeriv_succ, hd2]
    exact ((((hasDerivAt_const t q).fun_add
      (((hasDerivAt_id' t).sub_const t).const_mul r))).congr_deriv (by ring)).deriv
  rw [hg_eq, jet3Prolong_def, hd3]
  have hd1_t : deriv g t = p := by rw [hd1]; ring
  have hd2_t : iteratedDeriv 2 g t = q := by rw [hd2]; ring
  have hg_t : g t = x := by dsimp only [g]; ring
  rw [hg_t, hd1_t, hd2_t]

/-- Canonical coordinate bijection from the manifold 3-jet total space
`(t : ℝ) × Manifold.JetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 t` onto `Jet3 = ℝ × ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def totalJet3Equiv :
    ((t : ℝ) × Manifold.JetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (M := ℝ) (N := ℝ) 3 t) ≃ Jet3 where
  toFun p := Quotient.liftOn p.2 (fun φ ↦ jet3Prolong φ p.1)
    (fun φ ψ h ↦ (hasSameJetAt_three_real_iff p.1 φ ψ).mp h)
  invFun z := ⟨z.1, Manifold.jetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 z.1 (taylorJet3Map z)⟩
  left_inv := by
    rintro ⟨t, j⟩
    refine Quotient.inductionOn j fun φ ↦ ?_
    change (⟨(jet3Prolong (φ : ℝ → ℝ) t).1,
        Manifold.jetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 (jet3Prolong (φ : ℝ → ℝ) t).1
          (taylorJet3Map (jet3Prolong (φ : ℝ → ℝ) t))⟩ :
      (τ : ℝ) × Manifold.JetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (M := ℝ) (N := ℝ) 3 τ) =
        ⟨t, Manifold.jetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 t φ⟩
    rw [jet3Prolong_fst]
    congr 1
    rw [Manifold.jetAt_eq_iff, hasSameJetAt_three_real_iff]
    simpa using jet3Prolong_taylorJet3Map (jet3Prolong (φ : ℝ → ℝ) t)
  right_inv z := jet3Prolong_taylorJet3Map z

/-- Evaluating `totalJet3Equiv` on `(t, j_t^3 φ)` produces the 3-jet prolongation
`jet3Prolong φ t`. -/
@[simp, grind =]
theorem totalJet3Equiv_jetAt (t : ℝ) (φ : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    totalJet3Equiv ⟨t, Manifold.jetAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 3 t φ⟩ = jet3Prolong φ t := by
  rfl

end ManifoldJetBridge

section QuotientTangentProjection

/-- Coordinate tangent vector $\partial_q = (0, 0, 0, 1, 0)$ along the second-derivative coordinate
$q = u''$ of $J^3(\mathbb{R}, \mathbb{R})$. -/
def jetVecQ : Jet3 := (0, 0, 0, 1, 0)

theorem jetVecQ_def : jetVecQ = ((0, 0, 0, 1, 0) : Jet3) := by rfl

/-- Coordinate tangent vector $\partial_r = (0, 0, 0, 0, 1)$ along the top third-derivative fiber
coordinate $r = u'''$ of $J^3(\mathbb{R}, \mathbb{R}) \to J^2(\mathbb{R}, \mathbb{R})$. -/
def jetVecR : Jet3 := (0, 0, 0, 0, 1)

theorem jetVecR_def : jetVecR = ((0, 0, 0, 0, 1) : Jet3) := by rfl

/-- Vertical Cauchy-data projection on $T_{j^3 u(t)} J^3(\mathbb{R}, \mathbb{R})$ subtracting the
flow component along $X_F(j^3 u(t))$. -/
noncomputable def jetTangentVertProj (u : ℝ → ℝ) (t : ℝ) : Jet3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun w := ![w.2.1 - deriv u t * w.1, w.2.2.1 - iteratedDeriv 2 u t * w.1,
    w.2.2.2.1 - iteratedDeriv 3 u t * w.1, w.2.2.2.2 - iteratedDeriv 4 u t * w.1]
  map_add' w₁ w₂ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c w := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem jetTangentVertProj_apply (u : ℝ → ℝ) (t : ℝ) (w : Jet3) :
    jetTangentVertProj u t w =
      ![w.2.1 - deriv u t * w.1, w.2.2.1 - iteratedDeriv 2 u t * w.1,
        w.2.2.2.1 - iteratedDeriv 3 u t * w.1, w.2.2.2.2 - iteratedDeriv 4 u t * w.1] := by
  rfl

/-- Differential $\pi_* \colon T_{j^3 u(t)} J^3(\mathbb{R}, \mathbb{R}) \to T_u \mathcal{M}$ of the
canonical quotient map $\pi \colon J^3(\mathbb{R}, \mathbb{R}) \to \mathcal{M} = J^3 / X_F$ at
$j^3 u(t)$. -/
noncomputable def quotientTangentProj {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    Jet3 →ₗ[ℝ] LinearizedSolSpace I u :=
  (jet3LinearEquiv hI_conv hI_open hu hp hel t).symm.toLinearMap.comp (jetTangentVertProj u t.1)

theorem quotientTangentProj_def {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    quotientTangentProj hI_conv hI_open hu hp hel t =
      (jet3LinearEquiv hI_conv hI_open hu hp hel t).symm.toLinearMap.comp
        (jetTangentVertProj u t.1) := by
  rfl

/-- Evaluating `jet3EvalMap` on $\pi_*(w)$ recovers the vertical Cauchy-data vector
`jetTangentVertProj u t.1 w`. -/
theorem jet3EvalMap_quotientTangentProj {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) (w : Jet3) :
    jet3EvalMap I u t (quotientTangentProj hI_conv hI_open hu hp hel t w) =
      jetTangentVertProj u t.1 w := by
  rw [quotientTangentProj_def, LinearMap.comp_apply,
    ← jet3LinearEquiv_apply hI_conv hI_open hu hp hel t]
  exact (jet3LinearEquiv hI_conv hI_open hu hp hel t).apply_symm_apply _

/-- Surjectivity of $\pi_* \colon T_{j^3 u(t)} J^3(\mathbb{R}, \mathbb{R}) \to T_u \mathcal{M}$. -/
theorem quotientTangentProj_surjective {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    Function.Surjective (quotientTangentProj hI_conv hI_open hu hp hel t) := by
  intro v
  let j := jet3EvalMap I u t v
  refine ⟨(0, j 0, j 1, j 2, j 3), ?_⟩
  apply (jet3LinearEquiv hI_conv hI_open hu hp hel t).injective
  rw [jet3LinearEquiv_apply, jet3EvalMap_quotientTangentProj, jet3LinearEquiv_apply]
  ext i; fin_cases i <;> simp [j]

/-- The kernel of $\pi_*$ at $j^3 u(t)$ is precisely the line spanned by the Cartan total
derivative vector $X_F(j^3 u(t)) = \mathrm{totalDerivVec}\;F\;(j^3 u(t))$. -/
theorem ker_quotientTangentProj_eq_span_totalDerivVec {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    LinearMap.ker (quotientTangentProj hI_conv hI_open hu hp hel t) =
      ℝ ∙ totalDerivVec eulerLagrangeJetRHS (jet3Prolong u t.1) := by
  have hu4 : iteratedDeriv 4 u t.1 = eulerLagrangeJetRHS (jet3Prolong u t.1) :=
    (satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS (hp t.1 t.2)).mp (hel t.1 t.2)
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hw
    have hj : jetTangentVertProj u t.1 w = 0 := by
      rw [← jet3EvalMap_quotientTangentProj hI_conv hI_open hu hp hel t w, hw, map_zero]
    refine ⟨w.1, ?_⟩
    have h0 : w.2.1 - deriv u t.1 * w.1 = 0 := by simpa using congrFun hj 0
    have h1 : w.2.2.1 - iteratedDeriv 2 u t.1 * w.1 = 0 := by simpa using congrFun hj 1
    have h2 : w.2.2.2.1 - iteratedDeriv 3 u t.1 * w.1 = 0 := by simpa using congrFun hj 2
    have h3 : w.2.2.2.2 - iteratedDeriv 4 u t.1 * w.1 = 0 := by simpa using congrFun hj 3
    rcases w with ⟨wt, wu, wp, wq, wr⟩
    rw [totalDerivVec_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, ← hu4]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h0 h1 h2 h3 ⊢
    exact ⟨trivial, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨c, rfl⟩
    apply (jet3LinearEquiv hI_conv hI_open hu hp hel t).injective
    rw [map_zero, jet3LinearEquiv_apply, jet3EvalMap_quotientTangentProj]
    ext i; fin_cases i <;>
      simp [totalDerivVec_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, hu4, mul_comm]

/-- Canonical linear equivalence $(T_{j^3 u(t)} J^3(\mathbb{R}, \mathbb{R}) / \mathbb{R} X_F)
\simeq_{\mathbb{R}} T_u \mathcal{M}$ induced by $\pi_*$. -/
noncomputable def quotientTangentEquiv {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    (Jet3 ⧸ (ℝ ∙ totalDerivVec eulerLagrangeJetRHS (jet3Prolong u t.1))) ≃ₗ[ℝ]
      LinearizedSolSpace I u :=
  (Submodule.quotEquivOfEq _ _
    (ker_quotientTangentProj_eq_span_totalDerivVec hI_conv hI_open hu hp hel t).symm).trans
    ((quotientTangentProj hI_conv hI_open hu hp hel t).quotKerEquivOfSurjective
      (quotientTangentProj_surjective hI_conv hI_open hu hp hel t))

@[simp, grind =]
theorem quotientTangentEquiv_mk {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) (w : Jet3) :
    quotientTangentEquiv hI_conv hI_open hu hp hel t (Submodule.Quotient.mk w) =
      quotientTangentProj hI_conv hI_open hu hp hel t w := by
  rfl

/-- Cauchy 3-jet of $\pi_*(\partial_r)$ at $t$: $(0, 0, 0, 1)$. -/
theorem jet3EvalMap_quotientTangentProj_jetVecR {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    jet3EvalMap I u t (quotientTangentProj hI_conv hI_open hu hp hel t jetVecR) =
      ![0, 0, 0, 1] := by
  rw [jet3EvalMap_quotientTangentProj, jetTangentVertProj_apply, jetVecR_def]
  ext i; fin_cases i <;> simp

/-- Cauchy 3-jet of $\pi_*(\partial_q)$ at $t$: $(0, 0, 1, 0)$. -/
theorem jet3EvalMap_quotientTangentProj_jetVecQ {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    jet3EvalMap I u t (quotientTangentProj hI_conv hI_open hu hp hel t jetVecQ) =
      ![0, 0, 1, 0] := by
  rw [jet3EvalMap_quotientTangentProj, jetTangentVertProj_apply, jetVecQ_def]
  ext i; fin_cases i <;> simp

/-- Nonvanishing of $\pi_*(\partial_r) \in T_u \mathcal{M}$. -/
theorem quotientTangentProj_jetVecR_ne_zero {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    quotientTangentProj hI_conv hI_open hu hp hel t jetVecR ≠ 0 := by
  intro h0
  have hj := congrFun (congrArg (jet3EvalMap I u t) h0) 3
  rw [jet3EvalMap_quotientTangentProj_jetVecR, map_zero] at hj
  norm_num at hj

/-- Nonvanishing of $\pi_*(\partial_q) \in T_u \mathcal{M}$. -/
theorem quotientTangentProj_jetVecQ_ne_zero {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    quotientTangentProj hI_conv hI_open hu hp hel t jetVecQ ≠ 0 := by
  intro h0
  have hj := congrFun (congrArg (jet3EvalMap I u t) h0) 2
  rw [jet3EvalMap_quotientTangentProj_jetVecQ, map_zero] at hj
  norm_num at hj

/-- The canonical curve $t \mapsto \mathbb{P}(\pi_*(\mathrm{span}(\partial_r|_{j^3 u(t)})))$ in the
projective tangent space $\mathbb{P}(T_u \mathcal{M}) = \mathbb{P}(\mathbb{R},
\mathrm{LinearizedSolSpace}\;I\;u)$ of a fourth-order Euler–Lagrange solution $u$. -/
noncomputable def fundamentalProjCurve {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    ℙ ℝ (LinearizedSolSpace I u) :=
  Projectivization.mk ℝ (quotientTangentProj hI_conv hI_open hu hp hel t jetVecR)
    (quotientTangentProj_jetVecR_ne_zero hI_conv hI_open hu hp hel t)

theorem fundamentalProjCurve_def {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    fundamentalProjCurve hI_conv hI_open hu hp hel t =
      Projectivization.mk ℝ (quotientTangentProj hI_conv hI_open hu hp hel t jetVecR)
        (quotientTangentProj_jetVecR_ne_zero hI_conv hI_open hu hp hel t) := by
  rfl

/-- The 1-dimensional subspace represented by `fundamentalProjCurve` at $t$ equals
$\pi_*(\mathrm{span}(\partial_r))$. -/
theorem fundamentalProjCurve_subspace_eq_map_span {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I) :
    (fundamentalProjCurve hI_conv hI_open hu hp hel t).submodule =
      Submodule.map (quotientTangentProj hI_conv hI_open hu hp hel t) (ℝ ∙ jetVecR) := by
  rw [fundamentalProjCurve_def, Projectivization.submodule_mk, Submodule.map_span,
    Set.image_singleton]

/-- A linearized solution $v \in T_u \mathcal{M}$ lies in the 1-dimensional subspace
`fundamentalProjCurve ... t` if and only if $v(t) = v'(t) = v''(t) = 0$. -/
theorem mem_fundamentalProjCurve_subspace_iff {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t : I)
    (v : LinearizedSolSpace I u) :
    v ∈ (fundamentalProjCurve hI_conv hI_open hu hp hel t).submodule ↔
      v.1 t = 0 ∧ deriv (extendZero I v.1) t.1 = 0 ∧
        iteratedDeriv 2 (extendZero I v.1) t.1 = 0 := by
  rw [fundamentalProjCurve_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hv
    have hj : jet3EvalMap I u t v = a • ![0, 0, 0, 1] := by
      rw [← ha, map_smul, jet3EvalMap_quotientTangentProj_jetVecR]
    have h0 := congrFun hj 0
    have h1 := congrFun hj 1
    have h2 := congrFun hj 2
    rw [jet3EvalMap_apply] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨iteratedDeriv 3 (extendZero I v.1) t.1, ?_⟩
    apply (jet3LinearEquiv hI_conv hI_open hu hp hel t).injective
    rw [jet3LinearEquiv_apply, map_smul, jet3EvalMap_quotientTangentProj_jetVecR,
      jet3LinearEquiv_apply, jet3EvalMap_apply]
    ext i; fin_cases i <;> simp [h0, h1, h2]

end QuotientTangentProjection

section OsculatingDualCurves

/-- Predicate asserting that a nonzero dual coordinate vector $c = (\alpha, \beta, \gamma, \delta)
\in \mathbb{R}^4$ defines the osculating hyperplane to a basis curve $\Phi \colon \mathbb{R} \to
\mathbb{R}^4$ at $t$: $\langle c, \Phi(t) \rangle = \langle c, \Phi'(t) \rangle =
\langle c, \Phi''(t) \rangle = 0$. -/
def IsOsculatingDualVec (Φ : ℝ → Fin 4 → ℝ) (t : ℝ) (c : Fin 4 → ℝ) : Prop :=
  c ≠ 0 ∧ (∑ i : Fin 4, c i * Φ t i = 0) ∧
    (∑ i : Fin 4, c i * deriv (fun τ ↦ Φ τ i) t = 0) ∧
    (∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Φ τ i) t = 0)

theorem isOsculatingDualVec_def (Φ : ℝ → Fin 4 → ℝ) (t : ℝ) (c : Fin 4 → ℝ) :
    IsOsculatingDualVec Φ t c = (c ≠ 0 ∧ (∑ i : Fin 4, c i * Φ t i = 0) ∧
      (∑ i : Fin 4, c i * deriv (fun τ ↦ Φ τ i) t = 0) ∧
      (∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Φ τ i) t = 0)) := by
  rfl

@[simp, grind =]
theorem isOsculatingDualVec_iff {Φ : ℝ → Fin 4 → ℝ} {t : ℝ} {c : Fin 4 → ℝ} :
    IsOsculatingDualVec Φ t c ↔ c ≠ 0 ∧ (∑ i : Fin 4, c i * Φ t i = 0) ∧
      (∑ i : Fin 4, c i * deriv (fun τ ↦ Φ τ i) t = 0) ∧
      (∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Φ τ i) t = 0) := by
  exact Iff.rfl

/-- **Osculating-hyperplane projective duality theorem**: if
$e \colon \mathbb{R}^4 \simeq_{\mathbb{R}} T_u \mathcal{M}$ parametrizes linearized solutions as
$v(\tau) = \sum_{i=0}^3 c_i \Phi_i(\tau)$ for a $C^2$ basis curve $\Phi$, then
$[c] \in \mathbb{P}(\mathbb{R}^4)$ maps under `Projectivization.mapEquiv e` to
`fundamentalProjCurve ... t` iff $c$ is an osculating dual vector to $\Phi$ at $t$. -/
theorem mapEquiv_mk_eq_fundamentalProjCurve_iff_osculating {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] LinearizedSolSpace I u) (Φ : ℝ → Fin 4 → ℝ) (t : I)
    (hΦ_cd : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun τ ↦ Φ τ i) t.1)
    (he_eval : ∀ (c : Fin 4 → ℝ) (x : I), (e c).1 x = ∑ i : Fin 4, c i * Φ x.1 i)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    Projectivization.mapEquiv e (Projectivization.mk ℝ c hc) =
        fundamentalProjCurve hI_conv hI_open hu hp hel t ↔
      IsOsculatingDualVec Φ t.1 c := by
  have hev_lin : extendZero I (e c).1 =ᶠ[𝓝 t.1] fun τ ↦ ∑ i : Fin 4, c i * Φ τ i := by
    filter_upwards [hI_open.mem_nhds t.2] with τ hτ
    rw [extendZero_apply_mem (e c).1 ⟨τ, hτ⟩, he_eval c ⟨τ, hτ⟩]
  have hd_nbd : ∀ᶠ τ in 𝓝 t.1, ∀ i : Fin 4, ContDiffAt ℝ 2 (fun s ↦ Φ s i) τ := by
    rw [Filter.eventually_all]
    exact fun i ↦ (hΦ_cd i).eventually (by norm_num)
  have hd1_ev : deriv (fun τ ↦ ∑ i : Fin 4, c i * Φ τ i) =ᶠ[𝓝 t.1]
      fun τ ↦ ∑ i : Fin 4, c i * deriv (fun s ↦ Φ s i) τ :=
    hd_nbd.mono fun τ hτ ↦
      (HasDerivAt.fun_sum fun i _ ↦
        (((hτ i).differentiableAt (by norm_num)).hasDerivAt).const_mul (c i)).deriv
  have hd1_eq : deriv (extendZero I (e c).1) t.1 =
      ∑ i : Fin 4, c i * deriv (fun τ ↦ Φ τ i) t.1 :=
    hev_lin.deriv_eq.trans hd1_ev.eq_of_nhds
  have hd2_eq : iteratedDeriv 2 (extendZero I (e c).1) t.1 =
      ∑ i : Fin 4, c i * iteratedDeriv 2 (fun τ ↦ Φ τ i) t.1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_lin.deriv.deriv_eq, hd1_ev.deriv_eq]
    exact (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_deriv (hΦ_cd i) (n := 2) (by norm_num)).const_mul (c i)).deriv
  have h0_eq : (e c).1 t = ∑ i : Fin 4, c i * Φ t.1 i := he_eval c t
  rw [Projectivization.mapEquiv_mk, isOsculatingDualVec_iff, ← h0_eq, ← hd1_eq, ← hd2_eq]
  constructor
  · intro hmk
    have hmem : e c ∈ (fundamentalProjCurve hI_conv hI_open hu hp hel t).submodule := by
      rw [← hmk, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self (e c)
    rw [mem_fundamentalProjCurve_subspace_iff] at hmem
    exact ⟨hc, hmem⟩
  · rintro ⟨-, h0, h1, h2⟩
    have hmem : e c ∈ (fundamentalProjCurve hI_conv hI_open hu hp hel t).submodule :=
      (mem_fundamentalProjCurve_subspace_iff hI_conv hI_open hu hp hel t (e c)).mpr ⟨h0, h1, h2⟩
    rw [fundamentalProjCurve_def, Projectivization.submodule_mk,
      Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [fundamentalProjCurve_def, Projectivization.mk_eq_mk_iff' ℝ]
    exact ⟨a, ha⟩

/-- Fundamental linearized basis curve $t \mapsto (e^t, t e^t, e^{2t}, 1)$ at $u(t) = e^t$. -/
noncomputable def expModelBasisCurve (t : ℝ) : Fin 4 → ℝ :=
  ![Real.exp t, t * Real.exp t, Real.exp (2 * t), 1]

theorem expModelBasisCurve_def (t : ℝ) :
    expModelBasisCurve t = ![Real.exp t, t * Real.exp t, Real.exp (2 * t), 1] := by rfl

/-- Explicit osculating dual vector $(2t, -2, e^{-t}, -e^t)$ to `expModelBasisCurve` at every
$t \in \mathbb{R}$. -/
theorem isOsculatingDualVec_expModelBasisCurve (t : ℝ) :
    IsOsculatingDualVec expModelBasisCurve t ![2 * t, -2, Real.exp (-t), -Real.exp t] := by
  have hc : (![2 * t, -2, Real.exp (-t), -Real.exp t] : Fin 4 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; norm_num at this
  have hd0_1 : deriv (fun τ ↦ expModelBasisCurve τ 0) t = Real.exp t := by
    change deriv Real.exp t = Real.exp t; exact congrFun Real.deriv_exp t
  have hd0_2 : iteratedDeriv 2 (fun τ ↦ expModelBasisCurve τ 0) t = Real.exp t := by
    change iteratedDeriv 2 Real.exp t = Real.exp t
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hd1_ev : deriv (fun τ ↦ τ * Real.exp τ) = fun τ ↦ (1 + τ) * Real.exp τ := by
    ext τ; exact (((hasDerivAt_id' τ).fun_mul (Real.hasDerivAt_exp τ)).congr_deriv (by ring)).deriv
  have hd1_1 : deriv (fun τ ↦ expModelBasisCurve τ 1) t = (1 + t) * Real.exp t :=
    congrFun hd1_ev t
  have hd1_2 : iteratedDeriv 2 (fun τ ↦ expModelBasisCurve τ 1) t = (2 + t) * Real.exp t := by
    change iteratedDeriv 2 (fun τ ↦ τ * Real.exp τ) t = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev]
    exact (((((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_mul
      (Real.hasDerivAt_exp t))).congr_deriv (by ring)).deriv
  have hd2_ev : deriv (fun τ ↦ Real.exp (2 * τ)) = fun τ ↦ 2 * Real.exp (2 * τ) := by
    ext τ; exact ((((hasDerivAt_id' τ).const_mul (2 : ℝ)).exp).congr_deriv (by ring)).deriv
  have hd2_1 : deriv (fun τ ↦ expModelBasisCurve τ 2) t = 2 * Real.exp (2 * t) :=
    congrFun hd2_ev t
  have hd2_2 : iteratedDeriv 2 (fun τ ↦ expModelBasisCurve τ 2) t = 4 * Real.exp (2 * t) := by
    change iteratedDeriv 2 (fun τ ↦ Real.exp (2 * τ)) t = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_ev]
    exact (((((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).const_mul 2).congr_deriv (by ring)).deriv
  have hd3_1 : deriv (fun τ ↦ expModelBasisCurve τ 3) t = 0 := deriv_const t 1
  have hd3_2 : iteratedDeriv 2 (fun τ ↦ expModelBasisCurve τ 3) t = 0 := by
    change iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) t = 0
    simp [iteratedDeriv_succ]
  have htwo : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [isOsculatingDualVec_iff]
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, Fin.isValue, expModelBasisCurve_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination htwo
  · simp only [Fin.sum_univ_four, Fin.isValue, hd0_1, hd1_1, hd2_1, hd3_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination 2 * htwo
  · simp only [Fin.sum_univ_four, Fin.isValue, hd0_2, hd1_2, hd2_2, hd3_2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination 4 * htwo

/-- Fundamental linearized basis curve $t \mapsto (\tan t, t / \cos^2 t, \tan^2 t, 1)$ at
$u(t) = \tan t$. -/
noncomputable def tanModelBasisCurve (t : ℝ) : Fin 4 → ℝ :=
  ![Real.tan t, t / Real.cos t ^ 2, Real.tan t ^ 2, 1]

theorem tanModelBasisCurve_def (t : ℝ) :
    tanModelBasisCurve t = ![Real.tan t, t / Real.cos t ^ 2, Real.tan t ^ 2, 1] := by rfl

/-- Explicit osculating dual vector $(-2\cos(2t), 2, -(2t + \sin(2t)), -(2t - \sin(2t)))$ to
`tanModelBasisCurve` at every $t$ with $\cos t \ne 0$. -/
theorem isOsculatingDualVec_tanModelBasisCurve {t : ℝ} (hcos : Real.cos t ≠ 0) :
    IsOsculatingDualVec tanModelBasisCurve t
      ![-2 * Real.cos (2 * t), 2, -(2 * t + Real.sin (2 * t)), -(2 * t - Real.sin (2 * t))] := by
  let c : Fin 4 → ℝ :=
    ![-2 * Real.cos (2 * t), 2, -(2 * t + Real.sin (2 * t)), -(2 * t - Real.sin (2 * t))]
  have hc : c ≠ 0 := by intro h; have := congrFun h 1; norm_num [c] at this
  let g : ℝ → ℝ := fun τ ↦ ∑ i : Fin 4, c i * tanModelBasisCurve τ i
  let η : ℝ → ℝ := fun τ ↦ 2 * (τ - t) - Real.sin (2 * (τ - t))
  have hopen : ∀ᶠ τ in 𝓝 t, Real.cos τ ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hcos
  have htan_cd : ∀ᶠ τ in 𝓝 t, ∀ i : Fin 4, ContDiffAt ℝ 2 (fun s ↦ tanModelBasisCurve s i) τ :=
    hopen.mono fun τ hτ i ↦ by
      fin_cases i
      · exact Real.contDiffAt_tan.mpr hτ
      · change ContDiffAt ℝ 2 (fun s ↦ s / Real.cos s ^ 2) τ
        fun_prop (disch := exact pow_ne_zero 2 hτ)
      · exact (Real.contDiffAt_tan.mpr hτ).pow 2
      · exact contDiffAt_const
  have hg_ev : g =ᶠ[𝓝 t] fun τ ↦ η τ / Real.cos τ ^ 2 := by
    filter_upwards [hopen] with τ hτ
    dsimp only [g, c, η]
    simp only [Fin.sum_univ_four, Fin.isValue, tanModelBasisCurve_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Real.tan_eq_sin_div_cos]
    have hsub : Real.sin (2 * (τ - t)) =
        Real.sin (2 * τ) * Real.cos (2 * t) - Real.cos (2 * τ) * Real.sin (2 * t) := by
      rw [show 2 * (τ - t) = 2 * τ - 2 * t by ring, Real.sin_sub]
    have hs2 : Real.sin (2 * τ) = 2 * Real.sin τ * Real.cos τ := Real.sin_two_mul τ
    have hc2 : Real.cos (2 * τ) = Real.cos τ ^ 2 - Real.sin τ ^ 2 := Real.cos_two_mul' τ
    have hsq : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
    rw [hsub, hs2, hc2]
    field_simp [hτ]
    linear_combination -2 * t * hsq
  have hη0 : η t = 0 := by dsimp only [η]; simp
  have hη1_ev : deriv η = fun τ ↦ 2 - 2 * Real.cos (2 * (τ - t)) := by
    ext τ; dsimp only [η]
    exact (((((hasDerivAt_id' τ).sub_const t).const_mul 2).fun_sub
      ((((hasDerivAt_id' τ).sub_const t).const_mul 2).sin)).congr_deriv (by ring)).deriv
  have hη1 : deriv η t = 0 := by rw [hη1_ev]; simp
  have hη2 : iteratedDeriv 2 η t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hη1_ev]
    exact (((hasDerivAt_const t (2 : ℝ)).fun_sub
      (((((hasDerivAt_id' t).sub_const t).const_mul 2).cos).const_mul 2)).congr_deriv
      (by simp)).deriv
  let invCosSq : ℝ → ℝ := fun τ ↦ (Real.cos τ ^ 2)⁻¹
  have hinv_cd : ContDiffAt ℝ 2 invCosSq t := by
    dsimp only [invCosSq]; fun_prop (disch := exact pow_ne_zero 2 hcos)
  have hη_cd : ContDiffAt ℝ 2 η t := by dsimp only [η]; fun_prop
  have hmul_ev : g =ᶠ[𝓝 t] fun τ ↦ η τ * invCosSq τ :=
    hg_ev.mono fun τ hτ ↦ by dsimp only [invCosSq] at hτ ⊢; rw [hτ, div_eq_mul_inv]
  have hd_prod : deriv (fun s ↦ η s * invCosSq s) =ᶠ[𝓝 t]
      fun τ ↦ deriv η τ * invCosSq τ + η τ * deriv invCosSq τ := by
    filter_upwards [hinv_cd.eventually (by norm_num)] with τ hτ
    exact (((((by dsimp only [η]; fun_prop : ContDiff ℝ (⊤ : ℕ∞) η).contDiffAt).differentiableAt
      (by simp)).hasDerivAt).fun_mul ((hτ.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hg0 : g t = 0 := by rw [hmul_ev.eq_of_nhds, hη0, zero_mul]
  have hg1 : deriv g t = 0 := by
    rw [hmul_ev.deriv_eq, hd_prod.eq_of_nhds, hη0, hη1]; ring
  have hg2 : iteratedDeriv 2 g t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hmul_ev.deriv.deriv_eq, hd_prod.deriv_eq]
    have h1 := (hasDerivAt_deriv hη_cd (n := 2) (by norm_num)).fun_mul
      ((hinv_cd.differentiableAt (by norm_num)).hasDerivAt)
    have h2 := ((hη_cd.differentiableAt (by norm_num)).hasDerivAt).fun_mul
      (hasDerivAt_deriv hinv_cd (n := 2) (by norm_num))
    rw [(h1.fun_add h2).deriv, hη0, hη1, hη2]; ring
  have hsum1 : deriv g =ᶠ[𝓝 t]
      fun τ ↦ ∑ i : Fin 4, c i * deriv (fun s ↦ tanModelBasisCurve s i) τ :=
    htan_cd.mono fun τ hτ ↦
      (HasDerivAt.fun_sum fun i _ ↦
        (((hτ i).differentiableAt (by norm_num)).hasDerivAt).const_mul (c i)).deriv
  have hsum2 : iteratedDeriv 2 g t =
      ∑ i : Fin 4, c i * iteratedDeriv 2 (fun s ↦ tanModelBasisCurve s i) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hsum1.deriv_eq]
    exact (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_deriv (htan_cd.self_of_nhds i) (n := 2) (by norm_num)).const_mul (c i)).deriv
  rw [isOsculatingDualVec_iff]
  exact ⟨hc, hg0, hsum1.eq_of_nhds.symm.trans hg1, hsum2.symm.trans hg2⟩

/-- Fundamental linearized basis curve $t \mapsto (t^3, t^2, t, 1)$ at $u(t) = t$. -/
def idModelBasisCurve (t : ℝ) : Fin 4 → ℝ := ![t ^ 3, t ^ 2, t, 1]

theorem idModelBasisCurve_def (t : ℝ) : idModelBasisCurve t = ![t ^ 3, t ^ 2, t, 1] := by rfl

/-- Explicit osculating dual vector $(1, -3t, 3t^2, -t^3)$ to `idModelBasisCurve` at every
$t \in \mathbb{R}$. -/
theorem isOsculatingDualVec_idModelBasisCurve (t : ℝ) :
    IsOsculatingDualVec idModelBasisCurve t ![1, -3 * t, 3 * t ^ 2, -t ^ 3] := by
  have hc : (![1, -3 * t, 3 * t ^ 2, -t ^ 3] : Fin 4 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hd0_1 : deriv (fun τ ↦ idModelBasisCurve τ 0) t = 3 * t ^ 2 := by
    simp [idModelBasisCurve_def]
  have hd0_2 : iteratedDeriv 2 (fun τ ↦ idModelBasisCurve τ 0) t = 6 * t := by
    change iteratedDeriv 2 (fun τ : ℝ ↦ τ ^ 3) t = 6 * t
    have hd1 : deriv (fun τ : ℝ ↦ τ ^ 3) = fun τ ↦ 3 * τ ^ 2 := by
      ext τ; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring)).deriv
  have hd1_1 : deriv (fun τ ↦ idModelBasisCurve τ 1) t = 2 * t := by
    simp [idModelBasisCurve_def]
  have hd1_2 : iteratedDeriv 2 (fun τ ↦ idModelBasisCurve τ 1) t = 2 := by
    change iteratedDeriv 2 (fun τ : ℝ ↦ τ ^ 2) t = 2
    have hd1 : deriv (fun τ : ℝ ↦ τ ^ 2) = fun τ ↦ 2 * τ := by
      ext τ; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)).deriv
  have hd2_1 : deriv (fun τ ↦ idModelBasisCurve τ 2) t = 1 := deriv_id t
  have hd2_2 : iteratedDeriv 2 (fun τ ↦ idModelBasisCurve τ 2) t = 0 := by
    change iteratedDeriv 2 (id : ℝ → ℝ) t = 0
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hd3_1 : deriv (fun τ ↦ idModelBasisCurve τ 3) t = 0 := deriv_const t 1
  have hd3_2 : iteratedDeriv 2 (fun τ ↦ idModelBasisCurve τ 3) t = 0 := by
    change iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) t = 0
    simp [iteratedDeriv_succ]
  rw [isOsculatingDualVec_iff]
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, Fin.isValue, idModelBasisCurve_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]; ring
  · simp only [Fin.sum_univ_four, Fin.isValue, hd0_1, hd1_1, hd2_1, hd3_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]; ring
  · simp only [Fin.sum_univ_four, Fin.isValue, hd0_2, hd1_2, hd2_2, hd3_2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]; ring

end OsculatingDualCurves

end Papers.arxiv_2112_08712
