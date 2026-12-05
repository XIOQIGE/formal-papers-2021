module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eftekhar Asgharzadeh, Morteza Faghfouri,
   "$\eta-$Ricci solitons on contact pseudo-metric manifolds", arXiv:2103.05052 (v1),
   https://arxiv.org/abs/2103.05052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05052.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Concrete 3D Contact Pseudo-Metric Manifolds, Example 1, and Counterexamples

Constructs two smooth `3`-dimensional contact pseudo-metric manifolds on
`EuclideanSpace ℝ (Fin 3)` (`dim = 3 = 2 * 1 + 1`):

1. A `3`-dimensional Sasakian pseudo-metric manifold with `ε ∈ {±1}`,
   `Ric = -2 ε g + 4 η ⊗ η`, `r = -2 ε`, its spacelike and timelike `η`-Ricci soliton analysis,
   and counterexamples to the timelike formulas of Theorem 3.1 / Theorem 3.3(a) as well as the
   `λ = 2` Killing specialization in Example 1.
2. Blair's flat `3`-dimensional contact metric manifold, a flat `(0, 0)`-contact metric manifold
   that is not `K`-contact, providing both the counterexample at `V = 0` when the nonzero
   hypothesis on `f` in Theorem 3.5 is omitted and a concrete manifold witness for Section 4.

## Main declarations

- `example1Metric`, `example1Structure`, `example1_isSasakian`, `example1_ricciTensor`,
  `example1_scalarCurvature`, `example1_isEtaEinsteinConst`, `example1_isDHomotheticallyFixed`:
  the `3`-dimensional Sasakian pseudo-metric manifold of Example 1 and its curvature.
- `example1Vec`, `example1_spacelike_soliton`, `example1_timelike_paperVec_iff`: exact spacelike
  and timelike `η`-Ricci soliton characterizations for the parameterized potential vector field.
- `example1TimelikeSolitonVec`, `counterexample_thm3_1_and_thm3_3a`: non-Killing timelike
  Sasakian `η`-Ricci soliton refuting the timelike formulas of Theorem 3.1 (eqs. (18)–(19)) and
  Theorem 3.3(a).
- `blairMetric`, `blairStructure`, `blairStructure_isContactPseudoMetric`,
  `blairStructure_not_isKContactPseudoMetric`, `blairStructure_isKappaMu_zero`,
  `counterexample_thm3_5_zero_potential`, `blairStructure_gradientSoliton_zero`: Blair's flat
  `3`-dimensional contact metric manifold, counterexample to Theorem 3.5 without `f ≠ 0`, and
  concrete manifold witness for Section 4 (Lemma 4.1, Theorem 4.2, and Corollary 1).

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 3: Example 1 (`main.tex:314–320`), counterexamples for
  Theorem 3.1 (`main.tex:160–168`, eqs. (18)–(19)), Theorem 3.3(a) (`main.tex:269–278`), and
  Theorem 3.5 (`main.tex:344–346`), plus the Section 4 witness (`main.tex:411–486`).

## Formalization notes

Provides the compiling counterexamples for the discrepancies documented in
`README.md#formalization-notes`:
1. `counterexample_thm3_1_and_thm3_3a` (Theorem 3.1 eqs. (18)–(19) at `ε = -1` and Theorem 3.3(a)).
2. `example1_spacelike_soliton` (`¬ IsKillingField ↔ λ ≠ 2` boundary at `λ = 2, μ = -4`).
3. `counterexample_thm3_5_zero_potential` (Theorem 3.5 without non-vanishing `f`).
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Shared `ℝ³` Coordinate Helpers -/

section CoordHelpers
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "TR3" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
private abbrev proj3 (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
private def basisVec3 (i : Fin 3) : R3 := EuclideanSpace.basisFun (Fin 3) ℝ i
private def tc (p : R3) (i : Fin 3) (u : TR3 p) : ℝ := proj3 i (NormedSpace.fromTangentSpace p u)
private def tb (p : R3) (i : Fin 3) : TR3 p := (NormedSpace.fromTangentSpace p).symm (basisVec3 i)
@[simp] private lemma tc_add (p i u v) : tc p i (u + v) = tc p i u + tc p i v := by simp [tc]
@[simp] private lemma tc_sub (p i u v) : tc p i (u - v) = tc p i u - tc p i v := by simp [tc]
@[simp] private lemma tc_neg (p i u) : tc p i (-u) = -tc p i u := by simp [tc]
@[simp] private lemma tc_smul (p i) (c : ℝ) (u) : tc p i (c • u) = c * tc p i u := by simp [tc]
@[simp] private lemma tc_zero (p i) : tc p i 0 = 0 := by simp [tc]
@[simp] private lemma tc_tb (p i j) : tc p i (tb p j) = if i = j then 1 else 0 := by
  change proj3 i (NormedSpace.fromTangentSpace p ((NormedSpace.fromTangentSpace p).symm
    (basisVec3 j))) = _
  rw [(NormedSpace.fromTangentSpace p).apply_symm_apply]
  simp [proj3, basisVec3, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]
private lemma tc_tb_self (p i) : tc p i (tb p i) = 1 := by simp
private lemma tc_tb_01 (p) : tc p 0 (tb p 1) = 0 := by simp
private lemma tc_tb_02 (p) : tc p 0 (tb p 2) = 0 := by simp
private lemma tc_tb_10 (p) : tc p 1 (tb p 0) = 0 := by simp
private lemma tc_tb_12 (p) : tc p 1 (tb p 2) = 0 := by simp
private lemma tc_tb_20 (p) : tc p 2 (tb p 0) = 0 := by simp
private lemma tc_tb_21 (p) : tc p 2 (tb p 1) = 0 := by simp
private lemma proj_from_tb (p i j) :
    EuclideanSpace.proj i (NormedSpace.fromTangentSpace p (tb p j)) = if i = j then 1 else 0 :=
  tc_tb p i j
@[simp] private lemma from_tb_ofLp (p i j) :
    (NormedSpace.fromTangentSpace p (tb p j)).ofLp i = if i = j then 1 else 0 := tc_tb p i j
private lemma tc_ext {p} {u v : TR3 p}
    (h0 : tc p 0 u = tc p 0 v) (h1 : tc p 1 u = tc p 1 v) (h2 : tc p 2 u = tc p 2 v) : u = v := by
  apply (NormedSpace.fromTangentSpace p).injective; ext i; fin_cases i <;> assumption
private lemma tc_decomp (p) (u : TR3 p) :
    u = tc p 0 u • tb p 0 + tc p 1 u • tb p 1 + tc p 2 u • tb p 2 := by apply tc_ext <;> simp
private lemma contDiff_proj3 (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ proj3 i p) := (proj3 i).contDiff
private lemma hasFDerivAt_proj3 (p : R3) (i : Fin 3) :
    HasFDerivAt (fun q ↦ proj3 i q) (proj3 i) p := (proj3 i).hasFDerivAt
private lemma diffAt_proj3 (p : R3) (i : Fin 3) :
    DifferentiableAt ℝ (fun q ↦ proj3 i q) p := (proj3 i).differentiableAt
private lemma contMDiff_vec3 {V : Π p : R3, TR3 p}
    (h0 : ContDiff ℝ ∞ (fun p ↦ tc p 0 (V p))) (h1 : ContDiff ℝ ∞ (fun p ↦ tc p 1 (V p)))
    (h2 : ContDiff ℝ ∞ (fun p ↦ tc p 2 (V p))) : CMDiff ∞ (T% V) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  have heq : (V : R3 → R3) = fun p ↦ tc p 0 (V p) • basisVec3 0 +
      tc p 1 (V p) • basisVec3 1 + tc p 2 (V p) • basisVec3 2 := by
    funext p; have h012 : ∀ i, NormedSpace.fromTangentSpace p (tb p i) = basisVec3 i :=
      fun i ↦ (NormedSpace.fromTangentSpace p).apply_symm_apply (basisVec3 i)
    exact (congrArg (NormedSpace.fromTangentSpace p) (tc_decomp p (V p))).trans
      (by simp only [map_add, map_smul, h012])
  rw [heq]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)
private def constVec3 (v p : R3) : TR3 p := (NormedSpace.fromTangentSpace p).symm v
private lemma contMDiff_constVec3 (v : R3) : CMDiff ∞ (T% (constVec3 v)) :=
  contMDiff_vec3 (by simp [constVec3, tc, contDiff_const])
    (by simp [constVec3, tc, contDiff_const]) (by simp [constVec3, tc, contDiff_const])
private lemma fderiv_proj3_apply (p v : R3) (i : Fin 3) :
    fderiv ℝ (fun q : R3 ↦ proj3 i q) p v = proj3 i v := by rw [(proj3 i).hasFDerivAt.fderiv]
private lemma fderiv_neg_apply {f : R3 → ℝ} {p} (hf : DifferentiableAt ℝ f p) (v) :
    fderiv ℝ (fun q ↦ -f q) p v = -fderiv ℝ f p v := by
  have h : (fun q ↦ -f q) = -f := rfl; rw [h, hf.hasFDerivAt.neg.fderiv]; rfl
private lemma fderiv_mul_apply {f g : R3 → ℝ} {p} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v) :
    fderiv ℝ (fun q ↦ f q * g q) p v = fderiv ℝ f p v * g p + f p * fderiv ℝ g p v := by
  have h : (fun q ↦ f q * g q) = f * g := rfl; rw [h, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  change f p * fderiv ℝ g p v + g p * fderiv ℝ f p v = _; ring
private lemma fderiv_tc_const {W : Π q : R3, TR3 q} {i c} (h : ∀ q, tc q i (W q) = c) (p v) :
    fderiv ℝ (fun q : R3 ↦ tc q i (W q)) p v = 0 := by
  have hf : (fun q ↦ tc q i (W q)) = fun _ ↦ c := funext h; rw [hf, fderiv_const_apply]; rfl
private lemma fderiv_tc_mul_proj {W : Π q : R3, TR3 q} {i j c}
    (h : ∀ q, tc q i (W q) = c * proj3 j q) (p v) :
    fderiv ℝ (fun q : R3 ↦ tc q i (W q)) p v = c * proj3 j v := by
  have hf : (fun q ↦ tc q i (W q)) = fun q ↦ c * proj3 j q := funext h
  rw [hf, ((hasFDerivAt_proj3 p j).const_mul c).fderiv]; rfl
private lemma contDiff_tc {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q} (hW : CMDiff ∞ (T% W))
    (i : Fin 3) : ContDiff ℝ ∞ (fun q : R3 ↦ tc q i (W q)) :=
  (proj3 i).contDiff.comp (contMDiff_vectorSpace_iff_contDiff.mp hW)
private lemma diffAt_tc {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q} (hW : CMDiff ∞ (T% W)) (p)
    (i : Fin 3) : DifferentiableAt ℝ (fun q : R3 ↦ tc q i (W q)) p :=
  (contDiff_tc hW i).differentiable (by simp) p
private lemma mlieBracket_apply_coord {X Y : Π p : R3, TangentSpace 𝓘(ℝ, R3) p}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (p) (i : Fin 3) :
    tc p i (mlieBracket 𝓘(ℝ, R3) X Y p) =
      fderiv ℝ (fun q : R3 ↦ tc q i (Y q)) p (NormedSpace.fromTangentSpace p (X p)) -
      fderiv ℝ (fun q : R3 ↦ tc q i (X q)) p (NormedSpace.fromTangentSpace p (Y p)) := by
  have hXd := (contMDiff_vectorSpace_iff_contDiff.mp hX).differentiable (by simp) p
  have hYd := (contMDiff_vectorSpace_iff_contDiff.mp hY).differentiable (by simp) p
  have hbr : (mlieBracket 𝓘(ℝ, R3) X Y p : R3) =
      fderiv ℝ (Y : R3 → R3) p (X p) - fderiv ℝ (X : R3 → R3) p (Y p) := by
    rw [mlieBracket_eq_lieBracket]; rfl
  have hcY := (proj3 i).hasFDerivAt.comp p hYd.hasFDerivAt
  have hcX := (proj3 i).hasFDerivAt.comp p hXd.hasFDerivAt
  change proj3 i (mlieBracket 𝓘(ℝ, R3) X Y p : R3) =
    fderiv ℝ ((proj3 i) ∘ (Y : R3 → R3)) p (X p) - fderiv ℝ ((proj3 i) ∘ (X : R3 → R3)) p (Y p)
  rw [hcY.fderiv, hcX.fderiv, hbr, map_sub]; rfl
private def coordBilinCLM (i j : Fin 3) : R3 →L[ℝ] R3 →L[ℝ] ℝ := (proj3 i).smulRight (proj3 j)
@[simp] private lemma coordBilinCLM_apply (i j : Fin 3) (u v : R3) :
    coordBilinCLM i j u v = proj3 i u * proj3 j v := by simp [coordBilinCLM]
private lemma contMDiff_constBilin3 (B : R3 →L[ℝ] R3 →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, R3) (𝓘(ℝ, R3).prod 𝓘(ℝ, R3 →L[ℝ] R3 →L[ℝ] ℝ)) ∞
      (fun x : R3 ↦ TotalSpace.mk' (R3 →L[ℝ] R3 →L[ℝ] ℝ)
        (E := fun y : R3 ↦ TR3 y →L[ℝ] TR3 y →L[ℝ] ℝ) x B) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (F₁ := R3) (V := TR3)
    (F₂ := R3 →L[ℝ] ℝ) (W := fun x : R3 ↦ TR3 x →L[ℝ] ℝ) (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
  ext u v; simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TR3 x →L[ℝ] ℝ := B u
  change ((trivializationAt (R3 →L[ℝ] ℝ) (fun y : R3 ↦ TR3 y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x
    L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl

/-! ### Part A: Example 1 (`arXiv:2103.05052v1`) and Timelike/Killing Counterexamples -/
private def example1EtaLinear (p : R3) : Module.Dual ℝ (TR3 p) where
  toFun u := (1 / 2 : ℝ) * (-proj3 1 p * tc p 0 u + tc p 2 u)
  map_add' u v := by simp only [tc_add]; ring
  map_smul' c u := by simp only [tc_smul, smul_eq_mul, RingHom.id_apply]; ring
private def example1PhiLinear (p : R3) : TR3 p →ₗ[ℝ] TR3 p where
  toFun u := tc p 1 u • tb p 0 + (-tc p 0 u) • tb p 1 + (proj3 1 p * tc p 1 u) • tb p 2
  map_add' u v := by apply tc_ext <;> simp <;> ring
  map_smul' c u := by apply tc_ext <;> simp; ring
private def example1BilinCLM (ε : ℝ) (p : R3) : TR3 p →L[ℝ] TR3 p →L[ℝ] ℝ :=
  ((1 / 4 : ℝ) * ε * proj3 1 p ^ 2 + (1 / 4 : ℝ)) • coordBilinCLM 0 0 +
    (1 / 4 : ℝ) • coordBilinCLM 1 1 +
    ((-1 / 4 : ℝ) * ε * proj3 1 p) • (coordBilinCLM 0 2 + coordBilinCLM 2 0) +
    ((1 / 4 : ℝ) * ε) • coordBilinCLM 2 2
private lemma example1BilinCLM_eq (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    example1BilinCLM ε p u v = ε * example1EtaLinear p u * example1EtaLinear p v +
      (1 / 4 : ℝ) * (tc p 0 u * tc p 0 v + tc p 1 u * tc p 1 v) := by
  change (((1 / 4 : ℝ) * ε * proj3 1 p ^ 2 + (1 / 4 : ℝ)) • coordBilinCLM 0 0 +
    (1 / 4 : ℝ) • coordBilinCLM 1 1 +
    ((-1 / 4 : ℝ) * ε * proj3 1 p) • (coordBilinCLM 0 2 + coordBilinCLM 2 0) +
    ((1 / 4 : ℝ) * ε) • coordBilinCLM 2 2)
    (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v) = _
  simp only [add_apply, smul_apply, smul_eq_mul, coordBilinCLM_apply, example1EtaLinear,
    LinearMap.coe_mk, AddHom.coe_mk, tc]; ring

/-- Smooth pseudo-Riemannian metric `g = ε η ⊗ η + (1/4)(dx² + dy²)` on `ℝ³`, where
`η = (1/2)(-y dx + dz)` and `ε ∈ {±1}`. -/
def example1Metric (ε : ℝ) (hε : ε ^ 2 = 1) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) where
  toContMDiffSection :=
    ⟨example1BilinCLM ε, by
      have hp1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ (fun p ↦ proj3 1 p) :=
        (contDiff_proj3 1).contMDiff
      have hc00 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
          (fun p ↦ (1 / 4 : ℝ) * ε * proj3 1 p ^ 2 + (1 / 4 : ℝ)) :=
        (contMDiff_const.mul (hp1.pow 2)).add contMDiff_const
      have hc02 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
          (fun p ↦ (-1 / 4 : ℝ) * ε * proj3 1 p) := contMDiff_const.mul hp1
      exact (((hc00.smul_section (contMDiff_constBilin3 (coordBilinCLM 0 0))).add_section
        (contMDiff_const.smul_section (contMDiff_constBilin3 (coordBilinCLM 1 1)))).add_section
        (hc02.smul_section (contMDiff_constBilin3 (coordBilinCLM 0 2 + coordBilinCLM 2 0))))
        |>.add_section (contMDiff_const.smul_section (contMDiff_constBilin3 (coordBilinCLM 2 2)))⟩
  symm p := ⟨fun u v ↦ by
    change example1BilinCLM ε p u v = example1BilinCLM ε p v u
    rw [example1BilinCLM_eq, example1BilinCLM_eq]; ring⟩
  nondegenerate p := by
    have hsym : ∀ u v, example1BilinCLM ε p u v = example1BilinCLM ε p v u := fun u v ↦ by
      rw [example1BilinCLM_eq, example1BilinCLM_eq]; ring
    have hsep : ∀ u, (∀ v, example1BilinCLM ε p u v = 0) → u = 0 := fun u hu ↦ by
      have h2 := hu (tb p 2); have h0 := hu (tb p 0 + proj3 1 p • tb p 2); have h1 := hu (tb p 1)
      rw [example1BilinCLM_eq] at h2 h0 h1
      simp only [example1EtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add, tc_smul, tc_tb_self,
        tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21] at h2 h0 h1
      have hη0 : -proj3 1 p * tc p 0 u + tc p 2 u = 0 := by
        have : ε ^ 2 * (-proj3 1 p * tc p 0 u + tc p 2 u) = 0 := by linear_combination 4 * ε * h2
        rw [hε, one_mul] at this; exact this
      have hu0 : tc p 0 u = 0 := by linarith
      have hu1 : tc p 1 u = 0 := by linarith
      have hu2 : tc p 2 u = 0 := by rw [hu0] at hη0; linarith
      exact tc_ext (hu0.trans (tc_zero p 0).symm) (hu1.trans (tc_zero p 1).symm)
        (hu2.trans (tc_zero p 2).symm)
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (hsym v u).trans (hv u)⟩

/-- Pointwise evaluation of `example1Metric`. -/
theorem example1Metric_apply (ε : ℝ) (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    example1Metric ε hε p u v =
      ε * ((1 / 2 : ℝ) * (-EuclideanSpace.proj 1 p *
          EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) +
        EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u))) *
        ((1 / 2 : ℝ) * (-EuclideanSpace.proj 1 p *
            EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p v) +
          EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p v))) +
      (1 / 4 : ℝ) * (EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) *
          EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p v) +
        EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u) *
          EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p v)) := by
  unfold example1Metric; exact example1BilinCLM_eq ε p u v

/-- Smooth almost contact pseudo-metric structure `(φ, ξ, η, g)` on `ℝ³` with `ξ = 2 ∂_z`,
`η = (1/2)(-y dx + dz)`, `φ(∂_x) = -∂_y`, `φ(∂_y) = ∂_x + y ∂_z`, and `φ(∂_z) = 0`. -/
def example1Structure (ε : ℝ) (hε : ε ^ 2 = 1) :
    AlmostContactPseudoMetricStructure (example1Metric ε hε) where
  toAlmostContact p :=
    { φ := example1PhiLinear p, ξ := (2 : ℝ) • tb p 2, η := example1EtaLinear p
      η_ξ := by simp [example1EtaLinear]
      φ_apply_φ u := by apply tc_ext <;> simp [example1PhiLinear, example1EtaLinear]; ring }
  eps := ε; eps_sq := hε
  contMDiff_ξ := contMDiff_vec3 (by simp [contDiff_const]) (by simp [contDiff_const])
    (by simp [contDiff_const])
  contMDiff_φ_apply {X} hX := contMDiff_vec3
    (by simpa [example1PhiLinear] using contDiff_tc hX 1)
    (by simpa [example1PhiLinear] using (contDiff_tc hX 0).neg)
    (by simpa [example1PhiLinear] using (contDiff_proj3 1).mul (contDiff_tc hX 1))
  metric_φ_φ p u v := by
    change example1BilinCLM ε p (example1PhiLinear p u) (example1PhiLinear p v) =
      example1BilinCLM ε p u v - ε * example1EtaLinear p u * example1EtaLinear p v
    rw [example1BilinCLM_eq, example1BilinCLM_eq]
    simp only [example1PhiLinear, example1EtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add,
      tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]; ring

@[simp] theorem example1Structure_eps (ε : ℝ) (hε : ε ^ 2 = 1) :
    (example1Structure ε hε).eps = ε := by unfold example1Structure; rfl

@[simp] theorem example1Structure_ξ (ε : ℝ) (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (example1Structure ε hε).ξ p =
      (2 : ℝ) • (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  unfold example1Structure tb basisVec3; rfl

@[simp] theorem example1Structure_η_apply (ε : ℝ) (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (example1Structure ε hε).η p u =
      (1 / 2 : ℝ) * (-EuclideanSpace.proj 1 p *
          EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) +
        EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u)) := by
  unfold example1Structure example1EtaLinear proj3 tc; rfl

@[simp] theorem example1Structure_φ_apply (ε : ℝ) (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (example1Structure ε hε).φ p u =
      EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (-EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        (EuclideanSpace.proj 1 p * EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  unfold example1Structure example1PhiLinear proj3 tc tb basisVec3; rfl
private lemma tc_ex1_φ {ε : ℝ} (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    tc p i ((example1Structure ε hε).φ p u) =
      match i with | 0 => tc p 1 u | 1 => -tc p 0 u | 2 => proj3 1 p * tc p 1 u := by
  fin_cases i <;> simp [tc]
private def ex1Frame (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  match i with
  | 0 => (2 : ℝ) • tb p 0 + (2 * proj3 1 p) • tb p 2
  | 1 => (2 : ℝ) • tb p 1
  | 2 => (2 : ℝ) • tb p 2
private lemma contMDiff_ex1Frame (i : Fin 3) : CMDiff ∞ (T% (ex1Frame i)) := by
  fin_cases i
  · exact contMDiff_vec3 (by simp [ex1Frame, contDiff_const]) (by simp [ex1Frame, contDiff_const])
      (by simpa [ex1Frame] using contDiff_const.mul (contDiff_proj3 1))
  · exact contMDiff_vec3 (by simp [ex1Frame, contDiff_const]) (by simp [ex1Frame, contDiff_const])
      (by simp [ex1Frame, contDiff_const])
  · exact contMDiff_vec3 (by simp [ex1Frame, contDiff_const]) (by simp [ex1Frame, contDiff_const])
      (by simp [ex1Frame, contDiff_const])
private lemma mdifferentiableAt_ex1Frame (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    MDiffAt (T% (ex1Frame i)) p := (contMDiff_ex1Frame i).contMDiffAt.mdifferentiableAt (by simp)
private lemma ex1Frame_decomp (p : R3) (u : TR3 p) :
    u = ((1 / 2 : ℝ) * tc p 0 u) • ex1Frame 0 p + ((1 / 2 : ℝ) * tc p 1 u) • ex1Frame 1 p +
      ((1 / 2 : ℝ) * (-proj3 1 p * tc p 0 u + tc p 2 u)) • ex1Frame 2 p := by
  apply tc_ext; all_goals (simp [ex1Frame]; ring)
private def ex1Sign (ε : ℝ) : Fin 3 → ℝ | 0 => 1 | 1 => 1 | 2 => ε
@[simp] private lemma ex1Sign_0 (ε : ℝ) : ex1Sign ε 0 = 1 := rfl
@[simp] private lemma ex1Sign_1 (ε : ℝ) : ex1Sign ε 1 = 1 := rfl
@[simp] private lemma ex1Sign_2 (ε : ℝ) : ex1Sign ε 2 = ε := rfl
private lemma ex1Sign_sq {ε : ℝ} (hε : ε ^ 2 = 1) (i : Fin 3) : (ex1Sign ε i) ^ 2 = 1 := by
  fin_cases i <;> simp [hε]
private lemma ex1Frame_metric (ε : ℝ) (hε : ε ^ 2 = 1) (p : R3) (i j : Fin 3) :
    example1Metric ε hε p (ex1Frame i p) (ex1Frame j p) = if i = j then ex1Sign ε i else 0 := by
  fin_cases i <;> fin_cases j <;>
    (change example1BilinCLM ε p (ex1Frame _ p) (ex1Frame _ p) = _; rw [example1BilinCLM_eq];
     simp only [example1EtaLinear, LinearMap.coe_mk, AddHom.coe_mk, ex1Frame, ex1Sign_0, ex1Sign_1,
       ex1Sign_2, tc_add, tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20,
       tc_tb_21, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
       zero_ne_one, one_ne_zero, ↓reduceIte]; ring)
private lemma ex1Frame_η (ε : ℝ) (hε : ε ^ 2 = 1) (p : R3) (i : Fin 3) :
    (example1Structure ε hε).η p (ex1Frame i p) = if i = 2 then 1 else 0 := by
  fin_cases i <;>
    (change (1 / 2 : ℝ) * (-proj3 1 p * tc p 0 (ex1Frame _ p) + tc p 2 (ex1Frame _ p)) = _;
     simp only [ex1Frame, tc_add, tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_20, tc_tb_21,
       Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]; ring)
private def ex1Basis (p : R3) : Module.Basis (Fin 3) ℝ (TR3 p) :=
  Module.Basis.mk (v := fun i ↦ ex1Frame i p)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congrArg (tc p 0) hc; have h1 := congrArg (tc p 1) hc
      have h2 := congrArg (tc p 2) hc
      simp only [Fin.sum_univ_three, ex1Frame, tc_add, tc_smul, tc_zero, tc_tb_self, tc_tb_01,
        tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21] at h0 h1 h2
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by rw [hc0] at h2; linarith
      fin_cases i <;> assumption)
    (by
      rintro u -; rw [ex1Frame_decomp p u]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
@[simp] private lemma ex1Basis_apply (p : R3) (i : Fin 3) : ex1Basis p i = ex1Frame i p :=
  Module.Basis.mk_apply _ _ i
private lemma mlieBracket_ex1Frame (i j : Fin 3) (p : R3) :
    mlieBracket 𝓘(ℝ, R3) (ex1Frame i) (ex1Frame j) p =
      if i = 0 ∧ j = 1 then (-2 : ℝ) • ex1Frame 2 p
      else if i = 1 ∧ j = 0 then (2 : ℝ) • ex1Frame 2 p else 0 := by
  have hc : ∀ (a b : Fin 3) (c : ℝ), (∀ q, tc q b (ex1Frame a q) = c) →
      ∀ v, fderiv ℝ (fun q ↦ tc q b (ex1Frame a q)) p v = 0 := fun a b c h v ↦ fderiv_tc_const h p v
  have hfd : ∀ (a b : Fin 3) (v : R3), fderiv ℝ (fun q : R3 ↦ tc q b (ex1Frame a q)) p v =
        if a = 0 ∧ b = 2 then 2 * proj3 1 v else 0 := fun a b v ↦ by
    fin_cases a <;> fin_cases b
    · simpa using hc 0 0 2 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 0 1 0 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using fderiv_tc_mul_proj (W := ex1Frame 0) (i := 2) (j := 1) (c := 2)
        (fun _ ↦ by simp [ex1Frame]) p v
    · simpa using hc 1 0 0 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 1 1 2 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 1 2 0 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 2 0 0 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 2 1 0 (fun _ ↦ by simp [ex1Frame]) v
    · simpa using hc 2 2 2 (fun _ ↦ by simp [ex1Frame]) v
  fin_cases i <;> fin_cases j <;> (apply tc_ext <;>
    (rw [mlieBracket_apply_coord (contMDiff_ex1Frame _) (contMDiff_ex1Frame _) p _, hfd];
     try rw [hfd]
     simp [ex1Frame]))
private def ex1ConnCoeff (ε : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, 1, 2 => -1 | 1, 0, 2 => 1
  | 0, 2, 1 => ε | 2, 0, 1 => ε | 1, 2, 0 => -ε | 2, 1, 0 => -ε | _, _, _ => 0
private def ex1ConnVec (ε : ℝ) (i j : Fin 3) (p : R3) : TR3 p :=
  ∑ l : Fin 3, ex1ConnCoeff ε i j l • ex1Frame l p
private lemma ex1Metric_connVec_frame (ε : ℝ) (hε : ε ^ 2 = 1) (p : R3) (i j k : Fin 3) :
    example1Metric ε hε p (ex1ConnVec ε i j p) (ex1Frame k p) =
      ex1ConnCoeff ε i j k * ex1Sign ε k := by
  have hsum : example1Metric ε hε p (∑ l : Fin 3, ex1ConnCoeff ε i j l • ex1Frame l p)
      (ex1Frame k p) = ∑ l : Fin 3, ex1ConnCoeff ε i j l *
        example1Metric ε hε p (ex1Frame l p) (ex1Frame k p) := by
    simp only [Fin.sum_univ_three, map_add, map_smul]; rfl
  rw [ex1ConnVec, hsum]
  simp only [ex1Frame_metric ε hε p, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
private lemma ex1Metric_leviCivita_frame (ε : ℝ) (hε : ε ^ 2 = 1) (i j : Fin 3) (p : R3) :
    (example1Metric ε hε).leviCivitaConnection (ex1Frame j) p (ex1Frame i p) =
      ex1ConnVec ε i j p := by
  apply sub_eq_zero.mp; refine ((example1Metric ε hε).nondegenerate p).1 _ fun w ↦ ?_
  rw [ex1Frame_decomp p w]
  change example1Metric ε hε p ((example1Metric ε hε).leviCivitaConnection (ex1Frame j) p
    (ex1Frame i p) - ex1ConnVec ε i j p) _ = 0
  simp only [map_add, map_smul, smul_eq_mul]
  suffices hk : ∀ k : Fin 3,
      2 * example1Metric ε hε p ((example1Metric ε hε).leviCivitaConnection (ex1Frame j) p
        (ex1Frame i p)) (ex1Frame k p) =
      2 * example1Metric ε hε p (ex1ConnVec ε i j p) (ex1Frame k p) by
    have h : ∀ k : Fin 3, example1Metric ε hε p ((example1Metric ε hε).leviCivitaConnection
        (ex1Frame j) p (ex1Frame i p) - ex1ConnVec ε i j p) (ex1Frame k p) = 0 := fun k ↦ by
      rw [map_sub, sub_apply]; linarith [hk k]
    rw [h 0, h 1, h 2]; ring
  intro k
  rw [(example1Metric ε hε).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_ex1Frame i p) (mdifferentiableAt_ex1Frame j p)
    (mdifferentiableAt_ex1Frame k p), ContMDiffNondegenerateMetric.koszul_apply]
  have hconst : ∀ a b : Fin 3, (fun y : R3 ↦ example1Metric ε hε y (ex1Frame a y) (ex1Frame b y)) =
      fun _ ↦ if a = b then ex1Sign ε a else 0 := fun a b ↦ funext (ex1Frame_metric ε hε · a b)
  rw [hconst j k, hconst k i, hconst i j, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    ex1Metric_connVec_frame ε hε p]
  simp only [zero_apply, add_zero, sub_zero, zero_add, mlieBracket_ex1Frame]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ex1Frame_metric ε hε p, ex1ConnCoeff]
private lemma example1_twoDEta {ε : ℝ} (hε : ε ^ 2 = 1)
    ⦃X Y : Π q : R3, TangentSpace 𝓘(ℝ, R3) q⦄
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (p : R3) :
    (example1Structure ε hε).twoDEta X Y p =
      2 * example1Metric ε hε p (X p) ((example1Structure ε hε).φ p (Y p)) := by
  have hη_diff : ∀ {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q} (hW : CMDiff ∞ (T% W)) (v),
      mvfderiv 𝓘(ℝ, R3) (fun q ↦ (example1Structure ε hε).η q (W q)) p v =
        (1 / 2 : ℝ) * (-tc p 1 v * tc p 0 (W p) -
          proj3 1 p * fderiv ℝ (fun q ↦ tc q 0 (W q)) p (NormedSpace.fromTangentSpace p v) +
          fderiv ℝ (fun q ↦ tc q 2 (W q)) p (NormedSpace.fromTangentSpace p v)) := by
    intro W hW v; rw [TauCeti.mvfderiv_eq_fderiv_apply]
    change (fderiv ℝ (fun q ↦ (example1Structure ε hε).η q (W q)) p)
      (NormedSpace.fromTangentSpace p v) = _
    have hfun : (fun q ↦ (example1Structure ε hε).η q (W q)) = fun y ↦ (1 / 2 : ℝ) *
        (-((fun q ↦ proj3 1 q) * fun q ↦ tc q 0 (W q)) + fun q ↦ tc q 2 (W q)) y :=
      funext fun q ↦ by simp only [example1Structure_η_apply, Pi.add_apply, Pi.neg_apply,
        Pi.mul_apply, tc]; ring
    have hfd := (((hasFDerivAt_proj3 p 1).mul (diffAt_tc hW p 0).hasFDerivAt).neg.add
      (diffAt_tc hW p 2).hasFDerivAt).const_mul (1 / 2 : ℝ)
    rw [hfun, hfd.fderiv]; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, tc]; ring
  rw [(example1Structure ε hε).twoDEta_def, hη_diff hY (X p), hη_diff hX (Y p)]
  change _ - (1 / 2 : ℝ) * (-proj3 1 p * tc p 0 (mlieBracket 𝓘(ℝ, R3) X Y p) +
    tc p 2 (mlieBracket 𝓘(ℝ, R3) X Y p)) =
    2 * example1BilinCLM ε p (X p) (example1PhiLinear p (Y p))
  rw [mlieBracket_apply_coord hX hY p 0, mlieBracket_apply_coord hX hY p 2, example1BilinCLM_eq]
  simp only [example1PhiLinear, example1EtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add,
    tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]
  simp only [tc]; ring

/-- The `3`-dimensional almost contact pseudo-metric structure `example1Structure ε` on `ℝ³` is
Sasakian for both `ε = 1` and `ε = -1`. -/
theorem example1_isSasakian {ε : ℝ} (hε : ε ^ 2 = 1) :
    (example1Structure ε hε).IsSasakianPseudoMetric := by
  refine ⟨(example1Structure ε hε).isContactPseudoMetric_iff_twoDEta.mpr (example1_twoDEta hε),
    fun X Y hX hY p ↦ ?_⟩
  rw [(example1Structure ε hε).normalityTensor_def, (example1Structure ε hε).nijenhuisTorsion_def,
    example1_twoDEta hε hX hY p, (example1Structure ε hε).φ_apply_φ]
  have hφX : CMDiff ∞ (T% fun q ↦ (example1Structure ε hε).φ q (X q)) :=
    (example1Structure ε hε).contMDiff_φ_apply hX
  have hφY : CMDiff ∞ (T% fun q ↦ (example1Structure ε hε).φ q (Y q)) :=
    (example1Structure ε hε).contMDiff_φ_apply hY
  have hp1 : ∀ {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q}, CMDiff ∞ (T% W) → ∀ v,
      fderiv ℝ (fun q ↦ proj3 1 q * tc q 1 (W q)) p v =
        proj3 1 v * tc p 1 (W p) + proj3 1 p * fderiv ℝ (fun q ↦ tc q 1 (W q)) p v :=
    fun hW v ↦ by rw [fderiv_mul_apply (diffAt_proj3 p 1) (diffAt_tc hW p 1), fderiv_proj3_apply]
  have hneg0 : ∀ {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q}, CMDiff ∞ (T% W) → ∀ v,
      fderiv ℝ (fun q ↦ -tc q 0 (W q)) p v = -fderiv ℝ (fun q ↦ tc q 0 (W q)) p v :=
    fun hW v ↦ fderiv_neg_apply (diffAt_tc hW p 0) v
  have hφc : ∀ (i : Fin 3) (W : Π q : R3, TR3 q),
      (fun q ↦ tc q i ((example1Structure ε hε).φ q (W q))) = fun q ↦
        match i with | 0 => tc q 1 (W q) | 1 => -tc q 0 (W q) | 2 => proj3 1 q * tc q 1 (W q) :=
    fun i W ↦ funext fun q ↦ tc_ex1_φ hε q i (W q)
  have hξc : ∀ i : Fin 3, tc p i ((NormedSpace.fromTangentSpace p).symm
      (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = if i = 2 then 1 else 0 := fun i ↦ tc_tb p i 2
  apply tc_ext
  · simp only [tc_add, tc_sub, tc_neg, tc_smul, tc_zero]; rw [tc_ex1_φ hε p 0, tc_ex1_φ hε p 0]
    dsimp only; rw [mlieBracket_apply_coord hφX hφY p 0, mlieBracket_apply_coord hX hY p 0,
      mlieBracket_apply_coord hφX hY p 1, mlieBracket_apply_coord hX hφY p 1,
      hφc 0 X, hφc 0 Y, hφc 1 X, hφc 1 Y, hneg0 hX, hneg0 hY]
    simp only [example1Structure_ξ, example1Structure_η_apply, tc_smul, hξc 0, Fin.reduceEq,
      ↓reduceIte]; ring
  · simp only [tc_add, tc_sub, tc_neg, tc_smul, tc_zero]; rw [tc_ex1_φ hε p 1, tc_ex1_φ hε p 1]
    dsimp only; rw [mlieBracket_apply_coord hφX hφY p 1, mlieBracket_apply_coord hX hY p 1,
      mlieBracket_apply_coord hφX hY p 0, mlieBracket_apply_coord hX hφY p 0,
      hφc 0 X, hφc 0 Y, hφc 1 X, hφc 1 Y, hneg0 hX, hneg0 hY]
    simp only [example1Structure_ξ, example1Structure_η_apply, tc_smul, hξc 1, Fin.reduceEq,
      ↓reduceIte]; ring
  · simp only [tc_add, tc_sub, tc_neg, tc_smul, tc_zero]; rw [tc_ex1_φ hε p 2, tc_ex1_φ hε p 2]
    dsimp only
    have hη_br : (example1Structure ε hε).η p (mlieBracket 𝓘(ℝ, R3) X Y p) = (1 / 2 : ℝ) *
        (-proj3 1 p * tc p 0 (mlieBracket 𝓘(ℝ, R3) X Y p) + tc p 2 (mlieBracket 𝓘(ℝ, R3) X Y p)) :=
      rfl
    rw [hη_br, mlieBracket_apply_coord hφX hφY p 2, mlieBracket_apply_coord hX hY p 0,
      mlieBracket_apply_coord hX hY p 2, mlieBracket_apply_coord hφX hY p 1,
      mlieBracket_apply_coord hX hφY p 1, hφc 2 X, hφc 2 Y, hφc 1 X, hφc 1 Y, hp1 hX, hp1 hY,
      hneg0 hX, hneg0 hY]
    have hφ1X : proj3 1 (NormedSpace.fromTangentSpace p ((example1Structure ε hε).φ p (X p))) =
        -tc p 0 (X p) := tc_ex1_φ hε p 1 (X p)
    have hφ1Y : proj3 1 (NormedSpace.fromTangentSpace p ((example1Structure ε hε).φ p (Y p))) =
        -tc p 0 (Y p) := tc_ex1_φ hε p 1 (Y p)
    simp only [example1Structure_ξ, tc_smul, hξc 2, hφ1X, hφ1Y, ↓reduceIte]
    change _ + 2 * example1BilinCLM ε p (X p) (example1PhiLinear p (Y p)) * (2 * 1) = 0
    rw [example1BilinCLM_eq]
    simp only [example1PhiLinear, example1EtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add,
      tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]
    simp only [tc]; ring
private lemma example1_metric_curvature_frame (ε : ℝ) (hε : ε ^ 2 = 1) (p) (i j k l : Fin 3) :
    example1Metric ε hε p ((example1Metric ε hε).leviCivitaConnection.curvatureTensor p
        (ex1Frame i p) (ex1Frame j p) (ex1Frame k p)) (ex1Frame l p) =
      ∑ m : Fin 3, ex1ConnCoeff ε j k m * (ex1ConnCoeff ε i m l * ex1Sign ε l) -
        ∑ m : Fin 3, ex1ConnCoeff ε i k m * (ex1ConnCoeff ε j m l * ex1Sign ε l) -
        (if i = 0 ∧ j = 1 then (-2 : ℝ) * (ex1ConnCoeff ε 2 k l * ex1Sign ε l)
         else if i = 1 ∧ j = 0 then (2 : ℝ) * (ex1ConnCoeff ε 2 k l * ex1Sign ε l) else 0) := by
  have hcov := (example1Metric ε hε).leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hconst_smul : ∀ (c : ℝ) {Y : Π q : R3, TangentSpace 𝓘(ℝ, R3) q}, CMDiff ∞ (T% Y) → ∀ u,
      (example1Metric ε hε).leviCivitaConnection ((fun _ : R3 ↦ c) • Y) p u =
        c • (example1Metric ε hε).leviCivitaConnection Y p u := fun c Y hY u ↦ by
    rw [hcov.leibniz (hY.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const
      (Set.mem_univ p)]; simp [mvfderiv_const]
  have hcov_conn : ∀ a b c : Fin 3,
      (example1Metric ε hε).leviCivitaConnection (ex1ConnVec ε b c) p (ex1Frame a p) =
        ∑ m : Fin 3, ex1ConnCoeff ε b c m • ex1ConnVec ε a m p := fun a b c ↦ by
    have heq : ex1ConnVec ε b c =
        ((fun _ : R3 ↦ ex1ConnCoeff ε b c 0) • ex1Frame 0 +
          (fun _ : R3 ↦ ex1ConnCoeff ε b c 1) • ex1Frame 1) +
          (fun _ : R3 ↦ ex1ConnCoeff ε b c 2) • ex1Frame 2 := by
      funext q; simp [ex1ConnVec, Fin.sum_univ_three, add_assoc]
    have hm : ∀ m : Fin 3, MDiffAt (T% ((fun _ : R3 ↦ ex1ConnCoeff ε b c m) • ex1Frame m)) p :=
      fun m ↦ ((contMDiff_const (c := ex1ConnCoeff ε b c m)).smul_section
        (contMDiff_ex1Frame m)).contMDiffAt.mdifferentiableAt (x := p) (by simp)
    rw [heq, hcov.add (mdifferentiableAt_add_section (hm 0) (hm 1)) (hm 2) (Set.mem_univ p),
      hcov.add (hm 0) (hm 1) (Set.mem_univ p)]; simp only [add_apply, Fin.sum_univ_three]
    rw [hconst_smul _ (contMDiff_ex1Frame 0), hconst_smul _ (contMDiff_ex1Frame 1),
      hconst_smul _ (contMDiff_ex1Frame 2), ex1Metric_leviCivita_frame ε hε a 0 p,
      ex1Metric_leviCivita_frame ε hε a 1 p, ex1Metric_leviCivita_frame ε hε a 2 p]
  have hcov_frame : ∀ a b : Fin 3, (fun q ↦ (example1Metric ε hε).leviCivitaConnection (ex1Frame b)
      q (ex1Frame a q)) = ex1ConnVec ε a b := fun a b ↦ funext (ex1Metric_leviCivita_frame ε hε a b)
  rw [(example1Metric ε hε).leviCivitaConnection.curvatureTensor_apply p (contMDiff_ex1Frame i)
      (contMDiff_ex1Frame j) (contMDiff_ex1Frame k),
    (example1Metric ε hε).leviCivitaConnection.curvatureOperator_apply,
    hcov_frame j k, hcov_frame i k, hcov_conn i j k, hcov_conn j i k, mlieBracket_ex1Frame i j p]
  have hsum : ∀ a b : Fin 3, example1Metric ε hε p
      (∑ m : Fin 3, ex1ConnCoeff ε b k m • ex1ConnVec ε a m p) (ex1Frame l p) =
      ∑ m : Fin 3, ex1ConnCoeff ε b k m * (ex1ConnCoeff ε a m l * ex1Sign ε l) := fun a b ↦ by
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      ex1Metric_connVec_frame ε hε p]
  split_ifs
  · rw [map_smul, ex1Metric_leviCivita_frame ε hε 2 k p]
    simp only [map_sub, sub_apply, hsum, map_smul, smul_apply, smul_eq_mul,
      ex1Metric_connVec_frame ε hε p]
  · rw [map_smul, ex1Metric_leviCivita_frame ε hε 2 k p]
    simp only [map_sub, sub_apply, hsum, map_smul, smul_apply, smul_eq_mul,
      ex1Metric_connVec_frame ε hε p]
  · rw [map_zero]; simp only [map_sub, sub_apply, hsum, map_zero, zero_apply]
private lemma example1_ricci_frame (ε : ℝ) (hε : ε ^ 2 = 1) (p : R3) (j k : Fin 3) :
    (example1Metric ε hε).leviCivitaConnection.ricciTensor p (ex1Frame j p) (ex1Frame k p) =
      (-2 * ε) * example1Metric ε hε p (ex1Frame j p) (ex1Frame k p) +
        4 * (example1Structure ε hε).η p (ex1Frame j p) *
          (example1Structure ε hε).η p (ex1Frame k p) := by
  rw [ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal (example1Metric ε hε)
    (example1Metric ε hε).leviCivitaConnection p (ex1Basis p) (ex1Sign ε) (ex1Sign_sq hε)
    (fun a b ↦ by simpa using ex1Frame_metric ε hε p a b)]
  simp only [Fin.sum_univ_three, ex1Basis_apply, example1_metric_curvature_frame ε hε p,
    ex1Frame_metric ε hε p, ex1Frame_η ε hε p]
  fin_cases j <;> fin_cases k <;>
    (simp only [ex1ConnCoeff, ex1Sign_0, ex1Sign_1, ex1Sign_2, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, zero_ne_one, one_ne_zero, and_self, and_true,
      and_false, ↓reduceIte];
     first | linear_combination ε * hε | linear_combination 4 * hε | ring)

/-- Ricci tensor of `example1Metric ε`: `Ric = -2 ε g + 4 η ⊗ η` everywhere on `ℝ³` for both
`ε = 1` and `ε = -1`. -/
theorem example1_ricciTensor {ε : ℝ} (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    (example1Metric ε hε).leviCivitaConnection.ricciTensor p u v =
      (-2 * ε) * example1Metric ε hε p u v +
        4 * (example1Structure ε hε).η p u * (example1Structure ε hε).η p v := by
  let B₁ : LinearMap.BilinForm ℝ (TR3 p) := (example1Metric ε hε).leviCivitaConnection.ricciTensor p
  let B₂ : LinearMap.BilinForm ℝ (TR3 p) := (-2 * ε) • (example1Metric ε hε p).toBilinForm +
      ((4 : ℝ) • ((example1Structure ε hε).η p).smulRight ((example1Structure ε hε).η p))
  have hB : B₁ = B₂ := by
    apply (ex1Basis p).ext; intro j; apply (ex1Basis p).ext; intro k
    simpa [B₁, B₂, LinearMap.BilinForm.add_apply, LinearMap.smul_apply, mul_assoc]
      using example1_ricci_frame ε hε p j k
  simpa [B₁, B₂, mul_assoc] using congr(($hB u) v)

/-- Scalar curvature `r = -2 ε` of `example1Metric ε` everywhere on `ℝ³`. -/
theorem example1_scalarCurvature {ε : ℝ} (hε : ε ^ 2 = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (example1Metric ε hε).scalarCurvature (example1Metric ε hε).leviCivitaConnection p =
      -2 * ε := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal _ _ p (ex1Basis p)
    (ex1Sign ε) (ex1Sign_sq hε) (fun a b ↦ by simpa using ex1Frame_metric ε hε p a b)]
  simp only [Fin.sum_univ_three, ex1Basis_apply, example1_ricciTensor hε p,
    ex1Frame_metric ε hε p, ex1Frame_η ε hε p, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    ex1Sign_0, ex1Sign_1, ex1Sign_2]
  linear_combination -2 * ε * hε

/-- The Sasakian manifold `example1Structure ε` is `η`-Einstein with constants `a = -2 ε` and
`b = 4`. -/
theorem example1_isEtaEinsteinConst {ε : ℝ} (hε : ε ^ 2 = 1) :
    (example1Structure ε hε).IsEtaEinsteinConst (-2 * ε) 4 :=
  fun p u v ↦ example1_ricciTensor hε p u v

/-- The Sasakian manifold `example1Structure ε` is `𝒟`-homothetically fixed. -/
theorem example1_isDHomotheticallyFixed {ε : ℝ} (hε : ε ^ 2 = 1) :
    (example1Structure ε hε).IsDHomotheticallyFixed := by
  refine ⟨⟨(example1_isSasakian hε).1, ?_⟩, 4, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]; intro p u v
    have hξ_eq : (example1Structure ε hε).ξ = ex1Frame 2 := by
      unfold example1Structure ex1Frame; rfl
    have hsym : ∀ a b : Fin 3, example1Metric ε hε p (ex1Frame a p) (ex1ConnVec ε b 2 p) =
        example1Metric ε hε p (ex1ConnVec ε b 2 p) (ex1Frame a p) :=
      fun a b ↦ ((example1Metric ε hε).symm p).eq _ _
    rw [hξ_eq, ex1Frame_decomp p u, ex1Frame_decomp p v]
    simp only [map_add, map_smul, add_apply, smul_apply, ex1Metric_leviCivita_frame ε hε _ 2 p,
      hsym, ex1Metric_connVec_frame ε hε p, ex1ConnCoeff, ex1Sign_0, ex1Sign_1, ex1Sign_2,
      smul_eq_mul]; ring
  · simpa [example1Structure_eps] using example1_isEtaEinsteinConst hε
private def diagVec3 (a b c : ℝ) (p : R3) : TR3 p :=
  (a * proj3 0 p) • tb p 0 + (b * proj3 1 p) • tb p 1 + (c * proj3 2 p) • tb p 2
private lemma contMDiff_diagVec3 (a b c : ℝ) : CMDiff ∞ (T% (diagVec3 a b c)) :=
  contMDiff_vec3 (by simpa [diagVec3] using contDiff_const.mul (contDiff_proj3 0))
    (by simpa [diagVec3] using contDiff_const.mul (contDiff_proj3 1))
    (by simpa [diagVec3] using contDiff_const.mul (contDiff_proj3 2))
private lemma mlieBracket_diagVec3_const (a b c : ℝ) (p w : R3) :
    mlieBracket 𝓘(ℝ, R3) (diagVec3 a b c) (constVec3 w) p =
      -(a * proj3 0 w) • tb p 0 - (b * proj3 1 w) • tb p 1 - (c * proj3 2 w) • tb p 2 := by
  have hV := contMDiff_diagVec3 a b c; have hW := contMDiff_constVec3 w
  apply tc_ext
  · rw [mlieBracket_apply_coord hV hW p 0, fderiv_tc_const (c := proj3 0 w) (fun _ ↦ by
      simp [constVec3, tc]), fderiv_tc_mul_proj (c := a) (j := 0) (fun _ ↦ by simp [diagVec3])]
    simp [constVec3, tc]
  · rw [mlieBracket_apply_coord hV hW p 1, fderiv_tc_const (c := proj3 1 w) (fun _ ↦ by
      simp [constVec3, tc]), fderiv_tc_mul_proj (c := b) (j := 1) (fun _ ↦ by simp [diagVec3])]
    simp [constVec3, tc]
  · rw [mlieBracket_apply_coord hV hW p 2, fderiv_tc_const (c := proj3 2 w) (fun _ ↦ by
      simp [constVec3, tc]), fderiv_tc_mul_proj (c := c) (j := 2) (fun _ ↦ by simp [diagVec3])]
    simp [constVec3, tc]
private lemma lieDerivMetric_diagVec3 {ε : ℝ} (hε : ε ^ 2 = 1) (a b c : ℝ) (p : R3) (u v : TR3 p) :
    (example1Metric ε hε).lieDerivMetric (example1Metric ε hε).leviCivitaConnection
        (diagVec3 a b c) p u v =
      (1 / 2 : ℝ) * (a * tc p 0 u * tc p 0 v + b * tc p 1 u * tc p 1 v) +
        ε * ((1 / 2 : ℝ) * (-(a + b) * proj3 1 p * tc p 0 u + c * tc p 2 u)) *
          (example1Structure ε hε).η p v +
        ε * (example1Structure ε hε).η p u *
          ((1 / 2 : ℝ) * (-(a + b) * proj3 1 p * tc p 0 v + c * tc p 2 v)) := by
  let U := constVec3 (NormedSpace.fromTangentSpace p u)
  let W := constVec3 (NormedSpace.fromTangentSpace p v)
  have hU := contMDiff_constVec3 (NormedSpace.fromTangentSpace p u)
  have hW := contMDiff_constVec3 (NormedSpace.fromTangentSpace p v)
  have hV := contMDiff_diagVec3 a b c
  change (example1Metric ε hε).lieDerivMetric (example1Metric ε hε).leviCivitaConnection
    (diagVec3 a b c) p (U p) (W p) = _
  rw [(example1Metric ε hε).isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    (hV.contMDiffAt.mdifferentiableAt (by simp)) (hU.contMDiffAt.mdifferentiableAt (by simp))
    (hW.contMDiffAt.mdifferentiableAt (by simp)),
    TauCeti.mvfderiv_eq_fderiv_apply, mlieBracket_diagVec3_const, mlieBracket_diagVec3_const]
  change (fderiv ℝ (fun q : R3 ↦ example1Metric ε hε q (U q) (W q)) p)
      (NormedSpace.fromTangentSpace p (diagVec3 a b c p)) - _ - _ = _
  have hfd : HasFDerivAt (fun q : R3 ↦ example1Metric ε hε q (U q) (W q))
      (((-1 / 2 : ℝ) * ε * tc p 0 u * (example1Structure ε hε).η p v +
        (-1 / 2 : ℝ) * ε * (example1Structure ε hε).η p u * tc p 0 v) • proj3 1) p := by
    have h1 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * (-proj3 1 q * tc p 0 u + tc p 2 u))
        (((-1 / 2 : ℝ) * tc p 0 u) • proj3 1) p := by
      refine (((hasFDerivAt_proj3 p 1).neg.mul_const _).add_const _ |>.const_mul _).congr_fderiv ?_
      ext w; simp; ring
    have h2 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * (-proj3 1 q * tc p 0 v + tc p 2 v))
        (((-1 / 2 : ℝ) * tc p 0 v) • proj3 1) p := by
      refine (((hasFDerivAt_proj3 p 1).neg.mul_const _).add_const _ |>.const_mul _).congr_fderiv ?_
      ext w; simp; ring
    have hfun : (fun q ↦ example1Metric ε hε q (U q) (W q)) = fun q ↦
        ε * ((1 / 2 : ℝ) * (-proj3 1 q * tc p 0 u + tc p 2 u)) *
          ((1 / 2 : ℝ) * (-proj3 1 q * tc p 0 v + tc p 2 v)) +
        (1 / 4 : ℝ) * (tc p 0 u * tc p 0 v + tc p 1 u * tc p 1 v) :=
      funext fun q ↦ by rw [example1Metric_apply]; rfl
    rw [hfun]; refine (((h1.const_mul ε).mul h2).add_const _).congr_fderiv ?_
    ext w; simp [example1Structure_η_apply, tc]; ring
  have hp1 : proj3 1 (NormedSpace.fromTangentSpace p (diagVec3 a b c p)) = b * proj3 1 p := by
    simp [diagVec3, tb, basisVec3]
  rw [hfd.fderiv]; simp only [smul_apply, smul_eq_mul, hp1]
  simp only [constVec3, example1Metric_apply, example1Structure_η_apply,
    ContinuousLinearEquiv.symm_apply_apply, sub_apply, smul_apply, smul_eq_mul, map_sub, map_smul,
    proj_from_tb, ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false, proj3, tc]; ring
private lemma lieDerivPhi_scaleW {ε : ℝ} (hε : ε ^ 2 = 1) (s : ℝ)
    {X : Π p : R3, TangentSpace 𝓘(ℝ, R3) p} (hX : CMDiff ∞ (T% X)) (p : R3) :
    (example1Structure ε hε).lieDerivPhi (diagVec3 s s (2 * s)) X p = 0 := by
  let V := diagVec3 s s (2 * s); have hV : CMDiff ∞ (T% V) := contMDiff_diagVec3 s s (2 * s)
  have hφX : CMDiff ∞ (T% fun q ↦ (example1Structure ε hε).φ q (X q)) :=
    (example1Structure ε hε).contMDiff_φ_apply hX
  rw [(example1Structure ε hε).lieDerivPhi_def]
  have hV0 : ∀ q, tc q 0 (V q) = s * proj3 0 q := fun _ ↦ by simp [V, diagVec3]
  have hV1 : ∀ q, tc q 1 (V q) = s * proj3 1 q := fun _ ↦ by simp [V, diagVec3]
  have hV2 : ∀ q, tc q 2 (V q) = (2 * s) * proj3 2 q := fun _ ↦ by simp [V, diagVec3]
  have hφc : ∀ i, (fun q ↦ tc q i ((example1Structure ε hε).φ q (X q))) = fun q ↦
      match i with | 0 => tc q 1 (X q) | 1 => -tc q 0 (X q) | 2 => proj3 1 q * tc q 1 (X q) :=
    fun i ↦ funext fun q ↦ tc_ex1_φ hε q i (X q)
  have hφp : ∀ i, proj3 i (NormedSpace.fromTangentSpace p ((example1Structure ε hε).φ p (X p))) =
      match i with | 0 => tc p 1 (X p) | 1 => -tc p 0 (X p) | 2 => proj3 1 p * tc p 1 (X p) :=
    fun i ↦ tc_ex1_φ hε p i (X p)
  apply tc_ext
  · simp only [tc_sub, tc_zero]; rw [tc_ex1_φ hε p 0]; dsimp only
    rw [mlieBracket_apply_coord hV hφX p 0, mlieBracket_apply_coord hV hX p 1,
      fderiv_tc_mul_proj hV0, fderiv_tc_mul_proj hV1, hφc 0, hφp 0]; simp only [tc]; ring
  · simp only [tc_sub, tc_zero]; rw [tc_ex1_φ hε p 1]; dsimp only
    rw [mlieBracket_apply_coord hV hφX p 1, mlieBracket_apply_coord hV hX p 0,
      fderiv_tc_mul_proj hV0, fderiv_tc_mul_proj hV1, hφc 1, fderiv_neg_apply (diffAt_tc hX p 0),
      hφp 1]; simp only [tc]; ring
  · simp only [tc_sub, tc_zero]; rw [tc_ex1_φ hε p 2]; dsimp only
    rw [mlieBracket_apply_coord hV hφX p 2, mlieBracket_apply_coord hV hX p 1,
      fderiv_tc_mul_proj hV1, fderiv_tc_mul_proj hV2, hφc 2,
      fderiv_mul_apply (diffAt_proj3 p 1) (diffAt_tc hX p 1), fderiv_proj3_apply]
    have hV1p : proj3 1 (NormedSpace.fromTangentSpace p (V p)) = s * proj3 1 p := hV1 p
    rw [hV1p, hφp 2]; simp only [tc]; ring

/-- Parameterized diagonal vector field
`V = (2 - 6ε + (ε - 1)λ + (1 - 2ε)μ) x ∂_x + (2ε - λ) y ∂_y - (2 + ελ + μ) z ∂_z` on `ℝ³`. -/
def example1Vec (ε lam mu : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  diagVec3 (2 - 6 * ε + (ε - 1) * lam + (1 - 2 * ε) * mu) (2 * ε - lam) (-(2 + ε * lam + mu)) p

/-- Pointwise evaluation of `example1Vec`. -/
theorem example1Vec_def (ε lam mu : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    example1Vec ε lam mu p =
      ((2 - 6 * ε + (ε - 1) * lam + (1 - 2 * ε) * mu) * EuclideanSpace.proj 0 p) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        ((2 * ε - lam) * EuclideanSpace.proj 1 p) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        (-(2 + ε * lam + mu) * EuclideanSpace.proj 2 p) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  unfold example1Vec diagVec3 tb basisVec3; rfl

/-- On the spacelike (`ε = 1`) Sasakian manifold `example1Structure 1`, whenever `λ - μ = 6`,
`(g, example1Vec 1 λ μ, λ, μ)` is an `η`-Ricci soliton with `𝓛_V φ = 0`, and `example1Vec 1 λ μ`
is non-Killing if and only if `λ ≠ 2` (at `λ = 2, μ = -4`, it vanishes and is Killing). -/
theorem example1_spacelike_soliton {lam mu : ℝ} (h : lam - mu = 6) :
    (example1Structure 1 (by norm_num)).IsEtaRicciSoliton (example1Vec 1 lam mu) lam mu ∧
      (∀ (X : Π p : EuclideanSpace ℝ (Fin 3),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p),
        CMDiff ∞ (T% X) → ∀ p : EuclideanSpace ℝ (Fin 3),
          (example1Structure 1 (by norm_num)).lieDerivPhi (example1Vec 1 lam mu) X p = 0) ∧
      (¬ (example1Metric 1 (by norm_num)).IsKillingField
        (example1Metric 1 (by norm_num)).leviCivitaConnection (example1Vec 1 lam mu) ↔
          lam ≠ 2) := by
  have hV_eq : example1Vec 1 lam mu = diagVec3 (2 - lam) (2 - lam) (2 * (2 - lam)) := by
    funext p; apply tc_ext <;> simp only [example1Vec, diagVec3, tc_add, tc_smul, tc_tb_self,
      tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]
    · linear_combination (proj3 0 p) * h
    · ring
    · linear_combination (proj3 2 p) * h
  refine ⟨⟨by rw [hV_eq]; exact contMDiff_diagVec3 _ _ _, fun p u v ↦ ?_⟩,
    fun X hX p ↦ by rw [hV_eq]; exact lieDerivPhi_scaleW (by norm_num) (2 - lam) hX p, ?_⟩
  · rw [hV_eq, lieDerivMetric_diagVec3 (by norm_num) (2 - lam) (2 - lam) (2 * (2 - lam)) p u v,
      example1_ricciTensor (by norm_num) p u v]
    simp only [example1Metric_apply, example1Structure_η_apply, tc]
    linear_combination (-2 * ((1 / 2 : ℝ) * (-EuclideanSpace.proj 1 p *
        EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) +
        EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u))) *
      ((1 / 2 : ℝ) * (-EuclideanSpace.proj 1 p *
        EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p v) +
        EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p v)))) * h
  · constructor
    · intro hnot hlam2; apply hnot
      have hzero : example1Vec 1 lam mu = 0 := by rw [hV_eq, hlam2]; funext p; simp [diagVec3]
      rw [hzero]; exact (example1Metric 1 (by norm_num)).isKillingField_zero _
    · intro hne hK; rw [ContMDiffNondegenerateMetric.isKillingField_def] at hK
      have h0 := congr(($((hK 0)) (tb 0 0)) (tb 0 0))
      rw [hV_eq, lieDerivMetric_diagVec3 (by norm_num) (2 - lam) (2 - lam) (2 * (2 - lam)) 0
        (tb 0 0) (tb 0 0)] at h0
      simp only [example1Structure_η_apply, map_zero, tc_tb_self, tc_tb_10, tc_tb_20,
        proj_from_tb, ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false] at h0
      change _ = (0 : ℝ) at h0; apply hne; linarith

/-- On the timelike (`ε = -1`) Sasakian manifold `example1Structure (-1)`, the parameterized
vector field `V = example1Vec (-1) λ μ` defines an `η`-Ricci soliton if and only if `V` is a
Killing vector field, if and only if `λ = -2` and `μ = -4`, in which case `V = 0`. -/
theorem example1_timelike_paperVec_iff {lam mu : ℝ} :
    ((example1Structure (-1) (by norm_num)).IsEtaRicciSoliton
        (example1Vec (-1) lam mu) lam mu ↔ lam = -2 ∧ mu = -4) ∧
      ((example1Metric (-1) (by norm_num)).IsKillingField
        (example1Metric (-1) (by norm_num)).leviCivitaConnection
        (example1Vec (-1) lam mu) ↔ lam = -2 ∧ mu = -4) ∧
      ((example1Structure (-1) (by norm_num)).IsEtaRicciSoliton
        (example1Vec (-1) lam mu) lam mu ↔
        (example1Metric (-1) (by norm_num)).IsKillingField
          (example1Metric (-1) (by norm_num)).leviCivitaConnection
          (example1Vec (-1) lam mu)) ∧
      (lam = -2 ∧ mu = -4 → example1Vec (-1) lam mu = 0) := by
  let a := 2 - 6 * (-1 : ℝ) + ((-1 : ℝ) - 1) * lam + (1 - 2 * (-1 : ℝ)) * mu
  let b := 2 * (-1 : ℝ) - lam; let c := -(2 + (-1 : ℝ) * lam + mu)
  have hzero_eq : example1Vec (-1) (-2) (-4) = 0 := by
    funext p; apply tc_ext <;> (simp only [example1Vec, diagVec3, tc_add, tc_smul, tc_tb]; norm_num)
  have hsol_iff : (example1Structure (-1) (by norm_num)).IsEtaRicciSoliton
      (example1Vec (-1) lam mu) lam mu ↔ lam = -2 ∧ mu = -4 := by
    constructor
    · intro hsol
      have h0 := hsol.soliton_eq 0 (tb 0 0) (tb 0 0)
      have h1 := hsol.soliton_eq 0 (tb 0 1) (tb 0 1)
      have h2 := hsol.soliton_eq 0 (tb 0 2) (tb 0 2)
      change (example1Metric (-1) (by norm_num)).lieDerivMetric _ (diagVec3 a b c) 0 _ _ + _ + _ +
        _ = 0 at h0 h1 h2
      rw [lieDerivMetric_diagVec3 (by norm_num) a b c 0,
        example1_ricciTensor (by norm_num) 0] at h0 h1 h2
      simp only [example1Metric_apply, example1Structure_η_apply, map_zero,
        tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21,
        proj_from_tb, ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false] at h0 h1 h2
      dsimp only [a, b, c] at h0 h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by
        rw [hzero_eq]
        exact contMDiff_vec3 (by simp [contDiff_const]) (by simp [contDiff_const])
          (by simp [contDiff_const]), fun p u v ↦ ?_⟩
      rw [hzero_eq, ContMDiffNondegenerateMetric.lieDerivMetric_zero]
      change 0 + 2 * (example1Metric (-1) (by norm_num)).leviCivitaConnection.ricciTensor p u v +
        2 * (-2 : ℝ) * example1Metric (-1) (by norm_num) p u v +
        2 * (-4 : ℝ) * (example1Structure (-1) (by norm_num)).η p u *
          (example1Structure (-1) (by norm_num)).η p v = 0
      rw [example1_ricciTensor (by norm_num) p u v]; ring
  have hkill_iff : (example1Metric (-1) (by norm_num)).IsKillingField
      (example1Metric (-1) (by norm_num)).leviCivitaConnection
      (example1Vec (-1) lam mu) ↔ lam = -2 ∧ mu = -4 := by
    constructor
    · intro hK
      rw [ContMDiffNondegenerateMetric.isKillingField_def] at hK
      have h1 := congr(($((hK 0)) (tb 0 1)) (tb 0 1))
      have h2 := congr(($((hK 0)) (tb 0 2)) (tb 0 2))
      change (example1Metric (-1) (by norm_num)).lieDerivMetric _ (diagVec3 a b c) 0 _ _ = 0
        at h1 h2
      rw [lieDerivMetric_diagVec3 (by norm_num) a b c 0] at h1 h2
      simp only [example1Structure_η_apply, map_zero, tc_tb_self, tc_tb_01, tc_tb_02,
        tc_tb_12, tc_tb_21, proj_from_tb, ite_true, show (2 : Fin 3) ≠ 1 by decide,
        ite_false] at h1 h2
      dsimp only [b, c] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      rw [hzero_eq]; exact (example1Metric (-1) (by norm_num)).isKillingField_zero _
  exact ⟨hsol_iff, hkill_iff, hsol_iff.trans hkill_iff.symm,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, hzero_eq]⟩

/-- The anisotropic dilation vector field `W = x ∂_x + y ∂_y + 2 z ∂_z` on `ℝ³`, providing a
non-Killing `η`-Ricci soliton on the timelike (`ε = -1`) Sasakian manifold
`example1Structure (-1)`. -/
def example1TimelikeSolitonVec (p : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := diagVec3 1 1 2 p

/-- On the `3`-dimensional (`n = 1`) timelike (`ε = -1`) Sasakian pseudo-metric manifold
`example1Structure (-1)` on `ℝ³`, the smooth vector field `W = x ∂_x + y ∂_y + 2 z ∂_z` with
`λ = -3` and `μ = -3` satisfies:
1. `example1Structure (-1)` is a `3`-dimensional Sasakian pseudo-metric manifold with `ξ` everywhere
   timelike;
2. `(g, W, -3, -3)` is an `η`-Ricci soliton;
3. `W` is **not** a Killing vector field;
4. `Ric(ξ, ξ) = 2` at `0`, whereas `(n ε + (μ ε - λ)/2) g(ξ, ξ) + (n(ε + 1)/2 + λ(ε + 1)/4 +
   (ε - 3)μ/4) η(ξ)²` evaluates to `1 ≠ 2`;
5. `r = 2` at `0`, whereas `(ε/4)(λ - μ + 8n² + (4μ + 6)n) + (1/4)(-λ + μ - 4λn + 2n)` evaluates
   to `3 ≠ 2`. -/
theorem counterexample_thm3_1_and_thm3_3a :
    let g := example1Metric (-1) (by norm_num)
    let S := example1Structure (-1) (by norm_num)
    let n : ℕ := 1; let ε : ℝ := -1; let lam : ℝ := -3; let mu : ℝ := -3
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * n + 1 ∧
      S.IsSasakianPseudoMetric ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), g.IsTimelikeAt p (S.ξ p)) ∧
      S.IsEtaRicciSoliton example1TimelikeSolitonVec lam mu ∧
      ¬ g.IsKillingField g.leviCivitaConnection example1TimelikeSolitonVec ∧
      g.leviCivitaConnection.ricciTensor 0 (S.ξ 0) (S.ξ 0) = 2 ∧
      ((n : ℝ) * ε + (mu * ε - lam) / 2) * g 0 (S.ξ 0) (S.ξ 0) +
          ((n : ℝ) / 2 * (ε + 1) + lam / 4 * (ε + 1) + (ε - 3) / 4 * mu) *
            S.η 0 (S.ξ 0) * S.η 0 (S.ξ 0) = 1 ∧
      g.scalarCurvature g.leviCivitaConnection 0 = 2 ∧
      (1 / 4 : ℝ) * ε * (lam - mu + 8 * (n : ℝ) ^ 2 + (4 * mu + 6) * (n : ℝ)) +
          (1 / 4 : ℝ) * (-lam + mu - 4 * lam * (n : ℝ) + 2 * (n : ℝ)) = 3 := by
  intro g S n ε lam mu
  refine ⟨by simp [finrank_euclideanSpace, n], example1_isSasakian (by norm_num),
    fun p ↦ (S.isTimelikeAt_ξ_iff p).mpr rfl, ?_, ?_, ?_, ?_, ?_, by norm_num [n, ε, lam, mu]⟩
  · refine ⟨contMDiff_diagVec3 1 1 2, fun p u v ↦ ?_⟩
    dsimp only [g, S, lam, mu]; unfold example1TimelikeSolitonVec
    rw [lieDerivMetric_diagVec3 (by norm_num) 1 1 2 p u v, example1_ricciTensor (by norm_num) p u v]
    simp only [example1Metric_apply, example1Structure_η_apply, tc]; ring
  · intro hK; rw [ContMDiffNondegenerateMetric.isKillingField_def] at hK
    have h0 := congr(($((hK 0)) (tb 0 0)) (tb 0 0))
    dsimp only [g] at h0; unfold example1TimelikeSolitonVec at h0
    rw [lieDerivMetric_diagVec3 (by norm_num) 1 1 2 0 (tb 0 0) (tb 0 0)] at h0
    simp only [example1Structure_η_apply, map_zero, tc_tb_self, tc_tb_10, tc_tb_20] at h0
    norm_num at h0
  · dsimp only [g, S]
    rw [example1_ricciTensor (by norm_num) 0 ((example1Structure (-1) (by norm_num)).ξ 0)
        ((example1Structure (-1) (by norm_num)).ξ 0),
      (example1Structure (-1) (by norm_num)).metric_ξ_ξ,
      (example1Structure (-1) (by norm_num)).η_ξ]; norm_num
  · dsimp only [g, S]
    rw [(example1Structure (-1) (by norm_num)).metric_ξ_ξ,
      (example1Structure (-1) (by norm_num)).η_ξ]; norm_num [n, ε, lam, mu]
  · dsimp only [g]; rw [example1_scalarCurvature (ε := -1) (by norm_num) 0]; norm_num

/-! ### Part B: Blair's Flat 3D Contact Metric Manifold, Theorem 3.5 Counterexample, & Section 4 -/
private def blairBilinCLM : R3 →L[ℝ] R3 →L[ℝ] ℝ :=
  (1 / 4 : ℝ) • (coordBilinCLM 0 0 + coordBilinCLM 1 1 + coordBilinCLM 2 2)
@[simp] private lemma blairBilinCLM_apply (u v : R3) :
    blairBilinCLM u v = (1 / 4 : ℝ) * (proj3 0 u * proj3 0 v + proj3 1 u * proj3 1 v +
      proj3 2 u * proj3 2 v) := by
  change ((1 / 4 : ℝ) • (coordBilinCLM 0 0 + coordBilinCLM 1 1 + coordBilinCLM 2 2)) u v = _
  simp only [add_apply, smul_apply, smul_eq_mul, coordBilinCLM_apply]

/-- **Blair's flat Riemannian metric** `g = (1/4)(dx² + dy² + dz²)` on `ℝ³`. -/
def blairMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) where
  toContMDiffSection := ⟨fun _ ↦ blairBilinCLM, contMDiff_constBilin3 blairBilinCLM⟩
  symm p := ⟨fun u v ↦ by
    change blairBilinCLM (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v) =
      blairBilinCLM (NormedSpace.fromTangentSpace p v) (NormedSpace.fromTangentSpace p u)
    simp only [blairBilinCLM_apply]; ring⟩
  nondegenerate p := by
    have hsep : ∀ u : TR3 p, (∀ v : TR3 p, blairBilinCLM (NormedSpace.fromTangentSpace p u)
        (NormedSpace.fromTangentSpace p v) = 0) → u = 0 := fun u hu ↦ by
      have h0 := hu (tb p 0); have h1 := hu (tb p 1); have h2 := hu (tb p 2)
      simp [blairBilinCLM_apply] at h0 h1 h2
      have h : ∀ i : Fin 3, tc p i u = 0 := fun i ↦ by fin_cases i <;> (dsimp [tc]; linarith)
      exact tc_ext ((h 0).trans (tc_zero p 0).symm) ((h 1).trans (tc_zero p 1).symm)
        ((h 2).trans (tc_zero p 2).symm)
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      have hs : blairBilinCLM (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v)
          = blairBilinCLM (NormedSpace.fromTangentSpace p v)
            (NormedSpace.fromTangentSpace p u) := by simp only [blairBilinCLM_apply]; ring
      exact hs ▸ hv u⟩

/-- Pointwise evaluation of `blairMetric`. -/
theorem blairMetric_apply (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    blairMetric p u v = (1 / 4 : ℝ) *
      (EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) *
          EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p v) +
        EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u) *
          EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p v) +
        EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u) *
          EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p v)) := by
  unfold blairMetric; exact blairBilinCLM_apply u v
private lemma blairMetric_eval (p : R3) (u v : TR3 p) :
    blairMetric p u v = (1 / 4 : ℝ) * (tc p 0 u * tc p 0 v + tc p 1 u * tc p 1 v +
      tc p 2 u * tc p 2 v) := by rw [blairMetric_apply]; rfl
private lemma blairMetric_isLeviCivita_model :
    blairMetric.IsLeviCivitaConnection (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, R3) R3) := by
  refine ⟨blairMetric.isMetricCompatible_def.mpr fun p Y Z hY hZ v ↦ ?_,
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, R3)⟩
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, R3) R3
  have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hfZ := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hZ
  have hd := (blairBilinCLM.isBoundedBilinearMap.hasFDerivAt (p := (Y p, Z p))).comp p
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hY' := leviCivitaConnection_eq_fderiv_model_space (x := p) hfY v
  have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := p) hfZ v
  have hfun : (fun q : R3 ↦ blairMetric q (Y q) (Z q)) =
      (fun r : R3 × R3 ↦ blairBilinCLM r.1 r.2) ∘ fun q ↦ (Y q, Z q) := rfl
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hfun, hd.fderiv]
  change blairBilinCLM (Y p) (fderiv ℝ (Z : R3 → R3) p v) +
    blairBilinCLM (fderiv ℝ (Y : R3 → R3) p v) (Z p) =
    blairBilinCLM (cov0 Y p v) (Z p) + blairBilinCLM (Y p) (cov0 Z p v)
  change cov0 Y p v = fderiv ℝ (Y : R3 → R3) p v at hY'
  change cov0 Z p v = fderiv ℝ (Z : R3 → R3) p v at hZ'
  rw [hY', hZ', add_comm]

/-- On differentiable vector fields, the Levi-Civita connection of `blairMetric` agrees with the
flat Euclidean connection. -/
theorem blairMetric_leviCivitaConnection_apply
    {Y : Π p : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p}
    {p : EuclideanSpace ℝ (Fin 3)} (hY : MDiffAt (T% Y) p)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    blairMetric.leviCivitaConnection Y p v =
      CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y p v :=
  blairMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    blairMetric_isLeviCivita_model hY v

/-- `blairMetric` is flat: its curvature tensor vanishes everywhere. -/
@[simp] theorem blairMetric_curvatureTensor (p : EuclideanSpace ℝ (Fin 3)) :
    blairMetric.leviCivitaConnection.curvatureTensor p = 0 := by
  have hcongr := CovariantDerivative.curvatureTensor_congr (cov := blairMetric.leviCivitaConnection)
    (cov' := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, R3) R3)
    (fun σ hσ y ↦ ContinuousLinearMap.ext fun v ↦
      blairMetric_leviCivitaConnection_apply (hσ.contMDiffAt.mdifferentiableAt (by simp)) v) p
  rw [hcongr, curvatureTensor_leviCivitaConnection_model_space]

/-- The Ricci tensor of `blairMetric` vanishes everywhere. -/
theorem blairMetric_ricciTensor (p : EuclideanSpace ℝ (Fin 3)) :
    blairMetric.leviCivitaConnection.ricciTensor p = 0 :=
  CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ p
    (blairMetric_curvatureTensor p)

/-- The Ricci operator `Q` of `blairMetric` vanishes everywhere. -/
@[simp] theorem blairMetric_ricciOp (p : EuclideanSpace ℝ (Fin 3)) :
    blairMetric.ricciOp blairMetric.leviCivitaConnection p = 0 := by
  ext u; apply (blairMetric.nondegenerate p).1; intro v
  change blairMetric p (blairMetric.ricciOp blairMetric.leviCivitaConnection p u) v = 0
  rw [blairMetric.apply_ricciOp_apply, blairMetric_ricciTensor]; rfl

/-- The scalar curvature of `blairMetric` vanishes everywhere. -/
theorem blairMetric_scalarCurvature (p : EuclideanSpace ℝ (Fin 3)) :
    blairMetric.scalarCurvature blairMetric.leviCivitaConnection p = 0 :=
  blairMetric.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ p (blairMetric_curvatureTensor p)
private def blairEtaLinear (p : R3) : Module.Dual ℝ (TR3 p) where
  toFun u := (1 / 2 : ℝ) * (Real.cos (proj3 2 p) * tc p 0 u + Real.sin (proj3 2 p) * tc p 1 u)
  map_add' u v := by simp only [tc_add]; ring
  map_smul' c u := by simp only [tc_smul, smul_eq_mul, RingHom.id_apply]; ring
private def blairPhiLinear (p : R3) : TR3 p →ₗ[ℝ] TR3 p where
  toFun u := (Real.sin (proj3 2 p) * tc p 2 u) • tb p 0 +
    (-Real.cos (proj3 2 p) * tc p 2 u) • tb p 1 +
    (-Real.sin (proj3 2 p) * tc p 0 u + Real.cos (proj3 2 p) * tc p 1 u) • tb p 2
  map_add' u v := by apply tc_ext <;> simp <;> ring
  map_smul' c u := by apply tc_ext <;> simp <;> ring
private lemma blair_metric_φ_φ (p : R3) (u v : TR3 p) :
    blairMetric p (blairPhiLinear p u) (blairPhiLinear p v) =
      blairMetric p u v - 1 * blairEtaLinear p u * blairEtaLinear p v := by
  have hcs := Real.cos_sq_add_sin_sq (proj3 2 p)
  rw [blairMetric_eval, blairMetric_eval]
  simp only [blairPhiLinear, blairEtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add, tc_smul,
    tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]
  linear_combination ((1 / 4 : ℝ) * (tc p 0 u * tc p 0 v + tc p 1 u * tc p 1 v +
    tc p 2 u * tc p 2 v)) * hcs

/-- **Blair's flat 3D contact metric structure** on `ℝ³` with `ε = 1`,
`η = (1/2)(cos z dx + sin z dy)`, and `ξ = 2(cos z ∂_x + sin z ∂_y)`. -/
def blairStructure : AlmostContactPseudoMetricStructure blairMetric where
  toAlmostContact p :=
    { φ := blairPhiLinear p
      ξ := (2 * Real.cos (proj3 2 p)) • tb p 0 + (2 * Real.sin (proj3 2 p)) • tb p 1
      η := blairEtaLinear p
      η_ξ := by
        simp only [blairEtaLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add, tc_smul,
          tc_tb_self, tc_tb_01, tc_tb_10]
        linear_combination Real.cos_sq_add_sin_sq (proj3 2 p)
      φ_apply_φ u := by
        have hcs := Real.cos_sq_add_sin_sq (proj3 2 p)
        apply tc_ext <;> simp only [blairPhiLinear, blairEtaLinear, LinearMap.coe_mk, AddHom.coe_mk,
          tc_add, tc_neg, tc_smul, tc_tb_self, tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20,
          tc_tb_21]
        · linear_combination -(tc p 0 u) * hcs
        · linear_combination -(tc p 1 u) * hcs
        · linear_combination -(tc p 2 u) * hcs }
  eps := 1; eps_sq := by norm_num
  contMDiff_ξ := by
    have hp2 := contDiff_proj3 2
    exact contMDiff_vec3 (by simpa using contDiff_const.mul (Real.contDiff_cos.comp hp2))
      (by simpa using contDiff_const.mul (Real.contDiff_sin.comp hp2)) (by simp [contDiff_const])
  contMDiff_φ_apply {X} hX := by
    have hcos := Real.contDiff_cos.comp (contDiff_proj3 2)
    have hsin := Real.contDiff_sin.comp (contDiff_proj3 2)
    refine contMDiff_vec3 (by simpa [blairPhiLinear] using hsin.mul (contDiff_tc hX 2))
      (by simpa [blairPhiLinear] using hcos.neg.mul (contDiff_tc hX 2)) ?_
    simpa [blairPhiLinear] using (hsin.neg.mul (contDiff_tc hX 0)).add
      (hcos.mul (contDiff_tc hX 1))
  metric_φ_φ := blair_metric_φ_φ

@[simp] theorem blairStructure_eps : blairStructure.eps = 1 := by unfold blairStructure; rfl

@[simp] theorem blairStructure_ξ (p : EuclideanSpace ℝ (Fin 3)) :
    blairStructure.ξ p =
      (2 * Real.cos (EuclideanSpace.proj 2 p)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (2 * Real.sin (EuclideanSpace.proj 2 p)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 1) := by
  unfold blairStructure tb basisVec3; rfl

@[simp] theorem blairStructure_η_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    blairStructure.η p u =
      (1 / 2 : ℝ) * (Real.cos (EuclideanSpace.proj 2 p) *
          EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) +
        Real.sin (EuclideanSpace.proj 2 p) *
          EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u)) := by
  unfold blairStructure blairEtaLinear tc; rfl

@[simp] theorem blairStructure_φ_apply (p : EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    blairStructure.φ p u =
      (Real.sin (EuclideanSpace.proj 2 p) *
          EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (-Real.cos (EuclideanSpace.proj 2 p) *
            EuclideanSpace.proj 2 (NormedSpace.fromTangentSpace p u)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        (-Real.sin (EuclideanSpace.proj 2 p) *
              EuclideanSpace.proj 0 (NormedSpace.fromTangentSpace p u) +
            Real.cos (EuclideanSpace.proj 2 p) *
              EuclideanSpace.proj 1 (NormedSpace.fromTangentSpace p u)) •
          (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  unfold blairStructure blairPhiLinear tc tb basisVec3; rfl

/-- Blair's flat structure on `ℝ³` satisfies the contact condition `dη = Φ`. -/
theorem blairStructure_isContactPseudoMetric : blairStructure.IsContactPseudoMetric := by
  rw [blairStructure.isContactPseudoMetric_iff_twoDEta]; intro X Y hX hY p
  have hη_diff : ∀ {W : Π q : R3, TangentSpace 𝓘(ℝ, R3) q} (hW : CMDiff ∞ (T% W)) (v),
      mvfderiv 𝓘(ℝ, R3) (fun q ↦ blairStructure.η q (W q)) p v =
        (1 / 2 : ℝ) * (-Real.sin (proj3 2 p) * tc p 2 v * tc p 0 (W p) +
          Real.cos (proj3 2 p) * fderiv ℝ (fun q ↦ tc q 0 (W q)) p
            (NormedSpace.fromTangentSpace p v) + Real.cos (proj3 2 p) * tc p 2 v * tc p 1 (W p) +
          Real.sin (proj3 2 p) * fderiv ℝ (fun q ↦ tc q 1 (W q)) p
            (NormedSpace.fromTangentSpace p v)) := fun {W} hW v ↦ by
    have hcos : HasFDerivAt (fun q ↦ Real.cos (proj3 2 q)) ((-Real.sin (proj3 2 p)) • proj3 2) p :=
      by simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (proj3 2 p)).comp_hasFDerivAt p (hasFDerivAt_proj3 p 2)
    have hsin : HasFDerivAt (fun q ↦ Real.sin (proj3 2 q)) (Real.cos (proj3 2 p) • proj3 2) p :=
      by simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (proj3 2 p)).comp_hasFDerivAt p (hasFDerivAt_proj3 p 2)
    have hfd := ((hcos.mul (diffAt_tc hW p 0).hasFDerivAt).add
      (hsin.mul (diffAt_tc hW p 1).hasFDerivAt)).const_mul (1 / 2 : ℝ)
    have hfun : (fun q ↦ blairStructure.η q (W q)) = fun y ↦ (1 / 2 : ℝ) *
        (((fun q ↦ Real.cos (proj3 2 q)) * fun q ↦ tc q 0 (W q)) +
          (fun q ↦ Real.sin (proj3 2 q)) * fun q ↦ tc q 1 (W q)) y := rfl
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    change (fderiv ℝ (fun q ↦ blairStructure.η q (W q)) p) (NormedSpace.fromTangentSpace p v) = _
    rw [hfun, hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, tc]; ring
  rw [blairStructure.twoDEta_def, hη_diff hY (X p), hη_diff hX (Y p), blairMetric_eval]
  change _ - (1 / 2 : ℝ) * (Real.cos (proj3 2 p) * tc p 0 (mlieBracket 𝓘(ℝ, R3) X Y p) +
    Real.sin (proj3 2 p) * tc p 1 (mlieBracket 𝓘(ℝ, R3) X Y p)) =
    2 * ((1 / 4 : ℝ) * (tc p 0 (X p) * tc p 0 (blairPhiLinear p (Y p)) +
      tc p 1 (X p) * tc p 1 (blairPhiLinear p (Y p)) +
      tc p 2 (X p) * tc p 2 (blairPhiLinear p (Y p))))
  rw [mlieBracket_apply_coord hX hY p 0, mlieBracket_apply_coord hX hY p 1]
  simp only [blairPhiLinear, LinearMap.coe_mk, AddHom.coe_mk, tc_add, tc_smul, tc_tb_self,
    tc_tb_01, tc_tb_02, tc_tb_10, tc_tb_12, tc_tb_20, tc_tb_21]; simp only [tc]; ring

/-- Blair's flat 3D contact metric manifold is **not** `K`-contact: `ξ` is not a Killing field of
`blairMetric`. -/
theorem blairStructure_not_isKContactPseudoMetric : ¬ blairStructure.IsKContactPseudoMetric := by
  rintro ⟨_, hK⟩; rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply] at hK
  have h0 := hK 0 (tb 0 1) (tb 0 2)
  have hξd := (contMDiff_vectorSpace_iff_contDiff.mp blairStructure.contMDiff_ξ).differentiable
    (by simp) (0 : R3)
  have hcov : ∀ v : TR3 0, blairMetric.leviCivitaConnection blairStructure.ξ 0 v =
      fderiv ℝ (blairStructure.ξ : R3 → R3) 0 v := fun v ↦ by
    rw [blairMetric_leviCivitaConnection_apply (blairStructure.mdifferentiableAt_ξ 0) v]
    exact leviCivitaConnection_eq_fderiv_model_space (x := (0 : R3)) hξd v
  rw [hcov (tb 0 1), hcov (tb 0 2)] at h0
  let p0 : R3 := 0
  have hd : HasFDerivAt (blairStructure.ξ : R3 → R3)
      ((proj3 2 : R3 →L[ℝ] ℝ).smulRight ((2 : ℝ) • basisVec3 1)) p0 := by
    have hc : HasFDerivAt (fun q ↦ (2 : ℝ) * Real.cos (proj3 2 q)) (0 : _ →L[ℝ] ℝ) p0 := by
      simpa [p0, Function.comp_def] using
        ((Real.hasDerivAt_cos (proj3 2 p0)).comp_hasFDerivAt p0 (hasFDerivAt_proj3 p0 2)).const_mul
          (2 : ℝ)
    have hs : HasFDerivAt (fun q ↦ (2 : ℝ) * Real.sin (proj3 2 q)) ((2 : ℝ) • proj3 2) p0 := by
      simpa [p0, Function.comp_def] using
        ((Real.hasDerivAt_sin (proj3 2 p0)).comp_hasFDerivAt p0 (hasFDerivAt_proj3 p0 2)).const_mul
          (2 : ℝ)
    have hfun : (blairStructure.ξ : R3 → R3) =
        (fun y ↦ ((2 : ℝ) * Real.cos (proj3 2 y)) • basisVec3 0) +
          (fun y ↦ ((2 : ℝ) * Real.sin (proj3 2 y)) • basisVec3 1) := funext fun _ ↦ rfl
    rw [hfun]; refine ((hc.smul_const (basisVec3 0)).add (hs.smul_const (basisVec3 1))).congr_fderiv
      (by ext v i; simp; ring)
  rw [hd.fderiv] at h0
  have h1 : blairBilinCLM (((proj3 2).smulRight ((2 : ℝ) • basisVec3 1))
        (NormedSpace.fromTangentSpace 0 (tb 0 1))) (NormedSpace.fromTangentSpace 0 (tb 0 2)) +
      blairBilinCLM (NormedSpace.fromTangentSpace 0 (tb 0 1))
        (((proj3 2).smulRight ((2 : ℝ) • basisVec3 1))
          (NormedSpace.fromTangentSpace 0 (tb 0 2))) = 0 := h0
  rw [blairBilinCLM_apply, blairBilinCLM_apply] at h1; simp [tb, basisVec3] at h1

/-- Blair's flat 3D contact metric manifold is a `(0, 0)`-contact pseudo-metric manifold with
`ε κ = 0 < 1`. -/
theorem blairStructure_isKappaMu_zero :
    blairStructure.IsKappaMuContactPseudoMetric 0 0 ∧ blairStructure.eps * 0 < 1 := by
  refine ⟨⟨blairStructure_isContactPseudoMetric, fun p u v ↦ ?_⟩, by simp⟩
  simp [blairMetric_curvatureTensor]

/-- On Blair's flat `3`-dimensional (`dim = 2 * 1 + 1`) contact metric manifold, the zero potential
`V = 0 • ξ = 0` with `λ = 0, μ = 0` is collinear with `ξ`, defines an `η`-Ricci soliton, and
satisfies `Q φ = φ Q` (since `Q = 0`), yet the manifold is **not** `K`-contact and
`-ε λ - μ = 0 ≠ 2 = 2 * 1`. -/
theorem counterexample_thm3_5_zero_potential :
    let V : Π p : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
      fun p ↦ (0 : ℝ) • blairStructure.ξ p
    let n : ℕ := 1
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * n + 1 ∧
      blairStructure.IsContactPseudoMetric ∧
      blairStructure.IsEtaRicciSoliton V 0 0 ∧
      (∀ (p : EuclideanSpace ℝ (Fin 3))
          (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p),
        blairMetric.ricciOp blairMetric.leviCivitaConnection p (blairStructure.φ p u) =
          blairStructure.φ p (blairMetric.ricciOp blairMetric.leviCivitaConnection p u)) ∧
      ¬ blairStructure.IsKContactPseudoMetric ∧
      -blairStructure.eps * 0 - 0 ≠ 2 * (n : ℝ) := by
  intro V n; have hV0 : V = 0 := funext fun p ↦ zero_smul ℝ _
  refine ⟨by simp [finrank_euclideanSpace, n], blairStructure_isContactPseudoMetric,
    ⟨?_, fun p u v ↦ by rw [hV0, ContMDiffNondegenerateMetric.lieDerivMetric_zero]; simp⟩,
    fun p u ↦ by simp [blairMetric_ricciOp], blairStructure_not_isKContactPseudoMetric, by simp [n]⟩
  rw [hV0]
  exact contMDiff_vec3 (by simp [contDiff_const]) (by simp [contDiff_const])
    (by simp [contDiff_const])

/-- Blair's flat `3`-dimensional `(0, 0)`-contact metric manifold (`ε κ = 0 < 1`, non-`K`-contact)
admits the gradient `η`-Ricci soliton `(f = 0, λ = 0, τ = 0)`. -/
theorem blairStructure_gradientSoliton_zero :
    blairStructure.IsGradientEtaRicciSoliton (fun _ ↦ 0) 0 0 := by
  refine ⟨contMDiff_const, fun p u v ↦ ?_⟩
  have hgrad0 : mgradient blairMetric (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = 0 := by
    funext q; apply (blairMetric.nondegenerate q).1; intro w
    change blairMetric q (mgradient blairMetric (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (0 : ℝ)) q) w = 0
    rw [apply_mgradient, mvfderiv_const]; rfl
  simp [hessian_def, hgrad0, blairMetric.leviCivitaConnection.zero]

end CoordHelpers

end

end Papers.arxiv_2103_05052
