module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2102_13126.BoundaryDegeneracy

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Cylindrical Gray Stability and $z$-Symmetry Scaling

This module formalizes Sections 2–3 of the contact-topological structural stability theory of
Yichen Hu and Thomas Machon, *"Stability of highly-twisted Skyrmions from contact topology"*
(`arXiv:2102.13126v1`, lines 213–240), under standard Lean axioms:

1. **Hu–Machon two-step cylindrical Gray stability** (`\eqref{eq:gray}`, `main.tex:213-220`,
   `\ref{fig:diffeo}`): `exists_openChiralDomain_gray_isotopy`, `exists_cylindrical_gray_isotopy`,
   and `collar_pullback_eq_of_stationary`.
2. **$z$-symmetry, block-triangular inverse Jacobian, and $m_z$ scaling** (`\eqref{eq:jac}`,
   `main.tex:224-240`): `inverse_jacobian_block_triangular`,
   `fibered_pullback_z_component_scaling`, `z_component_sign_iff`, and
   `cylindrical_gray_z_component_scaling`.

## Main declarations

- `Papers.arxiv_2102_13126.exists_openChiralDomain_gray_isotopy`,
  `Papers.arxiv_2102_13126.exists_cylindrical_gray_isotopy`,
  `Papers.arxiv_2102_13126.collar_pullback_eq_of_stationary`,
  `Papers.arxiv_2102_13126.contMDiff_extendFromOpenProd`.
- `Papers.arxiv_2102_13126.inverse_jacobian_block_triangular`,
  `Papers.arxiv_2102_13126.fibered_pullback_z_component_scaling`,
  `Papers.arxiv_2102_13126.z_component_sign_iff`,
  `Papers.arxiv_2102_13126.cylindrical_gray_z_component_scaling`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:213-220`, ``, ``:
  `exists_openChiralDomain_gray_isotopy`, `exists_cylindrical_gray_isotopy`,
  `collar_pullback_eq_of_stationary`.
- `main.tex:224-240`, ``: `inverse_jacobian_block_triangular`,
  `fibered_pullback_z_component_scaling`, `z_component_sign_iff`,
  `cylindrical_gray_z_component_scaling`.

## Formalization notes

In `main.tex:213-219`, extending Gray's isotopy $G_t : S_0 \times \mathbb{R} \to S_0 \times
\mathbb{R}$ by the identity across $\partial S_0 \times \mathbb{R}$ to establish `\eqref{eq:gray}`
globally on $M \times \mathbb{R}$ requires boundary-collar stationarity near $\partial S_0$
(`exists_cylindrical_gray_isotopy`, `collar_pullback_eq_of_stationary`). See
`Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open Filter Function Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_euc3_eq (u w : Euc3) :
    ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private def proj3To2CLM : Euc3 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x ↦ toLp 2 ![x 0, x 1]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } : Euc3 →ₗ[ℝ] Euc2)

private lemma proj3To2CLM_apply (x : Euc3) : proj3To2CLM x = toLp 2 ![x 0, x 1] := rfl

private def embed2To3CLM : Euc2 →L[ℝ] Euc3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p ↦ toLp 2 ![p 0, p 1, 0]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } : Euc2 →ₗ[ℝ] Euc3)

private lemma embed2To3CLM_apply (p : Euc2) : embed2To3CLM p = toLp 2 ![p 0, p 1, 0] := rfl

private lemma inner_basis3_linear (u v : Euc3) :
    u 0 * ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, v⟫ +
      u 1 * ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1, v⟫ +
      u 2 * ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, v⟫ = ⟪u, v⟫ := by
  rw [inner_euc3_eq, inner_euc3_eq, inner_euc3_eq, inner_euc3_eq]
  simp [EuclideanSpace.basisFun_apply]

private lemma smoothForm_mpullback_congr
    {E H M E' H' M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : M → M'} (h : f = g)
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (α : TauCeti.SmoothForm I' M' F k) :
    TauCeti.SmoothForm.mpullback f hf α = TauCeti.SmoothForm.mpullback g hg α := by
  subst h; rfl

/-! ### 2. Hu–Machon two-step cylindrical Gray stability construction -/

private lemma contMDiff_cylindricalCoeff (U : Opens Euc2) (v : ℝ → Euc2 → Euc3)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ (U : Set Euc2))) (i : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × openCylinder U ↦ v q.1 (proj3To2CLM q.2.1) i) := by
  have hv_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) ∞
      (fun q : ℝ × openCylinder U ↦ v q.1 (proj3To2CLM q.2.1)) := fun q₀ ↦ by
    have hmem : (q₀.1, proj3To2CLM q₀.2.1) ∈ Set.univ ×ˢ (U : Set Euc2) :=
      ⟨trivial, (mem_openCylinder_iff U q₀.2.1).mp q₀.2.2⟩
    have hcd := hv.contDiffAt ((isOpen_univ.prod U.isOpen).mem_nhds hmem)
    have hmd_v : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, Euc3) ∞ (Function.uncurry v)
        (q₀.1, proj3To2CLM q₀.2.1) :=
      contMDiffAt_prod_modelWithCornersSelf_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hcd)
    have harg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) ∞
        (fun q : ℝ × openCylinder U ↦ (q.1, proj3To2CLM q.2.1)) :=
      contMDiff_fst.prodMk
        (proj3To2CLM.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))
    exact (hmd_v.comp q₀ harg.contMDiffAt).congr_of_eventuallyEq .rfl
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contMDiff.comp hv_md

private def cylindricalCoeffMap (U : Opens Euc2) (v : ℝ → Euc2 → Euc3)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ (U : Set Euc2))) (i : Fin 3) :
    C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3), ℝ × openCylinder U; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun q ↦ v q.1 (proj3To2CLM q.2.1) i, contMDiff_cylindricalCoeff U v hv i⟩

private def cylindricalDualTotalForm (U : Opens Euc2) (v : ℝ → Euc2 → Euc3)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ (U : Set Euc2))) :
    TauCeti.SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (ℝ × openCylinder U) ℝ 1 :=
  let e : Fin 3 → TauCeti.SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (ℝ × openCylinder U) ℝ 1 :=
    fun i ↦ TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
      (EuclideanSpace.metricDualOneFormOn (openCylinder U)
        (fun _ ↦ EuclideanSpace.basisFun (Fin 3) ℝ i) contDiffOn_const)
  TauCeti.SmoothForm.funSMulₗ (cylindricalCoeffMap U v hv 0) (e 0) +
    TauCeti.SmoothForm.funSMulₗ (cylindricalCoeffMap U v hv 1) (e 1) +
    TauCeti.SmoothForm.funSMulₗ (cylindricalCoeffMap U v hv 2) (e 2)

private lemma mpullback_prodMk_cylindricalDualTotalForm (U : Opens Euc2) (v : ℝ → Euc2 → Euc3)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ (U : Set Euc2)))
    (t : ℝ) (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder U)) :
    TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (cylindricalDualTotalForm U v hv) =
      EuclideanSpace.metricDualOneFormOn (openCylinder U)
        (EuclideanSpace.cylindricalLift (v t)) hlift := by
  apply Subtype.ext; funext x; ext w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hvec : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, Euc3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (Prod.mk t) x (![w 0] i)) =
      ![mfderiv 𝓘(ℝ, Euc3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (Prod.mk t) x (w 0)] := by
    ext i; fin_cases i; rfl
  have hsnd_mk : Prod.snd ∘ (Prod.mk t : openCylinder U → ℝ × openCylinder U) = id := rfl
  have hmk : ContMDiff 𝓘(ℝ, Euc3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) ∞
      (Prod.mk t : openCylinder U → ℝ × openCylinder U) := contMDiff_const.prodMk contMDiff_id
  have hmf_snd : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) Prod.snd (t, x)
      (mfderiv 𝓘(ℝ, Euc3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (Prod.mk t) x (w 0)) = w 0 := by
    have hc := mfderiv_comp x
      ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp))
      (hmk.mdifferentiableAt (by simp))
    have h1 := DFunLike.congr_fun hc.symm (w 0)
    rwa [hsnd_mk, mfderiv_id] at h1
  have hc_val : ∀ i q, (cylindricalCoeffMap U v hv i) q = v q.1 (proj3To2CLM q.2.1) i :=
    fun _ _ ↦ rfl
  dsimp only [cylindricalDualTotalForm]
  simp only [TauCeti.SmoothForm.add_toRoughForm, TauCeti.SmoothForm.coe_funSMulₗ, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hc_val, hvec, TauCeti.SmoothForm.mpullback_apply]
  have hvec2 : (fun i : Fin 1 ↦ mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) Prod.snd (t, x)
      ((![mfderiv 𝓘(ℝ, Euc3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (Prod.mk t) x (w 0)]) i)) = ![w 0] := by
    ext i; fin_cases i; exact hmf_snd
  rw [hvec2, EuclideanSpace.metricDualOneFormOn_apply, EuclideanSpace.metricDualOneFormOn_apply,
    EuclideanSpace.metricDualOneFormOn_apply, EuclideanSpace.metricDualOneFormOn_apply,
    EuclideanSpace.cylindricalLift_apply]
  exact inner_basis3_linear (v t !₂[x.1 0, x.1 1]) (w 0)

private lemma mpullback_cylindricalTranslate_metricDualOneFormOn
    (U : Opens Euc2) (v : Euc2 → Euc3)
    (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder U)) (c : ℝ) :
    TauCeti.SmoothForm.mpullback (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff U) c)
      (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff U) c).contMDiff
      (EuclideanSpace.metricDualOneFormOn (openCylinder U)
        (EuclideanSpace.cylindricalLift v) hlift) =
      EuclideanSpace.metricDualOneFormOn (openCylinder U)
        (EuclideanSpace.cylindricalLift v) hlift := by
  let Tc := EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff U) c
  apply Subtype.ext; funext x; ext w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Tc x (![w 0] i)) =
      ![mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Tc x (w 0)] := by ext i; fin_cases i; rfl
  rw [hvec, EuclideanSpace.metricDualOneFormOn_apply, EuclideanSpace.metricDualOneFormOn_apply]
  have hproj : toLp 2 ![(Tc x : Euc3) 0, (Tc x : Euc3) 1] = toLp 2 ![x.1 0, x.1 1] := by
    ext i; fin_cases i <;> simp [Tc]
  have hmf : (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Tc x (w 0) : Euc3) = (w 0 : Euc3) := by
    let A : Euc3 → Euc3 := fun y ↦ y + c • EuclideanSpace.basisFun (Fin 3) ℝ 2
    have hEq : (Subtype.val : openCylinder U → Euc3) ∘ Tc = A ∘ Subtype.val :=
      funext fun y ↦ by simp [Tc, A]
    have h1 := congrArg (fun g ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) g x (w 0)) hEq
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply] at h1
    have hA : HasFDerivAt A (ContinuousLinearMap.id ℝ Euc3) x.1 :=
      ((hasFDerivAt_id x.1).add (hasFDerivAt_const _ x.1)).congr_fderiv (by ext; simp)
    exact h1.trans (DFunLike.congr_fun hA.hasMFDerivAt.mfderiv (w 0))
  rw [EuclideanSpace.cylindricalLift_apply, EuclideanSpace.cylindricalLift_apply, hproj, hmf]

/-- **Open chiral domain cylindrical Gray stability** (`main.tex:213-216`): on any open cylinder
`openCylinder U` over `U : Opens ℝ²` where `v_t` has nowhere-vanishing Bloch helicity and is
stationary outside a compact subset `K ⊆ U`, Gray's flow yields jointly smooth isotopies
`φ : ℝ → openCylinder U ≃ₘ openCylinder U` and `ψ : ℝ → U ≃ₘ U`, vertical shift `h : ℝ → U → ℝ`,
and positive factor `lam : ℝ → U → ℝ` fixed outside `K` satisfying $\varphi_t^* \alpha_t =
\lambda_t(\pi x) \alpha_0$. -/
theorem exists_openChiralDomain_gray_isotopy
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hv_smooth : ContDiffOn ℝ ∞ (Function.uncurry v)
      (Set.univ ×ˢ (U : Set (EuclideanSpace ℝ (Fin 2)))))
    (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder U))
    (hhel : ∀ t : ℝ, ∀ p ∈ U, EuclideanSpace.blochHelicity (v t) p ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (hstat : ∀ (t : ℝ), ∀ p ∈ U, p ∉ K → v t p = v 0 p) :
    ∃ (φ : ℝ → openCylinder U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ openCylinder U)
      (ψ : ℝ → U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ U)
      (h lam : ℝ → U → ℝ),
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × openCylinder U ↦ φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × U ↦ ψ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × U ↦ h q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × U ↦ lam q.1 q.2)) ∧
      (φ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (openCylinder U) ∞ ∧
        ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U ∞ ∧
        ∀ p : U, h 0 p = 0 ∧ lam 0 p = 1) ∧
      (∀ (t : ℝ) (x : openCylinder U),
        (φ t x).1 = toLp 2
          ![(ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff U) x)).1 0,
            (ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff U) x)).1 1,
            x.1 2 + h t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff U) x)]) ∧
      ((∀ (t : ℝ) (x : openCylinder U), toLp 2 ![x.1 0, x.1 1] ∉ K → φ t x = x) ∧
        ∀ (t : ℝ) (p : U), p.1 ∉ K → ψ t p = p ∧ h t p = 0 ∧ lam t p = 1) ∧
      (∀ (t : ℝ) (p : U), 0 < lam t p) ∧
      ∀ (t : ℝ) (x : openCylinder U),
        (TauCeti.SmoothForm.mpullback (φ t) (φ t).contMDiff
          (EuclideanSpace.metricDualOneFormOn (openCylinder U)
            (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
          lam t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff U) x) •
            (EuclideanSpace.metricDualOneFormOn (openCylinder U)
              (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x := by
  let α_tot := cylindricalDualTotalForm U v hv_smooth
  have hslice : ∀ t : ℝ,
      TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α_tot =
        EuclideanSpace.metricDualOneFormOn (openCylinder U)
          (EuclideanSpace.cylindricalLift (v t)) (hlift t) :=
    fun t ↦ mpullback_prodMk_cylindricalDualTotalForm U v hv_smooth t (hlift t)
  have hc : ∀ t : ℝ, (TauCeti.SmoothForm.mpullback (Prod.mk t)
      (contMDiff_const.prodMk contMDiff_id) α_tot).IsContactForm := fun t ↦ by
    rw [hslice t]
    exact (EuclideanSpace.isContactForm_metricDualOneFormOn_cylindricalLift_iff
      U (openCylinder U) (mem_openCylinder_iff U) (v t) (hlift t)).mpr (hhel t)
  have hinv : ∀ (t c : ℝ),
      TauCeti.SmoothForm.mpullback (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff U) c)
        (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff U) c).contMDiff
        (TauCeti.SmoothForm.mpullback (Prod.mk t)
          (contMDiff_const.prodMk contMDiff_id) α_tot) =
      TauCeti.SmoothForm.mpullback (Prod.mk t)
        (contMDiff_const.prodMk contMDiff_id) α_tot := fun t c ↦ by
    rw [hslice t]; exact mpullback_cylindricalTranslate_metricDualOneFormOn U (v t) (hlift t) c
  have hform_eq : ∀ (u : ℝ) (x : openCylinder U), toLp 2 ![x.1 0, x.1 1] ∉ K →
      (TauCeti.SmoothForm.mpullback (Prod.mk u)
        (contMDiff_const.prodMk contMDiff_id) α_tot).1 x =
      (TauCeti.SmoothForm.mpullback (Prod.mk 0)
        (contMDiff_const.prodMk contMDiff_id) α_tot).1 x := fun u x hxK ↦ by
    rw [hslice u, hslice 0]; ext w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw, EuclideanSpace.metricDualOneFormOn_apply, EuclideanSpace.metricDualOneFormOn_apply,
      EuclideanSpace.cylindricalLift_apply, EuclideanSpace.cylindricalLift_apply,
      hstat u _ ((mem_openCylinder_iff U x.1).mp x.2) hxK]
  have hker : ∀ (u : ℝ) (x : openCylinder U), toLp 2 ![x.1 0, x.1 1] ∉ K →
      (TauCeti.SmoothForm.mpullback (Prod.mk u)
        (contMDiff_const.prodMk contMDiff_id) α_tot).kerDistribution x =
      (TauCeti.SmoothForm.mpullback (Prod.mk 0)
        (contMDiff_const.prodMk contMDiff_id) α_tot).kerDistribution x := fun u x hxK ↦ by
    ext w
    rw [TauCeti.SmoothForm.mem_kerDistribution, TauCeti.SmoothForm.mem_kerDistribution,
      hform_eq u x hxK]
  obtain ⟨φ, ψ, h, lam, hreg, h0, ⟨hcoord, _⟩, ⟨hφ_out, hψh_out⟩, ⟨hlam_pos, hpull, hlam1⟩⟩ :=
    TauCeti.SmoothForm.exists_cylindrical_gray_isotopy (mem_openCylinder_iff U)
      hc hinv hK_comp hKU hker
  refine ⟨φ, ψ, h, lam, hreg, h0, hcoord, ⟨hφ_out, fun t p hpK ↦ ?_⟩, hlam_pos, fun t x ↦ ?_⟩
  · obtain ⟨hψp, hhp⟩ := hψh_out t p hpK
    have hp_eq : toLp 2 ![(toLp 2 ![p.1 0, p.1 1, 0] : Euc3) 0,
        (toLp 2 ![p.1 0, p.1 1, 0] : Euc3) 1] = p.1 := by ext i; fin_cases i <;> simp
    let x0 : openCylinder U := ⟨toLp 2 ![p.1 0, p.1 1, 0],
      (mem_openCylinder_iff U _).mpr (hp_eq.symm ▸ p.2)⟩
    have hx0_proj : EuclideanSpace.cylindricalProj (mem_openCylinder_iff U) x0 = p :=
      Subtype.ext ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff U) x0).trans
        hp_eq)
    have hx0_notK : toLp 2 ![x0.1 0, x0.1 1] ∉ K := hp_eq.symm ▸ hpK
    have hl := hlam1 t x0 hx0_notK (fun u ↦ hform_eq u x0 hx0_notK)
    rw [hx0_proj] at hl
    exact ⟨hψp, hhp, hl⟩
  · have hp := hpull t x; rwa [hslice t, hslice 0] at hp

/-- Smooth extension of a `C^∞` map `g : ℝ × U → F` agreeing with `d : ℝ × W → F` outside a
closed subset `C ⊆ U` to all of `ℝ × W`. -/
theorem contMDiff_extendFromOpenProd
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Opens E} (hUW : U ≤ W) {C : Set E} (hC_closed : IsClosed C) (hCU : C ⊆ U)
    {g : ℝ × U → F} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ g)
    {d : ℝ × W → F} (hd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ d)
    (hmatch : ∀ (t : ℝ) (y : U), y.1 ∉ C → g (t, y) = d (t, Opens.inclusion hUW y)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun q : ℝ × W ↦
        @dite F (q.2.1 ∈ U) (Classical.propDecidable _)
          (fun hx ↦ g (q.1, ⟨q.2.1, hx⟩)) (fun _ ↦ d q)) := by
  classical
  let extFun : ℝ × W → F := fun q ↦ if hx : q.2.1 ∈ U then g (q.1, ⟨q.2.1, hx⟩) else d q
  change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ extFun
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀.1 ∈ U
  · let UW : Opens (ℝ × E) := ⟨Set.univ ×ˢ (U : Set E), isOpen_univ.prod U.isOpen⟩
    let j : UW → ℝ × U := fun z ↦ (z.1.1, ⟨z.1.2, z.2.2⟩)
    have hj_snd : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd ∘ j) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff U (Prod.snd ∘ j)).mp
        ((ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff.comp contMDiff_subtype_val)
    have hj : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ j :=
      ((ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.comp contMDiff_subtype_val).prodMk hj_snd
    let g_ext : ℝ × E → F := Subtype.val.extend (g ∘ j) (fun _ ↦ 0)
    have hmd_ext : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) ∞ g_ext (t₀, x₀.1) :=
      ((hg.comp hj).contMDiffAt (x := (⟨(t₀, x₀.1), ⟨trivial, hx₀⟩⟩ : UW))).extend_subtypeVal _
    have hmd_prod : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ g_ext (t₀, x₀.1) :=
      contMDiffAt_prod_modelWithCornersSelf_iff.mpr hmd_ext
    let incl : ℝ × W → ℝ × E := fun q ↦ (q.1, q.2.1)
    have hincl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ incl :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    refine (hmd_prod.comp (t₀, x₀) hincl.contMDiffAt).congr_of_eventuallyEq ?_
    have hopen : IsOpen (Set.univ ×ˢ {x : W | x.1 ∈ (U : Set E)}) :=
      (isOpen_univ (X := ℝ)).prod (U.isOpen.preimage continuous_subtype_val)
    filter_upwards [hopen.mem_nhds ⟨trivial, hx₀⟩] with ⟨t, x⟩ ⟨_, hxU⟩
    change (if hx : x.1 ∈ U then g (t, ⟨x.1, hx⟩) else d (t, x)) = g_ext (t, x.1)
    have hxU' : x.1 ∈ U := hxU
    rw [dite_eq_left hxU']
    exact (Subtype.val_injective.extend_apply (g ∘ j) (fun _ ↦ 0)
      (⟨(t, x.1), ⟨trivial, hxU'⟩⟩ : UW)).symm
  · have hx₀_notC : x₀.1 ∉ C := fun hxC ↦ hx₀ (hCU hxC)
    refine hd.contMDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen (Set.univ ×ˢ {x : W | x.1 ∉ C}) :=
      (isOpen_univ (X := ℝ)).prod (hC_closed.isOpen_compl.preimage continuous_subtype_val)
    filter_upwards [hopen.mem_nhds ⟨trivial, hx₀_notC⟩] with ⟨t, x⟩ ⟨_, hxC⟩
    change (if hx : x.1 ∈ U then g (t, ⟨x.1, hx⟩) else d (t, x)) = d (t, x)
    by_cases hxU : x.1 ∈ U
    · rw [dite_eq_left hxU]; exact hmatch t ⟨x.1, hxU⟩ hxC
    · rw [dite_eq_right hxU]

private def extendOpenDiffeomorphFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : Opens E} (hUW : U ≤ W) {C : Set E} (hC_closed : IsClosed C) (hCU : C ⊆ U)
    (g : ℝ → U ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U)
    (hg_out : ∀ (t : ℝ) (y : U), y.1 ∉ C → g t y = y) (t : ℝ) :
    W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W := by
  classical
  have hginv_out : ∀ y : U, y.1 ∉ C → (g t).symm y = y :=
    fun y hy ↦ ((g t).symm_apply_eq).mpr (hg_out t y hy).symm
  let toF : W → W := fun x ↦ if hx : x.1 ∈ U then Opens.inclusion hUW (g t ⟨x.1, hx⟩) else x
  let invF : W → W :=
    fun x ↦ if hx : x.1 ∈ U then Opens.inclusion hUW ((g t).symm ⟨x.1, hx⟩) else x
  have hto_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ toF := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff W toF).mp ?_
    have h2 := contMDiff_extendFromOpenProd hUW hC_closed hCU
      (contMDiff_subtype_val.comp ((g t).contMDiff.comp contMDiff_snd))
      (contMDiff_subtype_val.comp contMDiff_snd)
      (fun _ y hy ↦ congrArg Subtype.val (hg_out t y hy))
    refine (h2.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).congr fun x ↦ ?_
    change (toF x).1 = _; dsimp only [toF, Function.comp_apply, id_eq]; split_ifs <;> rfl
  have hinv_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ invF := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff W invF).mp ?_
    have h2 := contMDiff_extendFromOpenProd hUW hC_closed hCU
      (contMDiff_subtype_val.comp ((g t).symm.contMDiff.comp contMDiff_snd))
      (contMDiff_subtype_val.comp contMDiff_snd)
      (fun _ y hy ↦ congrArg Subtype.val (hginv_out y hy))
    refine (h2.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).congr fun x ↦ ?_
    change (invF x).1 = _; dsimp only [invF, Function.comp_apply, id_eq]; split_ifs <;> rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        dsimp only [toF, invF]
        by_cases hx : x.1 ∈ U
        · have hy : (Opens.inclusion hUW (g t ⟨x.1, hx⟩)).1 ∈ U := (g t ⟨x.1, hx⟩).2
          rw [dite_eq_left hx, dite_eq_left hy]
          have hsub : (⟨(Opens.inclusion hUW (g t ⟨x.1, hx⟩)).1, hy⟩ : U) = g t ⟨x.1, hx⟩ :=
            Subtype.ext rfl
          rw [hsub, (g t).symm_apply_apply]
          exact Subtype.ext rfl
        · rw [dite_eq_right hx, dite_eq_right hx]
      right_inv := fun x ↦ by
        dsimp only [toF, invF]
        by_cases hx : x.1 ∈ U
        · have hy : (Opens.inclusion hUW ((g t).symm ⟨x.1, hx⟩)).1 ∈ U := ((g t).symm ⟨x.1, hx⟩).2
          rw [dite_eq_left hx, dite_eq_left hy]
          have hsub : (⟨(Opens.inclusion hUW ((g t).symm ⟨x.1, hx⟩)).1, hy⟩ : U) =
              (g t).symm ⟨x.1, hx⟩ := Subtype.ext rfl
          rw [hsub, (g t).apply_symm_apply]
          exact Subtype.ext rfl
        · rw [dite_eq_right hx, dite_eq_right hx]
      contMDiff_toFun := hto_sm
      contMDiff_invFun := hinv_sm }

private lemma extendOpenDiffeomorphFamily_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U W : Opens E} (hUW : U ≤ W) {C : Set E} (hC_closed : IsClosed C)
    (hCU : C ⊆ U) (g : ℝ → U ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U)
    (hg_out : ∀ (t : ℝ) (y : U), y.1 ∉ C → g t y = y) (t : ℝ) (x : W) :
    extendOpenDiffeomorphFamily hUW hC_closed hCU g hg_out t x =
      @dite W (x.1 ∈ U) (Classical.propDecidable _)
        (fun hx ↦ Opens.inclusion hUW (g t ⟨x.1, hx⟩)) (fun _ ↦ x) := rfl

private lemma smoothForm_mpullback_inclusion_apply
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {U W : Opens M} (h : U ≤ W) (γ : TauCeti.SmoothForm I W F k) (y : U) :
    (TauCeti.SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) γ).1 y =
      γ.1 (Opens.inclusion h y) := by
  rw [TauCeti.SmoothForm.coe_mpullback]
  exact TauCeti.mpullback_inclusion_apply h γ.1 y

private lemma roughForm_congr_pt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (η : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ 1) {a b : U} (h : a = b) :
    η a = η b := by
  subst h; rfl

private lemma roughForm_congr_pt_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (η : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ 1) {a b : U} (h : a = b)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E) a) (v' : Fin 1 → TangentSpace 𝓘(ℝ, E) b)
    (hv : ∀ i, v i = v' i) :
    η a v = η b v' := by
  subst h
  exact congrArg (η a) (funext hv)

private lemma isContactForm_pullback_planarLift_inclusion
    {M S₀ : Opens Euc2} (hSub3 : openCylinder S₀ ≤ openCylinder M)
    {S : Opens Euc2} {σ : ℝ}
    (f : M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M)
    (hfS : ∀ p : M, (f p).1 ∈ S ↔ p.1 ∈ S₀)
    {v : Euc2 → Euc3} (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder M))
    (hiso : IsIsolatedChiralSkyrmionPole M S σ v) :
    (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph f ∘ Opens.inclusion hSub3)
      ((planarLiftDiffeomorph f).contMDiff.comp (contMDiff_inclusion hSub3))
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift v) hlift)).IsContactForm := by
  let ι3 : openCylinder S₀ → openCylinder M := Opens.inclusion hSub3
  have hι3 : ContMDiff 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) ∞ ι3 := contMDiff_inclusion hSub3
  have hdim : Module.finrank ℝ Euc3 = 2 * 1 + 1 := by rw [finrank_euclideanSpace_fin]
  have hpow_one : ∀ γ : TauCeti.SmoothForm 𝓘(ℝ, Euc3) (openCylinder S₀) ℝ 2,
      γ.wedgePow 1 = γ := fun γ ↦ by
    apply Subtype.ext; funext y; ext u
    rw [TauCeti.SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_succ,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
      one_mul]; rfl
  let F := planarLiftDiffeomorph f
  let α := EuclideanSpace.metricDualOneFormOn (openCylinder M)
    (EuclideanSpace.cylindricalLift v) hlift
  rw [TauCeti.SmoothForm.isContactForm_iff_wedge_wedgePow_apply_ne_zero hdim]
  intro y hzero
  rw [hpow_one, TauCeti.SmoothForm.mextDerivₗ_mpullback,
    ← TauCeti.SmoothForm.mpullback_wedge] at hzero
  let z : openCylinder M := F (ι3 y)
  let ez := EuclideanSpace.standardTangentFrameOn (openCylinder M) z
  choose vw hvw_eq using fun i ↦
    (F.isInvertible_mfderiv (by simp) (x := ι3 y)).surjective (ez i)
  let u : Fin 3 → TangentSpace 𝓘(ℝ, Euc3) y := fun i ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) y).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) (ι3 y) (vw i))
  have hι3_u : ∀ i, mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) ι3 y (u i) = vw i := fun i ↦ by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) (ι3 y)).injective
    have h1 := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply (I := 𝓘(ℝ, Euc3))
      (I' := 𝓘(ℝ, Euc3)) (f := ι3) (A := id) rfl (u i)
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at h1
    change TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) (ι3 y)
        (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) ι3 y (u i)) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) (ι3 y) (vw i)
    rw [h1]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) y).apply_symm_apply _
  have hvec : (fun i : Fin 3 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (F ∘ ι3) y (u i)) = ez := by
    ext i; rw [mfderiv_comp y (F.contMDiff.mdifferentiableAt (by simp))
      (hι3.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hι3_u i, hvw_eq i]
  have hev := DFunLike.congr_fun hzero u
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hvec] at hev
  change (TauCeti.SmoothForm.wedge α (TauCeti.mextDerivₗ 𝓘(ℝ, Euc3) 1 α)).1 z ez = 0 at hev
  rw [EuclideanSpace.wedge_mextDeriv_metricDualOneFormOn_standardTangentFrameOn,
    EuclideanSpace.inner_cylindricalLift_curl] at hev
  have hz_proj : toLp 2 ![z.1 0, z.1 1] =
      (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (ι3 y))).1 := by
    change toLp 2 ![(planarLiftDiffeomorph f (ι3 y) : Euc3) 0,
      (planarLiftDiffeomorph f (ι3 y) : Euc3) 1] = _
    rw [planarLiftDiffeomorph_coe_apply]; ext i; fin_cases i <;> rfl
  have hy_proj : (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (ι3 y)).1 ∈ S₀ := by
    rw [EuclideanSpace.cylindricalProj_coe_apply]
    exact (mem_openCylinder_iff S₀ y.1).mp y.2
  exact ((isIsolatedChiralSkyrmionPole_iff _ _ _ _).mp hiso).2.2.2.2.2.1 _
    (hz_proj ▸ (hfS _).mpr hy_proj) hev

private lemma mpullback_cylindricalTranslate_planarLift_inclusion
    {M S₀ : Opens Euc2} (hSub3 : openCylinder S₀ ≤ openCylinder M)
    (f : M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M)
    {v : Euc2 → Euc3} (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder M))
    (c : ℝ) :
    TauCeti.SmoothForm.mpullback
      (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff S₀) c)
      (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff S₀) c).contMDiff
      (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph f ∘ Opens.inclusion hSub3)
        ((planarLiftDiffeomorph f).contMDiff.comp (contMDiff_inclusion hSub3))
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift v) hlift)) =
      TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph f ∘ Opens.inclusion hSub3)
        ((planarLiftDiffeomorph f).contMDiff.comp (contMDiff_inclusion hSub3))
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift v) hlift) := by
  let ι3 : openCylinder S₀ → openCylinder M := Opens.inclusion hSub3
  let F := planarLiftDiffeomorph f
  let Tc0 := EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff S₀) c
  let TcM := EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff M) c
  have hcomm : (F ∘ ι3) ∘ Tc0 = TcM ∘ (F ∘ ι3) := by
    funext y; apply Subtype.ext
    change (planarLiftDiffeomorph f (ι3 (Tc0 y)) : Euc3) =
      (TcM (planarLiftDiffeomorph f (ι3 y)) : Euc3)
    have hπ : EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (ι3 (Tc0 y)) =
        EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (ι3 y) := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [Tc0, ι3]
    rw [planarLiftDiffeomorph_coe_apply, hπ, EuclideanSpace.cylindricalTranslate_coe_apply,
      EuclideanSpace.cylindricalTranslate_coe_apply, planarLiftDiffeomorph_coe_apply]
    ext i; fin_cases i <;> simp [ι3, EuclideanSpace.basisFun_apply]
  rw [TauCeti.SmoothForm.mpullback_mpullback]
  have h1 := smoothForm_mpullback_congr hcomm
    ((F.contMDiff.comp (contMDiff_inclusion hSub3)).comp Tc0.contMDiff)
    (TcM.contMDiff.comp (F.contMDiff.comp (contMDiff_inclusion hSub3)))
    (EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift v) hlift)
  rw [h1, ← TauCeti.SmoothForm.mpullback_mpullback (F ∘ ι3) TcM
    (F.contMDiff.comp (contMDiff_inclusion hSub3)) TcM.contMDiff]
  exact congrArg (TauCeti.SmoothForm.mpullback (F ∘ ι3) _)
    (mpullback_cylindricalTranslate_metricDualOneFormOn M v hlift c)

private lemma extendOpenDiffeomorphFamily_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : Opens E} (hUW : U ≤ W) {C : Set E} (hC_closed : IsClosed C) (hCU : C ⊆ U)
    (g : ℝ → U ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U)
    (hg_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × U ↦ g q.1 q.2))
    (hg_out : ∀ (t : ℝ) (y : U), y.1 ∉ C → g t y = y) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × W ↦ extendOpenDiffeomorphFamily hUW hC_closed hCU g hg_out q.1 q.2) := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff W _).mp ?_
  refine (contMDiff_extendFromOpenProd hUW hC_closed hCU
    (contMDiff_subtype_val.comp hg_sm) (contMDiff_subtype_val.comp contMDiff_snd)
    (fun t y hy ↦ congrArg Subtype.val (hg_out t y hy))).congr fun ⟨t, x⟩ ↦ ?_
  change (extendOpenDiffeomorphFamily hUW hC_closed hCU g hg_out t x).1 = _
  rw [extendOpenDiffeomorphFamily_apply]; split_ifs <;> rfl

private lemma cylindricalGray_pullback_mem_S₀
    {M S₀ : Opens Euc2} (hSub3 : openCylinder S₀ ≤ openCylinder M)
    {C₃ : Set Euc3} (hC₃_closed : IsClosed C₃) (hC₃_sub : C₃ ⊆ openCylinder S₀)
    {f : ℝ → M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M}
    (hf0 : f 0 = Diffeomorph.refl 𝓘(ℝ, Euc2) M ∞)
    {v : ℝ → Euc2 → Euc3}
    (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M))
    (β_tot : TauCeti.SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (ℝ × openCylinder S₀) ℝ 1)
    (hslice_β : ∀ t : ℝ,
      TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β_tot =
        TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph (f t) ∘ Opens.inclusion hSub3)
          ((planarLiftDiffeomorph (f t)).contMDiff.comp (contMDiff_inclusion hSub3))
          (EuclideanSpace.metricDualOneFormOn (openCylinder M)
            (EuclideanSpace.cylindricalLift (v t)) (hlift t)))
    {G₀ : ℝ → openCylinder S₀ ≃ₘ⟮𝓘(ℝ, Euc3), 𝓘(ℝ, Euc3)⟯ openCylinder S₀}
    {μ₀ : ℝ → S₀ → ℝ}
    (hG₀_out : ∀ (t : ℝ) (y : openCylinder S₀), y.1 ∉ C₃ → G₀ t y = y)
    (hpull_G₀ : ∀ (t : ℝ) (x : openCylinder S₀),
      (TauCeti.SmoothForm.mpullback (G₀ t) (G₀ t).contMDiff
        (TauCeti.SmoothForm.mpullback (Prod.mk t)
          (contMDiff_const.prodMk contMDiff_id) β_tot)).1 x =
        μ₀ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) x) •
          (TauCeti.SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
            β_tot).1 x)
    (t : ℝ) {x : openCylinder M} (hx : x.1 ∈ openCylinder S₀) :
    (TauCeti.SmoothForm.mpullback
        ((extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t).trans
          (planarLiftDiffeomorph (f t)))
        ((extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t).trans
          (planarLiftDiffeomorph (f t))).contMDiff
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
      μ₀ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) ⟨x.1, hx⟩) •
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x := by
  let Gt := extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t
  let Ft := planarLiftDiffeomorph (f t)
  let αt := EuclideanSpace.metricDualOneFormOn (openCylinder M)
    (EuclideanSpace.cylindricalLift (v t)) (hlift t)
  rw [TauCeti.SmoothForm.mpullback_trans Gt Ft αt]
  let y : openCylinder S₀ := ⟨x.1, hx⟩
  have hx_eq : Opens.inclusion hSub3 y = x := Subtype.ext rfl
  have hG_ι : (Gt : openCylinder M → openCylinder M) ∘ Opens.inclusion hSub3 =
      Opens.inclusion hSub3 ∘ G₀ t := funext fun z ↦ by
    apply Subtype.ext; change (Gt (Opens.inclusion hSub3 z)).1 = (G₀ t z).1
    dsimp only [Gt]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_left z.2]
  have hform :
      TauCeti.SmoothForm.mpullback (Opens.inclusion hSub3) (contMDiff_inclusion hSub3)
        (TauCeti.SmoothForm.mpullback Gt Gt.contMDiff
          (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt)) =
      TauCeti.SmoothForm.mpullback (G₀ t) (G₀ t).contMDiff
        (TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          β_tot) := by
    rw [TauCeti.SmoothForm.mpullback_mpullback]
    rw [smoothForm_mpullback_congr hG_ι
      (Gt.contMDiff.comp (contMDiff_inclusion hSub3))
      ((contMDiff_inclusion hSub3).comp (G₀ t).contMDiff)]
    rw [← TauCeti.SmoothForm.mpullback_mpullback (G₀ t) (Opens.inclusion hSub3)
      (G₀ t).contMDiff (contMDiff_inclusion hSub3)]
    rw [TauCeti.SmoothForm.mpullback_mpullback (Opens.inclusion hSub3) Ft
      (contMDiff_inclusion hSub3) Ft.contMDiff αt]
    dsimp only [Ft, αt]
    rw [← hslice_β t]
  have hF0 : planarLiftDiffeomorph (f 0) = Diffeomorph.refl 𝓘(ℝ, Euc3) (openCylinder M) ∞ := by
    rw [hf0, planarLiftDiffeomorph_refl]
  have h0_eq := smoothForm_mpullback_congr
    (funext fun z ↦ by simp [hF0])
    ((planarLiftDiffeomorph (f 0)).contMDiff.comp (contMDiff_inclusion hSub3))
    (contMDiff_inclusion hSub3)
    (EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift (v 0)) (hlift 0))
  ext w
  let w' : Fin 1 → TangentSpace 𝓘(ℝ, Euc3) y := w
  have hlhs_w :
      (TauCeti.SmoothForm.mpullback Gt Gt.contMDiff
        (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt)).1 x w =
      (TauCeti.SmoothForm.mpullback (G₀ t) (G₀ t).contMDiff
        (TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          β_tot)).1 y w' := by
    have h1 := roughForm_congr_pt_eval
      (TauCeti.SmoothForm.mpullback Gt Gt.contMDiff
        (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt)).1
      hx_eq w' w (fun _ ↦ rfl)
    have h2 := DFunLike.congr_fun (smoothForm_mpullback_inclusion_apply hSub3
      (TauCeti.SmoothForm.mpullback Gt Gt.contMDiff
        (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt)) y) w'
    have h3 := DFunLike.congr_fun (congrArg (fun γ ↦ γ.1 y) hform) w'
    exact h1.symm.trans (h2.symm.trans h3)
  have hrhs_w :
      (TauCeti.SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
        β_tot).1 y w' =
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x w := by
    have h1 := DFunLike.congr_fun (congrArg (fun γ ↦ γ.1 y) ((hslice_β 0).trans h0_eq)) w'
    have h2 := DFunLike.congr_fun (smoothForm_mpullback_inclusion_apply hSub3
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)) y) w'
    have h3 := roughForm_congr_pt_eval
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1
      hx_eq w' w (fun _ ↦ rfl)
    exact h1.trans (h2.trans h3)
  calc
    (TauCeti.SmoothForm.mpullback Gt Gt.contMDiff
        (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt)).1 x w
      = (TauCeti.SmoothForm.mpullback (G₀ t) (G₀ t).contMDiff
          (TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            β_tot)).1 y w' := hlhs_w
    _ = (μ₀ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) y) •
          (TauCeti.SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
            β_tot).1 y) w' := DFunLike.congr_fun (hpull_G₀ t y) w'
    _ = (μ₀ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) ⟨x.1, hx⟩) •
          (EuclideanSpace.metricDualOneFormOn (openCylinder M)
            (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x) w := by
          rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul, smul_eq_mul, hrhs_w]

private lemma cylindricalGray_pullback_notMem_S₀
    {M S₀ : Opens Euc2} (hSub3 : openCylinder S₀ ≤ openCylinder M)
    {C₃ : Set Euc3} (hC₃_closed : IsClosed C₃) (hC₃_sub : C₃ ⊆ openCylinder S₀)
    {S : ℝ → Opens Euc2} {σ : ℝ}
    {f : ℝ → M ≃ₘ⟮𝓘(ℝ, Euc2), 𝓘(ℝ, Euc2)⟯ M}
    (hf0 : f 0 = Diffeomorph.refl 𝓘(ℝ, Euc2) M ∞)
    (hfS : ∀ (t : ℝ) (p : M), (f t p).1 ∈ S t ↔ p.1 ∈ S₀)
    {v : ℝ → Euc2 → Euc3}
    (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M))
    (hiso : ∀ t : ℝ, IsIsolatedChiralSkyrmionPole M (S t) σ (v t))
    {G₀ : ℝ → openCylinder S₀ ≃ₘ⟮𝓘(ℝ, Euc3), 𝓘(ℝ, Euc3)⟯ openCylinder S₀}
    (hG₀_out : ∀ (t : ℝ) (y : openCylinder S₀), y.1 ∉ C₃ → G₀ t y = y)
    (t : ℝ) {x : openCylinder M} (hx : x.1 ∉ openCylinder S₀) :
    (TauCeti.SmoothForm.mpullback
        ((extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t).trans
          (planarLiftDiffeomorph (f t)))
        ((extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t).trans
          (planarLiftDiffeomorph (f t))).contMDiff
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x := by
  let Gt := extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out t
  let Ft := planarLiftDiffeomorph (f t)
  let αt := EuclideanSpace.metricDualOneFormOn (openCylinder M)
    (EuclideanSpace.cylindricalLift (v t)) (hlift t)
  let α0 := EuclideanSpace.metricDualOneFormOn (openCylinder M)
    (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)
  rw [TauCeti.SmoothForm.mpullback_trans Gt Ft αt]
  have hp_notS₀ : (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x).1 ∉ S₀ := by
    rw [EuclideanSpace.cylindricalProj_coe_apply]
    exact mt (mem_openCylinder_iff S₀ x.1).mpr hx
  have hx_notC : x.1 ∉ C₃ := fun hC ↦ hx (hC₃_sub hC)
  have hev_G : (Gt : openCylinder M → openCylinder M) =ᶠ[𝓝 x] id := by
    have hopen : IsOpen {z : openCylinder M | z.1 ∉ C₃} :=
      hC₃_closed.isOpen_compl.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hx_notC] with z hz
    dsimp only [Gt]; rw [extendOpenDiffeomorphFamily_apply]; split_ifs with hzS
    · rw [hG₀_out t ⟨z.1, hzS⟩ hz]; exact Subtype.ext rfl
    · rfl
  have hmf_G : mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Gt x = ContinuousLinearMap.id ℝ _ :=
    ((hasMFDerivAt_id x).congr_of_eventuallyEq_abuse hev_G).mfderiv
  have hGx : Gt x = x := by
    dsimp only [Gt]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_right hx]
  ext w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hγx : (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt).1 (Gt x)
      (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Gt x (![w 0] i)) =
      (TauCeti.SmoothForm.mpullback Ft Ft.contMDiff αt).1 x ![w 0] :=
    roughForm_congr_pt_eval _ hGx _ _ fun i ↦ by rw [hmf_G]; rfl
  rw [hγx]
  have hγ_val := mpullback_planarLiftDiffeomorph_eq_vertical_off_interior (hiso t) (f t)
    (hfS t) (hlift t) x hp_notS₀ (w 0)
  have hα0_val := mpullback_planarLiftDiffeomorph_eq_vertical_off_interior (hiso 0) (f 0)
    (hfS 0) (hlift 0) x hp_notS₀ (w 0)
  have hF0_pull : TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph (f 0))
      (planarLiftDiffeomorph (f 0)).contMDiff α0 = α0 := by
    have hF0 : planarLiftDiffeomorph (f 0) = Diffeomorph.refl 𝓘(ℝ, Euc3) (openCylinder M) ∞ := by
      rw [hf0, planarLiftDiffeomorph_refl]
    have hc := smoothForm_mpullback_congr
      (funext fun z ↦ by simp [hF0]) (planarLiftDiffeomorph (f 0)).contMDiff contMDiff_id α0
    rw [hc]; exact DFunLike.congr_fun TauCeti.SmoothForm.mpullback_id α0
  rw [hF0_pull] at hα0_val
  exact hγ_val.trans hα0_val.symm

/-- **Hu–Machon two-step cylindrical Gray construction $\varphi_t = F_t \circ G_t$**
(`\eqref{eq:gray}`, `main.tex:213-220`, `\ref{fig:diffeo}`): given an isolated chiral Skyrmion
family `v_t` on `M` with moving regions `S_t = f_t(S₀)` (`closure S₀ ⊆ M`) such that the
pulled-back 1-form $\beta_t = F_t^* \alpha_t$ is stationary on a boundary collar
`openCylinder S₀ \ π⁻¹(K₀)` outside a compact subset `K₀ ⊆ S₀`, Gray's isotopy $G_{0,t}$ on
`openCylinder S₀` extends smoothly by the identity across `frontier S₀ × ℝ` to
`G_t : openCylinder M ≃ₘ openCylinder M`, and $\varphi_t = F_t \circ G_t$ satisfies
$\varphi_t^* \alpha_t = \lambda_t(\pi x) \alpha_0$ globally on `openCylinder M`. -/
theorem exists_cylindrical_gray_isotopy
    (M S₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (hS₀M : closure (S₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M)
    (S : ℝ → Opens (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
    (hf_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ f q.1 q.2))
    (hf0 : f 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞)
    (hfS : ∀ (t : ℝ) (p : M), (f t p).1 ∈ S t ↔ p.1 ∈ S₀)
    (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hv_smooth : ContDiffOn ℝ ∞ (Function.uncurry v)
      (Set.univ ×ˢ (M : Set (EuclideanSpace ℝ (Fin 2)))))
    (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M))
    (hiso : ∀ t : ℝ, IsIsolatedChiralSkyrmionPole M (S t) σ (v t))
    {K₀ : Set (EuclideanSpace ℝ (Fin 2))} (hK₀_comp : IsCompact K₀) (hK₀S₀ : K₀ ⊆ S₀)
    (hcollar : ∀ (t : ℝ) (x : openCylinder M), x.1 ∈ openCylinder S₀ →
      toLp 2 ![x.1 0, x.1 1] ∉ K₀ →
      (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph (f t))
        (planarLiftDiffeomorph (f t)).contMDiff
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x) :
    let F : ℝ → openCylinder M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ openCylinder M :=
      fun t ↦ planarLiftDiffeomorph (f t)
    ∃ (G φ : ℝ → openCylinder M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ openCylinder M)
      (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
      (h lam : ℝ → M → ℝ),
      (∀ t : ℝ, φ t = (G t).trans (F t)) ∧
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × openCylinder M ↦ G q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × openCylinder M ↦ φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × M ↦ ψ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ h q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ lam q.1 q.2)) ∧
      (G 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (openCylinder M) ∞ ∧
        φ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (openCylinder M) ∞ ∧
        ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
        ∀ p : M, h 0 p = 0 ∧ lam 0 p = 1) ∧
      ((∀ (t : ℝ) (x : openCylinder M), toLp 2 ![x.1 0, x.1 1] ∉ K₀ → G t x = x) ∧
        (∀ (t : ℝ) (x : openCylinder M), x.1 ∉ openCylinder S₀ → G t x = x) ∧
        ∀ (t : ℝ) (p : M), p.1 ∉ K₀ → ψ t p = p ∧ h t p = 0 ∧ lam t p = 1) ∧
      (∀ (t : ℝ) (x : openCylinder M),
        (G t x).1 = toLp 2
          ![(ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 0,
            (ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 1,
            x.1 2 + h t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)] ∧
        (φ t x).1 = toLp 2
          ![(f t (ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x))).1 0,
            (f t (ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x))).1 1,
            x.1 2 + h t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)]) ∧
      (∀ (t : ℝ) (p : M), 0 < lam t p) ∧
      ∀ (t : ℝ) (x : openCylinder M),
        (TauCeti.SmoothForm.mpullback (φ t) (φ t).contMDiff
          (EuclideanSpace.metricDualOneFormOn (openCylinder M)
            (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
          lam t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) •
            (EuclideanSpace.metricDualOneFormOn (openCylinder M)
              (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x := by
  classical
  intro F
  have hSub2 : S₀ ≤ M := subset_closure.trans hS₀M
  have hSub3 : openCylinder S₀ ≤ openCylinder M :=
    fun x hx ↦ (mem_openCylinder_iff M x).mpr (hSub2 ((mem_openCylinder_iff S₀ x).mp hx))
  let ι3 : openCylinder S₀ → openCylinder M := Opens.inclusion hSub3
  have hι3 : ContMDiff 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) ∞ ι3 := contMDiff_inclusion hSub3
  have hπM_sm : ContMDiff 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc2) ∞
      (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M)) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff M _).mp
      ((proj3To2CLM.contDiff.contMDiff.comp contMDiff_subtype_val).congr fun x ↦ by
        ext i; fin_cases i <;> simp [proj3To2CLM_apply])
  have hF_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) ∞
      (fun q : ℝ × openCylinder M ↦ F q.1 q.2) := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (openCylinder M) _).mp ?_
    have h1 := embed2To3CLM.contDiff.contMDiff.comp (contMDiff_subtype_val.comp
      (hf_smooth.comp (contMDiff_fst.prodMk (hπM_sm.comp contMDiff_snd))))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) ∞
        (fun q : ℝ × openCylinder M ↦ q.2.1 2 • unitVertical) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contMDiff.comp
        (contMDiff_subtype_val.comp contMDiff_snd)).smul
        (contMDiff_const (c := unitVertical))
    refine (h1.add h2).congr fun ⟨t, x⟩ ↦ ?_
    change (F t x : Euc3) = _
    rw [planarLiftDiffeomorph_coe_apply]; ext i; fin_cases i <;> simp [embed2To3CLM_apply]
  let α : ∀ t : ℝ, TauCeti.SmoothForm 𝓘(ℝ, Euc3) (openCylinder M) ℝ 1 :=
    fun t ↦ EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift (v t)) (hlift t)
  let Φ : ℝ × openCylinder S₀ → ℝ × openCylinder M := fun q ↦ (q.1, F q.1 (ι3 q.2))
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) ∞ Φ :=
    contMDiff_fst.prodMk (hF_smooth.comp (contMDiff_fst.prodMk (hι3.comp contMDiff_snd)))
  let β_tot := TauCeti.SmoothForm.mpullback Φ hΦ_sm (cylindricalDualTotalForm M v hv_smooth)
  have hslice_β : ∀ t : ℝ,
      TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β_tot =
        TauCeti.SmoothForm.mpullback (F t ∘ ι3) ((F t).contMDiff.comp hι3) (α t) := fun t ↦ by
    dsimp only [β_tot, α]
    rw [← mpullback_prodMk_cylindricalDualTotalForm M v hv_smooth t (hlift t),
      TauCeti.SmoothForm.mpullback_mpullback, TauCeti.SmoothForm.mpullback_mpullback]
    exact smoothForm_mpullback_congr rfl _ _ _
  have hc_β : ∀ t : ℝ, (TauCeti.SmoothForm.mpullback (Prod.mk t)
      (contMDiff_const.prodMk contMDiff_id) β_tot).IsContactForm := fun t ↦ by
    rw [hslice_β t]
    exact isContactForm_pullback_planarLift_inclusion hSub3 (f t) (hfS t) (hlift t) (hiso t)
  have hinv_β : ∀ (t c : ℝ),
      TauCeti.SmoothForm.mpullback
        (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff S₀) c)
        (EuclideanSpace.cylindricalTranslate (mem_openCylinder_iff S₀) c).contMDiff
        (TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β_tot) =
      TauCeti.SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β_tot :=
    fun t c ↦ by
      rw [hslice_β t]
      exact mpullback_cylindricalTranslate_planarLift_inclusion hSub3 (f t) (hlift t) c
  have hF0 : F 0 = Diffeomorph.refl 𝓘(ℝ, Euc3) (openCylinder M) ∞ := by
    dsimp only [F]; rw [hf0, planarLiftDiffeomorph_refl]
  have hform_β : ∀ (u : ℝ) (y : openCylinder S₀), toLp 2 ![y.1 0, y.1 1] ∉ K₀ →
      (TauCeti.SmoothForm.mpullback (Prod.mk u)
        (contMDiff_const.prodMk contMDiff_id) β_tot).1 y =
      (TauCeti.SmoothForm.mpullback (Prod.mk 0)
        (contMDiff_const.prodMk contMDiff_id) β_tot).1 y := fun u y hyK ↦ by
    have hu_eq : TauCeti.SmoothForm.mpullback (F u ∘ ι3) ((F u).contMDiff.comp hι3) (α u) =
        TauCeti.SmoothForm.mpullback (Opens.inclusion hSub3) (contMDiff_inclusion hSub3)
          (TauCeti.SmoothForm.mpullback (F u) (F u).contMDiff (α u)) := by
      rw [TauCeti.SmoothForm.mpullback_mpullback]
    have h0_eq := smoothForm_mpullback_congr
      (funext fun z ↦ by dsimp only [ι3]; simp [hF0]) ((F 0).contMDiff.comp hι3)
      (contMDiff_inclusion hSub3) (α 0)
    rw [hslice_β u, hslice_β 0, hu_eq, h0_eq,
      smoothForm_mpullback_inclusion_apply hSub3, smoothForm_mpullback_inclusion_apply hSub3]
    exact hcollar u (ι3 y) y.2 hyK
  have hker_β : ∀ (u : ℝ) (y : openCylinder S₀), toLp 2 ![y.1 0, y.1 1] ∉ K₀ →
      (TauCeti.SmoothForm.mpullback (Prod.mk u)
        (contMDiff_const.prodMk contMDiff_id) β_tot).kerDistribution y =
      (TauCeti.SmoothForm.mpullback (Prod.mk 0)
        (contMDiff_const.prodMk contMDiff_id) β_tot).kerDistribution y := fun u y hyK ↦ by
    ext w
    rw [TauCeti.SmoothForm.mem_kerDistribution, TauCeti.SmoothForm.mem_kerDistribution,
      hform_β u y hyK]
  obtain ⟨G₀, ψ₀, h₀, μ₀, ⟨hG₀_sm, hψ₀_sm, hh₀_sm, hμ₀_sm⟩, ⟨hG₀_0, hψ₀_0, hhμ₀_0⟩,
      ⟨hG₀_coord, _⟩, ⟨hG₀_out, hψh₀_out⟩, ⟨hμ₀_pos, hpull_G₀, hμ₀_1⟩⟩ :=
    TauCeti.SmoothForm.exists_cylindrical_gray_isotopy (mem_openCylinder_iff S₀)
      hc_β hinv_β hK₀_comp hK₀S₀ hker_β
  have hμ₀_out : ∀ (t : ℝ) (p : S₀), p.1 ∉ K₀ → μ₀ t p = 1 := fun t p hpK ↦ by
    have hp_eq : toLp 2 ![(toLp 2 ![p.1 0, p.1 1, 0] : Euc3) 0,
        (toLp 2 ![p.1 0, p.1 1, 0] : Euc3) 1] = p.1 := by ext i; fin_cases i <;> simp
    let y0 : openCylinder S₀ := ⟨toLp 2 ![p.1 0, p.1 1, 0],
      (mem_openCylinder_iff S₀ _).mpr (hp_eq.symm ▸ p.2)⟩
    have hy0_proj : EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) y0 = p :=
      Subtype.ext ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff S₀) y0).trans
        hp_eq)
    have hy0_notK : toLp 2 ![y0.1 0, y0.1 1] ∉ K₀ := hp_eq.symm ▸ hpK
    have hl := hμ₀_1 t y0 hy0_notK (fun u ↦ hform_β u y0 hy0_notK)
    rwa [hy0_proj] at hl
  let C₃ : Set Euc3 := proj3To2CLM ⁻¹' K₀
  have hC₃_closed : IsClosed C₃ := hK₀_comp.isClosed.preimage proj3To2CLM.continuous
  have hC₃_sub : C₃ ⊆ openCylinder S₀ := fun x hx ↦ (mem_openCylinder_iff S₀ x).mpr (hK₀S₀ hx)
  have hG₀_out_C₃ : ∀ (t : ℝ) (y : openCylinder S₀), y.1 ∉ C₃ → G₀ t y = y :=
    fun t y hy ↦ hG₀_out t y hy
  let G := extendOpenDiffeomorphFamily hSub3 hC₃_closed hC₃_sub G₀ hG₀_out_C₃
  let ψ := extendOpenDiffeomorphFamily hSub2 hK₀_comp.isClosed hK₀S₀ ψ₀
    (fun t p hp ↦ (hψh₀_out t p hp).1)
  let h : ℝ → M → ℝ := fun t p ↦ if hp : p.1 ∈ S₀ then h₀ t ⟨p.1, hp⟩ else 0
  let lam : ℝ → M → ℝ := fun t p ↦ if hp : p.1 ∈ S₀ then μ₀ t ⟨p.1, hp⟩ else 1
  let φ : ℝ → openCylinder M ≃ₘ⟮𝓘(ℝ, Euc3), 𝓘(ℝ, Euc3)⟯ openCylinder M :=
    fun t ↦ (G t).trans (F t)
  have hG_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc3)) 𝓘(ℝ, Euc3) ∞
      (fun q : ℝ × openCylinder M ↦ G q.1 q.2) :=
    extendOpenDiffeomorphFamily_contMDiff hSub3 hC₃_closed hC₃_sub G₀ hG₀_sm hG₀_out_C₃
  have hψ_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, Euc2) ∞
      (fun q : ℝ × M ↦ ψ q.1 q.2) :=
    extendOpenDiffeomorphFamily_contMDiff hSub2 hK₀_comp.isClosed hK₀S₀ ψ₀ hψ₀_sm
      (fun t p hp ↦ (hψh₀_out t p hp).1)
  have hh_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ h q.1 q.2) :=
    contMDiff_extendFromOpenProd hSub2 hK₀_comp.isClosed hK₀S₀ hh₀_sm
      (contMDiff_const (c := (0 : ℝ))) (fun t p hp ↦ (hψh₀_out t p hp).2)
  have hlam_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ lam q.1 q.2) :=
    contMDiff_extendFromOpenProd hSub2 hK₀_comp.isClosed hK₀S₀ hμ₀_sm
      (contMDiff_const (c := (1 : ℝ))) hμ₀_out
  have hG_0 : G 0 = Diffeomorph.refl 𝓘(ℝ, Euc3) (openCylinder M) ∞ := by
    ext x : 1; dsimp only [G]; rw [extendOpenDiffeomorphFamily_apply]; split_ifs with hx
    · rw [hG₀_0]; exact Subtype.ext rfl
    · rfl
  have hψ_0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, Euc2) M ∞ := by
    ext p : 1; dsimp only [ψ]; rw [extendOpenDiffeomorphFamily_apply]; split_ifs with hp
    · rw [hψ₀_0]; exact Subtype.ext rfl
    · rfl
  have hG_out_K₀ : ∀ (t : ℝ) (x : openCylinder M), toLp 2 ![x.1 0, x.1 1] ∉ K₀ → G t x = x := by
    intro t x hxK; dsimp only [G]; rw [extendOpenDiffeomorphFamily_apply]
    split_ifs with hx
    · rw [hG₀_out t ⟨x.1, hx⟩ hxK]; exact Subtype.ext rfl
    · rfl
  have hG_out_S₀ : ∀ (t : ℝ) (x : openCylinder M), x.1 ∉ openCylinder S₀ → G t x = x := by
    intro t x hx; dsimp only [G]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_right hx]
  have hG_coord : ∀ (t : ℝ) (x : openCylinder M),
      (G t x).1 = toLp 2
        ![(ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 0,
          (ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 1,
          x.1 2 + h t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)] := by
    intro t x
    let pM := EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x
    have hpM_iff : pM.1 ∈ S₀ ↔ x.1 ∈ openCylinder S₀ := by
      dsimp only [pM]; rw [EuclideanSpace.cylindricalProj_coe_apply]
      exact (mem_openCylinder_iff S₀ x.1).symm
    by_cases hx : x.1 ∈ openCylinder S₀
    · have hp : pM.1 ∈ S₀ := hpM_iff.mpr hx
      have hG_val : (G t x).1 = (G₀ t ⟨x.1, hx⟩).1 := by
        dsimp only [G]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_left hx]
      have hψ_val : (ψ t pM).1 = (ψ₀ t ⟨pM.1, hp⟩).1 := by
        dsimp only [ψ]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_left hp]
      have hh_val : h t pM = h₀ t ⟨pM.1, hp⟩ := by dsimp only [h]; rw [dite_eq_left hp]
      have hπ_eq : EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) ⟨x.1, hx⟩ =
          ⟨pM.1, hp⟩ := by
        apply Subtype.ext; rw [EuclideanSpace.cylindricalProj_coe_apply]
        dsimp only [pM]; rw [EuclideanSpace.cylindricalProj_coe_apply]
      rw [hG_val, hG₀_coord t ⟨x.1, hx⟩, hπ_eq, ← hψ_val, ← hh_val]
    · have hp : pM.1 ∉ S₀ := mt hpM_iff.mp hx
      have hG_val : (G t x).1 = x.1 := congrArg Subtype.val (hG_out_S₀ t x hx)
      have hψ_val : (ψ t pM).1 = pM.1 := by
        dsimp only [ψ]; rw [extendOpenDiffeomorphFamily_apply, dite_eq_right hp]
      have hh_val : h t pM = 0 := by dsimp only [h]; rw [dite_eq_right hp]
      rw [hG_val, hψ_val, hh_val, add_zero]
      ext i; fin_cases i <;> simp [pM]
  refine ⟨G, φ, ψ, h, lam, fun _ ↦ rfl,
    ⟨hG_sm, hF_smooth.comp (contMDiff_fst.prodMk hG_sm), hψ_sm, hh_sm, hlam_sm⟩,
    ⟨hG_0, (by dsimp only [φ]; rw [hG_0, hF0]; rfl), hψ_0, fun p ↦ ⟨by
        dsimp only [h]; split_ifs with hp
        · exact (hhμ₀_0 ⟨p.1, hp⟩).1
        · rfl,
      by
        dsimp only [lam]; split_ifs with hp
        · exact (hhμ₀_0 ⟨p.1, hp⟩).2
        · rfl⟩⟩,
    ⟨hG_out_K₀, hG_out_S₀, fun t p hpK ↦ ⟨by
        dsimp only [ψ]; rw [extendOpenDiffeomorphFamily_apply]; split_ifs with hp
        · rw [(hψh₀_out t ⟨p.1, hp⟩ hpK).1]; exact Subtype.ext rfl
        · rfl,
      by
        dsimp only [h]; split_ifs with hp
        · exact (hψh₀_out t ⟨p.1, hp⟩ hpK).2
        · rfl,
      by
        dsimp only [lam]; split_ifs with hp
        · exact hμ₀_out t ⟨p.1, hp⟩ hpK
        · rfl⟩⟩,
    fun t x ↦ ⟨hG_coord t x, ?_⟩,
    fun t p ↦ by
      dsimp only [lam]; split_ifs with hp
      · exact hμ₀_pos t ⟨p.1, hp⟩
      · exact zero_lt_one,
    fun t x ↦ ?_⟩
  · change (F t (G t x) : Euc3) = _
    have hπG : EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (G t x) =
        ψ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) := by
      apply Subtype.ext; rw [EuclideanSpace.cylindricalProj_coe_apply, hG_coord t x]
      ext i; fin_cases i <;> rfl
    have hzG : (G t x).1 2 =
        x.1 2 + h t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) := by
      rw [hG_coord t x]; rfl
    rw [planarLiftDiffeomorph_coe_apply, hπG, hzG]
  · by_cases hx : x.1 ∈ openCylinder S₀
    · have hproj_mem : (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x).1 ∈ S₀ := by
        rw [EuclideanSpace.cylindricalProj_coe_apply]
        exact (mem_openCylinder_iff S₀ x.1).mp hx
      have hlam_eq : lam t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) =
          μ₀ t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff S₀) ⟨x.1, hx⟩) := by
        dsimp only [lam]; rw [dite_eq_left hproj_mem]
        congr 1; apply Subtype.ext
        rw [EuclideanSpace.cylindricalProj_coe_apply, EuclideanSpace.cylindricalProj_coe_apply]
      rw [hlam_eq]
      exact cylindricalGray_pullback_mem_S₀ hSub3 hC₃_closed hC₃_sub hf0 hlift β_tot hslice_β
        hG₀_out_C₃ hpull_G₀ t hx
    · have hp_notS₀ : (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x).1 ∉ S₀ := by
        rw [EuclideanSpace.cylindricalProj_coe_apply]
        exact mt (mem_openCylinder_iff S₀ x.1).mpr hx
      have hlam_1 : lam t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) = 1 := by
        dsimp only [lam]; rw [dite_eq_right hp_notS₀]
      rw [hlam_1, one_smul]
      exact cylindricalGray_pullback_notMem_S₀ hSub3 hC₃_closed hC₃_sub hf0 hfS hlift hiso
        hG₀_out_C₃ t hx

/-- Pointwise boundary-collar stationarity (`f t p = p` and `v t p = v 0 p` for `p ∈ S₀ \ K₀`)
implies the collar pullback hypothesis `hcollar` of `exists_cylindrical_gray_isotopy`. -/
theorem collar_pullback_eq_of_stationary
    {M S₀ : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M}
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hlift : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (v t)) (openCylinder M))
    {K₀ : Set (EuclideanSpace ℝ (Fin 2))} (hK₀_comp : IsCompact K₀)
    (hstat : ∀ (t : ℝ) (p : M), p.1 ∈ S₀ → p.1 ∉ K₀ → f t p = p ∧ v t p.1 = v 0 p.1)
    (t : ℝ) (x : openCylinder M) (hxS₀ : x.1 ∈ openCylinder S₀)
    (hxK₀ : toLp 2 ![x.1 0, x.1 1] ∉ K₀) :
    (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph (f t))
      (planarLiftDiffeomorph (f t)).contMDiff
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v t)) (hlift t))).1 x =
    (EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift (v 0)) (hlift 0)).1 x := by
  let Ft := planarLiftDiffeomorph (f t)
  have hopen : IsOpen {z : openCylinder M | z.1 ∈ openCylinder S₀ ∧
      proj3To2CLM z.1 ∉ K₀} :=
    ((openCylinder S₀).isOpen.preimage continuous_subtype_val).inter
      ((hK₀_comp.isClosed.isOpen_compl.preimage proj3To2CLM.continuous).preimage
        continuous_subtype_val)
  have hev : (Ft : openCylinder M → openCylinder M) =ᶠ[𝓝 x] id := by
    filter_upwards [hopen.mem_nhds ⟨hxS₀, hxK₀⟩] with z ⟨hzS₀, hzK₀⟩
    apply Subtype.ext; rw [planarLiftDiffeomorph_coe_apply]
    have hfp := (hstat t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) z)
      ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M) z).symm ▸
        ((mem_openCylinder_iff S₀ z.1).mp hzS₀))
      ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M) z).symm ▸ hzK₀)).1
    rw [hfp]; ext i; fin_cases i <;> simp
  have hFtx : Ft x = x := hev.self_of_nhds
  have hmf : mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Ft x = ContinuousLinearMap.id ℝ _ :=
    ((hasMFDerivAt_id x).congr_of_eventuallyEq_abuse hev).mfderiv
  ext w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Ft x (![w 0] i)) = ![w 0] := by
    ext i; fin_cases i; simp [hmf]; rfl
  have heval : (EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift (v t)) (hlift t)).1 (Ft x)
      (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) Ft x (![w 0] i)) =
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift (v t)) (hlift t)).1 x ![w 0] := by
    rw [hvec]
    exact congrArg (fun z ↦ (EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift (v t)) (hlift t)).1 z ![w 0]) hFtx
  have hv_eq : v t !₂[x.1 0, x.1 1] = v 0 !₂[x.1 0, x.1 1] := by
    rw [← EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M) x]
    exact (hstat t (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)
      ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M) x).symm ▸
        ((mem_openCylinder_iff S₀ x.1).mp hxS₀))
      ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M) x).symm ▸ hxK₀)).2
  rw [heval, EuclideanSpace.metricDualOneFormOn_apply, EuclideanSpace.metricDualOneFormOn_apply,
    EuclideanSpace.cylindricalLift_apply, EuclideanSpace.cylindricalLift_apply, hv_eq]

/-! ### 3. $z$-symmetry, block-triangular inverse Jacobian, and $m_z$ scaling -/

/-- **Block-triangular inverse Jacobian `\eqref{eq:jac}`** (`main.tex:225-235`): for any fibered
map $\psi(x', y', z') = (X(x', y'), Y(x', y'), \sigma z' + H(x', y'))$, the Jacobian matrix
$\partial x^j / \partial (x')^i$ (rows indexed by $(x', y', z')$, columns by $(x, y, z)$) has
third row $(0, 0, \sigma)$ and maps $\mathbf{e}_z$ to $\sigma \mathbf{e}_z$. -/
theorem inverse_jacobian_block_triangular
    {X Y H : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hX : DifferentiableAt ℝ X (toLp 2 ![q 0, q 1]))
    (hY : DifferentiableAt ℝ Y (toLp 2 ![q 0, q 1]))
    (hH : DifferentiableAt ℝ H (toLp 2 ![q 0, q 1])) :
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun r ↦ toLp 2 ![X (toLp 2 ![r 0, r 1]), Y (toLp 2 ![r 0, r 1]),
        σ * r 2 + H (toLp 2 ![r 0, r 1])]
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let p := toLp 2 ![q 0, q 1]
    DifferentiableAt ℝ ψ q ∧
      fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
        σ • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
      (LinearMap.toMatrix b b (fderiv ℝ ψ q).toLinearMap).transpose =
        Matrix.of
          ![![EuclideanSpace.partialDeriv2 X 0 p, EuclideanSpace.partialDeriv2 Y 0 p,
              EuclideanSpace.partialDeriv2 H 0 p],
            ![EuclideanSpace.partialDeriv2 X 1 p, EuclideanSpace.partialDeriv2 Y 1 p,
              EuclideanSpace.partialDeriv2 H 1 p],
            ![0, 0, σ]] := by
  intro ψ b p
  have hdX : HasFDerivAt (fun r : Euc3 ↦ X (proj3To2CLM r))
      ((fderiv ℝ X p).comp proj3To2CLM) q := hX.hasFDerivAt.comp q proj3To2CLM.hasFDerivAt
  have hdY : HasFDerivAt (fun r : Euc3 ↦ Y (proj3To2CLM r))
      ((fderiv ℝ Y p).comp proj3To2CLM) q := hY.hasFDerivAt.comp q proj3To2CLM.hasFDerivAt
  have hdH : HasFDerivAt (fun r : Euc3 ↦ H (proj3To2CLM r))
      ((fderiv ℝ H p).comp proj3To2CLM) q := hH.hasFDerivAt.comp q proj3To2CLM.hasFDerivAt
  let p2 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hdZ : HasFDerivAt (fun r : Euc3 ↦ σ * r 2 + H (proj3To2CLM r))
      (σ • p2 + (fderiv ℝ H p).comp proj3To2CLM) q :=
    (p2.hasFDerivAt.const_mul σ).fun_add hdH
  have hψ_sum : ψ = fun r : Euc3 ↦
      X (proj3To2CLM r) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      Y (proj3To2CLM r) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      (σ * r 2 + H (proj3To2CLM r)) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    funext r; ext j; fin_cases j <;> simp [ψ, proj3To2CLM_apply]
  have hdψ : HasFDerivAt ψ
      (((fderiv ℝ X p).comp proj3To2CLM).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
       ((fderiv ℝ Y p).comp proj3To2CLM).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
       (σ • p2 + (fderiv ℝ H p).comp proj3To2CLM).smulRight
         (EuclideanSpace.basisFun (Fin 3) ℝ 2)) q := by
    rw [hψ_sum]
    exact ((hdX.smul_const _).fun_add (hdY.smul_const _)).fun_add (hdZ.smul_const _)
  have hproj0 : proj3To2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by ext k; fin_cases k <;> simp [proj3To2CLM_apply]
  have hproj1 : proj3To2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by ext k; fin_cases k <;> simp [proj3To2CLM_apply]
  have hproj2 : proj3To2CLM (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    ext k; fin_cases k <;> simp [proj3To2CLM_apply]
  refine ⟨hdψ.differentiableAt, ?_, ?_⟩
  · rw [hdψ.fderiv]
    ext j; fin_cases j <;>
      (simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        hproj2, map_zero, p2, EuclideanSpace.coe_proj];
       simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single])
  · ext i j
    have hent : (LinearMap.toMatrix b b (fderiv ℝ ψ q).toLinearMap).transpose i j =
        (fderiv ℝ ψ q (EuclideanSpace.basisFun (Fin 3) ℝ i)) j := by
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
      simp [b, EuclideanSpace.basisFun_repr]
    rw [hent, hdψ.fderiv]
    fin_cases i <;> fin_cases j <;>
      (dsimp;
       simp only [add_apply, ContinuousLinearMap.smulRight_apply,
         ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, p2, EuclideanSpace.coe_proj,
         hproj0, hproj1, hproj2, map_zero, EuclideanSpace.partialDeriv2_def];
       simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single])

/-- **Vertical pullback scaling $\varphi_t^*(m_z(t)) = \lambda_t \sigma m_z(0)$**
(`main.tex:236-239`): if $\psi \circ \varphi = \mathrm{id}$ near `p` where
$\psi(x', y', z') = (X(x', y'), Y(x', y'), \sigma z' + H(x', y'))$ with $\sigma > 0$, then
$d\varphi(p)(\mathbf{e}_z) = \sigma^{-1}\mathbf{e}_z$ and conformal pullback
$\varphi^* \alpha_{m_t} = \lambda \alpha_{m_0}$ implies
$m_t(\varphi(p))_2 = \lambda(p) \sigma m_0(p)_2$. -/
theorem fibered_pullback_z_component_scaling
    {φ m₀ m_t : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {X Y H : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ p)
    (hX : DifferentiableAt ℝ X (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hY : DifferentiableAt ℝ Y (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hH : DifferentiableAt ℝ H (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hleft : (fun r : EuclideanSpace ℝ (Fin 3) ↦
      toLp 2 ![X (toLp 2 ![r 0, r 1]), Y (toLp 2 ![r 0, r 1]),
        σ * r 2 + H (toLp 2 ![r 0, r 1])]) ∘ φ =ᶠ[𝓝 p] id)
    (hσ : 0 < σ)
    (hpull : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ
      (EuclideanSpace.metricDualRoughOneForm m_t) p =
      lam p • EuclideanSpace.metricDualRoughOneForm m₀ p) :
    fderiv ℝ φ p (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
        σ⁻¹ • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
      m_t (φ p) 2 = lam p * σ * m₀ p 2 := by
  let ψ : Euc3 → Euc3 := fun r ↦ toLp 2 ![X (toLp 2 ![r 0, r 1]), Y (toLp 2 ![r 0, r 1]),
    σ * r 2 + H (toLp 2 ![r 0, r 1])]
  obtain ⟨hψ_d, hψ_e2, -⟩ := inverse_jacobian_block_triangular (σ := σ) hX hY hH
  have hcomp : (fderiv ℝ ψ (φ p)).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ Euc3 := by
    rw [← (hψ_d.hasFDerivAt.comp p hφ.hasFDerivAt).fderiv, hleft.fderiv_eq,
      (hasFDerivAt_id p).fderiv]
  have hsurj : Function.Surjective (fderiv ℝ ψ (φ p)).toLinearMap := fun u ↦
    ⟨fderiv ℝ φ p u, DFunLike.congr_fun hcomp u⟩
  have hinj : Function.Injective (fderiv ℝ ψ (φ p)).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hsurj
  let e2 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hz : fderiv ℝ φ p e2 = σ⁻¹ • e2 := hinj <| by
    change fderiv ℝ ψ (φ p) (fderiv ℝ φ p e2) = fderiv ℝ ψ (φ p) (σ⁻¹ • e2)
    rw [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply, map_smul, hψ_e2,
      inv_smul_smul₀ hσ.ne']
  refine ⟨hz, ?_⟩
  have hsc := EuclideanSpace.z_component_eq_div_of_pullback hφ hz hpull (inv_ne_zero hσ.ne')
  rw [div_inv_eq_mul] at hsc
  exact hsc

/-- **Sign preservation of $m_z$** (`main.tex:240`): under the hypotheses of
`fibered_pullback_z_component_scaling` with $\lambda(p) > 0$ and $\sigma > 0$, the positive,
negative, and zero loci of $m_z$ are preserved. -/
theorem z_component_sign_iff
    {φ m₀ m_t : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {X Y H : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ p)
    (hX : DifferentiableAt ℝ X (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hY : DifferentiableAt ℝ Y (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hH : DifferentiableAt ℝ H (toLp 2 ![(φ p) 0, (φ p) 1]))
    (hleft : (fun r : EuclideanSpace ℝ (Fin 3) ↦
      toLp 2 ![X (toLp 2 ![r 0, r 1]), Y (toLp 2 ![r 0, r 1]),
        σ * r 2 + H (toLp 2 ![r 0, r 1])]) ∘ φ =ᶠ[𝓝 p] id)
    (hσ : 0 < σ) (hlam : 0 < lam p)
    (hpull : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ
      (EuclideanSpace.metricDualRoughOneForm m_t) p =
      lam p • EuclideanSpace.metricDualRoughOneForm m₀ p) :
    (0 < m_t (φ p) 2 ↔ 0 < m₀ p 2) ∧
      (m_t (φ p) 2 < 0 ↔ m₀ p 2 < 0) ∧
      (m_t (φ p) 2 = 0 ↔ m₀ p 2 = 0) := by
  obtain ⟨hz, -⟩ := fibered_pullback_z_component_scaling hφ hX hY hH hleft hσ hpull
  exact EuclideanSpace.z_component_sign_iff_of_pullback hφ hz hpull hlam (inv_pos.mpr hσ)

/-- **Planar $v_z$ scaling for cylindrical Gray diffeomorphisms** (`main.tex:238-240`,
$\sigma = 1$): for any cylindrical diffeomorphism `φ : openCylinder M ≃ₘ openCylinder M` of the form
$\varphi(x, y, z) = (\Phi(x, y), z + h(x, y))$ satisfying
$\varphi^* \alpha_t = \lambda(\pi x)\alpha_0$ with $\lambda > 0$, we have
$v_t(\Phi(p))_2 = \lambda(p) v_0(p)_2$ and sign preservation on `M`. -/
theorem cylindrical_gray_z_component_scaling
    {M : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : openCylinder M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ openCylinder M}
    {Φ : M → M} {h lam : M → ℝ}
    {v₀ v_t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hlift₀ : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v₀) (openCylinder M))
    (hlift_t : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v_t) (openCylinder M))
    (hcoord : ∀ x : openCylinder M,
      (φ x).1 = toLp 2
        ![(Φ (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 0,
          (Φ (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 1,
          x.1 2 + h (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)])
    (hlam_pos : ∀ p : M, 0 < lam p)
    (hpull : ∀ x : openCylinder M,
      (TauCeti.SmoothForm.mpullback φ φ.contMDiff
        (EuclideanSpace.metricDualOneFormOn (openCylinder M)
          (EuclideanSpace.cylindricalLift v_t) hlift_t)).1 x =
        lam (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x) •
          (EuclideanSpace.metricDualOneFormOn (openCylinder M)
            (EuclideanSpace.cylindricalLift v₀) hlift₀).1 x)
    (p : M) :
    v_t (Φ p).1 2 = lam p * v₀ p.1 2 ∧
      (0 < v_t (Φ p).1 2 ↔ 0 < v₀ p.1 2) ∧
      (v_t (Φ p).1 2 < 0 ↔ v₀ p.1 2 < 0) ∧
      (v_t (Φ p).1 2 = 0 ↔ v₀ p.1 2 = 0) := by
  have hp_proj : ∀ z : ℝ, toLp 2 ![(toLp 2 ![p.1 0, p.1 1, z] : Euc3) 0,
      (toLp 2 ![p.1 0, p.1 1, z] : Euc3) 1] = p.1 := fun _ ↦ by ext i; fin_cases i <;> simp
  let γ : ℝ → openCylinder M := fun z ↦ ⟨toLp 2 ![p.1 0, p.1 1, z],
    (mem_openCylinder_iff M _).mpr (hp_proj z |>.symm ▸ p.2)⟩
  have hγ_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc3) ∞ γ := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff (openCylinder M) γ).mp ?_
    have hc : (Subtype.val ∘ γ) = fun z : ℝ ↦ embed2To3CLM p.1 + z • unitVertical := by
      funext z; ext i; fin_cases i <;> simp [γ, embed2To3CLM_apply]
    rw [hc]; exact contMDiff_const.add (contMDiff_id.smul contMDiff_const)
  have hπγ : ∀ z : ℝ, EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) (γ z) = p :=
    fun z ↦ Subtype.ext ((EuclideanSpace.cylindricalProj_coe_apply (mem_openCylinder_iff M)
      (γ z)).trans (hp_proj z))
  have hφγ : (Subtype.val ∘ φ ∘ γ) =
      fun z : ℝ ↦ embed2To3CLM (Φ p).1 + (z + h p) • unitVertical := by
    funext z; change (φ (γ z)).1 = _; rw [hcoord (γ z), hπγ z]
    ext i; fin_cases i <;> simp [γ, embed2To3CLM_apply]
  let e2_0 := EuclideanSpace.standardTangentFrameOn (openCylinder M) (γ 0) 2
  let oneT : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm (1 : ℝ)
  have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc3) γ 0 oneT = e2_0 := by
    have hd : HasDerivAt (Subtype.val ∘ γ) (EuclideanSpace.basisFun (Fin 3) ℝ 2) 0 := by
      have hc : (Subtype.val ∘ γ) = fun z : ℝ ↦ embed2To3CLM p.1 + z • unitVertical := by
        funext z; ext i; fin_cases i <;> simp [γ, embed2To3CLM_apply]
      rw [hc, unitVertical_def]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)).const_add (embed2To3CLM p.1)
    rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := γ) (x := (0 : ℝ)) oneT,
      mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ 0).1).injective
    simp only [oneT, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact (EuclideanSpace.standardTangentFrameOn_apply (openCylinder M) (γ 0) 2).symm
  have hφ_mf : (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ (γ 0) e2_0 : Euc3) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    have hd : HasDerivAt (Subtype.val ∘ φ ∘ γ) (EuclideanSpace.basisFun (Fin 3) ℝ 2) 0 := by
      rw [hφγ, unitVertical_def]
      simpa using (((hasDerivAt_id (0 : ℝ)).add_const (h p)).smul_const
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)).const_add (embed2To3CLM (Φ p).1)
    rw [← hγ_mf, ← mfderiv_comp_apply (0 : ℝ)
      (φ.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
      (hγ_md.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)),
      ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := φ ∘ γ) (x := (0 : ℝ)) oneT,
      mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    simp [oneT]; rfl
  have hev := DFunLike.congr_fun (hpull (γ 0)) ![e2_0]
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hev
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ (γ 0) (![e2_0] i)) =
      ![mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ (γ 0) e2_0] := by ext i; fin_cases i; rfl
  have hπφ : toLp 2 ![(φ (γ 0) : Euc3) 0, (φ (γ 0) : Euc3) 1] = (Φ p).1 := by
    rw [hcoord (γ 0), hπγ 0]; ext i; fin_cases i <;> simp
  dsimp only [e2_0] at hev
  rw [hvec, EuclideanSpace.metricDualOneFormOn_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, EuclideanSpace.metricDualOneFormOn_apply, hπγ 0,
    EuclideanSpace.cylindricalLift_apply, EuclideanSpace.cylindricalLift_apply, hπφ, hp_proj 0,
    hφ_mf, EuclideanSpace.standardTangentFrameOn_apply, inner_euc3_eq, inner_euc3_eq] at hev
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at hev
  have hl := hlam_pos p
  have hneg : lam p * v₀ p.1 2 < 0 ↔ v₀ p.1 2 < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hl, neg_pos]
  exact ⟨hev, by rw [hev]; exact mul_pos_iff_of_pos_left hl, by rw [hev]; exact hneg,
    by rw [hev]; simp [hl.ne']⟩

end Papers.arxiv_2102_13126

end
