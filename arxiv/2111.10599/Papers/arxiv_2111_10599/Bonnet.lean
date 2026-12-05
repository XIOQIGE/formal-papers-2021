module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb
   R^3_1$", arXiv:2111.10599, https://arxiv.org/abs/2111.10599. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10599.LorentzSurface

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.ODE.Frobenius

/-!
# Fundamental Theorem of Bonnet Type for Lorentz Surfaces in Minkowski 3-Space

This module formalizes the local fundamental theorem of Bonnet type for Lorentz surfaces in
three-dimensional Minkowski space $\mathbb{R}^3_1$ parametrized by isotropic coordinates, proved in
standard Lean axioms.

## Main declarations

- `bonnet_forward_gauss_codazzi`: necessity and proper-Lorentz-motion invariance of the Gauss
  and Codazzi equations for `C^3` isotropic Lorentz surfaces.
- `bonnet_unique_proper_lorentzMotion`: rigidity (uniqueness up to a proper Lorentz motion) on an
  open preconnected domain for `C^2` isotropic surfaces sharing `F`, `L`, `M`, `N` with
  `F` of class `C^2` and `L`, `M`, `N` of class `C^1`.
- `bonnet_unique_of_isIsotropicSurface3`: specialization of uniqueness to a `C^3` isotropic
  surface and a `C^2` isotropic surface.
- `bonnet_existence_flmn`: local existence and uniqueness up to a proper Lorentz motion of an
  isotropic Lorentz surface realizing prescribed `F > 0`, `L`, `M`, `N` satisfying the Gauss and
  Codazzi equations.

## Source correspondence

- Kanchev, Kassabov, Milousheva, "Canonical Coordinates and Natural Equation for Lorentz
  Surfaces in $\mathbb{R}^3_1$" (`arXiv:2111.10599`), Section 2 (Frenet ODE system, Gauss and
  Codazzi integrability conditions, and fundamental theorem of Bonnet type in isotropic
  coordinates).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ContDiff Topology

namespace Papers.arxiv_2111_10599

section Helpers

private abbrev FrameState := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

private noncomputable def fin2PairCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E (ContinuousLinearMap.proj 0)).comp
      (ContinuousLinearMap.fst ℝ E E) +
    (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E (ContinuousLinearMap.proj 1)).comp
      (ContinuousLinearMap.snd ℝ E E)

private lemma fin2PairCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ v₁ : E) (w : Fin 2 → ℝ) :
    fin2PairCLM (v₀, v₁) w = w 0 • v₀ + w 1 • v₁ := by
  simp only [fin2PairCLM, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  rfl

private lemma fin2PairCLM_single_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ v₁ : E) : fin2PairCLM (v₀, v₁) (Pi.single 0 1) = v₀ := by
  rw [fin2PairCLM_apply]
  simp

private lemma fin2PairCLM_single_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ v₁ : E) : fin2PairCLM (v₀, v₁) (Pi.single 1 1) = v₁ := by
  rw [fin2PairCLM_apply]
  simp

private lemma coordPartial_fst_of_hasFDerivAt {Z : (Fin 2 → ℝ) → FrameState}
    {L : (Fin 2 → ℝ) →L[ℝ] FrameState} {p : Fin 2 → ℝ} (hZ : HasFDerivAt Z L p) (i : Fin 2) :
    PseudoEuclidean.coordPartial i (fun q ↦ (Z q).1) p = (L (Pi.single i 1)).1 := by
  have hfst : HasFDerivAt (fun q ↦ (Z q).1)
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ))).comp L) p :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ))).hasFDerivAt.comp p hZ
  rw [coordPartial_eq_fderiv hfst.differentiableAt i, hfst.fderiv]
  rfl

private lemma coordPartial_snd_fst_of_hasFDerivAt {Z : (Fin 2 → ℝ) → FrameState}
    {L : (Fin 2 → ℝ) →L[ℝ] FrameState} {p : Fin 2 → ℝ} (hZ : HasFDerivAt Z L p) (i : Fin 2) :
    PseudoEuclidean.coordPartial i (fun q ↦ (Z q).2.1) p = (L (Pi.single i 1)).2.1 := by
  let π := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
  have hsf : HasFDerivAt (fun q ↦ (Z q).2.1) (π.comp L) p := π.hasFDerivAt.comp p hZ
  rw [coordPartial_eq_fderiv hsf.differentiableAt i, hsf.fderiv]
  rfl

private lemma coordPartial_snd_snd_of_hasFDerivAt {Z : (Fin 2 → ℝ) → FrameState}
    {L : (Fin 2 → ℝ) →L[ℝ] FrameState} {p : Fin 2 → ℝ} (hZ : HasFDerivAt Z L p) (i : Fin 2) :
    PseudoEuclidean.coordPartial i (fun q ↦ (Z q).2.2) p = (L (Pi.single i 1)).2.2 := by
  let π := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
  have hss : HasFDerivAt (fun q ↦ (Z q).2.2) (π.comp L) p := π.hasFDerivAt.comp p hZ
  rw [coordPartial_eq_fderiv hss.differentiableAt i, hss.fderiv]
  rfl

private lemma differentiableAt_update_fin2 (p : Fin 2 → ℝ) (i : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Function.update p i t) (p i) := by
  rw [differentiableAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma differentiableAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {p : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i) := by
  have hf' : DifferentiableAt ℝ f (Function.update p i (p i)) := by
    rwa [Function.update_eq_self]
  exact hf'.comp (p i) (differentiableAt_update_fin2 p i)

private lemma coordPartialScalar_div_at {f g : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) (i : Fin 2) :
    PseudoEuclidean.coordPartialScalar i (fun q ↦ f q / g q) p =
      (PseudoEuclidean.coordPartialScalar i f p * g p -
        f p * PseudoEuclidean.coordPartialScalar i g p) / g p ^ 2 := by
  have hg0' : g (Function.update p i (p i)) ≠ 0 := by rwa [Function.update_eq_self]
  have hd := (differentiableAt_slice hf i).hasDerivAt.fun_div
    (differentiableAt_slice hg i).hasDerivAt hg0'
  rw [Function.update_eq_self] at hd
  exact hd.coordPartialScalar_eq

private lemma hasFDerivAt_frameState {X Y l : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hl : DifferentiableAt ℝ l p) :
    HasFDerivAt (fun q ↦ (X q, Y q, l q))
      (fin2PairCLM
        ((PseudoEuclidean.coordPartial 0 X p, PseudoEuclidean.coordPartial 0 Y p,
            PseudoEuclidean.coordPartial 0 l p),
          (PseudoEuclidean.coordPartial 1 X p, PseudoEuclidean.coordPartial 1 Y p,
            PseudoEuclidean.coordPartial 1 l p))) p := by
  refine (hX.hasFDerivAt.prodMk (hY.hasFDerivAt.prodMk hl.hasFDerivAt)).congr_fderiv ?_
  ext w : 1
  simp only [ContinuousLinearMap.prod_apply, fin2PairCLM_apply, fderiv_fin2_eq hX w,
    fderiv_fin2_eq hY w, fderiv_fin2_eq hl w, Prod.smul_mk, Prod.mk_add_mk]

private lemma eqOn_of_hasFDerivAt_on_isPreconnected {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → E →L[ℝ] F} {u₁ u₂ : E → F} {V : Set E} {p₀ : E}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hp₀ : p₀ ∈ V)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Set.univ))
    (hu₁ : ∀ p ∈ V, HasFDerivAt u₁ (f (p, u₁ p)) p)
    (hu₂ : ∀ p ∈ V, HasFDerivAt u₂ (f (p, u₂ p)) p)
    (h₀ : u₁ p₀ = u₂ p₀) :
    ∀ p ∈ V, u₁ p = u₂ p := by
  let U₁ : Set E := {p ∈ V | u₁ p = u₂ p}
  let U₂ : Set E := {p ∈ V | u₁ p ≠ u₂ p}
  have hU₁ : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqV, hqeq⟩
    have hqprod : (q, u₁ q) ∈ V ×ˢ Set.univ := ⟨hqV, Set.mem_univ _⟩
    have hfAt : ContDiffAt ℝ 1 f (q, u₁ q) :=
      hf.contDiffAt ((hVo.prod isOpen_univ).mem_nhds hqprod)
    obtain ⟨K, s, hs, hLip⟩ := hfAt.exists_lipschitzOnWith
    have h1 : ∀ᶠ p in 𝓝 q, HasFDerivAt u₁ (f (p, u₁ p)) p :=
      Filter.eventually_of_mem (hVo.mem_nhds hqV) hu₁
    have h2 : ∀ᶠ p in 𝓝 q, HasFDerivAt u₂ (f (p, u₂ p)) p :=
      Filter.eventually_of_mem (hVo.mem_nhds hqV) hu₂
    have hev := TauCeti.eventuallyEq_of_eventually_hasFDerivAt hs hLip h1 h2 hqeq
    exact Filter.inter_mem (hVo.mem_nhds hqV) hev
  have hU₂ : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqV, hqne⟩
    have hne : ∀ᶠ p in 𝓝 q, u₁ p ≠ u₂ p :=
      ((hu₁ q hqV).continuousAt.ne_iff_eventually_ne (hu₂ q hqV).continuousAt).mp hqne
    exact Filter.inter_mem (hVo.mem_nhds hqV) hne
  have hsub : V ⊆ U₁ ∪ U₂ := fun p hp ↦ by
    by_cases heq : u₁ p = u₂ p
    · exact Or.inl ⟨hp, heq⟩
    · exact Or.inr ⟨hp, heq⟩
  intro p hp
  by_contra hne
  obtain ⟨q, _, ⟨_, hq1⟩, ⟨_, hq2⟩⟩ :=
    hVc U₁ U₂ hU₁ hU₂ hsub ⟨p₀, hp₀, hp₀, h₀⟩ ⟨p, hp, hp, hne⟩
  exact hq2 hq1

private lemma isFrobeniusIntegrableAt_fin2_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Fin 2 → ℝ) × F → (Fin 2 → ℝ) →L[ℝ] F}
    {p : Fin 2 → ℝ} {Z : F} :
    TauCeti.IsFrobeniusIntegrableAt f (p, Z) ↔
      fderiv ℝ f (p, Z) (Pi.single 0 1, f (p, Z) (Pi.single 0 1)) (Pi.single 1 1) =
        fderiv ℝ f (p, Z) (Pi.single 1 1, f (p, Z) (Pi.single 1 1)) (Pi.single 0 1) := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  refine ⟨fun h ↦ h _ _, fun h v w ↦ ?_⟩
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → F :=
    fun a b ↦ fderiv ℝ f (p, Z) (a, f (p, Z) a) b
  have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have hw : w = w 0 • e₀ + w 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have hΦ_add_left (a₁ a₂ b : Fin 2 → ℝ) : Φ (a₁ + a₂) b = Φ a₁ b + Φ a₂ b := by
    simp only [Φ]
    rw [map_add, ← Prod.mk_add_mk, map_add, add_apply]
  have hΦ_smul_left (c : ℝ) (a b : Fin 2 → ℝ) : Φ (c • a) b = c • Φ a b := by
    simp only [Φ]
    rw [map_smul, ← Prod.smul_mk, map_smul, smul_apply]
  have hΦ_add_right (a b₁ b₂ : Fin 2 → ℝ) : Φ a (b₁ + b₂) = Φ a b₁ + Φ a b₂ :=
    map_add _ b₁ b₂
  have hΦ_smul_right (c : ℝ) (a b : Fin 2 → ℝ) : Φ a (c • b) = c • Φ a b :=
    map_smul _ c b
  change Φ v w = Φ w v
  rw [hv, hw]
  simp only [hΦ_add_left, hΦ_smul_left, hΦ_add_right, hΦ_smul_right, smul_add, smul_smul]
  have h' : Φ e₀ e₁ = Φ e₁ e₀ := h
  rw [h', mul_comm (v 0) (w 0), mul_comm (v 0) (w 1), mul_comm (v 1) (w 0), mul_comm (v 1) (w 1)]
  abel

private noncomputable def frenetU (F L M : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × FrameState) : FrameState :=
  ((PseudoEuclidean.coordPartialScalar 0 F q.1 / F q.1) • q.2.1 + L q.1 • q.2.2.2,
    M q.1 • q.2.2.2,
    -(M q.1 / F q.1) • q.2.1 - (L q.1 / F q.1) • q.2.2.1)

private noncomputable def frenetV (F M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × FrameState) : FrameState :=
  (M q.1 • q.2.2.2,
    (PseudoEuclidean.coordPartialScalar 1 F q.1 / F q.1) • q.2.2.1 + N q.1 • q.2.2.2,
    -(N q.1 / F q.1) • q.2.1 - (M q.1 / F q.1) • q.2.2.1)

private noncomputable def frenetField (F L M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × FrameState) : (Fin 2 → ℝ) →L[ℝ] FrameState :=
  fin2PairCLM (frenetU F L M q, frenetV F M N q)

private lemma frenetField_single_zero (F L M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × FrameState) :
    frenetField F L M N q (Pi.single 0 1) = frenetU F L M q :=
  fin2PairCLM_single_zero _ _

private lemma frenetField_single_one (F L M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × FrameState) :
    frenetField F L M N q (Pi.single 1 1) = frenetV F M N q :=
  fin2PairCLM_single_one _ _

private lemma contDiffOn_frenetField {n : WithTop ℕ∞} {D : Set (Fin 2 → ℝ)}
    {F L M N : (Fin 2 → ℝ) → ℝ} (hD : IsOpen D) (hF0 : ∀ p ∈ D, F p ≠ 0)
    (hF : ContDiffOn ℝ (n + 1) F D) (hL : ContDiffOn ℝ n L D)
    (hM : ContDiffOn ℝ n M D) (hN : ContDiffOn ℝ n N D) :
    ContDiffOn ℝ n (frenetField F L M N) (D ×ˢ Set.univ) := by
  have hFn : ContDiffOn ℝ n F D := hF.of_le le_self_add
  have hFu : ContDiffOn ℝ n (PseudoEuclidean.coordPartialScalar 0 F) D :=
    contDiffOn_coordPartialScalar hD hF le_rfl 0
  have hFv : ContDiffOn ℝ n (PseudoEuclidean.coordPartialScalar 1 F) D :=
    contDiffOn_coordPartialScalar hD hF le_rfl 1
  have hmaps : Set.MapsTo Prod.fst (D ×ˢ (Set.univ : Set FrameState)) D :=
    fun _ hq ↦ hq.1
  have hF1 : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ F q.1) (D ×ˢ Set.univ) :=
    hFn.comp contDiffOn_fst hmaps
  have hFu1 : ContDiffOn ℝ n
      (fun q : (Fin 2 → ℝ) × FrameState ↦ PseudoEuclidean.coordPartialScalar 0 F q.1)
      (D ×ˢ Set.univ) := hFu.comp contDiffOn_fst hmaps
  have hFv1 : ContDiffOn ℝ n
      (fun q : (Fin 2 → ℝ) × FrameState ↦ PseudoEuclidean.coordPartialScalar 1 F q.1)
      (D ×ˢ Set.univ) := hFv.comp contDiffOn_fst hmaps
  have hL1 : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ L q.1) (D ×ˢ Set.univ) :=
    hL.comp contDiffOn_fst hmaps
  have hM1 : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ M q.1) (D ×ˢ Set.univ) :=
    hM.comp contDiffOn_fst hmaps
  have hN1 : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ N q.1) (D ×ˢ Set.univ) :=
    hN.comp contDiffOn_fst hmaps
  have hX : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ q.2.1) (D ×ˢ Set.univ) :=
    contDiffOn_snd.fst
  have hY : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ q.2.2.1) (D ×ˢ Set.univ) :=
    contDiffOn_snd.snd.fst
  have hl : ContDiffOn ℝ n (fun q : (Fin 2 → ℝ) × FrameState ↦ q.2.2.2) (D ×ˢ Set.univ) :=
    contDiffOn_snd.snd.snd
  have hFne : ∀ q ∈ (D ×ˢ (Set.univ : Set FrameState)), F q.1 ≠ 0 :=
    fun q hq ↦ hF0 q.1 hq.1
  have hU : ContDiffOn ℝ n (frenetU F L M) (D ×ˢ Set.univ) :=
    (((hFu1.div hF1 hFne).smul hX).add (hL1.smul hl)).prodMk
      ((hM1.smul hl).prodMk
        (((hM1.div hF1 hFne).neg.smul hX).sub ((hL1.div hF1 hFne).smul hY)))
  have hV : ContDiffOn ℝ n (frenetV F M N) (D ×ˢ Set.univ) :=
    (hM1.smul hl).prodMk
      ((((hFv1.div hF1 hFne).smul hY).add (hN1.smul hl)).prodMk
        (((hN1.div hF1 hFne).neg.smul hX).sub ((hM1.div hF1 hFne).smul hY)))
  exact fin2PairCLM.contDiff.comp_contDiffOn (hU.prodMk hV)

private lemma hasFDerivAt_frame_of_isIsotropicSurface {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {V : Set (Fin 2 → ℝ)} {F L M N : (Fin 2 → ℝ) → ℝ}
    (hx : IsIsotropicSurfaceOn 2 x V)
    (hF : ∀ p ∈ V, coeffF x p = F p) (hL : ∀ p ∈ V, coeffL x p = L p)
    (hM : ∀ p ∈ V, coeffM x p = M p) (hN : ∀ p ∈ V, coeffN x p = N p)
    {p : Fin 2 → ℝ} (hp : p ∈ V) :
    HasFDerivAt (fun q ↦ (PseudoEuclidean.coordPartial 0 x q,
        PseudoEuclidean.coordPartial 1 x q, unitNormal x q))
      (frenetField F L M N (p, (PseudoEuclidean.coordPartial 0 x p,
        PseudoEuclidean.coordPartial 1 x p, unitNormal x p))) p := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by decide
  have hXdiff : DifferentiableAt ℝ (PseudoEuclidean.coordPartial 0 x) p :=
    ((contDiffOn_coordPartial hx.1 hx.2.1 h12 0).contDiffAt (hx.1.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hYdiff : DifferentiableAt ℝ (PseudoEuclidean.coordPartial 1 x) p :=
    ((contDiffOn_coordPartial hx.1 hx.2.1 h12 1).contDiffAt (hx.1.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hldiff : DifferentiableAt ℝ (unitNormal x) p :=
    ((contDiffOn_unitNormal hx h12).contDiffAt (hx.1.mem_nhds hp)).differentiableAt one_ne_zero
  have hFnhds : coeffF x =ᶠ[𝓝 p] F := Filter.eventually_of_mem (hx.1.mem_nhds hp) hF
  have hFu : PseudoEuclidean.coordPartialScalar 0 (coeffF x) p =
      PseudoEuclidean.coordPartialScalar 0 F p :=
    PseudoEuclidean.coordPartialScalar_congr_of_nhds hFnhds
  have hFv : PseudoEuclidean.coordPartialScalar 1 (coeffF x) p =
      PseudoEuclidean.coordPartialScalar 1 F p :=
    PseudoEuclidean.coordPartialScalar_congr_of_nhds hFnhds
  have hXu : PseudoEuclidean.coordPartial 0 (PseudoEuclidean.coordPartial 0 x) p =
      (PseudoEuclidean.coordPartialScalar 0 F p / F p) • PseudoEuclidean.coordPartial 0 x p +
        L p • unitNormal x p := by
    rw [← PseudoEuclidean.secondPartial_def, frenet_Xu hx le_rfl hp, hF p hp, hL p hp, hFu]
  have hXv : PseudoEuclidean.coordPartial 1 (PseudoEuclidean.coordPartial 0 x) p =
      M p • unitNormal x p := by
    rw [← PseudoEuclidean.secondPartial_def, frenet_Xv hx le_rfl hp, hM p hp]
  have hYu : PseudoEuclidean.coordPartial 0 (PseudoEuclidean.coordPartial 1 x) p =
      M p • unitNormal x p := by
    rw [← PseudoEuclidean.secondPartial_def, frenet_Yu hx le_rfl hp, hM p hp]
  have hYv : PseudoEuclidean.coordPartial 1 (PseudoEuclidean.coordPartial 1 x) p =
      (PseudoEuclidean.coordPartialScalar 1 F p / F p) • PseudoEuclidean.coordPartial 1 x p +
        N p • unitNormal x p := by
    rw [← PseudoEuclidean.secondPartial_def, frenet_Yv hx le_rfl hp, hF p hp, hN p hp, hFv]
  have hlu : PseudoEuclidean.coordPartial 0 (unitNormal x) p =
      -(M p / F p) • PseudoEuclidean.coordPartial 0 x p -
        (L p / F p) • PseudoEuclidean.coordPartial 1 x p := by
    rw [frenet_lu hx le_rfl hp, hF p hp, hL p hp, hM p hp]
  have hlv : PseudoEuclidean.coordPartial 1 (unitNormal x) p =
      -(N p / F p) • PseudoEuclidean.coordPartial 0 x p -
        (M p / F p) • PseudoEuclidean.coordPartial 1 x p := by
    rw [frenet_lv hx le_rfl hp, hF p hp, hM p hp, hN p hp]
  refine (hasFDerivAt_frameState hXdiff hYdiff hldiff).congr_fderiv ?_
  rw [hXu, hXv, hYu, hYv, hlu, hlv]
  rfl

end Helpers

section ForwardAndUniqueness

/-- **Bonnet theorem (forward direction and proper-Lorentz invariance)**: on any open domain `D`,
the first and second fundamental form coefficients `(F, L, M, N)` of a `C^3` isotropic Lorentz
surface solve the Gauss and Codazzi equations, and composing with a proper Lorentz motion yields
another `C^3` isotropic Lorentz surface with the same `(F, L, M, N)`. -/
theorem bonnet_forward_gauss_codazzi {n : WithTop ℕ∞} {x : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {D : Set (Fin 2 → ℝ)} {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hx : IsIsotropicSurfaceOn n x D) (hn : (3 : WithTop ℕ∞) ≤ n)
    (hΦ : IsProperLorentzMotion Φ) :
    SatisfiesGaussEqOn (coeffF x) (coeffL x) (coeffM x) (coeffN x) D ∧
      SatisfiesCodazziEqOn (coeffF x) (coeffL x) (coeffM x) (coeffN x) D ∧
      IsIsotropicSurfaceOn n (Φ ∘ x) D ∧
      ∀ p ∈ D, coeffF (Φ ∘ x) p = coeffF x p ∧ coeffL (Φ ∘ x) p = coeffL x p ∧
        coeffM (Φ ∘ x) p = coeffM x p ∧ coeffN (Φ ∘ x) p = coeffN x p :=
  ⟨satisfiesGaussEqOn_of_isotropic hx hn,
    satisfiesCodazziEqOn_of_isotropic hx hn,
    isIsotropicSurfaceOn_comp_lorentzMotion hx hΦ.isLorentzMotion,
    fun p _ ↦ ⟨coeffF_comp_properLorentzMotion hΦ x p,
      coeffL_comp_properLorentzMotion hΦ x p,
      coeffM_comp_properLorentzMotion hΦ x p,
      coeffN_comp_properLorentzMotion hΦ x p⟩⟩

/-- **Bonnet theorem (uniqueness up to a proper Lorentz motion)**: if two `C^2` isotropic Lorentz
surfaces `x` and `y` on an open preconnected domain `V` share the same fundamental form
coefficients `(F, L, M, N)` on `V`, with `coeffF x` of class `C^2` and `coeffL x`, `coeffM x`,
`coeffN x` of class `C^1` on `V`, then `y` is obtained from `x` by a proper Lorentz motion of
$\mathbb{R}^3_1$. -/
theorem bonnet_unique_proper_lorentzMotion {x y : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {V : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hp₀ : p₀ ∈ V) (hx : IsIsotropicSurfaceOn 2 x V) (hy : IsIsotropicSurfaceOn 2 y V)
    (hFs : ContDiffOn ℝ 2 (coeffF x) V) (hLs : ContDiffOn ℝ 1 (coeffL x) V)
    (hMs : ContDiffOn ℝ 1 (coeffM x) V) (hNs : ContDiffOn ℝ 1 (coeffN x) V)
    (hF : ∀ p ∈ V, coeffF y p = coeffF x p) (hL : ∀ p ∈ V, coeffL y p = coeffL x p)
    (hM : ∀ p ∈ V, coeffM y p = coeffM x p) (hN : ∀ p ∈ V, coeffN y p = coeffN x p) :
    ∃ Φ : (Fin 3 → ℝ) → Fin 3 → ℝ, IsProperLorentzMotion Φ ∧ ∀ p ∈ V, y p = Φ (x p) := by
  have hxTrip : IsIsotropicTriple (coeffF x p₀)
      (PseudoEuclidean.coordPartial 0 x p₀) (PseudoEuclidean.coordPartial 1 x p₀)
      (unitNormal x p₀) := isIsotropicTriple_frame hx.2.2 hp₀
  have hyTrip : IsIsotropicTriple (coeffF x p₀)
      (PseudoEuclidean.coordPartial 0 y p₀) (PseudoEuclidean.coordPartial 1 y p₀)
      (unitNormal y p₀) := by
    rw [← hF p₀ hp₀]
    exact isIsotropicTriple_frame hy.2.2 hp₀
  obtain ⟨A, ⟨hA, hdetA, hAX, hAY, hAl⟩, _⟩ :=
    exists_unique_proper_lorentzLinear_of_isotropicTriple hxTrip hyTrip
  let b : Fin 3 → ℝ := y p₀ - A (x p₀)
  let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ A v + b
  have hΦmap : ∀ v, Φ v = A v + b := fun _ ↦ rfl
  have hΦprop : IsProperLorentzMotion Φ := ⟨A, b, hA, hdetA, hΦmap⟩
  let x₁ : (Fin 2 → ℝ) → Fin 3 → ℝ := Φ ∘ x
  have hx₁ : IsIsotropicSurfaceOn 2 x₁ V :=
    isIsotropicSurfaceOn_comp_lorentzMotion hx hΦprop.isLorentzMotion
  let frame₁ : (Fin 2 → ℝ) → FrameState := fun p ↦
    (PseudoEuclidean.coordPartial 0 x₁ p, PseudoEuclidean.coordPartial 1 x₁ p, unitNormal x₁ p)
  let frame₂ : (Fin 2 → ℝ) → FrameState := fun p ↦
    (PseudoEuclidean.coordPartial 0 y p, PseudoEuclidean.coordPartial 1 y p, unitNormal y p)
  have hfrenetSmooth :
      ContDiffOn ℝ 1 (frenetField (coeffF x) (coeffL x) (coeffM x) (coeffN x)) (V ×ˢ Set.univ) :=
    contDiffOn_frenetField hVo (fun p hp ↦ (hx.2.2 p hp).2.2.ne') hFs hLs hMs hNs
  have hsol₁ : ∀ p ∈ V,
      HasFDerivAt frame₁
        (frenetField (coeffF x) (coeffL x) (coeffM x) (coeffN x) (p, frame₁ p)) p :=
    fun p hp ↦ hasFDerivAt_frame_of_isIsotropicSurface hx₁
      (fun q _ ↦ coeffF_comp_properLorentzMotion hΦprop x q)
      (fun q _ ↦ coeffL_comp_properLorentzMotion hΦprop x q)
      (fun q _ ↦ coeffM_comp_properLorentzMotion hΦprop x q)
      (fun q _ ↦ coeffN_comp_properLorentzMotion hΦprop x q) hp
  have hsol₂ : ∀ p ∈ V,
      HasFDerivAt frame₂
        (frenetField (coeffF x) (coeffL x) (coeffM x) (coeffN x) (p, frame₂ p)) p :=
    fun p hp ↦ hasFDerivAt_frame_of_isIsotropicSurface hy hF hL hM hN hp
  have hinit : frame₁ p₀ = frame₂ p₀ := by
    have hX0 : PseudoEuclidean.coordPartial 0 x₁ p₀ = PseudoEuclidean.coordPartial 0 y p₀ := by
      rw [coordPartial_comp_lorentzLinear 0 hA hΦmap, hAX]
    have hY0 : PseudoEuclidean.coordPartial 1 x₁ p₀ = PseudoEuclidean.coordPartial 1 y p₀ := by
      rw [coordPartial_comp_lorentzLinear 1 hA hΦmap, hAY]
    have hl0 : unitNormal x₁ p₀ = unitNormal y p₀ := by
      rw [unitNormal_comp_lorentzMotion hA hΦmap, hdetA, one_smul, hAl]
    exact Prod.ext hX0 (Prod.ext hY0 hl0)
  have hframeEq : ∀ p ∈ V, frame₁ p = frame₂ p :=
    eqOn_of_hasFDerivAt_on_isPreconnected hVo hVc hp₀ hfrenetSmooth hsol₁ hsol₂ hinit
  have hdiff : DifferentiableOn ℝ (fun p ↦ x₁ p - y p) V :=
    (hx₁.2.1.differentiableOn (by decide)).sub (hy.2.1.differentiableOn (by decide))
  have hfderiv0 : ∀ p ∈ V, fderiv ℝ (fun q ↦ x₁ q - y q) p = 0 := by
    intro p hp
    have hd1 : DifferentiableAt ℝ x₁ p :=
      (hx₁.contDiffAt hp).differentiableAt (by decide)
    have hd2 : DifferentiableAt ℝ y p :=
      (hy.contDiffAt hp).differentiableAt (by decide)
    have hfr := hframeEq p hp
    have hX : PseudoEuclidean.coordPartial 0 x₁ p = PseudoEuclidean.coordPartial 0 y p :=
      congrArg Prod.fst hfr
    have hY : PseudoEuclidean.coordPartial 1 x₁ p = PseudoEuclidean.coordPartial 1 y p :=
      congrArg (Prod.fst ∘ Prod.snd) hfr
    have hdf : HasFDerivAt (fun q ↦ x₁ q - y q) (fderiv ℝ x₁ p - fderiv ℝ y p) p :=
      hd1.hasFDerivAt.sub hd2.hasFDerivAt
    rw [hdf.fderiv]
    ext1 w
    simp only [sub_apply, zero_apply, sub_eq_zero]
    rw [fderiv_fin2_eq hd1 w, fderiv_fin2_eq hd2 w, hX, hY]
  refine ⟨Φ, hΦprop, fun p hp ↦ ?_⟩
  have hconst := eq_const_of_fderiv_eq_zero_on_isPreconnected hVo hVc hdiff hfderiv0 hp hp₀
  have hx₁p₀ : x₁ p₀ = y p₀ := by
    simp only [x₁, Function.comp_apply, Φ, b]
    abel
  have hsub0 : x₁ p - y p = 0 := by
    rw [hconst, hx₁p₀, sub_self]
  exact (sub_eq_zero.mp hsub0).symm

/-- **Bonnet theorem (uniqueness for `C^3`/`C^2` isotropic surfaces)**: if `x` is a `C^n`
(`n ≥ 3`) isotropic surface and `y` is a `C^m` (`m ≥ 2`) isotropic surface on an open
preconnected domain `V` sharing `(F, L, M, N)`, then `y = Φ ∘ x` on `V` for a proper Lorentz
motion `Φ`. -/
theorem bonnet_unique_of_isIsotropicSurface3 {n m : WithTop ℕ∞}
    {x y : (Fin 2 → ℝ) → Fin 3 → ℝ} {V : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hp₀ : p₀ ∈ V)
    (hx : IsIsotropicSurfaceOn n x V) (hn : (3 : WithTop ℕ∞) ≤ n)
    (hy : IsIsotropicSurfaceOn m y V) (hm : (2 : WithTop ℕ∞) ≤ m)
    (hF : ∀ p ∈ V, coeffF y p = coeffF x p) (hL : ∀ p ∈ V, coeffL y p = coeffL x p)
    (hM : ∀ p ∈ V, coeffM y p = coeffM x p) (hN : ∀ p ∈ V, coeffN y p = coeffN x p) :
    ∃ Φ : (Fin 3 → ℝ) → Fin 3 → ℝ, IsProperLorentzMotion Φ ∧ ∀ p ∈ V, y p = Φ (x p) := by
  have h2n : (2 : WithTop ℕ∞) ≤ n := le_trans (by decide) hn
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ n := by
    simpa [show (2 : WithTop ℕ∞) + 1 = 3 from rfl] using hn
  have h12 : (1 : WithTop ℕ∞) + 2 ≤ n := by
    simpa [show (1 : WithTop ℕ∞) + 2 = 3 from rfl] using hn
  exact bonnet_unique_proper_lorentzMotion hVo hVc hp₀ (hx.of_le h2n) (hy.of_le hm)
    (contDiffOn_coeffF hx h21) (contDiffOn_coeffL hx h12) (contDiffOn_coeffM hx h12)
    (contDiffOn_coeffN hx h12) hF hL hM hN

end ForwardAndUniqueness

section Existence

private lemma hasFDerivAt_coeff_smul {a : (Fin 2 → ℝ) → ℝ}
    (π : FrameState →L[ℝ] Fin 3 → ℝ) {p : Fin 2 → ℝ} (Z : FrameState)
    (ha : DifferentiableAt ℝ a p) :
    ∃ K : ((Fin 2 → ℝ) × FrameState) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun q : (Fin 2 → ℝ) × FrameState ↦ a q.1 • π q.2) K (p, Z) ∧
        ∀ (i : Fin 2) (dZ : FrameState),
          K (Pi.single i 1, dZ) =
            PseudoEuclidean.coordPartialScalar i a p • π Z + a p • π dZ := by
  have ha' : HasFDerivAt (fun q : (Fin 2 → ℝ) × FrameState ↦ a q.1)
      ((fderiv ℝ a p).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) FrameState)) (p, Z) :=
    ha.hasFDerivAt.comp (p, Z) hasFDerivAt_fst
  have hπ : HasFDerivAt (fun q : (Fin 2 → ℝ) × FrameState ↦ π q.2)
      (π.comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) FrameState)) (p, Z) :=
    π.hasFDerivAt.comp (p, Z) hasFDerivAt_snd
  refine ⟨_, ha'.smul hπ, fun i dZ ↦ ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    coordPartialScalar_eq_fderiv ha i]
  abel

private lemma isFrobeniusIntegrableAt_frenetField {D : Set (Fin 2 → ℝ)}
    {F L M N : (Fin 2 → ℝ) → ℝ} (hD : IsOpen D) (hFpos : ∀ p ∈ D, 0 < F p)
    (hF : ContDiffOn ℝ 2 F D) (hL : ContDiffOn ℝ 1 L D) (hM : ContDiffOn ℝ 1 M D)
    (hN : ContDiffOn ℝ 1 N D) (hGauss : SatisfiesGaussEqOn F L M N D)
    (hCodazzi : SatisfiesCodazziEqOn F L M N D) {p : Fin 2 → ℝ} (hp : p ∈ D)
    (Z : FrameState) :
    TauCeti.IsFrobeniusIntegrableAt (frenetField F L M N) (p, Z) := by
  rw [isFrobeniusIntegrableAt_fin2_iff]
  have hF0 : F p ≠ 0 := (hFpos p hp).ne'
  have hFAt : ContDiffAt ℝ 2 F p := hF.contDiffAt (hD.mem_nhds hp)
  have hFd : DifferentiableAt ℝ F p := (hFAt.of_le (by decide)).differentiableAt one_ne_zero
  have hFu : DifferentiableAt ℝ (PseudoEuclidean.coordPartialScalar 0 F) p :=
    ((contDiffOn_coordPartialScalar hD hF (by decide) 0).contDiffAt
      (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hFv : DifferentiableAt ℝ (PseudoEuclidean.coordPartialScalar 1 F) p :=
    ((contDiffOn_coordPartialScalar hD hF (by decide) 1).contDiffAt
      (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hLd : DifferentiableAt ℝ L p :=
    (hL.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hMd : DifferentiableAt ℝ M p :=
    (hM.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hNd : DifferentiableAt ℝ N p :=
    (hN.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hF1 : ContDiffOn ℝ 1 F D := hF.of_le (by decide)
  have hFne : ∀ q ∈ D, F q ≠ 0 := fun q hq ↦ (hFpos q hq).ne'
  have hFuF : DifferentiableAt ℝ (fun q ↦ PseudoEuclidean.coordPartialScalar 0 F q / F q) p :=
    (((contDiffOn_coordPartialScalar hD hF (by decide) 0).div hF1 hFne).contDiffAt
      (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hFvF : DifferentiableAt ℝ (fun q ↦ PseudoEuclidean.coordPartialScalar 1 F q / F q) p :=
    (((contDiffOn_coordPartialScalar hD hF (by decide) 1).div hF1 hFne).contDiffAt
      (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hLF : DifferentiableAt ℝ (fun q ↦ L q / F q) p :=
    ((hL.div hF1 hFne).contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hMF : DifferentiableAt ℝ (fun q ↦ M q / F q) p :=
    ((hM.div hF1 hFne).contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hNF : DifferentiableAt ℝ (fun q ↦ N q / F q) p :=
    ((hN.div hF1 hFne).contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hfrenetSmooth :
      ContDiffOn ℝ 1 (frenetField F L M N) (D ×ˢ Set.univ) :=
    contDiffOn_frenetField hD (fun q hq ↦ (hFpos q hq).ne') hF hL hM hN
  have hfrenetDiff : DifferentiableAt ℝ (frenetField F L M N) (p, Z) :=
    (hfrenetSmooth.contDiffAt
      ((hD.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩)).differentiableAt one_ne_zero
  let πX : FrameState →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.fst ℝ _ _
  let πY : FrameState →L[ℝ] Fin 3 → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let πl : FrameState →L[ℝ] Fin 3 → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hMFn : DifferentiableAt ℝ (fun q ↦ -(M q / F q)) p := hMF.neg
  have hNFn : DifferentiableAt ℝ (fun q ↦ -(N q / F q)) p := hNF.neg
  obtain ⟨Ku1, hKu1, eKu1⟩ := hasFDerivAt_coeff_smul πX Z hFuF
  obtain ⟨Ku2, hKu2, eKu2⟩ := hasFDerivAt_coeff_smul πl Z hLd
  obtain ⟨Ku3, hKu3, eKu3⟩ := hasFDerivAt_coeff_smul πl Z hMd
  obtain ⟨Ku4, hKu4, eKu4⟩ := hasFDerivAt_coeff_smul πX Z hMFn
  obtain ⟨Ku5, hKu5, eKu5⟩ := hasFDerivAt_coeff_smul πY Z hLF
  obtain ⟨Kv1, hKv1, eKv1⟩ := hasFDerivAt_coeff_smul πl Z hMd
  obtain ⟨Kv2, hKv2, eKv2⟩ := hasFDerivAt_coeff_smul πY Z hFvF
  obtain ⟨Kv3, hKv3, eKv3⟩ := hasFDerivAt_coeff_smul πl Z hNd
  obtain ⟨Kv4, hKv4, eKv4⟩ := hasFDerivAt_coeff_smul πX Z hNFn
  obtain ⟨Kv5, hKv5, eKv5⟩ := hasFDerivAt_coeff_smul πY Z hMF
  have hDU : HasFDerivAt (frenetU F L M) ((Ku1 + Ku2).prod (Ku3.prod (Ku4 - Ku5))) (p, Z) :=
    (hKu1.add hKu2).prodMk (hKu3.prodMk (hKu4.sub hKu5))
  have hDV : HasFDerivAt (frenetV F M N) (Kv1.prod ((Kv2 + Kv3).prod (Kv4 - Kv5))) (p, Z) :=
    hKv1.prodMk ((hKv2.add hKv3).prodMk (hKv4.sub hKv5))
  have hLhs :
      fderiv ℝ (frenetField F L M N) (p, Z)
          (Pi.single 0 1, frenetField F L M N (p, Z) (Pi.single 0 1)) (Pi.single 1 1) =
        ((Kv1.prod ((Kv2 + Kv3).prod (Kv4 - Kv5))))
          (Pi.single 0 1, frenetU F L M (p, Z)) := by
    have hev := (hfrenetDiff.hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single 1 1) (p, Z))).fderiv
    have hfun : (fun q ↦ frenetField F L M N q (Pi.single 1 1)) = frenetV F M N :=
      funext (frenetField_single_one F L M N)
    rw [hfun, hDV.fderiv] at hev
    simp only [ContinuousLinearMap.comp_zero, zero_add] at hev
    have hev' := congrFun (congrArg DFunLike.coe hev) (Pi.single 0 1, frenetU F L M (p, Z))
    rw [ContinuousLinearMap.flip_apply] at hev'
    rw [frenetField_single_zero, ← hev']
  have hRhs :
      fderiv ℝ (frenetField F L M N) (p, Z)
          (Pi.single 1 1, frenetField F L M N (p, Z) (Pi.single 1 1)) (Pi.single 0 1) =
        ((Ku1 + Ku2).prod (Ku3.prod (Ku4 - Ku5)))
          (Pi.single 1 1, frenetV F M N (p, Z)) := by
    have hev := (hfrenetDiff.hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single 0 1) (p, Z))).fderiv
    have hfun : (fun q ↦ frenetField F L M N q (Pi.single 0 1)) = frenetU F L M :=
      funext (frenetField_single_zero F L M N)
    rw [hfun, hDU.fderiv] at hev
    simp only [ContinuousLinearMap.comp_zero, zero_add] at hev
    have hev' := congrFun (congrArg DFunLike.coe hev) (Pi.single 1 1, frenetV F M N (p, Z))
    rw [ContinuousLinearMap.flip_apply] at hev'
    rw [frenetField_single_one, ← hev']
  rw [hLhs, hRhs]
  have hGau := hGauss p hp
  have ⟨hCod1, hCod2⟩ := hCodazzi p hp
  have hFuv_comm :
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 1 F) p =
        PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p :=
    coordPartialScalar_comm hFAt 0 1
  have hFuF_v :
      PseudoEuclidean.coordPartialScalar 1
          (fun q ↦ PseudoEuclidean.coordPartialScalar 0 F q / F q) p =
        (PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 0 F) p * F p -
          PseudoEuclidean.coordPartialScalar 0 F p * PseudoEuclidean.coordPartialScalar 1 F p) /
          F p ^ 2 :=
    coordPartialScalar_div_at hFu hFd hF0 1
  have hFvF_u :
      PseudoEuclidean.coordPartialScalar 0
          (fun q ↦ PseudoEuclidean.coordPartialScalar 1 F q / F q) p =
        (PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 1 F) p * F p -
          PseudoEuclidean.coordPartialScalar 1 F p * PseudoEuclidean.coordPartialScalar 0 F p) /
          F p ^ 2 :=
    coordPartialScalar_div_at hFv hFd hF0 0
  have hLF_v :
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ L q / F q) p =
        (PseudoEuclidean.coordPartialScalar 1 L p * F p -
          L p * PseudoEuclidean.coordPartialScalar 1 F p) / F p ^ 2 :=
    coordPartialScalar_div_at hLd hFd hF0 1
  have hMF_u :
      PseudoEuclidean.coordPartialScalar 0 (fun q ↦ M q / F q) p =
        (PseudoEuclidean.coordPartialScalar 0 M p * F p -
          M p * PseudoEuclidean.coordPartialScalar 0 F p) / F p ^ 2 :=
    coordPartialScalar_div_at hMd hFd hF0 0
  have hMF_v :
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ M q / F q) p =
        (PseudoEuclidean.coordPartialScalar 1 M p * F p -
          M p * PseudoEuclidean.coordPartialScalar 1 F p) / F p ^ 2 :=
    coordPartialScalar_div_at hMd hFd hF0 1
  have hNF_u :
      PseudoEuclidean.coordPartialScalar 0 (fun q ↦ N q / F q) p =
        (PseudoEuclidean.coordPartialScalar 0 N p * F p -
          N p * PseudoEuclidean.coordPartialScalar 0 F p) / F p ^ 2 :=
    coordPartialScalar_div_at hNd hFd hF0 0
  simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply]
  rw [eKu1, eKu2, eKu3, eKu4, eKu5, eKv1, eKv2, eKv3, eKv4, eKv5]
  simp only [πX, πY, πl, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', frenetU, frenetV, PseudoEuclidean.coordPartialScalar_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFuF_v]
    rw [hMF_u] at hCod1
    field_simp [hF0] at hGau hCod1 ⊢
    linear_combination -hGau * Z.1 i - F p * hCod1 * Z.2.2 i
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFvF_u, hFuv_comm]
    rw [hMF_v] at hCod2
    field_simp [hF0] at hGau hCod2 ⊢
    linear_combination hGau * Z.2.1 i + F p * hCod2 * Z.2.2 i
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hNF_u, hLF_v]
    field_simp [hF0] at hCod1 hCod2 ⊢
    linear_combination -F p * hCod2 * Z.1 i + F p * hCod1 * Z.2.1 i

private noncomputable def defectU (F L M : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × (Fin 6 → ℝ)) : Fin 6 → ℝ :=
  let p := q.1
  let d := q.2
  let fu := PseudoEuclidean.coordPartialScalar 0 F p / F p
  let lf := L p / F p
  let mf := M p / F p
  ![2 * fu * d 0 + 2 * L p * d 3,
    2 * M p * d 4,
    fu * d 2 + M p * d 3 + L p * d 4,
    -mf * d 0 - lf * d 2 + fu * d 3 + L p * d 5,
    -lf * d 1 - mf * d 2 + M p * d 5,
    -2 * mf * d 3 - 2 * lf * d 4]

private noncomputable def defectV (F M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × (Fin 6 → ℝ)) : Fin 6 → ℝ :=
  let p := q.1
  let d := q.2
  let fv := PseudoEuclidean.coordPartialScalar 1 F p / F p
  let mf := M p / F p
  let nf := N p / F p
  ![2 * M p * d 3,
    2 * fv * d 1 + 2 * N p * d 4,
    fv * d 2 + N p * d 3 + M p * d 4,
    -nf * d 0 - mf * d 2 + M p * d 5,
    -mf * d 1 - nf * d 2 + fv * d 4 + N p * d 5,
    -2 * nf * d 3 - 2 * mf * d 4]

private noncomputable def defectField (F L M N : (Fin 2 → ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × (Fin 6 → ℝ)) : (Fin 2 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  fin2PairCLM (defectU F L M q, defectV F M N q)

private lemma defectField_zero (F L M N : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) :
    defectField F L M N (p, 0) = 0 := by
  ext w j
  have hU : defectU F L M (p, 0) = 0 := by ext i; fin_cases i <;> simp [defectU]
  have hV : defectV F M N (p, 0) = 0 := by ext i; fin_cases i <;> simp [defectV]
  rw [defectField, hU, hV, fin2PairCLM_apply]
  simp

private lemma contDiffOn_defectField {D : Set (Fin 2 → ℝ)} {F L M N : (Fin 2 → ℝ) → ℝ}
    (hD : IsOpen D) (hF0 : ∀ p ∈ D, F p ≠ 0)
    (hF : ContDiffOn ℝ 2 F D) (hL : ContDiffOn ℝ 1 L D)
    (hM : ContDiffOn ℝ 1 M D) (hN : ContDiffOn ℝ 1 N D) :
    ContDiffOn ℝ 1 (defectField F L M N) (D ×ˢ Set.univ) := by
  have hmaps : Set.MapsTo Prod.fst (D ×ˢ (Set.univ : Set (Fin 6 → ℝ))) D :=
    fun _ hq ↦ hq.1
  have hFne : ∀ q ∈ (D ×ˢ (Set.univ : Set (Fin 6 → ℝ))), F q.1 ≠ 0 :=
    fun q hq ↦ hF0 q.1 hq.1
  have hF1 : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ F q.1) (D ×ˢ Set.univ) :=
    (hF.of_le (by decide)).comp contDiffOn_fst hmaps
  have hFu1 : ContDiffOn ℝ 1
      (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ PseudoEuclidean.coordPartialScalar 0 F q.1 / F q.1)
      (D ×ˢ Set.univ) :=
    ((contDiffOn_coordPartialScalar hD hF (by decide) 0).comp contDiffOn_fst hmaps).div hF1 hFne
  have hFv1 : ContDiffOn ℝ 1
      (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ PseudoEuclidean.coordPartialScalar 1 F q.1 / F q.1)
      (D ×ˢ Set.univ) :=
    ((contDiffOn_coordPartialScalar hD hF (by decide) 1).comp contDiffOn_fst hmaps).div hF1 hFne
  have hL1 : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ L q.1) (D ×ˢ Set.univ) :=
    hL.comp contDiffOn_fst hmaps
  have hM1 : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ M q.1) (D ×ˢ Set.univ) :=
    hM.comp contDiffOn_fst hmaps
  have hN1 : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ N q.1) (D ×ˢ Set.univ) :=
    hN.comp contDiffOn_fst hmaps
  have hLF : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ L q.1 / F q.1) (D ×ˢ Set.univ) :=
    hL1.div hF1 hFne
  have hMF : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ M q.1 / F q.1) (D ×ˢ Set.univ) :=
    hM1.div hF1 hFne
  have hNF : ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ N q.1 / F q.1) (D ×ˢ Set.univ) :=
    hN1.div hF1 hFne
  have hd (j : Fin 6) :
      ContDiffOn ℝ 1 (fun q : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ q.2 j) (D ×ˢ Set.univ) :=
    (ContinuousLinearMap.proj j : (Fin 6 → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn contDiffOn_snd
  have hU : ContDiffOn ℝ 1 (defectU F L M) (D ×ˢ Set.univ) := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((contDiffOn_const.mul hFu1).mul (hd 0)).add ((contDiffOn_const.mul hL1).mul (hd 3))
    · exact (contDiffOn_const.mul hM1).mul (hd 4)
    · exact ((hFu1.mul (hd 2)).add (hM1.mul (hd 3))).add (hL1.mul (hd 4))
    · exact (((hMF.neg.mul (hd 0)).sub (hLF.mul (hd 2))).add (hFu1.mul (hd 3))).add
        (hL1.mul (hd 5))
    · exact ((hLF.neg.mul (hd 1)).sub (hMF.mul (hd 2))).add (hM1.mul (hd 5))
    · exact ((contDiffOn_const (c := (-2 : ℝ))).mul hMF).mul (hd 3) |>.sub
        ((contDiffOn_const (c := (2 : ℝ))).mul hLF |>.mul (hd 4))
  have hV : ContDiffOn ℝ 1 (defectV F M N) (D ×ˢ Set.univ) := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiffOn_const.mul hM1).mul (hd 3)
    · exact ((contDiffOn_const.mul hFv1).mul (hd 1)).add ((contDiffOn_const.mul hN1).mul (hd 4))
    · exact ((hFv1.mul (hd 2)).add (hN1.mul (hd 3))).add (hM1.mul (hd 4))
    · exact (((hNF.neg.mul (hd 0)).sub (hMF.mul (hd 2))).add (hM1.mul (hd 5)))
    · exact (((hMF.neg.mul (hd 1)).sub (hNF.mul (hd 2))).add (hFv1.mul (hd 4))).add
        (hN1.mul (hd 5))
    · exact ((contDiffOn_const (c := (-2 : ℝ))).mul hNF).mul (hd 3) |>.sub
        ((contDiffOn_const (c := (2 : ℝ))).mul hMF |>.mul (hd 4))
  exact fin2PairCLM.contDiff.comp_contDiffOn (hU.prodMk hV)

private lemma fin6_vec_zero {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 0 = a₀ := rfl

private lemma fin6_vec_one {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 1 = a₁ := rfl

private lemma fin6_vec_two {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 2 = a₂ := rfl

private lemma fin6_vec_three {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 3 = a₃ := rfl

private lemma fin6_vec_four {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 4 = a₄ := rfl

private lemma fin6_vec_five {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 5 = a₅ := rfl

private lemma isIsotropicTriple_of_frenet_solution {B : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ}
    {F L M N : (Fin 2 → ℝ) → ℝ} {Z : (Fin 2 → ℝ) → FrameState}
    (hBopen : IsOpen B) (hBpre : IsPreconnected B) (hp₀ : p₀ ∈ B)
    (hFpos : ∀ p ∈ B, 0 < F p) (hF : ContDiffOn ℝ 2 F B) (hL : ContDiffOn ℝ 1 L B)
    (hM : ContDiffOn ℝ 1 M B) (hN : ContDiffOn ℝ 1 N B)
    (hZ : ∀ p ∈ B, HasFDerivAt Z (frenetField F L M N (p, Z p)) p)
    (hZ₀ : Z p₀ = (![1, 0, 1], ![-(F p₀) / 2, 0, F p₀ / 2], ![0, -1, 0])) :
    ∀ p ∈ B, IsIsotropicTriple (F p) (Z p).1 (Z p).2.1 (Z p).2.2 := by
  let X : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).1
  let Y : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).2.1
  let l : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).2.2
  let δ : (Fin 2 → ℝ) → Fin 6 → ℝ := fun p ↦
    ![r31Inner (X p) (X p), r31Inner (Y p) (Y p), r31Inner (X p) (Y p) - F p,
      r31Inner (X p) (l p), r31Inner (Y p) (l p), r31Inner (l p) (l p) - 1]
  have hdefSmooth : ContDiffOn ℝ 1 (defectField F L M N) (B ×ˢ Set.univ) :=
    contDiffOn_defectField hBopen (fun p hp ↦ (hFpos p hp).ne') hF hL hM hN
  have hδ0 : δ p₀ = 0 := by
    have hX0 : X p₀ = ![1, 0, 1] := congrArg Prod.fst hZ₀
    have hY0 : Y p₀ = ![-(F p₀) / 2, 0, F p₀ / 2] := congrArg (Prod.fst ∘ Prod.snd) hZ₀
    have hl0 : l p₀ = ![0, -1, 0] := congrArg (Prod.snd ∘ Prod.snd) hZ₀
    ext i
    fin_cases i <;> simp [δ, hX0, hY0, hl0]
    all_goals ring
  have hδsol : ∀ p ∈ B, HasFDerivAt δ (defectField F L M N (p, δ p)) p := by
    intro p hp
    have hZp := hZ p hp
    have hXp : DifferentiableAt ℝ X p := hZp.differentiableAt.fst
    have hYp : DifferentiableAt ℝ Y p := hZp.differentiableAt.snd.fst
    have hlp : DifferentiableAt ℝ l p := hZp.differentiableAt.snd.snd
    have hFp : DifferentiableAt ℝ F p :=
      ((hF.contDiffAt (hBopen.mem_nhds hp)).of_le (by decide)).differentiableAt one_ne_zero
    have hXu : PseudoEuclidean.coordPartial 0 X p =
        (PseudoEuclidean.coordPartialScalar 0 F p / F p) • X p + L p • l p := by
      rw [coordPartial_fst_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    have hXv : PseudoEuclidean.coordPartial 1 X p = M p • l p := by
      rw [coordPartial_fst_of_hasFDerivAt hZp 1, frenetField_single_one]
      rfl
    have hYu : PseudoEuclidean.coordPartial 0 Y p = M p • l p := by
      rw [coordPartial_snd_fst_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    have hYv : PseudoEuclidean.coordPartial 1 Y p =
        (PseudoEuclidean.coordPartialScalar 1 F p / F p) • Y p + N p • l p := by
      rw [coordPartial_snd_fst_of_hasFDerivAt hZp 1, frenetField_single_one]
      rfl
    have hlu : PseudoEuclidean.coordPartial 0 l p =
        -(M p / F p) • X p - (L p / F p) • Y p := by
      rw [coordPartial_snd_snd_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    have hlv : PseudoEuclidean.coordPartial 1 l p =
        -(N p / F p) • X p - (M p / F p) • Y p := by
      rw [coordPartial_snd_snd_of_hasFDerivAt hZp 1, frenetField_single_one]
      rfl
    have hδdiff : DifferentiableAt ℝ δ p := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact (hasFDerivAt_r31Inner hXp.hasFDerivAt hXp.hasFDerivAt).differentiableAt
      · exact (hasFDerivAt_r31Inner hYp.hasFDerivAt hYp.hasFDerivAt).differentiableAt
      · exact ((hasFDerivAt_r31Inner hXp.hasFDerivAt hYp.hasFDerivAt).sub
          hFp.hasFDerivAt).differentiableAt
      · exact (hasFDerivAt_r31Inner hXp.hasFDerivAt hlp.hasFDerivAt).differentiableAt
      · exact (hasFDerivAt_r31Inner hYp.hasFDerivAt hlp.hasFDerivAt).differentiableAt
      · exact ((hasFDerivAt_r31Inner hlp.hasFDerivAt hlp.hasFDerivAt).sub
          (hasFDerivAt_const 1 p)).differentiableAt
    refine hδdiff.hasFDerivAt.congr_fderiv ?_
    ext w j
    rw [fderiv_fin2_apply δ p w, defectField, fin2PairCLM_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcoord (k : Fin 2) (m : Fin 6) :
        fderiv ℝ δ p (Pi.single k 1) m =
          PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q m) p := by
      have hdm : DifferentiableAt ℝ (fun q ↦ δ q m) p :=
        ((ContinuousLinearMap.proj m : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p
          hδdiff.hasFDerivAt).differentiableAt
      have hfd := ((ContinuousLinearMap.proj m : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p
        hδdiff.hasFDerivAt).fderiv
      have hev := congrFun (congrArg DFunLike.coe hfd) (Pi.single k 1)
      rw [coordPartialScalar_eq_fderiv hdm k]
      exact hev.symm
    rw [hcoord 0 j, hcoord 1 j]
    have hF0 : F p ≠ 0 := (hFpos p hp).ne'
    have hXsl (k : Fin 2) := differentiableAt_slice hXp k
    have hYsl (k : Fin 2) := differentiableAt_slice hYp k
    have hlsl (k : Fin 2) := differentiableAt_slice hlp k
    have hFsl (k : Fin 2) := differentiableAt_slice hFp k
    have hd0 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 0) p =
        r31Inner (PseudoEuclidean.coordPartial k X p) (X p) +
          r31Inner (X p) (PseudoEuclidean.coordPartial k X p) :=
      coordPartialScalar_r31Inner k (hXsl k) (hXsl k)
    have hd1 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 1) p =
        r31Inner (PseudoEuclidean.coordPartial k Y p) (Y p) +
          r31Inner (Y p) (PseudoEuclidean.coordPartial k Y p) :=
      coordPartialScalar_r31Inner k (hYsl k) (hYsl k)
    have hd2 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 2) p =
        r31Inner (PseudoEuclidean.coordPartial k X p) (Y p) +
          r31Inner (X p) (PseudoEuclidean.coordPartial k Y p) -
          PseudoEuclidean.coordPartialScalar k F p := by
      have hXYd : DifferentiableAt ℝ (fun t ↦ r31Inner (X (Function.update p k t))
          (Y (Function.update p k t))) (p k) :=
        (hasDerivAt_r31Inner (hXsl k).hasDerivAt (hYsl k).hasDerivAt).differentiableAt
      rw [show (fun q ↦ δ q 2) = fun q ↦ r31Inner (X q) (Y q) - F q from rfl]
      rw [PseudoEuclidean.coordPartialScalar_sub hXYd (hFsl k),
        coordPartialScalar_r31Inner k (hXsl k) (hYsl k)]
    have hd3 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 3) p =
        r31Inner (PseudoEuclidean.coordPartial k X p) (l p) +
          r31Inner (X p) (PseudoEuclidean.coordPartial k l p) :=
      coordPartialScalar_r31Inner k (hXsl k) (hlsl k)
    have hd4 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 4) p =
        r31Inner (PseudoEuclidean.coordPartial k Y p) (l p) +
          r31Inner (Y p) (PseudoEuclidean.coordPartial k l p) :=
      coordPartialScalar_r31Inner k (hYsl k) (hlsl k)
    have hd5 (k : Fin 2) : PseudoEuclidean.coordPartialScalar k (fun q ↦ δ q 5) p =
        r31Inner (PseudoEuclidean.coordPartial k l p) (l p) +
          r31Inner (l p) (PseudoEuclidean.coordPartial k l p) := by
      have hlld : DifferentiableAt ℝ (fun t ↦ r31Inner (l (Function.update p k t))
          (l (Function.update p k t))) (p k) :=
        (hasDerivAt_r31Inner (hlsl k).hasDerivAt (hlsl k).hasDerivAt).differentiableAt
      rw [show (fun q ↦ δ q 5) = fun q ↦ r31Inner (l q) (l q) - 1 from rfl]
      rw [PseudoEuclidean.coordPartialScalar_sub hlld (differentiableAt_const _),
        PseudoEuclidean.coordPartialScalar_const, sub_zero,
        coordPartialScalar_r31Inner k (hlsl k) (hlsl k)]
    match j with
    | 0 =>
      rw [hd0 0, hd0 1, hXu, hXv]
      simp only [defectU, defectV, δ, fin6_vec_zero, fin6_vec_three, r31Inner_add_left,
        r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right, r31Inner_comm (l p)]
      ring
    | 1 =>
      rw [hd1 0, hd1 1, hYu, hYv]
      simp only [defectU, defectV, δ, fin6_vec_one, fin6_vec_four, r31Inner_add_left,
        r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right, r31Inner_comm (l p)]
      ring
    | 2 =>
      rw [hd2 0, hd2 1, hXu, hXv, hYu, hYv]
      simp only [defectU, defectV, δ, fin6_vec_two, fin6_vec_three, fin6_vec_four,
        r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
        r31Inner_comm (l p) (Y p)]
      field_simp [hF0]
      ring
    | 3 =>
      rw [hd3 0, hd3 1, hXu, hXv, hlu, hlv]
      simp only [defectU, defectV, δ, fin6_vec_zero, fin6_vec_two, fin6_vec_three, fin6_vec_five,
        r31Inner_add_left, r31Inner_sub_right, r31Inner_smul_left, r31Inner_smul_right]
      field_simp [hF0]
      ring
    | 4 =>
      rw [hd4 0, hd4 1, hYu, hYv, hlu, hlv]
      simp only [defectU, defectV, δ, fin6_vec_one, fin6_vec_two, fin6_vec_four, fin6_vec_five,
        r31Inner_add_left, r31Inner_sub_right, r31Inner_smul_left, r31Inner_smul_right,
        r31Inner_comm (Y p) (X p)]
      field_simp [hF0]
      ring
    | 5 =>
      rw [hd5 0, hd5 1, hlu, hlv]
      simp only [defectU, defectV, δ, fin6_vec_three, fin6_vec_four, fin6_vec_five,
        r31Inner_sub_left, r31Inner_smul_left, r31Inner_comm (l p)]
      ring
  have hzeroSol : ∀ p ∈ B,
      HasFDerivAt (fun _ : Fin 2 → ℝ ↦ (0 : Fin 6 → ℝ)) (defectField F L M N (p, 0)) p := by
    intro p _
    rw [defectField_zero]
    exact hasFDerivAt_const 0 p
  have hδeq0 : ∀ p ∈ B, δ p = 0 :=
    eqOn_of_hasFDerivAt_on_isPreconnected hBopen hBpre hp₀ hdefSmooth hδsol hzeroSol hδ0
  have hgram : ∀ p ∈ B, Matrix.det ![X p, Y p, l p] ^ 2 = F p ^ 2 := by
    intro p hp
    have hdp := hδeq0 p hp
    have hXX : r31Inner (X p) (X p) = 0 := congrFun hdp 0
    have hYY : r31Inner (Y p) (Y p) = 0 := congrFun hdp 1
    have hXY : r31Inner (X p) (Y p) = F p := sub_eq_zero.mp (congrFun hdp 2)
    have hXl : r31Inner (X p) (l p) = 0 := congrFun hdp 3
    have hYl : r31Inner (Y p) (l p) = 0 := congrFun hdp 4
    have hll : r31Inner (l p) (l p) = 1 := sub_eq_zero.mp (congrFun hdp 5)
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![X p, Y p, l p]
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal minkowskiR31Sign
    have hAJAt : A * J * Aᵀ = ![![0, F p, 0], ![F p, 0, 0], ![0, 0, 1]] := by
      ext i j
      simp only [A, J, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hentry :
          (∑ k : Fin 3, ![X p, Y p, l p] i k * minkowskiR31Sign k * ![X p, Y p, l p] j k) =
            r31Inner (![X p, Y p, l p] i) (![X p, Y p, l p] j) := by
        rw [Fin.sum_univ_three, r31Inner_apply]
        simp only [minkowskiR31Sign_zero, minkowskiR31Sign_one, minkowskiR31Sign_two]
        ring
      rw [hentry]
      fin_cases i <;> fin_cases j <;> dsimp only
      · exact hXX
      · exact hXY
      · exact hXl
      · rw [r31Inner_comm]; exact hXY
      · exact hYY
      · exact hYl
      · rw [r31Inner_comm]; exact hXl
      · rw [r31Inner_comm]; exact hYl
      · exact hll
    have hdetJ : J.det = -1 := by
      rw [Matrix.det_diagonal, prod_minkowskiR31Sign]
    have hdetRHS : Matrix.det ![![0, F p, 0], ![F p, 0, 0], ![0, 0, 1]] = -(F p ^ 2) := by
      rw [Matrix.det_fin_three (![![0, F p, 0], ![F p, 0, 0], ![0, 0, 1]] :
        Matrix (Fin 3) (Fin 3) ℝ)]
      simp
      ring
    have hdetLHS := congr_arg Matrix.det hAJAt
    rw [Matrix.det_mul, Matrix.det_mul, hdetJ, Matrix.det_transpose, hdetRHS] at hdetLHS
    calc
      A.det ^ 2 = -(A.det * -1 * A.det) := by ring
      _ = F p ^ 2 := by linarith
  let φ : (Fin 2 → ℝ) → ℝ := fun p ↦ Matrix.det ![X p, Y p, l p] / F p
  have hφcont : ContinuousOn φ B := by
    have hXc : ContinuousOn X B := fun p hp ↦ (hZ p hp).continuousAt.fst.continuousWithinAt
    have hYc : ContinuousOn Y B := fun p hp ↦ (hZ p hp).continuousAt.snd.fst.continuousWithinAt
    have hlc : ContinuousOn l B := fun p hp ↦ (hZ p hp).continuousAt.snd.snd.continuousWithinAt
    have hFc : ContinuousOn F B := hF.continuousOn
    have hXc_coord (j : Fin 3) : ContinuousOn (fun p ↦ X p j) B :=
      (continuous_apply j).comp_continuousOn hXc
    have hYc_coord (j : Fin 3) : ContinuousOn (fun p ↦ Y p j) B :=
      (continuous_apply j).comp_continuousOn hYc
    have hlc_coord (j : Fin 3) : ContinuousOn (fun p ↦ l p j) B :=
      (continuous_apply j).comp_continuousOn hlc
    have hdet_eq : (fun p ↦ Matrix.det ![X p, Y p, l p]) = fun p ↦
        X p 0 * Y p 1 * l p 2 - X p 0 * Y p 2 * l p 1 - X p 1 * Y p 0 * l p 2 +
          X p 1 * Y p 2 * l p 0 + X p 2 * Y p 0 * l p 1 - X p 2 * Y p 1 * l p 0 := by
      funext p
      rw [Matrix.det_fin_three (![X p, Y p, l p] : Matrix (Fin 3) (Fin 3) ℝ)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    have hdetCont : ContinuousOn (fun p ↦ Matrix.det ![X p, Y p, l p]) B := by
      rw [hdet_eq]
      exact (((((hXc_coord 0).mul (hYc_coord 1)).mul (hlc_coord 2)).sub
        (((hXc_coord 0).mul (hYc_coord 2)).mul (hlc_coord 1))).sub
        (((hXc_coord 1).mul (hYc_coord 0)).mul (hlc_coord 2))).add
        (((hXc_coord 1).mul (hYc_coord 2)).mul (hlc_coord 0)) |>.add
        (((hXc_coord 2).mul (hYc_coord 0)).mul (hlc_coord 1)) |>.sub
        (((hXc_coord 2).mul (hYc_coord 1)).mul (hlc_coord 0))
    exact hdetCont.div hFc fun p hp ↦ (hFpos p hp).ne'
  have hφpm : ∀ p ∈ B, φ p = 1 ∨ φ p = -1 := by
    intro p hp
    have hsq := hgram p hp
    have hF0 : F p ≠ 0 := (hFpos p hp).ne'
    have hφsq : φ p ^ 2 = 1 := by
      simp only [φ, div_pow, hsq, div_self (pow_ne_zero 2 hF0)]
    exact sq_eq_one_iff.mp hφsq
  let Upos : Set (Fin 2 → ℝ) := {p ∈ B | 0 < φ p}
  let Uneg : Set (Fin 2 → ℝ) := {p ∈ B | φ p < 0}
  have hUpos : IsOpen Upos := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqB, hq⟩
    have hca : ContinuousAt φ q := hφcont.continuousAt (hBopen.mem_nhds hqB)
    exact Filter.inter_mem (hBopen.mem_nhds hqB) (hca.eventually (Ioi_mem_nhds hq))
  have hUneg : IsOpen Uneg := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqB, hq⟩
    have hca : ContinuousAt φ q := hφcont.continuousAt (hBopen.mem_nhds hqB)
    exact Filter.inter_mem (hBopen.mem_nhds hqB) (hca.eventually (Iio_mem_nhds hq))
  have hsub : B ⊆ Upos ∪ Uneg := fun p hp ↦ by
    rcases hφpm p hp with h1 | h1
    · exact Or.inl ⟨hp, by linarith⟩
    · exact Or.inr ⟨hp, by linarith⟩
  have hφ₀ : 0 < φ p₀ := by
    have hstd := stdIsotropicTriple (F p₀) (hFpos p₀ hp₀)
    have hX0 : X p₀ = ![1, 0, 1] := congrArg Prod.fst hZ₀
    have hY0 : Y p₀ = ![-(F p₀) / 2, 0, F p₀ / 2] := congrArg (Prod.fst ∘ Prod.snd) hZ₀
    have hl0 : l p₀ = ![0, -1, 0] := congrArg (Prod.snd ∘ Prod.snd) hZ₀
    have hdet0 : Matrix.det ![X p₀, Y p₀, l p₀] = F p₀ := by
      rw [hX0, hY0, hl0]
      exact hstd.2.2.2.2.2.2.2
    simp only [φ, hdet0, div_self (hFpos p₀ hp₀).ne']
    norm_num
  have hdetEq : ∀ p ∈ B, Matrix.det ![X p, Y p, l p] = F p := by
    intro p hp
    have hpos : 0 < φ p := by
      by_contra hnpos
      have hneg : φ p < 0 := by
        rcases hφpm p hp with h1 | h1 <;> linarith
      obtain ⟨q, _, ⟨_, hq1⟩, ⟨_, hq2⟩⟩ :=
        hBpre Upos Uneg hUpos hUneg hsub ⟨p₀, hp₀, hp₀, hφ₀⟩ ⟨p, hp, hp, hneg⟩
      linarith
    have h1 : φ p = 1 := by
      rcases hφpm p hp with h1 | h1
      · exact h1
      · linarith
    exact (div_eq_one_iff_eq (hFpos p hp).ne').mp h1
  intro p hp
  have hdp := hδeq0 p hp
  exact ⟨hFpos p hp, congrFun hdp 0, congrFun hdp 1, sub_eq_zero.mp (congrFun hdp 2),
    congrFun hdp 3, congrFun hdp 4, sub_eq_zero.mp (congrFun hdp 5), hdetEq p hp⟩

private noncomputable def tangentPairField (X Y : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (q : (Fin 2 → ℝ) × (Fin 3 → ℝ)) : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  fin2PairCLM (X q.1, Y q.1)

private lemma contDiffOn_tangentPairField {n : WithTop ℕ∞} {B : Set (Fin 2 → ℝ)}
    {X Y : (Fin 2 → ℝ) → Fin 3 → ℝ} (hX : ContDiffOn ℝ n X B) (hY : ContDiffOn ℝ n Y B) :
    ContDiffOn ℝ n (tangentPairField X Y) (B ×ˢ Set.univ) := by
  have hmaps : Set.MapsTo Prod.fst (B ×ˢ (Set.univ : Set (Fin 3 → ℝ))) B := fun _ hq ↦ hq.1
  exact (fin2PairCLM (E := Fin 3 → ℝ)).contDiff.comp_contDiffOn
    ((hX.comp contDiffOn_fst hmaps).prodMk (hY.comp contDiffOn_fst hmaps))

private lemma isFrobeniusIntegrableAt_tangentPairField {B : Set (Fin 2 → ℝ)}
    {X Y : (Fin 2 → ℝ) → Fin 3 → ℝ} (hB : IsOpen B)
    (hX : ContDiffOn ℝ 1 X B) (hY : ContDiffOn ℝ 1 Y B)
    (hsym : ∀ p ∈ B, PseudoEuclidean.coordPartial 1 X p = PseudoEuclidean.coordPartial 0 Y p)
    {p : Fin 2 → ℝ} (hp : p ∈ B) (v : Fin 3 → ℝ) :
    TauCeti.IsFrobeniusIntegrableAt (tangentPairField X Y) (p, v) := by
  rw [isFrobeniusIntegrableAt_fin2_iff]
  have hf : DifferentiableAt ℝ (tangentPairField X Y) (p, v) :=
    ((contDiffOn_tangentPairField hX hY).contDiffAt
      ((hB.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩)).differentiableAt one_ne_zero
  have hXd : DifferentiableAt ℝ X p :=
    (hX.contDiffAt (hB.mem_nhds hp)).differentiableAt one_ne_zero
  have hYd : DifferentiableAt ℝ Y p :=
    (hY.contDiffAt (hB.mem_nhds hp)).differentiableAt one_ne_zero
  have hLhs :
      fderiv ℝ (tangentPairField X Y) (p, v)
          (Pi.single 0 1, tangentPairField X Y (p, v) (Pi.single 0 1)) (Pi.single 1 1) =
        PseudoEuclidean.coordPartial 0 Y p := by
    have hev := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single 1 1) (p, v))).fderiv
    have hfun : (fun q : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ tangentPairField X Y q (Pi.single 1 1)) =
        fun q ↦ Y q.1 := funext fun q ↦ fin2PairCLM_single_one _ _
    have hYd' : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ Y q.1)
        ((fderiv ℝ Y p).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))) (p, v) :=
      hYd.hasFDerivAt.comp (p, v) hasFDerivAt_fst
    rw [hfun, hYd'.fderiv] at hev
    simp only [ContinuousLinearMap.comp_zero, zero_add] at hev
    have hev' := congrFun (congrArg DFunLike.coe hev)
      (Pi.single 0 1, tangentPairField X Y (p, v) (Pi.single 0 1))
    rw [ContinuousLinearMap.flip_apply] at hev'
    rw [← hev', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      coordPartial_eq_fderiv hYd 0]
  have hRhs :
      fderiv ℝ (tangentPairField X Y) (p, v)
          (Pi.single 1 1, tangentPairField X Y (p, v) (Pi.single 1 1)) (Pi.single 0 1) =
        PseudoEuclidean.coordPartial 1 X p := by
    have hev := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single 0 1) (p, v))).fderiv
    have hfun : (fun q : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ tangentPairField X Y q (Pi.single 0 1)) =
        fun q ↦ X q.1 := funext fun q ↦ fin2PairCLM_single_zero _ _
    have hXd' : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 3 → ℝ) ↦ X q.1)
        ((fderiv ℝ X p).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))) (p, v) :=
      hXd.hasFDerivAt.comp (p, v) hasFDerivAt_fst
    rw [hfun, hXd'.fderiv] at hev
    simp only [ContinuousLinearMap.comp_zero, zero_add] at hev
    have hev' := congrFun (congrArg DFunLike.coe hev)
      (Pi.single 1 1, tangentPairField X Y (p, v) (Pi.single 1 1))
    rw [ContinuousLinearMap.flip_apply] at hev'
    rw [← hev', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      coordPartial_eq_fderiv hXd 1]
  rw [hLhs, hRhs, hsym p hp]

/-- **Bonnet theorem (local existence and uniqueness up to a proper Lorentz motion)**: given an
open neighborhood `D` of `p₀`, functions `F > 0` (`C^{k+2}`) and `L`, `M`, `N` (`C^{k+1}`) on `D`
satisfying the Gauss and Codazzi equations, there exists an open ball `Metric.ball p₀ r ⊆ D` and
a `C^{k+2}` isotropic Lorentz surface `x` on `Metric.ball p₀ r` realizing `(F, L, M, N)`, unique
among all `C^2` isotropic Lorentz surfaces realizing `(F, L, M, N)` on `Metric.ball p₀ r` up to
a proper Lorentz motion of $\mathbb{R}^3_1$. -/
theorem bonnet_existence_flmn {k : ℕ∞} {D : Set (Fin 2 → ℝ)} {p₀ : Fin 2 → ℝ}
    {F L M N : (Fin 2 → ℝ) → ℝ} (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hFpos : ∀ p ∈ D, 0 < F p)
    (hF : ContDiffOn ℝ (↑(k + 2)) F D) (hL : ContDiffOn ℝ (↑(k + 1)) L D)
    (hM : ContDiffOn ℝ (↑(k + 1)) M D) (hN : ContDiffOn ℝ (↑(k + 1)) N D)
    (hGauss : SatisfiesGaussEqOn F L M N D) (hCodazzi : SatisfiesCodazziEqOn F L M N D) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧ ∃ x : (Fin 2 → ℝ) → Fin 3 → ℝ,
      IsIsotropicSurfaceOn (↑(k + 2)) x (Metric.ball p₀ r) ∧
      (∀ p ∈ Metric.ball p₀ r,
        coeffF x p = F p ∧ coeffL x p = L p ∧ coeffM x p = M p ∧ coeffN x p = N p) ∧
      ∀ y : (Fin 2 → ℝ) → Fin 3 → ℝ, IsIsotropicSurfaceOn 2 y (Metric.ball p₀ r) →
        (∀ p ∈ Metric.ball p₀ r,
          coeffF y p = F p ∧ coeffL y p = L p ∧ coeffM y p = M p ∧ coeffN y p = N p) →
        ∃ Φ, IsProperLorentzMotion Φ ∧ ∀ p ∈ Metric.ball p₀ r, y p = Φ (x p) := by
  have hk1_le_k2 : (↑(k + 1) : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr (add_le_add_right (by decide) k)
  have h1_le_k1 : (1 : WithTop ℕ∞) ≤ ↑(k + 1) :=
    WithTop.coe_le_coe.mpr le_add_self
  have h2_le_k2 : (2 : WithTop ℕ∞) ≤ ↑(k + 2) :=
    WithTop.coe_le_coe.mpr le_add_self
  have hk2_eq : (↑(k + 1) : WithTop ℕ∞) + 1 = ↑(k + 2) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, add_assoc]
    rfl
  have hk1_eq : (↑k : WithTop ℕ∞) + 1 = ↑(k + 1) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]
  have hf₁Smooth : ContDiffOn ℝ (↑k + 1) (frenetField F L M N) (D ×ˢ Set.univ) := by
    rw [hk1_eq]
    exact contDiffOn_frenetField hD (fun p hp ↦ (hFpos p hp).ne') (hk2_eq ▸ hF) hL hM hN
  let Z₀ : FrameState := (![1, 0, 1], ![-(F p₀) / 2, 0, F p₀ / 2], ![0, -1, 0])
  have hf₁Int : ∀ᶠ q in 𝓝 (p₀, Z₀),
      TauCeti.IsFrobeniusIntegrableAt (frenetField F L M N) q := by
    filter_upwards [(hD.prod isOpen_univ).mem_nhds ⟨hp₀, Set.mem_univ Z₀⟩] with q hq
    exact isFrobeniusIntegrableAt_frenetField hD hFpos (hF.of_le h2_le_k2) (hL.of_le h1_le_k1)
      (hM.of_le h1_le_k1) (hN.of_le h1_le_k1) hGauss hCodazzi hq.1 q.2
  obtain ⟨u₁, U₁, hU₁, hp₀U₁, hu₁Smooth, hu₁0, _, hu₁Sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := k) hf₁Smooth
      ((hD.prod isOpen_univ).mem_nhds ⟨hp₀, Set.mem_univ Z₀⟩) hf₁Int
  let W₁ : Set (Fin 2 → ℝ) := D ∩ {p | (p, Z₀) ∈ U₁}
  have hW₁ : IsOpen W₁ :=
    hD.inter (hU₁.preimage (continuous_id.prodMk continuous_const))
  have hp₀W₁ : p₀ ∈ W₁ := ⟨hp₀, hp₀U₁⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hW₁ p₀ hp₀W₁
  let B₁ : Set (Fin 2 → ℝ) := Metric.ball p₀ r₁
  have hB₁subD : B₁ ⊆ D := fun p hp ↦ (hball₁ hp).1
  let Z : (Fin 2 → ℝ) → FrameState := fun p ↦ u₁ (p, Z₀)
  have hZSmooth : ContDiffOn ℝ (↑(k + 1)) Z B₁ := by
    rw [← hk1_eq]
    exact hu₁Smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun p hp ↦ (hball₁ hp).2
  have hZSol : ∀ p ∈ B₁, HasFDerivAt Z (frenetField F L M N (p, Z p)) p :=
    fun p hp ↦ hu₁Sol (p, Z₀) (hball₁ hp).2
  have hTrip : ∀ p ∈ B₁, IsIsotropicTriple (F p) (Z p).1 (Z p).2.1 (Z p).2.2 :=
    isIsotropicTriple_of_frenet_solution Metric.isOpen_ball (convex_ball p₀ r₁).isPreconnected
      (Metric.mem_ball_self hr₁) (fun p hp ↦ hFpos p (hB₁subD hp))
      ((hF.mono hB₁subD).of_le h2_le_k2) ((hL.mono hB₁subD).of_le h1_le_k1)
      ((hM.mono hB₁subD).of_le h1_le_k1) ((hN.mono hB₁subD).of_le h1_le_k1) hZSol hu₁0
  let X : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).1
  let Y : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).2.1
  let l : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ (Z p).2.2
  have hXSmooth : ContDiffOn ℝ (↑(k + 1)) X B₁ := hZSmooth.fst
  have hYSmooth : ContDiffOn ℝ (↑(k + 1)) Y B₁ := hZSmooth.snd.fst
  have hsymXY : ∀ p ∈ B₁,
      PseudoEuclidean.coordPartial 1 X p = PseudoEuclidean.coordPartial 0 Y p := by
    intro p hp
    have hZp := hZSol p hp
    have hXv : PseudoEuclidean.coordPartial 1 X p = M p • l p := by
      rw [coordPartial_fst_of_hasFDerivAt hZp 1, frenetField_single_one]
      rfl
    have hYu : PseudoEuclidean.coordPartial 0 Y p = M p • l p := by
      rw [coordPartial_snd_fst_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    rw [hXv, hYu]
  have hf₂Smooth : ContDiffOn ℝ (↑k + 1) (tangentPairField X Y) (B₁ ×ˢ Set.univ) := by
    rw [hk1_eq]
    exact contDiffOn_tangentPairField hXSmooth hYSmooth
  have hf₂Int : ∀ᶠ q in 𝓝 (p₀, (0 : Fin 3 → ℝ)),
      TauCeti.IsFrobeniusIntegrableAt (tangentPairField X Y) q := by
    filter_upwards
      [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hr₁, Set.mem_univ _⟩]
      with q hq
    exact isFrobeniusIntegrableAt_tangentPairField Metric.isOpen_ball (hXSmooth.of_le h1_le_k1)
      (hYSmooth.of_le h1_le_k1) hsymXY hq.1 q.2
  obtain ⟨u₂, U₂, hU₂, hp₀U₂, _, _, _, hu₂Sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := k) hf₂Smooth
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hr₁, Set.mem_univ _⟩)
      hf₂Int
  let W₂ : Set (Fin 2 → ℝ) := B₁ ∩ {p | (p, (0 : Fin 3 → ℝ)) ∈ U₂}
  have hW₂ : IsOpen W₂ :=
    Metric.isOpen_ball.inter (hU₂.preimage (continuous_id.prodMk continuous_const))
  have hp₀W₂ : p₀ ∈ W₂ := ⟨Metric.mem_ball_self hr₁, hp₀U₂⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW₂ p₀ hp₀W₂
  let B : Set (Fin 2 → ℝ) := Metric.ball p₀ r
  have hBsubB₁ : B ⊆ B₁ := fun p hp ↦ (hball hp).1
  have hBsubD : B ⊆ D := fun p hp ↦ hB₁subD (hBsubB₁ hp)
  let x : (Fin 2 → ℝ) → Fin 3 → ℝ := fun p ↦ u₂ (p, 0)
  have hxSol : ∀ p ∈ B, HasFDerivAt x (fin2PairCLM (X p, Y p)) p :=
    fun p hp ↦ hu₂Sol (p, 0) (hball hp).2
  have hxSmooth : ContDiffOn ℝ (↑(k + 2)) x B := by
    rw [← hk2_eq, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun p hp ↦ (hxSol p hp).differentiableAt.differentiableWithinAt,
      fun htop ↦ absurd htop WithTop.coe_ne_top, ?_⟩
    have hfd : ContDiffOn ℝ (↑(k + 1)) (fun p ↦ fin2PairCLM (X p, Y p)) B :=
      (fin2PairCLM (E := Fin 3 → ℝ)).contDiff.comp_contDiffOn
        ((hXSmooth.mono hBsubB₁).prodMk (hYSmooth.mono hBsubB₁))
    exact hfd.congr fun p hp ↦ (hxSol p hp).fderiv
  have hxPartials : ∀ p ∈ B,
      PseudoEuclidean.coordPartial 0 x p = X p ∧ PseudoEuclidean.coordPartial 1 x p = Y p := by
    intro p hp
    have hxd := (hxSol p hp).differentiableAt
    have hfd := (hxSol p hp).fderiv
    refine ⟨?_, ?_⟩
    · rw [coordPartial_eq_fderiv hxd 0, hfd, fin2PairCLM_single_zero]
    · rw [coordPartial_eq_fderiv hxd 1, hfd, fin2PairCLM_single_one]
  have hxIsoCoords : IsIsotropicCoordsOn x B := by
    intro p hp
    obtain ⟨hXeq, hYeq⟩ := hxPartials p hp
    obtain ⟨hFp, hXX, hYY, hXY, _⟩ := hTrip p (hBsubB₁ hp)
    rw [coeffE_def, coeffG_def, coeffF_def, hXeq, hYeq]
    exact ⟨hXX, hYY, by rwa [hXY]⟩
  have hxIso : IsIsotropicSurfaceOn (↑(k + 2)) x B := ⟨Metric.isOpen_ball, hxSmooth, hxIsoCoords⟩
  have hxCoeffs : ∀ p ∈ B,
      coeffF x p = F p ∧ coeffL x p = L p ∧ coeffM x p = M p ∧ coeffN x p = N p := by
    intro p hp
    obtain ⟨hXeq, hYeq⟩ := hxPartials p hp
    obtain ⟨hFp, _, _, hXY, hXl, hYl, hll, _⟩ := hTrip p (hBsubB₁ hp)
    have hFcoeff : coeffF x p = F p := by
      rw [coeffF_def, hXeq, hYeq, hXY]
    have hlcoeff : unitNormal x p = l p := by
      rw [unitNormal_isotropic hxIsoCoords hp, hFcoeff, hXeq, hYeq,
        ← IsIsotropicTriple.l_eq_cross (hTrip p (hBsubB₁ hp))]
    have hXnhds : PseudoEuclidean.coordPartial 0 x =ᶠ[𝓝 p] X :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hxPartials q hq).1
    have hYnhds : PseudoEuclidean.coordPartial 1 x =ᶠ[𝓝 p] Y :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hxPartials q hq).2
    have hZp := hZSol p (hBsubB₁ hp)
    have hxuu : PseudoEuclidean.secondPartial 0 0 x p =
        (PseudoEuclidean.coordPartialScalar 0 F p / F p) • X p + L p • l p := by
      rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hXnhds,
        coordPartial_fst_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    have hxuv : PseudoEuclidean.secondPartial 0 1 x p = M p • l p := by
      rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hYnhds,
        coordPartial_snd_fst_of_hasFDerivAt hZp 0, frenetField_single_zero]
      rfl
    have hxvv : PseudoEuclidean.secondPartial 1 1 x p =
        (PseudoEuclidean.coordPartialScalar 1 F p / F p) • Y p + N p • l p := by
      rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hYnhds,
        coordPartial_snd_fst_of_hasFDerivAt hZp 1, frenetField_single_one]
      rfl
    refine ⟨hFcoeff, ?_, ?_, ?_⟩
    · rw [coeffL_def, hlcoeff, hxuu, r31Inner_add_left, r31Inner_smul_left, r31Inner_smul_left,
        hXl, hll, mul_zero, zero_add, mul_one]
    · rw [coeffM_def, hlcoeff, hxuv, r31Inner_smul_left, hll, mul_one]
    · rw [coeffN_def, hlcoeff, hxvv, r31Inner_add_left, r31Inner_smul_left, r31Inner_smul_left,
        hYl, hll, mul_zero, zero_add, mul_one]
  refine ⟨r, hr, hBsubD, x, hxIso, hxCoeffs, fun y hy hyCoeffs ↦ ?_⟩
  have hFs : ContDiffOn ℝ 2 (coeffF x) B :=
    ((hF.mono hBsubD).of_le h2_le_k2).congr fun p hp ↦ (hxCoeffs p hp).1
  have hLs : ContDiffOn ℝ 1 (coeffL x) B :=
    ((hL.mono hBsubD).of_le h1_le_k1).congr fun p hp ↦ (hxCoeffs p hp).2.1
  have hMs : ContDiffOn ℝ 1 (coeffM x) B :=
    ((hM.mono hBsubD).of_le h1_le_k1).congr fun p hp ↦ (hxCoeffs p hp).2.2.1
  have hNs : ContDiffOn ℝ 1 (coeffN x) B :=
    ((hN.mono hBsubD).of_le h1_le_k1).congr fun p hp ↦ (hxCoeffs p hp).2.2.2
  exact bonnet_unique_proper_lorentzMotion Metric.isOpen_ball (convex_ball p₀ r).isPreconnected
    (Metric.mem_ball_self hr) (hxIso.of_le h2_le_k2) hy hFs hLs hMs hNs
    (fun p hp ↦ (hyCoeffs p hp).1.trans (hxCoeffs p hp).1.symm)
    (fun p hp ↦ (hyCoeffs p hp).2.1.trans (hxCoeffs p hp).2.1.symm)
    (fun p hp ↦ (hyCoeffs p hp).2.2.1.trans (hxCoeffs p hp).2.2.1.symm)
    (fun p hp ↦ (hyCoeffs p hp).2.2.2.trans (hxCoeffs p hp).2.2.2.symm)

end Existence

end Papers.arxiv_2111_10599
