module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Manifold.CourantAlgebroid.Basic
public import Papers.arxiv_2108_10199.BianchiAndCartan
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Leibniz Algebroids and Higher-Courant Algebroids

Formalizes Leibniz algebroids and higher-Courant algebroids from Section 3 of `arXiv:2108.10199`
(`dc12`, `ec30`–`ec31b`, `ec43`, `pc5`, `main.tex:580–630, 753`):

1. **Leibniz algebroids (`ec43`, `main.tex:753`)**: `LeibnizAlgebroid`,
   `toPreLeibnizAlgebroid`, `bracketAssoc_eq_zero`, `anchor_bracket_of_bracket_leibniz`, and
   bridges to `TauCeti.LieAlgebroid`.
2. **Higher-Courant algebroids (`dc12`, `ec30`, repaired `pc5`, `ec31`, `ec31b`)**: parameterizing
   paper degree `p_paper = p + 1` by `p : ℕ`, defines `HigherCourantFiber`, `HigherCourantBundle`,
   `higherCourantSectionEquiv`, `higherCourantAnchored`, `higherDorfmanBracket`
   (`higherCourantLeibniz`), `higherCourantPairing`, `pr1Star`, `higherCourantLocality`,
   `higherCourantLocalPreLeibniz`, computes `traceContractL` for all `p : ℕ`, proves repaired
   `pc5` (`higherCourant_isAdmissibleConn_iff`), and bridges `p = 0` to `TauCeti.dorfmanBracket`,
   `TauCeti.courantPairing`, `ec31b`, and `ec31`.

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 580–630, 753).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

/-! ### 1. Leibniz Algebroids (`ec43`, `main.tex:753`) -/

section LeibnizAlgebroids

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A Leibniz algebroid `(E, ρ, [·, ·]_E)` (`main.tex:753`): an almost-Leibniz algebroid whose
bracket satisfies anchor compatibility (`ec21`) and the left Leibniz identity (`Assoc = 0`). -/
@[ext] structure LeibnizAlgebroid (A : AnchoredBundle I F V) extends AlmostLeibnizAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)
  /-- Left Leibniz identity `[u, [v, w]] = [[u, v], w] + [v, [u, w]]`. -/
  bracket_leibniz (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracket u (bracket v w) = bracket (bracket u v) w + bracket v (bracket u w)

namespace LeibnizAlgebroid

variable {A : AnchoredBundle I F V}

/-- Every Leibniz algebroid is a `PreLeibnizAlgebroid` (`main.tex:753`). -/
def toPreLeibnizAlgebroid (B : LeibnizAlgebroid A) : PreLeibnizAlgebroid A :=
  ⟨B.toAlmostLeibnizAlgebroid, B.anchor_bracket⟩

@[simp] theorem toPreLeibnizAlgebroid_bracket (B : LeibnizAlgebroid A) :
    B.toPreLeibnizAlgebroid.bracket = B.bracket := by rw [toPreLeibnizAlgebroid]

/-- The bracket associator of a `LeibnizAlgebroid` vanishes identically (`ec43`). -/
theorem bracketAssoc_eq_zero (B : LeibnizAlgebroid A) (u v w : Cₛ^∞⟮I; F, V⟯) :
    bracketAssoc B.bracket u v w = 0 := by
  rw [bracketAssoc_def, B.bracket_leibniz, sub_sub, add_comm (B.bracket (B.bracket u v) w)]
  exact sub_self _

/-- On an almost-Leibniz algebroid, the left Leibniz identity implies `ec21` (`main.tex:753`). -/
theorem anchor_bracket_of_bracket_leibniz [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (B : AlmostLeibnizAlgebroid A)
    (hleib : ∀ u v w, B.bracket u (B.bracket v w) =
      B.bracket (B.bracket u v) w + B.bracket v (B.bracket u w))
    (u v : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField (B.bracket u v) =
      (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v) := by
  by_cases hF : Subsingleton F
  · have _ (y : M) : Subsingleton (V y) := ((trivializationAt F V y).linearEquivAt ℝ y
      (FiberBundle.mem_baseSet_trivializationAt F V y)).toEquiv.subsingleton
    have h0 (s : Cₛ^∞⟮I; F, V⟯) : A.anchorField s = 0 := by
      ext y; rw [AnchoredBundle.anchorField_apply, Subsingleton.elim (s y) 0, map_zero]; rfl
    rw [h0 (B.bracket u v), h0 u, h0 v, map_zero]
  · have hderiv (f : C^∞⟮I, M; ℝ⟯) (x : M) : A.anchorDeriv (B.bracket u v) f x =
        A.anchorDeriv u (A.anchorDeriv v f) x - A.anchorDeriv v (A.anchorDeriv u f) x := by
      have _ : Nontrivial F := not_subsingleton_iff_nontrivial.mp hF
      have _ : Nontrivial (V x) := ((trivializationAt F V x).linearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt F V x)).toEquiv.nontrivial
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V x)
      obtain ⟨wFun, hwSmooth, hwAt⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      let w : Cₛ^∞⟮I; F, V⟯ := ⟨wFun, hwSmooth⟩
      have hdiff : (A.anchorDeriv (B.bracket u v) f - (A.anchorDeriv u (A.anchorDeriv v f) -
          A.anchorDeriv v (A.anchorDeriv u f))) • w = 0 := by
        rw [sub_smul, sub_smul, sub_eq_zero]; have h1 := hleib u v (f • w)
        simp only [B.bracket_smul_right, map_add, hleib u v w, smul_add] at h1
        exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h1.symm]; abel)
      have hsm := congrArg (· x) hdiff
      rw [ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply, smul_eq_zero,
        show w x = v₀ from hwAt] at hsm
      exact sub_eq_zero.mp (hsm.resolve_right hv₀)
    have had (s : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I, M; ℝ⟯) :
        (TauCeti.LieAlgebroid.tangent I M).anchorDeriv (A.anchorField s) g = A.anchorDeriv s g := by
      ext y; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
        AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply]
    ext x; apply tangentToPointDerivation_injective x
    refine Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ ?_
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
    have hbr := congrArg (· x) ((TauCeti.LieAlgebroid.tangent I M).anchorDeriv_bracket
      (A.anchorField u) (A.anchorField v) f)
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, had u, had v, had u, had v,
      LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply] at hbr
    rw [AnchoredBundle.anchorField_apply, ← AnchoredBundle.anchorDeriv_apply, hderiv f x, ← hbr]

/-- Construct a `LeibnizAlgebroid` from an `AlmostLeibnizAlgebroid` and the Leibniz identity. -/
def ofBracketLeibniz [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (B : AlmostLeibnizAlgebroid A) (hleib : ∀ u v w, B.bracket u (B.bracket v w) =
      B.bracket (B.bracket u v) w + B.bracket v (B.bracket u w)) :
    LeibnizAlgebroid A := ⟨B, anchor_bracket_of_bracket_leibniz B hleib, hleib⟩

/-- A `LeibnizAlgebroid` with an anti-symmetric bracket forms a `TauCeti.LieAlgebroid`
(`main.tex:753`). -/
def toLieAlgebroid (B : LeibnizAlgebroid A)
    (hanti : ∀ u v : Cₛ^∞⟮I; F, V⟯, B.bracket u v = -B.bracket v u) :
    TauCeti.LieAlgebroid I F V where
  anchor := A.anchor; bracket := B.bracket; bracket_bracket := B.bracket_leibniz
  bracket_self u := by
    have h2 : (2 : ℝ) • B.bracket u u = 0 := by
      rw [two_smul]; nth_rw 2 [hanti u u]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  bracket_smul_apply u v f x := by
    rw [B.bracket_smul_right u v f, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, AnchoredBundle.anchorDeriv_apply]
    abel

/-- Every `TauCeti.LieAlgebroid` over a Hausdorff base defines a `LeibnizAlgebroid`. -/
def ofLieAlgebroid [T2Space M] [ContMDiffVectorBundle ∞ F V I] (L : TauCeti.LieAlgebroid I F V) :
    LeibnizAlgebroid (AnchoredBundle.ofLieAlgebroid L) where
  toAlmostLeibnizAlgebroid := AlmostLeibnizAlgebroid.ofLieAlgebroid L
  anchor_bracket u v := by
    have hfield (w : Cₛ^∞⟮I; F, V⟯) :
        (AnchoredBundle.ofLieAlgebroid L).anchorField w = L.anchorField w := by
      ext x; rw [AnchoredBundle.anchorField_apply, LieAlgebroid.anchorField_apply]
      exact tangentToPointDerivation_injective x (Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ by
        simpa [AnchoredBundle.anchorDeriv_apply, LieAlgebroid.anchorDeriv_apply] using
          congrArg (· x) (AnchoredBundle.anchorDeriv_ofLieAlgebroid L w f))
    rw [AlmostLeibnizAlgebroid.ofLieAlgebroid_bracket, hfield, hfield, hfield]
    ext x; rw [LieAlgebroid.tangent_bracket_apply, LieAlgebroid.anchorField_apply]
    exact L.anchor_bracket u v x
  bracket_leibniz u v w := by
    simp only [AlmostLeibnizAlgebroid.ofLieAlgebroid_bracket]; exact L.bracket_bracket u v w

end LeibnizAlgebroid

end LeibnizAlgebroids

/-! ### 2. Higher-Courant Algebroids (`dc12`, `ec30`, repaired `pc5`, `ec31`, `ec31b`) -/

section HigherCourant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- Model fiber `E × (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)` of `𝕋^{p+1} M = TM ⊕ Λ^{p+1} T*M`. -/
abbrev HigherCourantFiber (p : ℕ) : Type _ := E × (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Generalized higher tangent bundle `𝕋^{p+1} M = TM ⊕ Λ^{p+1} T*M` over `M`. -/
abbrev HigherCourantBundle (p : ℕ) : M → Type _ :=
  (TangentSpace I : M → Type _) ×ᵇ (fun x ↦ TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ)

section SectionEquiv

variable {I M} [IsManifold I ∞ M] {p : ℕ}

/-- Local `TopologicalSpace` instance on fibers of `HigherCourantBundle`. -/
local instance instHCFibTop (x : M) : TopologicalSpace (HigherCourantBundle I M p x) :=
  inferInstance
/-- Local `AddCommGroup` instance on fibers of `HigherCourantBundle`. -/
local instance instHCFibAdd (x : M) : AddCommGroup (HigherCourantBundle I M p x) := inferInstance
/-- Local `Module` instance on fibers of `HigherCourantBundle`. -/
local instance instHCFibMod (x : M) : Module ℝ (HigherCourantBundle I M p x) := inferInstance
/-- Local `TopologicalSpace` instance on the total space of `HigherCourantBundle`. -/
local instance instHCTotalTop :
    TopologicalSpace (TotalSpace (HigherCourantFiber E p) (HigherCourantBundle I M p)) :=
  inferInstance
/-- Local `FiberBundle` instance for `HigherCourantBundle`. -/
local instance instHCFibBundle :
    FiberBundle (HigherCourantFiber E p) (HigherCourantBundle I M p) := inferInstance
/-- Local `VectorBundle` instance for `HigherCourantBundle`. -/
local instance instHCVecBundle :
    VectorBundle ℝ (HigherCourantFiber E p) (HigherCourantBundle I M p) := inferInstance

private lemma ofContMDiffSection_succ_apply
    (t : Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
      fun x ↦ TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯)
    (x : M) : (SmoothForm.ofContMDiffSection t).1 x = t x := by
  rw [← SmoothForm.toContMDiffSection_apply, SmoothForm.toContMDiffSection_ofContMDiffSection]

/-- Canonical `C^∞(M, ℝ)`-linear isomorphism identifying smooth sections of
`HigherCourantBundle I M p` with pairs `(U, ω) : 𝔛(M) × Ω^{p+1}(M)`. -/
def higherCourantSectionEquiv :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × SmoothForm I M ℝ (p + 1) where
  toFun s :=
    (⟨fun x ↦ (s x).1, fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff x)).1⟩,
      SmoothForm.ofContMDiffSection
        ⟨fun x ↦ (s x).2, fun x ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff x)).2⟩)
  invFun e :=
    ⟨fun x ↦ (e.1 x, e.2.toContMDiffSection x), fun x ↦
      Bundle.contMDiffAt_totalSpace_prod_iff.mpr
        ⟨e.1.contMDiff x, e.2.toContMDiffSection.contMDiff x⟩⟩
  left_inv s := ContMDiffSection.ext fun x ↦ Prod.ext rfl <| by
    let t : Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
        fun y ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯ :=
      ⟨fun y ↦ (s y).2, fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (s.contMDiff y)).2⟩
    change ((SmoothForm.ofContMDiffSection t).toContMDiffSection : ∀ y, _) x = t x
    rw [SmoothForm.toContMDiffSection_ofContMDiffSection]
  right_inv e := Prod.ext (by ext x; rfl) <| SmoothBundleForm.ext fun x v ↦ by
    change (SmoothForm.ofContMDiffSection _).1 x v = e.2.1 x v
    rw [ofContMDiffSection_succ_apply]
    exact congrFun (congrArg DFunLike.coe (SmoothForm.toContMDiffSection_apply e.2 x)) v
  map_add' s₁ s₂ := Prod.ext (by ext x; rfl) <| SmoothBundleForm.ext fun x v ↦ by
    change (SmoothForm.ofContMDiffSection _).1 x v =
      (SmoothForm.ofContMDiffSection _ + SmoothForm.ofContMDiffSection _).1 x v
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ofContMDiffSection_succ_apply, ofContMDiffSection_succ_apply,
      ofContMDiffSection_succ_apply]; rfl
  map_smul' f s := by
    refine Prod.ext (ContMDiffSection.ext fun x ↦ ?_) (SmoothBundleForm.ext fun x v ↦ ?_)
    · rw [RingHom.id_apply, Prod.smul_fst, ContMDiffSection.smul_apply]
      change ((f • s) x).1 = f x • (s x).1
      rw [ContMDiffSection.smul_apply f s x, Prod.smul_fst]
    · change (SmoothForm.ofContMDiffSection _).1 x v =
        ((RingHom.id C^∞⟮I, M; ℝ⟯) f • SmoothForm.ofContMDiffSection _).1 x v
      rw [RingHom.id_apply, SmoothForm.smul_contMDiffMap_apply, ofContMDiffSection_succ_apply,
        ofContMDiffSection_succ_apply]
      change ((f • s) x).2 v = (f x • (s x).2) v
      rw [ContMDiffSection.smul_apply f s x, Prod.smul_snd, ContinuousAlternatingMap.smul_apply]

@[simp] theorem higherCourantSectionEquiv_apply_fst
    (s : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (x : M) :
    (higherCourantSectionEquiv s).1 x = (s x).1 := by rw [higherCourantSectionEquiv]; rfl

@[simp] theorem higherCourantSectionEquiv_apply_snd
    (s : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (x : M) :
    (higherCourantSectionEquiv s).2.1 x = (s x).2 := by
  rw [higherCourantSectionEquiv]; dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ofContMDiffSection_succ_apply]; rfl

@[simp] theorem higherCourantSectionEquiv_symm_apply
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × SmoothForm I M ℝ (p + 1)) (x : M) :
    (higherCourantSectionEquiv.symm e) x = (e.1 x, e.2.1 x) := by
  rw [higherCourantSectionEquiv]; dsimp only [LinearEquiv.coe_symm_mk]
  change (e.1 x, e.2.toContMDiffSection x) = (e.1 x, e.2.1 x)
  rw [SmoothForm.toContMDiffSection_apply]

private lemma higherCourantSectionEquiv_smul_real (c : ℝ)
    (s : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantSectionEquiv (c • s) = c • higherCourantSectionEquiv s := by
  refine Prod.ext (ContMDiffSection.ext fun x ↦ ?_) (SmoothBundleForm.ext fun x v ↦ ?_)
  · rw [higherCourantSectionEquiv_apply_fst, Prod.smul_fst, ContMDiffSection.coe_smul,
      Pi.smul_apply, ContMDiffSection.coe_smul, Pi.smul_apply, Prod.smul_fst,
      higherCourantSectionEquiv_apply_fst]
  · rw [Prod.smul_snd, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, higherCourantSectionEquiv_apply_snd,
      higherCourantSectionEquiv_apply_snd, ContMDiffSection.coe_smul, Pi.smul_apply,
      Prod.smul_snd, ContinuousAlternatingMap.smul_apply]

/-- Canonical inclusion `𝔛(M) →ₗ[C^∞(M, ℝ)] Γ(𝕋^{p+1} M)` sending `U ↦ (U, 0)`. -/
def higherCourantInclVec :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ :=
  higherCourantSectionEquiv.symm.toLinearMap.comp (LinearMap.inl C^∞⟮I, M; ℝ⟯ _ _)

@[simp] theorem higherCourantInclVec_apply
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    higherCourantInclVec (p := p) U x = (U x, 0) := by
  rw [higherCourantInclVec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inl_apply,
    higherCourantSectionEquiv_symm_apply]; rfl

@[simp] theorem higherCourantSectionEquiv_inclVec
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    higherCourantSectionEquiv (higherCourantInclVec (p := p) U) = (U, 0) := by
  rw [higherCourantInclVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.inl_apply]

private lemma mextDerivₗ_mextDerivₗ_form {k : ℕ} (φ : SmoothForm I M ℝ k) :
    mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) φ

/-- The `Ω^p(M)`-valued pairing `g(U + ω, V + η) := ι_U η + ι_V ω` (`ec30`). -/
def higherCourantPairing :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ p :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ (higherCourantSectionEquiv v).2.interior (higherCourantSectionEquiv u).1 +
      (higherCourantSectionEquiv u).2.interior (higherCourantSectionEquiv v).1)
    (fun _ _ _ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add, SmoothForm.interior_add_field,
      SmoothForm.interior_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd,
      SmoothForm.interior_smul_contMDiffMap_field, SmoothForm.interior_smul_contMDiffMap, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add, SmoothForm.interior_add_field,
      SmoothForm.interior_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_fst, Prod.smul_snd,
      SmoothForm.interior_smul_contMDiffMap_field, SmoothForm.interior_smul_contMDiffMap, smul_add])

@[simp] theorem higherCourantPairing_apply
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantPairing u v =
      (higherCourantSectionEquiv v).2.interior (higherCourantSectionEquiv u).1 +
        (higherCourantSectionEquiv u).2.interior (higherCourantSectionEquiv v).1 := by
  rw [higherCourantPairing]; rfl

theorem higherCourantPairing_symm
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantPairing u v = higherCourantPairing v u := by
  rw [higherCourantPairing_apply, higherCourantPairing_apply, add_comm]

end SectionEquiv

section WithFiniteDim

variable {I M} [IsManifold I ∞ M] [FiniteDimensional ℝ E]

variable (I M) in
/-- Canonical anchored bundle structure on `𝕋^{p+1} M = TM ⊕ Λ^{p+1} T*M` given by projection
onto `TM` (`dc12`). -/
def higherCourantAnchored (p : ℕ) :
    AnchoredBundle I (HigherCourantFiber E p) (HigherCourantBundle I M p) where
  anchor :=
    { toFun x := ContinuousLinearMap.fst ℝ (TangentSpace I x)
        (TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      contMDiff_toFun := (contMDiff_hom_bundle_iff _).2 fun _ ↦
        (Bundle.contMDiffAt_totalSpace_prod_iff.mp contMDiffAt_id).1 }

@[simp] theorem higherCourantAnchored_anchorField {p : ℕ}
    (u : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    (higherCourantAnchored I M p).anchorField u = (higherCourantSectionEquiv u).1 := by
  ext x; rw [AnchoredBundle.anchorField_apply, higherCourantAnchored,
    higherCourantSectionEquiv_apply_fst]; rfl

@[simp] theorem higherCourantAnchored_anchorDeriv {p : ℕ}
    (u : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (f : C^∞⟮I, M; ℝ⟯) :
    (higherCourantAnchored I M p).anchorDeriv u f =
      vectorFieldDerivation (higherCourantSectionEquiv u).1 f := by
  ext x; rw [AnchoredBundle.anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    higherCourantAnchored, higherCourantSectionEquiv_apply_fst]; rfl

theorem higherCourantAnchored_anchorCoboundary_inclVec {p : ℕ}
    (f : C^∞⟮I, M; ℝ⟯) (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (higherCourantAnchored I M p).anchorCoboundary f (higherCourantInclVec U) =
      vectorFieldDerivation U f := by
  rw [AnchoredBundle.anchorCoboundary_apply, higherCourantAnchored_anchorDeriv,
    higherCourantSectionEquiv_inclVec]

/-- Higher-Dorfman bracket `[U + ω, V + η]_D := [U, V] + ℒ_U η - ι_V dω` (`ec30`, `dc12`). -/
def higherDorfmanBracket {p : ℕ} :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ higherCourantSectionEquiv.symm
      ((TauCeti.LieAlgebroid.tangent I M).bracket
          (higherCourantSectionEquiv u).1 (higherCourantSectionEquiv v).1,
        SmoothForm.lieDeriv (higherCourantSectionEquiv u).1 (higherCourantSectionEquiv v).2 -
          (mextDerivₗ I (p + 1) (higherCourantSectionEquiv u).2).interior
            (higherCourantSectionEquiv v).1))
    (fun _ _ _ ↦ by
      apply higherCourantSectionEquiv.injective; simp only [map_add, LinearEquiv.apply_symm_apply,
        Prod.fst_add, Prod.snd_add, SmoothForm.lieDeriv_add_field, SmoothForm.interior_add]
      exact Prod.ext rfl (by simp only [Prod.snd_add]; abel))
    (fun _ _ _ ↦ by
      apply higherCourantSectionEquiv.injective; simp only [higherCourantSectionEquiv_smul_real,
        LinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        SmoothForm.lieDeriv_smul_field, SmoothForm.interior_smul]
      exact Prod.ext rfl (by simp only [Prod.smul_snd, smul_sub]))
    (fun _ _ _ ↦ by
      apply higherCourantSectionEquiv.injective; simp only [map_add, LinearEquiv.apply_symm_apply,
        Prod.fst_add, Prod.snd_add, SmoothForm.interior_add_field]
      exact Prod.ext rfl (by simp only [Prod.snd_add]; abel))
    (fun _ _ _ ↦ by
      apply higherCourantSectionEquiv.injective; simp only [higherCourantSectionEquiv_smul_real,
        LinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
        SmoothForm.interior_smul_field]
      exact Prod.ext rfl (by simp only [Prod.smul_snd, smul_sub]))

@[simp] theorem higherDorfmanBracket_apply {p : ℕ}
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantSectionEquiv (higherDorfmanBracket u v) =
      ((TauCeti.LieAlgebroid.tangent I M).bracket
          (higherCourantSectionEquiv u).1 (higherCourantSectionEquiv v).1,
        SmoothForm.lieDeriv (higherCourantSectionEquiv u).1 (higherCourantSectionEquiv v).2 -
          (mextDerivₗ I (p + 1) (higherCourantSectionEquiv u).2).interior
            (higherCourantSectionEquiv v).1) := by
  rw [higherDorfmanBracket]; simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]

theorem higherDorfmanBracket_smul_right {p : ℕ}
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (f : C^∞⟮I, M; ℝ⟯) :
    higherDorfmanBracket u (f • v) =
      (higherCourantAnchored I M p).anchorDeriv u f • v + f • higherDorfmanBracket u v := by
  apply higherCourantSectionEquiv.injective
  have ht : (TauCeti.LieAlgebroid.tangent I M).anchorDeriv (higherCourantSectionEquiv u).1 f =
      vectorFieldDerivation (higherCourantSectionEquiv u).1 f := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
  refine Prod.ext ?_ ?_
  · simp only [higherDorfmanBracket_apply, map_add, map_smul, Prod.smul_fst, Prod.fst_add,
      (TauCeti.LieAlgebroid.tangent I M).bracket_smul_right, ht,
      higherCourantAnchored_anchorDeriv]; abel
  · simp only [higherDorfmanBracket_apply, map_add, map_smul, Prod.smul_fst, Prod.smul_snd,
      Prod.snd_add, SmoothForm.lieDeriv_smul_contMDiffMap,
      SmoothForm.interior_smul_contMDiffMap_field, higherCourantAnchored_anchorDeriv,
      smul_sub]; abel

theorem higherDorfmanBracket_anchor_bracket {p : ℕ}
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    (higherCourantAnchored I M p).anchorField (higherDorfmanBracket u v) =
      (TauCeti.LieAlgebroid.tangent I M).bracket
        ((higherCourantAnchored I M p).anchorField u)
        ((higherCourantAnchored I M p).anchorField v) := by
  simp only [higherCourantAnchored_anchorField, higherDorfmanBracket_apply]

theorem higherDorfmanBracket_leibniz {p : ℕ}
    (u v w : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherDorfmanBracket u (higherDorfmanBracket v w) =
      higherDorfmanBracket (higherDorfmanBracket u v) w +
        higherDorfmanBracket v (higherDorfmanBracket u w) := by
  apply higherCourantSectionEquiv.injective; rw [map_add]; refine Prod.ext ?_ ?_
  · simp only [higherDorfmanBracket_apply, Prod.fst_add]
    exact (TauCeti.LieAlgebroid.tangent I M).bracket_bracket _ _ _
  · simp only [higherDorfmanBracket_apply, Prod.snd_add, map_sub, SmoothForm.interior_sub,
      SmoothForm.mextDerivₗ_lieDeriv]
    have h1 := eq_add_of_sub_eq (SmoothForm.lieDeriv_lieDeriv_sub (higherCourantSectionEquiv u).1
      (higherCourantSectionEquiv v).1 (higherCourantSectionEquiv w).2)
    have h4 := SmoothForm.lieDeriv_eq_interior_mextDeriv_add (higherCourantSectionEquiv v).1
      (mextDerivₗ I (p + 1) (higherCourantSectionEquiv u).2)
    rw [mextDerivₗ_mextDerivₗ_form, SmoothForm.interior_zero, zero_add] at h4
    rw [← h4, h1, SmoothForm.lieDeriv_interior, SmoothForm.lieDeriv_interior]; abel

variable (I M) in
/-- The standard higher-Courant algebroid `(𝕋^{p+1} M, ρ, [·, ·]_D)` as a `LeibnizAlgebroid`
(`dc12`, `main.tex:753`). -/
def higherCourantLeibniz (p : ℕ) : LeibnizAlgebroid (higherCourantAnchored I M p) where
  bracket := higherDorfmanBracket
  bracket_smul_right := higherDorfmanBracket_smul_right
  anchor_bracket := higherDorfmanBracket_anchor_bracket
  bracket_leibniz := higherDorfmanBracket_leibniz

@[simp] theorem higherCourantLeibniz_bracket (p : ℕ)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    (higherCourantLeibniz I M p).bracket u v = higherDorfmanBracket u v := by
  rw [higherCourantLeibniz]

/-- Symmetric part of the higher-Dorfman bracket: `[u, v]_D + [v, u]_D = (0, d(g(u, v)))`
(`main.tex:604`). -/
theorem higherDorfman_add_swap {p : ℕ}
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherDorfmanBracket u v + higherDorfmanBracket v u =
      higherCourantSectionEquiv.symm (0, mextDerivₗ I p (higherCourantPairing u v)) := by
  apply higherCourantSectionEquiv.injective; rw [map_add, LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ (by simp only [Prod.snd_add, higherDorfmanBracket_apply,
    higherCourantPairing_apply, SmoothForm.lieDeriv_eq_interior_mextDeriv_add, map_add]; abel)
  have hskew := congrArg (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv <|
    lie_skew ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.symm (higherCourantSectionEquiv u).1)
      ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.symm (higherCourantSectionEquiv v).1)
  simp only [map_neg, LieAlgebroid.sectionsEquiv_lie, LinearEquiv.apply_symm_apply] at hskew
  simp only [Prod.fst_add, higherDorfmanBracket_apply]; rw [← hskew, neg_add_cancel]

section LocalityAndAdmissibility

variable [T2Space M]

private lemma exists_vec_section_eq (x : M) (v : Fin 1 → TangentSpace I x) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, v = ![X x] := by
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  exact ⟨⟨X, hX⟩, by ext i; fin_cases i; exact hXx.symm⟩

private lemma eOneForm_tangent_smooth (β : EOneForm I E (TangentSpace I : M → Type _)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) x
        (pointwiseOneForm β x).toContinuousLinearMap) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I)
    (fun x ↦ (pointwiseOneForm β x).toContinuousLinearMap)).mpr fun s hs ↦ ?_
  let ss : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨s, hs⟩
  rw [show (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
      ((pointwiseOneForm β x).toContinuousLinearMap (s x))) =
      fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (β ss x) from funext fun x ↦ by
    change TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (pointwiseOneForm β x (ss x)) = _
    rw [pointwiseOneForm_apply]]
  intro x; rw [contMDiffAt_section_iff]
  simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using
    (β ss).contMDiff.contMDiffAt (x := x)

private lemma degreeOne_pointwiseOneForm_apply (β : EOneForm I E (TangentSpace I : M → Type _))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (SmoothForm.degreeOneEquiv.symm ⟨fun y ↦ (pointwiseOneForm β y).toContinuousLinearMap,
      eOneForm_tangent_smooth β⟩).1 x ![X x] = β X x := by
  rw [SmoothForm.degreeOneEquiv_symm_apply_apply]; exact pointwiseOneForm_apply β X x

/-- `C^∞(M, ℝ)`-linear identification between `EOneForm I E (TangentSpace I)` and
`SmoothForm I M ℝ 1`. -/
def eOneFormToSmoothOneForm :
    EOneForm I E (TangentSpace I : M → Type _) ≃ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 where
  toFun β := SmoothForm.degreeOneContMDiffLinearEquiv.symm
    ⟨fun x ↦ (pointwiseOneForm β x).toContinuousLinearMap, eOneForm_tangent_smooth β⟩
  invFun α :=
    { toFun X := SmoothForm.evalVectorField α X
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
  left_inv β := by
    ext X x; change SmoothForm.evalVectorField _ X x = β X x
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    dsimp only
    rw [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply, degreeOne_pointwiseOneForm_apply]
  right_inv α := SmoothBundleForm.ext fun x v ↦ by
    obtain ⟨X, rfl⟩ := exists_vec_section_eq x v; dsimp only
    rw [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply, degreeOne_pointwiseOneForm_apply]
    change SmoothForm.evalVectorField α X x = α.1 x ![X x]
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  map_add' β₁ β₂ := SmoothBundleForm.ext fun x v ↦ by
    obtain ⟨X, rfl⟩ := exists_vec_section_eq x v
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    simp only [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply,
      degreeOne_pointwiseOneForm_apply, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  map_smul' f β := SmoothBundleForm.ext fun x v ↦ by
    obtain ⟨X, rfl⟩ := exists_vec_section_eq x v
    rw [RingHom.id_apply, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]
    simp only [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply,
      degreeOne_pointwiseOneForm_apply, LinearMap.smul_apply, smul_eq_mul,
      ContMDiffMap.coe_mul, Pi.mul_apply]

@[simp] theorem eOneFormToSmoothOneForm_apply_vec
    (β : EOneForm I E (TangentSpace I : M → Type _))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (eOneFormToSmoothOneForm β).1 x ![X x] = β X x := by
  have h : SmoothForm.evalVectorField (eOneFormToSmoothOneForm β) X x = β X x :=
    congrArg (fun φ : C^∞⟮I, M; ℝ⟯ ↦ φ x) (congrArg (fun α : EOneForm I E _ ↦ α X)
      (eOneFormToSmoothOneForm.symm_apply_apply β))
  rwa [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec] at h

/-- Canonical projection `pr₁* : Ω¹(𝕋^{p+1} M) →ₗ[C^∞(M, ℝ)] Ω¹(M)` extracting the `T*M` slot
(`main.tex:602`). -/
def pr1Star {p : ℕ} :
    EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p) →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 where
  toFun Ω := eOneFormToSmoothOneForm (Ω.comp higherCourantInclVec)
  map_add' Ω₁ Ω₂ := by
    rw [show (Ω₁ + Ω₂).comp higherCourantInclVec =
      Ω₁.comp higherCourantInclVec + Ω₂.comp higherCourantInclVec from by ext X x; simp, map_add]
  map_smul' f Ω := by
    rw [show (f • Ω).comp higherCourantInclVec = f • (Ω.comp higherCourantInclVec) from by
      ext X x; simp, map_smul]; rfl

@[simp] theorem pr1Star_apply_vec {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (pr1Star Ω).1 x ![X x] = Ω (higherCourantInclVec X) x := by
  rw [pr1Star, LinearMap.coe_mk, AddHom.coe_mk, eOneFormToSmoothOneForm_apply_vec,
    LinearMap.comp_apply]

@[simp] theorem pr1Star_anchorCoboundary {p : ℕ} (f : C^∞⟮I, M; ℝ⟯) :
    pr1Star ((higherCourantAnchored I M p).anchorCoboundary f) =
      mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  ext x v; obtain ⟨X, rfl⟩ := exists_vec_section_eq x v
  rw [pr1Star_apply_vec, higherCourantAnchored_anchorCoboundary_inclVec,
    ContMDiffSection.vectorFieldDerivation_apply_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smoothForm_wedge_smul_left {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge (f • φ) ψ = f • SmoothForm.wedge φ ψ := by
  ext x v; simp only [SmoothForm.smul_contMDiffMap_apply, SmoothForm.wedge_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smoothForm_wedge_smul_right {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ (f • ψ) = f • SmoothForm.wedge φ ψ := by
  ext x v; simp only [SmoothForm.smul_contMDiffMap_apply, SmoothForm.wedge_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma linearEquiv_cast_smoothForm_smul {a b : ℕ} (h : a = b) (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h (f • φ) =
      f • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ := by
  subst h; rfl

private def higherCourantLocalityFun {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ :=
  higherCourantSectionEquiv.symm
    (0, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
      (SmoothForm.wedge (pr1Star Ω) (higherCourantPairing u v)))

private lemma higherCourantLocalityFun_add_fst {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u₁ u₂ v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun Ω (u₁ + u₂) v =
      higherCourantLocalityFun Ω u₁ v + higherCourantLocalityFun Ω u₂ v := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
    Prod.mk_add_mk, zero_add]

private lemma higherCourantLocalityFun_smul_fst {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (f : C^∞⟮I, M; ℝ⟯)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun Ω (f • u) v = f • higherCourantLocalityFun Ω u v := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_smul, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, smoothForm_wedge_smul_right,
    linearEquiv_cast_smoothForm_smul, Prod.smul_mk, smul_zero]

private lemma higherCourantLocalityFun_add_snd {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v₁ v₂ : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun Ω u (v₁ + v₂) =
      higherCourantLocalityFun Ω u v₁ + higherCourantLocalityFun Ω u v₂ := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_add, LinearEquiv.apply_symm_apply, Prod.mk_add_mk,
    zero_add]

private lemma higherCourantLocalityFun_smul_snd {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (f : C^∞⟮I, M; ℝ⟯)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun Ω u (f • v) = f • higherCourantLocalityFun Ω u v := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_smul, LinearEquiv.apply_symm_apply,
    smoothForm_wedge_smul_right, linearEquiv_cast_smoothForm_smul, Prod.smul_mk, smul_zero]

private lemma higherCourantLocalityFun_add_form {p : ℕ}
    (Ω₁ Ω₂ : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun (Ω₁ + Ω₂) u v =
      higherCourantLocalityFun Ω₁ u v + higherCourantLocalityFun Ω₂ u v := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
    Prod.mk_add_mk, zero_add]

private lemma higherCourantLocalityFun_smul_form {p : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocalityFun (f • Ω) u v = f • higherCourantLocalityFun Ω u v := by
  apply (higherCourantSectionEquiv (I := I) (M := M) (p := p)).injective
  simp only [higherCourantLocalityFun, map_smul, LinearEquiv.apply_symm_apply,
    smoothForm_wedge_smul_left, linearEquiv_cast_smoothForm_smul, Prod.smul_mk, smul_zero]

variable (I M) in
/-- Higher-Courant locality operator `^g L(Ω, u, v) := (0, pr₁*(Ω) ∧ g(u, v))` (`main.tex:601`). -/
def higherCourantLocality (p : ℕ) :
    LocalityOp I (HigherCourantFiber E p) (HigherCourantBundle I M p) where
  toFun Ω := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (higherCourantLocalityFun Ω)
    (higherCourantLocalityFun_add_fst Ω) (higherCourantLocalityFun_smul_fst Ω)
    (higherCourantLocalityFun_add_snd Ω) (higherCourantLocalityFun_smul_snd Ω)
  map_add' Ω₁ Ω₂ := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    higherCourantLocalityFun_add_form Ω₁ Ω₂ u v
  map_smul' f Ω := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    higherCourantLocalityFun_smul_form f Ω u v

@[simp] theorem higherCourantLocality_apply {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantLocality I M p Ω u v = higherCourantSectionEquiv.symm
      (0, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
        (SmoothForm.wedge (pr1Star Ω) (higherCourantPairing u v))) := by
  rw [higherCourantLocality]; rfl

/-- The image of `higherCourantLocality` lies in `ker ρ` (`main.tex:629` repaired). -/
theorem higherCourantAnchored_anchorField_locality_eq_zero {p : ℕ}
    (Ω : EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p))
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    (higherCourantAnchored I M p).anchorField (higherCourantLocality I M p Ω u v) = 0 := by
  simp only [higherCourantAnchored_anchorField, higherCourantLocality_apply,
    LinearEquiv.apply_symm_apply]

private lemma higherCourant_symm_leibniz {p : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    higherCourantSectionEquiv.symm (0, mextDerivₗ I p (higherCourantPairing (f • u) v)) =
      f • higherCourantSectionEquiv.symm (0, mextDerivₗ I p (higherCourantPairing u v)) +
        higherCourantLocality I M p ((higherCourantAnchored I M p).anchorCoboundary f) u v := by
  apply higherCourantSectionEquiv.injective
  rw [higherCourantPairing.map_smul, map_add, map_smul, higherCourantLocality_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, pr1Star_anchorCoboundary]
  refine Prod.ext (by simp) ?_; ext x w
  simp only [Prod.snd_add, Prod.smul_snd, SmoothForm.add_toRoughForm,
    SmoothForm.smul_contMDiffMap_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.cast_apply, smul_eq_mul, mextDerivₗ_apply, LinearMap.smul_apply]
  have hf := mextDeriv_fun_smul (f.contMDiff.mdifferentiableAt (by simp))
    ((higherCourantPairing u v).mdifferentiableAt x) w
  rw [show (fun y ↦ f y • (higherCourantPairing u v).1 y) =
    (f • higherCourantPairing u v).1 from funext fun y ↦ by
      ext z
      rw [ContinuousAlternatingMap.smul_apply, SmoothForm.smul_contMDiffMap_apply]] at hf
  rw [hf, add_comm, SmoothForm.coe_wedge, mextDerivₗ_apply, SmoothForm.coe_ofFunction]

variable (I M) in
/-- Higher-Courant algebroids as `LocalPreLeibnizAlgebroid`s (`main.tex:600`). -/
def higherCourantLocalPreLeibniz (p : ℕ) :
    LocalPreLeibnizAlgebroid (higherCourantAnchored I M p) where
  toLocalAlmostLeibnizAlgebroid :=
    localAlmostLeibniz_of_symmPart
      (higherCourantLeibniz I M p).toAlmostLeibnizAlgebroid (higherCourantLocality I M p)
      (fun u v ↦ higherCourantSectionEquiv.symm (0, mextDerivₗ I p (higherCourantPairing u v)))
      (fun u v ↦ by
        change (higherCourantLeibniz I M p).bracket u v +
          (higherCourantLeibniz I M p).bracket v u = _
        rw [higherCourantLeibniz_bracket, higherCourantLeibniz_bracket]
        exact higherDorfman_add_swap u v)
      higherCourant_symm_leibniz
  anchor_bracket u v := by
    rw [localAlmostLeibniz_of_symmPart_bracket]; exact higherDorfmanBracket_anchor_bracket u v

@[simp] theorem higherCourantLocalPreLeibniz_bracket (p : ℕ) :
    (higherCourantLocalPreLeibniz I M p).bracket = higherDorfmanBracket := by
  rw [higherCourantLocalPreLeibniz, localAlmostLeibniz_of_symmPart_bracket]; rfl

@[simp] theorem higherCourantLocalPreLeibniz_locality (p : ℕ) :
    (higherCourantLocalPreLeibniz I M p).locality = higherCourantLocality I M p := by
  rw [higherCourantLocalPreLeibniz, localAlmostLeibniz_of_symmPart_locality]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma pairedWedge_one_apply_cast {E₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [TopologicalSpace E₀] :
    ∀ (p : ℕ) (α : E₀ [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E₀ [⋀^Fin p]→L[ℝ] ℝ) (w : Fin (p + 1) → E₀),
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α ψ (w ∘ Fin.cast (Nat.add_comm 1 p)) =
        ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) * (α ![w k] * ψ (k.removeNth w))
  | 0, α, ψ, w => by
    have hcast : w ∘ Fin.cast (Nat.add_comm 1 0) = ![w 0] := by ext i; fin_cases i; rfl
    rw [hcast, ContinuousAlternatingMap.pairedWedge_apply_zero_right, Fin.sum_univ_one]
    simp [Subsingleton.elim ((0 : Fin 1).removeNth w) 0]
  | p + 1, α, ψ, w => by
    let u : E₀ := w 0; let wt : Fin (p + 1) → E₀ := Fin.tail w
    let vt : Fin (1 + p) → E₀ := wt ∘ Fin.cast (Nat.add_comm 1 p)
    have hcons : w ∘ Fin.cast (Nat.add_comm 1 (p + 1)) = Matrix.vecCons u vt := by
      ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
      (k := 0) (l := p) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α ψ u vt
    rw [hcons, ← ContinuousAlternatingMap.curryLeftTopological_apply_apply, hcur,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    have hα0 : (α.curryLeftTopological u) 0 = α ![w 0] := by
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      congr 1; ext i; fin_cases i; rfl
    have hψ0 : (vt ∘ Fin.cast (show 0 + (p + 1) = 0 + 1 + p by omega)) ∘
        Fin.cast (Nat.zero_add (p + 1)).symm = (0 : Fin (p + 2)).removeNth w := by ext i; rfl
    have hsum : (∑ j : Fin (p + 1), (-1 : ℝ) ^ (j : ℕ) *
        (α ![wt j] * (ψ.curryLeftTopological u) (j.removeNth wt))) =
        ∑ j : Fin (p + 1), (-1 : ℝ) ^ (j : ℕ) * (α ![w j.succ] * ψ (j.succ.removeNth w)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
        show Matrix.vecCons u (j.removeNth wt) = j.succ.removeNth w from by
          ext i; cases i using Fin.cases with
          | zero => simp [Fin.removeNth_apply, Fin.succ_ne_zero, u]
          | succ k => simp [Fin.removeNth_apply, wt, Fin.tail]]; rfl
    rw [hα0, hψ0, show (-1 : ℝ) ^ (0 + 1) = -1 from by simp, neg_one_smul,
      pairedWedge_one_apply_cast p α (ψ.curryLeftTopological u) wt, hsum,
      ContinuousLinearMap.mul_apply']
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_mul, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smoothForm_wedge_one_apply {p : ℕ} (α : SmoothForm I M ℝ 1)
    (ψ : SmoothForm I M ℝ p) (x : M) (w : Fin (p + 1) → TangentSpace I x) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
      (SmoothForm.wedge α ψ)).1 x w =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) * (α.1 x ![w k] * ψ.1 x (k.removeNth w)) := by
  rw [SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  exact pairedWedge_one_apply_cast p (α.1 x) (ψ.1 x) w

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma section_sum_apply {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
    [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    {ι : Type*} (s : Finset ι) (f : ι → Cₛ^∞⟮I; F', V'⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smoothForm_zero_apply {k : ℕ} (x : M) (w : Fin k → TangentSpace I x) :
    (0 : SmoothForm I M ℝ k).1 x w = 0 := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma smoothForm_sum_apply {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothForm I M ℝ k) (x : M) (w : Fin k → TangentSpace I x) :
    (∑ i ∈ s, f i).1 x w = ∑ i ∈ s, (f i).1 x w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, smoothForm_zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ih]

/-- `traceContractL (higherCourantLocality I M p) conn u v` always has vanishing `TM` component. -/
theorem traceContractL_higherCourantLocality_fst {p : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    (higherCourantSectionEquiv
      (traceContractL (higherCourantLocality I M p) conn u v)).1 = 0 := by
  ext x
  obtain ⟨_, _, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame
    (I := I) (F := HigherCourantFiber E p) (V := HigherCourantBundle I M p) x
  rw [higherCourantSectionEquiv_apply_fst,
    traceContractL_eq_sum_at (higherCourantLocality I M p) conn u v α X (fun s ↦ hdual x hxU s),
    ContMDiffSection.coe_zero, Pi.zero_apply, Prod.fst_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [higherCourantLocality_apply, higherCourantSectionEquiv_symm_apply]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private def hcProjVec {p : ℕ} :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (LinearMap.fst C^∞⟮I, M; ℝ⟯ _ _).comp
    (higherCourantSectionEquiv (I := I) (M := M) (p := p)).toLinearMap

omit [FiniteDimensional ℝ E] [T2Space M] in
private def hcProjForm {p : ℕ} :
    Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
        fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯ where
  toFun s := (higherCourantSectionEquiv s).2.toContMDiffSection
  map_add' _ _ := by ext y; simp [SmoothForm.toContMDiffSection_apply]
  map_smul' _ _ := by ext y; simp [SmoothForm.toContMDiffSection_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma hcProjForm_inclVec {p : ℕ}
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    hcProjForm (higherCourantInclVec (p := p) Z) = 0 := by
  ext y w
  simp [hcProjForm, higherCourantSectionEquiv_inclVec]

private def hcSumX {p nT nF : ℕ}
    (YT : Fin nT → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ζF : Fin nF → Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
      fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯) :
    Fin nT ⊕ Fin nF → Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯ :=
  Sum.elim (fun r ↦ higherCourantInclVec (YT r)) fun s ↦
    higherCourantSectionEquiv.symm (0, SmoothForm.ofContMDiffSection (ζF s))

private def hcSumAlpha {p nT nF : ℕ}
    (βT : Fin nT → EOneForm I E (TangentSpace I : M → Type _))
    (γF : Fin nF → EOneForm I (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ)) :
    Fin nT ⊕ Fin nF → EOneForm I (HigherCourantFiber E p) (HigherCourantBundle I M p) :=
  Sum.elim (fun r ↦ (βT r).comp hcProjVec) fun s ↦ (γF s).comp hcProjForm

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma hcSumDual {p nT nF : ℕ} {x : M}
    (YT : Fin nT → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (βT : Fin nT → EOneForm I E (TangentSpace I : M → Type _))
    (hdualT : ∀ s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      s x = ∑ r : Fin nT, (βT r s x) • YT r x)
    (ζF : Fin nF → Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
      fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯)
    (γF : Fin nF → EOneForm I (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ))
    (hdualF : ∀ s : Cₛ^∞⟮I; E [⋀^Fin (p + 1)]→L[ℝ] ℝ,
        fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ⟯,
      s x = ∑ i : Fin nF, (γF i s x) • ζF i x)
    (s : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) :
    s x = ∑ i : Fin nT ⊕ Fin nF, (hcSumAlpha βT γF i s x) • hcSumX YT ζF i x := by
  rw [Fintype.sum_sum_type]; refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    have h0 : (∑ i : Fin nF,
        ((hcSumAlpha βT γF (Sum.inr i) s x) • hcSumX YT ζF (Sum.inr i) x).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Prod.smul_fst, hcSumX, Sum.elim_inr, higherCourantSectionEquiv_symm_apply]
        dsimp only
        rw [ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero]
    rw [h0, add_zero, ← higherCourantSectionEquiv_apply_fst s x,
      hdualT (higherCourantSectionEquiv s).1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Prod.smul_fst]; rfl
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    have h0 : (∑ i : Fin nT,
        ((hcSumAlpha βT γF (Sum.inl i) s x) • hcSumX YT ζF (Sum.inl i) x).2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Prod.smul_snd]; change _ • ((higherCourantInclVec (YT i) x).2) = 0
        rw [higherCourantInclVec_apply, smul_zero]
    rw [h0, zero_add]
    have hsnd : (s x).2 = hcProjForm s x := by
      change (s x).2 = (higherCourantSectionEquiv s).2.toContMDiffSection x
      rw [SmoothForm.toContMDiffSection_apply, higherCourantSectionEquiv_apply_snd]
    rw [hsnd, hdualF (hcProjForm s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Prod.smul_snd, hcSumX, Sum.elim_inr, higherCourantSectionEquiv_symm_apply]
    dsimp only
    rw [ofContMDiffSection_succ_apply]; rfl

private lemma hcPr1StarInr {p nT nF : ℕ}
    (βT : Fin nT → EOneForm I E (TangentSpace I : M → Type _))
    (γF : Fin nF → EOneForm I (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ))
    (s' : Fin nF) : pr1Star (hcSumAlpha βT γF (Sum.inr s')) = 0 := by
  ext y v₀; obtain ⟨Z, rfl⟩ := exists_vec_section_eq y v₀; rw [pr1Star_apply_vec]
  change γF s' (hcProjForm (higherCourantInclVec (p := p) Z)) y = 0
  rw [hcProjForm_inclVec, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply]

private lemma hcPr1StarInl {p nT nF : ℕ}
    (βT : Fin nT → EOneForm I E (TangentSpace I : M → Type _))
    (γF : Fin nF → EOneForm I (E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ))
    (r : Fin nT) (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (pr1Star (hcSumAlpha βT γF (Sum.inl r))).1 x ![Z x] = βT r Z x := by
  rw [pr1Star_apply_vec]; change βT r (higherCourantSectionEquiv _).1 x = _
  rw [higherCourantSectionEquiv_inclVec]

private lemma hcPairing_conn_inclVec {p nT : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯)
    (YT : Fin nT → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (βT : Fin nT → EOneForm I E (TangentSpace I : M → Type _)) {x : M}
    (hdualT : ∀ s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      s x = ∑ r : Fin nT, (βT r s x) • YT r x)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (w : Fin p → TangentSpace I x) :
    (higherCourantPairing (conn (higherCourantInclVec Z) u) v).1 x w =
      ∑ r : Fin nT, βT r Z x *
        (higherCourantPairing (conn (higherCourantInclVec (YT r)) u) v).1 x w := by
  have hZ : higherCourantInclVec (p := p) Z x = (∑ r : Fin nT,
      (ContMDiffMap.const (βT r Z x) : C^∞⟮I, M; ℝ⟯) • higherCourantInclVec (YT r)) x := by
    have hterm (r : Fin nT) :
        ((ContMDiffMap.const (βT r Z x) : C^∞⟮I, M; ℝ⟯) •
          higherCourantInclVec (p := p) (YT r)) x =
        (βT r Z x • YT r x, (0 : TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ)) := by
      rw [ContMDiffSection.smul_apply, higherCourantInclVec_apply, Prod.smul_mk, smul_zero]; rfl
    have hsum_mk : ∀ (s : Finset (Fin nT)),
        (∑ r ∈ s, (βT r Z x • YT r x, (0 : TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ))) =
          (∑ r ∈ s, βT r Z x • YT r x, 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Prod.mk_add_mk, add_zero]
    rw [section_sum_apply, Finset.sum_congr rfl fun r _ ↦ hterm r, hsum_mk,
      higherCourantInclVec_apply, hdualT Z]
  have hconn : conn (higherCourantInclVec Z) u x = (∑ r : Fin nT,
      (ContMDiffMap.const (βT r Z x) : C^∞⟮I, M; ℝ⟯) •
        conn (higherCourantInclVec (YT r)) u) x := by
    rw [eConn_eq_of_section_eq_left conn hZ]; change (conn.nabla (∑ r : Fin nT, _)) u x = _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have hpair_pt : ∀ s₁ s₂ : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯,
      s₁ x = s₂ x → (higherCourantPairing s₁ v).1 x = (higherCourantPairing s₂ v).1 x :=
    fun s₁ s₂ hs ↦ by ext w'; simp only [higherCourantPairing_apply, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply,
      higherCourantSectionEquiv_apply_fst, higherCourantSectionEquiv_apply_snd, hs]
  rw [hpair_pt _ _ hconn, map_sum, LinearMap.sum_apply, smoothForm_sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, SmoothForm.smul_contMDiffMap_apply]
  change βT r Z x • _ = _
  rw [smul_eq_mul]

/-- Exact contraction formula for `traceContractL (higherCourantLocality I M p) conn u v` in all
degrees `p : ℕ`: evaluated on `W : Fin (p + 1) → 𝔛(M)` at `x : M`, its `(p + 1)`-form component
is `∑ k, (-1)^k * g(∇_{(W k, 0)} u, v)_x(k.removeNth W)`. -/
theorem traceContractL_higherCourantLocality_snd {p : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯)
    (W : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ((higherCourantSectionEquiv
      (traceContractL (higherCourantLocality I M p) conn u v)).2).1 x (fun j ↦ W j x) =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
        (higherCourantPairing (conn (higherCourantInclVec (W k)) u) v).1 x
          (k.removeNth (fun j ↦ W j x)) := by
  obtain ⟨nT, _, _, hxUT, YT, βT, hdualT, -⟩ :=
    exists_local_dual_frame (I := I) (F := E) (V := (TangentSpace I : M → Type _)) x
  obtain ⟨nF, _, _, hxUF, ζF, γF, hdualF, -⟩ := exists_local_dual_frame
    (I := I) (F := E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ) x
  have htr2 := congrArg (fun p₀ : HigherCourantBundle I M p x ↦ p₀.2 (fun j ↦ W j x))
    (traceContractL_eq_sum_at (higherCourantLocality I M p) conn u v (hcSumAlpha βT γF)
      (hcSumX YT ζF) (hcSumDual YT βT (fun s ↦ hdualT x hxUT s) ζF γF (fun s ↦ hdualF x hxUF s)))
  rw [higherCourantSectionEquiv_apply_snd, htr2, Prod.snd_sum,
    ContinuousAlternatingMap.sum_apply]
  simp only [higherCourantLocality_apply, higherCourantSectionEquiv_symm_apply,
    Fintype.sum_sum_type]
  have hsum_inr :
      (∑ s' : Fin nF,
        ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (pr1Star (hcSumAlpha βT γF (Sum.inr s')))
            (higherCourantPairing (conn (hcSumX YT ζF (Sum.inr s')) u) v))).1 x
          fun j ↦ W j x)) = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ by
      rw [hcPr1StarInr, map_zero, LinearMap.zero_apply, map_zero, smoothForm_zero_apply]
  rw [hsum_inr, add_zero]
  have hinl (r : Fin nT) :
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (pr1Star (hcSumAlpha βT γF (Sum.inl r)))
            (higherCourantPairing (conn (hcSumX YT ζF (Sum.inl r)) u) v))).1 x (fun j ↦ W j x) =
        ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) * (βT r (W k) x *
          (higherCourantPairing (conn (higherCourantInclVec (YT r)) u) v).1 x
            (k.removeNth (fun j ↦ W j x))) := by
    rw [smoothForm_wedge_one_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcPr1StarInl]; rfl
  rw [Finset.sum_congr rfl fun r _ ↦ hinl r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum,
    hcPairing_conn_inclVec conn u v YT βT (fun s ↦ hdualT x hxUT s) (W k)]

/-- Sum of `traceContractL (higherCourantLocality I M p)` in `(u, v)` and `(v, u)` (`main.tex:608`).
-/
theorem traceContractL_higherCourantLocality_add_snd {p : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn)
    (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯)
    (W : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ((higherCourantSectionEquiv (traceContractL (higherCourantLocality I M p) conn u v +
        traceContractL (higherCourantLocality I M p) conn v u)).2).1 x (fun j ↦ W j x) =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
        (higherCourantPairing (conn (higherCourantInclVec (W k)) u) v +
          higherCourantPairing u (conn (higherCourantInclVec (W k)) v)).1 x
            (k.removeNth (fun j ↦ W j x)) := by
  rw [map_add, Prod.snd_add, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, traceContractL_higherCourantLocality_snd,
    traceContractL_higherCourantLocality_snd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [higherCourantPairing_symm (conn (higherCourantInclVec (W k)) v) u]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]; ring

/-- **Repaired `pc5` (all `p : ℕ`)**: admissibility of `conn` on `(𝕋^{p+1} M, ρ, [·, ·]_D)` for
`^g L` holds if and only if the antisymmetrized exterior derivative identity holds along `TM`. -/
theorem higherCourant_isAdmissibleConn_iff {p : ℕ}
    (conn : (higherCourantAnchored I M p).LinearEConn) :
    IsAdmissibleConn (higherCourantLeibniz I M p).toAlmostLeibnizAlgebroid
        (higherCourantLocality I M p) conn ↔
      ∀ (W : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (u v : Cₛ^∞⟮I; HigherCourantFiber E p, HigherCourantBundle I M p⟯) (x : M),
        (mextDerivₗ I p (higherCourantPairing u v)).1 x (fun j ↦ W j x) =
          ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
            (higherCourantPairing (conn (higherCourantInclVec (W k)) u) v +
              higherCourantPairing u (conn (higherCourantInclVec (W k)) v)).1 x
                (k.removeNth (fun j ↦ W j x)) := by
  rw [isAdmissibleConn_iff]; constructor
  · intro h W u v x
    have huv := congrArg (fun s ↦ (higherCourantSectionEquiv s).2.1 x (fun j ↦ W j x)) (h u v)
    rw [higherCourantLeibniz_bracket, higherCourantLeibniz_bracket, higherDorfman_add_swap,
      LinearEquiv.apply_symm_apply] at huv
    simpa only [traceContractL_higherCourantLocality_add_snd] using huv
  · intro h u v; apply higherCourantSectionEquiv.injective
    rw [higherCourantLeibniz_bracket, higherCourantLeibniz_bracket, higherDorfman_add_swap,
      LinearEquiv.apply_symm_apply]
    refine Prod.ext (by rw [map_add, Prod.fst_add, traceContractL_higherCourantLocality_fst,
      traceContractL_higherCourantLocality_fst, add_zero]) ?_
    ext x w
    have hsec (j : Fin (p + 1)) :
        ∃ Wj : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, Wj x = w j :=
      let ⟨f, hf, hfx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (w j); ⟨⟨f, hf⟩, hfx⟩
    choose W hWx using hsec
    rw [← funext hWx, h W u v x, ← traceContractL_higherCourantLocality_add_snd]

section DegreeZeroConsistency

/-- At `p = 0` (`p_paper = 1`), sections of `HigherCourantBundle I M 0` identify `C^∞`-linearly
with `TauCeti.GeneralizedTangentSection I M`. -/
abbrev higherCourantZeroEquiv :
    Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯]
      TauCeti.GeneralizedTangentSection I M :=
  higherCourantSectionEquiv

omit [T2Space M] in
theorem higherCourantAnchored_zero_anchorField
    (u : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) :
    (higherCourantAnchored I M 0).anchorField u =
      TauCeti.courantAnchor (higherCourantZeroEquiv u) := by
  rw [higherCourantAnchored_anchorField, TauCeti.courantAnchor_apply]

omit [T2Space M] in
theorem higherDorfmanBracket_zero_eq
    (u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) :
    higherCourantZeroEquiv (higherDorfmanBracket u v) =
      TauCeti.dorfmanBracket (higherCourantZeroEquiv u) (higherCourantZeroEquiv v) := by
  rw [higherDorfmanBracket_apply]
  exact Prod.ext (TauCeti.dorfmanBracket_fst _ _).symm (TauCeti.dorfmanBracket_snd _ _).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem higherCourantPairing_zero_eq
    (u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) (x : M) :
    (higherCourantPairing u v).1 x 0 =
      TauCeti.courantPairing (higherCourantZeroEquiv u) (higherCourantZeroEquiv v) x := by
  have hvec (y : TangentSpace I x) : Matrix.vecCons y (0 : Fin 0 → TangentSpace I x) = ![y] := by
    ext i; fin_cases i; rfl
  rw [higherCourantPairing_apply, TauCeti.courantPairing_apply, SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply,
    SmoothForm.interior_apply, hvec, hvec, add_comm]

omit [T2Space M] in
/-- Consistency check (`ec31b`) at `p = 0` (`p_paper = 1`):
`ι_{ρ(w)} d(g(u, v)) = d(g(u, v))(ρ(w)) = ρ(w)(g(u, v))`. -/
theorem higherCourant_zero_ec31b
    (w u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯) (x : M) :
    ((mextDerivₗ I 0 (higherCourantPairing u v)).interior
        ((higherCourantAnchored I M 0).anchorField w)).1 x 0 =
      (mextDerivₗ I 0 (higherCourantPairing u v)).1 x
        ![(higherCourantAnchored I M 0).anchorField w x] ∧
    (mextDerivₗ I 0 (higherCourantPairing u v)).1 x
        ![(higherCourantAnchored I M 0).anchorField w x] =
      (higherCourantAnchored I M 0).anchorDeriv w
        (TauCeti.courantPairing (higherCourantZeroEquiv u) (higherCourantZeroEquiv v)) x :=
  ⟨by rw [SmoothForm.interior_apply]; congr 1; ext i; fin_cases i; rfl, by
    rw [mextDerivₗ_zero_apply, higherCourantAnchored_anchorField, higherCourantAnchored_anchorDeriv,
      ContMDiffSection.vectorFieldDerivation_apply_apply, show (fun y ↦
        (higherCourantPairing u v).1 y 0) = TauCeti.courantPairing (higherCourantZeroEquiv u)
        (higherCourantZeroEquiv v) from funext (higherCourantPairing_zero_eq u v)]⟩

/-- At `p = 0` (`p_paper = 1`), `ec31` (with `ι_{ρ(w)}`) implies admissibility for
`higherCourantLocality`. -/
theorem higherCourant_zero_isAdmissibleConn_of_ec31
    (conn : (higherCourantAnchored I M 0).LinearEConn)
    (hec31 : ∀ w u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯,
      (mextDerivₗ I 0 (higherCourantPairing u v)).interior
          ((higherCourantAnchored I M 0).anchorField w) =
        higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v)) :
    IsAdmissibleConn (higherCourantLeibniz I M 0).toAlmostLeibnizAlgebroid
      (higherCourantLocality I M 0) conn := by
  rw [higherCourant_isAdmissibleConn_iff]; intro W u v x
  have h0 := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x 0)
    (hec31 (higherCourantInclVec (p := 0) (W 0)) u v)
  rw [SmoothForm.interior_apply, higherCourantAnchored_anchorField,
    higherCourantSectionEquiv_inclVec,
    show Matrix.vecCons (W 0 x) (0 : Fin 0 → TangentSpace I x) = fun j ↦ W j x from
      funext fun i ↦ by fin_cases i; rfl] at h0
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, h0,
    Subsingleton.elim ((0 : Fin 1).removeNth fun j ↦ W j x) 0]

/-- At `p = 0` (`p_paper = 1`), admissibility together with `ker ρ`-compatibility yields `ec31`
(with `ι_{ρ(w)}`). -/
theorem higherCourant_zero_ec31_of_isAdmissibleConn
    (conn : (higherCourantAnchored I M 0).LinearEConn)
    (hadm : IsAdmissibleConn (higherCourantLeibniz I M 0).toAlmostLeibnizAlgebroid
      (higherCourantLocality I M 0) conn)
    (hker : ∀ (η : SmoothForm I M ℝ 1)
      (u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯),
      higherCourantPairing (conn (higherCourantSectionEquiv.symm (0, η)) u) v +
        higherCourantPairing u (conn (higherCourantSectionEquiv.symm (0, η)) v) = 0) :
    ∀ w u v : Cₛ^∞⟮I; HigherCourantFiber E 0, HigherCourantBundle I M 0⟯,
      (mextDerivₗ I 0 (higherCourantPairing u v)).interior
          ((higherCourantAnchored I M 0).anchorField w) =
        higherCourantPairing (conn w u) v + higherCourantPairing u (conn w v) := by
  have hadm' := (higherCourant_isAdmissibleConn_iff conn).mp hadm
  intro w u v; ext x k; have hk : k = 0 := Subsingleton.elim _ _; subst hk
  let W₀ := (higherCourantSectionEquiv w).1; let η₀ := (higherCourantSectionEquiv w).2
  have hw_split : w = higherCourantInclVec W₀ + higherCourantSectionEquiv.symm (0, η₀) := by
    apply higherCourantSectionEquiv.injective
    rw [map_add, higherCourantSectionEquiv_inclVec, LinearEquiv.apply_symm_apply]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have h1 := hadm' (fun _ ↦ W₀) u v x
  rw [Fin.sum_univ_one, show (0 : Fin 1).removeNth (fun _ : Fin 1 ↦ W₀ x) = 0 from
    Subsingleton.elim _ _] at h1
  simp only [Fin.val_zero, pow_zero, one_mul] at h1
  have hkerx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x 0) (hker η₀ u v)
  rw [smoothForm_zero_apply] at hkerx
  rw [SmoothForm.interior_apply, higherCourantAnchored_anchorField]
  change (mextDerivₗ I 0 (higherCourantPairing u v)).1 x (Matrix.vecCons (W₀ x) 0) = _
  rw [show Matrix.vecCons (W₀ x) 0 = fun _ : Fin 1 ↦ W₀ x from by ext j; fin_cases j; rfl,
    h1, hw_split]
  simp only [map_add, LinearMap.add_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply] at hkerx ⊢
  linarith

end DegreeZeroConsistency

end LocalityAndAdmissibility

end WithFiniteDim

end HigherCourant

end Papers.arxiv_2108_10199
