module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2104_01574.Theorem2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Surfaces, the shoe surface, central projection, and Clairaut equation (Example 4.3)

Formalization of Example 4.3 (1)–(2) (`\label{example2}`, Section 4) of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022) in Lean with
standard Lean axioms:
* General graph surfaces `φ(x, y) = (x, y, φ₁(x, y))` with unique critical point at `0`, moving
  frame `{v₀, v₁, v₂}`, and uniqueness of envelopes when the singular set of `ν` has measure zero.
* Specialization to the shoe surface `φ₁(x, y) = x³/3 - y²/2`, regular-point characterization
  `p 0 ≠ 0`, and comparison with the classical discriminant along the parabolic line `p 0 = 0`.
* Central projection `ν : ℝⁿ → Sⁿ`, inverse `centralProjInv` on `lowerHemi n`, global creativity
  and unique envelopes, the Clairaut equation equivalence, and constant support specialization.
-/

public section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Private coordinate, frame, and derivative helpers -/

section Helpers

private abbrev e0_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private abbrev e1_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private abbrev amb3 (x y z : ℝ) : AmbientSpace 2 := WithLp.toLp 2 ![x, y, z]

private lemma euc2_eq_span (v : EuclideanSpace ℝ (Fin 2)) : v = v 0 • e0_2 + v 1 • e1_2 := by
  ext i; fin_cases i <;> simp

private lemma amb3_eq_smul (x y z : ℝ) :
    amb3 x y z = x • amb3 1 0 0 + y • amb3 0 1 0 + z • amb3 0 0 1 := by
  ext i; fin_cases i <;> simp

private lemma amb3_smul (a x y z : ℝ) : a • amb3 x y z = amb3 (a * x) (a * y) (a * z) := by
  ext i; fin_cases i <;> simp

private lemma amb3_cross (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    WithLp.toLp 2 ((amb3 x₁ y₁ z₁ : Fin 3 → ℝ) ⨯₃ (amb3 x₂ y₂ z₂ : Fin 3 → ℝ)) =
      amb3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma inner_amb3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪amb3 x₁ y₁ z₁, amb3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

private lemma norm_sq_amb3 (x y z : ℝ) : ‖amb3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_amb3]; ring

private lemma inner_eq_dotProduct_amb2 (x y : AmbientSpace 2) :
    ⟪x, y⟫_ℝ = (x : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma contDiff_coord2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma contDiff_amb3 {f g h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun p ↦ amb3 (f p) (g p) (h p)) := by
  rw [show (fun p ↦ amb3 (f p) (g p) (h p)) =
      fun p ↦ f p • amb3 1 0 0 + g p • amb3 0 1 0 + h p • amb3 0 0 1 from
    funext fun p ↦ amb3_eq_smul (f p) (g p) (h p)]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

private lemma contMDiffOn_amb3 {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f g h : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f s)
    (hg : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ g s) (hh : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ h s) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (fun p ↦ amb3 (f p) (g p) (h p)) s := by
  rw [show (fun p ↦ amb3 (f p) (g p) (h p)) =
      fun p ↦ f p • amb3 1 0 0 + g p • amb3 0 1 0 + h p • amb3 0 0 1 from
    funext fun p ↦ amb3_eq_smul (f p) (g p) (h p)]
  exact ((hf.smul contMDiffOn_const).add (hg.smul contMDiffOn_const)).add
    (hh.smul contMDiffOn_const)

private lemma mvfderiv_euc2_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) f p v = fderiv ℝ f p (NormedSpace.fromTangentSpace p v) := by simp

private lemma mvfderiv_comp_subtype_val_opens {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (U : Opens N) (f : N → F)
    (x : U) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (f ∘ (Subtype.val : U → N)) x v =
      mvfderiv (𝓡 n) f (x : N) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) x v) :=
  (mvfderiv_apply_eq_mfderiv_apply (f ∘ (Subtype.val : U → N)) x v).trans <|
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := f) (x := x) v).trans <|
    (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, F) f (x : N))
      (TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v).symm).trans
    (mvfderiv_apply_eq_mfderiv_apply f (x : N) _).symm

private lemma fderiv_apply_eq_deriv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {p v : E}
    (hG : DifferentiableAt ℝ G p) {d : F}
    (hd : HasDerivAt (fun t : ℝ ↦ G (p + t • v)) d 0) : fderiv ℝ G p v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hfd : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  exact ((hfd.comp_hasDerivAt 0 hline).congr_deriv (by simp)).unique hd

private lemma hasDerivAt_smul_inv_sqrt_amb3 {x y z D : ℝ → ℝ} {dx dy dz dD r : ℝ}
    (hx : HasDerivAt x dx r) (hy : HasDerivAt y dy r) (hz : HasDerivAt z dz r)
    (hD : HasDerivAt D dD r) (hD_pos : 0 < D r) :
    HasDerivAt (fun t ↦ (1 / √(D t)) • amb3 (x t) (y t) (z t))
      ((1 / (2 * √(D r) ^ 3)) • amb3 (2 * dx * D r - x r * dD)
        (2 * dy * D r - y r * dD) (2 * dz * D r - z r * dD)) r := by
  have hsq_pos : 0 < √(D r) := Real.sqrt_pos.mpr hD_pos
  have hvec : HasDerivAt (fun t ↦ amb3 (x t) (y t) (z t)) (amb3 dx dy dz) r := by
    rw [show (fun t ↦ amb3 (x t) (y t) (z t)) =
        fun t ↦ x t • amb3 1 0 0 + y t • amb3 0 1 0 + z t • amb3 0 0 1 from
      funext fun t ↦ amb3_eq_smul (x t) (y t) (z t)]
    exact (((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)).congr_deriv
      (amb3_eq_smul dx dy dz).symm
  have hsqrt := (Real.hasDerivAt_sqrt hD_pos.ne').comp r hD
  refine ((hasDerivAt_const r (1 : ℝ)).div hsqrt hsq_pos.ne' |>.smul hvec).congr_deriv ?_
  ext i; fin_cases i <;>
  · simp [Pi.div_apply]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hD_pos.le]; ring

private lemma hasDerivAt_div_sqrt_real {num D : ℝ → ℝ} {dnum dD r : ℝ}
    (hnum : HasDerivAt num dnum r) (hD : HasDerivAt D dD r) (hD_pos : 0 < D r) :
    HasDerivAt (fun t ↦ num t / √(D t)) ((2 * dnum * D r - num r * dD) / (2 * √(D r) ^ 3)) r := by
  have hsq_pos : 0 < √(D r) := Real.sqrt_pos.mpr hD_pos
  have hsqrt := (Real.hasDerivAt_sqrt hD_pos.ne').comp r hD
  refine (hnum.div hsqrt hsq_pos.ne').congr_deriv ?_
  dsimp only [Function.comp_def]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hD_pos.le]; ring

private lemma ambientSpace_two_eq_orthonormal_frame {v₀ v₁ v₂ : AmbientSpace 2}
    (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1)
    (h01 : ⟪v₀, v₁⟫_ℝ = 0) (h02 : ⟪v₀, v₂⟫_ℝ = 0) (h12 : ⟪v₁, v₂⟫_ℝ = 0)
    (X : AmbientSpace 2) :
    X = ⟪X, v₀⟫_ℝ • v₀ + ⟪X, v₁⟫_ℝ • v₁ + ⟪X, v₂⟫_ℝ • v₂ := by
  have horth : Orthonormal ℝ ![v₀, v₁, v₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h01, h02, h12, real_inner_comm]
  let b := OrthonormalBasis.mk horth
    (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  simpa [b, Fin.sum_univ_three, add_assoc, real_inner_comm] using (b.sum_repr' X).symm

private lemma isGaussMap_restrict_opens {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (U : Opens N)
    {f : N → AmbientSpace n} {ν : N → UnitSphere n} (h : IsGaussMap f ν) :
    IsGaussMap (f ∘ (Subtype.val : U → N)) (ν ∘ (Subtype.val : U → N)) :=
  ⟨h.smooth_f.comp contMDiff_subtype_val, h.smooth_ν.comp contMDiff_subtype_val, fun x v ↦ by
    rw [mvfderiv_comp_subtype_val_opens U f x v]; exact h.orthogonal (x : N) _⟩

private lemma contMDiffAt_totalSpaceMk_mvfderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ξ : M → ℝ} {y₀ : M} (hξ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ξ y₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : M ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) y (mvfderiv I ξ y) : TauCeti.CotangentBundle I M)) y₀ := by
  rw [TauCeti.contMDiffAt_hom_bundle_iff]; intro v; rw [Bundle.contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_proj (TangentSpace I), (hξ.contMDiffAt_mvfderiv_apply (p := ⟨y₀, v⟩)
    (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

end Helpers

/-! ### Example 4.3 (1): General graph surfaces with a unique critical point -/

section Example4_3_1_General

/-- The graph immersion `φ(x, y) = (x, y, φ₁(x, y))` of a scalar function `φ₁ : ℝ² → ℝ`. -/
@[expose]
def graphMap (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    AmbientSpace 2 := WithLp.toLp 2 ![p 0, p 1, φ₁ p]

/-- Evaluation lemma for `graphMap`. -/
@[simp]
theorem graphMap_apply (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    graphMap φ₁ p = WithLp.toLp 2 ![p 0, p 1, φ₁ p] := rfl

/-- Smoothness of `graphMap φ₁` whenever `φ₁` is smooth. -/
theorem contDiff_graphMap {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) :
    ContDiff ℝ ∞ (graphMap φ₁) := contDiff_amb3 (contDiff_coord2 0) (contDiff_coord2 1) hφ₁

/-- The directional derivative of `graphMap φ₁` along `v` at `p`. -/
theorem fderiv_graphMap_apply {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ₁ : DifferentiableAt ℝ φ₁ p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (graphMap φ₁) p v = WithLp.toLp 2 ![v 0, v 1, fderiv ℝ φ₁ p v] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd : HasFDerivAt (graphMap φ₁) ((p0.smulRight (amb3 1 0 0) + p1.smulRight (amb3 0 1 0)) +
      (fderiv ℝ φ₁ p).smulRight (amb3 0 0 1)) p := by
    rw [show graphMap φ₁ = fun q ↦ p0 q • amb3 1 0 0 + p1 q • amb3 0 1 0 + φ₁ q • amb3 0 0 1 from
      funext fun q ↦ amb3_eq_smul (q 0) (q 1) (φ₁ q)]
    exact ((p0.hasFDerivAt.smul_const _).add (p1.hasFDerivAt.smul_const _)).add
      (hφ₁.hasFDerivAt.smul_const _)
  rw [hfd.fderiv]; ext i; fin_cases i <;> simp [p0, p1]

/-- The partial derivatives `∂₀(graphMap φ₁)` and `∂₁(graphMap φ₁)` at `p`. -/
theorem fderiv_graphMap_basis {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ₁ : DifferentiableAt ℝ φ₁ p) :
    fderiv ℝ (graphMap φ₁) p (EuclideanSpace.single 0 1) =
        WithLp.toLp 2 ![1, 0, fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)] ∧
      fderiv ℝ (graphMap φ₁) p (EuclideanSpace.single 1 1) =
        WithLp.toLp 2 ![0, 1, fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)] :=
  ⟨by simp [fderiv_graphMap_apply hφ₁], by simp [fderiv_graphMap_apply hφ₁]⟩

/-- Unit normal map `ν(p) = (-∂₀φ₁(p), -∂₁φ₁(p), 1) / √((∂₀φ₁(p))² + (∂₁φ₁(p))² + 1)` of the
graph surface `graphMap φ₁`. -/
@[expose]
def graphNormal (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    UnitSphere 2 :=
  let dx := fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)
  let dy := fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)
  let s := dx ^ 2 + dy ^ 2 + 1
  ⟨(1 / √s) • WithLp.toLp 2 ![-dx, -dy, 1], by
    have hs_pos : 0 < s := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, div_pow, one_pow,
      Real.sq_sqrt hs_pos.le, norm_sq_amb3]
    dsimp only [s]; field_simp [hs_pos.ne']⟩

/-- Explicit ambient-space formula for `graphNormal φ₁ p`. -/
@[simp]
theorem coe_graphNormal (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (graphNormal φ₁ p : AmbientSpace 2) =
      (1 / √((fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)) ^ 2 +
        (fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)) ^ 2 + 1)) •
        WithLp.toLp 2 ![-(fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)),
          -(fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)), 1] := rfl

/-- `graphNormal φ₁ p` equals the normalized cross product `∂₀(graphMap φ₁) p ⨯₃ ∂₁(graphMap φ₁) p`.
-/
theorem coe_graphNormal_eq_normalized_cross {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ₁ : DifferentiableAt ℝ φ₁ p) :
    let c : AmbientSpace 2 :=
      WithLp.toLp 2 ((fderiv ℝ (graphMap φ₁) p (EuclideanSpace.single 0 1) : Fin 3 → ℝ) ⨯₃
        (fderiv ℝ (graphMap φ₁) p (EuclideanSpace.single 1 1) : Fin 3 → ℝ))
    c ≠ 0 ∧ (graphNormal φ₁ p : AmbientSpace 2) = ‖c‖⁻¹ • c := by
  intro c; obtain ⟨hd0, hd1⟩ := fderiv_graphMap_basis hφ₁
  set dx := fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)
  set dy := fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)
  have hc_eq : c = amb3 (-dx) (-dy) 1 := by
    dsimp only [c]; rw [hd0, hd1, amb3_cross]; ext i; fin_cases i <;> simp
  have hnorm_c : ‖c‖ = √(dx ^ 2 + dy ^ 2 + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg c), hc_eq, norm_sq_amb3]; congr 1; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun w : AmbientSpace 2 ↦ w 2) h0; rw [hc_eq] at h2; simp at h2
  exact ⟨hc_ne, by rw [coe_graphNormal, hnorm_c, hc_eq, one_div]⟩

/-- Smoothness of `graphNormal φ₁` as a map into `UnitSphere 2`. -/
theorem contMDiff_graphNormal {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (graphNormal φ₁) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hfd : ContDiff ℝ ∞ (fderiv ℝ φ₁) := hφ₁.fderiv_right (by simp)
  have hdx := (ContinuousLinearMap.apply ℝ ℝ e0_2).contDiff.comp hfd
  have hdy := (ContinuousLinearMap.apply ℝ ℝ e1_2).contDiff.comp hfd
  have hs_pos (p) : 0 < (fderiv ℝ φ₁ p e0_2) ^ 2 + (fderiv ℝ φ₁ p e1_2) ^ 2 + 1 := by positivity
  have hinv := (contDiff_const : ContDiff ℝ ∞ fun _ ↦ (1 : ℝ)).div
    ((((hdx.pow 2).add (hdy.pow 2)).add contDiff_const).sqrt fun p ↦ (hs_pos p).ne')
    fun p ↦ (Real.sqrt_pos.mpr (hs_pos p)).ne'
  exact (hinv.smul (contDiff_amb3 hdx.neg hdy.neg contDiff_const)).contMDiff.codRestrict_sphere _

/-- `graphNormal φ₁` is a Gauss mapping of `graphMap φ₁` everywhere on `ℝ²`. -/
theorem graphMap_isGaussMap {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) :
    IsGaussMap (graphMap φ₁) (graphNormal φ₁) := by
  refine ⟨(contDiff_graphMap hφ₁).contMDiff, contMDiff_graphNormal hφ₁, fun p v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace p v
  rw [mvfderiv_euc2_eq_fderiv, fderiv_graphMap_apply ((hφ₁.differentiable (by simp)) p),
    coe_graphNormal, real_inner_smul_right, inner_amb3,
    show fderiv ℝ φ₁ p w = w 0 * fderiv ℝ φ₁ p e0_2 + w 1 * fderiv ℝ φ₁ p e1_2 from by
      conv_lhs => rw [euc2_eq_span w]; simp [map_add, map_smul, smul_eq_mul]]
  ring

/-- `graphMap φ₁` is an envelope created by its own affine tangent plane family. -/
theorem graphMap_isEnvelope_self {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) :
    IsEnvelope (graphMap φ₁) (graphNormal φ₁) (graphMap φ₁) :=
  isEnvelope_self_iff_isGaussMap.mpr (graphMap_isGaussMap hφ₁)

/-- For any smooth `φ₁ : ℝ² → ℝ`, `hyperplaneFamily (graphMap φ₁) (graphNormal φ₁)` is creative
and creates an envelope. -/
theorem graphMap_isCreative_and_createsEnvelope {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ₁ : ContDiff ℝ ∞ φ₁) :
    IsCreative (graphMap φ₁) (graphNormal φ₁) ∧
      CreatesEnvelope (graphMap φ₁) (graphNormal φ₁) :=
  have henv := graphMap_isEnvelope_self hφ₁
  ⟨theorem1_part1.mp (createsEnvelope_def.mpr ⟨_, henv⟩), createsEnvelope_def.mpr ⟨_, henv⟩⟩

/-- The punctured plane `U = ℝ² \ {(0, 0)}` as an open submanifold. -/
@[expose]
def puncturedPlane2 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | p ≠ 0}, isOpen_ne⟩

/-- Membership characterization for `puncturedPlane2`. -/
@[simp]
theorem mem_puncturedPlane2_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ puncturedPlane2 ↔ p ≠ 0 := Iff.rfl

/-- Restriction of `graphMap φ₁` and `graphNormal φ₁` to `puncturedPlane2` preserves `IsGaussMap`,
`IsEnvelope`, `IsCreative`, and `CreatesEnvelope`. -/
theorem graphMap_punctured_isEnvelope {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) :
    let φU : puncturedPlane2 → AmbientSpace 2 := graphMap φ₁ ∘ Subtype.val
    let νU : puncturedPlane2 → UnitSphere 2 := graphNormal φ₁ ∘ Subtype.val
    IsGaussMap φU νU ∧ IsEnvelope φU νU φU ∧ IsCreative φU νU ∧ CreatesEnvelope φU νU := by
  have hg := isGaussMap_restrict_opens puncturedPlane2 (graphMap_isGaussMap hφ₁)
  have he : IsEnvelope (graphMap φ₁ ∘ Subtype.val) (graphNormal φ₁ ∘ Subtype.val)
      (graphMap φ₁ ∘ Subtype.val) := isEnvelope_self_iff_isGaussMap.mpr hg
  exact ⟨hg, he, theorem1_part1.mp (createsEnvelope_def.mpr ⟨_, he⟩),
    createsEnvelope_def.mpr ⟨_, he⟩⟩

/-- First vector `v₀(p) = graphNormal φ₁ p` of the adapted moving frame on `ℝ² \ {0}`. -/
@[expose]
def graphFrameV₀ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    AmbientSpace 2 := (graphNormal φ₁ p : AmbientSpace 2)

/-- Unnormalized tangent frame vector `e₂ - ⟪e₂, v₀(p)⟫ v₀(p)`. -/
@[expose]
def graphFrameW₁ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    AmbientSpace 2 :=
  WithLp.toLp 2 ![0, 0, 1] -
    ⟪WithLp.toLp 2 ![0, 0, (1 : ℝ)], graphFrameV₀ φ₁ p⟫_ℝ • graphFrameV₀ φ₁ p

/-- Second orthonormal frame vector `v₁(p) = normalized (e₂ - ⟪e₂, v₀(p)⟫ v₀(p))`. -/
@[expose]
def graphFrameV₁ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    AmbientSpace 2 := ‖graphFrameW₁ φ₁ p‖⁻¹ • graphFrameW₁ φ₁ p

/-- Third orthonormal frame vector `v₂(p) = v₀(p) ⨯₃ v₁(p)`. -/
@[expose]
def graphFrameV₂ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    AmbientSpace 2 :=
  WithLp.toLp 2 ((graphFrameV₀ φ₁ p : Fin 3 → ℝ) ⨯₃ (graphFrameV₁ φ₁ p : Fin 3 → ℝ))

private lemma sum_sq_partial_pos {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hnc : fderiv ℝ φ₁ p ≠ 0) :
    0 < (fderiv ℝ φ₁ p e0_2) ^ 2 + (fderiv ℝ φ₁ p e1_2) ^ 2 := by
  by_contra hle; push Not at hle
  have hsq : (fderiv ℝ φ₁ p e0_2) ^ 2 + (fderiv ℝ φ₁ p e1_2) ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  have h0 : fderiv ℝ φ₁ p e0_2 = 0 := by nlinarith
  have h1 : fderiv ℝ φ₁ p e1_2 = 0 := by nlinarith
  apply hnc; ext v; rw [euc2_eq_span v, map_add, map_smul, map_smul, h0, h1]; simp

/-- At every noncritical point `p` of `φ₁`, `graphNormal φ₁ p ≠ (0, 0, 1)` and
`graphFrameW₁ φ₁ p ≠ 0`, with explicit coordinate formulas for `v₁` and `v₂`. -/
theorem graphFrame_explicit {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : fderiv ℝ φ₁ p ≠ 0) :
    let dx := fderiv ℝ φ₁ p (EuclideanSpace.single 0 1)
    let dy := fderiv ℝ φ₁ p (EuclideanSpace.single 1 1)
    let r := dx ^ 2 + dy ^ 2; let s := r + 1
    (graphNormal φ₁ p : AmbientSpace 2) ≠ WithLp.toLp 2 ![0, 0, 1] ∧
      graphFrameW₁ φ₁ p ≠ 0 ∧
      graphFrameV₁ φ₁ p = (1 / √(r * s)) • WithLp.toLp 2 ![dx, dy, r] ∧
      graphFrameV₂ φ₁ p = (1 / √r) • WithLp.toLp 2 ![-dy, dx, 0] := by
  intro dx dy r s
  have hr_pos : 0 < r := sum_sq_partial_pos hnc
  have hs_pos : 0 < s := by linarith
  have hsq_r : 0 < √r := Real.sqrt_pos.mpr hr_pos
  have hsq_s : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hv₀ : graphFrameV₀ φ₁ p = (1 / √s) • amb3 (-dx) (-dy) 1 := rfl
  have hinner_e2 : ⟪amb3 0 0 1, graphFrameV₀ φ₁ p⟫_ℝ = 1 / √s := by
    rw [hv₀, real_inner_smul_right, inner_amb3]; ring
  have hw₁_eq : graphFrameW₁ φ₁ p = (1 / s) • amb3 dx dy r := by
    rw [graphFrameW₁, hinner_e2, hv₀, smul_smul, one_div_mul_one_div, Real.mul_self_sqrt hs_pos.le,
      amb3_smul, amb3_smul]; ext i; fin_cases i <;> simp [r, s]; field_simp [hs_pos.ne']; ring
  have hnorm_w₁ : ‖graphFrameW₁ φ₁ p‖ = √(r / s) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hw₁_eq, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hs_pos.le), mul_pow, div_pow, one_pow, norm_sq_amb3]
    congr 1; rw [show dx ^ 2 + dy ^ 2 + r ^ 2 = r * s by dsimp only [s]; ring]
    field_simp [hs_pos.ne']
  have hw₁_ne : graphFrameW₁ φ₁ p ≠ 0 :=
    norm_pos_iff.mp (hnorm_w₁ ▸ Real.sqrt_pos.mpr (div_pos hr_pos hs_pos))
  have hv₁_eq : graphFrameV₁ φ₁ p = (1 / √(r * s)) • amb3 dx dy r := by
    rw [graphFrameV₁, hnorm_w₁, hw₁_eq, smul_smul, Real.sqrt_div hr_pos.le,
      Real.sqrt_mul hr_pos.le, inv_div]; congr 1
    field_simp [hsq_r.ne', hsq_s.ne']; rw [Real.sq_sqrt hs_pos.le]
  have hv₂_eq : graphFrameV₂ φ₁ p = (1 / √r) • amb3 (-dy) dx 0 := by
    rw [graphFrameV₂, hv₀, hv₁_eq, Real.sqrt_mul hr_pos.le, amb3_smul, amb3_smul, amb3_cross,
      amb3_smul]; ext i; fin_cases i <;>
    · simp; field_simp [hsq_r.ne', hsq_s.ne']; rw [Real.sq_sqrt hs_pos.le]; dsimp only [s]; ring
  have hne_e2 : (graphNormal φ₁ p : AmbientSpace 2) ≠ amb3 0 0 1 := fun h0 ↦ by
    have h2 : ⟪amb3 0 0 1, graphFrameV₀ φ₁ p⟫_ℝ = 1 := by
      change ⟪amb3 0 0 1, (graphNormal φ₁ p : AmbientSpace 2)⟫_ℝ = 1; rw [h0, inner_amb3]; ring
    rw [hinner_e2, one_div, inv_eq_one, Real.sqrt_eq_one] at h2; linarith
  exact ⟨hne_e2, hw₁_ne, hv₁_eq, hv₂_eq⟩

/-- Smoothness of the adapted frame `{v₀, v₁, v₂}` on `ℝ² \ {0}`. -/
theorem contMDiffOn_graphFrame {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁)
    (hnoncrit : ∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 → fderiv ℝ φ₁ p ≠ 0) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₀ φ₁) {p | p ≠ 0} ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₁ φ₁) {p | p ≠ 0} ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₂ φ₁) {p | p ≠ 0} := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hv₀ : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₀ φ₁) :=
    contMDiff_coe_sphere.comp (contMDiff_graphNormal hφ₁)
  have hw₁ : ContDiff ℝ ∞ (graphFrameW₁ φ₁) :=
    have hv₀' := contMDiff_iff_contDiff.mp hv₀
    contDiff_const.sub ((contDiff_const.inner ℝ hv₀').smul hv₀')
  have hv₁ : ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₁ φ₁) {p | p ≠ 0} :=
    fun p hp ↦ by
      have hnz := (graphFrame_explicit (hnoncrit p hp)).2.1
      exact (((contDiffAt_norm ℝ hnz).comp p hw₁.contDiffAt).inv
        (norm_ne_zero_iff.mpr hnz) |>.smul hw₁.contDiffAt).contMDiffAt.contMDiffWithinAt
  have hv₂ : ContMDiffOn (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ (graphFrameV₂ φ₁) {p | p ≠ 0} := by
    have hc0 (j : Fin 3) :
        ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p ↦ graphFrameV₀ φ₁ p j) {p | p ≠ 0} :=
      ((EuclideanSpace.proj j : AmbientSpace 2 →L[ℝ] ℝ).contDiff.contMDiff.comp hv₀).contMDiffOn
    have hc1 (j : Fin 3) :
        ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p ↦ graphFrameV₁ φ₁ p j) {p | p ≠ 0} :=
      (EuclideanSpace.proj j : AmbientSpace 2 →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hv₁
    rw [show graphFrameV₂ φ₁ = fun p ↦ amb3
        (graphFrameV₀ φ₁ p 1 * graphFrameV₁ φ₁ p 2 - graphFrameV₀ φ₁ p 2 * graphFrameV₁ φ₁ p 1)
        (graphFrameV₀ φ₁ p 2 * graphFrameV₁ φ₁ p 0 - graphFrameV₀ φ₁ p 0 * graphFrameV₁ φ₁ p 2)
        (graphFrameV₀ φ₁ p 0 * graphFrameV₁ φ₁ p 1 -
          graphFrameV₀ φ₁ p 1 * graphFrameV₁ φ₁ p 0) from
      funext fun p ↦ by ext i; fin_cases i <;> simp [graphFrameV₂, cross_apply]]
    exact contMDiffOn_amb3 (((hc0 1).mul (hc1 2)).sub ((hc0 2).mul (hc1 1)))
      (((hc0 2).mul (hc1 0)).sub ((hc0 0).mul (hc1 2)))
      (((hc0 0).mul (hc1 1)).sub ((hc0 1).mul (hc1 0)))
  exact ⟨hv₀.contMDiffOn, hv₁, hv₂⟩

/-- Orthonormality of `{v₀(p), v₁(p), v₂(p)}` at every noncritical point `p`. -/
theorem graphFrame_orthonormal {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : fderiv ℝ φ₁ p ≠ 0) :
    ‖graphFrameV₀ φ₁ p‖ = 1 ∧ ‖graphFrameV₁ φ₁ p‖ = 1 ∧ ‖graphFrameV₂ φ₁ p‖ = 1 ∧
      ⟪graphFrameV₀ φ₁ p, graphFrameV₁ φ₁ p⟫_ℝ = 0 ∧
      ⟪graphFrameV₀ φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ = 0 ∧
      ⟪graphFrameV₁ φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ = 0 ∧
      Orthonormal ℝ ![graphFrameV₀ φ₁ p, graphFrameV₁ φ₁ p, graphFrameV₂ φ₁ p] := by
  have h0 : ‖graphFrameV₀ φ₁ p‖ = 1 := norm_eq_of_mem_sphere (graphNormal φ₁ p)
  have h1 : ‖graphFrameV₁ φ₁ p‖ = 1 := by
    rw [graphFrameV₁, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (graphFrame_explicit hnc).2.1)]
  have h01 : ⟪graphFrameV₀ φ₁ p, graphFrameV₁ φ₁ p⟫_ℝ = 0 := by
    rw [graphFrameV₁, real_inner_smul_right, graphFrameW₁, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h0, one_pow, mul_one,
      real_inner_comm (amb3 0 0 1), sub_self, mul_zero]
  have h02 : ⟪graphFrameV₀ φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ = 0 :=
    (inner_eq_dotProduct_amb2 _ _).trans (dot_self_cross _ _)
  have h12 : ⟪graphFrameV₁ φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ = 0 :=
    (inner_eq_dotProduct_amb2 _ _).trans (dot_cross_self _ _)
  have h2 : ‖graphFrameV₂ φ₁ p‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      inner_eq_dotProduct_amb2]
    change (graphFrameV₀ φ₁ p : Fin 3 → ℝ) ⨯₃ (graphFrameV₁ φ₁ p : Fin 3 → ℝ) ⬝ᵥ
      (graphFrameV₀ φ₁ p : Fin 3 → ℝ) ⨯₃ (graphFrameV₁ φ₁ p : Fin 3 → ℝ) = 1
    rw [cross_dot_cross, ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2,
      ← inner_eq_dotProduct_amb2, ← inner_eq_dotProduct_amb2, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, h0, h1, h01, zero_mul, sub_zero]; norm_num
  have horth : Orthonormal ℝ ![graphFrameV₀ φ₁ p, graphFrameV₁ φ₁ p, graphFrameV₂ φ₁ p] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h01, h02, h12, real_inner_comm]
  exact ⟨h0, h1, h2, h01, h02, h12, horth⟩

/-- Reconstruction identity in `ℝ³`:
`⟪φ(p), v₁(p)⟫ v₁(p) + ⟪φ(p), v₂(p)⟫ v₂(p) + γ̃(p) ν(p) = φ(p)` at every noncritical point `p`. -/
theorem graphMap_frame_reconstruction (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hnc : fderiv ℝ φ₁ p ≠ 0) :
    ⟪graphMap φ₁ p, graphFrameV₁ φ₁ p⟫_ℝ • graphFrameV₁ φ₁ p +
      ⟪graphMap φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ • graphFrameV₂ φ₁ p +
      supportFn (graphMap φ₁) (graphNormal φ₁) p • (graphNormal φ₁ p : AmbientSpace 2) =
      graphMap φ₁ p := by
  obtain ⟨h0, h1, h2, h01, h02, h12, _⟩ := graphFrame_orthonormal hnc
  have hexp := ambientSpace_two_eq_orthonormal_frame h0 h1 h2 h01 h02 h12 (graphMap φ₁ p)
  rw [supportFn_apply]
  change ⟪graphMap φ₁ p, graphFrameV₁ φ₁ p⟫_ℝ • graphFrameV₁ φ₁ p +
    ⟪graphMap φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ • graphFrameV₂ φ₁ p +
    ⟪graphMap φ₁ p, graphFrameV₀ φ₁ p⟫_ℝ • graphFrameV₀ φ₁ p = graphMap φ₁ p
  conv_rhs => rw [hexp]
  abel

/-- Pairing decomposition of `d(supportFn (graphMap φ₁) (graphNormal φ₁))` in `{v₁, v₂}` at every
noncritical point `p`. -/
theorem graphMap_supportFn_mvfderiv_eq {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ₁ : ContDiff ℝ ∞ φ₁) {p : EuclideanSpace ℝ (Fin 2)} (hnc : fderiv ℝ φ₁ p ≠ 0)
    (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (supportFn (graphMap φ₁) (graphNormal φ₁)) p v =
      ⟪graphMap φ₁ p, graphFrameV₁ φ₁ p⟫_ℝ *
          ⟪mvfderiv (𝓡 2) (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p v,
            graphFrameV₁ φ₁ p⟫_ℝ +
        ⟪graphMap φ₁ p, graphFrameV₂ φ₁ p⟫_ℝ *
          ⟪mvfderiv (𝓡 2) (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p v,
            graphFrameV₂ φ₁ p⟫_ℝ := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hg := graphMap_isGaussMap hφ₁
  have hφ_diff := ((contDiff_graphMap hφ₁).differentiable (by simp)) p
  have hν_diff : DifferentiableAt ℝ (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p :=
    ((contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp hg.smooth_ν)).differentiable
      (by simp)) p
  let w : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace p v
  have hperp : ⟪fderiv ℝ (graphMap φ₁) p w, (graphNormal φ₁ p : AmbientSpace 2)⟫_ℝ = 0 := by
    simpa [mvfderiv_euc2_eq_fderiv, w] using hg.orthogonal p v
  have hd_supp : mvfderiv (𝓡 2) (supportFn (graphMap φ₁) (graphNormal φ₁)) p v =
      ⟪graphMap φ₁ p, mvfderiv (𝓡 2) (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p v⟫_ℝ := by
    rw [show supportFn (graphMap φ₁) (graphNormal φ₁) =
        fun q ↦ ⟪graphMap φ₁ q, (graphNormal φ₁ q : AmbientSpace 2)⟫_ℝ from
      funext fun q ↦ supportFn_apply _ _ q, mvfderiv_euc2_eq_fderiv,
      fderiv_inner_apply ℝ hφ_diff hν_diff w, ← mvfderiv_euc2_eq_fderiv _ p v, hperp, add_zero]
  set dν := mvfderiv (𝓡 2) (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p v
  have hdν_orth : ⟪dν, graphFrameV₀ φ₁ p⟫_ℝ = 0 := by
    rw [show dν = mvfderiv (𝓡 2) ((↑) : UnitSphere 2 → AmbientSpace 2) (graphNormal φ₁ p)
        (mfderiv (𝓡 2) (𝓡 2) (graphNormal φ₁) p v) from
      mvfderiv_comp_apply p ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt
        (by simp)) ((hg.smooth_ν p).mdifferentiableAt (by simp)) v,
      graphFrameV₀, real_inner_comm]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (graphNormal φ₁ p) _
  obtain ⟨h0, h1, h2, h01, h02, h12, _⟩ := graphFrame_orthonormal hnc
  have hexp := ambientSpace_two_eq_orthonormal_frame h0 h1 h2 h01 h02 h12 dν
  rw [hdν_orth, zero_smul, zero_add] at hexp
  rw [hd_supp]; conv_lhs => rw [hexp]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

/-- If a subset of `ℝ²` has Lebesgue measure zero, its complement is dense in `ℝ²`. -/
theorem dense_isRegularPoint_of_volume_zero (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hvol : MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} = 0) :
    Dense {p : EuclideanSpace ℝ (Fin 2) |
      TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} := by
  rw [dense_iff_inter_open]; intro W hW_open hW_ne; by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  exact (hW_open.measure_pos MeasureTheory.volume hW_ne).not_ge
    (hvol ▸ MeasureTheory.measure_mono fun p hp hreg ↦ hdisj.subset ⟨hp, hreg⟩)

/-- Variant of `dense_isRegularPoint_of_volume_zero` when the singular set inside `ℝ² \ {0}` has
Lebesgue measure zero. -/
theorem dense_isRegularPoint_of_punctured_volume_zero (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hvol : MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      p ≠ 0 ∧ ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} = 0) :
    Dense {p : EuclideanSpace ℝ (Fin 2) |
      TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} :=
  dense_isRegularPoint_of_volume_zero φ₁ (MeasureTheory.measure_mono_null
    (fun p hp ↦ if h0 : p = 0 then Or.inl h0 else Or.inr ⟨h0, hp⟩)
    (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton 0) hvol))

/-- **Example 4.3 (1), general graph surface on `ℝ²`**: if `φ₁ : ℝ² → ℝ` is smooth and the singular
set of `graphNormal φ₁` has Lebesgue measure zero, then `(graphMap φ₁, graphNormal φ₁)` creates a
unique envelope equal to `graphMap φ₁`. -/
theorem example4_3_1_createsUniqueEnvelope_of_measure_zero
    {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁)
    (hvol : MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} = 0) :
    Dense {p : EuclideanSpace ℝ (Fin 2) |
        TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} ∧
      CreatesUniqueEnvelope (graphMap φ₁) (graphNormal φ₁) ∧
      ∀ g, IsEnvelope (graphMap φ₁) (graphNormal φ₁) g → g = graphMap φ₁ := by
  have hdense := dense_isRegularPoint_of_volume_zero φ₁ hvol
  have huniq := theorem2.mpr ⟨(graphMap_isCreative_and_createsEnvelope hφ₁).1, hdense⟩
  exact ⟨hdense, huniq, fun g hg ↦ by
    obtain ⟨_, _, h⟩ := createsUniqueEnvelope_def.mp huniq
    exact (h g hg).trans (h _ (graphMap_isEnvelope_self hφ₁)).symm⟩

/-- **Example 4.3 (1), general graph surface via moving frame on `ℝ² \ {0}`**: assuming `0` is the
unique critical point of `φ₁` (`ν(0) = (0, 0, 1)`) and the singular set of `graphNormal φ₁` has
measure zero, `ω(p) = ⟪φ(p), v₁(p)⟫ v₁(p) + ⟪φ(p), v₂(p)⟫ v₂(p)` constructs the creator and unique
envelope on `U = ℝ² \ {0}`, extending to `graphMap φ₁` on `ℝ²`. -/
theorem example4_3_1_punctured_unique_envelope
    {φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁)
    (hcrit0 : fderiv ℝ φ₁ 0 = 0)
    (hnoncrit : ∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 → fderiv ℝ φ₁ p ≠ 0)
    (hvol : MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal φ₁) p} = 0) :
    let φU : puncturedPlane2 → AmbientSpace 2 := graphMap φ₁ ∘ Subtype.val
    let νU : puncturedPlane2 → UnitSphere 2 := graphNormal φ₁ ∘ Subtype.val
    let ωU : puncturedPlane2 → AmbientSpace 2 := fun p ↦
      ⟪φU p, graphFrameV₁ φ₁ p.1⟫_ℝ • graphFrameV₁ φ₁ p.1 +
        ⟪φU p, graphFrameV₂ φ₁ p.1⟫_ℝ • graphFrameV₂ φ₁ p.1
    (graphNormal φ₁ 0 : AmbientSpace 2) = WithLp.toLp 2 ![0, 0, 1] ∧
      IsCreator φU νU (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (νU p)
        (ambientToCotangent (νU p) (ωU p))) ∧
      (∀ p : puncturedPlane2, ωU p + supportFn φU νU p • (νU p : AmbientSpace 2) = φU p) ∧
      CreatesUniqueEnvelope φU νU ∧
      (∀ g, IsEnvelope φU νU g → g = φU) ∧
      CreatesUniqueEnvelope (graphMap φ₁) (graphNormal φ₁) := by
  intro φU νU ωU
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have h0_eq : (graphNormal φ₁ 0 : AmbientSpace 2) = amb3 0 0 1 := by
    rw [coe_graphNormal, hcrit0]; simp
  have hν_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ νU :=
    (contMDiff_graphNormal hφ₁).comp contMDiff_subtype_val
  have hφ_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ φU :=
    (contDiff_graphMap hφ₁).contMDiff.comp contMDiff_subtype_val
  have ⟨_, hv₁_on, hv₂_on⟩ := contMDiffOn_graphFrame hφ₁ hnoncrit
  have hv₁_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞
      (fun p : puncturedPlane2 ↦ graphFrameV₁ φ₁ p.1) := fun p ↦
    (hv₁_on.contMDiffAt (puncturedPlane2.isOpen.mem_nhds p.2)).comp p (contMDiff_subtype_val p)
  have hv₂_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞
      (fun p : puncturedPlane2 ↦ graphFrameV₂ φ₁ p.1) := fun p ↦
    (hv₂_on.contMDiffAt (puncturedPlane2.isOpen.mem_nhds p.2)).comp p (contMDiff_subtype_val p)
  have hinner (g : puncturedPlane2 → AmbientSpace 2)
      (hg : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ g) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := AmbientSpace 2)).contDiff.contMDiff.comp
      (hφ_sm.prodMk_space hg)
  have hω_sm : ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ ωU :=
    ((hinner _ hv₁_sm).smul hv₁_sm).add ((hinner _ hv₂_sm).smul hv₂_sm)
  have hω_orth (p : puncturedPlane2) : ⟪ωU p, (νU p : AmbientSpace 2)⟫_ℝ = 0 := by
    obtain ⟨_, _, _, h01, h02, _, _⟩ := graphFrame_orthonormal (hnoncrit p.1 p.2)
    change ⟪⟪φU p, graphFrameV₁ φ₁ p.1⟫_ℝ • graphFrameV₁ φ₁ p.1 +
      ⟪φU p, graphFrameV₂ φ₁ p.1⟫_ℝ • graphFrameV₂ φ₁ p.1, graphFrameV₀ φ₁ p.1⟫_ℝ = 0
    simp only [inner_add_left, real_inner_smul_left,
      real_inner_comm (graphFrameV₀ φ₁ p.1) (graphFrameV₁ φ₁ p.1),
      real_inner_comm (graphFrameV₀ φ₁ p.1) (graphFrameV₂ φ₁ p.1), h01, h02, mul_zero, add_zero]
  have hsupp_eq : supportFn φU νU =
      supportFn (graphMap φ₁) (graphNormal φ₁) ∘ (Subtype.val : puncturedPlane2 → _) :=
    funext fun q ↦ by simp [supportFn_apply, φU, νU]
  have hΩ : IsCreator φU νU (fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (νU p)
      (ambientToCotangent (νU p) (ωU p))) := by
    refine isCreator_iff_ambient.mpr ⟨(contMDiff_ambientToCotangent 2).comp (hν_sm.prodMk hω_sm),
      hν_sm, contMDiff_supportFn hφ_sm hν_sm, fun _ ↦ rfl, fun p v ↦ ?_⟩
    change mvfderiv (𝓡 2) (supportFn φU νU) p v =
      ⟪cotangentToAmbient (νU p) (ambientToCotangent (νU p) (ωU p)),
        mvfderiv (𝓡 2) (fun q ↦ (νU q : AmbientSpace 2)) p v⟫_ℝ
    rw [cotangentToAmbient_ambientToCotangent (hω_orth p)]
    let v' : TangentSpace (𝓡 2) p.1 := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 2) p v
    set dν := mvfderiv (𝓡 2) (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) p.1 v'
    have hνU_eq : (fun q : puncturedPlane2 ↦ (νU q : AmbientSpace 2)) =
        (fun q ↦ (graphNormal φ₁ q : AmbientSpace 2)) ∘ Subtype.val := rfl
    rw [hsupp_eq, hνU_eq, mvfderiv_comp_subtype_val_opens puncturedPlane2 _ p v,
      mvfderiv_comp_subtype_val_opens puncturedPlane2 _ p v,
      graphMap_supportFn_mvfderiv_eq hφ₁ (hnoncrit p.1 p.2) v']
    dsimp only [ωU, φU]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (graphFrameV₁ φ₁ p.1) dν, real_inner_comm (graphFrameV₂ φ₁ p.1) dν]; rfl
  have hdense_U : Dense {p : puncturedPlane2 | TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) νU p} := by
    rw [dense_iff_inter_open]; intro W hW_open ⟨w₀, hw₀⟩
    obtain ⟨w, ⟨(u : puncturedPlane2), huW, hu_eq⟩, hp_reg⟩ := dense_iff_inter_open.mp
      (dense_isRegularPoint_of_volume_zero φ₁ hvol) _
      (puncturedPlane2.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW_open) ⟨w₀.1, w₀, hw₀, rfl⟩
    subst hu_eq
    exact ⟨u, huW, TauCeti.IsRegularPoint.comp hp_reg
      (TauCeti.isRegularPoint_subtype_val (I := 𝓡 2) (U := puncturedPlane2) u)⟩
  have huniq_U : CreatesUniqueEnvelope φU νU := theorem2.mpr ⟨isCreative_def.mpr ⟨_, hΩ⟩, hdense_U⟩
  refine ⟨h0_eq, hΩ, (fun p ↦ by
      rw [congrFun hsupp_eq p]; exact graphMap_frame_reconstruction φ₁ (hnoncrit p.1 p.2)),
    huniq_U, fun g hg ↦ ?_, (example4_3_1_createsUniqueEnvelope_of_measure_zero hφ₁ hvol).2.1⟩
  obtain ⟨_, _, hu⟩ := createsUniqueEnvelope_def.mp huniq_U
  exact (hu g hg).trans (hu _ (graphMap_punctured_isEnvelope hφ₁).2.1).symm

end Example4_3_1_General

/-! ### Example 4.3 (1) Specialization: The shoe surface -/

section ShoeSurface

/-- The shoe surface height function `φ₁(x, y) = (1 / 3) x³ - (1 / 2) y²`. -/
@[expose]
def shoeFn (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 3 : ℝ) * (p 0) ^ 3 - (1 / 2 : ℝ) * (p 1) ^ 2

/-- Evaluation lemma for `shoeFn`. -/
@[simp]
theorem shoeFn_apply (p : EuclideanSpace ℝ (Fin 2)) :
    shoeFn p = (1 / 3 : ℝ) * (p 0) ^ 3 - (1 / 2 : ℝ) * (p 1) ^ 2 := rfl

/-- Smoothness of `shoeFn`. -/
theorem contDiff_shoeFn : ContDiff ℝ ∞ shoeFn :=
  (contDiff_const.mul ((contDiff_coord2 0).pow 3)).sub
    (contDiff_const.mul ((contDiff_coord2 1).pow 2))

/-- Fréchet derivative of `shoeFn` at `p`. -/
@[simp]
theorem fderiv_shoeFn_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shoeFn p v = (p 0) ^ 2 * v 0 - p 1 * v 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * (q 0) ^ 3)
      ((p 0) ^ 2 • p0) p :=
    (((hasDerivAt_pow 3 (p 0)).hasFDerivAt.comp p p0.hasFDerivAt).const_mul
      (1 / 3 : ℝ)).congr_fderiv (by ext u; simp [p0]; ring)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (q 1) ^ 2)
      ((p 1) • p1) p :=
    (((hasDerivAt_pow 2 (p 1)).hasFDerivAt.comp p p1.hasFDerivAt).const_mul
      (1 / 2 : ℝ)).congr_fderiv (by ext u; simp [p1]; ring)
  rw [show shoeFn = (fun q ↦ (1 / 3 : ℝ) * (q 0) ^ 3) - (fun q ↦ (1 / 2 : ℝ) * (q 1) ^ 2) from
    rfl, (h0.sub h1).fderiv]; rfl

/-- Partial derivatives of `shoeFn` along `e₀` and `e₁`. -/
theorem fderiv_shoeFn_basis (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shoeFn p (EuclideanSpace.single 0 1) = (p 0) ^ 2 ∧
      fderiv ℝ shoeFn p (EuclideanSpace.single 1 1) = -p 1 := by
  constructor <;> simp

/-- `(0, 0)` is the unique critical point of `shoeFn`. -/
theorem fderiv_shoeFn_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shoeFn p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hx : (p 0) ^ 2 = 0 := by simpa using congrArg (fun L : _ →L[ℝ] ℝ ↦ L e0_2) h
    have hy : -p 1 = 0 := by simpa using congrArg (fun L : _ →L[ℝ] ℝ ↦ L e1_2) h
    ext i; fin_cases i <;> [exact eq_zero_of_pow_eq_zero hx; exact neg_eq_zero.mp hy]
  · rintro rfl; ext v; simp

/-- Explicit Gauss normal formula `ν(x, y) = (-x², y, 1) / √(x⁴ + y² + 1)` for the shoe surface. -/
theorem coe_graphNormal_shoeFn (p : EuclideanSpace ℝ (Fin 2)) :
    (graphNormal shoeFn p : AmbientSpace 2) =
      (1 / √((p 0) ^ 4 + (p 1) ^ 2 + 1)) • WithLp.toLp 2 ![-(p 0) ^ 2, p 1, 1] := by
  rw [coe_graphNormal, (fderiv_shoeFn_basis p).1, (fderiv_shoeFn_basis p).2,
    show ((p 0) ^ 2) ^ 2 = (p 0) ^ 4 by ring, neg_sq, neg_neg]

/-- Explicit formulas for `{v₀, v₁, v₂}` and pairings `⟪φ, v₁⟫`, `⟪φ, v₂⟫` of the shoe surface
on `p ≠ 0`. -/
theorem shoe_frame_formulas {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    let x := p 0; let y := p 1; let r := x ^ 4 + y ^ 2; let s := r + 1
    graphFrameV₁ shoeFn p = (1 / √(r * s)) • WithLp.toLp 2 ![x ^ 2, -y, r] ∧
      graphFrameV₂ shoeFn p = (1 / √r) • WithLp.toLp 2 ![y, x ^ 2, 0] ∧
      ⟪graphMap shoeFn p, graphFrameV₁ shoeFn p⟫_ℝ =
        (x ^ 3 - y ^ 2 + shoeFn p * r) / √(r * s) ∧
      ⟪graphMap shoeFn p, graphFrameV₂ shoeFn p⟫_ℝ = (x * y + x ^ 2 * y) / √r := by
  intro x y r s
  have hexp := graphFrame_explicit ((fderiv_shoeFn_eq_zero_iff p).not.mpr hp)
  rw [(fderiv_shoeFn_basis p).1, (fderiv_shoeFn_basis p).2] at hexp
  have hr_eq : ((p 0) ^ 2) ^ 2 + (-p 1) ^ 2 = r := by dsimp only [r, x, y]; ring
  have hv₁ : graphFrameV₁ shoeFn p = (1 / √(r * s)) • amb3 (x ^ 2) (-y) r := by
    rw [hexp.2.2.1, hr_eq]
  have hv₂ : graphFrameV₂ shoeFn p = (1 / √r) • amb3 y (x ^ 2) 0 := by
    rw [hexp.2.2.2, hr_eq, neg_neg]
  refine ⟨hv₁, hv₂, ?_, ?_⟩
  · rw [hv₁, real_inner_smul_right, graphMap_apply]
    change (1 / √(r * s)) * ⟪amb3 x y (shoeFn p), amb3 (x ^ 2) (-y) r⟫_ℝ = _
    rw [inner_amb3]; ring
  · rw [hv₂, real_inner_smul_right, graphMap_apply]
    change (1 / √r) * ⟪amb3 x y (shoeFn p), amb3 y (x ^ 2) 0⟫_ℝ = _
    rw [inner_amb3]; ring

/-- Explicit support function `γ̃(x, y) = (-(2/3) x³ + (1/2) y²) / √(x⁴ + y² + 1)` of the shoe
surface. -/
theorem shoe_supportFn_eq (p : EuclideanSpace ℝ (Fin 2)) :
    supportFn (graphMap shoeFn) (graphNormal shoeFn) p =
      (-(2 / 3 : ℝ) * (p 0) ^ 3 + (1 / 2 : ℝ) * (p 1) ^ 2) /
        √((p 0) ^ 4 + (p 1) ^ 2 + 1) := by
  rw [supportFn_apply, coe_graphNormal_shoeFn, real_inner_smul_right, graphMap_apply]
  change (1 / √((p 0) ^ 4 + (p 1) ^ 2 + 1)) *
    ⟪amb3 (p 0) (p 1) (shoeFn p), amb3 (-(p 0) ^ 2) (p 1) 1⟫_ℝ = _
  rw [inner_amb3, shoeFn_apply]; ring

private lemma shoe_coe_graphNormal_smooth :
    ContDiff ℝ ∞ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) :=
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp (contMDiff_graphNormal contDiff_shoeFn))

private lemma shoe_normal_partial_derivs (p : EuclideanSpace ℝ (Fin 2)) :
    let x := p 0; let y := p 1; let s := x ^ 4 + y ^ 2 + 1
    fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p (EuclideanSpace.single 0 1) =
        (1 / √s ^ 3) • amb3 (-2 * x * y ^ 2 - 2 * x) (-2 * x ^ 3 * y) (-2 * x ^ 3) ∧
      fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p (EuclideanSpace.single 1 1) =
        (1 / √s ^ 3) • amb3 (x ^ 2 * y) (x ^ 4 + 1) (-y) := by
  intro x y s
  have hs_pos : 0 < s := by positivity
  have hν_diff := (shoe_coe_graphNormal_smooth.differentiable (by simp)) p
  have hx_add : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add x
  have hy_add : HasDerivAt (fun t : ℝ ↦ y + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add y
  constructor <;> refine fderiv_apply_eq_deriv_line hν_diff ?_
  · rw [show (fun t : ℝ ↦ (graphNormal shoeFn (p + t • e0_2) : AmbientSpace 2)) =
        fun t ↦ (1 / √((x + t) ^ 4 + y ^ 2 + 1)) • amb3 (-(x + t) ^ 2) y 1 from
      funext fun t ↦ by rw [coe_graphNormal_shoeFn, show (p + t • e0_2) 0 = x + t by simp [x],
        show (p + t • e0_2) 1 = y by simp [y]]]
    have hx2 : HasDerivAt (fun t : ℝ ↦ -(x + t) ^ 2) (-2 * x) 0 :=
      (hx_add.pow 2).neg.congr_deriv (by simp)
    refine (hasDerivAt_smul_inv_sqrt_amb3 hx2 (hasDerivAt_const 0 y) (hasDerivAt_const 0 1)
      (by simpa using ((hx_add.pow 4).add_const (y ^ 2)).add_const 1)
      (by simpa using hs_pos)).congr_deriv ?_
    ext i; fin_cases i <;> simp [s] <;> ring
  · rw [show (fun t : ℝ ↦ (graphNormal shoeFn (p + t • e1_2) : AmbientSpace 2)) =
        fun t ↦ (1 / √(x ^ 4 + (y + t) ^ 2 + 1)) • amb3 (-x ^ 2) (y + t) 1 from
      funext fun t ↦ by rw [coe_graphNormal_shoeFn, show (p + t • e1_2) 0 = x by simp [x],
        show (p + t • e1_2) 1 = y + t by simp [y]]]
    refine (hasDerivAt_smul_inv_sqrt_amb3 (hasDerivAt_const 0 (-x ^ 2)) hy_add
      (hasDerivAt_const 0 1) (by simpa using ((hy_add.pow 2).const_add (x ^ 4)).add_const 1)
      (by simpa using hs_pos)).congr_deriv ?_
    ext i; fin_cases i <;> simp [s] <;> ring

/-- Explicit partial derivatives `∂₀γ̃` and `∂₁γ̃` of the support function of the shoe surface. -/
theorem shoe_supportFn_partial_derivs (p : EuclideanSpace ℝ (Fin 2)) :
    let x := p 0; let y := p 1; let s := x ^ 4 + y ^ 2 + 1
    fderiv ℝ (supportFn (graphMap shoeFn) (graphNormal shoeFn)) p (EuclideanSpace.single 0 1) =
        (-2 * x ^ 2 - 2 * x ^ 2 * y ^ 2 - x ^ 3 * y ^ 2 - (2 / 3 : ℝ) * x ^ 6) / √s ^ 3 ∧
      fderiv ℝ (supportFn (graphMap shoeFn) (graphNormal shoeFn)) p (EuclideanSpace.single 1 1) =
        (y + (1 / 2 : ℝ) * y ^ 3 + (2 / 3 : ℝ) * x ^ 3 * y + x ^ 4 * y) / √s ^ 3 := by
  intro x y s
  have hs_pos : 0 < s := by positivity
  have hγ_diff := mdifferentiableAt_iff_differentiableAt.mp ((contMDiff_supportFn
    (contDiff_graphMap contDiff_shoeFn).contMDiff (contMDiff_graphNormal contDiff_shoeFn) p
    ).mdifferentiableAt (by simp))
  have hx_add : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add x
  have hy_add : HasDerivAt (fun t : ℝ ↦ y + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add y
  constructor <;> refine fderiv_apply_eq_deriv_line hγ_diff ?_
  · rw [show (fun t : ℝ ↦ supportFn (graphMap shoeFn) (graphNormal shoeFn) (p + t • e0_2)) =
        fun t ↦ (-(2 / 3 : ℝ) * (x + t) ^ 3 + (1 / 2 : ℝ) * y ^ 2) /
          √((x + t) ^ 4 + y ^ 2 + 1) from
      funext fun t ↦ by rw [shoe_supportFn_eq, show (p + t • e0_2) 0 = x + t by simp [x],
        show (p + t • e0_2) 1 = y by simp [y]]]
    have hnum : HasDerivAt (fun t ↦ -(2 / 3 : ℝ) * (x + t) ^ 3 + (1 / 2 : ℝ) * y ^ 2)
        (-2 * x ^ 2) 0 :=
      (((hx_add.pow 3).const_mul (-(2 / 3 : ℝ))).add_const ((1 / 2 : ℝ) * y ^ 2)).congr_deriv
        (by simp; ring)
    refine (hasDerivAt_div_sqrt_real hnum
      (by simpa using ((hx_add.pow 4).add_const (y ^ 2)).add_const 1)
      (by simpa using hs_pos)).congr_deriv ?_
    simp only [add_zero]; dsimp only [s]; ring
  · rw [show (fun t : ℝ ↦ supportFn (graphMap shoeFn) (graphNormal shoeFn) (p + t • e1_2)) =
        fun t ↦ (-(2 / 3 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * (y + t) ^ 2) /
          √(x ^ 4 + (y + t) ^ 2 + 1) from
      funext fun t ↦ by rw [shoe_supportFn_eq, show (p + t • e1_2) 0 = x by simp [x],
        show (p + t • e1_2) 1 = y + t by simp [y]]]
    have hnum : HasDerivAt (fun t ↦ -(2 / 3 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * (y + t) ^ 2) y 0 :=
      (((hy_add.pow 2).const_mul (1 / 2 : ℝ)).const_add (-(2 / 3 : ℝ) * x ^ 3)).congr_deriv
        (by simp)
    refine (hasDerivAt_div_sqrt_real hnum
      (by simpa using ((hy_add.pow 2).const_add (x ^ 4)).add_const 1)
      (by simpa using hs_pos)).congr_deriv ?_
    simp only [add_zero]; dsimp only [s]; ring

/-- Explicit frame coordinates `⟪∂₀ν, vᵢ⟫` and `⟪∂₁ν, vᵢ⟫` for the shoe surface on `p ≠ 0`. -/
theorem shoe_normal_partial_inner_frame {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    let x := p 0; let y := p 1; let r := x ^ 4 + y ^ 2; let s := r + 1
    let d0ν := fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p
      (EuclideanSpace.single 0 1)
    let d1ν := fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p
      (EuclideanSpace.single 1 1)
    ⟪d0ν, graphFrameV₁ shoeFn p⟫_ℝ = (-2 * x ^ 3) / (√r * s) ∧
      ⟪d0ν, graphFrameV₂ shoeFn p⟫_ℝ =
        (-2 * x * y - 2 * x * y ^ 3 - 2 * x ^ 5 * y) / (√r * √s ^ 3) ∧
      ⟪d1ν, graphFrameV₁ shoeFn p⟫_ℝ = (-y) / (√r * s) ∧
      ⟪d1ν, graphFrameV₂ shoeFn p⟫_ℝ = x ^ 2 / (√r * √s) := by
  intro x y r s d0ν d1ν
  have hr_pos : 0 < r := by
    have h := sum_sq_partial_pos ((fderiv_shoeFn_eq_zero_iff p).not.mpr hp)
    rw [(fderiv_shoeFn_basis p).1, (fderiv_shoeFn_basis p).2] at h
    linarith [show ((p 0) ^ 2) ^ 2 + (-p 1) ^ 2 = r by dsimp only [r, x, y]; ring]
  have hs_pos : 0 < s := by linarith
  have hsq_s : √s * √s = s := Real.mul_self_sqrt hs_pos.le
  have hsq_4 : √s ^ 4 = s ^ 2 := by rw [show √s ^ 4 = (√s * √s) ^ 2 by ring, hsq_s]
  have hsq_r_pos : 0 < √r := Real.sqrt_pos.mpr hr_pos
  have hsq_s_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hsqrt_rs : √(r * s) = √r * √s := Real.sqrt_mul hr_pos.le s
  obtain ⟨hd0, hd1⟩ := shoe_normal_partial_derivs p
  obtain ⟨hv₁, hv₂, _, _⟩ := shoe_frame_formulas hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show d0ν = _ from hd0, hv₁, real_inner_smul_left, real_inner_smul_right, hsqrt_rs]
    change (1 / √s ^ 3) * ((1 / (√r * √s)) *
      ⟪amb3 (-2 * x * y ^ 2 - 2 * x) (-2 * x ^ 3 * y) (-2 * x ^ 3), amb3 (x ^ 2) (-y) r⟫_ℝ) = _
    rw [inner_amb3]; field_simp [hsq_r_pos.ne', hsq_s_pos.ne', hs_pos.ne']
    rw [hsq_4]; dsimp only [r, s]; ring
  · rw [show d0ν = _ from hd0, hv₂, real_inner_smul_left, real_inner_smul_right]
    change (1 / √s ^ 3) * ((1 / √r) *
      ⟪amb3 (-2 * x * y ^ 2 - 2 * x) (-2 * x ^ 3 * y) (-2 * x ^ 3), amb3 y (x ^ 2) 0⟫_ℝ) = _
    rw [inner_amb3]; field_simp [hsq_r_pos.ne', hsq_s_pos.ne']; ring
  · rw [show d1ν = _ from hd1, hv₁, real_inner_smul_left, real_inner_smul_right, hsqrt_rs]
    change (1 / √s ^ 3) * ((1 / (√r * √s)) *
      ⟪amb3 (x ^ 2 * y) (x ^ 4 + 1) (-y), amb3 (x ^ 2) (-y) r⟫_ℝ) = _
    rw [inner_amb3]; field_simp [hsq_r_pos.ne', hsq_s_pos.ne', hs_pos.ne']
    rw [hsq_4]; dsimp only [r, s]; ring
  · rw [show d1ν = _ from hd1, hv₂, real_inner_smul_left, real_inner_smul_right]
    change (1 / √s ^ 3) * ((1 / √r) *
      ⟪amb3 (x ^ 2 * y) (x ^ 4 + 1) (-y), amb3 y (x ^ 2) 0⟫_ℝ) = _
    rw [inner_amb3]; field_simp [hsq_r_pos.ne', hsq_s_pos.ne']
    rw [Real.sq_sqrt hs_pos.le]; dsimp only [r, s]; ring

/-- Pairing identity `∂ᵢγ̃ = ⟪φ, v₁⟫ ⟪∂ᵢν, v₁⟫ + ⟪φ, v₂⟫ ⟪∂ᵢν, v₂⟫` on `p ≠ 0` for the shoe
surface. -/
theorem shoe_supportFn_partial_eq_frame {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ∀ i : Fin 2,
      fderiv ℝ (supportFn (graphMap shoeFn) (graphNormal shoeFn)) p
          (EuclideanSpace.single i 1) =
        ⟪graphMap shoeFn p, graphFrameV₁ shoeFn p⟫_ℝ *
            ⟪fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p
                (EuclideanSpace.single i 1),
              graphFrameV₁ shoeFn p⟫_ℝ +
          ⟪graphMap shoeFn p, graphFrameV₂ shoeFn p⟫_ℝ *
            ⟪fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p
                (EuclideanSpace.single i 1),
              graphFrameV₂ shoeFn p⟫_ℝ := fun i ↦ by
  have h := graphMap_supportFn_mvfderiv_eq contDiff_shoeFn
    ((fderiv_shoeFn_eq_zero_iff p).not.mpr hp)
    ((NormedSpace.fromTangentSpace p).symm (EuclideanSpace.single i 1))
  rwa [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply] at h

/-- Explicit vector identity `ω(p) + γ̃(p) ν(p) = φ(p)` for the shoe surface on `p ≠ 0`. -/
theorem shoe_frame_reconstruction {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    let ωv := ⟪graphMap shoeFn p, graphFrameV₁ shoeFn p⟫_ℝ • graphFrameV₁ shoeFn p +
      ⟪graphMap shoeFn p, graphFrameV₂ shoeFn p⟫_ℝ • graphFrameV₂ shoeFn p
    ωv + supportFn (graphMap shoeFn) (graphNormal shoeFn) p •
      (graphNormal shoeFn p : AmbientSpace 2) = graphMap shoeFn p :=
  graphMap_frame_reconstruction shoeFn ((fderiv_shoeFn_eq_zero_iff p).not.mpr hp)

/-- Exact characterization of regular points for the shoe surface: `p` is a regular point of
`graphNormal shoeFn` if and only if `p 0 ≠ 0` (the parabolic line is `{p | p 0 = 0}`). -/
theorem shoe_isRegularPoint_iff (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal shoeFn) p ↔ p 0 ≠ 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 2) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hν_sm := contMDiff_graphNormal contDiff_shoeFn
  rw [TauCeti.isRegularPoint_iff_injective_mfderiv rfl, injective_iff_map_eq_zero]
  obtain ⟨hd0, hd1⟩ := shoe_normal_partial_derivs p
  set x := p 0; set y := p 1; set s := x ^ 4 + y ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  have hs_ne : (1 / √s ^ 3) ≠ 0 :=
    one_div_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.mpr hs_pos).ne')
  have hcomp_apply (v : TangentSpace (𝓡 2) p) :
      mvfderiv (𝓡 2) ((↑) : UnitSphere 2 → AmbientSpace 2) (graphNormal shoeFn p)
          (mfderiv (𝓡 2) (𝓡 2) (graphNormal shoeFn) p v) =
        (NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2)) 0 •
            fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p e0_2 +
          (NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2)) 1 •
            fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p e1_2 := by
    rw [← mvfderiv_comp_apply p ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt
      (by simp)) ((hν_sm p).mdifferentiableAt (by simp)) v, mvfderiv_euc2_eq_fderiv]
    conv_lhs => rw [euc2_eq_span (NormedSpace.fromTangentSpace p v)]
    rw [map_add, map_smul, map_smul]; rfl
  constructor
  · intro hinj hx0
    have hv_zero : mvfderiv (𝓡 2) ((↑) : UnitSphere 2 → AmbientSpace 2) (graphNormal shoeFn p)
        (mfderiv (𝓡 2) (𝓡 2) (graphNormal shoeFn) p
          ((NormedSpace.fromTangentSpace p).symm e0_2)) = 0 := by
      rw [hcomp_apply, (NormedSpace.fromTangentSpace p).apply_symm_apply, hd0, hx0]; simp
    have h00 := congrArg (fun u : TangentSpace (𝓡 2) p ↦
      (NormedSpace.fromTangentSpace p u : EuclideanSpace ℝ (Fin 2)) 0)
      (hinj _ (_root_.injective_mvfderiv_subtypeVal_sphere (graphNormal shoeFn p)
        (hv_zero.trans (map_zero _).symm)))
    rw [(NormedSpace.fromTangentSpace p).apply_symm_apply] at h00; simp at h00
  · intro hx0 v hv
    let w : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace p v
    have hv_amb : w 0 • fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p e0_2 +
        w 1 • fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p e1_2 = 0 := by
      rw [← hcomp_apply v, hv, map_zero]
    rw [hd0, hd1, smul_smul, smul_smul, mul_comm (w 0), mul_comm (w 1),
      ← smul_smul, ← smul_smul, ← smul_add, smul_eq_zero] at hv_amb
    have hvec := hv_amb.resolve_left hs_ne
    have hc0 : w 0 * (-2 * x * y ^ 2 - 2 * x) + w 1 * (x ^ 2 * y) = 0 := by
      simpa using congrArg (fun u : AmbientSpace 2 ↦ u 0) hvec
    have hc1 : w 0 * (-2 * x ^ 3 * y) + w 1 * (x ^ 4 + 1) = 0 := by
      simpa using congrArg (fun u : AmbientSpace 2 ↦ u 1) hvec
    have helim : w 0 * (-2 * x * s) = 0 := by
      have hcomb := congrArg₂ (· - ·) (congrArg (· * (x ^ 4 + 1)) hc0)
        (congrArg (· * (x ^ 2 * y)) hc1)
      dsimp only [s]; linarith
    have hw0 : w 0 = 0 :=
      (mul_eq_zero.mp helim).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hs_pos.ne')
    have hw1 : w 1 = 0 := by
      rw [hw0, zero_mul, zero_add, mul_eq_zero] at hc1; exact hc1.resolve_right (by positivity)
    apply (NormedSpace.fromTangentSpace p).injective
    rw [map_zero]; ext i; fin_cases i <;> assumption

/-- The set of regular points of the shoe surface is dense in `ℝ²`. -/
theorem shoe_dense_isRegularPoint :
    Dense {p : EuclideanSpace ℝ (Fin 2) |
      TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal shoeFn) p} := by
  simp_rw [shoe_isRegularPoint_iff, Metric.dense_iff]; intro p ε hε
  by_cases hx : p 0 = 0
  · refine ⟨p + (ε / 2) • e0_2, ?_,
      by change (p + (ε / 2) • e0_2) 0 ≠ 0; simp [hx, (half_pos hε).ne']⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le, show ‖e0_2‖ = 1 by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]; simp,
      mul_one]
    linarith
  · exact ⟨p, Metric.mem_ball_self hε, hx⟩

/-- **Example 4.3 (1), shoe surface**: the tangent plane family of the shoe surface is creative
and creates a unique envelope equal to `graphMap shoeFn` on both `ℝ²` and `ℝ² \ {0}`. -/
theorem example4_3_1_shoe_createsUniqueEnvelope :
    IsCreative (graphMap shoeFn) (graphNormal shoeFn) ∧
      CreatesUniqueEnvelope (graphMap shoeFn) (graphNormal shoeFn) ∧
      (∀ g, IsEnvelope (graphMap shoeFn) (graphNormal shoeFn) g → g = graphMap shoeFn) ∧
      CreatesUniqueEnvelope (graphMap shoeFn ∘ (Subtype.val : puncturedPlane2 → _))
        (graphNormal shoeFn ∘ Subtype.val) := by
  have hsing_vol : MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal shoeFn) p} = 0 := by
    let p0L := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
    rw [show {p : EuclideanSpace ℝ (Fin 2) |
        ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal shoeFn) p} =
        (LinearMap.ker p0L : Set (EuclideanSpace ℝ (Fin 2))) from
      Set.ext fun p ↦ by simp [shoe_isRegularPoint_iff, p0L]]
    refine MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ fun htop ↦ ?_
    have he0 : e0_2 ∈ LinearMap.ker p0L := htop ▸ Submodule.mem_top
    simp [p0L] at he0
  have hgen := example4_3_1_createsUniqueEnvelope_of_measure_zero contDiff_shoeFn hsing_vol
  exact ⟨(graphMap_isCreative_and_createsEnvelope contDiff_shoeFn).1, hgen.2.1, hgen.2.2,
    (example4_3_1_punctured_unique_envelope contDiff_shoeFn ((fderiv_shoeFn_eq_zero_iff 0).mpr rfl)
      (fun p hp ↦ (fderiv_shoeFn_eq_zero_iff p).not.mpr hp) hsing_vol).2.2.2.1⟩

/-- **Example 4.3 (1), parabolic line and classical discriminant**: for the shoe surface, the
parabolic line is `{p | p 0 = 0}`, every `(lam, y, -y²/2)` along the affine tangent line at `(0, y)`
belongs to the classical discriminant, and for `lam ≠ 0` it lies outside `Set.range (graphMap
shoeFn)`. -/
theorem example4_3_1_shoe_parabolic_discriminant :
    {p : EuclideanSpace ℝ (Fin 2) |
      ¬ TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (graphNormal shoeFn) p} = {p | p 0 = 0} ∧
    ∀ y lam : ℝ,
      let X : AmbientSpace 2 := WithLp.toLp 2 ![lam, y, -(1 / 2 : ℝ) * y ^ 2]
      let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
      (⟪X - graphMap shoeFn p₀, (graphNormal shoeFn p₀ : AmbientSpace 2)⟫_ℝ = 0 ∧
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦
          ⟪X - graphMap shoeFn q, (graphNormal shoeFn q : AmbientSpace 2)⟫_ℝ) p₀ = 0) ∧
      (lam ≠ 0 → X ∉ Set.range (graphMap shoeFn)) := by
  refine ⟨Set.ext fun p ↦ by simp [shoe_isRegularPoint_iff], fun y lam ↦ ?_⟩
  intro X p₀
  have hsub : X - graphMap shoeFn p₀ = amb3 lam 0 0 := by
    ext i; fin_cases i <;> simp [X, p₀, shoeFn_apply]
  have hinc : ⟪X - graphMap shoeFn p₀, (graphNormal shoeFn p₀ : AmbientSpace 2)⟫_ℝ = 0 := by
    rw [hsub, coe_graphNormal_shoeFn, real_inner_smul_right]
    change _ * ⟪amb3 lam 0 0, amb3 (-(p₀ 0) ^ 2) (p₀ 1) 1⟫_ℝ = 0
    rw [inner_amb3, show p₀ 0 = 0 from rfl]; ring
  have hfd_eq : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      ⟪X - graphMap shoeFn q, (graphNormal shoeFn q : AmbientSpace 2)⟫_ℝ) p₀ = 0 := by
    have hX_diff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ X - graphMap shoeFn q)
        p₀ := (differentiableAt_const X).sub
      (((contDiff_graphMap contDiff_shoeFn).differentiable (by simp)) p₀)
    have hν_diff := (shoe_coe_graphNormal_smooth.differentiable (by simp)) p₀
    obtain ⟨hd0, hd1⟩ := shoe_normal_partial_derivs p₀
    ext v; simp only [zero_apply]
    have hperp : ⟪fderiv ℝ (graphMap shoeFn) p₀ v,
        (graphNormal shoeFn p₀ : AmbientSpace 2)⟫_ℝ = 0 := by
      simpa [TauCeti.mvfderiv_eq_fderiv_apply] using (graphMap_isGaussMap
        contDiff_shoeFn).orthogonal p₀ ((NormedSpace.fromTangentSpace p₀).symm v)
    rw [fderiv_inner_apply ℝ hX_diff hν_diff v, fderiv_const_sub, neg_apply, inner_neg_left,
      hperp, neg_zero, add_zero, hsub]
    have hνv : fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p₀ v =
        v 0 • fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p₀ e0_2 +
          v 1 • fderiv ℝ (fun q ↦ (graphNormal shoeFn q : AmbientSpace 2)) p₀ e1_2 := by
      conv_lhs => rw [euc2_eq_span v]; rw [map_add, map_smul, map_smul]
    rw [hνv, hd0, hd1, show p₀ 0 = 0 from rfl, show p₀ 1 = y from rfl]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_zero, zero_add]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_amb3, inner_amb3]; ring
  refine ⟨⟨hinc, hfd_eq⟩, fun hlam ⟨q, hq⟩ ↦ hlam ?_⟩
  have h0 : q 0 = lam := by simpa [X] using congrArg (fun w : AmbientSpace 2 ↦ w 0) hq
  have h1 : q 1 = y := by simpa [X] using congrArg (fun w : AmbientSpace 2 ↦ w 1) hq
  have h2 : (1 / 3 : ℝ) * lam ^ 3 - (1 / 2 : ℝ) * y ^ 2 = -(1 / 2 : ℝ) * y ^ 2 := by
    simpa [X, shoeFn, h0, h1] using congrArg (fun w : AmbientSpace 2 ↦ w 2) hq
  exact eq_zero_of_pow_eq_zero (show lam ^ 3 = 0 by linarith)

end ShoeSurface

/-! ### Example 4.3 (2): Central projection and the Clairaut equation -/

section CentralProjectionAndClairaut

/-- The central projection normal map `ν : ℝⁿ → Sⁿ` sending `p` to
`(p₁, ..., pₙ, -1) / √(‖p‖² + 1)`. -/
@[expose]
def centralProjNormal (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) : UnitSphere n :=
  ⟨(1 / √(‖p‖ ^ 2 + 1)) • WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (-1 : ℝ)), by
    have hs_pos : 0 < ‖p‖ ^ 2 + 1 := by positivity
    have hsnoc : ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (-1 : ℝ)) :
        AmbientSpace n)‖ ^ 2 = ‖p‖ ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, EuclideanSpace.norm_sq_eq]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, div_pow, one_pow,
      Real.sq_sqrt hs_pos.le, hsnoc, one_div_mul_cancel hs_pos.ne']⟩

/-- Explicit ambient-space formula for `centralProjNormal`. -/
@[simp]
theorem coe_centralProjNormal (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    (centralProjNormal n p : AmbientSpace n) =
      (1 / √(‖p‖ ^ 2 + 1)) •
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (-1 : ℝ)) := rfl

/-- Coordinate evaluation of `centralProjNormal` at `Fin.castSucc i`. -/
theorem coe_centralProjNormal_castSucc (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (centralProjNormal n p : AmbientSpace n) (Fin.castSucc i) = p i / √(‖p‖ ^ 2 + 1) := by
  simp [Fin.snoc_castSucc, div_eq_inv_mul]

/-- Last coordinate of `centralProjNormal`, strictly negative everywhere. -/
theorem coe_centralProjNormal_last (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    (centralProjNormal n p : AmbientSpace n) (Fin.last n) = -1 / √(‖p‖ ^ 2 + 1) := by
  simp [Fin.snoc_last, div_eq_inv_mul]

/-- The last coordinate of `centralProjNormal n p` is strictly negative. -/
theorem coe_centralProjNormal_last_lt_zero (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    (centralProjNormal n p : AmbientSpace n) (Fin.last n) < 0 := by
  rw [coe_centralProjNormal_last]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))

/-- Coordinate ratio `(Xᵢ ∘ ν)(p) / (Y ∘ ν)(p) = -pᵢ`. -/
theorem coe_centralProjNormal_div_last (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (centralProjNormal n p : AmbientSpace n) (Fin.castSucc i) /
      (centralProjNormal n p : AmbientSpace n) (Fin.last n) = -p i := by
  rw [coe_centralProjNormal_castSucc, coe_centralProjNormal_last]
  field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < √(‖p‖ ^ 2 + 1)).ne']

/-- The open lower hemisphere `{v ∈ Sⁿ | v_{n+1} < 0}`. -/
@[expose]
def lowerHemi (n : ℕ) : Opens (UnitSphere n) :=
  ⟨{v : UnitSphere n | (v : AmbientSpace n) (Fin.last n) < 0},
    isOpen_Iio.preimage ((EuclideanSpace.proj (Fin.last n) :
      AmbientSpace n →L[ℝ] ℝ).continuous.comp continuous_subtype_val)⟩

/-- Membership characterization for `lowerHemi`. -/
@[simp]
theorem mem_lowerHemi_iff {n : ℕ} (v : UnitSphere n) :
    v ∈ lowerHemi n ↔ (v : AmbientSpace n) (Fin.last n) < 0 := Iff.rfl

/-- `centralProjNormal n` maps `ℝⁿ` into `lowerHemi n`. -/
theorem centralProjNormal_mem_lowerHemi (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    centralProjNormal n p ∈ lowerHemi n := coe_centralProjNormal_last_lt_zero n p

/-- Inverse central projection `v ↦ (-v₀ / vₙ, ..., -v_{n-1} / vₙ)` relative to the south pole. -/
@[expose]
def centralProjInv (n : ℕ) (v : UnitSphere n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    -(v : AmbientSpace n) (Fin.castSucc i) / (v : AmbientSpace n) (Fin.last n)

/-- Coordinate formula for `centralProjInv`. -/
@[simp]
theorem centralProjInv_apply (n : ℕ) (v : UnitSphere n) (i : Fin n) :
    centralProjInv n v i =
      -(v : AmbientSpace n) (Fin.castSucc i) / (v : AmbientSpace n) (Fin.last n) := rfl

/-- `centralProjInv n` is a global left inverse to `centralProjNormal n`. -/
@[simp]
theorem centralProjInv_centralProjNormal (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    centralProjInv n (centralProjNormal n p) = p := by
  ext i; rw [centralProjInv_apply, neg_div, coe_centralProjNormal_div_last, neg_neg]

/-- `centralProjNormal n` is a right inverse to `centralProjInv n` on `lowerHemi n`. -/
theorem centralProjNormal_centralProjInv {n : ℕ} {v : UnitSphere n} (hv : v ∈ lowerHemi n) :
    centralProjNormal n (centralProjInv n v) = v := by
  set z := (v : AmbientSpace n) (Fin.last n)
  have hz : z < 0 := hv
  have hnorm_v : ∑ i : Fin n, ((v : AmbientSpace n) (Fin.castSucc i)) ^ 2 + z ^ 2 = 1 := by
    have h1 := unitSphere_inner_self v
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs, z] using h1
  have hnorm_p : ‖centralProjInv n v‖ ^ 2 + 1 = 1 / z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, show ∑ i : Fin n, ‖centralProjInv n v i‖ ^ 2 =
        (∑ i : Fin n, ((v : AmbientSpace n) (Fin.castSucc i)) ^ 2) / z ^ 2 from by
      simp_rw [centralProjInv_apply, Real.norm_eq_abs, sq_abs, div_pow, neg_sq,
        ← Finset.sum_div, z],
      show ∑ i : Fin n, ((v : AmbientSpace n) (Fin.castSucc i)) ^ 2 = 1 - z ^ 2 by linarith]
    field_simp [hz.ne]; ring
  have hsqrt : √(‖centralProjInv n v‖ ^ 2 + 1) = -1 / z := by
    rw [hnorm_p, one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_neg hz]; ring
  apply Subtype.ext; ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [coe_centralProjNormal_last, hsqrt]; dsimp only [z]; field_simp [hz.ne]
  · rw [coe_centralProjNormal_castSucc, centralProjInv_apply, hsqrt]
    change (-((v : AmbientSpace n) (Fin.castSucc i)) / z) / (-1 / z) = _; field_simp [hz.ne]

/-- Smoothness of `centralProjNormal n : ℝⁿ → Sⁿ`. -/
theorem contMDiff_centralProjNormal (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (centralProjNormal n) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hnorm2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖ ^ 2 + 1) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖ ^ 2 + 1) = fun p ↦ ⟪p, p⟫_ℝ + 1 from
      funext fun p ↦ by rw [real_inner_self_eq_norm_sq]]
    exact (contDiff_id.inner ℝ contDiff_id).add contDiff_const
  have hinv : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦ 1 / √(‖p‖ ^ 2 + 1)) :=
    contDiff_const.div (hnorm2.sqrt fun p ↦ by positivity)
      fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  let snocCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] AmbientSpace n :=
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (0 : ℝ))
      map_add' := fun p q ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      map_smul' := fun r p ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      cont := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun j ↦ Fin.lastCases (by simpa [Fin.snoc_last] using continuous_const)
          (fun i ↦ by simpa [Fin.snoc_castSucc] using
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous) j) }
  have hsnoc : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (-1 : ℝ))) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (-1 : ℝ))) =
        fun p ↦ snocCLM p +
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ (0 : ℝ)) (-1 : ℝ)) from by
      ext p j; rw [PiLp.add_apply]
      change _ = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p i) (0 : ℝ)) j +
          WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ (0 : ℝ)) (-1 : ℝ)) j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]]
    exact snocCLM.contDiff.add contDiff_const
  exact (hinv.smul hsnoc).contMDiff.codRestrict_sphere _

/-- Smoothness of `centralProjInv n` on the open lower hemisphere `lowerHemi n`. -/
theorem contMDiffOn_centralProjInv (n : ℕ) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (centralProjInv n)
      (lowerHemi n : Set (UnitSphere n)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace n) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  have hcoord (j : Fin (n + 1)) :
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun v : UnitSphere n ↦ (v : AmbientSpace n) j) :=
    (EuclideanSpace.proj j : AmbientSpace n →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := n) (m := ∞))
  have hpi : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun v : UnitSphere n ↦ fun i : Fin n ↦
      -(v : AmbientSpace n) (Fin.castSucc i) / (v : AmbientSpace n) (Fin.last n))
      (lowerHemi n : Set (UnitSphere n)) := by
    rw [contMDiffOn_pi_module_iff]; intro i v hv
    exact (((hcoord (Fin.castSucc i)).neg v).div₀ ((hcoord (Fin.last n)) v)
      (ne_of_lt hv)).contMDiffWithinAt
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.contDiff.contMDiff
    |>.comp_contMDiffOn hpi

/-- Every point `p ∈ ℝⁿ` is a regular point of `centralProjNormal n`. -/
theorem centralProjNormal_isRegularPoint (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) (centralProjNormal n) p := by
  rw [TauCeti.isRegularPoint_iff_injective_mfderiv rfl]
  have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (centralProjInv n)
      (centralProjNormal n p) ∘L mfderiv (𝓡 n) (𝓡 n) (centralProjNormal n) p =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← mfderiv_comp p (((contMDiffOn_centralProjInv n).contMDiffAt
        ((lowerHemi n).isOpen.mem_nhds (centralProjNormal_mem_lowerHemi n p))).mdifferentiableAt
        (by simp)) (((contMDiff_centralProjNormal n) p).mdifferentiableAt (by simp)),
      show centralProjInv n ∘ centralProjNormal n = id from
        funext (centralProjInv_centralProjNormal n), mfderiv_id]; rfl
  intro v w hvw
  exact ((congrArg (· v) hcomp).symm.trans
    (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (centralProjInv n)
      (centralProjNormal n p)) hvw)).trans (congrArg (· w) hcomp)

/-- **Example 4.3 (2), creativity and unique envelope**: for any smooth `φ : ℝⁿ → ℝⁿ⁺¹`,
`hyperplaneFamily φ (centralProjNormal n)` is creative (witnessed by pulling back
`d(supportFn φ ν ∘ centralProjInv n)` along `ν`) and creates a unique envelope. -/
theorem example4_3_2_isCreative_and_createsUniqueEnvelope {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → AmbientSpace n}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ) :
    let ν := centralProjNormal n
    let ξ : UnitSphere n → ℝ := supportFn φ ν ∘ centralProjInv n
    let Ω : EuclideanSpace ℝ (Fin n) → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
      fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν p) (mvfderiv (𝓡 n) ξ (ν p))
    IsCreator φ ν Ω ∧ IsCreative φ ν ∧ CreatesUniqueEnvelope φ ν ∧
      ∀ f, IsEnvelope φ ν f →
        ∀ p, f p = cotangentToAmbient (ν p) (mvfderiv (𝓡 n) ξ (ν p)) +
          supportFn φ ν p • (ν p : AmbientSpace n) := by
  intro ν ξ Ω
  have hν_sm := contMDiff_centralProjNormal n
  have hγ_sm := contMDiff_supportFn hφ hν_sm
  have hξ_at (p : EuclideanSpace ℝ (Fin n)) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ (ν p) :=
    (hγ_sm (centralProjInv n (ν p))).comp (ν p) ((contMDiffOn_centralProjInv n).contMDiffAt
      ((lowerHemi n).isOpen.mem_nhds (centralProjNormal_mem_lowerHemi n p)))
  have hΩ : IsCreator φ ν Ω := by
    refine ⟨fun p ↦ (contMDiffAt_totalSpaceMk_mvfderiv (hξ_at p)).comp p (hν_sm p),
      hν_sm, hγ_sm, fun _ ↦ rfl, fun p v ↦ ?_⟩
    have hξν : ξ ∘ ν = supportFn φ ν := funext fun q ↦ by
      simp [ξ, ν, centralProjInv_centralProjNormal]
    have hc := mvfderiv_comp_apply p ((hξ_at p).mdifferentiableAt (by simp))
      ((hν_sm p).mdifferentiableAt (by simp)) v
    rwa [hξν] at hc
  have hdense : Dense {p : EuclideanSpace ℝ (Fin n) | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν p} := by
    rw [show {p : EuclideanSpace ℝ (Fin n) | TauCeti.IsRegularPoint (𝓡 n) (𝓡 n) ν p} =
        Set.univ from Set.eq_univ_iff_forall.mpr fun p ↦ centralProjNormal_isRegularPoint n p]
    exact dense_univ
  have hcre : IsCreative φ ν := isCreative_def.mpr ⟨Ω, hΩ⟩
  have huniq : CreatesUniqueEnvelope φ ν := theorem2.mpr ⟨hcre, hdense⟩
  refine ⟨hΩ, hcre, huniq, fun f hf p ↦ ?_⟩
  obtain ⟨_, _, hu⟩ := createsUniqueEnvelope_def.mp huniq
  rw [hu f hf, ← hu _ hΩ.envelope_isEnvelope]

/-- **Example 4.3 (2), hyperplane vs. Clairaut equation**: the hyperplane incidence condition
`⟪(X, Y) - φ(p), ν(p)⟫ = 0` for `ν = centralProjNormal n` is equivalent to the Clairaut equation
`Y = ∑ i, Xᵢ pᵢ + γ̃(p) / ν_{n+1}(p)`. -/
theorem example4_3_2_hyperplane_iff_clairaut {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → AmbientSpace n) (p X : EuclideanSpace ℝ (Fin n)) (Y : ℝ) :
    ⟪WithLp.toLp 2 (Fin.snoc (fun i ↦ X i) Y) - φ p,
        (centralProjNormal n p : AmbientSpace n)⟫_ℝ = 0 ↔
      Y = ∑ i : Fin n, X i * p i +
        supportFn φ (centralProjNormal n) p /
          (centralProjNormal n p : AmbientSpace n) (Fin.last n) := by
  set νp := (centralProjNormal n p : AmbientSpace n)
  have hlast_ne : νp (Fin.last n) ≠ 0 := (coe_centralProjNormal_last_lt_zero n p).ne
  have hcast (i : Fin n) : νp (Fin.castSucc i) = -(p i * νp (Fin.last n)) := by
    have hdiv := coe_centralProjNormal_div_last n p i
    change νp (Fin.castSucc i) / νp (Fin.last n) = -p i at hdiv
    rw [div_eq_iff hlast_ne] at hdiv; linarith
  have hinner : ⟪WithLp.toLp 2 (Fin.snoc (fun i ↦ X i) Y), νp⟫_ℝ =
      νp (Fin.last n) * (Y - ∑ i : Fin n, X i * p i) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum : ∑ i : Fin n, νp (Fin.castSucc i) * X i =
        -(νp (Fin.last n) * ∑ i : Fin n, X i * p i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcast i]; ring
    rw [hsum]; ring
  rw [inner_sub_left, supportFn_apply, hinner, sub_eq_zero]
  constructor
  · intro h
    have hd := congrArg (· / νp (Fin.last n)) h
    rw [mul_div_cancel_left₀ _ hlast_ne] at hd; linarith
  · intro h; rw [h]; field_simp [hlast_ne]; ring

/-- Projection onto the first `n` coordinates `AmbientSpace n → EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def projFirst (n : ℕ) (w : AmbientSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ w (Fin.castSucc i)

/-- Coordinate evaluation of `projFirst`. -/
@[simp]
theorem projFirst_apply (n : ℕ) (w : AmbientSpace n) (i : Fin n) :
    projFirst n w i = w (Fin.castSucc i) := rfl

/-- Explicit hemisphere graph function `Y_c(X) = ∓√(|c|² - ‖X‖²)` for constant support `c ≠ 0`. -/
@[expose]
def clairautConstSol (n : ℕ) (c : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < c then -√(|c| ^ 2 - ‖X‖ ^ 2) else √(|c| ^ 2 - ‖X‖ ^ 2)

private lemma clairautConstSol_props {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {X : EuclideanSpace ℝ (Fin n)} (hX : ‖X‖ < |c|) :
    let Y := clairautConstSol n c X
    0 < |c| ^ 2 - ‖X‖ ^ 2 ∧ Y ^ 2 = c ^ 2 - ‖X‖ ^ 2 ∧ Y ≠ 0 ∧ 0 < -c / Y ∧
      √(‖(-1 / Y) • X‖ ^ 2 + 1) = -c / Y := by
  intro Y
  have hpos : 0 < |c| ^ 2 - ‖X‖ ^ 2 := by
    have := (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr hX; linarith
  have hY_sq : Y ^ 2 = c ^ 2 - ‖X‖ ^ 2 := by
    rw [← sq_abs c]; dsimp only [Y, clairautConstSol]
    split_ifs <;> [rw [neg_sq]; skip] <;> exact Real.sq_sqrt hpos.le
  have hY_ne : Y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num), ← sq_abs c] at hY_sq; linarith
  have hcY_pos : 0 < -c / Y := by
    dsimp only [Y, clairautConstSol]; split_ifs with hcp
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hcp) (neg_lt_zero.mpr (Real.sqrt_pos.mpr hpos))
    · exact div_pos (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hcp) hc)) (Real.sqrt_pos.mpr hpos)
  have hcX : c ^ 2 - ‖X‖ ^ 2 ≠ 0 := by rw [← sq_abs c]; linarith
  have hsqrt : √(‖(-1 / Y) • X‖ ^ 2 + 1) = -c / Y := by
    rw [show ‖(-1 / Y) • X‖ ^ 2 + 1 = (-c / Y) ^ 2 by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_div, one_div, neg_sq, inv_pow,
        div_pow, neg_sq, hY_sq]; field_simp [hcX]; ring, Real.sqrt_sq hcY_pos.le]
  exact ⟨hpos, hY_sq, hY_ne, hcY_pos, hsqrt⟩

/-- **Example 4.3 (2), constant support function specialization**: when `supportFn φ ν ≡ c ≠ 0`,
the unique envelope is `f p = c • ν(p)`, projecting onto `{X | ‖X‖ < |c|}` with graph height
`clairautConstSol n c`, and every `X` with `‖X‖ < |c|` is realized by a unique parameter
`p = (-1 / clairautConstSol n c X) • X`. -/
theorem example4_3_2_const_supportFn_envelope {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → AmbientSpace n}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, AmbientSpace n) ∞ φ) {c : ℝ} (hc : c ≠ 0)
    (hconst : supportFn φ (centralProjNormal n) = fun _ ↦ c) :
    let ν := centralProjNormal n
    let f : EuclideanSpace ℝ (Fin n) → AmbientSpace n := fun p ↦ c • (ν p : AmbientSpace n)
    CreatesUniqueEnvelope φ ν ∧
      (∀ g, IsEnvelope φ ν g → g = f) ∧
      (∀ p, ‖projFirst n (f p)‖ < |c| ∧
        (f p) (Fin.last n) = clairautConstSol n c (projFirst n (f p))) ∧
      ∀ X : EuclideanSpace ℝ (Fin n), ‖X‖ < |c| →
        ∃! p : EuclideanSpace ℝ (Fin n),
          projFirst n (f p) = X ∧ p = (-1 / clairautConstSol n c X) • X ∧
            f p = WithLp.toLp 2 (Fin.snoc (fun i ↦ X i) (clairautConstSol n c X)) := by
  intro ν f
  have hν_sm := contMDiff_centralProjNormal n
  let Ω₀ : EuclideanSpace ℝ (Fin n) → TauCeti.CotangentBundle (𝓡 n) (UnitSphere n) :=
    fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ν p) 0
  have hΩ₀ : IsCreator φ ν Ω₀ :=
    ⟨((contMDiff_ambientToCotangent n).comp (hν_sm.prodMk (contMDiff_const (c :=
        (0 : AmbientSpace n))))).congr fun p ↦ TauCeti.CotangentBundle.ext rfl (by simp [Ω₀]),
      hν_sm, contMDiff_supportFn hφ hν_sm, fun _ ↦ rfl,
      fun _ _ ↦ by rw [hconst, mvfderiv_const, zero_apply]; rfl⟩
  have hf_env : IsEnvelope φ ν f := by
    have h := hΩ₀.envelope_isEnvelope
    rwa [show (fun p ↦ cotangentToAmbient (Ω₀ p).proj (Ω₀ p).2 +
        supportFn φ ν p • (ν p : AmbientSpace n)) = f from funext fun p ↦ by
      change cotangentToAmbient (ν p) 0 + supportFn φ ν p • (ν p : AmbientSpace n) = _
      rw [map_zero, zero_add, hconst]] at h
  have huniq := (example4_3_2_isCreative_and_createsUniqueEnvelope hφ).2.2.1
  have hnorm_sq (p : EuclideanSpace ℝ (Fin n)) :
      ‖projFirst n (f p)‖ ^ 2 + (f p (Fin.last n)) ^ 2 = |c| ^ 2 := by
    have hfp : ‖f p‖ ^ 2 = |c| ^ 2 := by
      rw [norm_smul, norm_eq_of_mem_sphere (ν p), mul_one, Real.norm_eq_abs]
    have hproj : ∑ i : Fin n, ‖(f p).ofLp (Fin.castSucc i)‖ ^ 2 = ‖projFirst n (f p)‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq (projFirst n (f p))).symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hproj] at hfp
    rwa [Real.norm_eq_abs, sq_abs] at hfp
  have hfwd (p : EuclideanSpace ℝ (Fin n)) : ‖projFirst n (f p)‖ < |c| ∧
      (f p) (Fin.last n) = clairautConstSol n c (projFirst n (f p)) := by
    have hlast : f p (Fin.last n) = -c / √(‖p‖ ^ 2 + 1) := by simp [f, ν]; ring
    have hden_pos : 0 < √(‖p‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hlast_ne : f p (Fin.last n) ≠ 0 := hlast ▸ div_ne_zero (neg_ne_zero.mpr hc) hden_pos.ne'
    refine ⟨(sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      (by nlinarith [hnorm_sq p, sq_pos_of_ne_zero hlast_ne]), ?_⟩
    rw [clairautConstSol, show |c| ^ 2 - ‖projFirst n (f p)‖ ^ 2 = (f p (Fin.last n)) ^ 2 by
      linarith [hnorm_sq p], Real.sqrt_sq_eq_abs, hlast]
    split_ifs with hcp
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le), neg_neg]
    · rw [abs_of_nonneg (div_nonneg (by linarith [not_lt.mp hcp]) hden_pos.le)]
  refine ⟨huniq, fun g hg ↦ ?_, hfwd, fun X hX ↦ ?_⟩
  · obtain ⟨_, _, hu⟩ := createsUniqueEnvelope_def.mp huniq
    exact (hu g hg).trans (hu f hf_env).symm
  · set Y := clairautConstSol n c X
    obtain ⟨_, _, hYn, _, hp₀_sqrt⟩ := clairautConstSol_props hc hX
    let p₀ : EuclideanSpace ℝ (Fin n) := (-1 / Y) • X
    have hf_p₀ : f p₀ = WithLp.toLp 2 (Fin.snoc (fun i ↦ X i) Y) := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [f, ν, PiLp.smul_apply, smul_eq_mul, coe_centralProjNormal_last, Fin.snoc_last]
        dsimp only [p₀, Y]; rw [hp₀_sqrt]; field_simp [hc, hYn]
      · simp only [f, ν, PiLp.smul_apply, smul_eq_mul, coe_centralProjNormal_castSucc,
          Fin.snoc_castSucc]
        dsimp only [p₀, Y]; rw [hp₀_sqrt]; simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hc, hYn]
    have hproj_p₀ : projFirst n (f p₀) = X := by
      ext i; rw [projFirst_apply, hf_p₀]; simp [Fin.snoc_castSucc]
    refine ⟨p₀, ⟨hproj_p₀, rfl, hf_p₀⟩, fun q ⟨hq_proj, _, _⟩ ↦ ?_⟩
    have hlast_q := (hfwd q).2; rw [hq_proj] at hlast_q
    have hf_q_eq : f q = f p₀ := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [hlast_q, hf_p₀]; simp [Fin.snoc_last, Y]
      · change projFirst n (f q) i = projFirst n (f p₀) i; rw [hq_proj, hproj_p₀]
    simpa [ν] using congrArg (centralProjInv n)
      (Subtype.ext (smul_right_injective (AmbientSpace n) hc hf_q_eq))

/-- **Example 4.3 (2), Clairaut PDE verification on `{X | ‖X‖ < |c|}`**: for `c ≠ 0`,
`Y(X) = clairautConstSol n c X` has gradient `∂Y/∂Xᵢ = -Xᵢ / Y(X)` and satisfies the Clairaut
PDE `Y(X) = ∑ i, Xᵢ (∂Y/∂Xᵢ)(X) + c / ν_{n+1}(∇Y(X))`. -/
theorem example4_3_2_const_supportFn_clairaut_pde {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {X : EuclideanSpace ℝ (Fin n)} (hX : ‖X‖ < |c|) :
    let Y := clairautConstSol n c
    let p : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ fderiv ℝ Y X (EuclideanSpace.single i 1)
    (∀ i : Fin n, fderiv ℝ Y X (EuclideanSpace.single i 1) = -X i / Y X) ∧
      Y X = ∑ i : Fin n, X i * p i +
        c / (centralProjNormal n p : AmbientSpace n) (Fin.last n) := by
  intro Y p
  obtain ⟨hpos, hY_sq, hYn, _, hsqrt_p⟩ := clairautConstSol_props hc hX
  have hnorm : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ ‖Z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ X) X := by
    rw [show (fun Z : EuclideanSpace ℝ (Fin n) ↦ ‖Z‖ ^ 2) = fun Z ↦ ⟪Z, Z⟫_ℝ from
      funext fun Z ↦ (real_inner_self_eq_norm_sq Z).symm]
    exact ((hasFDerivAt_id X).inner ℝ (hasFDerivAt_id X)).congr_fderiv
      (by ext v; simp [real_inner_comm]; ring)
  have hD : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ |c| ^ 2 - ‖Z‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ X) X :=
    ((hasFDerivAt_const (|c| ^ 2) X).sub hnorm).congr_fderiv (by ext v; simp)
  have hsqrt : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin n) ↦ √(|c| ^ 2 - ‖Z‖ ^ 2))
      ((1 / (2 * √(|c| ^ 2 - ‖X‖ ^ 2))) • ((-2 : ℝ) • innerSL ℝ X)) X :=
    ((Real.hasDerivAt_sqrt hpos.ne').hasFDerivAt.comp X hD).congr_fderiv
      (by ext v; simp [smul_eq_mul]; ring)
  have hY_fderiv : ∀ i : Fin n, fderiv ℝ Y X (EuclideanSpace.single i 1) = -X i / Y X := fun i ↦ by
    have hinner_single : innerSL ℝ X (EuclideanSpace.single i 1) = X i := by
      change ⟪X, EuclideanSpace.single i 1⟫_ℝ = X i; simp [EuclideanSpace.inner_single_right]
    have hsq_pos : 0 < √(|c| ^ 2 - ‖X‖ ^ 2) := Real.sqrt_pos.mpr hpos
    have hY_eq : Y = fun Z ↦ (if 0 < c then (-1 : ℝ) else 1) * √(|c| ^ 2 - ‖Z‖ ^ 2) :=
      funext fun Z ↦ by dsimp only [Y, clairautConstSol]; split_ifs <;> ring
    rw [hY_eq, (hsqrt.const_mul _).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hinner_single]
    split_ifs <;> field_simp [hsq_pos.ne']
  have hp_eq : p = (-1 / Y X) • X := by
    ext i; change fderiv ℝ Y X (EuclideanSpace.single i 1) = (-1 / Y X) * X i
    rw [hY_fderiv i]; ring
  have hsum : ∑ i : Fin n, X i * p i = -‖X‖ ^ 2 / Y X := by
    simp_rw [hp_eq, PiLp.smul_apply, smul_eq_mul, neg_div, one_div]
    rw [show ∑ i : Fin n, X i * (-(Y X)⁻¹ * X i) = -(Y X)⁻¹ * ∑ i : Fin n, (X i) ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]; ring
  refine ⟨hY_fderiv, ?_⟩
  rw [hsum, coe_centralProjNormal_last, hp_eq, hsqrt_p]
  dsimp only [Y] at hY_sq ⊢; field_simp [hYn, hc]; linarith

end CentralProjectionAndClairaut

end Papers.arxiv_2104_01574

end
