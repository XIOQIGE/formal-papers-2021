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

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Papers.arxiv_2108_10199.AnchoredBundle
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Frame-Independent `E`-Contractions and Smooth Nondegenerate `E`-Metrics

This module constructs two analytical bridges required across `arXiv:2108.10199` Section 3:

1. **Pointwise representation and frame-independent `traceContractL`**:
   - Every `E`-`1`-form `α : EOneForm I F V` acts pointwise via
     `pointwiseOneForm α x : V x →ₗ[ℝ] ℝ`.
   - Any `C^∞(M, ℝ)`-trilinear operator `L : Ω¹(E) × Γ(E) × Γ(E) → Γ(E)` depends at `x` only
     on `(pointwiseOneForm α x, u x, v x)`.
   - `traceContractL L conn u v` globalizes the Einstein-summed contraction `L(e^a, ∇_{X_a} u, v)`
     (appearing in `ec8`–`ec9`, `ec13`–`ec14`, `ec22`, `ec24`) independently of local frame and
     extension choices, proves it smooth, and proves the anchor-coboundary Leibniz rule:
     `traceContractL L conn (f • u) v = L (A.anchorCoboundary f) u v +`
     `f • traceContractL L conn u v`.
2. **Smooth nondegenerate `E`-metrics `EMetric` and musical inverse `EMetric.sharp` (`g⁻¹`)**:
   - `EMetric I F V` bundles a smooth field of symmetric nondegenerate bilinear forms on `V → M`,
     generalizing `TauCeti.Manifold.ContMDiffNondegenerateMetric` on `TM`.
   - `EMetric.sharp` constructs the global smooth inverse `g⁻¹ : Ω¹(E) →ₗ[C^∞(M, ℝ)] Γ(E)` via
     local-frame Gram determinants and Cramer's rule.

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, Eqs. `ec1`, `ec8`–`ec9`,
  `ec13`–`ec14`, `ec22`, `ec24`, `ec29`, `cc1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private lemma contMDiffSection_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply, ih]

private lemma contMDiffMap_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → C^∞⟮I, M; ℝ⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffMap.coe_add, Pi.add_apply, ih]

end Helpers

section PointwiseForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- A `C^∞(M, ℝ)`-linear map from sections to smooth functions depends at `x` only on the
section's fiber value at `x`. -/
theorem eOneForm_eq_of_section_eq (α : EOneForm I F V) {x : M} {u₁ u₂ : Cₛ^∞⟮I; F, V⟯}
    (h : u₁ x = u₂ x) : α u₁ x = α u₂ x := by
  classical
  let Φ : (Π y : M, V y) → ℝ := fun s ↦ if hs : CMDiff ∞ (T% s) then α ⟨s, hs⟩ x else 0
  have hadd : ∀ {s s' : Π y, V y}, CMDiff ∞ (T% s) → CMDiff ∞ (T% s') →
      Φ (s + s') = Φ s + Φ s' := fun {s s'} hs hs' ↦ by
    have hss : CMDiff ∞ (T% (s + s')) := hs.add_section hs'
    simp only [Φ, hss, hs, hs', ↓reduceDIte]
    change α ((⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) + ⟨s', hs'⟩) x = α ⟨s, hs⟩ x + α ⟨s', hs'⟩ x
    simp
  have hsmul : ∀ {f : M → ℝ} {s : Π y, V y}, ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% s) →
      Φ (f • s) = f x • Φ s := fun {f s} hf hs ↦ by
    have hfs : CMDiff ∞ (T% (f • s)) := hf.smul_section hs
    simp only [Φ, hfs, hs, ↓reduceDIte]
    let f' : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    have heq : (⟨f • s, hfs⟩ : Cₛ^∞⟮I; F, V⟯) = f' • ⟨s, hs⟩ := by
      ext y; rw [ContMDiffSection.smul_apply]; rfl
    rw [heq, LinearMap.map_smul]
    rfl
  have hΦ := eq_of_contMDiff_tensorial Φ x hadd hsmul u₁.contMDiff u₂.contMDiff h
  have h1 : Φ u₁ = α u₁ x := by
    have hu : (⟨(u₁ : ∀ y, V y), u₁.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = u₁ := by cases u₁; rfl
    simp only [Φ, u₁.contMDiff, ↓reduceDIte, hu]
  have h2 : Φ u₂ = α u₂ x := by
    have hu : (⟨(u₂ : ∀ y, V y), u₂.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = u₂ := by cases u₂; rfl
    simp only [Φ, u₂.contMDiff, ↓reduceDIte, hu]
  rw [← h1, ← h2]
  exact hΦ

/-- A `C^∞(M, ℝ)`-linear map from sections of `V` to sections of `W` depends at `x` only on the
input section's fiber value at `x`. -/
theorem sectionLinear_eq_of_section_eq {F_W : Type*} [NormedAddCommGroup F_W]
    [NormedSpace ℝ F_W] {W : M → Type*} [TopologicalSpace (TotalSpace F_W W)]
    [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
    [FiberBundle F_W W] [VectorBundle ℝ F_W W]
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯) {x : M} {u₁ u₂ : Cₛ^∞⟮I; F, V⟯}
    (h : u₁ x = u₂ x) : T u₁ x = T u₂ x := by
  classical
  let Φ : (Π y : M, V y) → W x := fun s ↦ if hs : CMDiff ∞ (T% s) then T ⟨s, hs⟩ x else 0
  have hadd : ∀ {s s' : Π y, V y}, CMDiff ∞ (T% s) → CMDiff ∞ (T% s') →
      Φ (s + s') = Φ s + Φ s' := fun {s s'} hs hs' ↦ by
    have hss : CMDiff ∞ (T% (s + s')) := hs.add_section hs'
    simp only [Φ, hss, hs, hs', ↓reduceDIte]
    change T ((⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) + ⟨s', hs'⟩) x = T ⟨s, hs⟩ x + T ⟨s', hs'⟩ x
    simp
  have hsmul : ∀ {f : M → ℝ} {s : Π y, V y}, ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% s) →
      Φ (f • s) = f x • Φ s := fun {f s} hf hs ↦ by
    have hfs : CMDiff ∞ (T% (f • s)) := hf.smul_section hs
    simp only [Φ, hfs, hs, ↓reduceDIte]
    let f' : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    have heq : (⟨f • s, hfs⟩ : Cₛ^∞⟮I; F, V⟯) = f' • ⟨s, hs⟩ := by
      ext y; rw [ContMDiffSection.smul_apply]; rfl
    rw [heq, LinearMap.map_smul, ContMDiffSection.smul_apply]
    rfl
  have hΦ := eq_of_contMDiff_tensorial Φ x hadd hsmul u₁.contMDiff u₂.contMDiff h
  have h1 : Φ u₁ = T u₁ x := by
    have hu : (⟨(u₁ : ∀ y, V y), u₁.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = u₁ := by cases u₁; rfl
    simp only [Φ, u₁.contMDiff, ↓reduceDIte, hu]
  have h2 : Φ u₂ = T u₂ x := by
    have hu : (⟨(u₂ : ∀ y, V y), u₂.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = u₂ := by cases u₂; rfl
    simp only [Φ, u₂.contMDiff, ↓reduceDIte, hu]
  rw [← h1, ← h2]
  exact hΦ

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- The anchor directional derivative `ρ(a)(f)` at `x₀` depends only on `a x₀` and the germ of
`f` at `x₀`. -/
theorem anchorDeriv_eq_of_eventuallyEq (A : AnchoredBundle I F V) {x₀ : M}
    {a a' : Cₛ^∞⟮I; F, V⟯} {f f' : C^∞⟮I, M; ℝ⟯}
    (ha : a x₀ = a' x₀) (hf : (f : M → ℝ) =ᶠ[𝓝 x₀] f') :
    A.anchorDeriv a f x₀ = A.anchorDeriv a' f' x₀ := by
  have h1 : A.anchorDeriv a f x₀ = A.anchorDeriv a' f x₀ := by
    rw [AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorDeriv_apply, ha]
  have h2 : A.anchorDeriv a' f x₀ = A.anchorDeriv a' f' x₀ := by
    rw [AnchoredBundle.anchorDeriv_def, AnchoredBundle.anchorDeriv_def]
    exact Derivation.apply_congr_of_eventuallyEq (vectorFieldDerivation (A.anchorField a')) hf
  exact h1.trans h2

/-- A linear `E`-connection `∇_u v` at `x₀` depends only on `u x₀` in its first argument. -/
theorem eConn_eq_of_section_eq_left {A : AnchoredBundle I F V} (conn : A.LinearEConn)
    {x₀ : M} {u u' v : Cₛ^∞⟮I; F, V⟯} (hu : u x₀ = u' x₀) :
    conn u v x₀ = conn u' v x₀ := by
  let cu : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
    { toFun w := conn w v
      map_add' _ _ := AnchoredBundle.EConn.map_add_left conn _ _ v
      map_smul' f w := AnchoredBundle.EConn.map_smul_left conn f w v }
  exact sectionLinear_eq_of_section_eq cu hu

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- A linear `E`-connection `∇_u v` at `x₀` depends only on the germ of `v` at `x₀` in its
second argument. -/
theorem eConn_eq_of_eventuallyEq_right {A : AnchoredBundle I F V} (conn : A.LinearEConn)
    {x₀ : M} {u v v' : Cₛ^∞⟮I; F, V⟯} (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) :
    conn u v x₀ = conn u v' x₀ := by
  have hvx₀ : v x₀ = v' x₀ := mem_of_mem_nhds hv
  have hs : {y : M | v y = v' y} ∈ 𝓝 x₀ := hv
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hs).mem_iff.mp hs
  let χfn : C^∞⟮I, M; ℝ⟯ := ⟨χ, χ.contMDiff⟩
  have hzero : χfn • (v - v') = 0 := by
    ext y
    rw [ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply]
    by_cases hy : χ y = 0
    · change χ y • (v y - v' y) = 0
      rw [hy, zero_smul]
    · have hyS : v y = v' y := hχ hy
      rw [hyS, sub_self, smul_zero]
  have h1 := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ conn u s x₀) hzero
  rw [conn.leibniz, AnchoredBundle.EConn.map_zero_right, ContMDiffSection.coe_zero,
    Pi.zero_apply, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.coe_sub, Pi.sub_apply, hvx₀, sub_self,
    smul_zero, zero_add] at h1
  have hχx₀ : χfn x₀ = 1 := χ.eq_one
  rw [hχx₀, one_smul, AnchoredBundle.EConn.map_sub_right, ContMDiffSection.coe_sub,
    Pi.sub_apply] at h1
  exact sub_eq_zero.mp h1

/-- Germ locality of a linear `E`-connection `∇_u v` at `x₀`. -/
theorem eConn_eq_of_eventuallyEq {A : AnchoredBundle I F V} (conn : A.LinearEConn)
    {x₀ : M} {u u' v v' : Cₛ^∞⟮I; F, V⟯} (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y)
    (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) :
    conn u v x₀ = conn u' v' x₀ :=
  (eConn_eq_of_section_eq_left conn (mem_of_mem_nhds hu)).trans
    (eConn_eq_of_eventuallyEq_right conn hv)

/-- Fiberwise linear functional `V x →ₗ[ℝ] ℝ` induced by a smooth `E`-`1`-form `α` at `x`. -/
def pointwiseOneForm (α : EOneForm I F V) (x : M) : V x →ₗ[ℝ] ℝ where
  toFun v :=
    α ⟨(FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose,
        (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.1⟩ x
  map_add' v₁ v₂ := by
    have h₁ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₁
    have h₂ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₂
    have h₁₂ := FiberBundle.exists_contMDiff_section_eq I F ∞ (v₁ + v₂)
    let s₁ : Cₛ^∞⟮I; F, V⟯ := ⟨h₁.choose, h₁.choose_spec.1⟩
    let s₂ : Cₛ^∞⟮I; F, V⟯ := ⟨h₂.choose, h₂.choose_spec.1⟩
    let s₁₂ : Cₛ^∞⟮I; F, V⟯ := ⟨h₁₂.choose, h₁₂.choose_spec.1⟩
    have heq : s₁₂ x = (s₁ + s₂) x := by
      rw [ContMDiffSection.coe_add, Pi.add_apply]
      exact h₁₂.choose_spec.2.trans (congrArg₂ (· + ·) h₁.choose_spec.2.symm h₂.choose_spec.2.symm)
    calc
      α s₁₂ x = α (s₁ + s₂) x := eOneForm_eq_of_section_eq α heq
      _ = α s₁ x + α s₂ x := by simp
  map_smul' c v := by
    have h := FiberBundle.exists_contMDiff_section_eq I F ∞ v
    have hc := FiberBundle.exists_contMDiff_section_eq I F ∞ (c • v)
    let s : Cₛ^∞⟮I; F, V⟯ := ⟨h.choose, h.choose_spec.1⟩
    let sc : Cₛ^∞⟮I; F, V⟯ := ⟨hc.choose, hc.choose_spec.1⟩
    have heq : sc x = (c • s) x := by
      rw [ContMDiffSection.coe_smul, Pi.smul_apply]
      exact hc.choose_spec.2.trans (congrArg (c • ·) h.choose_spec.2.symm)
    calc
      α sc x = α (c • s) x := eOneForm_eq_of_section_eq α heq
      _ = c • α s x := by
        rw [LinearMapClass.map_smul_of_tower]
        rfl

@[simp]
theorem pointwiseOneForm_apply (α : EOneForm I F V) (u : Cₛ^∞⟮I; F, V⟯) (x : M) :
    pointwiseOneForm α x (u x) = α u x := by
  rw [pointwiseOneForm]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h := FiberBundle.exists_contMDiff_section_eq I F ∞ (u x)
  exact eOneForm_eq_of_section_eq α h.choose_spec.2

/-- Globally smooth cutoff of the local frame `t.localFrame b i` by a bump function `ρ` supported
inside `t.baseSet`. -/
private def bumpFrame {ι : Type*} (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
    (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) : Cₛ^∞⟮I; F, V⟯ where
  toFun := (ρ : M → ℝ) • t.localFrame b i
  contMDiff_toFun :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport t.open_baseSet hρ
      (t.contMDiffOn_localFrame_baseSet ∞ b i)

omit [FiniteDimensional ℝ F] in
private lemma bumpFrame_apply_of_eq_one {ι : Type*} (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) {y : M} (hy : ρ y = 1) :
    bumpFrame t b ρ hρ i y = t.localFrame b i y := by
  change ρ y • t.localFrame b i y = t.localFrame b i y
  rw [hy, one_smul]

private lemma bumpCoform_smooth {ι : Type*} (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) (u : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ρ y * t.localFrameCoeff I b i y (u y)) := by
  apply contMDiff_of_tsupport
  intro y hy
  have hyρ : y ∈ tsupport (ρ : M → ℝ) := tsupport_mul_subset_left hy
  exact ρ.contMDiff.contMDiffAt.mul
    (contMDiffAt_localFrameCoeff b (hρ hyρ) u.contMDiff.contMDiffAt i)

/-- Globally smooth `E`-`1`-form cutting off `t.localFrameCoeff I b i` by a bump function `ρ`
supported inside `t.baseSet`. -/
private def bumpCoform {ι : Type*} (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
    (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) : EOneForm I F V where
  toFun u := ⟨fun y ↦ ρ y * t.localFrameCoeff I b i y (u y), bumpCoform_smooth t b ρ hρ i u⟩
  map_add' u₁ u₂ := by
    ext y
    change ρ y * t.localFrameCoeff I b i y ((u₁ + u₂) y) =
      ρ y * t.localFrameCoeff I b i y (u₁ y) + ρ y * t.localFrameCoeff I b i y (u₂ y)
    rw [ContMDiffSection.coe_add, Pi.add_apply, map_add, mul_add]
  map_smul' f u := by
    ext y
    rw [RingHom.id_apply]
    change ρ y * t.localFrameCoeff I b i y ((f • u) y) =
      f y * (ρ y * t.localFrameCoeff I b i y (u y))
    rw [ContMDiffSection.smul_apply, map_smul, smul_eq_mul]
    ring

private lemma bumpCoform_apply {ι : Type*} (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) (u : Cₛ^∞⟮I; F, V⟯) (y : M) :
    bumpCoform t b ρ hρ i u y = ρ y * t.localFrameCoeff I b i y (u y) := rfl

private lemma bumpCoform_apply_of_eq_one {ι : Type*} (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (b : Basis ι ℝ F) {x₀ : M} (ρ : SmoothBumpFunction I x₀)
    (hρ : tsupport (ρ : M → ℝ) ⊆ t.baseSet) (i : ι) (u : Cₛ^∞⟮I; F, V⟯) {y : M}
    (hy : ρ y = 1) :
    bumpCoform t b ρ hρ i u y = t.localFrameCoeff I b i y (u y) := by
  simp [bumpCoform_apply, hy]

variable (I F V) in
/-- Around any point `x₀ : M`, there exists an open neighborhood `U` of `x₀` and global smooth
sections `X : Fin n → Γ(E)` and dual `E`-`1`-forms `α : Fin n → Ω¹(E)` forming a local dual frame
on `U`. -/
theorem exists_local_dual_frame (x₀ : M) :
    ∃ (n : ℕ) (U : Set M) (_ : IsOpen U) (_ : x₀ ∈ U)
      (X : Fin n → Cₛ^∞⟮I; F, V⟯) (α : Fin n → EOneForm I F V),
      (∀ y ∈ U, ∀ u : Cₛ^∞⟮I; F, V⟯, u y = ∑ i, (α i u y) • X i y) ∧
      (∀ y ∈ U, ∀ i j : Fin n, α i (X j) y = if i = j then 1 else 0) := by
  classical
  let t := trivializationAt F V x₀
  have hxt : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x₀
  have ht : t.baseSet ∈ 𝓝 x₀ := t.open_baseSet.mem_nhds hxt
  obtain ⟨ρ, hρt, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) ht).mem_iff.mp ht
  have h1 : interior {y : M | ρ y = 1} ∈ 𝓝 x₀ := interior_mem_nhds.mpr ρ.eventuallyEq_one
  have hU_mem : interior {y : M | ρ y = 1} ∩ t.baseSet ∈ 𝓝 x₀ := Filter.inter_mem h1 ht
  let U : Set M := interior {y : M | ρ y = 1} ∩ t.baseSet
  have hU_open : IsOpen U := isOpen_interior.inter t.open_baseSet
  have hx₀U : x₀ ∈ U := mem_of_mem_nhds hU_mem
  let b := Basis.ofVectorSpace ℝ F
  let ι := Basis.ofVectorSpaceIndex ℝ F
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFin ι
  let X : Fin (Fintype.card ι) → Cₛ^∞⟮I; F, V⟯ := fun k ↦ bumpFrame t b ρ hρt (e.symm k)
  let α : Fin (Fintype.card ι) → EOneForm I F V := fun k ↦ bumpCoform t b ρ hρt (e.symm k)
  refine ⟨Fintype.card ι, U, hU_open, hx₀U, X, α, ?_, ?_⟩
  · intro y hy u
    have hρy : ρ y = 1 := interior_subset hy.1
    calc
      u y = ∑ i, t.localFrameCoeff I b i y (u y) • t.localFrame b i y :=
        t.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := u) hy.2
      _ = ∑ k : Fin (Fintype.card ι),
          t.localFrameCoeff I b (e.symm k) y (u y) • t.localFrame b (e.symm k) y :=
        (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ k, (α k u y) • X k y := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bumpCoform_apply_of_eq_one t b ρ hρt (e.symm k) u hρy,
          bumpFrame_apply_of_eq_one t b ρ hρt (e.symm k) hρy]
  · intro y hy i j
    have hρy : ρ y = 1 := interior_subset hy.1
    change bumpCoform t b ρ hρt (e.symm i) (bumpFrame t b ρ hρt (e.symm j)) y = _
    rw [bumpCoform_apply_of_eq_one t b ρ hρt (e.symm i) _ hρy,
      bumpFrame_apply_of_eq_one t b ρ hρt (e.symm j) hρy,
      localFrameCoeff_localFrame b hy.2 (e.symm i) (e.symm j)]
    simp [e.symm.injective.eq_iff]

/-- Two smooth `E`-`1`-forms that induce the same pointwise functional at `x₀` agree on a local
cutoff neighborhood, so any `C^∞`-trilinear operator `L` agrees on them at `x₀`. -/
theorem trilinear_L_eq_of_pointwise_eq
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    {x₀ : M} {α α' : EOneForm I F V} {u u' v v' : Cₛ^∞⟮I; F, V⟯}
    (hα : pointwiseOneForm α x₀ = pointwiseOneForm α' x₀)
    (hu : u x₀ = u' x₀) (hv : v x₀ = v' x₀) :
    L α u v x₀ = L α' u' v' x₀ := by
  classical
  have huv : L α' u v x₀ = L α' u' v' x₀ := by
    have h1 : L α' u v x₀ = L α' u' v x₀ :=
      sectionLinear_eq_of_section_eq ((L α').flip v) hu
    have h2 : L α' u' v x₀ = L α' u' v' x₀ :=
      sectionLinear_eq_of_section_eq (L α' u') hv
    exact h1.trans h2
  rw [← huv]
  obtain ⟨n, U, hU, hx₀U, X, e, hdecomp, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x₀
  have hU_mem : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀U
  obtain ⟨χ, hχU, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU_mem).mem_iff.mp hU_mem
  let χfn : C^∞⟮I, M; ℝ⟯ := ⟨χ, χ.contMDiff⟩
  have hcut (β : EOneForm I F V) :
      χfn • β = ∑ i, (χfn * β (X i)) • e i := by
    ext s y
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply, contMDiffMap_sum_apply]
    change χ y * β s y = ∑ i, (χ y * β (X i) y) * e i s y
    by_cases hy : χ y = 0
    · simp [hy]
    · have hyU : y ∈ U := hχU (subset_tsupport _ hy)
      have hs : β s y = ∑ i, e i s y * β (X i) y := by
        have hsum : s y = (∑ i, (ContMDiffMap.const (e i s y) : C^∞⟮I, M; ℝ⟯) • X i) y := by
          rw [contMDiffSection_sum_apply, hdecomp y hyU s]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ContMDiffSection.smul_apply]
          rfl
        calc
          β s y = β (∑ i, (ContMDiffMap.const (e i s y) : C^∞⟮I, M; ℝ⟯) • X i) y :=
            eOneForm_eq_of_section_eq β hsum
          _ = ∑ i, e i s y * β (X i) y := by
            rw [map_sum, contMDiffMap_sum_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.map_smul, smul_eq_mul]
            rfl
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hχx₀ : χfn x₀ = 1 := χ.eq_one
  have hαX (i : Fin n) : α (X i) x₀ = α' (X i) x₀ := by
    rw [← pointwiseOneForm_apply α (X i) x₀, ← pointwiseOneForm_apply α' (X i) x₀, hα]
  have hL (β : EOneForm I F V) :
      L β u v x₀ = ∑ i, β (X i) x₀ • L (e i) u v x₀ := by
    have h1 := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ s x₀)
      (congrArg (fun f : EOneForm I F V ↦ L f u v) (hcut β))
    have hLχ : L (χfn • β) u v x₀ = χfn x₀ • L β u v x₀ := by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ContMDiffSection.smul_apply]
    have hRχ : L (∑ i, (χfn * β (X i)) • e i) u v x₀ =
        ∑ i, (χfn x₀ * β (X i) x₀) • L (e i) u v x₀ := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        contMDiffSection_sum_apply, ContMDiffSection.smul_apply, ContMDiffMap.coe_mul,
        Pi.mul_apply]
    rw [hLχ, hRχ, hχx₀, one_smul] at h1
    simpa [one_mul] using h1
  rw [hL α, hL α']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hαX i]

/-- Pointwise invariance of dual-basis contraction at `x`: for any linear map `B` pairing a
covector on `V x` and a tangent-like vector `(∇ X_i u) x` into `V x`, `∑ i, B (α_i) (∇ X_i u)` is
independent of the dual basis `(α_i, X_i)`. -/
private lemma pointwise_dual_basis_contraction_eq {A : AnchoredBundle I F V}
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) (x : M)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (α' : ι' → EOneForm I F V) (X' : ι' → Cₛ^∞⟮I; F, V⟯)
    (hdual' : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ j, (α' j s x) • X' j x) :
    ∑ i, L (α i) (conn (X i) u) v x = ∑ j, L (α' j) (conn (X' j) u) v x := by
  let conn_u : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
    { toFun w := conn w u
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  have hconn_pt (w : Cₛ^∞⟮I; F, V⟯) (coeffs : ι → ℝ)
      (secs : ι → Cₛ^∞⟮I; F, V⟯) (hw : w x = ∑ i, coeffs i • secs i x) :
      conn w u x = ∑ i, coeffs i • conn (secs i) u x := by
    have hsum : w x = (∑ i, (ContMDiffMap.const (coeffs i) : C^∞⟮I, M; ℝ⟯) • secs i) x := by
      rw [contMDiffSection_sum_apply, hw]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      rfl
    have h1 := sectionLinear_eq_of_section_eq conn_u hsum
    change (conn_u w) x = ∑ i, coeffs i • conn (secs i) u x
    rw [h1]
    simp only [conn_u, map_sum, contMDiffSection_sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.map_smul, ContMDiffSection.smul_apply]
    rfl
  have hX'_expand (j : ι') :
      conn (X' j) u x = ∑ i, (α i (X' j) x) • conn (X i) u x :=
    hconn_pt (X' j) (fun i : ι ↦ α i (X' j) x) X (hdual (X' j))
  have hα'_expand (j : ι') :
      pointwiseOneForm (α' j) x =
        pointwiseOneForm (∑ k, (ContMDiffMap.const (α' j (X k) x) : C^∞⟮I, M; ℝ⟯) • α k) x := by
    ext v₀
    obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
    let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
    have hs_eval : ss x = v₀ := hsx
    rw [← hs_eval, pointwiseOneForm_apply, pointwiseOneForm_apply]
    have h1 : ss x = ∑ k, (α k ss x) • X k x := hdual ss
    have hα's : α' j ss x = ∑ k, α k ss x * α' j (X k) x := by
      have := congrArg (pointwiseOneForm (α' j) x) h1
      rw [pointwiseOneForm_apply] at this
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.map_smul, pointwiseOneForm_apply, smul_eq_mul]
    rw [hα's, LinearMap.sum_apply, contMDiffMap_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
    change α k ss x * α' j (X k) x = α' j (X k) x * α k ss x
    exact mul_comm _ _
  have hL_term (j : ι') :
      L (α' j) (conn (X' j) u) v x =
        ∑ k, ∑ i, (α' j (X k) x * α i (X' j) x) • L (α k) (conn (X i) u) v x := by
    have hs₁ : (∑ i, (ContMDiffMap.const (α i (X' j) x) : C^∞⟮I, M; ℝ⟯) • conn (X i) u) x =
        conn (X' j) u x := by
      rw [contMDiffSection_sum_apply, hX'_expand j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      rfl
    have h1 :=
      trilinear_L_eq_of_pointwise_eq L (v := v) (v' := v) (hα'_expand j) hs₁.symm rfl
    rw [h1]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
      contMDiffSection_sum_apply, ContMDiffSection.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    rfl
  have hdelta (k i : ι) :
      ∑ j : ι', α' j (X k) x * α i (X' j) x = α i (X k) x := by
    have hk := congrArg (pointwiseOneForm (α i) x) (hdual' (X k))
    rw [pointwiseOneForm_apply] at hk
    rw [hk, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, pointwiseOneForm_apply, smul_eq_mul]
  have hL_sum_i (k : ι) :
      ∑ i, α i (X k) x • L (α k) (conn (X i) u) v x =
        L (α k) (conn (X k) u) v x := by
    have hXk : (∑ i, (ContMDiffMap.const (α i (X k) x) : C^∞⟮I, M; ℝ⟯) • conn (X i) u) x =
        conn (X k) u x := by
      rw [contMDiffSection_sum_apply, hconn_pt (X k) (fun i : ι ↦ α i (X k) x) X (hdual (X k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      rfl
    have h2 := trilinear_L_eq_of_pointwise_eq L (α := α k) (α' := α k) (v := v) (v' := v)
      rfl hXk rfl
    rw [← h2]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply,
      contMDiffSection_sum_apply, ContMDiffSection.smul_apply]
    rfl
  symm
  calc
    ∑ j, L (α' j) (conn (X' j) u) v x
        = ∑ j, ∑ k, ∑ i, (α' j (X k) x * α i (X' j) x) • L (α k) (conn (X i) u) v x :=
          Finset.sum_congr rfl fun j _ ↦ hL_term j
    _ = ∑ k, ∑ i, (∑ j : ι', α' j (X k) x * α i (X' j) x) • L (α k) (conn (X i) u) v x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
    _ = ∑ k, ∑ i, α i (X k) x • L (α k) (conn (X i) u) v x := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hdelta k i]
    _ = ∑ k, L (α k) (conn (X k) u) v x := Finset.sum_congr rfl fun k _ ↦ hL_sum_i k

private noncomputable def traceContractLVal {A : AnchoredBundle I F V}
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) (x : M) : V x :=
  let h := exists_local_dual_frame (I := I) (F := F) (V := V) x
  let X := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let α := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  ∑ i : Fin h.choose, L (α i) (conn (X i) u) v x

/-- Global, frame-independent contraction `L(e^a, ∇_{X_a} u, v)` (`ec8`, `ec13`, `ec22`, `ec24`)
for a `C^∞(M, ℝ)`-trilinear operator `L` and a linear `E`-connection `∇` on `V`. -/
def traceContractL {A : AnchoredBundle I F V}
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ where
  toFun := traceContractLVal L conn u v
  contMDiff_toFun x₀ := by
    classical
    obtain ⟨n₀, U₀, hU₀, hx₀U₀, X₀, α₀, hdual₀, -⟩ :=
      exists_local_dual_frame (I := I) (F := F) (V := V) x₀
    let loc : Cₛ^∞⟮I; F, V⟯ := ∑ i : Fin n₀, L (α₀ i) (conn (X₀ i) u) v
    refine (loc.contMDiff x₀).congr_of_eventuallyEq ?_
    filter_upwards [hU₀.mem_nhds hx₀U₀] with y hy
    refine congrArg (TotalSpace.mk' F y) ?_
    simp only [loc, contMDiffSection_sum_apply]
    let hyEx := exists_local_dual_frame (I := I) (F := F) (V := V) y
    let Uy := hyEx.choose_spec.choose
    have hyUy : y ∈ Uy := hyEx.choose_spec.choose_spec.choose_spec.choose
    let Xy := hyEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let αy := hyEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hdualy :=
      hyEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    exact (pointwise_dual_basis_contraction_eq L conn u v y α₀ X₀ (fun s ↦ hdual₀ y hy s)
      αy Xy (fun s ↦ hdualy y hyUy s)).symm

/-- On any neighborhood `U` and any smooth sections `(α, X)` giving a dual frame expansion at `x`,
`traceContractL L conn u v x` equals the finite sum `∑ i, L (α i) (conn (X i) u) v x`. -/
theorem traceContractL_eq_sum_at {A : AnchoredBundle I F V}
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) {x : M}
    {ι : Type*} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) :
    traceContractL L conn u v x = ∑ i, L (α i) (conn (X i) u) v x := by
  classical
  change traceContractLVal L conn u v x = _
  let hxEx := exists_local_dual_frame (I := I) (F := F) (V := V) x
  let Ux := hxEx.choose_spec.choose
  have hxUx : x ∈ Ux := hxEx.choose_spec.choose_spec.choose_spec.choose
  let Xx := hxEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let αx := hxEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hdualx :=
    hxEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  exact pointwise_dual_basis_contraction_eq L conn u v x αx Xx (fun s ↦ hdualx x hxUx s)
    α X hdual

/-- **Anchor-coboundary Leibniz rule** (`cc1`, `pc2`, `pc3`):
`L(e^a, ∇_{X_a}(f • u), v) = L(Df, u, v) + f • L(e^a, ∇_{X_a} u, v)`. -/
theorem traceContractL_smul_first {A : AnchoredBundle I F V}
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (conn : A.LinearEConn) (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn (f • u) v =
      L (A.anchorCoboundary f) u v + f • traceContractL L conn u v := by
  classical
  ext x
  obtain ⟨n, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    traceContractL_eq_sum_at L conn (f • u) v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u v α X (fun s ↦ hdual x hxU s)]
  have hterm (i : Fin n) :
      L (α i) (conn (X i) (f • u)) v x =
        A.anchorDeriv (X i) f x • L (α i) u v x + f x • L (α i) (conn (X i) u) v x := by
    have hleib := conn.leibniz (X i) f u
    have heq := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ L (α i) s v x) hleib
    simpa [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using heq
  have hcob :
      pointwiseOneForm (∑ i, A.anchorDeriv (X i) f • α i) x =
        pointwiseOneForm (A.anchorCoboundary f) x := by
    ext w₀
    obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w₀
    let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
    have hssx : ss x = w₀ := hsx
    rw [← hssx, pointwiseOneForm_apply, pointwiseOneForm_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, contMDiffMap_sum_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul, AnchoredBundle.anchorCoboundary_apply]
    have hss : ss x = (∑ i, (ContMDiffMap.const (α i ss x) : C^∞⟮I, M; ℝ⟯) • X i) x := by
      rw [contMDiffSection_sum_apply, hdual x hxU ss]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      rfl
    have hderiv : A.anchorDeriv ss f x = ∑ i, α i ss x * A.anchorDeriv (X i) f x := by
      have ha : A.anchor x (ss x) =
          A.anchor x ((∑ i, (ContMDiffMap.const (α i ss x) : C^∞⟮I, M; ℝ⟯) • X i) x) :=
        congrArg (A.anchor x) hss
      rw [AnchoredBundle.anchorDeriv_apply, ha, contMDiffSection_sum_apply]
      simp only [ContMDiffSection.smul_apply, map_sum, map_smul, smul_eq_mul,
        AnchoredBundle.anchorDeriv_apply]
      rfl
    rw [hderiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change A.anchorDeriv (X i) f x * α i ss x = α i ss x * A.anchorDeriv (X i) f x
    exact mul_comm _ _
  have h1 : (∑ i, A.anchorDeriv (X i) f x • L (α i) u v x) =
      L (∑ i, A.anchorDeriv (X i) f • α i) u v x := by
    simp [map_sum, map_smul, contMDiffSection_sum_apply]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, ← Finset.smul_sum, h1,
    trilinear_L_eq_of_pointwise_eq L hcob rfl rfl]

section Algebra

variable {A : AnchoredBundle I F V}
  (L L₁ L₂ : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
  (conn conn' : A.LinearEConn)

@[simp]
theorem traceContractL_zero_L (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL (0 : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) conn u v = 0 := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [traceContractL_eq_sum_at _ conn u v α X (fun s ↦ hdual x hxU s)]
  simp

theorem traceContractL_add_L (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL (L₁ + L₂) conn u v =
      traceContractL L₁ conn u v + traceContractL L₂ conn u v := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.coe_add, Pi.add_apply,
    traceContractL_eq_sum_at (L₁ + L₂) conn u v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L₁ conn u v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L₂ conn u v α X (fun s ↦ hdual x hxU s)]
  simp [Finset.sum_add_distrib]

theorem traceContractL_add_first (u₁ u₂ v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn (u₁ + u₂) v =
      traceContractL L conn u₁ v + traceContractL L conn u₂ v := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.coe_add, Pi.add_apply,
    traceContractL_eq_sum_at L conn (u₁ + u₂) v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u₁ v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u₂ v α X (fun s ↦ hdual x hxU s)]
  simp [Finset.sum_add_distrib]

theorem traceContractL_zero_first (v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn 0 v = 0 := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [traceContractL_eq_sum_at L conn 0 v α X (fun s ↦ hdual x hxU s)]
  simp

theorem traceContractL_neg_first (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn (-u) v = -traceContractL L conn u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← traceContractL_add_first, neg_add_cancel, traceContractL_zero_first]

theorem traceContractL_sub_first (u₁ u₂ v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn (u₁ - u₂) v =
      traceContractL L conn u₁ v - traceContractL L conn u₂ v := by
  rw [sub_eq_add_neg, traceContractL_add_first, traceContractL_neg_first, sub_eq_add_neg]

theorem traceContractL_const_smul_first (c : ℝ) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn (c • u) v = c • traceContractL L conn u v := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.coe_smul, Pi.smul_apply,
    traceContractL_eq_sum_at L conn (c • u) v α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u v α X (fun s ↦ hdual x hxU s)]
  simp [Finset.smul_sum]

theorem traceContractL_add_second (u v₁ v₂ : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn u (v₁ + v₂) =
      traceContractL L conn u v₁ + traceContractL L conn u v₂ := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.coe_add, Pi.add_apply,
    traceContractL_eq_sum_at L conn u (v₁ + v₂) α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u v₁ α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u v₂ α X (fun s ↦ hdual x hxU s)]
  simp [Finset.sum_add_distrib]

theorem traceContractL_smul_second (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn u (f • v) = f • traceContractL L conn u v := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  rw [ContMDiffSection.smul_apply,
    traceContractL_eq_sum_at L conn u (f • v) α X (fun s ↦ hdual x hxU s),
    traceContractL_eq_sum_at L conn u v α X (fun s ↦ hdual x hxU s)]
  simp [Finset.smul_sum]

/-- Post-composition of a `C^∞(M, ℝ)`-trilinear operator `L` with a `C^∞(M, ℝ)`-linear bundle
endomorphism `P`. -/
def postCompTrilinear (P : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (L : EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun α :=
    LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
      (fun w z ↦ P (L α w z))
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ x; simp
  map_smul' _ _ := by ext _ _ x; simp

theorem map_traceContractL (P : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    P (traceContractL L conn u v) = traceContractL (postCompTrilinear P L) conn u v := by
  ext x
  obtain ⟨_, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  have h1 : P (traceContractL L conn u v) x = P (∑ i, L (α i) (conn (X i) u) v) x := by
    refine sectionLinear_eq_of_section_eq P ?_
    rw [contMDiffSection_sum_apply]
    exact traceContractL_eq_sum_at L conn u v α X (fun s ↦ hdual x hxU s)
  rw [h1, map_sum, contMDiffSection_sum_apply,
    traceContractL_eq_sum_at (postCompTrilinear P L) conn u v α X (fun s ↦ hdual x hxU s)]
  rfl

/-- Contraction of the difference tensor `L(e^a, Δ(∇, ∇')(X_a, u), v)` equals
`traceContractL L ∇ u v - traceContractL L ∇' u v`. -/
theorem traceContractL_sub_eq_sum_connDiff (u v : Cₛ^∞⟮I; F, V⟯) {x : M}
    {ι : Type*} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) :
    (traceContractL L conn u v - traceContractL L conn' u v) x =
      ∑ i, L (α i) (AnchoredBundle.connDiff conn conn' (X i) u) v x := by
  rw [ContMDiffSection.coe_sub, Pi.sub_apply,
    traceContractL_eq_sum_at L conn u v α X hdual,
    traceContractL_eq_sum_at L conn' u v α X hdual,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [AnchoredBundle.connDiff_apply, map_sub]

end Algebra

end PointwiseForms

/-! ### Smooth nondegenerate `E`-metrics and smooth sharp isomorphism `g⁻¹` -/

section Metrics

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- A smooth field of symmetric nondegenerate real bilinear forms (`E`-metric) on `V → M` (`ec1`).
-/
structure EMetric where
  /-- The smooth section of continuous bilinear forms on `V`. -/
  toContMDiffSection :
    Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ⟯
  /-- Fiberwise symmetry `g_x(u, v) = g_x(v, u)`. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- Fiberwise nondegeneracy `g_x(u, ·) = 0 → u = 0`. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

namespace EMetric

instance : CoeFun (EMetric I F V) fun _ ↦ (x : M) → V x →L[ℝ] V x →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

@[ext]
theorem ext {g h : EMetric I F V} (heq : ∀ x u v, g x u v = h x u v) : g = h := by
  cases g with
  | mk gs _ _ =>
    cases h with
    | mk hs _ _ =>
      congr 1
      apply ContMDiffSection.ext
      intro x
      ext u v
      exact heq x u v

theorem apply_comm (g : EMetric I F V) (x : M) (u v : V x) : g x u v = g x v u :=
  (g.symm x).eq u v

private def evalEBilin (g : EMetric I F V) (u v : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ g x (u x) (v x), fun x₀ ↦ by
    have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) x (g x (u x))) x₀ :=
      g.toContMDiffSection.contMDiff.contMDiffAt.clm_bundle_apply u.contMDiff.contMDiffAt
    have hz := h1.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) v.contMDiff.contMDiffAt
    rw [contMDiffAt_section_iff] at hz
    simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using hz⟩

private lemma evalEBilin_apply (g : EMetric I F V) (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    evalEBilin g u v x = g x (u x) (v x) := by
  rw [evalEBilin]; rfl

/-- Convert `g : EMetric I F V` into an `EBilinearForm I F V`. -/
def toEBilinearForm (g : EMetric I F V) : EBilinearForm I F V where
  toFun :=
    LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
      (evalEBilin g)
      (fun u₁ u₂ v ↦ by
        ext x
        simp only [evalEBilin_apply, ContMDiffMap.coe_add, Pi.add_apply,
          ContMDiffSection.coe_add, map_add, _root_.add_apply])
      (fun f u v ↦ by
        ext x
        simp only [evalEBilin_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
          ContMDiffSection.smul_apply, map_smul, _root_.smul_apply])
      (fun u v₁ v₂ ↦ by
        ext x
        simp only [evalEBilin_apply, ContMDiffMap.coe_add, Pi.add_apply,
          ContMDiffSection.coe_add, map_add])
      (fun f u v ↦ by
        ext x
        simp only [evalEBilin_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
          ContMDiffSection.smul_apply, map_smul])
  symm' u v := by
    ext x
    simp only [LinearMap.mk₂_apply, evalEBilin_apply]
    exact g.apply_comm x (u x) (v x)

@[simp]
theorem toEBilinearForm_apply (g : EMetric I F V) (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    g.toEBilinearForm u v x = g x (u x) (v x) := by
  rw [toEBilinearForm]
  simp only [LinearMap.mk₂_apply, evalEBilin_apply]

/-- Embed TauCeti's canonical `ContMDiffNondegenerateMetric` on `TM` as an `EMetric`. -/
def ofNondegenerateMetric [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    EMetric I E (TangentSpace I : M → Type _) where
  toContMDiffSection := g.toContMDiffSection
  symm := g.symm
  nondegenerate := g.nondegenerate

section PointwiseSharp

variable [FiniteDimensional ℝ F]

/-- Pointwise flat isomorphism `V x ≃ₗ[ℝ] (V x →ₗ[ℝ] ℝ)`. -/
def flat (g : EMetric I F V) (x : M) : V x ≃ₗ[ℝ] Module.Dual ℝ (V x) :=
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  (g x).toBilinForm.toDual (g.nondegenerate x)

/-- Pointwise sharp isomorphism `(V x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V x`. -/
def sharpAt (g : EMetric I F V) (x : M) : Module.Dual ℝ (V x) ≃ₗ[ℝ] V x :=
  (g.flat x).symm

@[simp]
theorem apply_sharpAt_apply (g : EMetric I F V) (x : M) (ℓ : Module.Dual ℝ (V x)) (w : V x) :
    g x (g.sharpAt x ℓ) w = ℓ w := by
  have _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  change (g x).toBilinForm ((g.flat x).symm ℓ) w = ℓ w
  have hdual : (g x).toBilinForm ((g.flat x).symm ℓ) w = (g.flat x) ((g.flat x).symm ℓ) w := by
    rw [flat, LinearMap.BilinForm.toDual_def]
  rw [hdual, (g.flat x).apply_symm_apply ℓ]

@[simp]
theorem apply_apply_sharpAt (g : EMetric I F V) (x : M) (ℓ : Module.Dual ℝ (V x)) (w : V x) :
    g x w (g.sharpAt x ℓ) = ℓ w := by
  rw [g.apply_comm, g.apply_sharpAt_apply]

end PointwiseSharp

section Sharp

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]

/-- Global smooth sharp inverse `g⁻¹ : Ω¹(E) →ₗ[C^∞(M, ℝ)] Γ(E)` (`ec29`). -/
def sharp (g : EMetric I F V) :
    EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun α :=
    { toFun x := g.sharpAt x (pointwiseOneForm α x)
      contMDiff_toFun x₀ := by
        classical
        let t := trivializationAt F V x₀
        have hxt : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x₀
        have ht : t.baseSet ∈ 𝓝 x₀ := t.open_baseSet.mem_nhds hxt
        obtain ⟨ρ, hρt, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) ht).mem_iff.mp ht
        have h1 : interior {y : M | ρ y = 1} ∈ 𝓝 x₀ := interior_mem_nhds.mpr ρ.eventuallyEq_one
        have hU_mem : interior {y : M | ρ y = 1} ∩ t.baseSet ∈ 𝓝 x₀ := Filter.inter_mem h1 ht
        let b := Basis.ofVectorSpace ℝ F
        let ι := Basis.ofVectorSpaceIndex ℝ F
        let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
        let s : ι → Cₛ^∞⟮I; F, V⟯ := bumpFrame t b ρ hρt
        let G : M → Matrix ι ι ℝ := fun y ↦ Matrix.of fun i j ↦ g y (s i y) (s j y)
        let a : M → ι → ℝ := fun y i ↦ α (s i) y
        have hG_smooth (i j : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ G y i j) := by
          have heq : (fun y ↦ G y i j) = g.toEBilinearForm (s i) (s j) :=
            funext fun y ↦ (g.toEBilinearForm_apply (s i) (s j) y).symm
          rw [heq]
          exact (g.toEBilinearForm (s i) (s j)).contMDiff
        have hdet_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (G y).det) := by
          intro y
          have heq : (fun z ↦ (G z).det) =
              fun z ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G z (σ i) i := by
            ext z
            rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp [Units.smul_def, zsmul_eq_mul]
          rw [heq]
          have hterm (σ : Equiv.Perm ι) :
              ContMDiffAt I 𝓘(ℝ) ∞
                (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G z (σ i) i) y :=
            contMDiffAt_const.mul
              (contMDiffAt_finsetProd fun i _ ↦ (hG_smooth (σ i) i).contMDiffAt)
          have hfsum : ∀ t : Finset (Equiv.Perm ι),
              ContMDiffAt I 𝓘(ℝ) ∞
                (fun z ↦ ∑ σ ∈ t, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G z (σ i) i) y := by
            intro fs
            induction fs using Finset.induction_on with
            | empty => simp [contMDiffAt_const]
            | insert σ fs hσ ih =>
              simp only [Finset.sum_insert hσ]
              exact (hterm σ).add ih
          exact hfsum Finset.univ
        have hG_det_ne : (G x₀).det ≠ 0 := by
          have hρx₀ : ρ x₀ = 1 := ρ.eq_one
          let bx₀ := t.basisAt b hxt
          have hsx₀ (i : ι) : s i x₀ = bx₀ i := by
            rw [bumpFrame_apply_of_eq_one t b ρ hρt i hρx₀,
              t.localFrame_apply_of_mem_baseSet b hxt]
          have hmat : G x₀ = LinearMap.BilinForm.toMatrix bx₀ (g x₀).toBilinForm := by
            ext i j
            simp [G, LinearMap.BilinForm.toMatrix_apply, hsx₀]
          rw [hmat]
          exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bx₀).mp (g.nondegenerate x₀)
        have ha_smooth (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ a y i) := (α (s i)).contMDiff
        have hcramer_smooth (j : ι) :
            ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y).det⁻¹ * ((G y).cramer (a y) j)) x₀ := by
          have hdet_inv := hdet_smooth.contMDiffAt.inv₀ hG_det_ne
          have hcol (y : M) : (G y).cramer (a y) j = ((G y).updateCol j (a y)).det :=
            Matrix.cramer_apply (G y) (a y) j
          have hupd_smooth (i k : ι) :
              ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y).updateCol j (a y) i k) x₀ := by
            by_cases hk : k = j
            · subst hk
              simp only [Matrix.updateCol_self]
              exact (ha_smooth i).contMDiffAt
            · simp only [Matrix.updateCol_ne hk]
              exact (hG_smooth i k).contMDiffAt
          have hcdet : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y).cramer (a y) j) x₀ := by
            have heq : (fun y ↦ (G y).cramer (a y) j) =
                fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                  ∏ i, ((G y).updateCol j (a y)) (σ i) i := by
              ext y
              rw [hcol, Matrix.det_apply]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              simp [Units.smul_def, zsmul_eq_mul]
            rw [heq]
            have hterm (σ : Equiv.Perm ι) :
                ContMDiffAt I 𝓘(ℝ) ∞
                  (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    ∏ i, ((G y).updateCol j (a y)) (σ i) i) x₀ :=
              contMDiffAt_const.mul
                (contMDiffAt_finsetProd fun i _ ↦ hupd_smooth (σ i) i)
            have hfsum : ∀ t : Finset (Equiv.Perm ι),
                ContMDiffAt I 𝓘(ℝ) ∞
                  (fun y ↦ ∑ σ ∈ t, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    ∏ i, ((G y).updateCol j (a y)) (σ i) i) x₀ := by
              intro fs
              induction fs using Finset.induction_on with
              | empty => simp [contMDiffAt_const]
              | insert σ fs hσ ih =>
                simp only [Finset.sum_insert hσ]
                exact (hterm σ).add ih
            exact hfsum Finset.univ
          exact hdet_inv.mul hcdet
        let coeff (j : ι) (y : M) : ℝ := (G y).det⁻¹ * ((G y).cramer (a y) j)
        have hloc_smooth : CMDiffAt ∞ (T% (fun y ↦ ∑ j : ι, coeff j y • s j y)) x₀ :=
          ContMDiffAt.sum_section fun j _ ↦
            (hcramer_smooth j).smul_section (s j).contMDiff.contMDiffAt
        refine hloc_smooth.congr_of_eventuallyEq ?_
        filter_upwards [hU_mem, hdet_smooth.contMDiffAt.continuousAt.eventually_ne hG_det_ne] with
          y hy hdet_ne
        have hy_eq_one : ρ y = 1 := interior_subset hy.1
        let byy := t.basisAt b hy.2
        have hsy (i : ι) : s i y = byy i := by
          rw [bumpFrame_apply_of_eq_one t b ρ hρt i hy_eq_one,
            t.localFrame_apply_of_mem_baseSet b hy.2]
        have hsol : ∀ i : ι, g y (∑ j : ι, coeff j y • s j y) (s i y) =
            g y (g.sharpAt y (pointwiseOneForm α y)) (s i y) := fun i ↦ by
          have hlhs : g y (∑ j : ι, coeff j y • s j y) (s i y) =
              Matrix.mulVec (G y) (fun j ↦ coeff j y) i := by
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, G, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [g.apply_comm y (s i y) (s j y)]
            exact mul_comm _ _
          have hvec : (fun j ↦ coeff j y) = (G y).det⁻¹ • (G y).cramer (a y) := rfl
          rw [hlhs, hvec, Matrix.mulVec_smul, Matrix.mulVec_cramer]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul, apply_sharpAt_apply,
            pointwiseOneForm_apply]
        have hsi (i : ι) :
            (g y (∑ j : ι, coeff j y • s j y -
              g.sharpAt y (pointwiseOneForm α y))) (s i y) = 0 := by
          rw [map_sub, _root_.sub_apply, hsol i, sub_self]
        have hspan :
            g y (∑ j : ι, coeff j y • s j y - g.sharpAt y (pointwiseOneForm α y)) = 0 := by
          ext w
          have hw : w = ∑ i, (byy.repr w i) • s i y := by
            calc
              w = ∑ i, (byy.repr w i) • byy i := (byy.sum_repr w).symm
              _ = ∑ i, (byy.repr w i) • s i y := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hsy i]
          rw [_root_.zero_apply, hw, map_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_smul, hsi i, smul_zero]
        have hdiff_zero :
            ∑ j : ι, coeff j y • s j y - g.sharpAt y (pointwiseOneForm α y) = 0 :=
          (g.nondegenerate y).1 _ fun w ↦ by
            have hw := congrArg (fun φ : V y →L[ℝ] ℝ ↦ φ w) hspan
            simpa only [ContinuousLinearMap.toBilinForm_apply, _root_.zero_apply] using hw
        exact congrArg (TotalSpace.mk' F y) (sub_eq_zero.mp hdiff_zero).symm }
  map_add' α₁ α₂ := by
    ext x
    change g.sharpAt x (pointwiseOneForm (α₁ + α₂) x) =
      g.sharpAt x (pointwiseOneForm α₁ x) + g.sharpAt x (pointwiseOneForm α₂ x)
    have hp : pointwiseOneForm (α₁ + α₂) x = pointwiseOneForm α₁ x + pointwiseOneForm α₂ x := by
      ext v₀
      obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
      have hssx : ss x = v₀ := hsx
      rw [← hssx]
      simp only [LinearMap.add_apply, pointwiseOneForm_apply]
      rfl
    rw [hp, map_add]
  map_smul' f α := by
    ext x
    rw [RingHom.id_apply, ContMDiffSection.smul_apply]
    change g.sharpAt x (pointwiseOneForm (f • α) x) =
      f x • g.sharpAt x (pointwiseOneForm α x)
    have hp : pointwiseOneForm (f • α) x = f x • pointwiseOneForm α x := by
      ext v₀
      obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v₀
      let ss : Cₛ^∞⟮I; F, V⟯ := ⟨s, hs⟩
      have hssx : ss x = v₀ := hsx
      rw [← hssx]
      simp only [LinearMap.smul_apply, pointwiseOneForm_apply, smul_eq_mul]
      change (f • α) ss x = f x * α ss x
      simp [smul_eq_mul]
    rw [hp, map_smul]

@[simp]
theorem sharp_apply (g : EMetric I F V) (α : EOneForm I F V) (x : M) :
    g.sharp α x = g.sharpAt x (pointwiseOneForm α x) := by
  rw [sharp]
  rfl

@[simp]
theorem toEBilinearForm_sharp_left (g : EMetric I F V) (α : EOneForm I F V)
    (v : Cₛ^∞⟮I; F, V⟯) : g.toEBilinearForm (g.sharp α) v = α v := by
  ext x
  rw [toEBilinearForm_apply, sharp_apply, g.apply_sharpAt_apply, pointwiseOneForm_apply]

@[simp]
theorem toEBilinearForm_sharp_right (g : EMetric I F V) (α : EOneForm I F V)
    (v : Cₛ^∞⟮I; F, V⟯) : g.toEBilinearForm v (g.sharp α) = α v := by
  rw [g.toEBilinearForm.symm, g.toEBilinearForm_sharp_left]

theorem sharp_injective (g : EMetric I F V) : Function.Injective (g.sharp) := fun α₁ α₂ h ↦ by
  ext u x
  calc
    α₁ u x = g.toEBilinearForm (g.sharp α₁) u x :=
      (congrArg (· x) (g.toEBilinearForm_sharp_left α₁ u)).symm
    _ = g.toEBilinearForm (g.sharp α₂) u x := by rw [h]
    _ = α₂ u x := congrArg (· x) (g.toEBilinearForm_sharp_left α₂ u)

omit [FiniteDimensional ℝ F] in
theorem section_eq_of_forall_toEBilinearForm_eq (g : EMetric I F V) {u₁ u₂ : Cₛ^∞⟮I; F, V⟯}
    (h : ∀ w : Cₛ^∞⟮I; F, V⟯, g.toEBilinearForm u₁ w = g.toEBilinearForm u₂ w) : u₁ = u₂ := by
  ext x
  apply sub_eq_zero.mp
  refine (g.nondegenerate x).1 _ fun w₀ ↦ ?_
  obtain ⟨w, hw, hwx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w₀
  let ws : Cₛ^∞⟮I; F, V⟯ := ⟨w, hw⟩
  have hwx' := congrArg (· x) (h ws)
  have hwsx : ws x = w₀ := hwx
  rw [toEBilinearForm_apply, toEBilinearForm_apply, hwsx] at hwx'
  change g x (u₁ x - u₂ x) w₀ = 0
  rw [map_sub, _root_.sub_apply, hwx', sub_self]

/-- Locality operator `^g L(Ω, u, v) := g(u, v) • g⁻¹(Ω)` associated with an `E`-metric `g`
(`pc4`). -/
def metricSharpLocality (g : EMetric I F V) :
    EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun α := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun w z ↦ g.toEBilinearForm w z • g.sharp α)
    (fun _ _ _ ↦ by simp only [EBilinearForm.map_add_left, add_smul])
    (fun _ _ _ ↦ by simp only [EBilinearForm.map_smul_left, mul_smul])
    (fun _ _ _ ↦ by simp only [EBilinearForm.map_add_right, add_smul])
    (fun _ _ _ ↦ by simp only [EBilinearForm.map_smul_right, mul_smul])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, smul_add]
  map_smul' f α := LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm (g.toEBilinearForm w z) f (g.sharp α)

@[simp]
theorem metricSharpLocality_apply (g : EMetric I F V) (α : EOneForm I F V)
    (w z : Cₛ^∞⟮I; F, V⟯) :
    g.metricSharpLocality α w z = g.toEBilinearForm w z • g.sharp α := by
  rw [metricSharpLocality]; rfl

/-- The `E`-`1`-form `w ↦ g(∇_w u, v)` paired with `g.sharp` in `traceContractL_metricSharp`. -/
def connPairingOneForm {A : AnchoredBundle I F V} (g : EMetric I F V)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) : EOneForm I F V where
  toFun w := g.toEBilinearForm (conn w u) v
  map_add' _ _ := by
    simp only [AnchoredBundle.EConn.map_add_left, EBilinearForm.map_add_left]
  map_smul' f w := by
    change g.toEBilinearForm (conn (f • w) u) v = f • g.toEBilinearForm (conn w u) v
    rw [AnchoredBundle.EConn.map_smul_left, EBilinearForm.map_smul_left]
    rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
@[simp]
theorem connPairingOneForm_apply {A : AnchoredBundle I F V} (g : EMetric I F V)
    (conn : A.LinearEConn) (u v w : Cₛ^∞⟮I; F, V⟯) :
    g.connPairingOneForm conn u v w = g.toEBilinearForm (conn w u) v := by
  rw [connPairingOneForm]; rfl

/-- Helper contraction formula for `L(Ω, u, v) = g(u, v) • g⁻¹(Ω)` (`pc4`). -/
theorem traceContractL_metricSharp {A : AnchoredBundle I F V} (g : EMetric I F V)
    (conn : A.LinearEConn) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL g.metricSharpLocality conn u v = g.sharp (g.connPairingOneForm conn u v) := by
  apply g.section_eq_of_forall_toEBilinearForm_eq
  intro w
  ext x
  obtain ⟨n, U, _, hxU, X, α, hdual, -⟩ :=
    exists_local_dual_frame (I := I) (F := F) (V := V) x
  have htr : traceContractL g.metricSharpLocality conn u v x =
      ∑ i, g.toEBilinearForm (conn (X i) u) v x • g.sharp (α i) x := by
    rw [traceContractL_eq_sum_at _ conn u v α X (fun s ↦ hdual x hxU s)]
    simp only [metricSharpLocality_apply, ContMDiffSection.smul_apply]
  rw [toEBilinearForm_apply, toEBilinearForm_apply, htr, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hterm (i : Fin n) :
      g x (g.sharp (α i) x) (w x) = α i w x := by
    rw [← g.toEBilinearForm_apply, g.toEBilinearForm_sharp_left]
  rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hterm i])]
  have hwx : w x = (∑ i, (ContMDiffMap.const (α i w x) : C^∞⟮I, M; ℝ⟯) • X i) x := by
    rw [contMDiffSection_sum_apply, hdual x hxU w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContMDiffSection.smul_apply]
    rfl
  have hcon : conn w u x = ∑ i, α i w x • conn (X i) u x := by
    let cu : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
      { toFun z := conn z u
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    have h1 := sectionLinear_eq_of_section_eq cu hwx
    change (cu w) x = ∑ i, α i w x • conn (X i) u x
    rw [h1]
    simp only [cu, map_sum, contMDiffSection_sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.map_smul, ContMDiffSection.smul_apply]
    rfl
  have hright :
      g.toEBilinearForm (g.sharp (g.connPairingOneForm conn u v)) w x =
        g.toEBilinearForm (conn w u) v x := by
    simpa only [connPairingOneForm_apply] using
      congrArg (· x) (g.toEBilinearForm_sharp_left (g.connPairingOneForm conn u v) w)
  rw [← toEBilinearForm_apply, hright, toEBilinearForm_apply, hcon, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← g.toEBilinearForm_apply]
  exact mul_comm _ _

end Sharp

end EMetric

end Metrics

end Papers.arxiv_2108_10199
