module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Canonical Scattering Probability Space

This module defines the canonical product probability space carrying the independent standard
proper complex Gaussian small-scale scattering components $\tilde{\mathbf{G}}$ and
$\tilde{\mathbf{h}}_1, \dots, \tilde{\mathbf{h}}_K$ from Section II of Dai, Wang, Pan, Zhi,
Ren, and Wang (`arXiv:2103.08871v2`).

## Main declarations

* `Papers.arxiv_2103_08871.CanonicalScatteringSpace`,
  `Papers.arxiv_2103_08871.canonicalScatteringMeasure` — canonical product probability space.
* `Papers.arxiv_2103_08871.canonicalGtilde`, `Papers.arxiv_2103_08871.canonicalHtilde`,
  `Papers.arxiv_2103_08871.canonicalHtildeMatrix` — coordinate projections, measurability,
  marginal laws, and mutual independence lemmas.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

/-! ### Canonical Scattering Probability Space -/

/-- The canonical product sample space carrying the BS-to-RIS small-scale scattering matrix
entries and the `K` RIS-to-user small-scale scattering vectors. -/
abbrev CanonicalScatteringSpace (M N K : ℕ) : Type :=
  (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ)

/-- The canonical product probability measure under which the BS-to-RIS scattering entries and
the `K` RIS-to-user scattering vectors are mutually independent standard proper complex
Gaussian vectors. -/
@[expose]
def canonicalScatteringMeasure (M N K : ℕ) : Measure (CanonicalScatteringSpace M N K) :=
  (TauCeti.Probability.properComplexGaussianMeasure 0
      (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)).prod
    (Measure.pi fun _ : Fin K ↦
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))

instance isProbabilityMeasure_canonicalScatteringMeasure (M N K : ℕ) :
    IsProbabilityMeasure (canonicalScatteringMeasure M N K) := by
  rw [canonicalScatteringMeasure]
  infer_instance

/-- The flattened BS-to-RIS small-scale scattering vector on `CanonicalScatteringSpace`. -/
@[expose]
def canonicalGtildeVec {M N K : ℕ} (ω : CanonicalScatteringSpace M N K) :
    Fin N × Fin M → ℂ :=
  ω.1

/-- The BS-to-RIS small-scale scattering matrix `G̃ ∈ ℂ^{N × M}` on
`CanonicalScatteringSpace`. -/
@[expose]
def canonicalGtilde {M N K : ℕ} (ω : CanonicalScatteringSpace M N K) :
    Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦ ω.1 (n, m)

/-- The family of RIS-to-user small-scale scattering vectors `h̃_k ∈ ℂ^N` on
`CanonicalScatteringSpace`. -/
@[expose]
def canonicalHtilde {M N K : ℕ} (ω : CanonicalScatteringSpace M N K) :
    Fin K → Fin N → ℂ :=
  ω.2

/-- The RIS-to-users small-scale scattering matrix `H̃ ∈ ℂ^{N × K}` on
`CanonicalScatteringSpace`. -/
@[expose]
def canonicalHtildeMatrix {M N K : ℕ} (ω : CanonicalScatteringSpace M N K) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ ω.2 k n

@[fun_prop]
theorem measurable_canonicalGtildeVec (M N K : ℕ) :
    Measurable (canonicalGtildeVec (M := M) (N := N) (K := K)) :=
  measurable_fst

@[fun_prop]
theorem measurable_canonicalGtilde (M N K : ℕ) :
    Measurable (canonicalGtilde (M := M) (N := N) (K := K)) :=
  Measurable.of_eval_matrix _ fun n m ↦ (measurable_pi_apply (n, m)).comp measurable_fst

@[fun_prop]
theorem measurable_canonicalHtilde (M N K : ℕ) :
    Measurable (canonicalHtilde (M := M) (N := N) (K := K)) :=
  measurable_snd

@[fun_prop]
theorem measurable_canonicalHtildeMatrix (M N K : ℕ) :
    Measurable (canonicalHtildeMatrix (M := M) (N := N) (K := K)) :=
  Measurable.of_eval_matrix _ fun n k ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply k).comp measurable_snd)

/-- The flattened BS-to-RIS scattering vector has the standard proper complex Gaussian law. -/
theorem hasLaw_canonicalGtildeVec (M N K : ℕ) :
    HasLaw (canonicalGtildeVec (M := M) (N := N) (K := K))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))
      (canonicalScatteringMeasure M N K) := by
  refine ⟨(measurable_canonicalGtildeVec M N K).aemeasurable, ?_⟩
  change Measure.map Prod.fst (canonicalScatteringMeasure M N K) = _
  rw [canonicalScatteringMeasure, ← Measure.fst, Measure.fst_prod]

/-- The BS-to-RIS scattering matrix `G̃` has the matricized standard proper complex Gaussian
law. -/
theorem hasLaw_canonicalGtilde (M N K : ℕ) :
    HasLaw (canonicalGtilde (M := M) (N := N) (K := K))
      ((TauCeti.Probability.properComplexGaussianMeasure 0
          (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)).map
        (fun v ↦ Matrix.of fun n m ↦ v (n, m)))
      (canonicalScatteringMeasure M N K) := by
  have hm : Measurable (fun v : Fin N × Fin M → ℂ ↦ Matrix.of fun n m ↦ v (n, m)) :=
    Measurable.of_eval_matrix _ fun n m ↦ measurable_pi_apply (n, m)
  exact (HasLaw.mk hm.aemeasurable rfl).comp (hasLaw_canonicalGtildeVec M N K)

/-- Each user's RIS-to-user scattering vector `h̃_k` has the standard proper complex Gaussian
law on `Fin N → ℂ`. -/
theorem hasLaw_canonicalHtilde_apply (M N K : ℕ) (k : Fin K) :
    HasLaw (fun ω : CanonicalScatteringSpace M N K ↦ canonicalHtilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
      (canonicalScatteringMeasure M N K) := by
  have h1 : HasLaw (canonicalHtilde (M := M) (N := N) (K := K))
      (Measure.pi fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
      (canonicalScatteringMeasure M N K) := by
    refine ⟨(measurable_canonicalHtilde M N K).aemeasurable, ?_⟩
    change Measure.map Prod.snd (canonicalScatteringMeasure M N K) = _
    rw [canonicalScatteringMeasure, ← Measure.snd, Measure.snd_prod]
  have h2 : HasLaw (fun f : Fin K → Fin N → ℂ ↦ f k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
      (Measure.pi fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0
          (1 : Matrix (Fin N) (Fin N) ℂ)) k).map_eq⟩
  exact h2.comp h1

/-- The flattened BS-to-RIS scattering vector and the family of RIS-to-user scattering vectors
are independent. -/
theorem indepFun_canonicalGtildeVec_canonicalHtilde (M N K : ℕ) :
    IndepFun (canonicalGtildeVec (M := M) (N := N) (K := K))
      (canonicalHtilde (M := M) (N := N) (K := K))
      (canonicalScatteringMeasure M N K) := by
  rw [canonicalScatteringMeasure]
  exact indepFun_prod measurable_id measurable_id

/-- The BS-to-RIS scattering matrix `G̃` and the family of RIS-to-user scattering vectors `h̃`
are independent. -/
theorem indepFun_canonicalGtilde_canonicalHtilde (M N K : ℕ) :
    IndepFun (canonicalGtilde (M := M) (N := N) (K := K))
      (canonicalHtilde (M := M) (N := N) (K := K))
      (canonicalScatteringMeasure M N K) := by
  have hm : Measurable (fun v : Fin N × Fin M → ℂ ↦ Matrix.of fun n m ↦ v (n, m)) :=
    Measurable.of_eval_matrix _ fun n m ↦ measurable_pi_apply (n, m)
  exact (indepFun_canonicalGtildeVec_canonicalHtilde M N K).comp hm measurable_id

/-- The BS-to-RIS scattering matrix `G̃` and the RIS-to-users scattering matrix `H̃` are
independent. -/
theorem indepFun_canonicalGtilde_canonicalHtildeMatrix (M N K : ℕ) :
    IndepFun (canonicalGtilde (M := M) (N := N) (K := K))
      (canonicalHtildeMatrix (M := M) (N := N) (K := K))
      (canonicalScatteringMeasure M N K) := by
  have hm : Measurable (fun f : Fin K → Fin N → ℂ ↦ Matrix.of fun n k ↦ f k n) :=
    Measurable.of_eval_matrix _ fun n k ↦ (measurable_pi_apply n).comp (measurable_pi_apply k)
  exact (indepFun_canonicalGtilde_canonicalHtilde M N K).comp measurable_id hm

/-- The `K` RIS-to-user scattering vectors `h̃_1, ..., h̃_K` are mutually independent. -/
theorem iIndepFun_canonicalHtilde (M N K : ℕ) :
    iIndepFun (fun k (ω : CanonicalScatteringSpace M N K) ↦ canonicalHtilde ω k)
      (canonicalScatteringMeasure M N K) := by
  have hpi : iIndepFun (fun (k : Fin K) (f : Fin K → Fin N → ℂ) ↦ f k)
      (Measure.pi fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmap : (canonicalScatteringMeasure M N K).map Prod.snd =
      Measure.pi fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [canonicalScatteringMeasure, ← Measure.snd, Measure.snd_prod]
  rw [← hmap, iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h := hpi S hsets
  have hs : MeasurableSet (⋂ i ∈ S, (fun f : Fin K → Fin N → ℂ ↦ f i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦
      (hsets i hi).preimage (measurable_pi_apply i)
  rw [Measure.map_apply measurable_snd hs] at h
  have hprod :
      (∏ i ∈ S, (Measure.map Prod.snd (canonicalScatteringMeasure M N K))
        ((fun f : Fin K → Fin N → ℂ ↦ f i) ⁻¹' sets i)) =
      ∏ i ∈ S, (canonicalScatteringMeasure M N K)
        ((fun ω : CanonicalScatteringSpace M N K ↦ canonicalHtilde ω i) ⁻¹' sets i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.map_apply measurable_snd ((hsets i hi).preimage (measurable_pi_apply i))]
    rfl
  rw [hprod, Set.preimage_iInter₂] at h
  exact h

/-- Mutual independence of coordinates of a standard proper complex Gaussian vector. -/
private theorem iIndepFun_of_hasLaw_stdProperComplex {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) :
    iIndepFun (fun i ω ↦ Z ω i) P := by
  have hreal := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hgauss : HasGaussianLaw (fun ω ↦ TauCeti.complexToRealEuclidean ι (Z ω)) P :=
    hreal.hasGaussianLaw
  let X : ι → Bool → Ω → ℝ := fun i b ω ↦ if b then (Z ω i).im else (Z ω i).re
  let idx : ι → Bool → ι ⊕ ι := fun i b ↦ if b then Sum.inr i else Sum.inl i
  let φ : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι → Bool → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦ EuclideanSpace.proj (idx i b)
  have hXeq : (fun ω i b ↦ X i b ω) = φ ∘ fun ω ↦ TauCeti.complexToRealEuclidean ι (Z ω) := by
    ext ω i b
    cases b <;> simp [X, φ, idx, TauCeti.complexToRealEuclidean_apply]
  have hXgauss : HasGaussianLaw (fun ω i b ↦ X i b ω) P := by
    rw [hXeq]
    exact hgauss.map φ
  have hcov : ∀ i j, i ≠ j → ∀ b₁ b₂, cov[X i b₁, X j b₂; P] = 0 := by
    intro i j hij b₁ b₂
    have hXi : X i b₁ = fun ω ↦ (TauCeti.complexToRealEuclidean ι (Z ω)).ofLp (idx i b₁) := by
      ext ω
      cases b₁ <;> simp [X, idx, TauCeti.complexToRealEuclidean_apply]
    have hXj : X j b₂ = fun ω ↦ (TauCeti.complexToRealEuclidean ι (Z ω)).ofLp (idx j b₂) := by
      ext ω
      cases b₂ <;> simp [X, idx, TauCeti.complexToRealEuclidean_apply]
    rw [hXi, hXj,
      hreal.covariance_fun_comp
        (f := fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x.ofLp (idx i b₁))
        (g := fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x.ofLp (idx j b₂))
        (EuclideanSpace.proj (idx i b₁)).continuous.measurable.aemeasurable
        (EuclideanSpace.proj (idx j b₂)).continuous.measurable.aemeasurable,
      covariance_eval_multivariateGaussian
        ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
          Matrix.PosSemidef.one)]
    cases b₁ <;> cases b₂ <;> simp [idx, hij]
  have hind := hXgauss.iIndepFun_of_covariance_eval hcov
  let recon : (Bool → ℝ) → ℂ := fun f ↦ (f false : ℂ) + (f true : ℂ) * Complex.I
  have hrecon : Measurable recon := by fun_prop
  have hZeq : (fun i ω ↦ Z ω i) = fun i ω ↦ recon (fun b ↦ X i b ω) := by
    ext i ω
    simp [recon, X, Complex.re_add_im]
  rw [hZeq]
  exact hind.comp (fun _ ↦ recon) (fun _ ↦ hrecon)

/-- Each entry of the BS-to-RIS scattering matrix `G̃` has the standard scalar proper complex
Gaussian law. -/
theorem hasLaw_canonicalGtilde_entry (M N K : ℕ) (n : Fin N) (m : Fin M) :
    HasLaw (fun (ω : CanonicalScatteringSpace M N K) (_ : Unit) ↦ canonicalGtilde ω n m)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ))
      (canonicalScatteringMeasure M N K) := by
  have h := (hasLaw_canonicalGtildeVec M N K).comp_properComplexGaussianMeasure
    Matrix.PosSemidef.one (fun _ : Unit ↦ (n, m))
  have hsub : (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ).submatrix
      (fun _ : Unit ↦ (n, m)) (fun _ : Unit ↦ (n, m)) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp
  have hzero : ((0 : Fin N × Fin M → ℂ) ∘ fun _ : Unit ↦ (n, m)) = 0 := rfl
  rw [hsub, hzero] at h
  exact h

/-- Each entry of each RIS-to-user scattering vector `h̃_k` has the standard scalar proper
complex Gaussian law. -/
theorem hasLaw_canonicalHtilde_entry (M N K : ℕ) (k : Fin K) (n : Fin N) :
    HasLaw (fun (ω : CanonicalScatteringSpace M N K) (_ : Unit) ↦ canonicalHtilde ω k n)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix Unit Unit ℂ))
      (canonicalScatteringMeasure M N K) := by
  have h := (hasLaw_canonicalHtilde_apply M N K k).comp_properComplexGaussianMeasure
    Matrix.PosSemidef.one (fun _ : Unit ↦ n)
  have hsub : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix
      (fun _ : Unit ↦ n) (fun _ : Unit ↦ n) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp
  have hzero : ((0 : Fin N → ℂ) ∘ fun _ : Unit ↦ n) = 0 := rfl
  rw [hsub, hzero] at h
  exact h

/-- All entries of the BS-to-RIS scattering matrix `G̃` are mutually independent. -/
theorem iIndepFun_canonicalGtilde_entry (M N K : ℕ) :
    iIndepFun (fun (p : Fin N × Fin M) (ω : CanonicalScatteringSpace M N K) ↦
        canonicalGtilde ω p.1 p.2)
      (canonicalScatteringMeasure M N K) :=
  iIndepFun_of_hasLaw_stdProperComplex (hasLaw_canonicalGtildeVec M N K)

/-- For each user `k`, all entries of the RIS-to-user scattering vector `h̃_k` are mutually
independent. -/
theorem iIndepFun_canonicalHtilde_entry (M N K : ℕ) (k : Fin K) :
    iIndepFun (fun (n : Fin N) (ω : CanonicalScatteringSpace M N K) ↦ canonicalHtilde ω k n)
      (canonicalScatteringMeasure M N K) :=
  iIndepFun_of_hasLaw_stdProperComplex (hasLaw_canonicalHtilde_apply M N K k)

end Papers.arxiv_2103_08871
