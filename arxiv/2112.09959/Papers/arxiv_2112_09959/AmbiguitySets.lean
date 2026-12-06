module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Structural Ambiguity Sets, Gelbrich Distance, and Moment Uncertainty Balls

Foundational definitions and algebraic properties from Sections 1–2, Section 3.1, Section 4.4,
and Appendix A of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk
Measurement"* (`arXiv:2112.09959v3`):

1. **Second-moment distributions and structural ambiguity sets** (`def:structural`,
   `definition:symmetric3`, `definition:linear-unimodal`, `definition:log-concave`,
   `definition:elliptical`, `def:element`):
   `M2`, `IsStructuralAmbiguitySet`, `IsSymmetricDist`, `IsLinearUnimodal`, `IsLogConcaveDist`,
   `IsEllipticalDist`, `IsEllipticalDistWith`, single-step `generatedPreStructuralSet`, and
   iterated closure `generatedStructuralSet`.
2. **Gelbrich distance and ambiguity balls** (`def:Gelbrich`, `def:gelbrich-hull`,
   `definition:wasserstein`):
   `gelbrichDistSq`, `gelbrichDist`, `meanCovBall`, `secondMomentBall`,
   `gelbrichAmbiguitySet`, `structuredChebyshevSet`, `wassersteinDist2`,
   `wassersteinAmbiguitySet`.
3. **Mahalanobis–Gelbrich extensions** (`sec:extension`):
   `mahalanobisNorm`, `mahalanobisWassersteinDist2`, `mahalanobisGelbrichDistSq`,
   `mahalanobisGelbrichDist`, `mahalanobisGelbrichAmbiguitySet`.
4. **SDP representation of the squared Gelbrich distance** (`lemma:Gelbrich-SDP`):
   `gelbrichDistSq_eq_sInf_sdp` and attainment `exists_posSemidef_fromBlocks_gelbrichDistSq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Second-Moment Space and Structural Ambiguity Sets -/

section StructuralSets

variable (n : ℕ)

/-- The set `M2 n` of Borel probability measures on `EuclideanSpace ℝ (Fin n)` with finite
second moments (`MemLp id 2 Q`). -/
@[expose]
def M2 : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | IsProbabilityMeasure Q ∧ MemLp id 2 Q}

/-- Definitional expansion of `M2`. -/
lemma M2_def :
    M2 n = {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsProbabilityMeasure Q ∧ MemLp id 2 Q} :=
  rfl

/-- Membership characterization for `M2`. -/
@[grind =]
lemma mem_M2_iff {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ M2 n ↔ IsProbabilityMeasure Q ∧ MemLp id 2 Q :=
  Iff.rfl

variable {n}

lemma isProbabilityMeasure_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    IsProbabilityMeasure Q :=
  hQ.1

lemma memLp_id_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    MemLp id 2 Q :=
  hQ.2

lemma integrable_id_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    Integrable id Q := by
  have _ := hQ.1
  exact hQ.2.integrable one_le_two

lemma posSemidef_covMatrix_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    (TauCeti.covMatrix Q).PosSemidef := by
  have _ := hQ.1
  exact TauCeti.posSemidef_covMatrix Q hQ.2

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]; simp⟩

/-- Every continuous affine map `x ↦ A x + b` preserves `M2`. -/
theorem affine_map_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ M2 n := by
  have _ := hQ.1
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b) Q :=
    (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b).aemeasurable
  refine ⟨isProb_map hmeas, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas]
  have hL : MemLp (fun x ↦ A.toEuclideanLin x) 2 Q :=
    A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hQ.2
  exact hL.add (memLp_const b)

/-- **Definition 1 (`def:structural`)**: A structural ambiguity set `S` is a subset of `M2 n`
closed under positive semidefinite affine pushforwards `x ↦ A x + b` (`A ∈ S_+^n`, `b ∈ ℝ^n`). -/
@[expose]
def IsStructuralAmbiguitySet (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  S ⊆ M2 n ∧ ∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
    A.PosSemidef → Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S

/-- Definitional expansion of `IsStructuralAmbiguitySet`. -/
lemma isStructuralAmbiguitySet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsStructuralAmbiguitySet S =
      (S ⊆ M2 n ∧ ∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A.PosSemidef → Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S) :=
  rfl

/-- Characterization of `IsStructuralAmbiguitySet`. -/
@[grind =]
lemma isStructuralAmbiguitySet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} :
    IsStructuralAmbiguitySet S ↔
      S ⊆ M2 n ∧ ∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A.PosSemidef → Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S :=
  Iff.rfl

lemma IsStructuralAmbiguitySet.subset_M2 {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStructuralAmbiguitySet S) : S ⊆ M2 n :=
  hS.1

lemma IsStructuralAmbiguitySet.mem_M2 {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStructuralAmbiguitySet S) {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ S) :
    Q ∈ M2 n :=
  hS.1 hQ

lemma IsStructuralAmbiguitySet.map_affine_of_posSemidef
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ S)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) :
    Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S :=
  hS.2 Q hQ A b hA

/-- The full space `M2 n` is a structural ambiguity set. -/
theorem isStructuralAmbiguitySet_M2 (n : ℕ) : IsStructuralAmbiguitySet (M2 n) :=
  ⟨Subset.rfl, fun _ hQ A b _ ↦ affine_map_mem_M2 hQ A b⟩

/-- **Definition 2 (`definition:symmetric3`)**: A distribution `Q ∈ M2 n` is symmetric if there
exists `μ ∈ ℝ^n` such that `x - μ` and `μ - x` have identical law under `Q` (equivalently
`Q[x ≤ μ - τ] = Q[x ≥ μ + τ]` for all `τ ∈ ℝ^n`). -/
@[expose]
def IsSymmetricDist (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n),
    Q.map (fun x ↦ x - μ) = Q.map (fun x ↦ μ - x)

/-- Definitional expansion of `IsSymmetricDist`. -/
lemma isSymmetricDist_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSymmetricDist Q =
      (Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n),
        Q.map (fun x ↦ x - μ) = Q.map (fun x ↦ μ - x)) :=
  rfl

/-- Characterization of `IsSymmetricDist`. -/
@[grind =]
lemma isSymmetricDist_iff {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSymmetricDist Q ↔
      Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n),
        Q.map (fun x ↦ x - μ) = Q.map (fun x ↦ μ - x) :=
  Iff.rfl

/-- The set of symmetric distributions in `M2 n` forms a structural ambiguity set. -/
theorem isStructuralAmbiguitySet_symmetricDist (n : ℕ) :
    IsStructuralAmbiguitySet {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q} := by
  refine ⟨fun _ h ↦ h.1, fun Q ⟨hQ, μ, hsym⟩ A b _ ↦
    ⟨affine_map_mem_M2 hQ A b, A.toEuclideanLin μ + b, ?_⟩⟩
  have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ y - (A.toEuclideanLin μ + b)) ∘
      (fun x ↦ A.toEuclideanLin x + b) = A.toEuclideanLin ∘ (fun x ↦ x - μ) := by
    ext x i; simp only [Function.comp_apply, PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
  have h2 : (fun y : EuclideanSpace ℝ (Fin n) ↦ (A.toEuclideanLin μ + b) - y) ∘
      (fun x ↦ A.toEuclideanLin x + b) = A.toEuclideanLin ∘ (fun x ↦ μ - x) := by
    ext x i; simp only [Function.comp_apply, PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    h1, h2, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hsym]

/-- **Definition 3 (`definition:linear-unimodal`)**: A distribution `Q ∈ M2 n` is linear unimodal
if there exists `μ ∈ ℝ^n` such that for every `w ∈ ℝ^n`, the CDF of `⟪w, ξ⟫` under `Q` is
convex on `(-∞, ⟪w, μ⟫]` and concave on `[⟪w, μ⟫, +∞)`. -/
@[expose]
def IsLinearUnimodal (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n), ∀ w : EuclideanSpace ℝ (Fin n),
    ConvexOn ℝ (Set.Iic ⟪w, μ⟫) (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t) ∧
      ConcaveOn ℝ (Set.Ici ⟪w, μ⟫) (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t)

/-- Definitional expansion of `IsLinearUnimodal`. -/
lemma isLinearUnimodal_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsLinearUnimodal Q =
      (Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n), ∀ w : EuclideanSpace ℝ (Fin n),
        ConvexOn ℝ (Set.Iic ⟪w, μ⟫)
            (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t) ∧
          ConcaveOn ℝ (Set.Ici ⟪w, μ⟫)
            (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t)) :=
  rfl

/-- Characterization of `IsLinearUnimodal`. -/
@[grind =]
lemma isLinearUnimodal_iff {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    IsLinearUnimodal Q ↔
      Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n), ∀ w : EuclideanSpace ℝ (Fin n),
        ConvexOn ℝ (Set.Iic ⟪w, μ⟫)
            (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t) ∧
          ConcaveOn ℝ (Set.Ici ⟪w, μ⟫)
            (fun t ↦ ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪w, x⟫)) t) :=
  Iff.rfl

private lemma cdf_map_add_const (ν : Measure ℝ) [IsProbabilityMeasure ν] (c t : ℝ) :
    ProbabilityTheory.cdf (ν.map (fun y ↦ y + c)) t = ProbabilityTheory.cdf ν (t - c) := by
  have _ : IsProbabilityMeasure (ν.map (fun y ↦ y + c)) :=
    isProb_map (by fun_prop : Continuous fun y : ℝ ↦ y + c).aemeasurable
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext y
  simp [le_sub_iff_add_le]

/-- The set of linear unimodal distributions in `M2 n` forms a structural ambiguity set. -/
theorem isStructuralAmbiguitySet_linearUnimodal (n : ℕ) :
    IsStructuralAmbiguitySet {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsLinearUnimodal Q} := by
  refine ⟨fun _ h ↦ h.1, fun Q ⟨hQ, μ, huni⟩ A b _ ↦ ⟨affine_map_mem_M2 hQ A b, ?_⟩⟩
  have _ := hQ.1
  refine ⟨A.toEuclideanLin μ + b, fun w ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin w
  let c : ℝ := ⟪w, b⟫
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n), ⟪w, A.toEuclideanLin x + b⟫ = ⟪v, x⟫ + c := by
    intro x
    rw [inner_add_right]
    congr 1
    dsimp only [v]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hmap_eq : (Q.map (fun x ↦ A.toEuclideanLin x + b)).map (fun y ↦ ⟪w, y⟫) =
      (Q.map (fun x ↦ ⟪v, x⟫)).map (fun y ↦ y + c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (.of_forall hinner)
  have _ : IsProbabilityMeasure (Q.map (fun x ↦ ⟪v, x⟫)) := isProb_map
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫).aemeasurable
  have hcdf : ∀ t : ℝ,
      ProbabilityTheory.cdf ((Q.map (fun x ↦ A.toEuclideanLin x + b)).map (fun y ↦ ⟪w, y⟫)) t =
        ProbabilityTheory.cdf (Q.map (fun x ↦ ⟪v, x⟫)) (t - c) := fun t ↦ by
    rw [hmap_eq, cdf_map_add_const]
  have hμv : ⟪w, A.toEuclideanLin μ + b⟫ = ⟪v, μ⟫ + c := hinner μ
  obtain ⟨hconv, hconc⟩ := huni v
  simp_rw [hcdf, hμv]
  refine ⟨⟨convex_Iic _, ?_⟩, ⟨convex_Ici _, ?_⟩⟩
  · intro x hx y hy a b' ha hb' hab
    have hxa : x - c ∈ Set.Iic ⟪v, μ⟫ := by simpa [sub_le_iff_le_add] using hx
    have hya : y - c ∈ Set.Iic ⟪v, μ⟫ := by simpa [sub_le_iff_le_add] using hy
    dsimp only
    simp only [smul_eq_mul]
    have heq : a * x + b' * y - c = a * (x - c) + b' * (y - c) := by
      calc a * x + b' * y - c = a * x + b' * y - (a + b') * c := by rw [hab, one_mul]
        _ = a * (x - c) + b' * (y - c) := by ring
    rw [heq]
    exact hconv.2 hxa hya ha hb' hab
  · intro x hx y hy a b' ha hb' hab
    have hxa : x - c ∈ Set.Ici ⟪v, μ⟫ := by simpa [le_sub_iff_add_le] using hx
    have hya : y - c ∈ Set.Ici ⟪v, μ⟫ := by simpa [le_sub_iff_add_le] using hy
    dsimp only
    simp only [smul_eq_mul]
    have heq : a * x + b' * y - c = a * (x - c) + b' * (y - c) := by
      calc a * x + b' * y - c = a * x + b' * y - (a + b') * c := by rw [hab, one_mul]
        _ = a * (x - c) + b' * (y - c) := by ring
    rw [heq]
    exact hconc.2 hxa hya ha hb' hab

/-- Equivalence between `IsSymmetricDist` (`x - μ =^d μ - x`) and the orthant CDF formulation
`Q{ξ | ∀ i, ξ i ≤ μ i - τ i} = Q{ξ | ∀ i, μ i + τ i ≤ ξ i}` of Definition 2
(`definition:symmetric3`). -/
theorem isSymmetricDist_iff_orthant (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSymmetricDist Q ↔
      Q ∈ M2 n ∧ ∃ μ : EuclideanSpace ℝ (Fin n), ∀ τ : EuclideanSpace ℝ (Fin n),
        Q {x | ∀ i, x i ≤ μ i - τ i} = Q {x | ∀ i, μ i + τ i ≤ x i} := by
  have hmeas_coord : ∀ i : Fin n, Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) := fun i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable
  refine and_congr_right fun hQM2 ↦ exists_congr fun μ ↦ ⟨fun hsym τ ↦ ?_, fun horth ↦ ?_⟩
  · have hmeasB : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ -τ i} := by
      have h1 : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ -τ i} =
          ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Set.Iic (-τ i) := by
        ext z; simp
      rw [h1]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (hmeas_coord i)
    have h1 := congrArg (fun ν ↦ ν {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ -τ i}) hsym
    rw [Measure.map_apply (by fun_prop) hmeasB, Measure.map_apply (by fun_prop) hmeasB] at h1
    refine (?_ : Q _ = _).trans (h1.trans ?_)
    · congr 1; ext x; simp only [mem_ofPred_eq, mem_preimage, PiLp.sub_apply]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · congr 1; ext x; simp only [mem_ofPred_eq, mem_preimage, PiLp.sub_apply]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have _ : IsProbabilityMeasure Q := hQM2.1
    have _ : IsProbabilityMeasure (Q.map (fun x ↦ x - μ)) :=
      isProb_map (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x - μ).aemeasurable
    have _ : IsProbabilityMeasure (Q.map (fun x ↦ μ - x)) :=
      isProb_map (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ μ - x).aemeasurable
    let C : Set (Set (EuclideanSpace ℝ (Fin n))) :=
      {s | ∃ a : Fin n → ℝ, s = {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ a i}}
    have hpi : IsPiSystem C := by
      rintro s₁ ⟨a₁, rfl⟩ s₂ ⟨a₂, rfl⟩ _
      refine ⟨fun i ↦ min (a₁ i) (a₂ i), ?_⟩
      ext z
      simp [le_min_iff, forall_and]
    have hgen : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) =
        MeasurableSpace.generateFrom C := by
      let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
        { toFun := fun x ↦ x.ofLp
          invFun := WithLp.toLp 2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := PiLp.continuous_ofLp 2 _
          continuous_invFun := PiLp.continuous_toLp 2 _ }
      apply le_antisymm
      · rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin n))]
        have hopen : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
            MeasurableSet[MeasurableSpace.generateFrom C]
              (e ⁻¹' Metric.ball x r) := by
          intro x r hr
          have hball : Metric.ball x r = ⋃ (q : Fin n → ℚ)
              (_ : ∀ i, x i - r < q i) (p : Fin n → ℚ)
              (_ : ∀ i, (q i : ℝ) < p i ∧ (p i : ℝ) < x i + r),
              ({y : Fin n → ℝ | ∀ i, y i ≤ p i} \
                ⋃ j : Fin n, {y : Fin n → ℝ | y j ≤ q j}) := by
            ext y
            simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq, abs_sub_lt_iff,
              mem_iUnion, mem_sdiff, mem_ofPred_eq, not_exists, not_le]
            constructor
            · intro hy
              choose q hq1 hq2 using fun i ↦
                exists_rat_btwn (show x i - r < y i by linarith [(hy i).2])
              choose p hp1 hp2 using fun i ↦
                exists_rat_btwn (show y i < x i + r by linarith [(hy i).1])
              refine ⟨q, hq1, p, fun i ↦ ⟨(hq2 i).trans (hp1 i), hp2 i⟩,
                fun i ↦ (hp1 i).le, fun j ↦ hq2 j⟩
            · rintro ⟨q, hq, p, hp, hle, hgt⟩ i
              exact ⟨by linarith [(hp i).2, hle i], by linarith [hq i, hgt i]⟩
          rw [hball, preimage_iUnion₂]
          refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
          rw [preimage_iUnion₂]
          refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ ?_
          rw [preimage_sdiff, preimage_iUnion]
          refine MeasurableSet.diff ?_ (MeasurableSet.iUnion fun j ↦ ?_)
          · exact MeasurableSpace.measurableSet_generateFrom ⟨fun i ↦ p i, rfl⟩
          · have hhalf : e ⁻¹' {y : Fin n → ℝ | y j ≤ q j} =
                ⋃ m : ℕ, {z : EuclideanSpace ℝ (Fin n) |
                  ∀ i, z i ≤ if i = j then (q j : ℝ) else m} := by
              ext z
              simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
              change z.ofLp j ≤ q j ↔ ∃ m : ℕ, ∀ i, z.ofLp i ≤ if i = j then (q j : ℝ) else m
              refine ⟨fun hzj ↦ ?_, fun ⟨m, hm⟩ ↦ by simpa using hm j⟩
              obtain ⟨m, hm⟩ := exists_nat_ge (∑ i : Fin n, |z.ofLp i|)
              refine ⟨m, fun i ↦ ?_⟩
              split_ifs with hij
              · subst hij; exact hzj
              · have h1 : z.ofLp i ≤ |z.ofLp i| := le_abs_self _
                have h2 : |z.ofLp i| ≤ ∑ k : Fin n, |z.ofLp k| :=
                  Finset.single_le_sum (f := fun k : Fin n ↦ |z.ofLp k|)
                    (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
                linarith
            rw [hhalf]
            exact MeasurableSet.iUnion fun m ↦
              MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
        have hbasis := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
          (s := {u : Set (EuclideanSpace ℝ (Fin n)) |
            ∃ (x : Fin n → ℝ) (r : ℝ), 0 < r ∧ u = e ⁻¹' Metric.ball x r})
          (by rintro _ ⟨x, r, _, rfl⟩; exact Metric.isOpen_ball.preimage e.continuous)
          (by
            intro z u hzu hu
            have heu : IsOpen (e.symm ⁻¹' u) := hu.preimage e.symm.continuous
            have hze : e z ∈ e.symm ⁻¹' u := by
              change e.symm (e z) ∈ u
              simpa only [Homeomorph.symm_apply_apply] using hzu
            obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp heu (e z) hze
            refine ⟨e ⁻¹' Metric.ball (e z) r, ⟨e z, r, hr, rfl⟩,
              Metric.mem_ball_self hr, fun w hw ↦ ?_⟩
            have hwe := hsub hw
            change e.symm (e w) ∈ u at hwe
            simpa only [Homeomorph.symm_apply_apply] using hwe)
        rw [hbasis.borel_eq_generateFrom]
        refine MeasurableSpace.generateFrom_le fun t ht ↦ ?_
        obtain ⟨x, r, hr, rfl⟩ := ht
        exact hopen x r hr
      · refine MeasurableSpace.generateFrom_le ?_
        rintro s ⟨a, rfl⟩
        have hs : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ a i} =
            ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Set.Iic (a i) := by
          ext z; simp
        rw [hs]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (hmeas_coord i)
    refine MeasureTheory.ext_of_generate_finite C hgen hpi (fun s hs ↦ ?_) (by simp)
    rcases hs with ⟨a, rfl⟩
    have hmeasB : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ a i} := by
      have h1 : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ a i} =
          ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Set.Iic (a i) := by
        ext z; simp
      rw [h1]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (hmeas_coord i)
    rw [Measure.map_apply (by fun_prop) hmeasB, Measure.map_apply (by fun_prop) hmeasB]
    have hτ := horth (WithLp.toLp 2 fun i ↦ -a i)
    refine (?_ : Q _ = _).trans (hτ.trans ?_)
    · congr 1; ext x; simp only [mem_preimage, mem_ofPred_eq, PiLp.sub_apply]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · congr 1; ext x; simp only [mem_preimage, mem_ofPred_eq, PiLp.sub_apply]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Definition 4 (`definition:log-concave`)**: A distribution `Q ∈ M2 n` is log-concave if for
all nonempty Borel sets `B₁, B₂` and `θ ∈ [0, 1]`,
`Q(θ • B₁ + (1 - θ) • B₂) ≥ Q(B₁)^θ * Q(B₂)^(1 - θ)` (where `(Q S).toReal` evaluates via
Carathéodory outer measure on Minkowski convex combinations; the nonemptiness guard avoids the
degenerate `0^0 = 1` vs `Q(∅) = 0` boundary at `θ ∈ {0, 1}`). -/
@[expose]
def IsLogConcaveDist (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Q ∈ M2 n ∧ ∀ B₁ B₂ : Set (EuclideanSpace ℝ (Fin n)),
    B₁.Nonempty → B₂.Nonempty → MeasurableSet B₁ → MeasurableSet B₂ → ∀ θ : ℝ, θ ∈ Set.Icc 0 1 →
      (Q B₁).toReal ^ θ * (Q B₂).toReal ^ (1 - θ) ≤
        (Q (Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂)).toReal

/-- Definitional expansion of `IsLogConcaveDist`. -/
lemma isLogConcaveDist_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsLogConcaveDist Q =
      (Q ∈ M2 n ∧ ∀ B₁ B₂ : Set (EuclideanSpace ℝ (Fin n)),
        B₁.Nonempty → B₂.Nonempty → MeasurableSet B₁ → MeasurableSet B₂ →
          ∀ θ : ℝ, θ ∈ Set.Icc 0 1 →
            (Q B₁).toReal ^ θ * (Q B₂).toReal ^ (1 - θ) ≤
              (Q (Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂)).toReal) :=
  rfl

/-- Characterization of `IsLogConcaveDist`. -/
@[grind =]
lemma isLogConcaveDist_iff {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    IsLogConcaveDist Q ↔
      Q ∈ M2 n ∧ ∀ B₁ B₂ : Set (EuclideanSpace ℝ (Fin n)),
        B₁.Nonempty → B₂.Nonempty → MeasurableSet B₁ → MeasurableSet B₂ →
          ∀ θ : ℝ, θ ∈ Set.Icc 0 1 →
            (Q B₁).toReal ^ θ * (Q B₂).toReal ^ (1 - θ) ≤
              (Q (Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂)).toReal :=
  Iff.rfl

/-- Every Dirac measure `Measure.dirac x₀` is log-concave (`definition:log-concave`). -/
theorem isLogConcaveDist_dirac (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLogConcaveDist (Measure.dirac x₀) := by
  refine ⟨⟨Measure.dirac.isProbabilityMeasure, ?_⟩, fun B₁ B₂ hB₁ne hB₂ne hB₁ hB₂ θ hθ ↦ ?_⟩
  · have hae : (id : EuclideanSpace ℝ (Fin n) → _) =ᵐ[Measure.dirac x₀] fun _ ↦ x₀ :=
      (MeasureTheory.ae_dirac_iff (isClosed_singleton.measurableSet)).mpr rfl
    exact (memLp_congr_ae hae).mpr (memLp_const x₀)
  · by_cases hx₁ : x₀ ∈ B₁
    · by_cases hx₂ : x₀ ∈ B₂
      · have hmem : x₀ ∈ Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂ :=
          ⟨x₀, hx₁, x₀, hx₂, by
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        obtain ⟨T, hsubT, hTmeas, hTeq⟩ :=
          exists_measurable_superset (Measure.dirac x₀)
            (Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂)
        rw [Measure.dirac_apply' x₀ hB₁, Measure.dirac_apply' x₀ hB₂, ← hTeq,
          Measure.dirac_apply' x₀ hTmeas, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₂,
          Set.indicator_of_mem (hsubT hmem)]
        simp
      · rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
        · rcases hB₂ne with ⟨y₂, hy₂⟩
          have hmem : x₀ ∈ Set.image2 (fun x y ↦ (1 : ℝ) • x + (1 - 1 : ℝ) • y) B₁ B₂ :=
            ⟨x₀, hx₁, y₂, hy₂, by simp⟩
          obtain ⟨T, hsubT, hTmeas, hTeq⟩ :=
            exists_measurable_superset (Measure.dirac x₀)
              (Set.image2 (fun x y ↦ (1 : ℝ) • x + (1 - 1 : ℝ) • y) B₁ B₂)
          rw [Measure.dirac_apply' x₀ hB₁, ← hTeq, Measure.dirac_apply' x₀ hTmeas,
            Set.indicator_of_mem hx₁, Set.indicator_of_mem (hsubT hmem)]
          simp
        · rw [Measure.dirac_apply' x₀ hB₂, Set.indicator_of_notMem hx₂,
            ENNReal.toReal_zero, Real.zero_rpow (by linarith), mul_zero]
          exact ENNReal.toReal_nonneg
    · rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ0
      · subst hθ0
        by_cases hx₂ : x₀ ∈ B₂
        · rcases hB₁ne with ⟨x₁, hx₁'⟩
          have hmem : x₀ ∈ Set.image2 (fun x y ↦ (0 : ℝ) • x + (1 - 0 : ℝ) • y) B₁ B₂ :=
            ⟨x₁, hx₁', x₀, hx₂, by simp⟩
          obtain ⟨T, hsubT, hTmeas, hTeq⟩ :=
            exists_measurable_superset (Measure.dirac x₀)
              (Set.image2 (fun x y ↦ (0 : ℝ) • x + (1 - 0 : ℝ) • y) B₁ B₂)
          rw [Measure.dirac_apply' x₀ hB₂, ← hTeq, Measure.dirac_apply' x₀ hTmeas,
            Set.indicator_of_mem hx₂, Set.indicator_of_mem (hsubT hmem)]
          simp
        · rw [Measure.dirac_apply' x₀ hB₂, Set.indicator_of_notMem hx₂]
          simp
      · rw [Measure.dirac_apply' x₀ hB₁, Set.indicator_of_notMem hx₁,
          ENNReal.toReal_zero, Real.zero_rpow hθ0.ne', zero_mul]
        exact ENNReal.toReal_nonneg

/-- The family of log-concave distributions in `M2 n` is closed under arbitrary affine pushforwards
and therefore constitutes a structural ambiguity set (`definition:log-concave`,
Dharmadhikari–Joag-Dev Lemma 2.1). -/
theorem isStructuralAmbiguitySet_logConcaveDist (n : ℕ) :
    IsStructuralAmbiguitySet {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsLogConcaveDist Q} := by
  refine ⟨fun _ h ↦ h.1, fun Q ⟨hQ, hlc⟩ A b _ ↦ ⟨affine_map_mem_M2 hQ A b, ?_⟩⟩
  have _ : IsProbabilityMeasure Q := hQ.1
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A.toEuclideanLin x + b
  have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
  have _ : IsProbabilityMeasure (Q.map f) := isProb_map hf_meas.aemeasurable
  intro B₁ B₂ hB₁ne hB₂ne hB₁ hB₂ θ hθ
  by_cases hpre₁ : (f ⁻¹' B₁).Nonempty
  · by_cases hpre₂ : (f ⁻¹' B₂).Nonempty
    · let S := Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) B₁ B₂
      obtain ⟨T, hST, hTmeas, hTeq⟩ := exists_measurable_superset (Q.map f) S
      have hsub_pre : Set.image2 (fun x y ↦ θ • x + (1 - θ) • y) (f ⁻¹' B₁) (f ⁻¹' B₂) ⊆
          f ⁻¹' T := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        apply hST
        refine ⟨f x, hx, f y, hy, ?_⟩
        ext i
        simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_smul]
        ring
      change (Q.map f B₁).toReal ^ θ * (Q.map f B₂).toReal ^ (1 - θ) ≤ (Q.map f S).toReal
      rw [Measure.map_apply hf_meas hB₁, Measure.map_apply hf_meas hB₂, ← hTeq,
        Measure.map_apply hf_meas hTmeas]
      refine (hlc (f ⁻¹' B₁) (f ⁻¹' B₂) hpre₁ hpre₂ (hB₁.preimage hf_meas)
        (hB₂.preimage hf_meas) θ hθ).trans ?_
      exact ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono hsub_pre)
    · have h0 : (Q.map f B₂).toReal = 0 := by
        rw [Measure.map_apply hf_meas hB₂, Set.not_nonempty_iff_eq_empty.mp hpre₂,
          measure_empty, ENNReal.toReal_zero]
      rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
      · let S₁ := Set.image2 (fun x y ↦ (1 : ℝ) • x + (1 - (1 : ℝ)) • y) B₁ B₂
        change (Q.map f B₁).toReal ^ (1 : ℝ) * (Q.map f B₂).toReal ^ (1 - (1 : ℝ)) ≤
            (Q.map f S₁).toReal
        rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
        obtain ⟨T, hST, _, hTeq⟩ := exists_measurable_superset (Q.map f) S₁
        rw [← hTeq]
        refine ENNReal.toReal_mono (measure_ne_top (Q.map f) _) (measure_mono ?_)
        intro x hx
        rcases hB₂ne with ⟨y₂, hy₂⟩
        exact hST ⟨x, hx, y₂, hy₂, by simp⟩
      · change (Q.map f B₁).toReal ^ θ * (Q.map f B₂).toReal ^ (1 - θ) ≤ _
        rw [h0, Real.zero_rpow (by linarith), mul_zero]
        exact ENNReal.toReal_nonneg
  · have h0 : (Q.map f B₁).toReal = 0 := by
      rw [Measure.map_apply hf_meas hB₁, Set.not_nonempty_iff_eq_empty.mp hpre₁,
        measure_empty, ENNReal.toReal_zero]
    rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ0
    · subst hθ0
      let S₀ := Set.image2 (fun x y ↦ (0 : ℝ) • x + (1 - (0 : ℝ)) • y) B₁ B₂
      change (Q.map f B₁).toReal ^ (0 : ℝ) * (Q.map f B₂).toReal ^ (1 - (0 : ℝ)) ≤
          (Q.map f S₀).toReal
      rw [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
      obtain ⟨T, hST, _, hTeq⟩ := exists_measurable_superset (Q.map f) S₀
      rw [← hTeq]
      refine ENNReal.toReal_mono (measure_ne_top (Q.map f) _) (measure_mono ?_)
      intro y hy
      rcases hB₁ne with ⟨x₁, hx₁⟩
      exact hST ⟨x₁, hx₁, y, hy, by simp⟩
    · change (Q.map f B₁).toReal ^ θ * (Q.map f B₂).toReal ^ (1 - θ) ≤ _
      rw [h0, Real.zero_rpow hθ0.ne', zero_mul]
      exact ENNReal.toReal_nonneg

/-- **Definition 5 (`definition:elliptical`)**: A distribution `Q ∈ M2 n` is elliptical with
characteristic generator `φ : ℝ → ℝ` if its characteristic function has the form
`τ ↦ exp(i ⟪τ, μ⟫) * φ(⟪τ, S τ⟫)` for some `μ ∈ ℝ^n` and `S ∈ S_+^n`. -/
@[expose]
def IsEllipticalDistWith (φ : ℝ → ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  Q ∈ M2 n ∧ ∃ (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
    S.PosSemidef ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
      charFun Q τ = Complex.exp (Complex.I * ⟪τ, μ⟫) * (φ ⟪τ, S.toEuclideanLin τ⟫ : ℂ)

/-- Existential elliptical distribution predicate (`definition:elliptical`). -/
@[expose]
def IsEllipticalDist (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ φ : ℝ → ℝ, IsEllipticalDistWith φ Q

/-- Definitional expansion of `IsEllipticalDistWith`. -/
lemma isEllipticalDistWith_def (φ : ℝ → ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsEllipticalDistWith φ Q =
      (Q ∈ M2 n ∧ ∃ (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
        S.PosSemidef ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
          charFun Q τ = Complex.exp (Complex.I * ⟪τ, μ⟫) * (φ ⟪τ, S.toEuclideanLin τ⟫ : ℂ)) :=
  rfl

/-- Characterization of `IsEllipticalDistWith`. -/
@[grind =]
lemma isEllipticalDistWith_iff {φ : ℝ → ℝ} {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    IsEllipticalDistWith φ Q ↔
      Q ∈ M2 n ∧ ∃ (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
        S.PosSemidef ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
          charFun Q τ = Complex.exp (Complex.I * ⟪τ, μ⟫) * (φ ⟪τ, S.toEuclideanLin τ⟫ : ℂ) :=
  Iff.rfl

/-- The family of elliptical distributions with fixed generator `φ` is a structural ambiguity
set (`definition:elliptical`). -/
theorem isStructuralAmbiguitySet_ellipticalDistWith (n : ℕ) (φ : ℝ → ℝ) :
    IsStructuralAmbiguitySet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsEllipticalDistWith φ Q} := by
  refine ⟨fun _ h ↦ h.1, fun Q ⟨hQ, μ, S, hS, hcf⟩ A b _ ↦
    ⟨affine_map_mem_M2 hQ A b, A.toEuclideanLin μ + b, A * S * Aᵀ, ?_, fun τ ↦ ?_⟩⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  · have hmeas : AEMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b) Q :=
      (by fun_prop :
        Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b).aemeasurable
    let v : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin τ
    have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪τ, A.toEuclideanLin x + b⟫ = ⟪v, x⟫ + ⟪τ, b⟫ := fun x ↦ by
      rw [inner_add_right]
      congr 1
      dsimp only [v]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [charFun_apply, integral_map hmeas (by fun_prop)]
    have hexp : (fun x ↦ Complex.exp (⟪A.toEuclideanLin x + b, τ⟫ * Complex.I)) =
        fun x ↦ Complex.exp (Complex.I * ⟪τ, b⟫) * Complex.exp (⟪x, v⟫ * Complex.I) := by
      ext x
      rw [real_inner_comm, hinner x, real_inner_comm x v, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring_nf
    simp_rw [hexp, integral_const_mul, ← charFun_apply]
    rw [hcf v]
    have hquad : ⟪v, S.toEuclideanLin v⟫ = ⟪τ, (A * S * Aᵀ).toEuclideanLin τ⟫ := by
      dsimp only [v]
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        LinearMap.comp_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hquad, hinner μ, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

/-- **Definition 6 (`def:element`) — Single-step PSD affine pushforwards**:
The family of single-step positive semidefinite affine pushforwards of `P_hat`. Note that for
general non-isotropic `P_hat` in dimension `n ≥ 2`, this 1-step family is not closed under a
second PSD affine pushforward because the product of two PSD matrices need not be symmetric;
see `generatedStructuralSet` for its structural closure. -/
@[expose]
def generatedPreStructuralSet (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
    A.PosSemidef ∧ Q = P_hat.map (fun x ↦ A.toEuclideanLin x + b)}

/-- Definitional expansion of `generatedPreStructuralSet`. -/
lemma generatedPreStructuralSet_def (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    generatedPreStructuralSet P_hat =
      {Q | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A.PosSemidef ∧ Q = P_hat.map (fun x ↦ A.toEuclideanLin x + b)} :=
  rfl

/-- Characterization of `generatedPreStructuralSet`. -/
@[grind =]
lemma mem_generatedPreStructuralSet_iff {P_hat Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ generatedPreStructuralSet P_hat ↔
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A.PosSemidef ∧ Q = P_hat.map (fun x ↦ A.toEuclideanLin x + b) :=
  Iff.rfl

theorem self_mem_generatedPreStructuralSet (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    P_hat ∈ generatedPreStructuralSet P_hat :=
  ⟨1, 0, Matrix.PosSemidef.one, by simp⟩

theorem generatedPreStructuralSet_subset_M2 {P_hat : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P_hat ∈ M2 n) : generatedPreStructuralSet P_hat ⊆ M2 n := by
  rintro Q ⟨A, b, _, rfl⟩
  exact affine_map_mem_M2 hP A b

/-- **Smallest structural ambiguity set containing `P_hat`**: the closure of `{P_hat}` under
all finite compositions of positive semidefinite affine pushforwards. -/
inductive GeneratedStructuralMem (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) → Prop
  | base : GeneratedStructuralMem P_hat P_hat
  | step {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : GeneratedStructuralMem P_hat Q)
      (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (hA : A.PosSemidef) :
      GeneratedStructuralMem P_hat (Q.map (fun x ↦ A.toEuclideanLin x + b))

/-- The smallest structural ambiguity set generated by `P_hat ∈ M2 n`. -/
@[expose]
def generatedStructuralSet (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | GeneratedStructuralMem P_hat Q}

/-- Definitional expansion of `generatedStructuralSet`. -/
lemma generatedStructuralSet_def (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    generatedStructuralSet P_hat = {Q | GeneratedStructuralMem P_hat Q} :=
  rfl

theorem self_mem_generatedStructuralSet (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    P_hat ∈ generatedStructuralSet P_hat :=
  GeneratedStructuralMem.base

theorem generatedPreStructuralSet_subset_generatedStructuralSet
    (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    generatedPreStructuralSet P_hat ⊆ generatedStructuralSet P_hat := by
  rintro Q ⟨A, b, hA, rfl⟩
  exact GeneratedStructuralMem.step GeneratedStructuralMem.base A b hA

theorem isStructuralAmbiguitySet_generatedStructuralSet
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n) :
    IsStructuralAmbiguitySet (generatedStructuralSet P_hat) := by
  refine ⟨fun Q hQ ↦ ?_, fun Q hQ A b hA ↦ GeneratedStructuralMem.step hQ A b hA⟩
  induction hQ with
  | base => exact hP
  | step _ A b _ ih => exact affine_map_mem_M2 ih A b

theorem generatedStructuralSet_subset_of_isStructural
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hS : IsStructuralAmbiguitySet S) (hP : P_hat ∈ S) :
    generatedStructuralSet P_hat ⊆ S := by
  intro Q hQ
  induction hQ with
  | base => exact hP
  | step _ A b hA ih => exact hS.map_affine_of_posSemidef ih hA b

end StructuralSets

/-! ### 2. Gelbrich Distance and Ambiguity Sets -/

section GelbrichAndWasserstein

variable {n : ℕ}

/-- **Definition 7 (`def:Gelbrich`) — Squared Gelbrich distance**:
`‖μ₁ - μ₂‖² + Tr(S₁ + S₂ - 2 (S₂^(1/2) S₁ S₂^(1/2))^(1/2))` on `ℝ^n × S_+^n`. -/
@[expose]
def gelbrichDistSq (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  TauCeti.gaussianWassersteinSq μ₁ μ₂ S₁ S₂

/-- Definitional expansion of `gelbrichDistSq`. -/
lemma gelbrichDistSq_def (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
    gelbrichDistSq μ₁ μ₂ S₁ S₂ =
      ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace S₁ + Matrix.trace S₂ -
        2 * Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) :=
  TauCeti.gaussianWassersteinSq_def μ₁ μ₂ S₁ S₂

/-- **Definition 7 (`def:Gelbrich`) — Gelbrich distance** between `(μ₁, S₁)` and `(μ₂, S₂)`. -/
@[expose]
def gelbrichDist (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (gelbrichDistSq μ₁ μ₂ S₁ S₂)

/-- Definitional expansion of `gelbrichDist`. -/
lemma gelbrichDist_def (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
    gelbrichDist μ₁ μ₂ S₁ S₂ = Real.sqrt (gelbrichDistSq μ₁ μ₂ S₁ S₂) :=
  rfl

theorem gelbrichDistSq_nonneg {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    0 ≤ gelbrichDistSq μ₁ μ₂ S₁ S₂ :=
  MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef h₁ h₂ μ₁ μ₂

theorem gelbrichDist_nonneg (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ gelbrichDist μ₁ μ₂ S₁ S₂ :=
  Real.sqrt_nonneg _

theorem gelbrichDistSq_comm {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    gelbrichDistSq μ₁ μ₂ S₁ S₂ = gelbrichDistSq μ₂ μ₁ S₂ S₁ :=
  MeasureTheory.gaussianWassersteinSq_comm h₁ h₂ μ₁ μ₂

theorem gelbrichDist_comm {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    gelbrichDist μ₁ μ₂ S₁ S₂ = gelbrichDist μ₂ μ₁ S₂ S₁ := by
  rw [gelbrichDist_def, gelbrichDist_def, gelbrichDistSq_comm h₁ h₂]

@[simp]
theorem gelbrichDistSq_self (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    gelbrichDistSq μ μ S S = 0 :=
  MeasureTheory.gaussianWassersteinSq_self hS μ

@[simp]
theorem gelbrichDist_self (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    gelbrichDist μ μ S S = 0 := by
  rw [gelbrichDist_def, gelbrichDistSq_self μ hS, Real.sqrt_zero]

theorem gelbrichDist_sq {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    gelbrichDist μ₁ μ₂ S₁ S₂ ^ 2 = gelbrichDistSq μ₁ μ₂ S₁ S₂ :=
  Real.sq_sqrt (gelbrichDistSq_nonneg h₁ h₂)

/-- **Identity of indiscernibles for the Gelbrich distance** on `ℝ^n × S_+^n`:
if `gelbrichDistSq μ₁ μ₂ S₁ S₂ = 0` with `S₁, S₂ ∈ S_+^n`, then `μ₁ = μ₂` and `S₁ = S₂`. -/
theorem eq_of_gelbrichDistSq_eq_zero {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef)
    (h0 : gelbrichDistSq μ₁ μ₂ S₁ S₂ = 0) : μ₁ = μ₂ ∧ S₁ = S₂ := by
  have hw2 : TauCeti.wassersteinEDist 2 (multivariateGaussian μ₁ S₁)
      (multivariateGaussian μ₂ S₂) ^ (2 : ℝ) = 0 := by
    rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef h₁ h₂]
    change ENNReal.ofReal (gelbrichDistSq μ₁ μ₂ S₁ S₂) = 0
    rw [h0, ENNReal.ofReal_zero]
  have hw0 : TauCeti.wassersteinEDist 2 (multivariateGaussian μ₁ S₁)
      (multivariateGaussian μ₂ S₂) = 0 := by
    rw [ENNReal.rpow_eq_zero_iff] at hw2
    rcases hw2 with ⟨hw0, _⟩ | ⟨_, hneg⟩
    · exact hw0
    · norm_num at hneg
  have hmeas : multivariateGaussian μ₁ S₁ = multivariateGaussian μ₂ S₂ :=
    (TauCeti.wassersteinEDist_eq_zero_iff (by norm_num) ENNReal.ofNat_ne_top _ _).mp hw0
  refine ⟨?_, ?_⟩
  · calc μ₁ = ∫ x, x ∂multivariateGaussian μ₁ S₁ := by rw [integral_id_multivariateGaussian]
      _ = ∫ x, x ∂multivariateGaussian μ₂ S₂ := by rw [hmeas]
      _ = μ₂ := by rw [integral_id_multivariateGaussian]
  · calc S₁ = TauCeti.covMatrix (multivariateGaussian μ₁ S₁) :=
          (TauCeti.Probability.covMatrix_multivariateGaussian μ₁ h₁).symm
      _ = TauCeti.covMatrix (multivariateGaussian μ₂ S₂) := by rw [hmeas]
      _ = S₂ := TauCeti.Probability.covMatrix_multivariateGaussian μ₂ h₂

/-- **Triangle inequality for the Gelbrich distance** on `ℝ^n × S_+^n` (`def:Gelbrich` prose):
deduced from the 2-Wasserstein triangle inequality on `multivariateGaussian`. -/
theorem gelbrichDist_triangle {μ₁ μ₂ μ₃ : EuclideanSpace ℝ (Fin n)}
    {S₁ S₂ S₃ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) (h₃ : S₃.PosSemidef) :
    gelbrichDist μ₁ μ₃ S₁ S₃ ≤ gelbrichDist μ₁ μ₂ S₁ S₂ + gelbrichDist μ₂ μ₃ S₂ S₃ := by
  have heq : ∀ (m₁ m₂ : EuclideanSpace ℝ (Fin n)) {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ},
      A₁.PosSemidef → A₂.PosSemidef →
      TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ A₁) (multivariateGaussian m₂ A₂) =
        ENNReal.ofReal (gelbrichDist m₁ m₂ A₁ A₂) := by
    intro m₁ m₂ A₁ A₂ hA₁ hA₂
    have hw2 := MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
      hA₁ hA₂ m₁ m₂
    change TauCeti.wassersteinEDist 2 _ _ ^ (2 : ℝ) = ENNReal.ofReal (gelbrichDistSq m₁ m₂ A₁ A₂)
      at hw2
    rw [← gelbrichDist_sq hA₁ hA₂, ENNReal.ofReal_pow (gelbrichDist_nonneg m₁ m₂ A₁ A₂),
      ← ENNReal.rpow_two] at hw2
    have hr := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hw2
    simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] using hr
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) (multivariateGaussian μ₃ S₃)
  rw [heq μ₁ μ₃ h₁ h₃, heq μ₁ μ₂ h₁ h₂, heq μ₂ μ₃ h₂ h₃,
    ← ENNReal.ofReal_add (gelbrichDist_nonneg _ _ _ _) (gelbrichDist_nonneg _ _ _ _)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (gelbrichDist_nonneg _ _ _ _)
    (gelbrichDist_nonneg _ _ _ _))).mp htri

/-- **Mean-covariance uncertainty ball `U_ρ(μHat, SHat)`** (`def:gelbrich-hull`):
all `(μ, S) ∈ ℝ^n × S_+^n` within Gelbrich distance `ρ` of `(μHat, SHat)`. -/
@[expose]
def meanCovBall (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p.2.PosSemidef ∧ gelbrichDist p.1 μHat p.2 SHat ≤ ρ}

/-- Definitional expansion of `meanCovBall`. -/
lemma meanCovBall_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    meanCovBall ρ μHat SHat = {p | p.2.PosSemidef ∧ gelbrichDist p.1 μHat p.2 SHat ≤ ρ} :=
  rfl

/-- Characterization of `meanCovBall`. -/
@[grind =]
lemma mem_meanCovBall_iff {ρ : ℝ} {μHat μ : EuclideanSpace ℝ (Fin n)}
    {SHat S : Matrix (Fin n) (Fin n) ℝ} :
    (μ, S) ∈ meanCovBall ρ μHat SHat ↔ S.PosSemidef ∧ gelbrichDist μ μHat S SHat ≤ ρ :=
  Iff.rfl

theorem mem_meanCovBall_iff_sq {ρ : ℝ} (hρ : 0 ≤ ρ) {μHat μ : EuclideanSpace ℝ (Fin n)}
    {SHat S : Matrix (Fin n) (Fin n) ℝ} :
    (μ, S) ∈ meanCovBall ρ μHat SHat ↔ S.PosSemidef ∧ gelbrichDistSq μ μHat S SHat ≤ ρ ^ 2 := by
  rw [mem_meanCovBall_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [gelbrichDist_def, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩

/-- **Second-moment uncertainty set `V_ρ(μHat, SHat)`** (Section 3.3):
all `(μ, M) ∈ ℝ^n × S_+^n` such that `(μ, M - μ μᵀ) ∈ U_ρ(μHat, SHat)`. -/
@[expose]
def secondMomentBall (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p.2.PosSemidef ∧ (p.1, p.2 - Matrix.of (fun i j ↦ p.1 i * p.1 j)) ∈ meanCovBall ρ μHat SHat}

/-- Definitional expansion of `secondMomentBall`. -/
lemma secondMomentBall_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    secondMomentBall ρ μHat SHat =
      {p | p.2.PosSemidef ∧
        (p.1, p.2 - Matrix.of (fun i j ↦ p.1 i * p.1 j)) ∈ meanCovBall ρ μHat SHat} :=
  rfl

/-- Characterization of `secondMomentBall`. -/
@[grind =]
lemma mem_secondMomentBall_iff {ρ : ℝ} {μHat μ : EuclideanSpace ℝ (Fin n)}
    {SHat M : Matrix (Fin n) (Fin n) ℝ} :
    (μ, M) ∈ secondMomentBall ρ μHat SHat ↔
      M.PosSemidef ∧ (μ, M - Matrix.of (fun i j ↦ μ i * μ j)) ∈ meanCovBall ρ μHat SHat :=
  Iff.rfl

/-- **Definition 8 (`def:gelbrich-hull`) — Gelbrich ambiguity set `G_ρ(μHat, SHat)`**:
all distributions `Q ∈ S` whose mean `∫ x, x ∂Q` and covariance `TauCeti.covMatrix Q` belong
to `meanCovBall ρ μHat SHat`. -/
@[expose]
def gelbrichAmbiguitySet (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (ρ : ℝ)
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | Q ∈ S ∧ (∫ x, x ∂Q, TauCeti.covMatrix Q) ∈ meanCovBall ρ μHat SHat}

/-- Definitional expansion of `gelbrichAmbiguitySet`. -/
lemma gelbrichAmbiguitySet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (ρ : ℝ)
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) :
    gelbrichAmbiguitySet S ρ μHat SHat =
      {Q | Q ∈ S ∧ (∫ x, x ∂Q, TauCeti.covMatrix Q) ∈ meanCovBall ρ μHat SHat} :=
  rfl

/-- Characterization of `gelbrichAmbiguitySet`. -/
@[grind =]
lemma mem_gelbrichAmbiguitySet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {ρ : ℝ}
    {μHat : EuclideanSpace ℝ (Fin n)} {SHat : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ gelbrichAmbiguitySet S ρ μHat SHat ↔
      Q ∈ S ∧ (∫ x, x ∂Q, TauCeti.covMatrix Q) ∈ meanCovBall ρ μHat SHat :=
  Iff.rfl

/-- **Structured Chebyshev ambiguity set `C(μ, S₀)`** (Section 3.3):
all distributions `Q ∈ S` with mean `μ` and covariance `S₀`. -/
@[expose]
def structuredChebyshevSet (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | Q ∈ S ∧ ∫ x, x ∂Q = μ ∧ TauCeti.covMatrix Q = S₀}

/-- Definitional expansion of `structuredChebyshevSet`. -/
lemma structuredChebyshevSet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    structuredChebyshevSet S μ S₀ =
      {Q | Q ∈ S ∧ ∫ x, x ∂Q = μ ∧ TauCeti.covMatrix Q = S₀} :=
  rfl

/-- Characterization of `structuredChebyshevSet`. -/
@[grind =]
lemma mem_structuredChebyshevSet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ structuredChebyshevSet S μ S₀ ↔
      Q ∈ S ∧ ∫ x, x ∂Q = μ ∧ TauCeti.covMatrix Q = S₀ :=
  Iff.rfl

/-- Decomposition of the Gelbrich ambiguity set as the union of structured Chebyshev ambiguity sets
(`eq:gelbrich-union`). -/
theorem gelbrichAmbiguitySet_eq_iUnion {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) :
    gelbrichAmbiguitySet S ρ μHat SHat =
      ⋃ p ∈ meanCovBall ρ μHat SHat, structuredChebyshevSet S p.1 p.2 := by
  ext Q
  simp only [mem_gelbrichAmbiguitySet_iff, mem_iUnion, mem_structuredChebyshevSet_iff, exists_prop]
  refine ⟨fun ⟨hQ, hmem⟩ ↦ ⟨(∫ x, x ∂Q, TauCeti.covMatrix Q), hmem, hQ, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨μ, S₀⟩, hmem, hQ, rfl, rfl⟩
  exact ⟨hQ, hmem⟩

/-- For `ρ = 0`, `G_0(μHat, SHat)` coincides with the structured Chebyshev ambiguity set
`C(μHat, SHat)` whenever `SHat ∈ S_+^n` (`eq:gelbrich-union` special case). -/
theorem gelbrichAmbiguitySet_zero_eq_structuredChebyshevSet
    (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ}
    (hSHat : SHat.PosSemidef) :
    gelbrichAmbiguitySet S 0 μHat SHat = structuredChebyshevSet S μHat SHat := by
  ext Q
  simp only [mem_gelbrichAmbiguitySet_iff, mem_structuredChebyshevSet_iff, mem_meanCovBall_iff]
  refine ⟨fun ⟨hQ, hSQ, hle⟩ ↦ ?_, fun ⟨hQ, hm, hcov⟩ ↦ ?_⟩
  · have h0 : gelbrichDistSq (∫ x, x ∂Q) μHat (TauCeti.covMatrix Q) SHat = 0 := by
      have hsq : gelbrichDist (∫ x, x ∂Q) μHat (TauCeti.covMatrix Q) SHat ^ 2 ≤ 0 := by
        nlinarith [gelbrichDist_nonneg (∫ x, x ∂Q) μHat (TauCeti.covMatrix Q) SHat]
      rw [gelbrichDist_sq hSQ hSHat] at hsq
      exact le_antisymm hsq (gelbrichDistSq_nonneg hSQ hSHat)
    have hpair := eq_of_gelbrichDistSq_eq_zero hSQ hSHat h0
    exact ⟨hQ, hpair.1, hpair.2⟩
  · rw [hm, hcov, gelbrichDist_self μHat hSHat]
    exact ⟨hQ, hSHat, le_rfl⟩

/-- **Definition 9 (`definition:wasserstein`) — 2-Wasserstein distance** on `M2 n`. -/
@[expose]
def wassersteinDist2 (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (TauCeti.wassersteinEDist 2 Q₁ Q₂).toReal

/-- Definitional expansion of `wassersteinDist2`. -/
lemma wassersteinDist2_def (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))) :
    wassersteinDist2 Q₁ Q₂ = (TauCeti.wassersteinEDist 2 Q₁ Q₂).toReal :=
  rfl

/-- **Wasserstein ambiguity set `W_ρ(P_hat)`** (Section 3.1):
all `Q ∈ S` with `W_2(P_hat, Q) ≤ ρ`. -/
@[expose]
def wassersteinAmbiguitySet (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (ρ : ℝ)
    (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | Q ∈ S ∧ wassersteinDist2 P_hat Q ≤ ρ}

/-- Definitional expansion of `wassersteinAmbiguitySet`. -/
lemma wassersteinAmbiguitySet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (ρ : ℝ)
    (P_hat : Measure (EuclideanSpace ℝ (Fin n))) :
    wassersteinAmbiguitySet S ρ P_hat = {Q | Q ∈ S ∧ wassersteinDist2 P_hat Q ≤ ρ} :=
  rfl

/-- Characterization of `wassersteinAmbiguitySet`. -/
@[grind =]
lemma mem_wassersteinAmbiguitySet_iff {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {ρ : ℝ}
    {P_hat Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ wassersteinAmbiguitySet S ρ P_hat ↔ Q ∈ S ∧ wassersteinDist2 P_hat Q ≤ ρ :=
  Iff.rfl

end GelbrichAndWasserstein

/-! ### 3. Mahalanobis–Gelbrich Extensions (Section 4.4) -/

section MahalanobisExtensions

variable {n : ℕ}

/-- **Mahalanobis norm** `‖x‖_H = √⟪x, H x⟫` induced by `H ∈ S_{++}^n` (`sec:extension`). -/
@[expose]
def mahalanobisNorm (H : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ⟪x, H.toEuclideanLin x⟫

/-- Definitional expansion of `mahalanobisNorm`. -/
lemma mahalanobisNorm_def (H : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mahalanobisNorm H x = Real.sqrt ⟪x, H.toEuclideanLin x⟫ :=
  rfl

/-- `mahalanobisNorm H x` equals the Euclidean norm of `CFC.sqrt H * x` when `H` is PSD. -/
theorem mahalanobisNorm_eq_norm_sqrt {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    mahalanobisNorm H x = ‖(CFC.sqrt H).toEuclideanLin x‖ := by
  rw [mahalanobisNorm_def]
  have hS : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hSS : (CFC.sqrt H)ᴴ * CFC.sqrt H = H := by
    rw [hS.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hsq : ‖(CFC.sqrt H).toEuclideanLin x‖ ^ 2 = ⟪x, H.toEuclideanLin x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪x, ((CFC.sqrt H)ᴴ * CFC.sqrt H).toEuclideanLin x⟫ = ⟪x, H.toEuclideanLin x⟫ := by
      rw [hSS]
    rwa [Matrix.toLpLin_mul, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right] at h1
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Squared Mahalanobis–Gelbrich distance** (`sec:extension`):
`‖μ₁ - μ₂‖_H² + Tr(S₁ H + S₂ H - 2 (S₂^(1/2) H S₁ H S₂^(1/2))^(1/2))`, which coincides with
`gelbrichDistSq (H^(1/2) μ₁) (H^(1/2) μ₂) (H^(1/2) S₁ H^(1/2)) (H^(1/2) S₂ H^(1/2))`. -/
@[expose]
def mahalanobisGelbrichDistSq (H : Matrix (Fin n) (Fin n) ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  gelbrichDistSq ((CFC.sqrt H).toEuclideanLin μ₁) ((CFC.sqrt H).toEuclideanLin μ₂)
    (CFC.sqrt H * S₁ * CFC.sqrt H) (CFC.sqrt H * S₂ * CFC.sqrt H)

/-- **Mahalanobis–Gelbrich distance** (`sec:extension`). -/
@[expose]
def mahalanobisGelbrichDist (H : Matrix (Fin n) (Fin n) ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin n)) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (mahalanobisGelbrichDistSq H μ₁ μ₂ S₁ S₂)

/-- **Mahalanobis–Wasserstein distance** (`sec:extension`):
2-Wasserstein distance after whitening by `H^(1/2)`. -/
@[expose]
def mahalanobisWassersteinDist2 (H : Matrix (Fin n) (Fin n) ℝ)
    (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  wassersteinDist2 (Q₁.map (CFC.sqrt H).toEuclideanLin) (Q₂.map (CFC.sqrt H).toEuclideanLin)

/-- **Mahalanobis–Gelbrich ambiguity set `G_{H,ρ}(μHat, SHat)`** (`sec:extension`). -/
@[expose]
def mahalanobisGelbrichAmbiguitySet (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (H : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {Q | Q ∈ S ∧ mahalanobisGelbrichDist H (∫ x, x ∂Q) μHat (TauCeti.covMatrix Q) SHat ≤ ρ}

/-- Characterization of `mahalanobisGelbrichAmbiguitySet`. -/
@[grind =]
lemma mem_mahalanobisGelbrichAmbiguitySet_iff
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {H : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {μHat : EuclideanSpace ℝ (Fin n)} {SHat : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    Q ∈ mahalanobisGelbrichAmbiguitySet S H ρ μHat SHat ↔
      Q ∈ S ∧ mahalanobisGelbrichDist H (∫ x, x ∂Q) μHat (TauCeti.covMatrix Q) SHat ≤ ρ :=
  Iff.rfl

end MahalanobisExtensions

/-! ### 4. SDP Representation of the Squared Gelbrich Distance (`lemma:Gelbrich-SDP`) -/

section GelbrichSDP

variable {n : ℕ}

private lemma sqrt_transpose_eq {S : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma sqrt_mul_transpose_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [sqrt_transpose_eq]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- **Existence of an optimal cross-covariance matrix in `lemma:Gelbrich-SDP`**:
for any `S₁, S₂ ∈ S_+^n`, there exists `C ∈ ℝ^{n × n}` such that
`fromBlocks S₁ C Cᵀ S₂ ⪰ 0` and `Tr(C) = Tr((S₂^(1/2) S₁ S₂^(1/2))^(1/2))`. -/
theorem exists_posSemidef_fromBlocks_gelbrichDistSq {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
        Matrix.trace C = Matrix.trace (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) := by
  classical
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₁
  let M : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₂
  have hL : L * Lᵀ = S₁ := sqrt_mul_transpose_self h₁
  have hM : M * Mᵀ = S₂ := sqrt_mul_transpose_self h₂
  obtain ⟨P, hPop, hPmax⟩ := Matrix.traceMaximizerSet_nonempty (Lᵀ * M)
  refine ⟨L * Pᵀ * Mᵀ, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    have hPt : ‖Pᵀ‖ ≤ 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose P).le.trans hPop
    have hblk := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one Pᵀ).mpr hPt
    have hmul : (Matrix.fromBlocks L 0 0 M) *
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) Pᵀ (Pᵀ)ᵀ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (Matrix.fromBlocks L 0 0 M)ᴴ =
        Matrix.fromBlocks S₁ (L * Pᵀ * Mᵀ) (L * Pᵀ * Mᵀ)ᵀ S₂ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero]
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hL, hM]
    rw [← hmul]
    exact hblk.mul_mul_conjTranspose_same (Matrix.fromBlocks L 0 0 M)
  · have htr : Matrix.trace (L * Pᵀ * Mᵀ) = Matrix.trace (Lᵀ * M * P) := by
      calc Matrix.trace (L * Pᵀ * Mᵀ)
          = Matrix.trace (Mᵀ * (L * Pᵀ)) := Matrix.trace_mul_comm (L * Pᵀ) Mᵀ
        _ = Matrix.trace ((L * Pᵀ)ᵀ * M) := by
            rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Matrix.trace (P * Lᵀ * M) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Matrix.trace (Lᵀ * M * P) := by
            rw [Matrix.mul_assoc P Lᵀ M, Matrix.trace_mul_comm P (Lᵀ * M)]
    rw [htr, hPmax]
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    rw [hL, hM] at hbr
    exact hbr.symm

/-- **Lemma 1 (`lemma:Gelbrich-SDP`) — Semidefinite programming representation of the squared
Gelbrich distance**: for any `(μ₁, S₁), (μ₂, S₂) ∈ ℝ^n × S_+^n`,
`G²((μ₁, S₁), (μ₂, S₂)) = inf { ‖μ₁ - μ₂‖² + Tr(S₁ + S₂ - 2 C) | fromBlocks S₁ C Cᵀ S₂ ⪰ 0 }`,
and the infimum is attained. -/
theorem gelbrichDistSq_eq_sInf_sdp (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    gelbrichDistSq μ₁ μ₂ S₁ S₂ =
      sInf {val : ℝ | ∃ C : Matrix (Fin n) (Fin n) ℝ,
        (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
          val = ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • C)} := by
  obtain ⟨C₀, hC₀psd, hC₀tr⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq h₁ h₂
  have hmem : gelbrichDistSq μ₁ μ₂ S₁ S₂ ∈
      {val : ℝ | ∃ C : Matrix (Fin n) (Fin n) ℝ,
        (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
          val = ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • C)} := by
    refine ⟨C₀, hC₀psd, ?_⟩
    rw [gelbrichDistSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul,
      Nat.cast_ofNat, hC₀tr]
    ring
  have hlb : ∀ val ∈ {val : ℝ | ∃ C : Matrix (Fin n) (Fin n) ℝ,
      (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef ∧
        val = ‖μ₁ - μ₂‖ ^ 2 + Matrix.trace (S₁ + S₂ - 2 • C)},
      gelbrichDistSq μ₁ μ₂ S₁ S₂ ≤ val := by
    rintro val ⟨C, hCpsd, rfl⟩
    rw [gelbrichDistSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul,
      Nat.cast_ofNat]
    have htr := (le_abs_self C.trace).trans
      (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hCpsd)
    linarith
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

end GelbrichSDP

end Papers.arxiv_2112_09959

end
