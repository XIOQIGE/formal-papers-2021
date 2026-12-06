module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Karamanlis, "Simplices and
   Regular Polygonal Tori in Euclidean Ramsey Theory", arXiv:2105.07689 (v3),
   https://arxiv.org/abs/2105.07689 (DOI: https://doi.org/10.37236/10944). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07689.PolygonalTorus

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Almost Embeddings and Density of Regular Polygonal Tori

Formalization of δ-embeddings (`IsDeltaEmbedding`, `DeltaEmbedsInto`), the repaired
one-dimensional polygonal approximation (`deltaEmbedsInto_regularPolygon_one_dim`) together with
explicit compiling disproofs of the unguarded source statement (`not_deltaEmbedsInto_one_dim_at_one`
and `not_deltaEmbedsInto_one_dim_of_lt`), and the density of (m, r)-regular polygonal tori for
arbitrary finite subsets of Euclidean space (`deltaEmbedsInto_modelMRRegularTorus`,
`finite_deltaEmbedsInto_mrRegularPolygonalTorus`).

## Main declarations

* `Papers.arxiv_2105_07689.IsDeltaEmbedding`, `Papers.arxiv_2105_07689.isDeltaEmbedding_def`,
  `Papers.arxiv_2105_07689.isDeltaEmbedding_iff`,
  `Papers.arxiv_2105_07689.isDeltaEmbedding_iff_norm`.
* `Papers.arxiv_2105_07689.DeltaEmbedsInto`, `Papers.arxiv_2105_07689.deltaEmbedsInto_def`,
  `Papers.arxiv_2105_07689.deltaEmbedsInto_iff`,
  `Papers.arxiv_2105_07689.deltaEmbedsInto_iff_norm`,
  `Papers.arxiv_2105_07689.DeltaEmbedsInto.mono_delta`,
  `Papers.arxiv_2105_07689.DeltaEmbedsInto.mono`,
  `Papers.arxiv_2105_07689.DeltaEmbedsInto.of_embedsInto`,
  `Papers.arxiv_2105_07689.deltaEmbedsInto_empty`,
  `Papers.arxiv_2105_07689.deltaEmbedsInto_of_subsingleton`,
  `Papers.arxiv_2105_07689.DeltaEmbedsInto.ncard_le`.
* `Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_at_one`,
  `Papers.arxiv_2105_07689.not_deltaEmbedsInto_one_dim_of_lt`.
* `Papers.arxiv_2105_07689.finite_and_two_le_of_sep_bound`,
  `Papers.arxiv_2105_07689.deltaEmbedsInto_regularPolygon_one_dim`.
* `Papers.arxiv_2105_07689.deltaEmbedsInto_modelMRRegularTorus`,
  `Papers.arxiv_2105_07689.finite_deltaEmbedsInto_mrRegularPolygonalTorus`.
* Sanity-check witnesses:
  `Papers.arxiv_2105_07689.deltaEmbedsInto_one_dim_witness`,
  `Papers.arxiv_2105_07689.finite_deltaEmbedsInto_mrRegularPolygonalTorus_witness`.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex` (lines 172–218):
  - Section 3.2, Definition 3.4 (lines 176–178):
    `Papers.arxiv_2105_07689.IsDeltaEmbedding`, `Papers.arxiv_2105_07689.DeltaEmbedsInto`.
  - Section 3.2, Lemma 3.5 (lines 180–186):
    `Papers.arxiv_2105_07689.deltaEmbedsInto_regularPolygon_one_dim`
    (adjusted with `2 ≤ n` and `n₀ ≤ n`).
  - Section 3.2, Proposition 3.6 (lines 213–214):
    `Papers.arxiv_2105_07689.deltaEmbedsInto_modelMRRegularTorus`,
    `Papers.arxiv_2105_07689.finite_deltaEmbedsInto_mrRegularPolygonalTorus`.

## Formalization notes

* Lemma 3.5 (`arXiv:2105.07689v3`, lines 180–186): The source asserts
  that for every `δ > 0`, `X ⊂ ℝ` with `|X| ≥ 2`, `n₀ ∈ ℕ_{\ge 1}` with
  `n₀⁻¹ ≤ |x - x'| ≤ n₀` for all `x ≠ x'` in `X`, and every `n ≥ 2π n₀^3 δ⁻¹`, `X` is
  `δ`-embeddable into a regular polygon `T_{n^3, n₀ n / (2π)}`. This fails in two independent
  ways without `2 ≤ n` and `n₀ ≤ n`:
  1. `not_deltaEmbedsInto_one_dim_at_one`: For `X = {0, 1}`, `n₀ = 1`, `δ = 10`, `n = 1`, all
     source hypotheses hold (`1 ≤ n`, `2π / 10 < 1`), yet `m = n^3 = 1 < 2` (violating
     Section 2's `m ≥ 2` condition for a regular polygon) and `X` cannot inject into any `1`-gon.
  2. `not_deltaEmbedsInto_one_dim_of_lt`: Even assuming `2 ≤ n`, for
     `X = {k / 3 | k < 10}`, `n₀ = 3`, `δ = 1000`, `n = 2`, we have `2 ≤ n` and `54π / 1000 ≤ 2`,
     yet `|X| = 10 > 8 = n^3`, so `X` cannot inject into any `8`-gon.
  Adding `2 ≤ n` and `n₀ ≤ n` makes the lemma true and proves Proposition 3.6.
-/

public section

open scoped Real

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Almost Embeddings (`IsDeltaEmbedding`, `DeltaEmbedsInto`) -/

section AlmostEmbedding

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A map `f : X → T` between subsets of pseudometric spaces is a `δ`-embedding if it is
injective and changes every pairwise squared distance by strictly less than `δ`. -/
def IsDeltaEmbedding (δ : ℝ) {X : Set E} {T : Set F} (f : X → T) : Prop :=
  Function.Injective f ∧
    ∀ x x' : X, |dist (f x : F) (f x' : F) ^ 2 - dist (x : E) (x' : E) ^ 2| < δ

/-- Definitional equality for `Papers.arxiv_2105_07689.IsDeltaEmbedding`. -/
theorem isDeltaEmbedding_def (δ : ℝ) {X : Set E} {T : Set F} (f : X → T) :
    IsDeltaEmbedding δ f =
      (Function.Injective f ∧
        ∀ x x' : X, |dist (f x : F) (f x' : F) ^ 2 - dist (x : E) (x' : E) ^ 2| < δ) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsDeltaEmbedding`. -/
@[simp, grind =] theorem isDeltaEmbedding_iff {δ : ℝ} {X : Set E} {T : Set F} (f : X → T) :
    IsDeltaEmbedding δ f ↔
      Function.Injective f ∧
        ∀ x x' : X, |dist (f x : F) (f x' : F) ^ 2 - dist (x : E) (x' : E) ^ 2| < δ :=
  Iff.rfl

/-- Norm characterization of `Papers.arxiv_2105_07689.IsDeltaEmbedding` in seminormed
groups. -/
theorem isDeltaEmbedding_iff_norm {E' F' : Type*} [SeminormedAddCommGroup E']
    [SeminormedAddCommGroup F'] {δ : ℝ} {X : Set E'} {T : Set F'} (f : X → T) :
    IsDeltaEmbedding δ f ↔
      Function.Injective f ∧
        ∀ x x' : X, |‖(f x : F') - (f x' : F')‖ ^ 2 - ‖(x : E') - (x' : E')‖ ^ 2| < δ := by
  simp only [isDeltaEmbedding_iff, dist_eq_norm]

/-- A subset `X ⊆ E` `δ`-embeds into `T ⊆ F` if there exists a `δ`-embedding `f : X → T`. -/
def DeltaEmbedsInto (δ : ℝ) (X : Set E) (T : Set F) : Prop :=
  ∃ f : X → T, IsDeltaEmbedding δ f

/-- Definitional equality for `Papers.arxiv_2105_07689.DeltaEmbedsInto`. -/
theorem deltaEmbedsInto_def (δ : ℝ) (X : Set E) (T : Set F) :
    DeltaEmbedsInto δ X T = ∃ f : X → T, IsDeltaEmbedding δ f := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.DeltaEmbedsInto`. -/
@[grind =] theorem deltaEmbedsInto_iff {δ : ℝ} {X : Set E} {T : Set F} :
    DeltaEmbedsInto δ X T ↔ ∃ f : X → T, IsDeltaEmbedding δ f :=
  Iff.rfl

/-- Norm characterization of `Papers.arxiv_2105_07689.DeltaEmbedsInto` in seminormed
groups. -/
theorem deltaEmbedsInto_iff_norm {E' F' : Type*} [SeminormedAddCommGroup E']
    [SeminormedAddCommGroup F'] {δ : ℝ} {X : Set E'} {T : Set F'} :
    DeltaEmbedsInto δ X T ↔
      ∃ f : X → T, Function.Injective f ∧
        ∀ x x' : X, |‖(f x : F') - (f x' : F')‖ ^ 2 - ‖(x : E') - (x' : E')‖ ^ 2| < δ := by
  simp only [deltaEmbedsInto_iff, isDeltaEmbedding_iff_norm]

/-- Increasing the distortion tolerance `δ` preserves `DeltaEmbedsInto`. -/
theorem DeltaEmbedsInto.mono_delta {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {X : Set E} {T : Set F}
    (h : DeltaEmbedsInto δ₁ X T) : DeltaEmbedsInto δ₂ X T := by
  rcases deltaEmbedsInto_iff.mp h with ⟨f, hf_inj, hf_dist⟩
  exact deltaEmbedsInto_iff.mpr ⟨f, hf_inj, fun x x' ↦ lt_of_lt_of_le (hf_dist x x') hδ⟩

/-- `DeltaEmbedsInto` is contravariant in the source set and covariant in the target set. -/
theorem DeltaEmbedsInto.mono {δ : ℝ} {X X' : Set E} {T T' : Set F}
    (hXT : DeltaEmbedsInto δ X T) (hX : X' ⊆ X) (hT : T ⊆ T') : DeltaEmbedsInto δ X' T' := by
  rcases deltaEmbedsInto_iff.mp hXT with ⟨f, hf_inj, hf_dist⟩
  refine deltaEmbedsInto_iff.mpr
    ⟨fun x ↦ ⟨(f ⟨x.1, hX x.2⟩ : F), hT (f ⟨x.1, hX x.2⟩).2⟩, ?_,
      fun x x' ↦ hf_dist ⟨x.1, hX x.2⟩ ⟨x'.1, hX x'.2⟩⟩
  intro x x' h_eq
  have hval : (f ⟨x.1, hX x.2⟩ : F) = (f ⟨x'.1, hX x'.2⟩ : F) :=
    congrArg (Subtype.val : T' → F) h_eq
  have h1 : f ⟨x.1, hX x.2⟩ = f ⟨x'.1, hX x'.2⟩ := Subtype.ext hval
  have h2 : (⟨x.1, hX x.2⟩ : X) = ⟨x'.1, hX x'.2⟩ := hf_inj h1
  exact Subtype.ext (congrArg (Subtype.val : X → E) h2)

/-- Every isometric embedding from a metric space subset induces a `δ`-embedding for `0 < δ`. -/
theorem DeltaEmbedsInto.of_embedsInto {E' F' : Type*} [MetricSpace E'] [PseudoMetricSpace F']
    {δ : ℝ} (hδ : 0 < δ) {X : Set E'} {T : Set F'} (h : EmbedsInto X T) :
    DeltaEmbedsInto δ X T := by
  rcases (embedsInto_def X T).mp h with ⟨f, hf⟩
  refine deltaEmbedsInto_iff.mpr ⟨f, hf.injective, fun x x' ↦ ?_⟩
  have hdist : dist (f x : F') (f x' : F') = dist (x : E') (x' : E') := hf.dist_eq x x'
  simpa [hdist] using hδ

/-- The empty set `δ`-embeds into every set for every `δ : ℝ`. -/
@[simp] theorem deltaEmbedsInto_empty (δ : ℝ) (T : Set F) :
    DeltaEmbedsInto δ (∅ : Set E) T :=
  deltaEmbedsInto_iff.mpr
    ⟨fun x ↦ False.elim x.2, fun x ↦ False.elim x.2, fun x ↦ False.elim x.2⟩

/-- Any subsingleton set `δ`-embeds into any nonempty set for any `0 < δ`. -/
theorem deltaEmbedsInto_of_subsingleton {δ : ℝ} {X : Set E} {T : Set F}
    (hX : X.Subsingleton) (hT : T.Nonempty) (hδ : 0 < δ) : DeltaEmbedsInto δ X T := by
  rcases hT with ⟨t₀, ht₀⟩
  refine deltaEmbedsInto_iff.mpr ⟨fun _ ↦ ⟨t₀, ht₀⟩, fun x x' _ ↦ ?_, fun x x' ↦ ?_⟩
  · exact Subtype.ext (hX x.2 x'.2)
  · have hxx' : (x : E) = (x' : E) := hX x.2 x'.2
    simpa [hxx'] using hδ

/-- If `X` `δ`-embeds into a finite set `T`, then `X` is finite and `X.ncard ≤ T.ncard`. -/
theorem DeltaEmbedsInto.ncard_le {δ : ℝ} {X : Set E} {T : Set F}
    (hT : T.Finite) (h : DeltaEmbedsInto δ X T) : X.Finite ∧ X.ncard ≤ T.ncard := by
  rcases deltaEmbedsInto_iff.mp h with ⟨f, hf_inj, _⟩
  have hfinT : Finite T := hT.to_subtype
  have hfinX : Finite X := Finite.of_injective f hf_inj
  refine ⟨hfinX, ?_⟩
  rw [← Nat.card_coe_set_eq X, ← Nat.card_coe_set_eq T]
  exact Nat.card_le_card_of_injective f hf_inj

end AlmostEmbedding

/-! ### Section 2: Compiling Disproofs for the Unguarded 1D Lemma -/

section OneDimDisproofs

/-- Counterexample showing `2 ≤ n` cannot be omitted from the one-dimensional `δ`-embedding lemma:
for `X = {0, 1}`, `n₀ = 1`, `δ = 10`, and `n = 1`, all unguarded hypotheses hold, yet `n^3 = 1 < 2`
is not a valid regular polygon parameter and `X` does not `δ`-embed into any `1`-gon. -/
theorem not_deltaEmbedsInto_one_dim_at_one :
    let X : Set ℝ := {0, 1}
    let n₀ : ℕ := 1
    let δ : ℝ := 10
    let n : ℕ := 1
    0 < δ ∧ X.Finite ∧ 2 ≤ X.ncard ∧ 1 ≤ n₀ ∧ 1 ≤ n ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (n₀ : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ n₀) ∧
      2 * Real.pi * (n₀ : ℝ) ^ 3 * δ⁻¹ ≤ n ∧
      ¬ (2 ≤ n ^ 3) ∧
      ∀ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ r : ℝ),
        ¬ DeltaEmbedsInto δ X (Polygon.regular (n ^ 3) c r θ₀).vertexSet := by
  intro X n₀ δ n
  have hfin : X.Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have hcard : X.ncard = 2 := Set.ncard_pair (by norm_num : (0 : ℝ) ≠ 1)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  refine ⟨by norm_num [δ], hfin, by omega, by omega, by omega, ?_, ?_, by decide, ?_⟩
  · intro x hx x' hx' hne
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact absurd rfl hne
    · norm_num [n₀]
    · norm_num [n₀]
    · exact absurd rfl hne
  · norm_num [n₀, δ, n]
    linarith
  · intro c θ₀ r h_emb
    have hle : X.ncard ≤ (Polygon.regular (n ^ 3) c r θ₀).vertexSet.ncard :=
      (h_emb.ncard_le (Polygon.finite_vertexSet _)).2
    have hv : (Polygon.regular (n ^ 3) c r θ₀).vertexSet.ncard ≤ n ^ 3 :=
      ncard_regular_vertexSet_le (n ^ 3) c r θ₀
    have hn3 : n ^ 3 = 1 := by decide
    omega

/-- Counterexample showing `n₀ ≤ n` cannot be omitted from the one-dimensional `δ`-embedding lemma
even when `2 ≤ n`: for `X = {k / 3 | k < 10}`, `n₀ = 3`, `δ = 1000`, and `n = 2`, we have `2 ≤ n`
and `2π n₀^3 δ⁻¹ ≤ n`, yet `X.ncard = 10 > 8 = n^3`, so `X` does not `δ`-embed into any
`8`-gon. -/
theorem not_deltaEmbedsInto_one_dim_of_lt :
    let X : Set ℝ := (fun k : ℕ ↦ (k : ℝ) / 3) '' (Finset.range 10 : Set ℕ)
    let n₀ : ℕ := 3
    let δ : ℝ := 1000
    let n : ℕ := 2
    0 < δ ∧ X.Finite ∧ X.ncard = 10 ∧ 2 ≤ X.ncard ∧ 1 ≤ n₀ ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (n₀ : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ n₀) ∧
      2 ≤ n ∧ 2 * Real.pi * (n₀ : ℝ) ^ 3 * δ⁻¹ ≤ n ∧
      ∀ (c : EuclideanSpace ℝ (Fin 2)) (θ₀ r : ℝ),
        ¬ DeltaEmbedsInto δ X (Polygon.regular (n ^ 3) c r θ₀).vertexSet := by
  intro X n₀ δ n
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) / 3) := by
    intro a b hab
    have hcast : (a : ℝ) = b := by linarith
    exact Nat.cast_injective hcast
  have hfin : X.Finite := (Finset.range 10).finite_toSet.image _
  have hcard : X.ncard = 10 := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  refine ⟨by norm_num [δ], hfin, hcard, by omega, by omega, ?_, by omega, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩ x' ⟨b, hb, rfl⟩ hne
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hab : a ≠ b := fun h ↦ hne (congrArg (fun k : ℕ ↦ (k : ℝ) / 3) h)
    have hdiff : |(a : ℝ) / 3 - (b : ℝ) / 3| = |(a : ℝ) - b| / 3 := by
      rw [show (a : ℝ) / 3 - (b : ℝ) / 3 = ((a : ℝ) - b) / 3 by ring, abs_div]
      norm_num
    have h19 : (1 : ℝ) ≤ |(a : ℝ) - b| ∧ |(a : ℝ) - b| ≤ 9 := by
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have hlt' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
        have hle' : (b : ℝ) ≤ 9 := by exact_mod_cast (by omega : b ≤ 9)
        have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        rw [abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · have hlt' : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
        have hle' : (a : ℝ) ≤ 9 := by exact_mod_cast (by omega : a ≤ 9)
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        rw [abs_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩
    rw [hdiff]
    norm_num [n₀]
    exact ⟨by linarith, by linarith⟩
  · norm_num [n₀, δ, n]
    linarith
  · intro c θ₀ r h_emb
    have hle : X.ncard ≤ (Polygon.regular (n ^ 3) c r θ₀).vertexSet.ncard :=
      (h_emb.ncard_le (Polygon.finite_vertexSet _)).2
    have hv : (Polygon.regular (n ^ 3) c r θ₀).vertexSet.ncard ≤ n ^ 3 :=
      ncard_regular_vertexSet_le (n ^ 3) c r θ₀
    have hn3 : n ^ 3 = 8 := by decide
    omega

end OneDimDisproofs

/-! ### Section 3: Adjusted One-Dimensional Polygonal Approximation -/

section OneDimApproximation

/-- Any subset `X ⊆ ℝ` containing at least two distinct elements and satisfying a uniform
separation and diameter bound `n₀⁻¹ ≤ |x - x'| ≤ n₀` (with `1 ≤ n₀`) is automatically finite
with `2 ≤ X.ncard`. -/
theorem finite_and_two_le_of_sep_bound {X : Set ℝ} {n₀ : ℕ}
    (hX : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) (hn₀ : 1 ≤ n₀)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (n₀ : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ n₀) :
    X.Finite ∧ 2 ≤ X.ncard := by
  classical
  rcases hX with ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let S : Set ℤ := Set.Icc (-(n₀ : ℤ) ^ 2) ((n₀ : ℤ) ^ 2)
  have hS_fin : S.Finite := Set.finite_Icc _ _
  have hfinS : Finite S := hS_fin.to_subtype
  let φ : X → S := fun x ↦ ⟨⌊(x.1 - x₀) * n₀⌋, by
    have hx_bd : |x.1 - x₀| ≤ n₀ := by
      by_cases hxeq : x.1 = x₀
      · simp [hxeq]
      · exact (hsep x.1 x.2 x₀ hx₀ hxeq).2
    have h_abs := abs_le.mp hx_bd
    have h_mul_lo : -((n₀ : ℝ) ^ 2) ≤ (x.1 - x₀) * n₀ := by nlinarith
    have h_mul_hi : (x.1 - x₀) * n₀ ≤ (n₀ : ℝ) ^ 2 := by nlinarith
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    have hfl : ((⌊(x.1 - x₀) * n₀⌋ : ℤ) : ℝ) ≤ ((n₀ : ℤ) ^ 2 : ℤ) := by
      calc
        ((⌊(x.1 - x₀) * n₀⌋ : ℤ) : ℝ) ≤ (x.1 - x₀) * n₀ := Int.floor_le _
        _ ≤ (n₀ : ℝ) ^ 2 := h_mul_hi
        _ = (((n₀ : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; ring
    exact Int.cast_le.mp hfl⟩
  have hφ_inj : Function.Injective φ := by
    intro x x' h_eq
    by_contra hne
    have hne_val : (x : ℝ) ≠ (x' : ℝ) := fun h ↦ hne (Subtype.ext h)
    have h_sep := (hsep x.1 x.2 x'.1 x'.2 hne_val).1
    have h1 : 1 ≤ |(x.1 - x₀) * n₀ - (x'.1 - x₀) * n₀| := by
      rw [show (x.1 - x₀) * n₀ - (x'.1 - x₀) * n₀ = (x.1 - x') * n₀ by ring,
        abs_mul, abs_of_pos hn₀_pos]
      calc
        (1 : ℝ) = (n₀ : ℝ)⁻¹ * n₀ := (inv_mul_cancel₀ hn₀_pos.ne').symm
        _ ≤ |x.1 - x'| * n₀ := mul_le_mul_of_nonneg_right h_sep hn₀_pos.le
    have hfl_eq : ⌊(x.1 - x₀) * n₀⌋ = ⌊(x'.1 - x₀) * n₀⌋ := congrArg Subtype.val h_eq
    have hx_lo := Int.floor_le ((x.1 - x₀) * n₀)
    have hx_hi := Int.lt_floor_add_one ((x.1 - x₀) * n₀)
    have hx'_lo := Int.floor_le ((x'.1 - x₀) * n₀)
    have hx'_hi := Int.lt_floor_add_one ((x'.1 - x₀) * n₀)
    rw [hfl_eq] at hx_lo hx_hi
    have hlt1 : |(x.1 - x₀) * n₀ - (x'.1 - x₀) * n₀| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hfinX : X.Finite := Finite.of_injective φ hφ_inj
  have h1lt : 1 < X.ncard := (Set.one_lt_ncard_iff hfinX).mpr ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩
  exact ⟨hfinX, h1lt⟩

private lemma abs_sin_abs (u : ℝ) : |Real.sin (|u|)| = |Real.sin u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, Real.sin_neg, abs_neg]

private lemma regular_injective {m : ℕ} (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : r ≠ 0) (θ₀ : ℝ) : Function.Injective (Polygon.regular m c r θ₀) := by
  intro j k hjk
  by_contra hne
  have hm : 2 ≤ m := by
    have := j.isLt
    have := k.isLt
    omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hne_nat : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hne (Fin.ext h)
  have h1 : (1 : ℝ) ≤ |((k : ℝ) - j)| := by
    rcases Nat.lt_or_gt_of_ne hne_nat with h | h
    · have : (j : ℕ) + 1 ≤ (k : ℕ) := h
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (k : ℕ) + 1 ≤ (j : ℕ) := h
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hlt_m : |((k : ℝ) - j)| < m := by
    have hj : (j : ℝ) < m := by exact_mod_cast j.isLt
    have hk : (k : ℝ) < m := by exact_mod_cast k.isLt
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let θ : ℝ := Real.pi * ((k : ℝ) - j) / m
  have hθ_abs : |θ| = Real.pi * |((k : ℝ) - j)| / m := by
    simp only [θ, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
  have hθ_pos : 0 < |θ| := by
    rw [hθ_abs]
    positivity
  have hθ_lt_pi : |θ| < Real.pi := by
    rw [hθ_abs, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < |Real.sin θ| := by
    rw [← abs_sin_abs]
    exact lt_of_lt_of_le (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi) (le_abs_self _)
  have hdist_pos : 0 < dist (Polygon.regular m c r θ₀ j) (Polygon.regular m c r θ₀ k) := by
    rw [dist_regular_vertices]
    have hr_pos : 0 < |r| := abs_pos.mpr hr
    positivity
  rw [hjk, dist_self] at hdist_pos
  exact lt_irrefl 0 hdist_pos

private lemma sq_sub_sin_sq_le_cube {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    |Real.sin t ^ 2 - t ^ 2| ≤ t ^ 3 := by
  have hfac : |Real.sin t ^ 2 - t ^ 2| = |t - Real.sin t| * |t + Real.sin t| := by
    rw [show Real.sin t ^ 2 - t ^ 2 = -((t - Real.sin t) * (t + Real.sin t)) by ring,
      abs_neg, abs_mul]
  have h1 : |t - Real.sin t| ≤ t ^ 3 / 6 := by
    simpa [abs_of_nonneg ht0] using Real.abs_sub_sin_le t
  have h2 : |t + Real.sin t| ≤ 2 * t := by
    calc
      |t + Real.sin t| ≤ |t| + |Real.sin t| := abs_add_le t (Real.sin t)
      _ ≤ |t| + |t| := add_le_add le_rfl Real.abs_sin_le_abs
      _ = 2 * t := by rw [abs_of_nonneg ht0]; ring
  calc
    |Real.sin t ^ 2 - t ^ 2| = |t - Real.sin t| * |t + Real.sin t| := hfac
    _ ≤ (t ^ 3 / 6) * (2 * t) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (t / 3) * t ^ 3 := by ring
    _ ≤ 1 * t ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ 3 := one_mul _

private lemma one_dim_grid_sq_dist_err {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn2 : 2 ≤ n)
    {u u' y y' : ℝ} (huy : 0 ≤ u - y ∧ u - y < (n₀ : ℝ) / (n : ℝ) ^ 2)
    (huy' : 0 ≤ u' - y' ∧ u' - y' < (n₀ : ℝ) / (n : ℝ) ^ 2)
    (hy : 0 ≤ y ∧ y ≤ n₀) (hy' : 0 ≤ y' ∧ y' ≤ n₀) (hu : |u - u'| ≤ n₀) :
    |(y - y') ^ 2 - (u - u') ^ 2| < (n₀ : ℝ) ^ 2 / n := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdiff_approx : |(y - y') - (u - u')| < (n₀ : ℝ) / (n : ℝ) ^ 2 := by
    have heq : (y - y') - (u - u') = (u' - y') - (u - y) := by ring
    rw [heq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsum_bound : |(y - y') + (u - u')| ≤ 2 * (n₀ : ℝ) := by
    have hy_diff : |y - y'| ≤ n₀ := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(y - y') + (u - u')| ≤ |y - y'| + |u - u'| := abs_add_le _ _
      _ ≤ n₀ + n₀ := add_le_add hy_diff hu
      _ = 2 * (n₀ : ℝ) := by ring
  have hprod : |(y - y') ^ 2 - (u - u') ^ 2| < 2 * (n₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    calc
      |(y - y') ^ 2 - (u - u') ^ 2|
          = |(y - y') - (u - u')| * |(y - y') + (u - u')| := by
            rw [show (y - y') ^ 2 - (u - u') ^ 2 =
              ((y - y') - (u - u')) * ((y - y') + (u - u')) by ring, abs_mul]
      _ ≤ |(y - y') - (u - u')| * (2 * (n₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound (abs_nonneg _)
      _ < ((n₀ : ℝ) / (n : ℝ) ^ 2) * (2 * (n₀ : ℝ)) :=
        mul_lt_mul_of_pos_right hdiff_approx (by positivity)
      _ = 2 * (n₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hstep : 2 * (n₀ : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ 2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have hmul : 2 * ((n₀ : ℝ) ^ 2 * n) ≤ (n : ℝ) * ((n₀ : ℝ) ^ 2 * n) :=
      mul_le_mul_of_nonneg_right hn2_r (by positivity)
    linarith
  exact hprod.trans_le hstep

private lemma regular_chord_sq_dist_err {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn2 : 2 ≤ n)
    {j j' : ℕ} (hj : j ≤ n ^ 2) (hj' : j' ≤ n ^ 2) :
    let m := n ^ 3
    let r := (n₀ : ℝ) * n / (2 * Real.pi)
    let hj_lt : j < m := lt_of_le_of_lt hj (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 3))
    let hj'_lt : j' < m := lt_of_le_of_lt hj' (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 3))
    let y : ℝ := (j : ℝ) * (n₀ : ℝ) / (n : ℝ) ^ 2
    let y' : ℝ := (j' : ℝ) * (n₀ : ℝ) / (n : ℝ) ^ 2
    |dist (Polygon.regular m 0 r 0 ⟨j, hj_lt⟩) (Polygon.regular m 0 r 0 ⟨j', hj'_lt⟩) ^ 2 -
        (y - y') ^ 2| ≤ Real.pi * (n₀ : ℝ) ^ 2 / n := by
  intro m r hj_lt hj'_lt y y'
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : 0 < r := by positivity
  have hy_diff_bound : |y - y'| ≤ n₀ := by
    have hj_r : (j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hj
    have hj'_r : (j' : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hj'
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy'0 : 0 ≤ y' := by dsimp [y']; positivity
    have hy_le : y ≤ n₀ := by
      calc
        y = (j : ℝ) * ((n₀ : ℝ) / (n : ℝ) ^ 2) := by dsimp [y]; ring
        _ ≤ (n : ℝ) ^ 2 * ((n₀ : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hj_r (by positivity)
        _ = n₀ := by field_simp
    have hy'_le : y' ≤ n₀ := by
      calc
        y' = (j' : ℝ) * ((n₀ : ℝ) / (n : ℝ) ^ 2) := by dsimp [y']; ring
        _ ≤ (n : ℝ) ^ 2 * ((n₀ : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hj'_r (by positivity)
        _ = n₀ := by field_simp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist_f : dist (Polygon.regular m 0 r 0 ⟨j, hj_lt⟩)
      (Polygon.regular m 0 r 0 ⟨j', hj'_lt⟩) = 2 * r * |Real.sin ((y' - y) / (2 * r))| := by
    rw [dist_regular_vertices, abs_of_pos hr_pos]
    congr 2
    have hm_cast : (m : ℝ) = (n : ℝ) ^ 3 := by dsimp [m]; push_cast; ring
    dsimp [y, y', r]
    rw [hm_cast]
    field_simp
  let t : ℝ := |y - y'| / (2 * r)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht3 : t ≤ 3 := by
    have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc
      t ≤ (n₀ : ℝ) / (2 * r) := div_le_div_of_nonneg_right hy_diff_bound (by positivity)
      _ = Real.pi / n := by dsimp [r]; field_simp
      _ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn2_r
      _ ≤ 3 := by linarith
  have hsin_t : |Real.sin ((y' - y) / (2 * r))| = |Real.sin t| := by
    rw [← abs_sin_abs ((y' - y) / (2 * r))]
    congr 2
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), abs_sub_comm]
  have hsq_eq : dist (Polygon.regular m 0 r 0 ⟨j, hj_lt⟩)
      (Polygon.regular m 0 r 0 ⟨j', hj'_lt⟩) ^ 2 - (y - y') ^ 2 =
      (2 * r) ^ 2 * (Real.sin t ^ 2 - t ^ 2) := by
    rw [hdist_f, hsin_t, mul_pow, sq_abs]
    have ht_sq : (2 * r) ^ 2 * t ^ 2 = (y - y') ^ 2 := by
      dsimp [t]
      rw [div_pow, sq_abs]
      field_simp
    linarith
  calc
    |dist (Polygon.regular m 0 r 0 ⟨j, hj_lt⟩) (Polygon.regular m 0 r 0 ⟨j', hj'_lt⟩) ^ 2 -
        (y - y') ^ 2|
        = (2 * r) ^ 2 * |Real.sin t ^ 2 - t ^ 2| := by
          rw [hsq_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ (2 * r) ^ 2 * t ^ 3 :=
      mul_le_mul_of_nonneg_left (sq_sub_sin_sq_le_cube ht0 ht3) (sq_nonneg _)
    _ = |y - y'| ^ 3 / (2 * r) := by dsimp [t]; field_simp
    _ ≤ (n₀ : ℝ) ^ 3 / (2 * r) := by gcongr
    _ = Real.pi * (n₀ : ℝ) ^ 2 / n := by dsimp [r]; field_simp

private lemma one_dim_grid_injective {X : Set ℝ} {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn₀_le : n₀ ≤ n)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (n₀ : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ n₀)
    (x_min : ℝ) {j : X → ℕ}
    (hj_cast : ∀ x : X, ((j x : ℕ) : ℤ) = ⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋) :
    Function.Injective j := by
  intro x x' h_eq
  by_contra hne_x
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have h_sep := (hsep x.1 x.2 x'.1 x'.2 (fun h ↦ hne_x (Subtype.ext h))).1
  have hn_ge_n0 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn₀_le
  have h1 : 1 ≤ |(x.1 - x_min) * (n : ℝ) ^ 2 / n₀ -
      (x'.1 - x_min) * (n : ℝ) ^ 2 / n₀| := by
    rw [show (x.1 - x_min) * (n : ℝ) ^ 2 / n₀ - (x'.1 - x_min) * (n : ℝ) ^ 2 / n₀ =
        (x.1 - x'.1) * ((n : ℝ) ^ 2 / n₀) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 / n₀)]
    calc
      (1 : ℝ) ≤ ((n : ℝ) / n₀) ^ 2 := by
        have hratio : 1 ≤ (n : ℝ) / n₀ := (one_le_div hn₀_pos).mpr hn_ge_n0
        nlinarith
      _ = (n₀ : ℝ)⁻¹ * ((n : ℝ) ^ 2 / n₀) := by ring
      _ ≤ |x.1 - x'.1| * ((n : ℝ) ^ 2 / n₀) :=
        mul_le_mul_of_nonneg_right h_sep (by positivity)
  have hfl_eq : ⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋ =
      ⌊(x'.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋ := by rw [← hj_cast x, ← hj_cast x', h_eq]
  have hx_lo := Int.floor_le ((x.1 - x_min) * (n : ℝ) ^ 2 / n₀)
  have hx_hi := Int.lt_floor_add_one ((x.1 - x_min) * (n : ℝ) ^ 2 / n₀)
  have hx'_lo := Int.floor_le ((x'.1 - x_min) * (n : ℝ) ^ 2 / n₀)
  have hx'_hi := Int.lt_floor_add_one ((x'.1 - x_min) * (n : ℝ) ^ 2 / n₀)
  rw [hfl_eq] at hx_lo hx_hi
  have hlt1 : |(x.1 - x_min) * (n : ℝ) ^ 2 / n₀ -
      (x'.1 - x_min) * (n : ℝ) ^ 2 / n₀| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Repaired one-dimensional polygonal approximation lemma: if `0 < δ`, `X ⊂ ℝ` has `2 ≤ X.ncard`
and satisfies `n₀⁻¹ ≤ |x - x'| ≤ n₀` for all distinct `x, x' ∈ X` (`1 ≤ n₀`), and `n : ℕ`
satisfies `2 ≤ n`, `n₀ ≤ n`, and `2π n₀^3 δ⁻¹ ≤ n`, then `modelRegularPolygon (n ^ 3) r` with
`r = n₀ * n / (2π)` is a regular `(n ^ 3)`-gon into which `X` `δ`-embeds. -/
theorem deltaEmbedsInto_regularPolygon_one_dim
    {δ : ℝ} (hδ : 0 < δ) {X : Set ℝ} (hX : 2 ≤ X.ncard)
    {n₀ n : ℕ} (hn₀ : 1 ≤ n₀)
    (hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (n₀ : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ n₀)
    (hn2 : 2 ≤ n) (hn₀_le : n₀ ≤ n)
    (hn_bound : 2 * Real.pi * (n₀ : ℝ) ^ 3 * δ⁻¹ ≤ n) :
    let m := n ^ 3
    let r := (n₀ : ℝ) * n / (2 * Real.pi)
    IsRegularPolygonSet m r (modelRegularPolygon m r) ∧
      DeltaEmbedsInto δ X (modelRegularPolygon m r) := by
  classical
  intro m r
  have hm2 : 2 ≤ m := hn2.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : 0 < r := by positivity
  refine ⟨isRegularPolygonSet_modelRegularPolygon hm2 hr_pos, ?_⟩
  have hfin : X.Finite := Set.finite_of_ncard_pos (by omega)
  have hne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let S : Finset ℝ := hfin.toFinset
  have hS_ne : S.Nonempty := let ⟨x, hx⟩ := hne; ⟨x, hfin.mem_toFinset.mpr hx⟩
  let x_min : ℝ := S.min' hS_ne
  have hx_min_mem : x_min ∈ X := hfin.mem_toFinset.mp (Finset.min'_mem S hS_ne)
  have hu_bounds : ∀ x ∈ X, 0 ≤ x - x_min ∧ x - x_min ≤ n₀ := by
    intro x hx
    refine ⟨sub_nonneg.mpr (Finset.min'_le S x (hfin.mem_toFinset.mpr hx)), ?_⟩
    by_cases hxeq : x = x_min
    · subst hxeq; simp [hn₀_pos.le]
    · exact (le_abs_self _).trans (hsep x hx x_min hx_min_mem hxeq).2
  let j : X → ℕ := fun x ↦ Int.toNat ⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋
  have hj_cast : ∀ x : X, ((j x : ℕ) : ℤ) = ⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋ := fun x ↦
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by have := (hu_bounds x.1 x.2).1; positivity))
  have hj_le : ∀ x : X, j x ≤ n ^ 2 := fun x ↦ by
    have hux := (hu_bounds x.1 x.2).2
    have hdiv : (x.1 - x_min) * (n : ℝ) ^ 2 / n₀ ≤ (n : ℝ) ^ 2 := by
      calc
        (x.1 - x_min) * (n : ℝ) ^ 2 / n₀ ≤ (n₀ : ℝ) * (n : ℝ) ^ 2 / n₀ := by gcongr
        _ = (n : ℝ) ^ 2 := by field_simp
    have hfl : ((⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋ : ℤ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      calc
        ((⌊(x.1 - x_min) * (n : ℝ) ^ 2 / n₀⌋ : ℤ) : ℝ) ≤
            (x.1 - x_min) * (n : ℝ) ^ 2 / n₀ := Int.floor_le _
        _ ≤ (n : ℝ) ^ 2 := hdiv
        _ = ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact Int.ofNat_le.mp (hj_cast x ▸ Int.cast_le.mp hfl)
  have hj_lt : ∀ x : X, j x < m := fun x ↦
    lt_of_le_of_lt (hj_le x) (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 3))
  have hj_inj : Function.Injective j :=
    one_dim_grid_injective hn₀ hn₀_le hsep x_min hj_cast
  let f : X → modelRegularPolygon m r := fun x ↦
    ⟨Polygon.regular m 0 r 0 ⟨j x, hj_lt x⟩,
      mem_modelRegularPolygon_iff.mpr ⟨⟨j x, hj_lt x⟩, rfl⟩⟩
  refine deltaEmbedsInto_iff.mpr ⟨f, ?_, fun x x' ↦ ?_⟩
  · intro x x' h_eq
    exact hj_inj (congrArg Fin.val (regular_injective 0 hr_pos.ne' 0 (congrArg Subtype.val h_eq)))
  · by_cases hxx' : x = x'
    · subst hxx'; simpa using hδ
    · let y : X → ℝ := fun z ↦ (j z : ℝ) * (n₀ : ℝ) / (n : ℝ) ^ 2
      have hy_bd : ∀ z : X, 0 ≤ y z ∧ y z ≤ n₀ := fun z ↦ by
        have hle_r : (j z : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hj_le z
        refine ⟨by dsimp [y]; positivity, ?_⟩
        calc
          y z = (j z : ℝ) * ((n₀ : ℝ) / (n : ℝ) ^ 2) := by dsimp [y]; ring
          _ ≤ (n : ℝ) ^ 2 * ((n₀ : ℝ) / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hle_r (by positivity)
          _ = n₀ := by field_simp
      have hy_ap : ∀ z : X,
          0 ≤ (z.1 - x_min) - y z ∧ (z.1 - x_min) - y z < (n₀ : ℝ) / (n : ℝ) ^ 2 := fun z ↦ by
        have hfl_lo : (j z : ℝ) ≤ (z.1 - x_min) * (n : ℝ) ^ 2 / n₀ := by
          have h := Int.floor_le ((z.1 - x_min) * (n : ℝ) ^ 2 / n₀)
          rw [← hj_cast z] at h; exact_mod_cast h
        have hfl_hi : (z.1 - x_min) * (n : ℝ) ^ 2 / n₀ < (j z : ℝ) + 1 := by
          have h := Int.lt_floor_add_one ((z.1 - x_min) * (n : ℝ) ^ 2 / n₀)
          rw [← hj_cast z] at h; exact_mod_cast h
        have hscale_pos : (0 : ℝ) < (n₀ : ℝ) / (n : ℝ) ^ 2 := by positivity
        have h1 : y z ≤ z.1 - x_min := by
          calc
            y z = (j z : ℝ) * ((n₀ : ℝ) / (n : ℝ) ^ 2) := by dsimp [y]; ring
            _ ≤ ((z.1 - x_min) * (n : ℝ) ^ 2 / n₀) * ((n₀ : ℝ) / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hfl_lo hscale_pos.le
            _ = z.1 - x_min := by field_simp
        have h2 : z.1 - x_min < y z + (n₀ : ℝ) / (n : ℝ) ^ 2 := by
          calc
            z.1 - x_min = ((z.1 - x_min) * (n : ℝ) ^ 2 / n₀) * ((n₀ : ℝ) / (n : ℝ) ^ 2) := by
              field_simp
            _ < ((j z : ℝ) + 1) * ((n₀ : ℝ) / (n : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_right hfl_hi hscale_pos
            _ = y z + (n₀ : ℝ) / (n : ℝ) ^ 2 := by dsimp [y]; ring
        exact ⟨sub_nonneg.mpr h1, by linarith⟩
      have hu_eq : (x.1 - x_min) - (x'.1 - x_min) = x.1 - x'.1 := by ring
      have hu_bd : |(x.1 - x_min) - (x'.1 - x_min)| ≤ n₀ := by
        rw [hu_eq]
        exact (hsep x.1 x.2 x'.1 x'.2 (fun h ↦ hxx' (Subtype.ext h))).2
      have herr1 : |(y x - y x') ^ 2 - (x.1 - x'.1) ^ 2| < (n₀ : ℝ) ^ 2 / n := by
        simpa [hu_eq] using one_dim_grid_sq_dist_err hn₀ hn2 (hy_ap x) (hy_ap x')
          (hy_bd x) (hy_bd x') hu_bd
      have herr2 : |dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
          (y x - y x') ^ 2| ≤ Real.pi * (n₀ : ℝ) ^ 2 / n :=
        regular_chord_sq_dist_err hn₀ hn2 (hj_le x) (hj_le x')
      rw [Real.dist_eq, sq_abs]
      have htri : |dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
          (x.1 - x'.1) ^ 2| < (Real.pi + 1) * ((n₀ : ℝ) ^ 2 / n) := by
        calc
          |dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
              (x.1 - x'.1) ^ 2|
              = |(dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
                    (y x - y x') ^ 2) +
                  ((y x - y x') ^ 2 - (x.1 - x'.1) ^ 2)| := by ring_nf
          _ ≤ |dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
                  (y x - y x') ^ 2| +
                |(y x - y x') ^ 2 - (x.1 - x'.1) ^ 2| := abs_add_le _ _
          _ < Real.pi * (n₀ : ℝ) ^ 2 / n + (n₀ : ℝ) ^ 2 / n := add_lt_add_of_le_of_lt herr2 herr1
          _ = (Real.pi + 1) * ((n₀ : ℝ) ^ 2 / n) := by ring
      have h1_lt_pi : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
      have hn₀_sq_le_cube : (n₀ : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ 3 := by
        have hn₀_1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
        nlinarith
      have hdelta : 2 * Real.pi * (n₀ : ℝ) ^ 3 / n ≤ δ := by
        have hmul : 2 * Real.pi * (n₀ : ℝ) ^ 3 ≤ n * δ := by
          have := mul_le_mul_of_nonneg_right hn_bound hδ.le
          rwa [mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one] at this
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
      calc
        |dist (f x : EuclideanSpace ℝ (Fin 2)) (f x' : EuclideanSpace ℝ (Fin 2)) ^ 2 -
            (x.1 - x'.1) ^ 2| < (Real.pi + 1) * ((n₀ : ℝ) ^ 2 / n) := htri
        _ < (2 * Real.pi) * ((n₀ : ℝ) ^ 2 / n) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = 2 * Real.pi * (n₀ : ℝ) ^ 2 / n := by ring
        _ ≤ 2 * Real.pi * (n₀ : ℝ) ^ 3 / n := by gcongr
        _ ≤ δ := hdelta

end OneDimApproximation

/-! ### Section 4: Density of Regular Polygonal Tori (Proposition 3.6) -/

section ToriDense

/-- Every finite subset `X ⊆ ℝ^k` `δ`-embeds into a canonical `(m, r)`-regular polygonal torus
`modelMRRegularTorus k m r` with `m ≥ 2` and `r > 0`, for any `δ > 0`. -/
theorem deltaEmbedsInto_modelMRRegularTorus (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Set (EuclideanSpace ℝ (Fin k))) (hX : X.Finite) :
    ∃ m ≥ 2, ∃ r > 0, DeltaEmbedsInto δ X (modelMRRegularTorus k m r) := by
  classical
  by_cases hsub : X.Subsingleton
  · exact ⟨2, le_rfl, 1, zero_lt_one,
      deltaEmbedsInto_of_subsingleton hsub (modelMRRegularTorus_nonempty k (by omega) 1) hδ⟩
  · have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hsub fun x _ y _ ↦ PiLp.ext fun i ↦ i.elim0
    have hk_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hnot_sub : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
      by_contra h
      push Not at h
      exact hsub h
    let S : Finset (EuclideanSpace ℝ (Fin k)) := hX.toFinset
    let triples := (Finset.univ ×ˢ (S ×ˢ S)).filter
      (fun p : Fin k × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        p.2.1 p.1 ≠ p.2.2 p.1)
    have htriples_ne : triples.Nonempty := by
      rcases hnot_sub with ⟨x, hx, y, hy, hxy⟩
      have hcoord : ∃ i : Fin k, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (PiLp.ext h)
      rcases hcoord with ⟨i, hi⟩
      refine ⟨(i, x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i, Finset.mem_product.mpr
          ⟨hX.mem_toFinset.mpr hx, hX.mem_toFinset.mpr hy⟩⟩, hi⟩⟩
    let M : ℝ := triples.sup' htriples_ne
      (fun p ↦ max |p.2.1 p.1 - p.2.2 p.1| |p.2.1 p.1 - p.2.2 p.1|⁻¹)
    let n₀ : ℕ := max 1 (Nat.ceil M)
    have hn₀ : 1 ≤ n₀ := le_max_left 1 _
    have hM_le_n0 : M ≤ n₀ := by
      have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      have h2 : (Nat.ceil M : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil M)
      exact h1.trans h2
    have hsep_all : ∀ i : Fin k, ∀ x ∈ X, ∀ x' ∈ X, x i ≠ x' i →
        (n₀ : ℝ)⁻¹ ≤ |x i - x' i| ∧ |x i - x' i| ≤ n₀ := by
      intro i x hx x' hx' hne
      have hp : (i, x, x') ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i, Finset.mem_product.mpr
          ⟨hX.mem_toFinset.mpr hx, hX.mem_toFinset.mpr hx'⟩⟩, hne⟩
      have hleM := Finset.le_sup'
        (fun p : Fin k × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          max |p.2.1 p.1 - p.2.2 p.1| |p.2.1 p.1 - p.2.2 p.1|⁻¹) hp
      have hmax_le : max |x i - x' i| |x i - x' i|⁻¹ ≤ (n₀ : ℝ) := hleM.trans hM_le_n0
      have hd_pos : 0 < |x i - x' i| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have h_upper : |x i - x' i| ≤ n₀ := (le_max_left _ _).trans hmax_le
      have h_inv : |x i - x' i|⁻¹ ≤ n₀ := (le_max_right _ _).trans hmax_le
      have h_lower : (n₀ : ℝ)⁻¹ ≤ |x i - x' i| := by
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hd_pos) h_inv
      exact ⟨h_lower, h_upper⟩
    let δ₁ : ℝ := δ / k
    have hδ₁ : 0 < δ₁ := div_pos hδ hk_r
    let n : ℕ := max 2 (max n₀ (Nat.ceil (2 * Real.pi * (n₀ : ℝ) ^ 3 * δ₁⁻¹)))
    have hn2 : 2 ≤ n := le_max_left 2 _
    have hn₀_le : n₀ ≤ n := (le_max_left n₀ _).trans (le_max_right 2 _)
    have hn_bound : 2 * Real.pi * (n₀ : ℝ) ^ 3 * δ₁⁻¹ ≤ n := by
      have h1 : 2 * Real.pi * (n₀ : ℝ) ^ 3 * δ₁⁻¹ ≤
          (Nat.ceil (2 * Real.pi * (n₀ : ℝ) ^ 3 * δ₁⁻¹) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * Real.pi * (n₀ : ℝ) ^ 3 * δ₁⁻¹) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr ((le_max_right n₀ _).trans (le_max_right 2 _))
      exact h1.trans h2
    let m : ℕ := n ^ 3
    let r : ℝ := (n₀ : ℝ) * n / (2 * Real.pi)
    have hm2 : 2 ≤ m := hn2.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
    have hr_pos : 0 < r := by positivity
    let X_i : Fin k → Set ℝ := fun i ↦ (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) '' X
    have hcoord_emb : ∀ i : Fin k, DeltaEmbedsInto δ₁ (X_i i) (modelRegularPolygon m r) := by
      intro i
      by_cases hcard : 2 ≤ (X_i i).ncard
      · have hsep_i : ∀ a ∈ X_i i, ∀ b ∈ X_i i, a ≠ b →
            (n₀ : ℝ)⁻¹ ≤ |a - b| ∧ |a - b| ≤ n₀ := by
          rintro a ⟨x, hx, rfl⟩ b ⟨x', hx', rfl⟩ hab
          exact hsep_all i x hx x' hx' hab
        exact (deltaEmbedsInto_regularPolygon_one_dim hδ₁ hcard hn₀ hsep_i hn2 hn₀_le hn_bound).2
      · have hXi_fin : (X_i i).Finite := hX.image _
        have hXi_le1 : (X_i i).ncard ≤ 1 := by omega
        have hXi_sub : (X_i i).Subsingleton := fun _ ha _ hb ↦
          (Set.ncard_le_one_iff hXi_fin).mp hXi_le1 ha hb
        have hT_ne : (modelRegularPolygon m r).Nonempty :=
          ⟨Polygon.regular m 0 r 0 ⟨0, by omega⟩,
            mem_modelRegularPolygon_iff.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
        exact deltaEmbedsInto_of_subsingleton hXi_sub hT_ne hδ₁
    choose f hf using fun i ↦ deltaEmbedsInto_iff.mp (hcoord_emb i)
    let coord : ∀ i : Fin k, X → X_i i := fun i x ↦ ⟨x.1 i, Set.mem_image_of_mem _ x.2⟩
    let gVec : X → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦ (f i (coord i x) : EuclideanSpace ℝ (Fin 2)))
    let g : X → modelMRRegularTorus k m r := fun x ↦
      ⟨blockTwoEquiv k (gVec x), mem_modelMRRegularTorus_iff.mpr fun i ↦ by
        simp [gVec]⟩
    refine ⟨m, hm2, r, hr_pos, deltaEmbedsInto_iff.mpr ⟨g, ?_, fun x x' ↦ ?_⟩⟩
    · intro x x' h_eq
      have hblk : blockTwoEquiv k (gVec x) = blockTwoEquiv k (gVec x') :=
        congrArg Subtype.val h_eq
      have hvec : gVec x = gVec x' := (blockTwoEquiv k).injective hblk
      refine Subtype.ext (PiLp.ext fun i ↦ ?_)
      have hfi : (f i (coord i x) : EuclideanSpace ℝ (Fin 2)) =
          (f i (coord i x') : EuclideanSpace ℝ (Fin 2)) :=
        congrArg (fun v : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ↦ v i) hvec
      have hcoord_eq : coord i x = coord i x' := (hf i).1 (Subtype.ext hfi)
      exact congrArg Subtype.val hcoord_eq
    · have hdist_g : dist (g x : EuclideanSpace ℝ (Fin (2 * k)))
          (g x' : EuclideanSpace ℝ (Fin (2 * k))) ^ 2 =
          ∑ i : Fin k, dist (f i (coord i x) : EuclideanSpace ℝ (Fin 2))
            (f i (coord i x') : EuclideanSpace ℝ (Fin 2)) ^ 2 := by
        change dist (blockTwoEquiv k (gVec x)) (blockTwoEquiv k (gVec x')) ^ 2 = _
        rw [dist_sq_blockTwoEquiv]
      have hdist_x : dist (x : EuclideanSpace ℝ (Fin k)) (x' : EuclideanSpace ℝ (Fin k)) ^ 2 =
          ∑ i : Fin k, dist (x.1 i) (x'.1 i) ^ 2 := by
        rw [PiLp.dist_sq_eq_of_L2]
      rw [hdist_g, hdist_x, ← Finset.sum_sub_distrib]
      have h_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      calc
        |∑ i : Fin k, (dist (f i (coord i x) : EuclideanSpace ℝ (Fin 2))
            (f i (coord i x') : EuclideanSpace ℝ (Fin 2)) ^ 2 - dist (x.1 i) (x'.1 i) ^ 2)|
            ≤ ∑ i : Fin k, |dist (f i (coord i x) : EuclideanSpace ℝ (Fin 2))
                (f i (coord i x') : EuclideanSpace ℝ (Fin 2)) ^ 2 -
              dist (x.1 i) (x'.1 i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin k, δ₁ := Finset.sum_lt_sum_of_nonempty h_ne fun i _ ↦
            (hf i).2 (coord i x) (coord i x')
        _ = (k : ℝ) * (δ / k) := by simp [δ₁]
        _ = δ := mul_div_cancel₀ δ hk_r.ne'

/-- Every finite subset `X ⊆ ℝ^k` (for `1 ≤ k`) `δ`-embeds into an `(m, r)`-regular polygonal
torus `T ⊆ ℝ^{2k}` (`m ≥ 2`, `r > 0`) for any `δ > 0`. -/
theorem finite_deltaEmbedsInto_mrRegularPolygonalTorus {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (X : Set (EuclideanSpace ℝ (Fin k))) (hX : X.Finite) :
    ∃ m ≥ 2, ∃ r > 0, ∃ T : Set (EuclideanSpace ℝ (Fin (2 * k))),
      IsMRRegularPolygonalTorus m r T ∧ DeltaEmbedsInto δ X T := by
  obtain ⟨m, hm, r, hr, h_emb⟩ := deltaEmbedsInto_modelMRRegularTorus k hδ X hX
  exact ⟨m, hm, r, hr, modelMRRegularTorus k m r,
    isMRRegularPolygonalTorus_modelMRRegularTorus hk hm hr, h_emb⟩

end ToriDense

/-! ### Section 5: Non-Vacuity Sanity-Check Witnesses -/

section Benchmarks

/-- Non-degenerate one-dimensional witness: `X = {0, 1} ⊂ ℝ` satisfies all repaired hypotheses for
`n₀ = 1`, `δ = 1`, `n = 8` and `1`-embeds into `modelRegularPolygon (8 ^ 3) (8 / (2π))`. -/
theorem deltaEmbedsInto_one_dim_witness :
    let X : Set ℝ := {0, 1}
    let m : ℕ := 8 ^ 3
    let r : ℝ := (1 : ℕ) * (8 : ℕ) / (2 * Real.pi)
    IsRegularPolygonSet m r (modelRegularPolygon m r) ∧
      DeltaEmbedsInto 1 X (modelRegularPolygon m r) := by
  intro X m r
  have hX : 2 ≤ X.ncard := by rw [Set.ncard_pair (by norm_num : (0 : ℝ) ≠ 1)]
  have hsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
      ((1 : ℕ) : ℝ)⁻¹ ≤ |x - x'| ∧ |x - x'| ≤ ((1 : ℕ) : ℝ) := by
    intro x hx x' hx' hne
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  have hbound : 2 * Real.pi * ((1 : ℕ) : ℝ) ^ 3 * (1 : ℝ)⁻¹ ≤ (8 : ℕ) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    norm_num
    linarith
  exact deltaEmbedsInto_regularPolygon_one_dim one_pos hX le_rfl hsep (by omega) (by omega) hbound

/-- Non-degenerate higher-dimensional witness: the `3`-point unit regular simplex in `ℝ³`
`(1 / 10)`-embeds into an `(m, r)`-regular polygonal torus in `ℝ^6`. -/
theorem finite_deltaEmbedsInto_mrRegularPolygonalTorus_witness :
    ∃ m ≥ 2, ∃ r > 0, ∃ T : Set (EuclideanSpace ℝ (Fin (2 * 3))),
      IsMRRegularPolygonalTorus m r T ∧
        DeltaEmbedsInto (1 / 10) (standardRegularSimplexSet 3 1) T :=
  finite_deltaEmbedsInto_mrRegularPolygonalTorus (by omega : 1 ≤ 3) (by norm_num)
    (standardRegularSimplexSet 3 1)
    (isRegularSimplexSet_standardRegularSimplexSet 3 zero_lt_one).isSimplexSet.finite

end Benchmarks

end Papers.arxiv_2105_07689
