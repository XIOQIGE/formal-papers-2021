module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Mathews, Cameron Crowe, Rami Vanguri,
   Margaret Callahan, Travis Hollmann, Saad Nadeem, "An exact test for significance of clusters
   in binary data", arXiv:2109.13876, https://arxiv.org/abs/2109.13876. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Tactic.FinCases

/-!
# Binary Matrix Configurations and Signatures

This module formalizes the setup and binary matrix configuration spaces from Sections 2.1 and 2.2
of Mathews, Crowe, Vanguri, Callahan, Hollmann, and Nadeem,
*An exact test for significance of clusters in binary data* (`arXiv:2109.13876`).

## Main declarations

- **Section 2.1 (Setup)**:
  - `restrictCols`, `restrictColsFinset`: restriction of an `N × K` binary matrix to `k`
    selected feature columns or a feature subset `F`.
  - `colSums`: column marginal counts of a binary matrix.
  - `displayingSamples`, `signatureSamples`, `incidenceStat`: the set of samples positive across
    all columns of a matrix or across a feature subset `F`, and its cardinality (the incidence
    statistic).
  - `Signature`, `Signature.ofMatrix`, `Signature.incidence`: bundled signature structure `(F, S)`
    recording a feature subset and the samples displaying it, together with a concrete `4 × 3`
    binary matrix instantiation (`exampleMatrix4x3`, `exampleSignature4x3`).
- **Section 2.2 (Binary matrix configurations)**:
  - `featureMonomial`, `sampleMonomial`: multiplicity-free monomials in `ℤ[[t₁, ..., tₖ]]` and
    `ℤ[[s₁, ..., sₙ]]`, with coefficient formulas and injectivity.
  - `featureSubsetEquivBool`, `featureSubsetEquivMonomial`, `sampleSubsetEquivBool`,
    `sampleSubsetEquivMonomial`: explicit bijections identifying feature subsets with binary row
    vectors and multiplicity-free monomials (and symmetrically for sample subsets).
  - `rowSubsetsEquivMatrix`, `colSubsetsEquivMatrix`, `rowSubsetsEquivColSubsets`: bijections
    between row-subset tuples `(J₁, ..., Jₙ)`, column-subset tuples `(U₁, ..., Uₖ)`, and
    `n × k` binary matrices, with characterizations of column sums and empty incidence.
  - `fixedColSumsConfigs`, `configsWithIncidence`, `card_fixedColSumsConfigs`,
    `fixedColSumsConfigs_nonempty`: configuration spaces with prescribed column sums `v` and
    incidence `i`, together with the product-of-binomials enumeration formula.

## Source correspondence

- **Section 2.1**: Column restriction (`restrictCols`, `restrictColsFinset`), column sums `v`,
  sample set `S` displaying signature `F` (`signatureSamples`, `displayingSamples`), incidence
  statistic `I = |S|` (`incidenceStat`), and signature pairs `(F, S)` (`Signature`).
- **Section 2.2**: Three-way correspondence for `ℱ(k)` and `𝒮(n)` via subsets, binary tuples,
  and multiplicity-free monomials; configuration space `𝒞 ≅ (ℱ(k))ⁿ ≅ (𝒮(n))ᵏ`; enumeration
  of configurations with fixed column marginals.

## Formalization Notes

None in Sections 2.1–2.2.
-/

@[expose] public section

namespace Papers.arxiv_2109_13876

/-! ### Section 2.1: Setup -/

/-- Restrict an `N × K` binary matrix to `k` columns selected by an embedding `ι : Fin k ↪ Fin K`.
-/
def restrictCols {N K k : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) (ι : Fin k ↪ Fin K) :
    Matrix (Fin N) (Fin k) Bool :=
  Matrix.of fun s j ↦ Mbar s (ι j)

@[simp]
theorem restrictCols_apply {N K k : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (ι : Fin k ↪ Fin K) (s : Fin N) (j : Fin k) :
    restrictCols Mbar ι s j = Mbar s (ι j) :=
  rfl

@[simp]
theorem restrictCols_id {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) :
    restrictCols Mbar (Function.Embedding.refl (Fin K)) = Mbar :=
  rfl

theorem restrictCols_comp {N K k m : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (ι₁ : Fin k ↪ Fin K) (ι₂ : Fin m ↪ Fin k) :
    restrictCols (restrictCols Mbar ι₁) ι₂ = restrictCols Mbar (ι₂.trans ι₁) :=
  rfl

/-- Restrict an `N × K` binary matrix to the columns indexed by a finset `F : Finset (Fin K)`
in increasing index order. -/
def restrictColsFinset {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) (F : Finset (Fin K)) :
    Matrix (Fin N) (Fin F.card) Bool :=
  restrictCols Mbar (F.orderEmbOfFin rfl).toEmbedding

@[simp]
theorem restrictColsFinset_apply {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (s : Fin N) (j : Fin F.card) :
    restrictColsFinset Mbar F s j = Mbar s (F.orderEmbOfFin rfl j) :=
  rfl

/-- The vector of column sums `v = (v₁, ..., vₖ)` of an `n × k` binary matrix `M`, counting
how many samples are positive (`true`) in each feature column. -/
def colSums {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) : Fin k → ℕ :=
  fun j ↦ (Finset.univ.filter fun s ↦ M s j = true).card

theorem colSums_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) :
    colSums M = fun j ↦ (Finset.univ.filter fun s ↦ M s j = true).card :=
  rfl

theorem colSums_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) (j : Fin k) :
    colSums M j = (Finset.univ.filter fun s ↦ M s j = true).card :=
  rfl

@[simp]
theorem colSums_restrictCols {N K k : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (ι : Fin k ↪ Fin K) (j : Fin k) :
    colSums (restrictCols Mbar ι) j = colSums Mbar (ι j) :=
  rfl

@[simp]
theorem colSums_restrictColsFinset {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (j : Fin F.card) :
    colSums (restrictColsFinset Mbar F) j = colSums Mbar (F.orderEmbOfFin rfl j) :=
  rfl

@[simp]
theorem colSums_const_true (n k : ℕ) (j : Fin k) :
    colSums (Matrix.of fun (_ : Fin n) (_ : Fin k) ↦ true) j = n := by
  simp [colSums_apply]

@[simp]
theorem colSums_const_false (n k : ℕ) (j : Fin k) :
    colSums (Matrix.of fun (_ : Fin n) (_ : Fin k) ↦ false) j = 0 := by
  simp [colSums_apply]

theorem colSums_le {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) (j : Fin k) :
    colSums M j ≤ n := by
  simpa [colSums_apply] using (Finset.univ.filter fun s ↦ M s j = true).card_le_univ

theorem colSums_eq_sum {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) (j : Fin k) :
    colSums M j = ∑ s : Fin n, if M s j then 1 else 0 := by
  rw [colSums_apply, Finset.card_filter]

/-- The set of samples in an `n × k` binary matrix `M` that display all `k` features (`true` in
every column). -/
def displayingSamples {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) : Finset (Fin n) :=
  have : DecidablePred fun s : Fin n ↦ ∀ j : Fin k, M s j = true := fun _ ↦ inferInstance
  Finset.univ.filter fun s ↦ ∀ j : Fin k, M s j = true

@[simp]
theorem mem_displayingSamples_iff {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) (s : Fin n) :
    s ∈ displayingSamples M ↔ ∀ j : Fin k, M s j = true := by
  simp [displayingSamples]

@[simp]
theorem displayingSamples_zero_cols {n : ℕ} (M : Matrix (Fin n) (Fin 0) Bool) :
    displayingSamples M = Finset.univ := by
  ext s
  simp

/-- The set `S` of samples in an `N × K` binary matrix `Mbar` displaying all features in a
feature subset `F : Finset (Fin K)`. -/
def signatureSamples {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) (F : Finset (Fin K)) :
    Finset (Fin N) :=
  have : DecidablePred fun s : Fin N ↦ ∀ f ∈ F, Mbar s f = true := fun _ ↦ inferInstance
  Finset.univ.filter fun s ↦ ∀ f ∈ F, Mbar s f = true

@[simp]
theorem mem_signatureSamples_iff {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (s : Fin N) :
    s ∈ signatureSamples Mbar F ↔ ∀ f ∈ F, Mbar s f = true := by
  simp [signatureSamples]

theorem signatureSamples_eq_displayingSamples {N K : ℕ}
    (Mbar : Matrix (Fin N) (Fin K) Bool) (F : Finset (Fin K)) :
    signatureSamples Mbar F = displayingSamples (restrictColsFinset Mbar F) := by
  ext s
  simp only [mem_signatureSamples_iff, mem_displayingSamples_iff, restrictColsFinset_apply]
  constructor
  · intro h j
    exact h _ (Finset.orderEmbOfFin_mem F rfl j)
  · intro h f hf
    have hf' : f ∈ Finset.image (F.orderEmbOfFin rfl) Finset.univ := by
      simpa using hf
    rcases Finset.mem_image.1 hf' with ⟨j, _, rfl⟩
    exact h j

@[simp]
theorem signatureSamples_empty {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) :
    signatureSamples Mbar ∅ = Finset.univ := by
  ext s
  simp

theorem signatureSamples_anti {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    {F₁ F₂ : Finset (Fin K)} (h : F₁ ⊆ F₂) :
    signatureSamples Mbar F₂ ⊆ signatureSamples Mbar F₁ := by
  intro s hs
  simp only [mem_signatureSamples_iff] at hs ⊢
  exact fun f hf ↦ hs f (h hf)

theorem signatureSamples_union {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F₁ F₂ : Finset (Fin K)) :
    signatureSamples Mbar (F₁ ∪ F₂) = signatureSamples Mbar F₁ ∩ signatureSamples Mbar F₂ := by
  ext s
  simp [or_imp, forall_and]

/-- The incidence (or intersection) statistic `I` of an `n × k` binary matrix `M`, defined as
the number of samples positive across all `k` features. -/
def incidenceStat {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) : ℕ :=
  (displayingSamples M).card

theorem incidenceStat_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) :
    incidenceStat M = (displayingSamples M).card :=
  rfl

theorem incidenceStat_le_rows {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) :
    incidenceStat M ≤ n := by
  simpa [incidenceStat_def] using (displayingSamples M).card_le_univ

theorem incidenceStat_le_colSum {n k : ℕ} (M : Matrix (Fin n) (Fin k) Bool) (j : Fin k) :
    incidenceStat M ≤ colSums M j := by
  rw [incidenceStat_def, colSums_apply]
  exact Finset.card_le_card fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_displayingSamples_iff M s).1 hs j

theorem card_signatureSamples_eq_incidenceStat {N K : ℕ}
    (Mbar : Matrix (Fin N) (Fin K) Bool) (F : Finset (Fin K)) :
    (signatureSamples Mbar F).card = incidenceStat (restrictColsFinset Mbar F) := by
  rw [incidenceStat_def, signatureSamples_eq_displayingSamples]

/-- A signature `(F, S)` in an `N × K` binary data context, pairing a feature subset `F` with
a sample subset `S`. -/
@[ext]
structure Signature (N K : ℕ) where
  /-- The subset of feature indices comprising the signature. -/
  features : Finset (Fin K)
  /-- The subset of sample indices displaying all features in `features`. -/
  samples : Finset (Fin N)
  deriving DecidableEq

/-- Construct the signature `(F, S)` induced by a feature subset `F` in an `N × K` binary
matrix `Mbar`, where `S` is the set of samples displaying `F`. -/
def Signature.ofMatrix {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) : Signature N K where
  features := F
  samples := signatureSamples Mbar F

@[simp]
theorem Signature.ofMatrix_features {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) : (Signature.ofMatrix Mbar F).features = F :=
  rfl

@[simp]
theorem Signature.ofMatrix_samples {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) : (Signature.ofMatrix Mbar F).samples = signatureSamples Mbar F :=
  rfl

/-- The incidence statistic `|S|` of a signature `(F, S)`. -/
def Signature.incidence {N K : ℕ} (sig : Signature N K) : ℕ :=
  sig.samples.card

theorem Signature.incidence_def {N K : ℕ} (sig : Signature N K) :
    sig.incidence = sig.samples.card :=
  rfl

@[simp]
theorem Signature.incidence_ofMatrix {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    (Signature.ofMatrix Mbar F).incidence = incidenceStat (restrictColsFinset Mbar F) := by
  simp [Signature.incidence_def, card_signatureSamples_eq_incidenceStat]

theorem Signature.ofMatrix_all_true {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) {s : Fin N} (hs : s ∈ (Signature.ofMatrix Mbar F).samples)
    {f : Fin K} (hf : f ∈ (Signature.ofMatrix Mbar F).features) :
    Mbar s f = true :=
  (mem_signatureSamples_iff Mbar F s).1 hs f hf

/-! ### Section 2.2: Binary matrix configurations -/

/-- The multiplicity-free monomial `t_J = ∏ j ∈ J, t_j` in `ℤ[[t₁, ..., tₖ]]` associated with
a feature subset `J ⊆ {1, ..., k}`. -/
noncomputable def featureMonomial (k : ℕ) (J : Finset (Fin k)) : MvPowerSeries (Fin k) ℤ :=
  ∏ j ∈ J, MvPowerSeries.X j

/-- The multiplicity-free monomial `s_U = ∏ u ∈ U, s_u` in `ℤ[[s₁, ..., sₙ]]` associated with
a sample subset `U ⊆ {1, ..., n}`. -/
noncomputable def sampleMonomial (n : ℕ) (U : Finset (Fin n)) : MvPowerSeries (Fin n) ℤ :=
  ∏ u ∈ U, MvPowerSeries.X u

@[simp]
theorem featureMonomial_empty (k : ℕ) : featureMonomial k ∅ = 1 :=
  Finset.prod_empty

@[simp]
theorem featureMonomial_singleton (k : ℕ) (j : Fin k) :
    featureMonomial k {j} = MvPowerSeries.X j :=
  Finset.prod_singleton _ _

theorem featureMonomial_insert {k : ℕ} {J : Finset (Fin k)} {j : Fin k} (hj : j ∉ J) :
    featureMonomial k (insert j J) = MvPowerSeries.X j * featureMonomial k J :=
  Finset.prod_insert hj

@[simp]
theorem sampleMonomial_empty (n : ℕ) : sampleMonomial n ∅ = 1 :=
  Finset.prod_empty

@[simp]
theorem sampleMonomial_singleton (n : ℕ) (u : Fin n) :
    sampleMonomial n {u} = MvPowerSeries.X u :=
  Finset.prod_singleton _ _

theorem sampleMonomial_insert {n : ℕ} {U : Finset (Fin n)} {u : Fin n} (hu : u ∉ U) :
    sampleMonomial n (insert u U) = MvPowerSeries.X u * sampleMonomial n U :=
  Finset.prod_insert hu

theorem featureMonomial_eq_monomial (k : ℕ) (J : Finset (Fin k)) :
    featureMonomial k J = MvPowerSeries.monomial (∑ j ∈ J, Finsupp.single j 1) 1 := by
  simpa [featureMonomial, MvPowerSeries.X] using
    MvPowerSeries.prod_monomial (R := ℤ) (fun j : Fin k ↦ Finsupp.single j 1) (fun _ ↦ 1) J

theorem coeff_featureMonomial (k : ℕ) (J : Finset (Fin k)) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (featureMonomial k J) =
      if d = ∑ j ∈ J, Finsupp.single j 1 then 1 else 0 := by
  rw [featureMonomial_eq_monomial, MvPowerSeries.coeff_monomial]

@[simp]
theorem coeff_featureMonomial_self (k : ℕ) (J : Finset (Fin k)) :
    MvPowerSeries.coeff (∑ j ∈ J, Finsupp.single j 1) (featureMonomial k J) = 1 := by
  rw [featureMonomial_eq_monomial, MvPowerSeries.coeff_monomial_same]

private lemma finset_sum_single_one_apply {k : ℕ} (J : Finset (Fin k)) (j : Fin k) :
    (∑ i ∈ J, Finsupp.single i 1) j = if j ∈ J then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp_all

private lemma finset_sum_single_one_injective (k : ℕ) :
    Function.Injective (fun J : Finset (Fin k) ↦ ∑ j ∈ J, Finsupp.single j 1) := by
  intro J₁ J₂ h
  ext j
  have hj := congrArg (fun f : Fin k →₀ ℕ ↦ f j) h
  rw [finset_sum_single_one_apply, finset_sum_single_one_apply] at hj
  by_cases h1 : j ∈ J₁ <;> by_cases h2 : j ∈ J₂ <;> simp_all

theorem featureMonomial_injective (k : ℕ) : Function.Injective (featureMonomial k) := by
  intro J₁ J₂ h
  apply finset_sum_single_one_injective k
  have hcoeff := congrArg (MvPowerSeries.coeff (∑ j ∈ J₁, Finsupp.single j 1)) h
  rw [coeff_featureMonomial_self, coeff_featureMonomial] at hcoeff
  split_ifs at hcoeff with heq
  · exact heq
  · exact False.elim (one_ne_zero hcoeff)

@[simp]
theorem featureMonomial_inj {k : ℕ} {J₁ J₂ : Finset (Fin k)} :
    featureMonomial k J₁ = featureMonomial k J₂ ↔ J₁ = J₂ :=
  (featureMonomial_injective k).eq_iff

theorem sampleMonomial_eq_monomial (n : ℕ) (U : Finset (Fin n)) :
    sampleMonomial n U = MvPowerSeries.monomial (∑ u ∈ U, Finsupp.single u 1) 1 :=
  featureMonomial_eq_monomial n U

theorem coeff_sampleMonomial (n : ℕ) (U : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (sampleMonomial n U) =
      if d = ∑ u ∈ U, Finsupp.single u 1 then 1 else 0 :=
  coeff_featureMonomial n U d

@[simp]
theorem coeff_sampleMonomial_self (n : ℕ) (U : Finset (Fin n)) :
    MvPowerSeries.coeff (∑ u ∈ U, Finsupp.single u 1) (sampleMonomial n U) = 1 :=
  coeff_featureMonomial_self n U

theorem sampleMonomial_injective (n : ℕ) : Function.Injective (sampleMonomial n) :=
  featureMonomial_injective n

@[simp]
theorem sampleMonomial_inj {n : ℕ} {U₁ U₂ : Finset (Fin n)} :
    sampleMonomial n U₁ = sampleMonomial n U₂ ↔ U₁ = U₂ :=
  (sampleMonomial_injective n).eq_iff

/-- Equivalence between feature subsets `J ⊆ {1, ..., k}` and binary row vectors `Fin k → Bool`.
-/
def featureSubsetEquivBool (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun J j := decide (j ∈ J)
  invFun r := Finset.univ.filter fun j ↦ r j = true
  left_inv J := by
    ext j
    simp
  right_inv r := by
    ext j
    simp

@[simp]
theorem featureSubsetEquivBool_apply (k : ℕ) (J : Finset (Fin k)) (j : Fin k) :
    featureSubsetEquivBool k J j = decide (j ∈ J) :=
  rfl

theorem featureSubsetEquivBool_symm_apply (k : ℕ) (r : Fin k → Bool) :
    (featureSubsetEquivBool k).symm r = Finset.univ.filter fun j ↦ r j = true :=
  rfl

@[simp]
theorem mem_featureSubsetEquivBool_symm (k : ℕ) (r : Fin k → Bool) (j : Fin k) :
    j ∈ (featureSubsetEquivBool k).symm r ↔ r j = true := by
  simp [featureSubsetEquivBool]

/-- Equivalence between feature subsets `J ⊆ {1, ..., k}` and multiplicity-free monomials
`t_J` in `ℤ[[t₁, ..., tₖ]]`. -/
noncomputable def featureSubsetEquivMonomial (k : ℕ) :
    Finset (Fin k) ≃
      {m : MvPowerSeries (Fin k) ℤ // ∃ J : Finset (Fin k), m = featureMonomial k J} where
  toFun J := ⟨featureMonomial k J, J, rfl⟩
  invFun m := Classical.choose m.2
  left_inv J := featureMonomial_injective k
    (Classical.choose_spec (⟨J, rfl⟩ : ∃ J' : Finset (Fin k),
      featureMonomial k J = featureMonomial k J')).symm
  right_inv m := Subtype.ext (Classical.choose_spec m.2).symm

@[simp]
theorem featureSubsetEquivMonomial_apply (k : ℕ) (J : Finset (Fin k)) :
    (featureSubsetEquivMonomial k J : MvPowerSeries (Fin k) ℤ) = featureMonomial k J :=
  rfl

@[simp]
theorem featureSubsetEquivMonomial_symm_mk (k : ℕ) (J : Finset (Fin k)) :
    (featureSubsetEquivMonomial k).symm ⟨featureMonomial k J, J, rfl⟩ = J :=
  (featureSubsetEquivMonomial k).left_inv J

theorem featureMonomial_symm_featureSubsetEquivMonomial (k : ℕ)
    (m : {m : MvPowerSeries (Fin k) ℤ // ∃ J : Finset (Fin k), m = featureMonomial k J}) :
    featureMonomial k ((featureSubsetEquivMonomial k).symm m) = m.1 :=
  (Classical.choose_spec m.2).symm

/-- Equivalence between sample subsets `U ⊆ {1, ..., n}` and binary column vectors
`Fin n → Bool`. -/
def sampleSubsetEquivBool (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) :=
  featureSubsetEquivBool n

@[simp]
theorem sampleSubsetEquivBool_apply (n : ℕ) (U : Finset (Fin n)) (u : Fin n) :
    sampleSubsetEquivBool n U u = decide (u ∈ U) :=
  rfl

theorem sampleSubsetEquivBool_symm_apply (n : ℕ) (c : Fin n → Bool) :
    (sampleSubsetEquivBool n).symm c = Finset.univ.filter fun u ↦ c u = true :=
  rfl

@[simp]
theorem mem_sampleSubsetEquivBool_symm (n : ℕ) (c : Fin n → Bool) (u : Fin n) :
    u ∈ (sampleSubsetEquivBool n).symm c ↔ c u = true := by
  simp [sampleSubsetEquivBool]

/-- Equivalence between sample subsets `U ⊆ {1, ..., n}` and multiplicity-free monomials
`s_U` in `ℤ[[s₁, ..., sₙ]]`. -/
noncomputable def sampleSubsetEquivMonomial (n : ℕ) :
    Finset (Fin n) ≃
      {m : MvPowerSeries (Fin n) ℤ // ∃ U : Finset (Fin n), m = sampleMonomial n U} :=
  featureSubsetEquivMonomial n

@[simp]
theorem sampleSubsetEquivMonomial_apply (n : ℕ) (U : Finset (Fin n)) :
    (sampleSubsetEquivMonomial n U : MvPowerSeries (Fin n) ℤ) = sampleMonomial n U :=
  rfl

@[simp]
theorem sampleSubsetEquivMonomial_symm_mk (n : ℕ) (U : Finset (Fin n)) :
    (sampleSubsetEquivMonomial n).symm ⟨sampleMonomial n U, U, rfl⟩ = U :=
  (sampleSubsetEquivMonomial n).left_inv U

theorem sampleMonomial_symm_sampleSubsetEquivMonomial (n : ℕ)
    (m : {m : MvPowerSeries (Fin n) ℤ // ∃ U : Finset (Fin n), m = sampleMonomial n U}) :
    sampleMonomial n ((sampleSubsetEquivMonomial n).symm m) = m.1 :=
  (Classical.choose_spec m.2).symm

/-- Equivalence identifying an `n`-tuple of feature subsets `(J₁, ..., Jₙ)` with an `n × k`
binary configuration matrix `M` via `M s j = true ↔ j ∈ J s`. -/
def rowSubsetsEquivMatrix (n k : ℕ) :
    (Fin n → Finset (Fin k)) ≃ Matrix (Fin n) (Fin k) Bool where
  toFun J := Matrix.of fun s j ↦ decide (j ∈ J s)
  invFun M s := Finset.univ.filter fun j ↦ M s j = true
  left_inv J := by
    ext s j
    simp
  right_inv M := by
    ext s j
    simp

@[simp]
theorem rowSubsetsEquivMatrix_apply (n k : ℕ) (J : Fin n → Finset (Fin k))
    (s : Fin n) (j : Fin k) :
    rowSubsetsEquivMatrix n k J s j = decide (j ∈ J s) :=
  rfl

theorem rowSubsetsEquivMatrix_symm_apply (n k : ℕ) (M : Matrix (Fin n) (Fin k) Bool)
    (s : Fin n) :
    (rowSubsetsEquivMatrix n k).symm M s = Finset.univ.filter fun j ↦ M s j = true :=
  rfl

@[simp]
theorem mem_rowSubsetsEquivMatrix_symm (n k : ℕ) (M : Matrix (Fin n) (Fin k) Bool)
    (s : Fin n) (j : Fin k) :
    j ∈ (rowSubsetsEquivMatrix n k).symm M s ↔ M s j = true := by
  simp [rowSubsetsEquivMatrix]

/-- Equivalence identifying a `k`-tuple of sample subsets `(U₁, ..., Uₖ)` with an `n × k`
binary configuration matrix `M` via `M s j = true ↔ s ∈ U j`. -/
def colSubsetsEquivMatrix (n k : ℕ) :
    (Fin k → Finset (Fin n)) ≃ Matrix (Fin n) (Fin k) Bool where
  toFun U := Matrix.of fun s j ↦ decide (s ∈ U j)
  invFun M j := Finset.univ.filter fun s ↦ M s j = true
  left_inv U := by
    ext j s
    simp
  right_inv M := by
    ext s j
    simp

@[simp]
theorem colSubsetsEquivMatrix_apply (n k : ℕ) (U : Fin k → Finset (Fin n))
    (s : Fin n) (j : Fin k) :
    colSubsetsEquivMatrix n k U s j = decide (s ∈ U j) :=
  rfl

theorem colSubsetsEquivMatrix_symm_apply (n k : ℕ) (M : Matrix (Fin n) (Fin k) Bool)
    (j : Fin k) :
    (colSubsetsEquivMatrix n k).symm M j = Finset.univ.filter fun s ↦ M s j = true :=
  rfl

@[simp]
theorem mem_colSubsetsEquivMatrix_symm (n k : ℕ) (M : Matrix (Fin n) (Fin k) Bool)
    (j : Fin k) (s : Fin n) :
    s ∈ (colSubsetsEquivMatrix n k).symm M j ↔ M s j = true := by
  simp [colSubsetsEquivMatrix]

/-- Equivalence between `n`-tuples of feature subsets `(J₁, ..., Jₙ)` and `k`-tuples of sample
subsets `(U₁, ..., Uₖ)` corresponding to the same `n × k` binary matrix configuration. -/
def rowSubsetsEquivColSubsets (n k : ℕ) :
    (Fin n → Finset (Fin k)) ≃ (Fin k → Finset (Fin n)) :=
  (rowSubsetsEquivMatrix n k).trans (colSubsetsEquivMatrix n k).symm

@[simp]
theorem mem_rowSubsetsEquivColSubsets (n k : ℕ) (J : Fin n → Finset (Fin k))
    (j : Fin k) (s : Fin n) :
    s ∈ rowSubsetsEquivColSubsets n k J j ↔ j ∈ J s := by
  simp [rowSubsetsEquivColSubsets]

@[simp]
theorem mem_rowSubsetsEquivColSubsets_symm (n k : ℕ) (U : Fin k → Finset (Fin n))
    (s : Fin n) (j : Fin k) :
    j ∈ (rowSubsetsEquivColSubsets n k).symm U s ↔ s ∈ U j := by
  simp [rowSubsetsEquivColSubsets]

theorem rowSubsetsEquivColSubsets_apply (n k : ℕ) (J : Fin n → Finset (Fin k)) (j : Fin k) :
    rowSubsetsEquivColSubsets n k J j = Finset.univ.filter fun s ↦ j ∈ J s := by
  ext s
  simp

theorem rowSubsetsEquivColSubsets_symm_apply (n k : ℕ) (U : Fin k → Finset (Fin n)) (s : Fin n) :
    (rowSubsetsEquivColSubsets n k).symm U s = Finset.univ.filter fun j ↦ s ∈ U j := by
  ext j
  simp

@[simp]
theorem colSubsetsEquivMatrix_rowSubsetsEquivColSubsets (n k : ℕ) (J : Fin n → Finset (Fin k)) :
    colSubsetsEquivMatrix n k (rowSubsetsEquivColSubsets n k J) = rowSubsetsEquivMatrix n k J :=
  (colSubsetsEquivMatrix n k).apply_symm_apply _

@[simp]
theorem rowSubsetsEquivMatrix_symm_colSubsetsEquivMatrix (n k : ℕ) (U : Fin k → Finset (Fin n)) :
    (rowSubsetsEquivMatrix n k).symm (colSubsetsEquivMatrix n k U) =
      (rowSubsetsEquivColSubsets n k).symm U :=
  rfl

@[simp]
theorem colSums_colSubsetsEquivMatrix (n k : ℕ) (U : Fin k → Finset (Fin n)) (j : Fin k) :
    colSums (colSubsetsEquivMatrix n k U) j = (U j).card := by
  simp [colSums_apply]

@[simp]
theorem colSums_rowSubsetsEquivMatrix (n k : ℕ) (J : Fin n → Finset (Fin k)) (j : Fin k) :
    colSums (rowSubsetsEquivMatrix n k J) j = (Finset.univ.filter fun s ↦ j ∈ J s).card := by
  simp [colSums_apply]

theorem mem_displayingSamples_iff_row_eq_univ {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) Bool) (s : Fin n) :
    s ∈ displayingSamples M ↔ (rowSubsetsEquivMatrix n k).symm M s = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  simp

theorem displayingSamples_eq_empty_iff_row_ne_univ {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) Bool) :
    displayingSamples M = ∅ ↔ ∀ s : Fin n, (rowSubsetsEquivMatrix n k).symm M s ≠ Finset.univ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun s ↦ ?_
  rw [mem_displayingSamples_iff_row_eq_univ]

theorem mem_displayingSamples_iff_forall_mem_col {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) Bool) (s : Fin n) :
    s ∈ displayingSamples M ↔ ∀ j : Fin k, s ∈ (colSubsetsEquivMatrix n k).symm M j := by
  simp

theorem displayingSamples_eq_empty_iff_col_inter_empty {n k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin n) (Fin k) Bool) :
    displayingSamples M = ∅ ↔
      (⋂ j : Fin k, ((colSubsetsEquivMatrix n k).symm M j : Set (Fin n))) = ∅ := by
  cases k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k' =>
    rw [Finset.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
    refine forall_congr' fun s ↦ ?_
    simp

theorem prod_featureMonomial_eq (n k : ℕ) (J : Fin n → Finset (Fin k)) :
    (∏ s : Fin n, featureMonomial k (J s)) =
      MvPowerSeries.monomial
        (∑ j : Fin k, Finsupp.single j (colSums (rowSubsetsEquivMatrix n k J) j)) 1 := by
  simp only [featureMonomial_eq_monomial, MvPowerSeries.prod_monomial, Finset.prod_const_one]
  refine congrArg (fun e ↦ MvPowerSeries.monomial e (1 : ℤ)) ?_
  have h1 (s : Fin n) :
      (∑ j ∈ J s, Finsupp.single j 1) =
        ∑ j : Fin k, if j ∈ J s then Finsupp.single j 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finsupp.smul_single, smul_eq_mul,
    mul_one, colSums_rowSubsetsEquivMatrix]

/-- The finset of all `n × k` binary configuration matrices with fixed column sums `v`. -/
def fixedColSumsConfigs (n k : ℕ) (v : Fin k → ℕ) : Finset (Matrix (Fin n) (Fin k) Bool) :=
  Finset.univ.filter fun M ↦ colSums M = v

@[simp]
theorem mem_fixedColSumsConfigs_iff {n k : ℕ} {v : Fin k → ℕ}
    {M : Matrix (Fin n) (Fin k) Bool} :
    M ∈ fixedColSumsConfigs n k v ↔ colSums M = v := by
  simp [fixedColSumsConfigs]

/-- The finset of all `n × k` binary configuration matrices with fixed column sums `v` and
incidence statistic `i`. -/
def configsWithIncidence (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    Finset (Matrix (Fin n) (Fin k) Bool) :=
  (fixedColSumsConfigs n k v).filter fun M ↦ incidenceStat M = i

@[simp]
theorem mem_configsWithIncidence_iff {n k : ℕ} {v : Fin k → ℕ} {i : ℕ}
    {M : Matrix (Fin n) (Fin k) Bool} :
    M ∈ configsWithIncidence n k v i ↔ colSums M = v ∧ incidenceStat M = i := by
  simp [configsWithIncidence]

theorem configsWithIncidence_subset (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    configsWithIncidence n k v i ⊆ fixedColSumsConfigs n k v :=
  Finset.filter_subset _ _

theorem fixedColSumsConfigs_eq_map_piFinset (n k : ℕ) (v : Fin k → ℕ) :
    fixedColSumsConfigs n k v =
      (Fintype.piFinset fun j : Fin k ↦
        (Finset.univ : Finset (Fin n)).powersetCard (v j)).map
          (colSubsetsEquivMatrix n k).toEmbedding := by
  ext M
  simp only [mem_fixedColSumsConfigs_iff, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro rfl
    refine ⟨(colSubsetsEquivMatrix n k).symm M, fun j ↦ ?_,
      (colSubsetsEquivMatrix n k).apply_symm_apply M⟩
    rfl
  · rintro ⟨U, hU, rfl⟩
    ext j
    simpa using hU j

/-- The number of `n × k` binary configurations with prescribed column sums `v = (v₁, ..., vₖ)`
is `∏ j, Nat.choose n (v j)`. -/
theorem card_fixedColSumsConfigs (n k : ℕ) (v : Fin k → ℕ) :
    (fixedColSumsConfigs n k v).card = ∏ j : Fin k, Nat.choose n (v j) := by
  rw [fixedColSumsConfigs_eq_map_piFinset, Finset.card_map, Fintype.card_piFinset]
  simp

theorem fixedColSumsConfigs_nonempty (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) :
    (fixedColSumsConfigs n k v).Nonempty := by
  rw [← Finset.card_pos, card_fixedColSumsConfigs, Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ Nat.ne_of_gt (Nat.choose_pos (hv j))

theorem sum_card_configsWithIncidence (n k : ℕ) (v : Fin k → ℕ) :
    ∑ i ∈ Finset.range (n + 1), (configsWithIncidence n k v i).card =
      (fixedColSumsConfigs n k v).card := by
  symm
  refine Finset.card_eq_sum_card_fiberwise fun M _ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  exact incidenceStat_le_rows M

/-! ### Concrete 4 × 3 binary matrix instantiation -/

/-- A concrete non-degenerate `4 × 3` binary matrix with column sums `(3, 2, 3)`. -/
def exampleMatrix4x3 : Matrix (Fin 4) (Fin 3) Bool :=
  Matrix.of fun s j ↦
    match s.1, j.1 with
    | 0, 0 => true
    | 0, 2 => true
    | 1, _ => true
    | 2, 1 => true
    | 2, 2 => true
    | 3, 0 => true
    | _, _ => false

/-- The column-sum marginal vector `(3, 2, 3)` of `exampleMatrix4x3`. -/
def exampleColSums3 : Fin 3 → ℕ :=
  fun j ↦
    match j.1 with
    | 0 => 3
    | 1 => 2
    | _ => 3

/-- The signature induced by the feature subset `{0, 2}` in `exampleMatrix4x3`, displayed by
samples `{0, 1}` with incidence `2`. -/
def exampleSignature4x3 : Signature 4 3 :=
  Signature.ofMatrix exampleMatrix4x3 {0, 2}

theorem exampleSignature4x3_features : exampleSignature4x3.features = {0, 2} :=
  rfl

theorem exampleSignature4x3_samples : exampleSignature4x3.samples = {0, 1} := by
  ext s
  fin_cases s <;> simp [exampleSignature4x3, exampleMatrix4x3]

theorem exampleSignature4x3_incidence : exampleSignature4x3.incidence = 2 := by
  rw [Signature.incidence_def, exampleSignature4x3_samples]
  rfl

theorem exampleMatrix4x3_colSums : colSums exampleMatrix4x3 = exampleColSums3 := by
  decide

theorem exampleMatrix4x3_displayingSamples :
    displayingSamples exampleMatrix4x3 = {1} := by
  ext s
  fin_cases s <;> simp [Fin.forall_fin_succ, exampleMatrix4x3]

theorem exampleMatrix4x3_incidence : incidenceStat exampleMatrix4x3 = 1 := by
  rw [incidenceStat_def, exampleMatrix4x3_displayingSamples]
  rfl

theorem exampleMatrix4x3_mem_fixedColSumsConfigs :
    exampleMatrix4x3 ∈ fixedColSumsConfigs 4 3 exampleColSums3 := by
  rw [mem_fixedColSumsConfigs_iff]
  exact exampleMatrix4x3_colSums

theorem exampleMatrix4x3_mem_configsWithIncidence :
    exampleMatrix4x3 ∈ configsWithIncidence 4 3 exampleColSums3 1 := by
  rw [mem_configsWithIncidence_iff]
  exact ⟨exampleMatrix4x3_colSums, exampleMatrix4x3_incidence⟩

end Papers.arxiv_2109_13876
