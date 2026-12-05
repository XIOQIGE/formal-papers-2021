module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.GradedAlgebra.StrongLefschetz
public import Papers.arxiv_2109_11417.Defs
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Strong Lefschetz Property and Maximal Socle Degrees of Table Ideals

Unconditional formalization of the strong Lefschetz property, symmetric Hilbert series, narrow
strong Lefschetz property, and maximal socle degree formulas for single tables, generalised tables,
and proper table ideals over fields of characteristic zero under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».HasStrongLefschetzProperty`,
  `Papers.«arxiv-2109.11417».HasSymmetricHilbertSeries`,
  `Papers.«arxiv-2109.11417».HasNarrowSLP`: strong Lefschetz property, symmetric Hilbert series,
  and narrow strong Lefschetz property on graded algebras with top degree `c`.
- `Papers.«arxiv-2109.11417».Table.IsProper.isStrongLefschetzElement_sum_X`,
  `Papers.«arxiv-2109.11417».Table.IsProper.hasStrongLefschetzNarrow`,
  `Papers.«arxiv-2109.11417».Table.IsProper.hasNarrowSLP`: narrow strong Lefschetz property and
  maximal socle degree `(∑ j, d_j) - α_{1, 1} - n` for proper single tables.
- `Papers.«arxiv-2109.11417».GenTable.IsProper.isStrongLefschetzElement_sum_X`,
  `Papers.«arxiv-2109.11417».GenTable.IsProper.hasStrongLefschetzNarrow`,
  `Papers.«arxiv-2109.11417».GenTable.IsProper.hasNarrowSLP`,
  `Papers.«arxiv-2109.11417».GenTable.IsProper.socleDeg_eq_of_ideal_eq`,
  `Papers.«arxiv-2109.11417».IsProperTableIdeal.exists_hasStrongLefschetzNarrow`: narrow strong
  Lefschetz property and additive socle degree formula for proper generalised tables and proper
  table ideals.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms:
- §2.1 (`\label{sec:mathbgtable}`, L540–558): strong Lefschetz property, symmetric Hilbert series,
  and narrow SLP (`HasStrongLefschetzProperty`, `HasSymmetricHilbertSeries`, `HasNarrowSLP`),
  `\label{tablethm}` (`Table.IsProper.isStrongLefschetzElement_sum_X`,
  `Table.IsProper.hasStrongLefschetzNarrow`, `Table.IsProper.hasNarrowSLP`), and the
  generalised-table / table-ideal corollary (`GenTable.IsProper.hasStrongLefschetzNarrow`,
  `GenTable.IsProper.hasNarrowSLP`, `IsProperTableIdeal.exists_hasStrongLefschetzNarrow`).

## Formalization notes

None.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2109_11417

universe u

open MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev qPiece {σ K : Type*} [CommRing K] (I : Ideal (MvPolynomial σ K)) :=
  TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I

/-- Graded algebra instance on `MvPolynomial (Fin n) K ⧸ T.ideal K` induced by total degree. -/
noncomputable scoped instance instGradedAlgebraTableIdeal {K : Type*} [CommRing K] {s n : ℕ}
    (T : Table s n) : GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K)) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (T.isHomogeneous_ideal K)

/-- Graded algebra instance on `MvPolynomial σ K ⧸ T.labeledIdeal K vars`. -/
noncomputable scoped instance instGradedAlgebraLabeledIdeal {K σ : Type*} [CommRing K] {s n : ℕ}
    (T : Table s n) (vars : Fin n ↪ σ) : GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (T.labeledIdeal K vars)) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (T.isHomogeneous_labeledIdeal K vars)

/-- Graded algebra instance on `MvPolynomial σ K ⧸ L.ideal K`. -/
noncomputable scoped instance instGradedAlgebraLabeledTableIdeal {K σ : Type*} [CommRing K]
    (L : LabeledTable σ) : GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (L.ideal K)) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (L.isHomogeneous_ideal K)

/-- Graded algebra instance on `MvPolynomial σ K ⧸ G.ideal K`. -/
noncomputable scoped instance instGradedAlgebraGenTableIdeal {K σ : Type*} [CommRing K]
    (G : GenTable σ) : GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K)) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (G.isHomogeneous_ideal K)

/-! ### 1. Strong Lefschetz property, symmetric Hilbert series, and maximal socle degree -/

section Definitions
variable (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A)

/-- Strong Lefschetz property on a standard graded Artinian `K`-algebra `A = ⨁_{i=0}^c A_i`
with `A_c ≠ 0`: existence of `ℓ ∈ A_1` such that `× ℓ^d : A_i → A_{i + d}` has full rank for all
`1 ≤ d ≤ c - 1` and `0 ≤ i ≤ c - d`. -/
def HasStrongLefschetzProperty [GradedAlgebra 𝒜] (c : ℕ) : Prop :=
  GradedAlgebra.IsStandardGraded K 𝒜 ∧ IsArtinianRing A ∧ FiniteDimensional K A ∧
    𝒜 c ≠ ⊥ ∧ (∀ i : ℕ, c < i → 𝒜 i = ⊥) ∧
    ∃ (ℓ : A) (hℓ : ℓ ∈ 𝒜 1), ∀ (d i : ℕ), 1 ≤ d → d ≤ c - 1 → i ≤ c - d →
      (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i d).HasMaximalRank

lemma hasStrongLefschetzProperty_def [GradedAlgebra 𝒜] (c : ℕ) :
    HasStrongLefschetzProperty K 𝒜 c =
      (GradedAlgebra.IsStandardGraded K 𝒜 ∧ IsArtinianRing A ∧ FiniteDimensional K A ∧
        𝒜 c ≠ ⊥ ∧ (∀ i : ℕ, c < i → 𝒜 i = ⊥) ∧
        ∃ (ℓ : A) (hℓ : ℓ ∈ 𝒜 1), ∀ (d i : ℕ), 1 ≤ d → d ≤ c - 1 → i ≤ c - d →
          (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i d).HasMaximalRank) := by rfl

@[grind =] lemma hasStrongLefschetzProperty_iff [GradedAlgebra 𝒜] {c : ℕ} :
    HasStrongLefschetzProperty K 𝒜 c ↔
      GradedAlgebra.IsStandardGraded K 𝒜 ∧ IsArtinianRing A ∧ FiniteDimensional K A ∧
        𝒜 c ≠ ⊥ ∧ (∀ i : ℕ, c < i → 𝒜 i = ⊥) ∧
        ∃ (ℓ : A) (hℓ : ℓ ∈ 𝒜 1), ∀ (d i : ℕ), 1 ≤ d → d ≤ c - 1 → i ≤ c - d →
          (GradedAlgebra.mulPowLinearMap 𝒜 hℓ i d).HasMaximalRank := by rfl

/-- Symmetry of the Hilbert series of `𝒜` up to top degree `c`: every graded piece `𝒜 i` (`i ≤ c`)
is finite-dimensional over `K` and `finrank K (𝒜 i) = finrank K (𝒜 (c - i))` for all `0 ≤ i ≤ c`. -/
def HasSymmetricHilbertSeries (c : ℕ) : Prop :=
  (∀ i ≤ c, FiniteDimensional K (𝒜 i)) ∧
    ∀ i ≤ c, Module.finrank K (𝒜 i) = Module.finrank K (𝒜 (c - i))

lemma hasSymmetricHilbertSeries_def (c : ℕ) :
    HasSymmetricHilbertSeries K 𝒜 c = ((∀ i ≤ c, FiniteDimensional K (𝒜 i)) ∧
      ∀ i ≤ c, Module.finrank K (𝒜 i) = Module.finrank K (𝒜 (c - i))) := by rfl

@[grind =] lemma hasSymmetricHilbertSeries_iff {c : ℕ} :
    HasSymmetricHilbertSeries K 𝒜 c ↔ (∀ i ≤ c, FiniteDimensional K (𝒜 i)) ∧
      ∀ i ≤ c, Module.finrank K (𝒜 i) = Module.finrank K (𝒜 (c - i)) := by rfl

/-- Strong Lefschetz property in the narrow sense at top degree `c`: `HasStrongLefschetzProperty`
together with `HasSymmetricHilbertSeries`. -/
def HasNarrowSLP [GradedAlgebra 𝒜] (c : ℕ) : Prop :=
  HasStrongLefschetzProperty K 𝒜 c ∧ HasSymmetricHilbertSeries K 𝒜 c

lemma hasNarrowSLP_def [GradedAlgebra 𝒜] (c : ℕ) :
    HasNarrowSLP K 𝒜 c = (HasStrongLefschetzProperty K 𝒜 c ∧ HasSymmetricHilbertSeries K 𝒜 c) := by
  rfl

@[grind =] lemma hasNarrowSLP_iff [GradedAlgebra 𝒜] {c : ℕ} :
    HasNarrowSLP K 𝒜 c ↔ HasStrongLefschetzProperty K 𝒜 c ∧ HasSymmetricHilbertSeries K 𝒜 c := by
  rfl

variable {K 𝒜}

/-- If `𝒜 c ≠ ⊥` and `𝒜 i = ⊥` for all `i > c`, then `c` is the greatest degree with `𝒜 i ≠ ⊥`. -/
theorem isGreatest_ne_bot_of_grade_eq_bot {c : ℕ} (hc : 𝒜 c ≠ ⊥)
    (hbot : ∀ i : ℕ, c < i → 𝒜 i = ⊥) : IsGreatest {i : ℕ | 𝒜 i ≠ ⊥} c :=
  ⟨hc, fun i hi ↦ by_contra fun hle ↦ hi (hbot i (Nat.lt_of_not_ge hle))⟩

/-- Any algebra satisfying `HasStrongLefschetzProperty K 𝒜 c` has `c` as its unique greatest
non-vanishing graded degree. -/
theorem HasStrongLefschetzProperty.isGreatest_ne_bot [GradedAlgebra 𝒜] {c : ℕ}
    (h : HasStrongLefschetzProperty K 𝒜 c) : IsGreatest {i : ℕ | 𝒜 i ≠ ⊥} c :=
  isGreatest_ne_bot_of_grade_eq_bot h.2.2.2.1 h.2.2.2.2.1

/-- Uniqueness of the maximal socle degree `c` under `HasStrongLefschetzProperty`. -/
theorem HasStrongLefschetzProperty.socleDeg_unique [GradedAlgebra 𝒜] {c₁ c₂ : ℕ}
    (h₁ : HasStrongLefschetzProperty K 𝒜 c₁) (h₂ : HasStrongLefschetzProperty K 𝒜 c₂) : c₁ = c₂ :=
  h₁.isGreatest_ne_bot.unique h₂.isGreatest_ne_bot

/-- Uniqueness of the maximal socle degree `c` under `HasNarrowSLP`. -/
theorem HasNarrowSLP.socleDeg_unique [GradedAlgebra 𝒜] {c₁ c₂ : ℕ}
    (h₁ : HasNarrowSLP K 𝒜 c₁) (h₂ : HasNarrowSLP K 𝒜 c₂) : c₁ = c₂ := h₁.1.socleDeg_unique h₂.1

/-- Canonical `GradedAlgebra.HasStrongLefschetzNarrow K 𝒜 c` on a standard graded algebra together
with `𝒜 c ≠ ⊥` implies `HasNarrowSLP K 𝒜 c`. -/
theorem hasNarrowSLP_of_hasStrongLefschetzNarrow [GradedAlgebra 𝒜] {c : ℕ}
    (hstd : GradedAlgebra.IsStandardGraded K 𝒜)
    (h : GradedAlgebra.HasStrongLefschetzNarrow K 𝒜 c) (hc : 𝒜 c ≠ ⊥) : HasNarrowSLP K 𝒜 c := by
  obtain ⟨ℓ, hℓ⟩ := h; have _ : FiniteDimensional K A := hℓ.finiteDimensional
  exact ⟨⟨hstd, IsArtinianRing.of_finite K A, inferInstance, hc, hℓ.grade_eq_bot,
    ℓ, hℓ.mem_one, fun d i _ _ _ ↦ hℓ.maximal_rank i d⟩, fun _ _ ↦ inferInstance, hℓ.hilbert_symm⟩

end Definitions

section StandardGradedMvPolynomial

/-- `MvPolynomial σ K` with its total-degree grading `homogeneousSubmodule σ K` is standard
graded over any field `K`. -/
theorem isStandardGraded_homogeneousSubmodule (σ K : Type*) [Field K] :
    GradedAlgebra.IsStandardGraded K (homogeneousSubmodule σ K) := by
  refine (GradedAlgebra.isStandardGraded_iff K (homogeneousSubmodule σ K)).mpr
    ⟨fun p hp ↦ ?_, eq_top_iff.mpr fun p _ ↦ ?_⟩
  · rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hp
    exact Algebra.mem_bot.mpr ⟨p.coeff 0, by rw [algebraMap_eq, ← hp]⟩
  · induction p using MvPolynomial.induction_on with
    | C a => rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp =>
      exact mul_mem (hp trivial)
        (Algebra.subset_adjoin ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K i)))

/-- Every quotient of `MvPolynomial σ K` by a homogeneous ideal `I` is standard graded. -/
theorem isStandardGraded_quotientPiece {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    GradedAlgebra.IsStandardGraded K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I) :=
  (isStandardGraded_homogeneousSubmodule σ K).quotient hI

/-- For any proper homogeneous ideal `I ≠ ⊤` in `MvPolynomial σ K` over a field `K`, if the
quotient algebra satisfies `GradedAlgebra.HasStrongLefschetzNarrow` of top degree `c`, then its
`c`-th graded piece is non-zero (`≠ ⊥`). -/
theorem quotientPiece_ne_bot_of_hasStrongLefschetzNarrow {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) (hne : I ≠ ⊤)
    {c : ℕ} (h : let := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
      let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I hI
      GradedAlgebra.HasStrongLefschetzNarrow K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I) c) :
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I c ≠ ⊥ := by
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I hI
  obtain ⟨ℓ, hℓ⟩ := h; have _ := hℓ.finiteDimensional
  have h0_ne : qPiece I 0 ≠ ⊥ := fun hbot ↦ hne <| by
    have hmem : (Ideal.Quotient.mk I 1 : MvPolynomial σ K ⧸ I) ∈ qPiece I 0 :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
        ((mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_one σ K))
    rwa [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one] at hmem
  intro hc_bot; have hsym := hℓ.hilbert_symm 0 (Nat.zero_le c)
  rw [Nat.sub_zero, hc_bot, finrank_bot] at hsym
  exact h0_ne (Submodule.finrank_eq_zero.mp hsym)

end StandardGradedMvPolynomial

/-! ### 2. Graded equivalence transport, disjoint tensor products, and `(0, n)`-tables -/

section TransportAndTensor

private lemma decompose_mul_left_of_mem {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜] {a : ℕ} {f : R} (hf : f ∈ 𝒜 a) (q : R) (j : ℕ) :
    (DirectSum.decompose 𝒜 (f * q) j : R) =
      if a ≤ j then f * (DirectSum.decompose 𝒜 q (j - a) : R) else 0 := by
  classical
  have hsum : f * q = ∑ i ∈ (DirectSum.decompose 𝒜 q).support,
      f * (DirectSum.decompose 𝒜 q i : R) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 q]; rw [Finset.mul_sum]
  rw [hsum, DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  split_ifs with haj
  · have hterm (i : ℕ) (_ : i ∈ (DirectSum.decompose 𝒜 q).support) :
        (DirectSum.decompose 𝒜 (f * (DirectSum.decompose 𝒜 q i : R)) j : R) =
          if i = j - a then f * (DirectSum.decompose 𝒜 q i : R) else 0 := by
      have hmem : f * (DirectSum.decompose 𝒜 q i : R) ∈ 𝒜 (a + i) :=
        SetLike.mul_mem_graded hf (SetLike.coe_mem _)
      split_ifs with hij
      · subst hij
        rw [DirectSum.decompose_of_mem_same 𝒜 (by simpa [Nat.add_sub_of_le haj] using hmem)]
      · exact DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp only [DFinsupp.mem_support_iff, not_not] at hmem
      rw [hmem, ZeroMemClass.coe_zero, mul_zero]
  · exact Finset.sum_eq_zero fun i _ ↦ DirectSum.decompose_of_mem_ne 𝒜
      (SetLike.mul_mem_graded hf (SetLike.coe_mem _)) (by omega)

private theorem isStrongLefschetzElement_map {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : 𝒜 ≃ₐᵍ[K] ℬ) {m : ℕ} {ℓ : A}
    (h : GradedAlgebra.IsStrongLefschetzElement K 𝒜 m ℓ) :
    GradedAlgebra.IsStrongLefschetzElement K ℬ m (e ℓ) := by
  have _ : FiniteDimensional K A := h.finiteDimensional
  have _ : FiniteDimensional K B := Module.Finite.equiv e.toAlgEquiv.toLinearEquiv
  have hℓB : e ℓ ∈ ℬ 1 := e.map_mem h.mem_one
  refine ⟨inferInstance, fun j hj ↦ ?_, hℓB, fun j d ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]; intro y hy
    have hx : e.toAlgEquiv.symm y ∈ 𝒜 j := e.symm_map_mem hy
    rw [h.grade_eq_bot j hj, Submodule.mem_bot] at hx
    simpa [hx] using (e.toAlgEquiv.apply_symm_apply y).symm
  · have hcomp : GradedAlgebra.mulPowLinearMap ℬ hℓB j d =
        (e.gradedLinearEquiv (j + d)).toLinearMap ∘ₗ
          GradedAlgebra.mulPowLinearMap 𝒜 h.mem_one j d ∘ₗ
          (e.gradedLinearEquiv j).symm.toLinearMap := by
      ext y; simp [GradedAlgebra.coe_mulPowLinearMap, map_mul, map_pow]
    rw [LinearMap.hasMaximalRank_iff_injective_or_surjective, hcomp]
    rcases (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp
        (h.maximal_rank j d) with hinj | hsurj
    · exact Or.inl ((e.gradedLinearEquiv (j + d)).injective.comp
        (hinj.comp (e.gradedLinearEquiv j).symm.injective))
    · exact Or.inr ((e.gradedLinearEquiv (j + d)).surjective.comp
        (hsurj.comp (e.gradedLinearEquiv j).symm.surjective))
  · rw [← (e.gradedLinearEquiv j).finrank_eq, ← (e.gradedLinearEquiv (m - j)).finrank_eq]
    exact h.hilbert_symm j hj

private lemma isHomogeneous_rename_apply {K σ₁ σ₂ : Type*} [CommSemiring K] (f : σ₁ → σ₂)
    {n : ℕ} {p : MvPolynomial σ₁ K} (hp : p.IsHomogeneous n) :
    (MvPolynomial.rename f p).IsHomogeneous n := by
  simpa [rename_eq_aeval, one_mul] using hp.aeval (X ∘ f) (fun i ↦ isHomogeneous_X K (f i))

private theorem isHomogeneous_map_rename {K σ₁ σ₂ : Type*} [CommRing K] (f : σ₁ → σ₂)
    {I : Ideal (MvPolynomial σ₁ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ₁ K)) :
    (Ideal.map (MvPolynomial.rename f) I).IsHomogeneous (homogeneousSubmodule σ₂ K) := by
  suffices ∀ q ∈ Ideal.map (MvPolynomial.rename f) I, ∀ i : ℕ,
      (DirectSum.decompose (homogeneousSubmodule σ₂ K) q i : MvPolynomial σ₂ K) ∈
        Ideal.map (MvPolynomial.rename f) I from fun i q hq ↦ this q hq i
  intro q hq
  refine Submodule.span_induction (p := fun q _ ↦ ∀ i : ℕ,
      (DirectSum.decompose (homogeneousSubmodule σ₂ K) q i : MvPolynomial σ₂ K) ∈
        Ideal.map (MvPolynomial.rename f) I)
    (by rintro _ ⟨p, hp, rfl⟩ i
        classical
        rw [← DirectSum.sum_support_decompose (homogeneousSubmodule σ₁ K) p, map_sum,
          DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        have hj_hom : ((DirectSum.decompose (homogeneousSubmodule σ₁ K) p j :
            MvPolynomial σ₁ K)).IsHomogeneous j :=
          (mem_homogeneousSubmodule _ _).mp (SetLike.coe_mem _)
        by_cases hji : j = i
        · subst hji
          rw [DirectSum.decompose_of_mem_same (homogeneousSubmodule σ₂ K)
            ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_rename_apply f hj_hom))]
          exact Ideal.mem_map_of_mem _ (hI j hp)
        · rw [DirectSum.decompose_of_mem_ne (homogeneousSubmodule σ₂ K)
            ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_rename_apply f hj_hom))
            hji]
          exact zero_mem _)
    (fun _ ↦ by simp)
    (fun x y _ _ hx hy i ↦ by
      rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
      exact add_mem (hx i) (hy i))
    (fun r x _ hx i ↦ ?_) hq
  classical
  rw [smul_eq_mul, ← DirectSum.sum_support_decompose (homogeneousSubmodule σ₂ K) r, Finset.sum_mul,
    DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  rw [decompose_mul_left_of_mem (homogeneousSubmodule σ₂ K) (SetLike.coe_mem _) x i]
  split_ifs with hai
  · exact Ideal.mul_mem_left _ _ (hx (i - a))
  · exact zero_mem _

private lemma map_rename_map_rename {K σ₁ σ₂ σ₃ : Type*} [CommSemiring K]
    (f : σ₁ → σ₂) (g : σ₂ → σ₃) (I : Ideal (MvPolynomial σ₁ K)) :
    Ideal.map (MvPolynomial.rename g) (Ideal.map (MvPolynomial.rename f) I) =
      Ideal.map (MvPolynomial.rename (g ∘ f)) I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro p hp; simp only [Ideal.mem_comap, rename_rename]; exact Ideal.mem_map_of_mem _ hp
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp; simp only [Ideal.mem_comap, ← rename_rename]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hp)

private noncomputable def quotientRenameGradedAlgEquiv {K σ₁ σ₂ : Type*} [CommRing K]
    (π : σ₁ ≃ σ₂) {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    [GradedAlgebra (qPiece I₁)] [GradedAlgebra (qPiece I₂)]
    (hmap : Ideal.map (MvPolynomial.rename π) I₁ = I₂) : qPiece I₁ ≃ₐᵍ[K] qPiece I₂ :=
  let fwd : MvPolynomial σ₁ K ⧸ I₁ →ₐ[K] MvPolynomial σ₂ K ⧸ I₂ :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K I₂).comp (MvPolynomial.rename π)) fun _ hg ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmap ▸ Ideal.mem_map_of_mem _ hg)
  let bwd : MvPolynomial σ₂ K ⧸ I₂ →ₐ[K] MvPolynomial σ₁ K ⧸ I₁ :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ K I₁).comp (MvPolynomial.rename π.symm))
      fun g hg ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
        have hm : MvPolynomial.rename π.symm g ∈
            Ideal.map (MvPolynomial.rename π.symm) (Ideal.map (MvPolynomial.rename π) I₁) :=
          Ideal.mem_map_of_mem _ (hmap.symm ▸ hg)
        rw [map_rename_map_rename, show (π.symm ∘ π) = id from funext π.left_inv, rename_id] at hm
        change MvPolynomial.rename π.symm g ∈ Ideal.map (RingHom.id _) I₁ at hm
        rwa [Ideal.map_id] at hm
  have hfb : fwd.comp bwd = AlgHom.id K _ := by
    have hmk : (fwd.comp bwd).comp (Ideal.Quotient.mkₐ K I₂) = Ideal.Quotient.mkₐ K I₂ :=
      MvPolynomial.algHom_ext fun v ↦ by
        change Ideal.Quotient.mk I₂ (MvPolynomial.rename π (MvPolynomial.rename π.symm (X v))) =
          Ideal.Quotient.mk I₂ (X v); simp
    ext z; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z; exact AlgHom.congr_fun hmk g
  have hbf : bwd.comp fwd = AlgHom.id K _ := by
    have hmk : (bwd.comp fwd).comp (Ideal.Quotient.mkₐ K I₁) = Ideal.Quotient.mkₐ K I₁ :=
      MvPolynomial.algHom_ext fun v ↦ by
        change Ideal.Quotient.mk I₁ (MvPolynomial.rename π.symm (MvPolynomial.rename π (X v))) =
          Ideal.Quotient.mk I₁ (X v); simp
    ext z; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z; exact AlgHom.congr_fun hmk g
  let eqv := AlgEquiv.ofAlgHom fwd bwd hfb hbf
  { eqv, eqv.toAlgHom with
    map_mem := fun {i x} hx ↦ by
      obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I₁).mp hx
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I₂ (isHomogeneous_rename_apply π hf) }

private lemma quotientRenameGradedAlgEquiv_mk {K σ₁ σ₂ : Type*} [CommRing K]
    (π : σ₁ ≃ σ₂) {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    [GradedAlgebra (qPiece I₁)] [GradedAlgebra (qPiece I₂)]
    (hmap : Ideal.map (MvPolynomial.rename π) I₁ = I₂) (f : MvPolynomial σ₁ K) :
    quotientRenameGradedAlgEquiv π hmap (Ideal.Quotient.mk I₁ f) =
      Ideal.Quotient.mk I₂ (MvPolynomial.rename π f) := rfl

private theorem isStrongLefschetzElement_of_ideal_eq {K σ : Type*} [Field K]
    {I₁ I₂ : Ideal (MvPolynomial σ K)} [GradedAlgebra (qPiece I₁)] [GradedAlgebra (qPiece I₂)]
    (hI : I₁ = I₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂) {f : MvPolynomial σ K}
    (h : GradedAlgebra.IsStrongLefschetzElement K (qPiece I₁) m₁ (Ideal.Quotient.mk I₁ f)) :
    GradedAlgebra.IsStrongLefschetzElement K (qPiece I₂) m₂ (Ideal.Quotient.mk I₂ f) := by
  let e := quotientRenameGradedAlgEquiv (_root_.Equiv.refl σ)
    (by simpa [rename_id] using hI :
      Ideal.map (MvPolynomial.rename (_root_.Equiv.refl σ)) I₁ = I₂)
  have h' := isStrongLefschetzElement_map e h
  rwa [hm, quotientRenameGradedAlgEquiv_mk,
    show MvPolynomial.rename (_root_.Equiv.refl σ) f = f by simp] at h'

private noncomputable def quotientSumTensorGradedAlgEquiv {K σ₁ σ₂ : Type*} [CommRing K]
    {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    {I : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K)}
    [GradedAlgebra (qPiece I₁)] [GradedAlgebra (qPiece I₂)] [GradedAlgebra (qPiece I)]
    (hsup : Ideal.map (MvPolynomial.rename Sum.inl) I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr) I₂ = I) :
    GradedAlgebra.tensorGrading (qPiece I₁) (qPiece I₂) ≃ₐᵍ[K] qPiece I :=
  let inlHom : MvPolynomial σ₁ K ⧸ I₁ →ₐ[K] MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K I).comp (MvPolynomial.rename Sum.inl))
      fun _ hg ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (hsup ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  let inrHom : MvPolynomial σ₂ K ⧸ I₂ →ₐ[K] MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ K I).comp (MvPolynomial.rename Sum.inr))
      fun _ hg ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (hsup ▸ Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg))
  let fwd := Algebra.TensorProduct.productMap inlHom inrHom
  let preBwd : MvPolynomial (σ₁ ⊕ σ₂) K →ₐ[K]
      (MvPolynomial σ₁ K ⧸ I₁) ⊗[K] (MvPolynomial σ₂ K ⧸ I₂) :=
    MvPolynomial.aeval (Sum.elim
      (fun v₁ ↦ Ideal.Quotient.mk I₁ (X v₁) ⊗ₜ[K] (1 : MvPolynomial σ₂ K ⧸ I₂))
      (fun v₂ ↦ (1 : MvPolynomial σ₁ K ⧸ I₁) ⊗ₜ[K] Ideal.Quotient.mk I₂ (X v₂)))
  have hpreL : preBwd.comp (MvPolynomial.rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K I₁) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp [preBwd]
  have hpreR : preBwd.comp (MvPolynomial.rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ K I₂) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp [preBwd]
  have hker : ∀ g ∈ I, preBwd g = 0 := by
    change I ≤ RingHom.ker preBwd.toRingHom
    rw [← hsup, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    refine ⟨fun f₁ hf₁ ↦ ?_, fun f₂ hf₂ ↦ ?_⟩
    · change (preBwd.comp (MvPolynomial.rename Sum.inl)) f₁ = 0
      rw [hpreL, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf₁, map_zero]
    · change (preBwd.comp (MvPolynomial.rename Sum.inr)) f₂ = 0
      rw [hpreR, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf₂, map_zero]
  let bwd := Ideal.Quotient.liftₐ I preBwd hker
  have hfb : fwd.comp bwd = AlgHom.id K _ := by
    have hmk : (fwd.comp bwd).comp (Ideal.Quotient.mkₐ K I) = Ideal.Quotient.mkₐ K I :=
      MvPolynomial.algHom_ext fun v ↦ by
        rcases v with v₁ | v₂
        · change fwd (preBwd (X (Sum.inl v₁))) = Ideal.Quotient.mk I (X (Sum.inl v₁))
          rw [show preBwd (X (Sum.inl v₁)) = Ideal.Quotient.mk I₁ (X v₁) ⊗ₜ[K] 1 by simp [preBwd],
            Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
          exact congrArg (Ideal.Quotient.mk I) (rename_X Sum.inl v₁)
        · change fwd (preBwd (X (Sum.inr v₂))) = Ideal.Quotient.mk I (X (Sum.inr v₂))
          rw [show preBwd (X (Sum.inr v₂)) = 1 ⊗ₜ[K] Ideal.Quotient.mk I₂ (X v₂) by simp [preBwd],
            Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
          exact congrArg (Ideal.Quotient.mk I) (rename_X Sum.inr v₂)
    ext z; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z; exact AlgHom.congr_fun hmk g
  have hbf : bwd.comp fwd = AlgHom.id K _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x₁ ↦ ?_) (AlgHom.ext fun x₂ ↦ ?_)
    · have h₁ : ((bwd.comp fwd).comp Algebra.TensorProduct.includeLeft).comp
          (Ideal.Quotient.mkₐ K I₁) =
          Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ K I₁) :=
        MvPolynomial.algHom_ext fun v₁ ↦ by
          change bwd (fwd (Ideal.Quotient.mk I₁ (X v₁) ⊗ₜ[K] 1)) =
            Ideal.Quotient.mk I₁ (X v₁) ⊗ₜ[K] 1
          rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
          change preBwd (MvPolynomial.rename Sum.inl (X v₁)) = _; simp [preBwd]
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁; exact AlgHom.congr_fun h₁ f₁
    · have h₂ : (((bwd.comp fwd).restrictScalars K).comp
          Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ K I₂) =
          (((AlgHom.id K _).restrictScalars K).comp
            Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ K I₂) :=
        MvPolynomial.algHom_ext fun v₂ ↦ by
          change bwd (fwd (1 ⊗ₜ[K] Ideal.Quotient.mk I₂ (X v₂))) =
            1 ⊗ₜ[K] Ideal.Quotient.mk I₂ (X v₂)
          rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
          change preBwd (MvPolynomial.rename Sum.inr (X v₂)) = _; simp [preBwd]
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂; exact AlgHom.congr_fun h₂ f₂
  let eqv := AlgEquiv.ofAlgHom fwd bwd hfb hbf
  { eqv, eqv.toAlgHom with
    map_mem := fun {n z} hz ↦ (GradedAlgebra.tensorGrading_le (qPiece I₁) (qPiece I₂)
      (C := (qPiece I n).comap fwd.toLinearMap) fun i j hij a ha b hb ↦ by
        obtain ⟨f₁, hf₁, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I₁).mp ha
        obtain ⟨f₂, hf₂, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I₂).mp hb
        change fwd (Ideal.Quotient.mk I₁ f₁ ⊗ₜ[K] Ideal.Quotient.mk I₂ f₂) ∈ qPiece I n
        rw [Algebra.TensorProduct.productMap_apply_tmul, ← hij]; dsimp only [inlHom, inrHom, qPiece]
        exact TauCeti.GradedAlgebra.mul_mem_quotientPiece (homogeneousSubmodule (σ₁ ⊕ σ₂) K) I
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule (σ₁ ⊕ σ₂) K) I
            ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_rename_apply Sum.inl hf₁)))
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule (σ₁ ⊕ σ₂) K) I
            ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_rename_apply Sum.inr hf₂)))) hz }

private lemma quotientSumTensorGradedAlgEquiv_tmul {K σ₁ σ₂ : Type*} [CommRing K]
    {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    {I : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K)}
    [GradedAlgebra (qPiece I₁)] [GradedAlgebra (qPiece I₂)] [GradedAlgebra (qPiece I)]
    (hsup : Ideal.map (MvPolynomial.rename Sum.inl) I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr) I₂ = I)
    (f₁ : MvPolynomial σ₁ K) (f₂ : MvPolynomial σ₂ K) :
    quotientSumTensorGradedAlgEquiv hsup
        (Ideal.Quotient.mk I₁ f₁ ⊗ₜ[K] Ideal.Quotient.mk I₂ f₂) =
      Ideal.Quotient.mk I (MvPolynomial.rename Sum.inl f₁ * MvPolynomial.rename Sum.inr f₂) := by
  let inlHom : MvPolynomial σ₁ K ⧸ I₁ →ₐ[K] MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K I).comp (MvPolynomial.rename Sum.inl))
      fun _ hg ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (hsup ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  let inrHom : MvPolynomial σ₂ K ⧸ I₂ →ₐ[K] MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ K I).comp (MvPolynomial.rename Sum.inr))
      fun _ hg ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (hsup ▸ Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg))
  change Algebra.TensorProduct.productMap inlHom inrHom
      (Ideal.Quotient.mk I₁ f₁ ⊗ₜ[K] Ideal.Quotient.mk I₂ f₂) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul]
  exact (map_mul (Ideal.Quotient.mk I) _ _).symm

private theorem isStrongLefschetzElement_bot_of_isEmpty {σ K : Type*} [IsEmpty σ] [Field K]
    [GradedAlgebra (qPiece (⊥ : Ideal (MvPolynomial σ K)))] :
    GradedAlgebra.IsStrongLefschetzElement K (qPiece (⊥ : Ideal (MvPolynomial σ K))) 0
      (0 : MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K))) := by
  have hbot_gt (j : ℕ) (hj : 0 < j) : qPiece (⊥ : Ideal (MvPolynomial σ K)) j = ⊥ := by
    rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro p hp
    rw [mem_homogeneousSubmodule] at hp; by_contra hp0
    exact hj.ne ((isHomogeneous_of_isEmpty (σ := σ) K p).inj_right hp (Ideal.mem_bot.not.mp hp0))
  have _ : FiniteDimensional K (MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K))) :=
    Module.Finite.equiv ((AlgEquiv.quotientBot K (MvPolynomial σ K)).trans
      (MvPolynomial.isEmptyAlgEquiv K σ)).toLinearEquiv.symm
  refine (GradedAlgebra.isStrongLefschetzElement_iff K _ 0).mpr
    ⟨hbot_gt, Submodule.zero_mem _, fun j d ↦ ?_, fun j hj ↦ ?_⟩
  · rcases d with _ | d
    · exact Or.inl fun x y hxy ↦ by simpa using hxy
    · exact Or.inr fun z ↦ ⟨0, Subtype.ext <| by
        simp only [map_zero, ZeroMemClass.coe_zero]
        exact ((Submodule.mem_bot K).mp (hbot_gt (j + (d + 1)) (by omega) ▸ z.2)).symm⟩
  · obtain rfl : j = 0 := Nat.le_zero.mp hj; simp

/-- Single-variable base case: for `0 < d` and any field `K`, `(Table.singleton d).ideal K` has
`Ideal.Quotient.mk _ (X 0)` as a strong Lefschetz element of top degree `d - 1`. -/
theorem Table.IsProper.isStrongLefschetzElement_singleton (K : Type*) [Field K] {d : ℕ}
    (hd : 0 < d) :
    GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 1) K)
        ((Table.singleton d).ideal K))
      (d - 1) (Ideal.Quotient.mk ((Table.singleton d).ideal K) (X 0)) := by
  set I := (Table.singleton d).ideal K
  have hpropI : IsProperTableIdeal I := isProperTableIdeal_iff.mpr
    ⟨GenTable.ofTable (Table.singleton d), by simp [hd], GenTable.ofTable_ideal K _⟩
  have _ : FiniteDimensional K (MvPolynomial (Fin 1) K ⧸ I) := hpropI.finiteDimensional_quotient
  have hspan_hom (j : ℕ) : homogeneousSubmodule (Fin 1) K j =
      Submodule.span K {(X (0 : Fin 1) : MvPolynomial _ K) ^ j} := by
    refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((mem_homogeneousSubmodule j _).mpr (isHomogeneous_X_pow (0 : Fin 1) j))))
    rw [mem_homogeneousSubmodule] at hp
    have hp_eq : p = p.coeff (Finsupp.single 0 j) • (X (0 : Fin 1) : MvPolynomial _ K) ^ j := by
      ext α; rw [Algebra.smul_def, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, mul_one,
        coeff_monomial]
      by_cases hα : α = Finsupp.single 0 j
      · subst hα; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hα h.symm)]; by_contra hne
        have hdeg := hp hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hdeg
        simp only [Fin.sum_univ_one, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        exact hα (Finsupp.ext fun i ↦ by fin_cases i; simpa using hdeg)
    rw [hp_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hpiece_span (j : ℕ) : qPiece I j =
      Submodule.span K {Ideal.Quotient.mk I ((X 0 : MvPolynomial (Fin 1) K) ^ j)} := by
    simpa using TauCeti.GradedAlgebra.quotientPiece_eq_span_image _ I (hspan_hom j)
  have hmem_iff (j : ℕ) : (X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ j ∈ I ↔ d ≤ j := by
    rw [X_pow_eq_monomial, ← mem_monomialUpperSet_iff (I := I),
      Table.mem_monomialUpperSet_ideal_iff]
    refine ⟨fun ⟨⟨⟨r, c⟩, _⟩, hle⟩ ↦ ?_, fun hle ↦ ⟨⟨(0, 0), le_rfl⟩, ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := ⟨Fin.eq_zero r, Fin.eq_zero c⟩
      simpa [Table.genExp_zero] using hle 0
    · change (Table.singleton d).genExp 0 0 ≤ Finsupp.single 0 j
      rw [Table.genExp_zero, Table.singleton_entry]
      exact Finsupp.single_le_iff.mpr (by simpa using hle)
  have hbot_ge (j : ℕ) (hj : d ≤ j) : qPiece I j = ⊥ := by
    rw [hpiece_span j, Submodule.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact (hmem_iff j).mpr hj
  have hfinrank_lt (j : ℕ) (hj : j < d) : Module.finrank K (qPiece I j) = 1 := by
    rw [hpiece_span j]; exact finrank_span_singleton fun h0 ↦
      (not_le_of_gt hj) ((hmem_iff j).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hℓ : Ideal.Quotient.mk I (X 0) ∈ qPiece I 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
      ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K 0))
  refine (GradedAlgebra.isStrongLefschetzElement_iff K _ (d - 1)).mpr
    ⟨fun j hj ↦ hbot_ge j (by omega), hℓ, fun j k ↦ Or.inr fun z ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjk : d ≤ j + k
    · refine ⟨0, Subtype.ext ?_⟩; simp only [map_zero, ZeroMemClass.coe_zero]
      exact ((Submodule.mem_bot K).mp (hbot_ge (j + k) hjk ▸ z.2)).symm
    · have hz : (z : MvPolynomial (Fin 1) K ⧸ I) ∈ qPiece I (j + k) := z.2
      rw [hpiece_span (j + k)] at hz; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
      refine ⟨c • ⟨Ideal.Quotient.mk I (X 0 ^ j), TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
        ((mem_homogeneousSubmodule j _).mpr (isHomogeneous_X_pow 0 j))⟩, Subtype.ext ?_⟩
      rw [map_smul, SetLike.val_smul, GradedAlgebra.coe_mulPowLinearMap, ← hc, ← map_pow]
      change c • (Ideal.Quotient.mk I (X 0 ^ k) * Ideal.Quotient.mk I (X 0 ^ j)) =
        c • Ideal.Quotient.mk I (X 0 ^ (j + k))
      rw [← map_mul, ← pow_add, add_comm k j]
  · rw [hfinrank_lt j (by omega), hfinrank_lt (d - 1 - j) (by omega)]

private lemma table_zero_ideal_eq_rowIdeal_zero {K : Type*} [CommSemiring K] {k : ℕ}
    (S : Table 0 k) : S.ideal K = S.rowIdeal K 0 := by
  rw [Table.ideal_def]; exact le_antisymm (iSup_le fun r ↦ by fin_cases r; exact le_rfl)
    (le_iSup (fun r : Fin 1 ↦ S.rowIdeal K r) 0)

private lemma singleton_ideal_eq_span {K : Type*} [CommSemiring K] (b : ℕ) :
    (Table.singleton b).ideal K = Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ b} := by
  rw [table_zero_ideal_eq_rowIdeal_zero, Table.rowIdeal_zero]; congr 1; ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, Table.singleton_entry]
  exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj.symm, fun hf ↦ ⟨0, hf.symm⟩⟩

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := Sum.rec (fun i ↦ by fin_cases i; rfl) Fin.cases_succ x
  right_inv x := Fin.cases rfl (fun _ ↦ rfl) x

private theorem isStrongLefschetzElement_span_X_zero_sup_map_succ {K : Type*} [Field K]
    [CharZero K] {m b m' : ℕ} (hb : 0 < b) {I' : Ideal (MvPolynomial (Fin m) K)}
    (hI' : I'.IsHomogeneous (homogeneousSubmodule (Fin m) K)) [GradedAlgebra (qPiece I')]
    (hSL' : GradedAlgebra.IsStrongLefschetzElement K (qPiece I') m'
      (Ideal.Quotient.mk I' (∑ j : Fin m, X j)))
    {J : Ideal (MvPolynomial (Fin (m + 1)) K)} [GradedAlgebra (qPiece J)]
    (hJ_eq : Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ^ b} ⊔
      Ideal.map (MvPolynomial.rename Fin.succ) I' = J) :
    GradedAlgebra.IsStrongLefschetzElement K (qPiece J) ((b - 1) + m')
      (Ideal.Quotient.mk J (∑ j : Fin (m + 1), X j)) := by
  set I₁ := (Table.singleton b).ideal K
  set S : Ideal (MvPolynomial (Fin 1 ⊕ Fin m) K) :=
    Ideal.map (MvPolynomial.rename Sum.inl) I₁ ⊔ Ideal.map (MvPolynomial.rename Sum.inr) I'
  have hS_hom : S.IsHomogeneous (homogeneousSubmodule (Fin 1 ⊕ Fin m) K) :=
    ((⟨_, isHomogeneous_map_rename Sum.inl ((Table.singleton b).isHomogeneous_ideal K)⟩ :
      HomogeneousIdeal _) ⊔ ⟨_, isHomogeneous_map_rename Sum.inr hI'⟩).isHomogeneous
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ S hS_hom
  let eSum := quotientSumTensorGradedAlgEquiv (I₁ := I₁) (I₂ := I') (I := S) rfl
  have hSL_S := isStrongLefschetzElement_map eSum
    ((Table.IsProper.isStrongLefschetzElement_singleton K hb).tensorProduct hSL')
  have hmap_SJ : Ideal.map (MvPolynomial.rename (finOneSumEquiv m)) S = J := by
    rw [← hJ_eq, Ideal.map_sup, map_rename_map_rename, map_rename_map_rename]
    refine congrArg₂ (· ⊔ ·) ?_ rfl
    dsimp only [I₁]; rw [singleton_ideal_eq_span, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun p ↦ Ideal.span ({p} : Set (MvPolynomial _ K))) (by simp [finOneSumEquiv])
  let eRen := quotientRenameGradedAlgEquiv (finOneSumEquiv m) hmap_SJ
  have hSL_J := isStrongLefschetzElement_map eRen hSL_S
  have hlin : eRen (eSum (Ideal.Quotient.mk I₁ (X 0) ⊗ₜ[K] 1 +
      1 ⊗ₜ[K] Ideal.Quotient.mk I' (∑ j : Fin m, X j))) =
      Ideal.Quotient.mk J (∑ j : Fin (m + 1), X j) := by
    have heSum : eSum (Ideal.Quotient.mk I₁ (X 0) ⊗ₜ[K] (1 : MvPolynomial (Fin m) K ⧸ I') +
        (1 : MvPolynomial (Fin 1) K ⧸ I₁) ⊗ₜ[K] Ideal.Quotient.mk I' (∑ j : Fin m, X j)) =
        Ideal.Quotient.mk S (X (Sum.inl 0) + ∑ j : Fin m, X (Sum.inr j)) := by
      rw [map_add, show (1 : MvPolynomial (Fin m) K ⧸ I') = Ideal.Quotient.mk I' 1 from rfl,
        show (1 : MvPolynomial (Fin 1) K ⧸ I₁) = Ideal.Quotient.mk I₁ 1 from rfl,
        quotientSumTensorGradedAlgEquiv_tmul, quotientSumTensorGradedAlgEquiv_tmul, ← map_add]
      congr 1; simp [map_sum]
    rw [heSum, quotientRenameGradedAlgEquiv_mk]; congr 1
    simp [map_add, map_sum, finOneSumEquiv, Fin.sum_univ_succ]
  rwa [hlin] at hSL_J

/-- `(0, n)`-table Strong Lefschetz property: for every proper `T : Table 0 n` over a
characteristic-zero field `K`, `Ideal.Quotient.mk (T.ideal K) (∑ j : Fin n, X j)` is a strong
Lefschetz element of top degree `T.socleDeg = (∑ j, T.entry 0 j) - n`. -/
theorem Table.IsProper.isStrongLefschetzElement_zero (K : Type*) [Field K] [CharZero K]
    {n : ℕ} {T : Table 0 n} (hT : T.IsProper) :
    GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K))
      T.socleDeg (Ideal.Quotient.mk (T.ideal K) (∑ j : Fin n, X j)) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 T.cols_pos)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hTeq : T = Table.singleton (T.entry 0 0) :=
        Table.ext (Matrix.ext fun r j ↦ by fin_cases r; fin_cases j; simp [Table.singleton_entry])
      rw [hTeq]; simpa [Table.singleton_socleDeg, Fin.sum_univ_one] using
        Table.IsProper.isStrongLefschetzElement_singleton K (hT.topEntry_pos 0)
    · let T' : Table 0 m := Table.zeroColors hm (fun j ↦ T.entry 0 j.succ)
      have hT' : T'.IsProper := (Table.zeroColors_isProper_iff hm _).mpr fun j ↦
        hT.topEntry_pos j.succ
      have hJ_eq :
          Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ^ T.entry 0 0} ⊔
            Ideal.map (MvPolynomial.rename Fin.succ) (T'.ideal K) = T.ideal K := by
        rw [table_zero_ideal_eq_rowIdeal_zero T, table_zero_ideal_eq_rowIdeal_zero T',
          T.rowIdeal_zero K, T'.rowIdeal_zero K, Ideal.map_span, ← Ideal.span_union]
        congr 1; ext f
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_range]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, by rw [map_pow, rename_X, show T'.entry 0 j = T.entry 0 j.succ from
              Table.zeroColors_entry hm _ 0 j]⟩
        · rintro ⟨j, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun j' ↦ Or.inr ⟨X j' ^ T'.entry 0 j', ⟨j', rfl⟩, by
            rw [map_pow, rename_X, show T'.entry 0 j' = T.entry 0 j'.succ from
              Table.zeroColors_entry hm _ 0 j']⟩) j
      have hSL := isStrongLefschetzElement_span_X_zero_sup_map_succ (hT.topEntry_pos 0)
        (T'.isHomogeneous_ideal K) (ih hT') hJ_eq
      have hdeg : (T.entry 0 0 - 1) + T'.socleDeg = T.socleDeg := by
        rw [Table.zeroColors_socleDeg, Table.socleDeg_def, Table.firstDiag_zero, Nat.sub_zero,
          Fin.sum_univ_succ]
        have hm_le : m ≤ ∑ j : Fin m, T.entry 0 j.succ := by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun (j : Fin m) _ ↦
            Nat.succ_le_of_lt (hT.topEntry_pos j.succ)
        have h0_pos := hT.topEntry_pos 0; omega
      rwa [hdeg] at hSL

end TransportAndTensor

/-! ### 3. Centered colon-quotient exact sequence and single-table Strong Lefschetz -/

section CenteredExactAndSingleTable

private theorem isStrongLefschetzElement_of_colon_sup_exact {K R : Type*} [Field K] [CommRing R]
    [Algebra K R] {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜]
    {I I_B J : Ideal R} (hI : I.IsHomogeneous 𝒜) [FiniteDimensional K (R ⧸ I)]
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece 𝒜 I)]
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece 𝒜 I_B)]
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece 𝒜 J)]
    {a : ℕ} (ha : 0 < a) {f L : R} (hf : f ∈ 𝒜 a) (hL : L ∈ 𝒜 1)
    (hIB_eq : I ⊔ Ideal.span {f} = I_B) (hJ_eq : I.colon ({f} : Set R) = J)
    {m m_C : ℕ} (hm : m_C + 2 * a = m)
    (hSL_B : GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 I_B) m (Ideal.Quotient.mk I_B L))
    (hSL_C : GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 J) m_C (Ideal.Quotient.mk J L)) :
    GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) m (Ideal.Quotient.mk I L) := by
  have _ : FiniteDimensional K (R ⧸ I_B) := hSL_B.finiteDimensional
  have _ : FiniteDimensional K (R ⧸ J) := hSL_C.finiteDimensional
  let π : R ⧸ I →ₐ[K] R ⧸ I_B := Ideal.Quotient.factorₐ K (hIB_eq ▸ le_sup_left)
  have hπ_mk (r : R) : π (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I_B r := rfl
  let proj (j : ℕ) : TauCeti.GradedAlgebra.quotientPiece 𝒜 I j →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I_B j :=
    { toFun := fun x ↦ ⟨π x.1, by
        obtain ⟨r, hr, hrx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.2
        rw [← hrx, hπ_mk]; exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I_B hr⟩
      map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul π c x.1) }
  have hproj_surj (j : ℕ) : Function.Surjective (proj j) := fun y ↦ by
    obtain ⟨r, hr, hry⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I_B).mp y.2
    exact ⟨⟨Ideal.Quotient.mk I r, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hr⟩,
      Subtype.ext hry⟩
  let iotRaw : R ⧸ J →ₗ[K] R ⧸ I :=
    (Submodule.liftQ J ((Submodule.mkQ I).comp (LinearMap.mulLeft R f)) fun g hg ↦ by
      rw [← hJ_eq, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hg
      exact (Submodule.Quotient.mk_eq_zero I).mpr hg).restrictScalars K
  have hiotRaw_mk (g : R) : iotRaw (Ideal.Quotient.mk J g) = Ideal.Quotient.mk I (f * g) := rfl
  have hiotRaw_inj : Function.Injective iotRaw := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, hiotRaw_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hJ_eq ▸ Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul, mul_comm] using hy))
  let iot (j : ℕ) (haj : a ≤ j) :
      TauCeti.GradedAlgebra.quotientPiece 𝒜 J (j - a) →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece 𝒜 I j :=
    { toFun := fun y ↦ ⟨iotRaw y.1, by
        obtain ⟨g, hg, hgy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.2
        rw [← hgy, hiotRaw_mk]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I
          (Nat.add_sub_of_le haj ▸ SetLike.mul_mem_graded hf hg)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add iotRaw x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul iotRaw c x.1) }
  have hiot_inj (j : ℕ) (haj : a ≤ j) : Function.Injective (iot j haj) :=
    fun x y hxy ↦ Subtype.ext (hiotRaw_inj (congrArg Subtype.val hxy))
  have hproj_inj_lt (j : ℕ) (hj : j < a) : Function.Injective (proj j) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨_, hx⟩ hker
    obtain ⟨r, hr, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hx
    obtain ⟨u, hu, _, hvf, rfl⟩ := Submodule.mem_sup.mp
      (hIB_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hker))
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvf
    have hsum_j : u + f * q = (DirectSum.decompose 𝒜 u j : R) +
        (DirectSum.decompose 𝒜 (f * q) j : R) := by
      rw [← AddMemClass.coe_add, ← DirectSum.add_apply, ← DirectSum.decompose_add,
        DirectSum.decompose_of_mem_same 𝒜 hr]
    have hna : ¬ a ≤ j := by omega
    simp only [decompose_mul_left_of_mem 𝒜 hf q j, hna, ↓reduceIte, add_zero] at hsum_j
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hsum_j ▸ hI j hu))
  have hker_eq_range (j : ℕ) (haj : a ≤ j) :
      LinearMap.ker (proj j) = LinearMap.range (iot j haj) := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rcases x with ⟨_, hxmem⟩
      obtain ⟨r, hr, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hxmem
      obtain ⟨u, hu, _, hvf, rfl⟩ := Submodule.mem_sup.mp
        (hIB_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx))
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hvf
      have hsum_j : u + f * q = (DirectSum.decompose 𝒜 u j : R) +
          f * (DirectSum.decompose 𝒜 q (j - a) : R) := by
        have hd : (DirectSum.decompose 𝒜 (u + f * q) j : R) = u + f * q :=
          DirectSum.decompose_of_mem_same 𝒜 hr
        simp only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          decompose_mul_left_of_mem 𝒜 hf q j, haj, ↓reduceIte] at hd; exact hd.symm
      refine ⟨⟨Ideal.Quotient.mk J (DirectSum.decompose 𝒜 q (j - a) : R),
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 J (SetLike.coe_mem _)⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk I (f * (DirectSum.decompose 𝒜 q (j - a) : R)) =
        Ideal.Quotient.mk I (u + f * q)
      rw [hsum_j, RingHom.map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hI j hu), zero_add]
    · rintro _ ⟨y, rfl⟩
      obtain ⟨g, _, hgy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.2
      rw [LinearMap.mem_ker]; ext1; change π (iotRaw y.1) = 0
      rw [← hgy, hiotRaw_mk, hπ_mk, Ideal.Quotient.eq_zero_iff_mem, ← hIB_eq]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩)
  have hfinrank (j : ℕ) :
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I j) =
        Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I_B j) +
          (if a ≤ j then
            Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 J (j - a)) else 0) := by
    split_ifs with haj
    · have hrn := LinearMap.finrank_range_add_finrank_ker (proj j)
      rw [LinearMap.range_eq_top.mpr (hproj_surj j), finrank_top, hker_eq_range j haj,
        LinearMap.finrank_range_of_inj (hiot_inj j haj)] at hrn; exact hrn.symm
    · rw [add_zero]; exact (LinearEquiv.ofBijective (proj j)
        ⟨hproj_inj_lt j (Nat.lt_of_not_ge haj), hproj_surj j⟩).finrank_eq
  have hbot_gt (j : ℕ) (hj : m < j) : TauCeti.GradedAlgebra.quotientPiece 𝒜 I j = ⊥ := by
    refine Submodule.finrank_eq_zero.mp ?_
    have haj : a ≤ j := by omega
    simp [hfinrank j, haj, hSL_B.grade_eq_bot j hj, hSL_C.grade_eq_bot (j - a) (by omega)]
  have hsymm (j : ℕ) (hj : j ≤ m) :
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I j) =
        Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m - j)) := by
    rw [hfinrank j, hfinrank (m - j), hSL_B.hilbert_symm j hj]; congr 1
    by_cases h1 : a ≤ j <;> by_cases h2 : a ≤ m - j
    · simp only [h1, h2, ↓reduceIte]
      rw [hSL_C.hilbert_symm (j - a) (by omega), show m_C - (j - a) = m - j - a by omega]
    · simp only [h1, h2, ↓reduceIte]; rw [hSL_C.grade_eq_bot (j - a) (by omega), finrank_bot]
    · simp only [h1, h2, ↓reduceIte]; rw [hSL_C.grade_eq_bot (m - j - a) (by omega), finrank_bot]
    · simp only [h1, h2, ↓reduceIte]
  have hℓI : Ideal.Quotient.mk I L ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hL
  have hbij_symm {j : ℕ} (hj2 : 2 * j ≤ m) :
      Function.Bijective (GradedAlgebra.mulPowLinearMap _ hℓI j (m - 2 * j)) := by
    set d := m - 2 * j
    have hinj : Function.Injective (GradedAlgebra.mulPowLinearMap _ hℓI j d) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have hproj_mul : GradedAlgebra.mulPowLinearMap _ hSL_B.mem_one j d (proj j x) = 0 := by
        ext1; change (Ideal.Quotient.mk I_B L) ^ d * π x.1 = 0
        simpa [map_mul, map_pow, hπ_mk] using
          congrArg π (congrArg Subtype.val hx : (Ideal.Quotient.mk I L) ^ d * x.1 = 0)
      have hpx0 : proj j x = 0 :=
        (hSL_B.injective_mulPowLinearMap (by omega : 2 * j + d ≤ m))
          (hproj_mul.trans (map_zero _).symm)
      by_cases haj : a ≤ j
      · obtain ⟨y, rfl⟩ := (hker_eq_range j haj ▸ hpx0 : x ∈ LinearMap.range (iot j haj))
        have hiot_mul : iotRaw ((GradedAlgebra.mulPowLinearMap _ hSL_C.mem_one (j - a) d y :
            R ⧸ J)) = 0 := by
          change iotRaw ((Ideal.Quotient.mk J L) ^ d * y.1) = 0
          obtain ⟨g, _, hgy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.2
          rw [← hgy, ← map_pow, ← map_mul, hiotRaw_mk,
            show f * (L ^ d * g) = L ^ d * (f * g) from mul_left_comm f (L ^ d) g,
            map_mul, map_pow, ← hiotRaw_mk, hgy]
          exact congrArg Subtype.val hx
        have hmul0 : GradedAlgebra.mulPowLinearMap _ hSL_C.mem_one (j - a) d y = 0 :=
          Subtype.ext (hiotRaw_inj (hiot_mul.trans iotRaw.map_zero.symm))
        have hy0 : y = 0 := (hSL_C.injective_mulPowLinearMap (by omega : 2 * (j - a) + d ≤ m_C))
          (hmul0.trans (map_zero _).symm); simp [hy0]
      · exact hproj_inj_lt j (Nat.lt_of_not_ge haj) (hpx0.trans (map_zero _).symm)
    have hfr_eq : Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I j) =
        Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I (j + d)) := by
      rw [show j + d = m - j by omega]; exact hsymm j (by omega)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hinj⟩
  refine (GradedAlgebra.isStrongLefschetzElement_iff K _ m).mpr ⟨hbot_gt, hℓI, fun j d ↦ ?_, hsymm⟩
  by_cases hjd : 2 * j + d ≤ m
  · left; intro x y hxy
    apply (hbij_symm (by omega : 2 * j ≤ m)).1; ext1
    have hfac (z : TauCeti.GradedAlgebra.quotientPiece 𝒜 I j) :
        (GradedAlgebra.mulPowLinearMap _ hℓI j (m - 2 * j) z : R ⧸ I) =
          (GradedAlgebra.mulPowLinearMap _ hℓI (j + d) (m - 2 * j - d)
            (GradedAlgebra.mulPowLinearMap _ hℓI j d z) : R ⧸ I) := by
      rw [GradedAlgebra.coe_mulPowLinearMap_mulPowLinearMap,
        show d + (m - 2 * j - d) = m - 2 * j by omega]
    rw [hfac x, hfac y, hxy]
  · right; intro z
    by_cases htop : m < j + d
    · refine ⟨0, Subtype.ext ?_⟩; simp only [map_zero, ZeroMemClass.coe_zero]
      exact ((Submodule.mem_bot K).mp (hbot_gt (j + d) htop ▸ z.2)).symm
    · set j' := m - (j + d)
      obtain ⟨w, hw⟩ := (hbij_symm (by omega : 2 * j' ≤ m)).2
        ⟨z.1, by simpa only [show j' + (m - 2 * j') = j + d by omega] using z.2⟩
      refine ⟨⟨(GradedAlgebra.mulPowLinearMap _ hℓI j' (j - j') w : R ⧸ I), by
        simpa only [show j' + (j - j') = j by omega] using
          (GradedAlgebra.mulPowLinearMap _ hℓI j' (j - j') w).2⟩, Subtype.ext ?_⟩
      have hfac := GradedAlgebra.coe_mulPowLinearMap_mulPowLinearMap _ hℓI j' (j - j') d w
      simp only [GradedAlgebra.coe_mulPowLinearMap] at hfac ⊢
      rw [hfac, show (j - j') + d = m - 2 * j' by omega]; exact congrArg Subtype.val hw

namespace Table

private def tailTable {s m : ℕ} (T : Table (s + 1) (m + 1)) : Table s m where
  lt_cols := Nat.lt_of_succ_lt_succ T.lt_cols
  entry := Matrix.of (Fin.cases
    (fun j' ↦ T.entry 0 j'.succ - T.entry 1 j'.succ)
    (fun v j' ↦ T.entry v.succ.succ j'.succ))
  entry_eq_zero_of_gt v j' hj := by
    dsimp; exact T.entry_eq_zero_of_gt v.succ j'.succ (Nat.succ_lt_succ hj)
  col_sum_le j' := by
    dsimp; have hcol := T.col_sum_le j'.succ; rw [Fin.sum_univ_succ] at hcol
    exact Nat.le_sub_of_add_le' hcol
  color_sum_eq k := by
    dsimp; have hck := T.color_sum_eq k.succ
    have hsum1 : (∑ u : Fin (s + 1) with u.1 < (k.succ).1,
          T.entry u.succ ⟨(k.succ).1, (k.succ).2.trans T.lt_cols⟩) =
        T.entry 1 ⟨k.1 + 1, Nat.succ_lt_succ (k.2.trans (Nat.lt_of_succ_lt_succ T.lt_cols))⟩ +
          ∑ i : Fin s with i.1 < k.1,
            T.entry i.succ.succ
              ⟨k.1 + 1, Nat.succ_lt_succ (k.2.trans (Nat.lt_of_succ_lt_succ T.lt_cols))⟩ := by
      simp only [Finset.sum_filter, Fin.val_succ, Fin.sum_univ_succ, Fin.val_zero,
        Nat.zero_lt_succ, ↓reduceIte, add_lt_add_iff_right]; rfl
    have hsum2 : (∑ j : Fin (m + 1) with (k.succ).1 < j.1, T.entry k.succ.succ j) =
        ∑ j' : Fin m with k.1 < j'.1, T.entry k.succ.succ j'.succ := by
      simp only [Finset.sum_filter, Fin.val_succ, Fin.sum_univ_succ, Fin.val_zero,
        Nat.not_lt_zero, ↓reduceIte, zero_add, add_lt_add_iff_right]
    have hdiag : (if h : (k.succ).1 + 1 < s + 1 then
          T.entry ⟨(k.succ).1 + 2, Nat.succ_lt_succ h⟩
            ⟨(k.succ).1 + 1, h.trans T.lt_cols⟩ else 0) =
        (if h : k.1 + 1 < s then
          T.entry ⟨k.1 + 1 + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ h)⟩
            ⟨k.1 + 1 + 1, Nat.succ_lt_succ (h.trans (Nat.lt_of_succ_lt_succ T.lt_cols))⟩
        else 0) := by
      simp only [Fin.val_succ]; split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
    rw [hsum1, hsum2, hdiag] at hck; simp only [Fin.val_succ] at hck; omega

private lemma genExp_succ_zero_apply {s m : ℕ} (T : Table (s + 1) (m + 1)) (r' : Fin (s + 1))
    (j : Fin (m + 1)) : T.genExp r'.succ j 0 = T.entry 0 0 - T.entry 1 0 := by
  rw [T.genExp_apply_of_lt r'.succ j 0 (Nat.zero_lt_succ r'.1)]; congr 1
  refine Finset.sum_eq_single 0 (fun u hu hne ↦ ?_) (fun hnot ↦ False.elim (hnot (by simp)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.le_zero] at hu
  exact False.elim (hne (Fin.ext hu))

private lemma tailTable_genExp_succ {s m : ℕ} (T : Table (s + 1) (m + 1)) (r' : Fin (s + 1))
    (j' : Fin m) :
    T.genExp r'.succ j'.succ = Finsupp.single 0 (T.entry 0 0 - T.entry 1 0) +
      (T.tailTable.genExp r' j').embDomain ⟨Fin.succ, Fin.succ_injective m⟩ := by
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  ext t; refine Fin.cases ?_ (fun t' ↦ ?_) t
  · have hemb0 : ((T.tailTable.genExp r' j').embDomain emb) 0 = 0 :=
      Finsupp.embDomain_of_notMem_range _ _ _ (by simp [emb])
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hemb0, add_zero]
    exact T.genExp_succ_zero_apply r' j'.succ
  · have h0 : (Finsupp.single (0 : Fin (m + 1)) (T.entry 0 0 - T.entry 1 0)) t'.succ = 0 := by
      simp [Fin.succ_ne_zero]
    rw [Finsupp.add_apply, h0, zero_add]
    change T.genExp r'.succ j'.succ t'.succ =
      Finsupp.embDomain emb (T.tailTable.genExp r' j') (emb t')
    rw [Finsupp.embDomain_apply_self, T.genExp_apply, T.tailTable.genExp_apply]
    have hcond : ((t'.succ).1 < (r'.succ).1 ∨ t'.succ = j'.succ) ↔ (t'.1 < r'.1 ∨ t' = j') := by
      simp [Fin.ext_iff]
    by_cases hc : t'.1 < r'.1 ∨ t' = j'
    · simp only [hcond.mpr hc, hc, ↓reduceIte]
      have hsum : (∑ u : Fin (s + 1) with u.1 < (r'.succ).1, T.entry u.succ t'.succ) =
          T.entry 1 t'.succ + ∑ v : Fin s with v.1 < r'.1, T.entry v.succ.succ t'.succ := by
        simp only [Finset.sum_filter, Fin.val_succ, Fin.sum_univ_succ, Fin.val_zero,
          Nat.zero_lt_succ, ↓reduceIte, add_lt_add_iff_right]; rfl
      rw [hsum]; dsimp [tailTable]; exact Nat.sub_add_eq _ _ _
    · simp only [mt hcond.mp hc, hc, ↓reduceIte]

private lemma color_sum_zero_tailTable {s m : ℕ} (T : Table (s + 1) (m + 1)) :
    T.entry 0 0 = (∑ j' : Fin m, T.entry 1 j'.succ) + T.tailTable.firstDiag := by
  have hc0 := T.color_sum_eq 0
  simp only [Fin.val_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add] at hc0
  have hs2 : (∑ j : Fin (m + 1) with 0 < j.1, T.entry (Fin.succ 0) j) =
      ∑ j' : Fin m, T.entry 1 j'.succ := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]; simp
  have hdiag : (if h : 1 < s + 1 then
        T.entry ⟨2, Nat.succ_lt_succ h⟩ ⟨1, h.trans T.lt_cols⟩ else 0) =
      T.tailTable.firstDiag := by
    rw [T.tailTable.firstDiag_def]
    split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  exact hc0.trans (congrArg₂ (· + ·) hs2 hdiag)

private lemma isMonomialIdeal_span_X_pow {K σ : Type*} [CommSemiring K] (i : σ) (d : ℕ) :
    IsMonomialIdeal (Ideal.span {(X i : MvPolynomial σ K) ^ d}) := by
  rw [X_pow_eq_monomial, ← Set.image_singleton (f := fun α : σ →₀ ℕ ↦ monomial α (1 : K))]
  exact isMonomialIdeal_span_monomial_image _

private lemma monomial_mem_span_X_pow_iff {K σ : Type*} [CommSemiring K] [Nontrivial K]
    (i : σ) (d : ℕ) (β : σ →₀ ℕ) :
    monomial β (1 : K) ∈ Ideal.span {(X i : MvPolynomial σ K) ^ d} ↔ d ≤ β i := by
  rw [X_pow_eq_monomial, ← Set.image_singleton (f := fun α : σ →₀ ℕ ↦ monomial α (1 : K)),
    mem_ideal_span_monomial_image]
  have hsupp : (monomial β (1 : K)).support = {β} := by
    classical rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h)]
  rw [hsupp]; simp [Finsupp.single_le_iff]

private lemma ideal_sup_span_X_zero_eq {K : Type*} [CommSemiring K] [Nontrivial K] {s m : ℕ}
    (T : Table (s + 1) (m + 1)) :
    T.ideal K ⊔ Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ^
        (T.entry 0 0 - T.entry 1 0)} =
      (Table.zeroColors T.cols_pos
        (Fin.cases (T.entry 0 0 - T.entry 1 0) (fun j' ↦ T.entry 0 j'.succ))).ideal K := by
  set a := T.entry 0 0 - T.entry 1 0
  set T_B := Table.zeroColors T.cols_pos (Fin.cases a (fun j' ↦ T.entry 0 j'.succ))
  have hspan_mon := isMonomialIdeal_span_X_pow (K := K) (0 : Fin (m + 1)) a
  refine (((T.isMonomialIdeal_ideal K).sup hspan_mon).ext_iff (T_B.isMonomialIdeal_ideal K)).mpr
    fun β ↦ ?_
  rw [(T.isMonomialIdeal_ideal K).monomial_mem_sup_iff hspan_mon,
    ← mem_monomialUpperSet_iff (R := K) (I := T.ideal K),
    ← mem_monomialUpperSet_iff (R := K) (I := T_B.ideal K),
    T.mem_monomialUpperSet_ideal_iff, T_B.mem_monomialUpperSet_ideal_iff,
    monomial_mem_span_X_pow_iff]
  constructor
  · rintro (⟨⟨⟨r, j⟩, hrj⟩, hle⟩ | haβ)
    · dsimp only at hrj hle
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · refine ⟨⟨(0, 0), le_rfl⟩, ?_⟩; dsimp only [T_B]
          rw [Table.genExp_zero, Table.zeroColors_entry, Fin.cases_zero, Finsupp.single_le_iff]
          have hd0 : T.entry 0 0 ≤ β 0 := by
            simpa [Table.genExp_zero, Finsupp.single_le_iff] using hle
          omega
        · refine ⟨⟨(0, j'.succ), Nat.zero_le _⟩, ?_⟩; dsimp only [T_B]
          simpa [Table.genExp_zero, Table.zeroColors_entry] using hle
      · refine ⟨⟨(0, 0), le_rfl⟩, ?_⟩; dsimp only [T_B]
        rw [Table.genExp_zero, Table.zeroColors_entry, Fin.cases_zero, Finsupp.single_le_iff]
        have h0 := hle 0; rwa [T.genExp_succ_zero_apply] at h0
    · refine ⟨⟨(0, 0), le_rfl⟩, ?_⟩; dsimp only [T_B]
      simpa [Table.genExp_zero, Table.zeroColors_entry, Finsupp.single_le_iff] using haβ
  · rintro ⟨⟨⟨r, j⟩, _⟩, hle⟩
    dsimp only [T_B] at hle
    obtain rfl : r = 0 := Fin.eq_zero r
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact Or.inr (by simpa [Table.genExp_zero, Table.zeroColors_entry,
        Finsupp.single_le_iff] using hle)
    · exact Or.inl ⟨⟨(0, j'.succ), Nat.zero_le _⟩, by
        simpa [Table.genExp_zero, Table.zeroColors_entry] using hle⟩

private lemma colon_single_zero_ideal_eq {K : Type*} [CommSemiring K] [Nontrivial K] {s m : ℕ}
    (T : Table (s + 1) (m + 1)) :
    (T.ideal K).colon ({monomial (Finsupp.single 0 (T.entry 0 0 - T.entry 1 0)) (1 : K)} : Set _) =
      Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ^ T.entry 1 0} ⊔
        Ideal.map (MvPolynomial.rename Fin.succ) (T.tailTable.ideal K) := by
  set a := T.entry 0 0 - T.entry 1 0
  set α₀ := T.entry 1 0
  have hα_le : α₀ ≤ T.entry 0 0 := by
    simpa [T.firstDiag_succ] using T.firstDiag_le_topEntry_zero (Nat.succ_pos s)
  have hmonL : IsMonomialIdeal
      ((T.ideal K).colon ({monomial (Finsupp.single 0 a) (1 : K)} : Set _)) :=
    (T.isMonomialIdeal_ideal K).isMonomialIdeal_colon_singleton_monomial _
  have hmonS := isMonomialIdeal_span_X_pow (K := K) (0 : Fin (m + 1)) α₀
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  rw [show Ideal.map (MvPolynomial.rename Fin.succ) (T.tailTable.ideal K) =
    T.tailTable.labeledIdeal K emb from (T.tailTable.labeledIdeal_def K emb).symm]
  have hmonR := T.tailTable.isMonomialIdeal_labeledIdeal K emb
  refine (hmonL.ext_iff (hmonS.sup hmonR)).mpr fun β ↦ ?_
  rw [hmonS.monomial_mem_sup_iff hmonR, Submodule.mem_colon_singleton, smul_eq_mul,
    monomial_mul_monomial, one_mul, ← mem_monomialUpperSet_iff (R := K) (I := T.ideal K),
    T.mem_monomialUpperSet_ideal_iff,
    ← mem_monomialUpperSet_iff (R := K) (I := T.tailTable.labeledIdeal K emb),
    T.tailTable.mem_monomialUpperSet_labeledIdeal_iff, monomial_mem_span_X_pow_iff]
  constructor
  · rintro ⟨⟨⟨r, j⟩, hrj⟩, hle⟩
    dsimp only at hrj hle
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · left; have h0 := hle 0
        simp only [Table.genExp_zero, Finsupp.add_apply, Finsupp.single_eq_same] at h0; omega
      · right; refine ⟨⟨(0, j'), Nat.zero_le _⟩, ?_⟩; dsimp only
        rw [Table.genExp_zero, Finsupp.embDomain_single, Finsupp.single_le_iff]
        have hj := hle j'.succ
        simp only [Table.genExp_zero, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_apply] at hj
        exact (Nat.sub_le _ _).trans hj
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact False.elim (Nat.not_succ_le_zero r'.1 hrj)
      · right; refine ⟨⟨(r', j'), Nat.le_of_succ_le_succ hrj⟩, fun t ↦ ?_⟩; dsimp only
        have ht := hle t
        rw [T.tailTable_genExp_succ, Finsupp.add_apply, Finsupp.add_apply] at ht
        dsimp only [a, emb] at ht ⊢; omega
  · rintro (hαβ | ⟨⟨⟨r', j'⟩, hr'j'⟩, hle⟩)
    · refine ⟨⟨(0, 0), le_rfl⟩, ?_⟩; dsimp only
      rw [Table.genExp_zero, Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · dsimp only at hr'j' hle
      refine ⟨⟨(r'.succ, j'.succ), Nat.succ_le_succ hr'j'⟩, fun t ↦ ?_⟩; dsimp only
      rw [T.tailTable_genExp_succ, Finsupp.add_apply, Finsupp.add_apply]
      have ht := hle t; dsimp only [a, emb] at ht ⊢; omega

/-- **Strong Lefschetz property and maximal socle degree for single tables.**
Over any characteristic-zero field `K`, for every proper single table `T : Table s n`, the linear
form `Ideal.Quotient.mk (T.ideal K) (∑ j : Fin n, X j)` is a strong Lefschetz element of
`MvPolynomial (Fin n) K ⧸ T.ideal K` with maximal socle degree
`T.socleDeg = (∑ j, d_j) - α_{1, 1} - n`. -/
theorem IsProper.isStrongLefschetzElement_sum_X (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} {T : Table s n} (hT : T.IsProper) :
    GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K))
      T.socleDeg (Ideal.Quotient.mk (T.ideal K) (∑ j : Fin n, X j)) := by
  induction s generalizing n with
  | zero => exact hT.isStrongLefschetzElement_zero K
  | succ s ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero T.cols_pos.ne'
    let d₀ := T.entry 0 0; let α₀ := T.entry 1 0
    have hfd : T.firstDiag = α₀ := T.firstDiag_succ
    have hd₀_pos : 0 < d₀ := hT.topEntry_pos 0
    have hα₀_le : α₀ ≤ d₀ := by simpa [hfd] using T.firstDiag_le_topEntry_zero (Nat.succ_pos s)
    let a := d₀ - α₀
    let T_B := Table.zeroColors T.cols_pos (Fin.cases a (fun j' ↦ T.entry 0 j'.succ))
    by_cases hα0 : α₀ = 0
    · have ha_eq : a = d₀ := by dsimp [a]; rw [hα0, Nat.sub_zero]
      have hsup : T.ideal K ⊔ Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial _ K) ^ a} =
          T.ideal K := sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (ha_eq ▸ T.X_pow_topEntry_mem_ideal K 0)))
      have hideal : T_B.ideal K = T.ideal K := T.ideal_sup_span_X_zero_eq.symm.trans hsup
      have hTB_prop : T_B.IsProper := (Table.zeroColors_isProper_iff T.cols_pos _).mpr
        (Fin.cases (ha_eq ▸ hd₀_pos) fun j' ↦ hT.topEntry_pos j'.succ)
      have hdeg : T_B.socleDeg = T.socleDeg := by
        rw [Table.zeroColors_socleDeg, T.socleDeg_def, hfd, hα0, Nat.sub_zero,
          Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, ha_eq]; rfl
      exact isStrongLefschetzElement_of_ideal_eq hideal hdeg
        (hTB_prop.isStrongLefschetzElement_zero K)
    · have hα_pos : 0 < α₀ := Nat.pos_of_ne_zero hα0
      have hsum_tail_sub :
          (∑ j' : Fin m, T.tailTable.entry 0 j') + ∑ j' : Fin m, T.entry 1 j'.succ =
            ∑ j' : Fin m, T.entry 0 j'.succ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hc := T.col_sum_le j'.succ; rw [Fin.sum_univ_succ] at hc
        exact Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) hc)
      have hc0 : d₀ = (∑ j' : Fin m, T.entry 1 j'.succ) + T.tailTable.firstDiag :=
        T.color_sum_zero_tailTable
      by_cases hαd : α₀ = d₀
      · have ha0 : a = 0 := by dsimp [a]; omega
        have hcol1 : (T.ideal K).colon
            ({monomial (Finsupp.single 0 a) (1 : K)} : Set _) = T.ideal K := by
          rw [ha0, Finsupp.single_zero, ← one_def]; ext f; simp [Submodule.mem_colon_singleton]
        have hJ_eq : Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial _ K) ^ α₀} ⊔
            Ideal.map (MvPolynomial.rename Fin.succ) (T.tailTable.ideal K) = T.ideal K :=
          (hcol1.symm.trans T.colon_single_zero_ideal_eq).symm
        have hTC_prop : T.tailTable.IsProper := isProper_iff.mpr fun ⟨⟨r', j'⟩, hr'j'⟩ hzero ↦
          isProper_iff.mp hT ⟨(r'.succ, j'.succ), Nat.succ_le_succ hr'j'⟩ <| by
            rw [T.tailTable_genExp_succ, show T.entry 0 0 - T.entry 1 0 = 0 from ha0,
              Finsupp.single_zero, zero_add, hzero, Finsupp.embDomain_zero]
        have hTC_le := hTC_prop.firstDiag_add_le_sum_topEntry
        have hdeg : (α₀ - 1) + T.tailTable.socleDeg = T.socleDeg := by
          rw [T.tailTable.socleDeg_def, T.socleDeg_def, hfd, Fin.sum_univ_succ]
          set SC := ∑ j : Fin m, T.tailTable.entry 0 j
          set S1 := ∑ j : Fin m, T.entry 1 j.succ
          set S0 := ∑ j : Fin m, T.entry 0 j.succ
          change (α₀ - 1) + (SC - T.tailTable.firstDiag - m) = (d₀ + S0) - α₀ - (m + 1); omega
        have hSL := isStrongLefschetzElement_span_X_zero_sup_map_succ hα_pos
          (T.tailTable.isHomogeneous_ideal K) (ih hTC_prop) hJ_eq
        rwa [hdeg] at hSL
      · have ha_pos : 0 < a := by dsimp [a]; omega
        have hTB_prop : T_B.IsProper := (Table.zeroColors_isProper_iff T.cols_pos _).mpr
          (Fin.cases ha_pos fun j' ↦ hT.topEntry_pos j'.succ)
        have hTB_deg : T_B.socleDeg = T.socleDeg := by
          rw [Table.zeroColors_socleDeg, T.socleDeg_def, hfd, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ]
          set S0 := ∑ i : Fin m, T.entry 0 i.succ
          change (a + S0) - (m + 1) = (d₀ + S0) - α₀ - (m + 1); dsimp [a]; omega
        by_cases hTC : T.tailTable.IsProper
        · set J := (T.ideal K).colon ({(X (0 : Fin (m + 1)) : MvPolynomial _ K) ^ a} : Set _)
          have hJ_mon : IsMonomialIdeal J := by
            change IsMonomialIdeal ((T.ideal K).colon _); rw [X_pow_eq_monomial]
            exact (T.isMonomialIdeal_ideal K).isMonomialIdeal_colon_singleton_monomial _
          let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ J hJ_mon.isHomogeneous
          have hJ_split : Ideal.span {(X (0 : Fin (m + 1)) : MvPolynomial _ K) ^ α₀} ⊔
              Ideal.map (MvPolynomial.rename Fin.succ) (T.tailTable.ideal K) = J := by
            symm; change ((T.ideal K).colon _) = _
            rw [X_pow_eq_monomial]; exact T.colon_single_zero_ideal_eq
          have hSL_C := isStrongLefschetzElement_span_X_zero_sup_map_succ hα_pos
            (T.tailTable.isHomogeneous_ideal K) (ih hTC) hJ_split
          have hSL_B := hTB_prop.isStrongLefschetzElement_zero K; rw [hTB_deg] at hSL_B
          have hTC_le := hTC.firstDiag_add_le_sum_topEntry
          have hm_eq : ((α₀ - 1) + T.tailTable.socleDeg) + 2 * a = T.socleDeg := by
            rw [T.tailTable.socleDeg_def, T.socleDeg_def, hfd, Fin.sum_univ_succ]
            set SC := ∑ j : Fin m, T.tailTable.entry 0 j
            set S1 := ∑ j : Fin m, T.entry 1 j.succ
            set S0 := ∑ j : Fin m, T.entry 0 j.succ
            change ((α₀ - 1) + (SC - T.tailTable.firstDiag - m)) + 2 * a =
              (d₀ + S0) - α₀ - (m + 1); dsimp [a]; omega
          have hpropI : IsProperTableIdeal (T.ideal K) := isProperTableIdeal_iff.mpr
            ⟨GenTable.ofTable T, (GenTable.ofTable_isProper_iff T).mpr hT,
              GenTable.ofTable_ideal K T⟩
          have _ : FiniteDimensional K (MvPolynomial (Fin (m + 1)) K ⧸ T.ideal K) :=
            hpropI.finiteDimensional_quotient
          exact isStrongLefschetzElement_of_colon_sup_exact (T.isHomogeneous_ideal K) ha_pos
            ((mem_homogeneousSubmodule a _).mpr (isHomogeneous_X_pow (0 : Fin (m + 1)) a))
            ((mem_homogeneousSubmodule 1 _).mpr
              (IsHomogeneous.sum Finset.univ (fun j ↦ X j) 1 fun j _ ↦ isHomogeneous_X K j))
            T.ideal_sup_span_X_zero_eq rfl hm_eq hSL_B hSL_C
        · have hTC_top : T.tailTable.ideal K = ⊤ := by
            by_contra hne; exact hTC ((T.tailTable.isProper_iff_ideal_ne_top K).mpr hne)
          have h1_mem : (1 : MvPolynomial (Fin (m + 1)) K) ∈
              (T.ideal K).colon ({monomial (Finsupp.single 0 a) (1 : K)} : Set _) := by
            rw [T.colon_single_zero_ideal_eq, hTC_top, Ideal.map_top, top_le_iff.mp le_sup_right]
            trivial
          rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul, ← X_pow_eq_monomial] at h1_mem
          have hideal : T_B.ideal K = T.ideal K := T.ideal_sup_span_X_zero_eq.symm.trans
            (sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1_mem)))
          exact isStrongLefschetzElement_of_ideal_eq hideal hTB_deg
            (hTB_prop.isStrongLefschetzElement_zero K)

/-- Over a characteristic-zero field `K`, every proper single table `T : Table s n` satisfies
`GradedAlgebra.HasStrongLefschetzNarrow` of maximal socle degree `T.socleDeg` with non-zero top
graded piece. -/
theorem IsProper.hasStrongLefschetzNarrow (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} {T : Table s n} (hT : T.IsProper) :
    GradedAlgebra.HasStrongLefschetzNarrow K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K))
      T.socleDeg ∧
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K)
      T.socleDeg ≠ ⊥ :=
  have hSL : GradedAlgebra.HasStrongLefschetzNarrow K (qPiece (T.ideal K)) T.socleDeg :=
    ⟨_, hT.isStrongLefschetzElement_sum_X K⟩
  ⟨hSL, quotientPiece_ne_bot_of_hasStrongLefschetzNarrow (T.isHomogeneous_ideal K)
    ((T.isProper_iff_ideal_ne_top K).mp hT) hSL⟩

/-- For every proper single table `T : Table s n` over a characteristic-zero field `K`,
`T.socleDeg` is the unique greatest non-vanishing graded degree of `MvPolynomial (Fin n) K ⧸ K(T)`.
-/
theorem IsProper.isGreatest_quotientPiece_ne_bot (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} {T : Table s n} (hT : T.IsProper) :
    IsGreatest
      {i : ℕ |
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K) i ≠ ⊥}
      T.socleDeg :=
  isGreatest_ne_bot_of_grade_eq_bot (hT.hasStrongLefschetzNarrow K).2
    (hT.isStrongLefschetzElement_sum_X K).grade_eq_bot

/-- Over a characteristic-zero field `K`, every proper single table `T : Table s n` satisfies
`HasNarrowSLP` at maximal socle degree `T.socleDeg`. -/
theorem IsProper.hasNarrowSLP (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} {T : Table s n} (hT : T.IsProper) :
    HasNarrowSLP K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin n) K) (T.ideal K))
      T.socleDeg :=
  let ⟨h1, h2⟩ := hT.hasStrongLefschetzNarrow K
  hasNarrowSLP_of_hasStrongLefschetzNarrow
    (isStandardGraded_quotientPiece (T.isHomogeneous_ideal K)) h1 h2

end Table
end CenteredExactAndSingleTable

/-! ### 4. Generalised tables and proper table ideals -/

section GenTableAndIdeals

private noncomputable def comapLabeledTable {σ τ : Type u} (L : LabeledTable σ) (f : τ ↪ σ)
    (hrange : Set.range L.vars ⊆ Set.range f) : LabeledTable τ where
  s := L.s; m := L.m; table := L.table
  vars := ⟨fun j ↦ (hrange ⟨j, rfl⟩).choose, fun j₁ j₂ h ↦ L.vars.injective <|
    (hrange ⟨j₁, rfl⟩).choose_spec.symm.trans
      ((congrArg f h).trans (hrange ⟨j₂, rfl⟩).choose_spec)⟩

private lemma comapLabeledTable_vars_apply {σ τ : Type u} (L : LabeledTable σ) (f : τ ↪ σ)
    (hrange : Set.range L.vars ⊆ Set.range f) (j : Fin L.m) :
    f ((comapLabeledTable L f hrange).vars j) = L.vars j := (hrange ⟨j, rfl⟩).choose_spec

private lemma map_rename_comapLabeledTable_ideal (K : Type*) [CommSemiring K] {σ τ : Type u}
    (L : LabeledTable σ) (f : τ ↪ σ) (hrange : Set.range L.vars ⊆ Set.range f) :
    Ideal.map (MvPolynomial.rename f) ((comapLabeledTable L f hrange).ideal K) = L.ideal K := by
  rw [LabeledTable.ideal_def, LabeledTable.ideal_def, Table.labeledIdeal_def,
    Table.labeledIdeal_def, map_rename_map_rename]
  congr 2; ext j; exact comapLabeledTable_vars_apply L f hrange j

private lemma biSup_cons {α β : Type*} [CompleteLattice β] (x : α) (ys : List α) (g : α → β) :
    (⨆ a ∈ (x :: ys), g a) = g x ⊔ ⨆ a ∈ ys, g a :=
  le_antisymm (iSup₂_le fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ le_sup_left)
      fun h ↦ (le_iSup₂ (f := fun b (_ : b ∈ ys) ↦ g b) a h).trans le_sup_right)
    (sup_le (le_iSup₂ (f := fun b (_ : b ∈ x :: ys) ↦ g b) x List.mem_cons_self)
      (iSup₂_le fun a ha ↦ le_iSup₂ (f := fun b (_ : b ∈ x :: ys) ↦ g b) a
        (List.mem_cons_of_mem x ha)))

/-- Over a characteristic-zero field `K` and finite variable set `[Fintype σ]`, for every proper
generalised table `G : GenTable σ`, `Ideal.Quotient.mk (G.ideal K) (∑ v : σ, X v)` is a strong
Lefschetz element of `MvPolynomial σ K ⧸ G.ideal K` of top degree
`G.socleDeg = (G.components.map LabeledTable.socleDeg).sum`. -/
theorem GenTable.IsProper.isStrongLefschetzElement_sum_X (K : Type*) [Field K] [CharZero K]
    {σ : Type u} [Fintype σ] {G : GenTable σ} (hG : G.IsProper) :
    GradedAlgebra.IsStrongLefschetzElement K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K))
      G.socleDeg (Ideal.Quotient.mk (G.ideal K) (∑ v : σ, X v)) := by
  suffices hlen : ∀ (k : ℕ) {τ : Type u} [Fintype τ] (H : GenTable τ),
      H.components.length = k → H.IsProper →
        GradedAlgebra.IsStrongLefschetzElement K (qPiece (H.ideal K)) H.socleDeg
          (Ideal.Quotient.mk (H.ideal K) (∑ v : τ, X v)) from
    hlen G.components.length G rfl hG
  intro k; induction k with
  | zero =>
    intro τ _ H hlen _
    have hnil : H.components = [] := List.eq_nil_of_length_eq_zero hlen
    have _ : IsEmpty τ := ⟨fun v ↦ by
      have hv : v ∈ (Set.univ : Set τ) := Set.mem_univ v
      rw [← H.iUnion_vars_eq_univ, hnil] at hv; simp at hv⟩
    have hI : (⊥ : Ideal (MvPolynomial τ K)) = H.ideal K := by rw [H.ideal_def K, hnil]; rfl
    have hdeg : 0 = H.socleDeg := by rw [H.socleDeg_def, hnil]; rfl
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule τ K) ⊥
      isMonomialIdeal_bot.isHomogeneous
    have h0 := isStrongLefschetzElement_bot_of_isEmpty (σ := τ) (K := K)
    have hsum0 : (∑ v : τ, (X v : MvPolynomial τ K)) = 0 := by simp
    rw [← RingHom.map_zero (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial τ K))), ← hsum0] at h0
    exact isStrongLefschetzElement_of_ideal_eq hI hdeg h0
  | succ k ih =>
    intro τ _ H hlen hH; classical
    rcases hcons : H.components with _ | ⟨L, xs⟩
    · simp [hcons] at hlen
    have hlen_xs : xs.length = k := by simpa [hcons] using hlen
    let S₁ : Set τ := Set.range L.vars
    let S₂ : Set τ := ⋃ A ∈ xs, Set.range A.vars
    have hpw := List.pairwise_cons.mp (hcons ▸ H.pairwise_disjoint)
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_iUnion₂_right.mpr fun A hA ↦ hpw.1 A hA
    have hunion : S₁ ∪ S₂ = Set.univ := by rw [← H.iUnion_vars_eq_univ, hcons]; ext v; simp [S₁, S₂]
    let eL : Fin L.m ≃ ↥S₁ := _root_.Equiv.ofInjective L.vars L.vars.injective
    let I₁ : Ideal (MvPolynomial ↥S₁ K) := L.table.labeledIdeal K eL.toEmbedding
    have hL_prop : L.table.IsProper :=
      L.isProper_iff.mp (GenTable.isProper_iff.mp hH L (hcons ▸ List.mem_cons_self))
    let eRen₁ := quotientRenameGradedAlgEquiv eL (L.table.labeledIdeal_def K eL.toEmbedding).symm
    have hSL₁ := isStrongLefschetzElement_map eRen₁ (hL_prop.isStrongLefschetzElement_sum_X K)
    have hlin₁ : eRen₁ (Ideal.Quotient.mk (L.table.ideal K) (∑ j : Fin L.m, X j)) =
        Ideal.Quotient.mk I₁ (∑ x : ↥S₁, X x) := by
      rw [quotientRenameGradedAlgEquiv_mk]; congr 1; rw [map_sum]; simp_rw [rename_X]
      exact _root_.Equiv.sum_comp eL (fun x : ↥S₁ ↦ (X x : MvPolynomial ↥S₁ K))
    rw [hlin₁, ← L.socleDeg_def] at hSL₁
    let f₂ : ↥S₂ ↪ τ := Function.Embedding.subtype (· ∈ S₂)
    have hsub₂ (A : LabeledTable τ) (hA : A ∈ xs) : Set.range A.vars ⊆ Set.range f₂ := by
      rintro _ ⟨j, rfl⟩; exact ⟨⟨A.vars j, Set.mem_iUnion₂.mpr ⟨A, hA, j, rfl⟩⟩, rfl⟩
    have hmap_att : xs.attach.map Subtype.val = xs := by simp
    let H' : GenTable ↥S₂ :=
      { components := xs.attach.map fun p ↦ comapLabeledTable p.1 f₂ (hsub₂ p.1 p.2)
        pairwise_disjoint := by
          rw [List.pairwise_map]
          have hpw_att := (List.pairwise_map (R := fun A₁ A₂ : LabeledTable τ ↦
            Disjoint (Set.range A₁.vars) (Set.range A₂.vars))
            (f := Subtype.val) (l := xs.attach)).mp (hmap_att.symm ▸ hpw.2)
          refine hpw_att.imp fun {a b} hd ↦ ?_
          rw [Set.disjoint_left] at hd ⊢
          rintro x ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
          exact hd ⟨j₁, (comapLabeledTable_vars_apply a.1 f₂ _ j₁).symm⟩
            ⟨j₂, (comapLabeledTable_vars_apply b.1 f₂ _ j₂).symm.trans (congrArg f₂ hj₂)⟩
        iUnion_vars_eq_univ := by
          ext ⟨v, hv⟩
          simp only [Set.mem_univ, iff_true, Set.mem_iUnion, List.mem_map, List.mem_attach,
            true_and, Subtype.exists]
          obtain ⟨A, hA, j, rfl⟩ := Set.mem_iUnion₂.mp hv
          exact ⟨comapLabeledTable A f₂ (hsub₂ A hA), ⟨A, hA, rfl⟩, j,
            Subtype.ext (comapLabeledTable_vars_apply A f₂ (hsub₂ A hA) j)⟩ }
    have hH'_prop : H'.IsProper := GenTable.isProper_iff.mpr <| by
      rintro B hB
      simp only [H', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hB
      obtain ⟨A, hA, rfl⟩ := hB
      exact (comapLabeledTable A f₂ (hsub₂ A hA)).isProper_iff.mpr
        (A.isProper_iff.mp (GenTable.isProper_iff.mp hH A (hcons ▸ List.mem_cons_of_mem L hA)))
    have hSL₂ := ih H' (by simp [H', hlen_xs]) hH'_prop
    set S : Ideal (MvPolynomial (↥S₁ ⊕ ↥S₂) K) :=
      Ideal.map (MvPolynomial.rename Sum.inl) I₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr) (H'.ideal K)
    have hS_hom : S.IsHomogeneous (homogeneousSubmodule (↥S₁ ⊕ ↥S₂) K) :=
      ((⟨_, isHomogeneous_map_rename Sum.inl (L.table.isHomogeneous_labeledIdeal K _)⟩ :
        HomogeneousIdeal _) ⊔
        ⟨_, isHomogeneous_map_rename Sum.inr (H'.isHomogeneous_ideal K)⟩).isHomogeneous
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ S hS_hom
    let eSumAlg := quotientSumTensorGradedAlgEquiv (I₁ := I₁) (I₂ := H'.ideal K) (I := S) rfl
    have hSL_S := isStrongLefschetzElement_map eSumAlg (hSL₁.tensorProduct hSL₂)
    let eTau : ↥S₁ ⊕ ↥S₂ ≃ τ :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if hv : v ∈ S₁ then .inl ⟨v, hv⟩ else
          .inr ⟨v, (hunion ▸ Set.mem_univ v).resolve_left hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · simp [Set.disjoint_right.mp hdisj hv]
        right_inv := fun v ↦ by by_cases hv : v ∈ S₁ <;> simp [hv] }
    have hmap_I₁ : Ideal.map (MvPolynomial.rename (eTau ∘ Sum.inl)) I₁ = L.ideal K := by
      dsimp [I₁]
      rw [LabeledTable.ideal_def, Table.labeledIdeal_def, Table.labeledIdeal_def,
        map_rename_map_rename]
      rfl
    have hmap_H' : Ideal.map (MvPolynomial.rename (eTau ∘ Sum.inr)) (H'.ideal K) =
        ⨆ A ∈ xs, A.ideal K := by
      have hfn : (eTau ∘ Sum.inr) = f₂ := rfl
      rw [hfn, H'.ideal_eq_biSup K]; simp_rw [Ideal.map_iSup]
      refine le_antisymm (iSup_le fun B ↦ iSup_le fun hB ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
      · simp only [H', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hB
        obtain ⟨A, hA, rfl⟩ := hB
        rw [map_rename_comapLabeledTable_ideal K A f₂ (hsub₂ A hA)]
        exact le_iSup₂ (f := fun C (_ : C ∈ xs) ↦ C.ideal K) A hA
      · rw [← map_rename_comapLabeledTable_ideal K A f₂ (hsub₂ A hA)]
        refine le_iSup_of_le (comapLabeledTable A f₂ (hsub₂ A hA)) (le_iSup_of_le ?_ le_rfl)
        simp only [H', List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨A, hA, rfl⟩
    have hmap_SH : Ideal.map (MvPolynomial.rename eTau) S = H.ideal K := by
      rw [Ideal.map_sup, map_rename_map_rename, map_rename_map_rename, hmap_I₁, hmap_H',
        H.ideal_eq_biSup K, hcons, biSup_cons]
    let eRenH := quotientRenameGradedAlgEquiv eTau hmap_SH
    have hSL_H := isStrongLefschetzElement_map eRenH hSL_S
    have hdeg : L.socleDeg + H'.socleDeg = H.socleDeg := by
      rw [H.socleDeg_def, hcons, List.map_cons, List.sum_cons, H'.socleDeg_def]; congr 1
      have hfun : (LabeledTable.socleDeg ∘ fun p : {x // x ∈ xs} ↦
          comapLabeledTable p.1 f₂ (hsub₂ p.1 p.2)) = LabeledTable.socleDeg ∘ Subtype.val :=
        funext fun p ↦ by
          dsimp [comapLabeledTable]
          exact (LabeledTable.mk_socleDeg _ _ _ _).trans p.1.socleDeg_def.symm
      dsimp only [H']; rw [List.map_map, hfun, ← List.map_map, hmap_att]
    have hlin : eRenH (eSumAlg (Ideal.Quotient.mk I₁ (∑ x : ↥S₁, X x) ⊗ₜ[K] 1 +
        1 ⊗ₜ[K] Ideal.Quotient.mk (H'.ideal K) (∑ y : ↥S₂, X y))) =
        Ideal.Quotient.mk (H.ideal K) (∑ v : τ, X v) := by
      have heS : eSumAlg (Ideal.Quotient.mk I₁ (∑ x : ↥S₁, X x) ⊗ₜ[K]
            (1 : MvPolynomial ↥S₂ K ⧸ H'.ideal K) +
          (1 : MvPolynomial ↥S₁ K ⧸ I₁) ⊗ₜ[K]
            Ideal.Quotient.mk (H'.ideal K) (∑ y : ↥S₂, X y)) =
          Ideal.Quotient.mk S (∑ z : ↥S₁ ⊕ ↥S₂, X z) := by
        rw [map_add,
          show (1 : MvPolynomial ↥S₂ K ⧸ H'.ideal K) = Ideal.Quotient.mk _ 1 from rfl,
          show (1 : MvPolynomial ↥S₁ K ⧸ I₁) = Ideal.Quotient.mk _ 1 from rfl,
          quotientSumTensorGradedAlgEquiv_tmul, quotientSumTensorGradedAlgEquiv_tmul, ← map_add]
        congr 1; simp [map_sum, Fintype.sum_sum_type]
      rw [heS, quotientRenameGradedAlgEquiv_mk]; congr 1; rw [map_sum]; simp_rw [rename_X]
      exact Equiv.sum_comp eTau (fun v : τ ↦ (X v : MvPolynomial τ K))
    rwa [hdeg, hlin] at hSL_H

/-- **Narrow Strong Lefschetz property for proper generalised tables.** Over any characteristic-zero
field `K` and finite variable set `[Finite σ]`, every proper `G : GenTable σ` satisfies
`GradedAlgebra.HasStrongLefschetzNarrow` with maximal socle degree
`G.socleDeg = (G.components.map LabeledTable.socleDeg).sum` and non-zero top graded piece. -/
theorem GenTable.IsProper.hasStrongLefschetzNarrow (K : Type*) [Field K] [CharZero K]
    {σ : Type*} [Finite σ] {G : GenTable σ} (hG : G.IsProper) :
    GradedAlgebra.HasStrongLefschetzNarrow K
      (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K)) G.socleDeg ∧
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K) G.socleDeg ≠ ⊥ := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have hSL : GradedAlgebra.HasStrongLefschetzNarrow K (qPiece (G.ideal K)) G.socleDeg :=
    ⟨_, hG.isStrongLefschetzElement_sum_X K⟩
  exact ⟨hSL, quotientPiece_ne_bot_of_hasStrongLefschetzNarrow (G.isHomogeneous_ideal K)
    ((G.isProper_iff_ideal_ne_top K).mp hG) hSL⟩

/-- For every proper generalised table `G : GenTable σ` over a characteristic-zero field `K` and
`[Finite σ]`, `G.socleDeg` is the unique greatest non-vanishing graded degree of
`MvPolynomial σ K ⧸ G.ideal K`. -/
theorem GenTable.IsProper.isGreatest_quotientPiece_ne_bot (K : Type*) [Field K] [CharZero K]
    {σ : Type*} [Finite σ] {G : GenTable σ} (hG : G.IsProper) :
    IsGreatest {i : ℕ |
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K) i ≠ ⊥}
      G.socleDeg := by
  let _ : Fintype σ := Fintype.ofFinite σ
  exact isGreatest_ne_bot_of_grade_eq_bot (hG.hasStrongLefschetzNarrow K).2
    (hG.isStrongLefschetzElement_sum_X K).grade_eq_bot

/-- Over a characteristic-zero field `K` and `[Finite σ]`, every proper generalised table
`G : GenTable σ` satisfies `HasNarrowSLP` at maximal socle degree `G.socleDeg`. -/
theorem GenTable.IsProper.hasNarrowSLP (K : Type*) [Field K] [CharZero K]
    {σ : Type*} [Finite σ] {G : GenTable σ} (hG : G.IsProper) :
    HasNarrowSLP K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) (G.ideal K))
      G.socleDeg :=
  let ⟨h1, h2⟩ := hG.hasStrongLefschetzNarrow K
  hasNarrowSLP_of_hasStrongLefschetzNarrow
    (isStandardGraded_quotientPiece (G.isHomogeneous_ideal K)) h1 h2

/-- Any two proper generalised tables over `[Finite σ]` defining the same ideal over a
characteristic-zero field `K` have equal maximal socle degrees. -/
theorem GenTable.IsProper.socleDeg_eq_of_ideal_eq {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {G₁ G₂ : GenTable σ} (hG₁ : G₁.IsProper) (hG₂ : G₂.IsProper)
    (heq : G₁.ideal K = G₂.ideal K) : G₁.socleDeg = G₂.socleDeg := by
  have hg₁ := hG₁.isGreatest_quotientPiece_ne_bot K
  have hg₂ := hG₂.isGreatest_quotientPiece_ne_bot K
  rw [← heq] at hg₂; exact hg₁.unique hg₂

/-- **Narrow Strong Lefschetz property and maximal socle degree for proper table ideals.** Over any
characteristic-zero field `K` and finite variable set `[Finite σ]`, every proper table ideal `I` in
`MvPolynomial σ K` possesses a unique maximal socle degree `c` at which `MvPolynomial σ K ⧸ I`
satisfies both `GradedAlgebra.HasStrongLefschetzNarrow` and `HasNarrowSLP`, and `c` equals
`(G.components.map LabeledTable.socleDeg).sum` for every proper generalised table `G` with
`G.ideal K = I`. -/
theorem IsProperTableIdeal.exists_hasStrongLefschetzNarrow {σ K : Type*} [Finite σ] [Field K]
    [CharZero K] {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) :
    let := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I
      hI.isTableIdeal.isHomogeneous
    ∃! c : ℕ,
      GradedAlgebra.HasStrongLefschetzNarrow K
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I) c ∧
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I c ≠ ⊥ ∧
      HasNarrowSLP K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I) c ∧
      (∀ G : GenTable σ, G.IsProper → G.ideal K = I →
        c = (G.components.map LabeledTable.socleDeg).sum) := by
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I
    hI.isTableIdeal.isHomogeneous
  obtain ⟨G₀, hG₀, hG₀_eq⟩ := isProperTableIdeal_iff.mp hI
  refine ⟨G₀.socleDeg, ?_, fun c hc ↦ (hc.2.2.2 G₀ hG₀ hG₀_eq).trans G₀.socleDeg_def.symm⟩
  subst hG₀_eq; obtain ⟨hSL, hne⟩ := hG₀.hasStrongLefschetzNarrow K
  exact ⟨hSL, hne, hasNarrowSLP_of_hasStrongLefschetzNarrow
    (isStandardGraded_quotientPiece (G₀.isHomogeneous_ideal K)) hSL hne,
    fun G hG hGeq ↦ (hG₀.socleDeg_eq_of_ideal_eq hG hGeq.symm).trans G.socleDeg_def⟩

end GenTableAndIdeals
end Papers.arxiv_2109_11417
