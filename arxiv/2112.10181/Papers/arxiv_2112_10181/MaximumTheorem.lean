module

/-
Source paper attribution (adapted work):
  Author: Zsolt Páles.
  Title: "A maximum theorem for generalized convex functions",
  arXiv:2112.10181 (arXiv:2112.10181v1, 2021-12-19), https://arxiv.org/abs/2112.10181v1.
  Copyright © 2021 Zsolt Páles; source licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
  Provided without warranties per Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0.
  Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  of the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2112_10181.GeneralizedConvex

import Mathlib.Analysis.Convex.Radon
import Papers.arxiv_2112_10181.ConvexSubdifferential

/-!
# The Discrete Maximum Problem and Páles's Generalized Convex Maximum Theorem

This module formalizes the Fuchssteiner–Lusky subadditive maximum theorem (Section 1), the general
discrete maximum problem and its Helly characterization (Section 2), and Páles's Maximum Theorem
for generalized `(op, p, q)`-convex functions (Section 3) from Zsolt Páles,
*"A maximum theorem for generalized convex functions"* (`arXiv:2112.10181v1`), in Lean with
standard axioms:

1. **The discrete maximum property**: `HasDiscreteMaxProperty F` expresses that every finite
   nonempty tuple of functions in `F ⊆ (X → ℝ)` with nonnegative pointwise maximum admits a
   nonnegative standard-simplex convex combination. On any nontrivial domain `X`, the family
   `Set.univ` of all real-valued functions fails `HasDiscreteMaxProperty` via a two-set partition
   witness (`exists_partition_pair_max_zero_and_comb_neg`,
   `not_hasDiscreteMaxProperty_univ`, `hasDiscreteMaxProperty_univ_iff`), whereas
   convex functions on convex sets satisfy it (`hasDiscreteMaxProperty_convexOn`,
   `hasDiscreteMaxProperty_convexOn_univ`).
2. **Helly characterization of nonnegative convex combinations**: a finite family `f₁, ..., fₙ`
   admits a nonnegative standard-simplex combination on `X` if and only if for every `n`-tuple of
   evaluation points `x₁, ..., xₙ ∈ X` and every simplex weight `t`, the maximum over `i` of
   `∑ j, t j * f i (x j)` is nonnegative (`exists_stdSimplex_fin_nonneg_sum_iff`,
   `exists_stdSimplex_nonneg_sum_iff`), proved via Helly's theorem for compact convex sets
   in `ℝⁿ⁻¹` and the Dubovitskii–Milyutin Maximum Theorem. Specializing to `n = 2` yields the
   two-function minimax criterion (`exists_unitInterval_nonneg_comb_iff`).
3. **Maximum Theorems for generalized convex and subadditive functions**: combining the density of
   `genConvexWeightSet op p q` in `[0, 1]` with the two-function criterion proves the
   two-function generalized convex Maximum Theorem
   (`exists_unitInterval_nonneg_comb_of_isGenConvex`), and induction on `n` using finite-max
   closure (`IsGenConvex.finsetSupFun`) establishes Páles's discrete Maximum Theorem
   (`pales_genConvex_max`, `pales_genConvex_max_weights`,
   `exists_stdSimplex_nonneg_sum_of_isGenConvex`,
   `hasDiscreteMaxProperty_isGenConvex`) and its Fuchssteiner–Lusky subadditive
   specialization (`fuchssteiner_lusky_subadditive_max`,
   `exists_stdSimplex_nonneg_sum_of_subadditive`,
   `hasDiscreteMaxProperty_subadditive`).

## Main declarations

- `Papers.«arxiv_2112_10181».HasDiscreteMaxProperty`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_def`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_iff`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_iff_fintype`,
  `Papers.«arxiv_2112_10181».HasDiscreteMaxProperty.exists_stdSimplex_of_fintype`,
  `Papers.«arxiv_2112_10181».HasDiscreteMaxProperty.anti`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_convexOn`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_convexOn_univ`.
- `Papers.«arxiv_2112_10181».exists_partition_pair_max_zero_and_comb_neg`,
  `Papers.«arxiv_2112_10181».not_hasDiscreteMaxProperty_univ`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_univ_iff`.
- `Papers.«arxiv_2112_10181».exists_stdSimplex_fin_nonneg_sum_iff`,
  `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_iff`,
  `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_iff`.
- `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_of_isGenConvex`,
  `Papers.«arxiv_2112_10181».pales_genConvex_max`,
  `Papers.«arxiv_2112_10181».pales_genConvex_max_weights`,
  `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_isGenConvex`,
  `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_isGenConvex`.
- `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_subadditive`,
  `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_subadditive`,
  `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max`,
  `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max_weights`.
- `Papers.«arxiv_2112_10181».exists_asymmetric_nonconvex_isGenConvex_max_witness`.

## Source correspondence

- `arXiv:2112.10181v1`:
  - Section 1, Theorem 3 (lines 130–138):
    `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max`,
    `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max_weights`,
    `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_subadditive`,
    `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_subadditive`.
  - Section 2, Definition 4 and partition counterexample (lines 146–160):
    `Papers.«arxiv_2112_10181».HasDiscreteMaxProperty`,
    `Papers.«arxiv_2112_10181».exists_partition_pair_max_zero_and_comb_neg`,
    `Papers.«arxiv_2112_10181».not_hasDiscreteMaxProperty_univ`,
    `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_univ_iff`.
  - Section 2, Theorem 5 (lines 163–213):
    `Papers.«arxiv_2112_10181».exists_stdSimplex_fin_nonneg_sum_iff`,
    `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_iff`.
  - Section 2, Corollary 6 (lines 217–225):
    `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_iff`.
  - Section 3, Theorem 11 (lines 300–321):
    `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_of_isGenConvex`.
  - Section 3, Theorem 9 and inductive proof (lines 245–254, 323–344):
    `Papers.«arxiv_2112_10181».pales_genConvex_max`,
    `Papers.«arxiv_2112_10181».pales_genConvex_max_weights`,
    `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_isGenConvex`,
    `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_isGenConvex`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.«arxiv_2112_10181»

/-! ### Private standard-simplex packaging helpers -/

private def mkStdSimplex {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hnonneg : ∀ i, 0 ≤ μ i)
    (htot : ∑ i, μ i = 1) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm μ
  nonneg i := by simpa using hnonneg i
  total := by simpa [Finsupp.sum_fintype] using htot

@[simp]
private lemma mkStdSimplex_weights_apply {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ μ i) (htot : ∑ i, μ i = 1) (i : ι) :
    (mkStdSimplex μ hnonneg htot).weights i = μ i := by
  simp [mkStdSimplex]

private lemma reindex_finsetSupFun_univ {X ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (e : ι ≃ κ) (f : κ → X → ℝ) (x : X) :
    TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty (fun i ↦ f (e i)) x =
      TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x := by
  refine le_antisymm
    ((TauCeti.finsetSupFun_le_iff Finset.univ_nonempty _).2 fun i _ ↦
      TauCeti.le_finsetSupFun Finset.univ_nonempty f (Finset.mem_univ (e i)) x)
    ((TauCeti.finsetSupFun_le_iff Finset.univ_nonempty f).2 fun k _ ↦ ?_)
  have h := TauCeti.le_finsetSupFun Finset.univ_nonempty (fun i ↦ f (e i))
    (Finset.mem_univ (e.symm k)) x
  simpa only [e.apply_symm_apply] using h

/-! ### The discrete maximum property and partition counterexample -/

section DiscreteMaxProperty

/-- A family `F ⊆ (X → ℝ)` has the *discrete maximum property* if for every `n ≥ 1` and every
tuple `f : Fin n → X → ℝ` of functions in `F` whose pointwise maximum is nonnegative on `X`, there
exists a standard-simplex weight `w : Convexity.StdSimplex ℝ (Fin n)` such that the convex
combination `x ↦ ∑ i, w.weights i * f i x` is nonnegative on `X`. -/
def HasDiscreteMaxProperty {X : Type*} (F : Set (X → ℝ)) : Prop :=
  ∀ ⦃n : ℕ⦄ (hn : 1 ≤ n) (f : Fin n → X → ℝ),
    (∀ i, f i ∈ F) →
    (∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) →
    ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x

/-- Definitional characterization of `HasDiscreteMaxProperty`. -/
theorem hasDiscreteMaxProperty_def {X : Type*} (F : Set (X → ℝ)) :
    HasDiscreteMaxProperty F ↔
      ∀ ⦃n : ℕ⦄ (hn : 1 ≤ n) (f : Fin n → X → ℝ),
        (∀ i, f i ∈ F) →
        (∀ x : X,
          0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) →
        ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x :=
  Iff.rfl

@[simp, grind =]
theorem hasDiscreteMaxProperty_iff {X : Type*} {F : Set (X → ℝ)} :
    HasDiscreteMaxProperty F ↔
      ∀ ⦃n : ℕ⦄ (hn : 1 ≤ n) (f : Fin n → X → ℝ),
        (∀ i, f i ∈ F) →
        (∀ x : X,
          0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) →
        ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x :=
  Iff.rfl

/-- Applying `HasDiscreteMaxProperty` to a family indexed by any nonempty finite type `ι`. -/
theorem HasDiscreteMaxProperty.exists_stdSimplex_of_fintype {X ι : Type*} [Fintype ι] [Nonempty ι]
    {F : Set (X → ℝ)} (hF : HasDiscreteMaxProperty F) {f : ι → X → ℝ} (hf : ∀ i, f i ∈ F)
    (hmax : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x) :
    ∃ w : Convexity.StdSimplex ℝ ι, ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0, hn⟩⟩
  have hmax' : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun j ↦ f (e.symm j)) x := by
    intro x
    rw [reindex_finsetSupFun_univ e.symm f x]
    exact hmax x
  obtain ⟨w, hw⟩ := hF hn (fun j ↦ f (e.symm j)) (fun j ↦ hf (e.symm j)) hmax'
  refine ⟨mkStdSimplex (fun i ↦ w.weights (e i)) (fun i ↦ w.weights_nonneg (e i)) ?_, fun x ↦ ?_⟩
  · rw [e.sum_comp (fun j ↦ w.weights j)]
    exact w.total_of_fintype
  · simp only [mkStdSimplex_weights_apply]
    have hsum : ∑ i : ι, w.weights (e i) * f i x =
        ∑ j : Fin (Fintype.card ι), w.weights j * f (e.symm j) x :=
      e.sum_comp (fun j ↦ w.weights j * f (e.symm j) x) ▸
        Finset.sum_congr rfl fun i _ ↦ by rw [e.symm_apply_apply]
    rw [hsum]
    exact hw x

/-- Equivalence of `HasDiscreteMaxProperty` with nonnegativity of standard-simplex combinations
over arbitrary nonempty finite index types. -/
theorem hasDiscreteMaxProperty_iff_fintype {X : Type*} {F : Set (X → ℝ)} :
    HasDiscreteMaxProperty F ↔
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (f : ι → X → ℝ),
        (∀ i, f i ∈ F) →
        (∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x) →
        ∃ w : Convexity.StdSimplex ℝ ι, ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x := by
  refine ⟨fun hF ι _ _ f hf hmax ↦ hF.exists_stdSimplex_of_fintype hf hmax,
    fun h n hn f hf hmax ↦ ?_⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact h (Fin n) f hf hmax

/-- Antitonicity of `HasDiscreteMaxProperty` with respect to set inclusion of function families. -/
theorem HasDiscreteMaxProperty.anti {X : Type*} {F₁ F₂ : Set (X → ℝ)} (hsub : F₁ ⊆ F₂)
    (hF₂ : HasDiscreteMaxProperty F₂) : HasDiscreteMaxProperty F₁ :=
  fun _ hn f hf hmax ↦ hF₂ hn f (fun i ↦ hsub (hf i)) hmax

/-- On any real vector space `X`, the family of globally convex functions `ConvexOn ℝ Set.univ f`
satisfies `HasDiscreteMaxProperty`. -/
theorem hasDiscreteMaxProperty_convexOn_univ {X : Type*} [AddCommGroup X] [Module ℝ X] :
    HasDiscreteMaxProperty {f : X → ℝ | ConvexOn ℝ Set.univ f} := by
  intro n hn f hf hmax
  obtain ⟨w, hw⟩ := dubovitskii_milyutin_convex_max hn hf fun x _ ↦ hmax x
  exact ⟨w, fun x ↦ hw x (Set.mem_univ x)⟩

/-- On any subset `D` of a real vector space `X`, the family of restrictions to `D` of functions
convex on `D` satisfies `HasDiscreteMaxProperty`. -/
theorem hasDiscreteMaxProperty_convexOn {X : Type*} [AddCommGroup X] [Module ℝ X] (D : Set X) :
    HasDiscreteMaxProperty ((fun (f : X → ℝ) (x : D) ↦ f x) '' {f : X → ℝ | ConvexOn ℝ D f}) := by
  intro n hn g hg hmax
  choose f hf_conv hfg using hg
  have hmax_f : ∀ x ∈ D,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x := by
    intro x hx
    have h1 := hmax ⟨x, hx⟩
    have heq : TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) g ⟨x, hx⟩ =
        TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x := by
      rw [TauCeti.finsetSupFun_def, TauCeti.finsetSupFun_def]
      refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
      exact (congr_fun (hfg i) ⟨x, hx⟩).symm
    rwa [← heq]
  obtain ⟨w, hw⟩ := dubovitskii_milyutin_convex_max hn hf_conv hmax_f
  refine ⟨w, fun x ↦ ?_⟩
  have hsum : ∑ i, w.weights i * g i x = ∑ i, w.weights i * f i x.1 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← congr_fun (hfg i) x]
  rw [hsum]
  exact hw x.1 x.2

/-- On any type `X` with at least two distinct elements, partitioning `X` into `{x₁}` and `{x₁}ᶜ`
with values `0` and `-1` produces two functions whose pointwise maximum is identically `0` while
every convex combination `lam * f₁ + (1 - lam) * f₂` (`lam ∈ [0, 1]`) takes a strictly negative
value somewhere on `X`. -/
theorem exists_partition_pair_max_zero_and_comb_neg {X : Type*} [Nontrivial X] :
    ∃ f₁ f₂ : X → ℝ,
      (∀ x : X, max (f₁ x) (f₂ x) = 0) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ x : X, lam * f₁ x + (1 - lam) * f₂ x < 0 := by
  classical
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  refine ⟨fun x ↦ if x = x₁ then 0 else -1, fun x ↦ if x = x₁ then -1 else 0, fun x ↦ ?_,
    fun lam hlam ↦ ?_⟩
  · by_cases hx : x = x₁ <;> simp [hx]
  · rcases le_or_gt lam (1 / 2) with hle | hgt
    · refine ⟨x₁, ?_⟩
      simp only [ite_true]
      linarith [hlam.1]
    · refine ⟨x₂, ?_⟩
      simp only [ite_eq_right hne.symm]
      linarith [hlam.2]

/-- On any nontrivial domain `X`, the family `Set.univ` of all real-valued functions on `X` does
not have the discrete maximum property. -/
theorem not_hasDiscreteMaxProperty_univ {X : Type*} [Nontrivial X] :
    ¬ HasDiscreteMaxProperty (Set.univ : Set (X → ℝ)) := by
  intro hF
  obtain ⟨f₁, f₂, hmax0, hneg⟩ := exists_partition_pair_max_zero_and_comb_neg (X := X)
  have hmax : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ
      (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) ![f₁, f₂] x := by
    intro x
    have h0 : 0 ≤ max (f₁ x) (f₂ x) := (hmax0 x).symm.le
    rcases le_max_iff.1 h0 with h1 | h2
    · exact h1.trans (TauCeti.le_finsetSupFun _ ![f₁, f₂] (Finset.mem_univ (0 : Fin 2)) x)
    · exact h2.trans (TauCeti.le_finsetSupFun _ ![f₁, f₂] (Finset.mem_univ (1 : Fin 2)) x)
  obtain ⟨w, hw⟩ := hF (by omega) ![f₁, f₂] (fun _ ↦ Set.mem_univ _) hmax
  have htot : w.weights 0 + w.weights 1 = 1 := w.total_fin_two
  have hlam : w.weights 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨w.weights_nonneg 0, by linarith [w.weights_nonneg 1]⟩
  obtain ⟨x, hx_lt⟩ := hneg (w.weights 0) hlam
  have hwx := hw x
  rw [Fin.sum_univ_two] at hwx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hwx
  have hw1 : w.weights 1 = 1 - w.weights 0 := by linarith
  rw [hw1] at hwx
  linarith

/-- The family `Set.univ : Set (X → ℝ)` of all real-valued functions on `X` satisfies
`HasDiscreteMaxProperty` if and only if `X` has at most one element (`Subsingleton X`). -/
theorem hasDiscreteMaxProperty_univ_iff {X : Type*} :
    HasDiscreteMaxProperty (Set.univ : Set (X → ℝ)) ↔ Subsingleton X := by
  refine ⟨fun h ↦ ?_, fun hsub n hn f _ hmax ↦ ?_⟩
  · by_contra hnsub
    rw [not_subsingleton_iff_nontrivial] at hnsub
    exact not_hasDiscreteMaxProperty_univ h
  · rcases isEmpty_or_nonempty X with hEmpty | hNe
    · exact ⟨Convexity.StdSimplex.single ⟨0, hn⟩, fun x ↦ isEmptyElim x⟩
    · obtain ⟨x₀⟩ := hNe
      obtain ⟨i₀, -, hi₀⟩ := TauCeti.exists_mem_finsetSupFun_eq
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x₀
      refine ⟨Convexity.StdSimplex.single i₀, fun x ↦ ?_⟩
      rw [Subsingleton.elim x x₀,
        Finset.sum_eq_single i₀
          (fun j _ hj ↦ by simp [Convexity.StdSimplex.single, hj.symm])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))]
      simp only [Convexity.StdSimplex.single, Finsupp.single_eq_same, one_mul, hi₀]
      exact hmax x₀

end DiscreteMaxProperty

/-! ### Helly characterization of nonnegative convex combinations -/

section HellyCharacterization

/-- **Characterization of nonnegative convex combinations of `n` functions (`1 ≤ n`).**
A finite family `f : Fin n → X → ℝ` admits a standard-simplex weight `w` with
`0 ≤ ∑ i, w.weights i * f i x` for all `x : X` if and only if for every `n`-tuple `x : Fin n → X`
and every `t : Convexity.StdSimplex ℝ (Fin n)`, the maximum over `i : Fin n` of
`∑ j, t.weights j * f i (x j)` is nonnegative. -/
theorem exists_stdSimplex_fin_nonneg_sum_iff {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → X → ℝ} :
    (∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x) ↔
      ∀ (x : Fin n → X) (t : Convexity.StdSimplex ℝ (Fin n)),
        0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
          (fun i ↦ ∑ j, t.weights j * f i (x j)) := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  refine ⟨fun ⟨w, hw⟩ x t ↦ ?_, fun hxt ↦ ?_⟩
  · set M := Finset.univ.sup' hne_fin (fun i ↦ ∑ j, t.weights j * f i (x j))
    have hsum_nonneg : 0 ≤ ∑ j, t.weights j * (∑ i, w.weights i * f i (x j)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (t.weights_nonneg j) (hw (x j))
    have hswap : ∑ j, t.weights j * (∑ i, w.weights i * f i (x j)) =
        ∑ i, w.weights i * (∑ j, t.weights j * f i (x j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hle_M : ∑ i, w.weights i * (∑ j, t.weights j * f i (x j)) ≤ M := by
      calc ∑ i, w.weights i * (∑ j, t.weights j * f i (x j))
          ≤ ∑ i, w.weights i * M :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun k ↦ ∑ j, t.weights j * f k (x j)) (Finset.mem_univ i))
                (w.weights_nonneg i)
        _ = (∑ i, w.weights i) * M := (Finset.sum_mul _ _ M).symm
        _ = M := by rw [w.total_of_fintype, one_mul]
    linarith
  · rcases isEmpty_or_nonempty X with hEmpty | hNe
    · exact ⟨Convexity.StdSimplex.single ⟨0, hn⟩, fun x ↦ isEmptyElim x⟩
    · obtain ⟨x_def⟩ := hNe
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let Λ : X → Set (Fin m → ℝ) := fun x ↦
        {u : Fin m → ℝ |
          (∀ k : Fin m, 0 ≤ u k) ∧
          (∑ k : Fin m, u k ≤ 1) ∧
          0 ≤ (1 - ∑ k : Fin m, u k) * f 0 x + ∑ k : Fin m, u k * f k.succ x}
      have hΛ_conv (x : X) : Convex ℝ (Λ x) := by
        rintro u ⟨hu0, hu1, huf⟩ v ⟨hv0, hv1, hvf⟩ a b ha hb hab
        refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hu0 k)) (mul_nonneg hb (hv0 k)), ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          nlinarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have hlin :
              (1 - (a * ∑ k, u k + b * ∑ k, v k)) * f 0 x +
                (∑ k : Fin m, (a * u k + b * v k) * f k.succ x) =
              a * ((1 - ∑ k, u k) * f 0 x + ∑ k : Fin m, u k * f k.succ x) +
              b * ((1 - ∑ k, v k) * f 0 x + ∑ k : Fin m, v k * f k.succ x) := by
            have hsum_dist : ∑ k : Fin m, (a * u k + b * v k) * f k.succ x =
                a * (∑ k : Fin m, u k * f k.succ x) +
                b * (∑ k : Fin m, v k * f k.succ x) := by
              simp_rw [add_mul, mul_assoc]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have h1ab : (1 : ℝ) - (a * ∑ k, u k + b * ∑ k, v k) =
                a * (1 - ∑ k, u k) + b * (1 - ∑ k, v k) := by linarith
            rw [hsum_dist, h1ab]
            ring
          rw [hlin]
          exact add_nonneg (mul_nonneg ha huf) (mul_nonneg hb hvf)
      have hΛ_compact (x : X) : IsCompact (Λ x) := by
        let box : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
        have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
        have hclosed₁ : IsClosed {u : Fin m → ℝ | ∑ k : Fin m, u k ≤ 1} :=
          isClosed_le (by fun_prop) continuous_const
        have hclosed₂ : IsClosed
            {u : Fin m → ℝ |
              0 ≤ (1 - ∑ k : Fin m, u k) * f 0 x + ∑ k : Fin m, u k * f k.succ x} :=
          isClosed_le continuous_const (by fun_prop)
        have heq : Λ x = box ∩ ({u | ∑ k, u k ≤ 1} ∩
            {u | 0 ≤ (1 - ∑ k, u k) * f 0 x + ∑ k : Fin m, u k * f k.succ x}) := by
          ext u
          refine ⟨fun ⟨hu0, hu1, huf⟩ ↦ ⟨fun k _ ↦ ⟨hu0 k, ?_⟩, hu1, huf⟩,
            fun ⟨hub, hu1, huf⟩ ↦ ⟨fun k ↦ (hub k (Set.mem_univ k)).1, hu1, huf⟩⟩
          exact (Finset.single_le_sum (fun j _ ↦ hu0 j) (Finset.mem_univ k)).trans hu1
        rw [heq]
        exact hbox.inter_right (hclosed₁.inter hclosed₂)
      have hΛ_inter (I : Finset X)
          (hI_card : I.card ≤ Module.finrank ℝ (Fin m → ℝ) + 1) :
          (⋂ x ∈ I, Λ x).Nonempty := by
        rw [Module.finrank_fin_fun] at hI_card
        classical
        let eI := I.equivFin
        let pts : Fin (m + 1) → X := fun j ↦
          if hj : (j : ℕ) < I.card then (eI.symm ⟨j.1, hj⟩ : X) else x_def
        let D : Set (Fin (m + 1) → ℝ) :=
          {t : Fin (m + 1) → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1}
        have hD_conv : Convex ℝ D := by
          rintro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ a b ha hb hab
          refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (ht₁0 j)) (mul_nonneg hb (ht₂0 j)), ?_⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, ht₁1, ht₂1, mul_one, hab]
        let g : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
          fun i t ↦ ∑ j : Fin (m + 1), t j * f i (pts j)
        have hg_conv (i : Fin (m + 1)) : ConvexOn ℝ D (g i) := by
          let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
            ∑ j : Fin (m + 1), f i (pts j) • LinearMap.proj j
          have hL : g i = ⇑L := by
            ext t
            simp [g, L, mul_comm]
          rw [hL]
          exact L.convexOn hD_conv
        have hg_max : ∀ t ∈ D,
            0 ≤ TauCeti.finsetSupFun Finset.univ
              (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.le_add_left 1 m⟩⟩) g t := by
          rintro t ⟨ht0, ht1⟩
          let wt := mkStdSimplex t ht0 ht1
          have hsup := hxt pts wt
          rw [TauCeti.finsetSupFun_def]
          simpa only [wt, mkStdSimplex_weights_apply, g] using hsup
        obtain ⟨w, hw⟩ :=
          dubovitskii_milyutin_convex_max (Nat.le_add_left 1 m) hg_conv hg_max
        have hw_pts (j : Fin (m + 1)) : 0 ≤ ∑ i : Fin (m + 1), w.weights i * f i (pts j) := by
          have hj_mem : Pi.single j (1 : ℝ) ∈ D :=
            ⟨fun k ↦ by by_cases hkj : k = j <;> simp [hkj], by simp⟩
          have hwj := hw (Pi.single j (1 : ℝ)) hj_mem
          have heval (i : Fin (m + 1)) : g i (Pi.single j (1 : ℝ)) = f i (pts j) := by
            dsimp only [g]
            rw [Finset.sum_eq_single j
              (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ j)))]
            simp
          simpa only [heval] using hwj
        let u : Fin m → ℝ := fun k ↦ w.weights k.succ
        have hu_sum : 1 - ∑ k : Fin m, u k = w.weights 0 := by
          have htot := w.total_of_fintype
          rw [Fin.sum_univ_succ] at htot
          dsimp only [u]
          linarith
        refine ⟨u, Set.mem_iInter₂.2 fun y hy ↦ ?_⟩
        let idx : Fin I.card := eI ⟨y, hy⟩
        let j : Fin (m + 1) := ⟨idx.1, idx.2.trans_le hI_card⟩
        have hpts_j : pts j = y := by
          simp only [pts, j, idx.2, dite_true, Fin.eta]
          dsimp only [idx]
          rw [Equiv.symm_apply_apply]
        refine ⟨fun k ↦ w.weights_nonneg k.succ, by linarith [w.weights_nonneg 0], ?_⟩
        rw [hu_sum, ← hpts_j]
        have hwj := hw_pts j
        rwa [Fin.sum_univ_succ] at hwj
      obtain ⟨u, hu⟩ := Convex.helly_theorem_compact' hΛ_conv hΛ_compact hΛ_inter
      obtain ⟨hu0, hu1, -⟩ := Set.mem_iInter.1 hu x_def
      let μ : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ k : Fin m, u k) u
      have hμ0 : ∀ i : Fin (m + 1), 0 ≤ μ i :=
        Fin.forall_fin_succ.2 ⟨by simp only [μ, Fin.cons_zero]; linarith,
          fun k ↦ by simp only [μ, Fin.cons_succ]; exact hu0 k⟩
      have hμ1 : ∑ i : Fin (m + 1), μ i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [μ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
      refine ⟨mkStdSimplex μ hμ0 hμ1, fun x ↦ ?_⟩
      obtain ⟨-, -, hux⟩ := Set.mem_iInter.1 hu x
      rw [Fin.sum_univ_succ]
      simpa only [mkStdSimplex_weights_apply, μ, Fin.cons_zero, Fin.cons_succ] using hux

/-- **Characterization of nonnegative convex combinations over a nonempty finite index type.**
For any `[Fintype ι] [Nonempty ι]` and `f : ι → X → ℝ`, there exists `w : Convexity.StdSimplex ℝ ι`
with `0 ≤ ∑ i, w.weights i * f i x` on `X` if and only if for every `x : ι → X` and every
`t : Convexity.StdSimplex ℝ ι`, `0 ≤ sup'_{i} ∑ j, t.weights j * f i (x j)`. -/
theorem exists_stdSimplex_nonneg_sum_iff {X ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → X → ℝ} :
    (∃ w : Convexity.StdSimplex ℝ ι, ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x) ↔
      ∀ (x : ι → X) (t : Convexity.StdSimplex ℝ ι),
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, t.weights j * f i (x j)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hfin := exists_stdSimplex_fin_nonneg_sum_iff hn (f := fun k ↦ f (e.symm k))
  refine ⟨fun ⟨w, hw⟩ x t ↦ ?_, fun hxt ↦ ?_⟩
  · have hw' : ∃ w' : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)),
        ∀ x : X, 0 ≤ ∑ k, w'.weights k * f (e.symm k) x := by
      refine ⟨mkStdSimplex (fun k ↦ w.weights (e.symm k)) (fun k ↦ w.weights_nonneg (e.symm k)) ?_,
        fun y ↦ ?_⟩
      · rw [e.symm.sum_comp (fun i ↦ w.weights i)]
        exact w.total_of_fintype
      · simp only [mkStdSimplex_weights_apply]
        rw [e.symm.sum_comp (fun i ↦ w.weights i * f i y)]
        exact hw y
    let t' : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)) :=
      mkStdSimplex (fun k ↦ t.weights (e.symm k)) (fun k ↦ t.weights_nonneg (e.symm k))
        (by rw [e.symm.sum_comp (fun j ↦ t.weights j)]; exact t.total_of_fintype)
    have hsup := hfin.1 hw' (fun k ↦ x (e.symm k)) t'
    refine hsup.trans (Finset.sup'_le _ _ fun k _ ↦ ?_)
    have hsum_eq : ∑ l : Fin (Fintype.card ι), t'.weights l * f (e.symm k) (x (e.symm l)) =
        ∑ j : ι, t.weights j * f (e.symm k) (x j) := by
      simp only [t', mkStdSimplex_weights_apply]
      exact e.symm.sum_comp (fun j ↦ t.weights j * f (e.symm k) (x j))
    rw [hsum_eq]
    exact Finset.le_sup' (fun i ↦ ∑ j, t.weights j * f i (x j)) (Finset.mem_univ (e.symm k))
  · have hxt' : ∀ (x' : Fin (Fintype.card ι) → X)
        (t' : Convexity.StdSimplex ℝ (Fin (Fintype.card ι))),
        0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
          (fun k ↦ ∑ l, t'.weights l * f (e.symm k) (x' l)) := by
      intro x' t'
      let t : Convexity.StdSimplex ℝ ι :=
        mkStdSimplex (fun j ↦ t'.weights (e j)) (fun j ↦ t'.weights_nonneg (e j))
          (by rw [e.sum_comp (fun l ↦ t'.weights l)]; exact t'.total_of_fintype)
      have hsup := hxt (fun j ↦ x' (e j)) t
      refine hsup.trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
      have hsum_eq : ∑ j : ι, t.weights j * f i (x' (e j)) =
          ∑ l : Fin (Fintype.card ι), t'.weights l * f (e.symm (e i)) (x' l) := by
        simp only [t, mkStdSimplex_weights_apply, e.symm_apply_apply]
        exact e.sum_comp (fun l ↦ t'.weights l * f i (x' l))
      rw [hsum_eq]
      exact Finset.le_sup'
        (fun k ↦ ∑ l, t'.weights l * f (e.symm k) (x' l)) (Finset.mem_univ (e i))
    obtain ⟨w', hw'⟩ := hfin.2 hxt'
    refine ⟨mkStdSimplex (fun i ↦ w'.weights (e i)) (fun i ↦ w'.weights_nonneg (e i)) ?_,
      fun x ↦ ?_⟩
    · rw [e.sum_comp (fun k ↦ w'.weights k)]
      exact w'.total_of_fintype
    · simp only [mkStdSimplex_weights_apply]
      have hsum_eq : ∑ i : ι, w'.weights (e i) * f i x =
          ∑ k : Fin (Fintype.card ι), w'.weights k * f (e.symm k) x :=
        e.sum_comp (fun k ↦ w'.weights k * f (e.symm k) x) ▸
          Finset.sum_congr rfl fun i _ ↦ by rw [e.symm_apply_apply]
      rw [hsum_eq]
      exact hw' x

/-- **Two-function characterization of nonnegative convex combinations.**
For any `f, g : X → ℝ`, there exists `lam ∈ [0, 1]` such that `0 ≤ lam * f x + (1 - lam) * g x`
for all `x : X` if and only if for all `x, y : X` and `t ∈ [0, 1]`,
`0 ≤ max (t * f x + (1 - t) * f y) (t * g x + (1 - t) * g y)`. -/
theorem exists_unitInterval_nonneg_comb_iff {X : Type*} {f g : X → ℝ} :
    (∃ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x : X, 0 ≤ lam * f x + (1 - lam) * g x) ↔
      ∀ (x y : X), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ max (t * f x + (1 - t) * f y) (t * g x + (1 - t) * g y) := by
  have h2 := exists_stdSimplex_fin_nonneg_sum_iff (X := X) (n := 2) (by omega) (f := ![f, g])
  have hsup_two (h : Fin 2 → ℝ) :
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) h = max (h 0) (h 1) :=
    le_antisymm
      ((Finset.sup'_le_iff _ _).2
        (Fin.forall_fin_two.2 ⟨fun _ ↦ le_max_left _ _, fun _ ↦ le_max_right _ _⟩))
      (max_le (Finset.le_sup' h (Finset.mem_univ 0)) (Finset.le_sup' h (Finset.mem_univ 1)))
  refine ⟨fun ⟨lam, hlam, hfg⟩ x y t ht ↦ ?_, fun hxy ↦ ?_⟩
  · have hw : ∃ w : Convexity.StdSimplex ℝ (Fin 2),
        ∀ z : X, 0 ≤ ∑ i : Fin 2, w.weights i * (![f, g] i) z := by
      refine ⟨mkStdSimplex ![lam, 1 - lam]
        (Fin.forall_fin_two.2 ⟨hlam.1, sub_nonneg.2 hlam.2⟩)
        (by rw [Fin.sum_univ_two]; simp), fun z ↦ ?_⟩
      rw [Fin.sum_univ_two]
      simpa using hfg z
    let wt : Convexity.StdSimplex ℝ (Fin 2) :=
      mkStdSimplex ![t, 1 - t] (Fin.forall_fin_two.2 ⟨ht.1, sub_nonneg.2 ht.2⟩)
        (by rw [Fin.sum_univ_two]; simp)
    have hval := h2.1 hw ![x, y] wt
    rw [hsup_two] at hval
    simpa [wt, Fin.sum_univ_two] using hval
  · have hcond : ∀ (pt : Fin 2 → X) (wt : Convexity.StdSimplex ℝ (Fin 2)),
        0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
          (fun i ↦ ∑ j : Fin 2, wt.weights j * (![f, g] i) (pt j)) := by
      intro pt wt
      have htot : wt.weights 0 + wt.weights 1 = 1 := wt.total_fin_two
      have ht_mem : wt.weights 0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨wt.weights_nonneg 0, by linarith [wt.weights_nonneg 1]⟩
      have hw1 : wt.weights 1 = 1 - wt.weights 0 := by linarith
      rw [hsup_two]
      simpa [Fin.sum_univ_two, hw1] using hxy (pt 0) (pt 1) (wt.weights 0) ht_mem
    obtain ⟨w, hw⟩ := h2.2 hcond
    have htot : w.weights 0 + w.weights 1 = 1 := w.total_fin_two
    refine ⟨w.weights 0, ⟨w.weights_nonneg 0, by linarith [w.weights_nonneg 1]⟩, fun x ↦ ?_⟩
    have hwx := hw x
    rw [Fin.sum_univ_two, show w.weights 1 = 1 - w.weights 0 by linarith] at hwx
    simpa using hwx

end HellyCharacterization

/-! ### Páles's Maximum Theorem for generalized convex and subadditive functions -/

section GeneralizedConvexMaxTheorem

/-- **Maximum Theorem for two `(op, p, q)`-convex functions.**
For any binary operation `op : X → X → X`, positive constants `0 < p` and `0 < q`, and two
`(op, p, q)`-convex functions `f, g : X → ℝ` satisfying `0 ≤ max (f x) (g x)` for all `x : X`,
there exists `lam ∈ [0, 1]` such that `0 ≤ lam * f x + (1 - lam) * g x` for all `x : X`. -/
theorem exists_unitInterval_nonneg_comb_of_isGenConvex {X : Type*} {op : X → X → X}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f g : X → ℝ}
    (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g)
    (hmax : ∀ x : X, 0 ≤ max (f x) (g x)) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x : X, 0 ≤ lam * f x + (1 - lam) * g x := by
  refine exists_unitInterval_nonneg_comb_iff.2 fun x y t ht ↦ ?_
  let Φ : ℝ → ℝ := fun s ↦ max (s * f x + (1 - s) * f y) (s * g x + (1 - s) * g y)
  have hS_sub : genConvexWeightSet op p q ⊆ {s : ℝ | 0 ≤ Φ s} := by
    intro s hs
    obtain ⟨op', a, b, ha, hb, hconv, rfl⟩ := mem_genConvexWeightSet_iff.1 hs
    have hab : 0 < a + b := add_pos ha hb
    have hf' : f (op' x y) ≤ a * f x + b * f y := (hconv f hf).apply_le x y
    have hg' : g (op' x y) ≤ a * g x + b * g y := (hconv g hg).apply_le x y
    have h1sub : 1 - a / (a + b) = b / (a + b) := by
      field_simp [hab.ne']
      ring
    change 0 ≤ max (a / (a + b) * f x + (1 - a / (a + b)) * f y)
      (a / (a + b) * g x + (1 - a / (a + b)) * g y)
    rw [h1sub]
    rcases le_max_iff.1 (hmax (op' x y)) with hfx | hgx
    · refine le_max_of_le_left ?_
      have hpos_f : 0 ≤ a * f x + b * f y := hfx.trans hf'
      have hdiv : 0 ≤ (a * f x + b * f y) / (a + b) := div_nonneg hpos_f hab.le
      rwa [add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
    · refine le_max_of_le_right ?_
      have hpos_g : 0 ≤ a * g x + b * g y := hgx.trans hg'
      have hdiv : 0 ≤ (a * g x + b * g y) / (a + b) := div_nonneg hpos_g hab.le
      rwa [add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
  have hclosed : IsClosed {s : ℝ | 0 ≤ Φ s} := isClosed_le continuous_const (by fun_prop)
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ {s : ℝ | 0 ≤ Φ s} := by
    rw [← closure_genConvexWeightSet op hp hq]
    exact closure_minimal hS_sub hclosed
  exact hIcc_sub ht

/-- **Páles's Discrete Maximum Theorem for `n` `(op, p, q)`-convex functions (`1 ≤ n`).**
For any binary operation `op : X → X → X`, positive constants `0 < p` and `0 < q`, and `(op, p, q)`-
convex functions `f : Fin n → X → ℝ` (`1 ≤ n`) whose pointwise maximum is nonnegative on `X`, there
exists `w : Convexity.StdSimplex ℝ (Fin n)` such that `0 ≤ ∑ i, w.weights i * f i x` for all
`x : X`. -/
theorem pales_genConvex_max {X : Type*} {op : X → X → X} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (hn : 1 ≤ n) {f : Fin n → X → ℝ} (hf : ∀ i, IsGenConvex op p q (f i))
    (hmax : ∀ x : X,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmax' : ∀ x : X,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨(0 : Fin (m + 1))⟩) f x :=
    hmax
  clear hmax hn
  induction m with
  | zero =>
    refine ⟨Convexity.StdSimplex.single 0, fun x ↦ ?_⟩
    obtain ⟨j, -, hj⟩ := TauCeti.exists_mem_finsetSupFun_eq
      (Finset.univ_nonempty_iff.2 ⟨(0 : Fin 1)⟩) f x
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    rw [Fin.sum_univ_one]
    simp only [Convexity.StdSimplex.single, Finsupp.single_eq_same, one_mul, hj]
    exact hmax' x
  | succ m ih =>
    let hne_tail : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨0⟩
    let f_tail : Fin (m + 1) → X → ℝ := fun k ↦ f k.succ
    let g : X → ℝ := TauCeti.finsetSupFun Finset.univ hne_tail f_tail
    have hg : IsGenConvex op p q g :=
      IsGenConvex.finsetSupFun hne_tail hp.le hq.le fun k _ ↦ hf k.succ
    have hmax_two : ∀ x : X, 0 ≤ max (f 0 x) (g x) := by
      intro x
      obtain ⟨i, -, hi⟩ := TauCeti.exists_mem_finsetSupFun_eq
        (Finset.univ_nonempty_iff.2 ⟨(0 : Fin (m + 2))⟩) f x
      have hi_nonneg : 0 ≤ f i x := hi ▸ hmax' x
      refine Fin.cases ?_ (fun k hk ↦ ?_) i hi_nonneg
      · exact fun h0 ↦ le_max_of_le_left h0
      · exact le_max_of_le_right
          (hk.trans (TauCeti.le_finsetSupFun hne_tail f_tail (Finset.mem_univ k) x))
    obtain ⟨lam, ⟨hlam0, hlam1⟩, hlam_comb⟩ :=
      exists_unitInterval_nonneg_comb_of_isGenConvex hp hq (hf 0) hg hmax_two
    have h1lam0 : 0 ≤ 1 - lam := by linarith
    let h : Fin (m + 1) → X → ℝ := fun k x ↦ lam * f 0 x + (1 - lam) * f k.succ x
    have hh_conv : ∀ k : Fin (m + 1), IsGenConvex op p q (h k) := fun k ↦
      ((hf 0).const_mul_of_nonneg hlam0).fun_add ((hf k.succ).const_mul_of_nonneg h1lam0)
    have hh_max : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ hne_tail h x := by
      intro x
      obtain ⟨k, -, hk_eq⟩ := TauCeti.exists_mem_finsetSupFun_eq hne_tail f_tail x
      have hkx : 0 ≤ h k x := by
        dsimp only [h]
        have hc := hlam_comb x
        dsimp only [g] at hc
        rwa [← hk_eq] at hc
      exact hkx.trans (TauCeti.le_finsetSupFun hne_tail h (Finset.mem_univ k) x)
    obtain ⟨w_tail, hw_tail⟩ := ih hh_conv hh_max
    let μ : Fin (m + 2) → ℝ := Fin.cons lam fun k ↦ (1 - lam) * w_tail.weights k
    have hμ0 : ∀ i : Fin (m + 2), 0 ≤ μ i :=
      Fin.forall_fin_succ.2 ⟨hlam0, fun k ↦ mul_nonneg h1lam0 (w_tail.weights_nonneg k)⟩
    have hμ1 : ∑ i : Fin (m + 2), μ i = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [μ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, w_tail.total_of_fintype,
        mul_one, add_sub_cancel]
    refine ⟨mkStdSimplex μ hμ0 hμ1, fun x ↦ ?_⟩
    have hwx := hw_tail x
    have hrewrite : ∑ k : Fin (m + 1), w_tail.weights k * h k x =
        lam * f 0 x + ∑ k : Fin (m + 1), ((1 - lam) * w_tail.weights k) * f k.succ x := by
      dsimp only [h]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, w_tail.total_of_fintype, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Fin.sum_univ_succ]
    simp only [mkStdSimplex_weights_apply, μ, Fin.cons_zero, Fin.cons_succ]
    linarith

/-- **Páles's Discrete Maximum Theorem (coordinate weight form, `1 ≤ n`).**
Under the hypotheses of `Papers.«arxiv_2112_10181».pales_genConvex_max`, there exist nonnegative
real weights `w : Fin n → ℝ` summing to `1` such that `0 ≤ ∑ i, w i * f i x` for all `x : X`. -/
theorem pales_genConvex_max_weights {X : Type*} {op : X → X → X} {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) {f : Fin n → X → ℝ} (hf : ∀ i, IsGenConvex op p q (f i))
    (hmax : ∀ x : X,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x : X, 0 ≤ ∑ i, w i * f i x := by
  obtain ⟨w, hw⟩ := pales_genConvex_max hp hq hn hf hmax
  exact ⟨⇑w.weights, w.weights_nonneg, w.total_of_fintype, hw⟩

/-- For any binary operation `op : X → X → X` and positive constants `0 < p` and `0 < q`, the
family `{f : X → ℝ | IsGenConvex op p q f}` has the discrete maximum property. -/
theorem hasDiscreteMaxProperty_isGenConvex {X : Type*} (op : X → X → X) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) : HasDiscreteMaxProperty {f : X → ℝ | IsGenConvex op p q f} :=
  fun _ hn _ hf hmax ↦ pales_genConvex_max hp hq hn hf hmax

/-- **Páles's Discrete Maximum Theorem over a nonempty finite index type.**
For any `[Fintype ι] [Nonempty ι]`, binary operation `op : X → X → X`, positive constants `0 < p`
and `0 < q`, and `(op, p, q)`-convex functions `f : ι → X → ℝ` with nonnegative pointwise maximum
on `X`, there exists `w : Convexity.StdSimplex ℝ ι` with `0 ≤ ∑ i, w.weights i * f i x` on `X`. -/
theorem exists_stdSimplex_nonneg_sum_of_isGenConvex {X ι : Type*} [Fintype ι] [Nonempty ι]
    {op : X → X → X} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f : ι → X → ℝ}
    (hf : ∀ i, IsGenConvex op p q (f i))
    (hmax : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x) :
    ∃ w : Convexity.StdSimplex ℝ ι, ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x :=
  (hasDiscreteMaxProperty_isGenConvex op hp hq).exists_stdSimplex_of_fintype hf hmax

/-- On any type `X` equipped with addition, the family `{f : X → ℝ | Subadditive f}` of subadditive
functions has the discrete maximum property. -/
theorem hasDiscreteMaxProperty_subadditive {X : Type*} [Add X] :
    HasDiscreteMaxProperty {f : X → ℝ | Subadditive f} := by
  refine (hasDiscreteMaxProperty_isGenConvex (X := X) (· + ·) zero_lt_one zero_lt_one).anti ?_
  intro f hf
  exact isGenConvex_add_one_one_iff_subadditive.2 hf

/-- **Fuchssteiner–Lusky Subadditive Maximum Theorem (general finite index form).**
On any type `X` equipped with addition, if `f : ι → X → ℝ` (`[Fintype ι] [Nonempty ι]`) are
subadditive functions whose pointwise maximum is nonnegative on `X`, then there exists
`w : Convexity.StdSimplex ℝ ι` such that `0 ≤ ∑ i, w.weights i * f i x` for all `x : X`. -/
theorem exists_stdSimplex_nonneg_sum_of_subadditive {X ι : Type*} [Add X] [Fintype ι] [Nonempty ι]
    {f : ι → X → ℝ} (hf : ∀ i, Subadditive (f i))
    (hmax : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x) :
    ∃ w : Convexity.StdSimplex ℝ ι, ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x :=
  hasDiscreteMaxProperty_subadditive.exists_stdSimplex_of_fintype hf hmax

/-- **Fuchssteiner–Lusky Maximum Theorem for subadditive functions on an Abelian semigroup.**
Let `X` be an additive commutative semigroup and `f : Fin n → X → ℝ` (`1 ≤ n`) be subadditive
functions satisfying `0 ≤ max(f₁ x, ..., fₙ x)` for all `x : X`. Then there exists
`w : Convexity.StdSimplex ℝ (Fin n)` such that `0 ≤ ∑ i, w.weights i * f i x` for all `x : X`. -/
theorem fuchssteiner_lusky_subadditive_max {X : Type*} [AddCommSemigroup X] {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → X → ℝ} (hf : ∀ i, Subadditive (f i))
    (hmax : ∀ x : X,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x : X, 0 ≤ ∑ i, w.weights i * f i x :=
  hasDiscreteMaxProperty_subadditive hn f hf hmax

/-- **Fuchssteiner–Lusky Subadditive Maximum Theorem (coordinate weight form, `1 ≤ n`).**
On an additive commutative semigroup `X`, for subadditive functions `f : Fin n → X → ℝ` (`1 ≤ n`)
with nonnegative pointwise maximum on `X`, there exist nonnegative weights `w : Fin n → ℝ` summing
to `1` with `0 ≤ ∑ i, w i * f i x` for all `x : X`. -/
theorem fuchssteiner_lusky_subadditive_max_weights {X : Type*} [AddCommSemigroup X] {n : ℕ}
    (hn : 1 ≤ n) {f : Fin n → X → ℝ} (hf : ∀ i, Subadditive (f i))
    (hmax : ∀ x : X,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x : X, 0 ≤ ∑ i, w i * f i x := by
  obtain ⟨w, hw⟩ := fuchssteiner_lusky_subadditive_max hn hf hmax
  exact ⟨⇑w.weights, w.weights_nonneg, w.total_of_fintype, hw⟩

end GeneralizedConvexMaxTheorem

/-! ### Concrete non-convex generalized-convex separation witness on `ℝ` -/

section Witnesses

private lemma min_abs_one_isGenConvex_asymm :
    IsGenConvex (fun x y : ℝ ↦ x + 2 * y) 1 2 (fun x : ℝ ↦ min |x| 1) := by
  refine isGenConvex_iff.2 fun x y ↦ ?_
  rcases le_total 1 |x| with hx | hx
  · have hmin_x : min |x| 1 = 1 := min_eq_right hx
    have hmin_y : 0 ≤ min |y| 1 := le_min (abs_nonneg y) zero_le_one
    linarith [min_le_right |x + 2 * y| 1]
  · rcases le_total 1 |y| with hy | hy
    · have hmin_x : 0 ≤ min |x| 1 := le_min (abs_nonneg x) zero_le_one
      have hmin_y : min |y| 1 = 1 := min_eq_right hy
      linarith [min_le_right |x + 2 * y| 1]
    · have hmin_x : min |x| 1 = |x| := min_eq_left hx
      have hmin_y : min |y| 1 = |y| := min_eq_left hy
      have habs : |x + 2 * y| ≤ |x| + 2 * |y| := by
        calc |x + 2 * y| ≤ |x| + |2 * y| := abs_add_le x (2 * y)
          _ = |x| + 2 * |y| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [min_le_left |x + 2 * y| 1]

/-- Concrete intended-domain non-vacuity and separation witness for
`Papers.«arxiv_2112_10181».pales_genConvex_max` with non-commutative operation `op x y = x + 2 * y`
and distinct weights `p = 1`, `q = 2`: the
functions `f₁ x = min |x| 1 + x` and `f₂ x = min |x| 1 - x` are both `(op, 1, 2)`-convex and
subadditive, yet neither is convex on `ℝ`, both attain strictly negative values, their pointwise
maximum is nonnegative, and `pales_genConvex_max` produces a standard-simplex weight uniquely forced
to be `(1 / 2, 1 / 2)`. -/
theorem exists_asymmetric_nonconvex_isGenConvex_max_witness :
    let op : ℝ → ℝ → ℝ := fun x y ↦ x + 2 * y
    let f₁ : ℝ → ℝ := fun x ↦ min |x| 1 + x
    let f₂ : ℝ → ℝ := fun x ↦ min |x| 1 - x
    IsGenConvex op 1 2 f₁ ∧
      IsGenConvex op 1 2 f₂ ∧
      Subadditive f₁ ∧
      Subadditive f₂ ∧
      ¬ ConvexOn ℝ Set.univ f₁ ∧
      ¬ ConvexOn ℝ Set.univ f₂ ∧
      f₁ (-2) < 0 ∧
      f₂ 2 < 0 ∧
      (∃ w : Convexity.StdSimplex ℝ (Fin 2),
        (∀ x : ℝ, 0 ≤ ∑ i : Fin 2, w.weights i * (![f₁, f₂] i) x) ∧
        w.weights 0 = 1 / 2 ∧ w.weights 1 = 1 / 2) := by
  dsimp only
  let op : ℝ → ℝ → ℝ := fun x y ↦ x + 2 * y
  let f₁ : ℝ → ℝ := fun x ↦ min |x| 1 + x
  let f₂ : ℝ → ℝ := fun x ↦ min |x| 1 - x
  have hid : IsGenConvex op 1 2 (fun x : ℝ ↦ x) :=
    isGenConvex_iff.2 fun x y ↦ by dsimp only [op]; linarith
  have hneg : IsGenConvex op 1 2 (fun x : ℝ ↦ -x) :=
    isGenConvex_iff.2 fun x y ↦ by dsimp only [op]; linarith
  have hf₁_gen : IsGenConvex op 1 2 f₁ := min_abs_one_isGenConvex_asymm.fun_add hid
  have hf₂_gen : IsGenConvex op 1 2 f₂ := by
    simpa only [f₂, sub_eq_add_neg] using min_abs_one_isGenConvex_asymm.fun_add hneg
  have hmin_sub : Subadditive (fun x : ℝ ↦ min |x| 1) := by
    intro x y
    rcases le_total 1 |x| with hx | hx
    · have h1 : min |x| 1 = 1 := min_eq_right hx
      have h2 : 0 ≤ min |y| 1 := le_min (abs_nonneg y) zero_le_one
      linarith [min_le_right |x + y| 1]
    · rcases le_total 1 |y| with hy | hy
      · have h1 : 0 ≤ min |x| 1 := le_min (abs_nonneg x) zero_le_one
        have h2 : min |y| 1 = 1 := min_eq_right hy
        linarith [min_le_right |x + y| 1]
      · have h1 : min |x| 1 = |x| := min_eq_left hx
        have h2 : min |y| 1 = |y| := min_eq_left hy
        linarith [min_le_left |x + y| 1, abs_add_le x y]
  have hf₁_sub : Subadditive f₁ := fun x y ↦ by linarith [hmin_sub x y]
  have hf₂_sub : Subadditive f₂ := fun x y ↦ by dsimp only [f₂]; linarith [hmin_sub x y]
  have hf₁_nconv : ¬ ConvexOn ℝ Set.univ f₁ := by
    intro hc
    have hmid := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f₁, smul_eq_mul] at hmid
    have h0 : |(0 : ℝ)| = 0 := by norm_num
    have h4 : |(4 : ℝ)| = 4 := by norm_num
    have hm : |(1 / 2 : ℝ) * 0 + 1 / 2 * 4| = 2 := by norm_num
    rw [h0, h4, hm] at hmid
    norm_num at hmid
  have hf₂_nconv : ¬ ConvexOn ℝ Set.univ f₂ := by
    intro hc
    have hmid := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-4 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f₂, smul_eq_mul] at hmid
    have h0 : |(0 : ℝ)| = 0 := by norm_num
    have hm4 : |(-4 : ℝ)| = 4 := by norm_num
    have hm : |(1 / 2 : ℝ) * 0 + 1 / 2 * (-4)| = 2 := by norm_num
    rw [h0, hm4, hm] at hmid
    norm_num at hmid
  have hf₁_neg : f₁ (-2) < 0 := by
    simp only [f₁]
    rw [show |(-2 : ℝ)| = 2 by norm_num]
    norm_num
  have hf₂_neg : f₂ 2 < 0 := by
    simp only [f₂]
    rw [show |(2 : ℝ)| = 2 by norm_num]
    norm_num
  have hmax : ∀ x : ℝ, 0 ≤ TauCeti.finsetSupFun Finset.univ
      (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) ![f₁, f₂] x := by
    intro x
    have hmin0 : 0 ≤ min |x| 1 := le_min (abs_nonneg x) zero_le_one
    rcases le_total 0 x with hx | hx
    · have h0 : 0 ≤ f₁ x := by dsimp only [f₁]; linarith
      exact h0.trans (TauCeti.le_finsetSupFun _ ![f₁, f₂] (Finset.mem_univ (0 : Fin 2)) x)
    · have h0 : 0 ≤ f₂ x := by dsimp only [f₂]; linarith
      exact h0.trans (TauCeti.le_finsetSupFun _ ![f₁, f₂] (Finset.mem_univ (1 : Fin 2)) x)
  obtain ⟨w, hw⟩ := pales_genConvex_max zero_lt_one zero_lt_two (by omega)
    (Fin.forall_fin_two.2 ⟨hf₁_gen, hf₂_gen⟩) hmax
  have htot : w.weights 0 + w.weights 1 = 1 := w.total_fin_two
  have hw0_nonneg : 0 ≤ w.weights 0 := w.weights_nonneg 0
  have hw1_nonneg : 0 ≤ w.weights 1 := w.weights_nonneg 1
  have heq_weights : w.weights 0 = w.weights 1 := by
    rcases lt_trichotomy (w.weights 0) (w.weights 1) with hlt | heq | hgt
    · let x : ℝ := 2 / (w.weights 1 - w.weights 0)
      have hdiff_pos : 0 < w.weights 1 - w.weights 0 := sub_pos.2 hlt
      have hdiff_le : w.weights 1 - w.weights 0 ≤ 1 := by linarith
      have hx_ge_one : 1 ≤ x := by
        have hx_ge_two : 2 ≤ x := by
          dsimp only [x]
          rw [le_div_iff₀ hdiff_pos]
          linarith
        linarith
      have hmin_x : min |x| 1 = 1 :=
        min_eq_right (hx_ge_one.trans (le_abs_self x))
      have hwx := hw x
      rw [Fin.sum_univ_two] at hwx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f₁, f₂, hmin_x] at hwx
      have hprod : (w.weights 0 - w.weights 1) * x = -2 := by
        dsimp only [x]
        field_simp [hdiff_pos.ne']
        ring
      have hcomb : w.weights 0 * (1 + x) + w.weights 1 * (1 - x) =
          (w.weights 0 + w.weights 1) + (w.weights 0 - w.weights 1) * x := by ring
      linarith
    · exact heq
    · let x : ℝ := -2 / (w.weights 0 - w.weights 1)
      have hdiff_pos : 0 < w.weights 0 - w.weights 1 := sub_pos.2 hgt
      have hdiff_le : w.weights 0 - w.weights 1 ≤ 1 := by linarith
      have habs_x : |x| = 2 / (w.weights 0 - w.weights 1) := by
        dsimp only [x]
        rw [abs_div, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hdiff_pos]
      have hx_abs_ge_one : 1 ≤ |x| := by
        rw [habs_x]
        have h2 : 2 ≤ 2 / (w.weights 0 - w.weights 1) := by
          rw [le_div_iff₀ hdiff_pos]
          linarith
        linarith
      have hmin_x : min |x| 1 = 1 := min_eq_right hx_abs_ge_one
      have hwx := hw x
      rw [Fin.sum_univ_two] at hwx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f₁, f₂, hmin_x] at hwx
      have hprod : (w.weights 0 - w.weights 1) * x = -2 := by
        dsimp only [x]
        field_simp [hdiff_pos.ne']
      have hcomb : w.weights 0 * (1 + x) + w.weights 1 * (1 - x) =
          (w.weights 0 + w.weights 1) + (w.weights 0 - w.weights 1) * x := by ring
      linarith
  exact ⟨hf₁_gen, hf₂_gen, hf₁_sub, hf₂_sub, hf₁_nconv, hf₂_nconv, hf₁_neg, hf₂_neg,
    ⟨w, hw, by linarith, by linarith⟩⟩

end Witnesses

end Papers.«arxiv_2112_10181»
