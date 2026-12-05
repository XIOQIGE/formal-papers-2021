module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.StaircaseAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# 2-Dimensional Slice Decomposition and Higher-Dimensional Non-Minimality

This module formalizes the 2-dimensional slice decomposition of real powers for `d ≥ 2` and the
general `d ≥ 3` non-minimality witness for the slice-union generating set in Section 4.3 of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`).

## Main declarations

- `slicePrefixes`, `combineSliceExp`, `projectSliceExp`, `prefixMonomial`, `sliceInclusion`,
  `sliceIdeal`, `isMonomialIdeal_sliceIdeal`: 2-dimensional slice decomposition API for `2 ≤ d`.
- `realPower_eq_iSup_sliceIdeal`: decomposition of `realPower I r` as the supremum of slice ideals
  weighted by prefix monomials (`main.tex` lines 1143–1149).
- `sliceUnionGeneratorExponents`, `ideal_span_sliceUnionGeneratorExponents_eq_realPower`: union of
  slice minimal-generator exponents across `slicePrefixes I r hd`, spanning `realPower I r`.
- `sliceUnionGeneratorExponents_not_minimal_of_three_le`: explicit family
  `I = (x_{d-2}, x_{d-3}^2)` at `r = 1` showing the slice-union generating set is not minimal
  when `3 ≤ d`.
- `image_projectSliceExp_staircaseLoopGens_eq_minimalMonomialFinset`,
  `staircaseGeneratorExponents_eq_sliceUnionGeneratorExponents`,
  `staircaseGeneratorExponents_not_minimal_of_three_le`: exact identification of Algorithm 4's
  output on every slice with `minimalMonomialFinset (sliceIdeal I r γ)` and with
  `sliceUnionGeneratorExponents`, proving Algorithm 4 is non-minimal for all `d ≥ 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 4.3 (`\label{thm:staircasealg}`, lines 1143–1149): 2-dimensional slice decomposition in
  the proof of Proposition 4.9 for `d > 2`, and non-minimality for `d ≥ 3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise BigOperators

/-! ### 1. 2-dimensional slice decomposition API -/

section SliceAPI

variable {d : ℕ} {K : Type*}

/-- Prefix coordinate box `∏_{i < d - 2} [min(V, i), max(V, i)]` indexing the 2-dimensional
slices of `hyperrect I r` when `2 ≤ d` (empty when `scaledVertices I r` is empty). -/
noncomputable def slicePrefixes [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) : Finset (Fin (d - 2) → ℕ) :=
  if (scaledVertices I r).Nonempty then
    Fintype.piFinset fun i : Fin (d - 2) ↦
      Finset.Icc (minScaledVertexCoord I r ⟨i.1, by omega⟩)
        (maxScaledVertexCoord I r ⟨i.1, by omega⟩)
  else ∅

lemma slicePrefixes_def [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 2 ≤ d) :
    slicePrefixes I r hd =
      if (scaledVertices I r).Nonempty then
        Fintype.piFinset fun i : Fin (d - 2) ↦
          Finset.Icc (minScaledVertexCoord I r ⟨i.1, by omega⟩)
            (maxScaledVertexCoord I r ⟨i.1, by omega⟩)
      else ∅ := by
  rfl

@[simp]
lemma mem_slicePrefixes_iff [CommSemiring K] {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 2 ≤ d} {γ : Fin (d - 2) → ℕ} :
    γ ∈ slicePrefixes I r hd ↔
      (scaledVertices I r).Nonempty ∧
        ∀ i : Fin (d - 2),
          minScaledVertexCoord I r ⟨i.1, by omega⟩ ≤ γ i ∧
            γ i ≤ maxScaledVertexCoord I r ⟨i.1, by omega⟩ := by
  rw [slicePrefixes_def]
  split_ifs with hne
  · simp [hne]
  · simp [hne]

@[simp]
lemma slicePrefixes_bot [CommSemiring K] [Nontrivial K] (r : ℝ) (hd : 2 ≤ d) :
    slicePrefixes (⊥ : Ideal (MvPolynomial (Fin d) K)) r hd = ∅ := by
  ext γ
  simp

/-- Combine a prefix tuple `γ : Fin (d - 2) → ℕ` and a 2-variable exponent `η : Fin 2 →₀ ℕ` into
an exponent vector in `Fin d →₀ ℕ`. -/
noncomputable def combineSliceExp {d : ℕ} (γ : Fin (d - 2) → ℕ)
    (η : Fin 2 →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d ↦
    if h : i.1 < d - 2 then γ ⟨i.1, h⟩
    else if i.1 = d - 2 then η 0
    else η 1

lemma combineSliceExp_def {d : ℕ} (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ) :
    combineSliceExp γ η =
      Finsupp.equivFunOnFinite.symm fun i : Fin d ↦
        if h : i.1 < d - 2 then γ ⟨i.1, h⟩
        else if i.1 = d - 2 then η 0
        else η 1 := by
  rfl

lemma combineSliceExp_apply {d : ℕ} (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ) (i : Fin d) :
    combineSliceExp γ η i =
      if h : i.1 < d - 2 then γ ⟨i.1, h⟩
      else if i.1 = d - 2 then η 0
      else η 1 := by
  rfl

lemma combineSliceExp_apply_prefix {d : ℕ} (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ)
    (i : Fin (d - 2)) :
    combineSliceExp γ η ⟨i.1, by omega⟩ = γ i := by
  simp [combineSliceExp_apply, i.2]

@[simp]
lemma combineSliceExp_secondLastCoord {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ)
    (η : Fin 2 →₀ ℕ) :
    combineSliceExp γ η (secondLastCoord hd) = η 0 := by
  simp [combineSliceExp_apply, secondLastCoord_def]

lemma combineSliceExp_lastCoord {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ) :
    combineSliceExp γ η (lastCoord (by omega : 0 < d)) = η 1 := by
  have h1 : ¬ (d - 1 < d - 2) := by omega
  have h2 : d - 1 ≠ d - 2 := by omega
  simp [combineSliceExp_apply, lastCoord_def, h1, h2]

lemma combineSliceExp_zero_add {d : ℕ} (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ) :
    combineSliceExp γ 0 + combineSliceExp 0 η = combineSliceExp γ η := by
  ext i
  simp only [Finsupp.add_apply, combineSliceExp_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> simp

lemma combineSliceExp_le_combineSliceExp_iff {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ)
    {η₁ η₂ : Fin 2 →₀ ℕ} :
    combineSliceExp γ η₁ ≤ combineSliceExp γ η₂ ↔ η₁ ≤ η₂ := by
  constructor
  · intro h i
    fin_cases i
    · simpa using h (secondLastCoord hd)
    · simpa [combineSliceExp_lastCoord hd] using h (lastCoord (by omega : 0 < d))
  · intro h i
    simp only [combineSliceExp_apply]
    split_ifs
    · exact le_rfl
    · exact h 0
    · exact h 1

lemma combineSliceExp_inj {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ) {η₁ η₂ : Fin 2 →₀ ℕ} :
    combineSliceExp γ η₁ = combineSliceExp γ η₂ ↔ η₁ = η₂ := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · exact (combineSliceExp_le_combineSliceExp_iff hd γ).mp h.le
  · exact (combineSliceExp_le_combineSliceExp_iff hd γ).mp h.ge

/-- Project an exponent vector `α : Fin d →₀ ℕ` onto its last two coordinates `(α_{d-2}, α_{d-1})`
in `Fin 2 →₀ ℕ`. -/
noncomputable def projectSliceExp {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦
    if i = 0 then α (secondLastCoord hd) else α (lastCoord (by omega : 0 < d))

lemma projectSliceExp_def {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) :
    projectSliceExp hd α =
      Finsupp.equivFunOnFinite.symm fun i : Fin 2 ↦
        if i = 0 then α (secondLastCoord hd) else α (lastCoord (by omega : 0 < d)) := by
  rfl

lemma projectSliceExp_apply {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) (i : Fin 2) :
    projectSliceExp hd α i =
      if i = 0 then α (secondLastCoord hd) else α (lastCoord (by omega : 0 < d)) := by
  rfl

@[simp]
lemma projectSliceExp_zero {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) :
    projectSliceExp hd α 0 = α (secondLastCoord hd) := by
  rfl

@[simp]
lemma projectSliceExp_one {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) :
    projectSliceExp hd α 1 = α (lastCoord (by omega : 0 < d)) := by
  rfl

@[simp]
lemma projectSliceExp_combineSliceExp {d : ℕ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ)
    (η : Fin 2 →₀ ℕ) :
    projectSliceExp hd (combineSliceExp γ η) = η := by
  ext i
  fin_cases i <;> simp [combineSliceExp_lastCoord hd]

lemma combineSliceExp_projectSliceExp {d : ℕ} (hd : 2 ≤ d) (α : Fin d →₀ ℕ) :
    combineSliceExp (fun i : Fin (d - 2) ↦ α ⟨i.1, by omega⟩) (projectSliceExp hd α) =
      α := by
  ext i
  by_cases h1 : i.1 < d - 2
  · simp [combineSliceExp_apply, h1]
  · by_cases h2 : i.1 = d - 2
    · have hi : i = secondLastCoord hd := Fin.ext (by simp [secondLastCoord_val, h2])
      rw [hi]; simp
    · have hi : i = lastCoord (by omega : 0 < d) :=
        Fin.ext (by simp only [lastCoord_val]; omega)
      rw [hi]; simp [combineSliceExp_lastCoord hd]

lemma projectSliceExp_mono {d : ℕ} (hd : 2 ≤ d) : Monotone (projectSliceExp hd) := by
  intro α β h i
  fin_cases i
  · simpa using h (secondLastCoord hd)
  · simpa using h (lastCoord (by omega : 0 < d))

/-- The prefix monomial `∏_{i < d - 2} X_i ^ (γ i)` in `MvPolynomial (Fin d) K`. -/
noncomputable def prefixMonomial [CommSemiring K] {d : ℕ} (γ : Fin (d - 2) → ℕ) :
    MvPolynomial (Fin d) K :=
  monomial (combineSliceExp γ 0) (1 : K)

lemma prefixMonomial_def [CommSemiring K] {d : ℕ} (γ : Fin (d - 2) → ℕ) :
    prefixMonomial (K := K) γ = monomial (combineSliceExp γ 0) (1 : K) := by
  rfl

lemma prefixMonomial_eq_prod [CommSemiring K] {d : ℕ} (γ : Fin (d - 2) → ℕ) :
    prefixMonomial (K := K) γ = ∏ i : Fin (d - 2), X ⟨i.1, by omega⟩ ^ γ i := by
  classical
  have hprod : ∀ s : Finset (Fin (d - 2)),
      (∏ i ∈ s, (X ⟨i.1, by omega⟩ : MvPolynomial (Fin d) K) ^ γ i) =
        monomial (∑ i ∈ s, Finsupp.single (⟨i.1, by omega⟩ : Fin d) (γ i)) (1 : K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his, ih, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one]
  rw [prefixMonomial_def, hprod Finset.univ]
  refine congrArg (fun α ↦ monomial α (1 : K)) ?_
  ext j
  have hsum :
      (∑ i : Fin (d - 2), Finsupp.single (⟨i.1, by omega⟩ : Fin d) (γ i)) j =
        ∑ i : Fin (d - 2), (Finsupp.single (⟨i.1, by omega⟩ : Fin d) (γ i)) j := by
    induction (Finset.univ : Finset (Fin (d - 2))) using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his, Finsupp.add_apply, ih]
  rw [hsum, combineSliceExp_apply]
  by_cases hj : j.1 < d - 2
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp
    · intro i _ hij
      have hne : j ≠ (⟨i.1, by omega⟩ : Fin d) := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h.symm))
      exact Finsupp.single_eq_of_ne hne
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · simp only [hj, ↓reduceDIte, Finsupp.zero_apply, ite_self]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := i.2
    exact Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by change j.1 ≠ i.1; omega))

/-- Canonical `K`-algebra embedding of the 2-variable polynomial ring into
`MvPolynomial (Fin d) K` sending `X 0` to `X (d - 2)` and `X 1` to `X (d - 1)`. -/
noncomputable def sliceInclusion [CommSemiring K] {d : ℕ} (hd : 2 ≤ d) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.rename fun i : Fin 2 ↦
    if i = 0 then secondLastCoord hd else lastCoord (by omega : 0 < d)

lemma sliceInclusion_def [CommSemiring K] {d : ℕ} (hd : 2 ≤ d) :
    (sliceInclusion (K := K) hd : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin d) K) =
      MvPolynomial.rename fun i : Fin 2 ↦
        if i = 0 then secondLastCoord hd else lastCoord (by omega : 0 < d) := by
  rfl

@[simp]
lemma sliceInclusion_X_zero [CommSemiring K] {d : ℕ} (hd : 2 ≤ d) :
    sliceInclusion (K := K) hd (X 0) = X (secondLastCoord hd) := by
  rw [sliceInclusion_def, rename_X]
  simp

@[simp]
lemma sliceInclusion_X_one [CommSemiring K] {d : ℕ} (hd : 2 ≤ d) :
    sliceInclusion (K := K) hd (X 1) = X (lastCoord (by omega : 0 < d)) := by
  rw [sliceInclusion_def, rename_X]
  simp

lemma sliceInclusion_monomial [CommSemiring K] {d : ℕ} (hd : 2 ≤ d) (η : Fin 2 →₀ ℕ) (c : K) :
    sliceInclusion (K := K) hd (monomial η c) = monomial (combineSliceExp 0 η) c := by
  rw [sliceInclusion_def, rename_monomial]
  refine congrArg (fun α ↦ monomial α c) ?_
  let f : Fin 2 → Fin d := fun i ↦
    if i = 0 then secondLastCoord hd else lastCoord (by omega : 0 < d)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (secondLastCoord_ne_lastCoord hd)
    · exact absurd hab (lastCoord_ne_secondLastCoord hd)
    · rfl
  ext i
  change (η.mapDomain f) i = combineSliceExp 0 η i
  by_cases hi1 : i.1 < d - 2
  · have hi_not : i ∉ Set.range f := by
      rintro ⟨⟨j, hj2⟩, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hv : (f ⟨0, hj2⟩).1 = d - 2 := by simp [f, secondLastCoord_val]
        omega
      · have hv : (f ⟨1, hj2⟩).1 = d - 1 := by simp [f, lastCoord_val]
        omega
    rw [Finsupp.mapDomain_of_notMem_range _ _ hi_not, combineSliceExp_apply]
    simp [hi1]
  · by_cases hi2 : i.1 = d - 2
    · have hi : i = secondLastCoord hd := Fin.ext (by simp [secondLastCoord_val, hi2])
      have hf0 : secondLastCoord hd = f 0 := by simp [f]
      rw [hi, combineSliceExp_secondLastCoord, hf0, Finsupp.mapDomain_apply_of_injective hf_inj]
    · have hi : i = lastCoord (by omega : 0 < d) :=
        Fin.ext (by simp only [lastCoord_val]; omega)
      have hf1 : lastCoord (by omega : 0 < d) = f 1 := by simp [f]
      rw [hi, combineSliceExp_lastCoord hd, hf1, Finsupp.mapDomain_apply_of_injective hf_inj]

lemma prefixMonomial_mul_sliceInclusion_monomial [CommSemiring K] {d : ℕ} (hd : 2 ≤ d)
    (γ : Fin (d - 2) → ℕ) (η : Fin 2 →₀ ℕ) :
    prefixMonomial (K := K) γ * sliceInclusion hd (monomial η (1 : K)) =
      monomial (combineSliceExp γ η) (1 : K) := by
  rw [prefixMonomial_def, sliceInclusion_monomial, monomial_mul_monomial, mul_one,
    combineSliceExp_zero_add]

/-- The 2-dimensional slice ideal `I_{γ, r}` in `MvPolynomial (Fin 2) K` generated by all
monomials `η` whose extension `(γ, η)` lies in `r • NP(I)`. -/
noncomputable def sliceIdeal [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (γ : Fin (d - 2) → ℕ) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span ((fun η : Fin 2 →₀ ℕ ↦ monomial η (1 : K)) ''
    {η : Fin 2 →₀ ℕ | expToReal (combineSliceExp γ η) ∈ r • newtonPolyhedron I})

lemma sliceIdeal_def [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (γ : Fin (d - 2) → ℕ) :
    sliceIdeal I r γ =
      Ideal.span ((fun η : Fin 2 →₀ ℕ ↦ monomial η (1 : K)) ''
        {η : Fin 2 →₀ ℕ | expToReal (combineSliceExp γ η) ∈ r • newtonPolyhedron I}) := by
  rfl

lemma isMonomialIdeal_sliceIdeal [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (γ : Fin (d - 2) → ℕ) :
    IsMonomialIdeal (sliceIdeal I r γ) :=
  isMonomialIdeal_span_monomial_image _

lemma monomial_one_mem_sliceIdeal_iff [CommRing K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d)
    {γ : Fin (d - 2) → ℕ} {η : Fin 2 →₀ ℕ} :
    monomial η (1 : K) ∈ sliceIdeal I r γ ↔
      expToReal (combineSliceExp γ η) ∈ r • newtonPolyhedron I := by
  rw [sliceIdeal_def, mem_ideal_span_monomial_image]
  have hsupp : (monomial η (1 : K)).support = {η} := by
    classical rw [support_monomial]; simp
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨η', hη', hle⟩ ↦ ?_, fun h ↦ ⟨η, h, le_rfl⟩⟩
  exact smul_newtonPolyhedron_upward_closed hr hη'
    (expToReal_le_iff.mpr ((combineSliceExp_le_combineSliceExp_iff hd γ).mpr hle))

end SliceAPI

/-! ### 2. 2-dimensional slice decomposition of `realPower I r` -/

section SliceDecomposition

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Decomposition of `realPower I r` as the supremum over `γ ∈ slicePrefixes I r hd` of
`(prefixMonomial γ) * Ideal.map (sliceInclusion hd) (sliceIdeal I r γ)`. -/
theorem realPower_eq_iSup_sliceIdeal {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {r : ℝ} (hr : 0 ≤ r) (hd : 2 ≤ d) :
    realPower I r =
      ⨆ γ ∈ slicePrefixes I r hd,
        Ideal.span {prefixMonomial (K := K) γ} *
          Ideal.map (sliceInclusion hd) (sliceIdeal I r γ) := by
  refine le_antisymm ?_ ?_
  · rw [realPower_eq_span_hyperrect hI hr, Ideal.span_le]
    rintro _ ⟨α, ⟨hα_NP, hα_hyp⟩, rfl⟩
    have hα_lat := mem_hyperrectLatticePoints_iff.mpr hα_hyp
    obtain ⟨hne, hα_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp hα_lat
    let γ : Fin (d - 2) → ℕ := fun i ↦ α ⟨i.1, by omega⟩
    let η : Fin 2 →₀ ℕ := projectSliceExp hd α
    have hγ_mem : γ ∈ slicePrefixes I r hd :=
      mem_slicePrefixes_iff.mpr ⟨hne, fun i ↦ hα_bnds ⟨i.1, by omega⟩⟩
    have hcomb : combineSliceExp γ η = α := combineSliceExp_projectSliceExp hd α
    have hη_slice : monomial η (1 : K) ∈ sliceIdeal I r γ := by
      rw [sliceIdeal_def]
      exact Ideal.subset_span ⟨η, by simpa [hcomb] using hα_NP, rfl⟩
    have hprod_mem : monomial α (1 : K) ∈
        Ideal.span {prefixMonomial (K := K) γ} *
          Ideal.map (sliceInclusion hd) (sliceIdeal I r γ) := by
      rw [← hcomb, ← prefixMonomial_mul_sliceInclusion_monomial hd γ η]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.mem_map_of_mem _ hη_slice)
    exact le_iSup₂ (f := fun γ _ ↦ Ideal.span {prefixMonomial (K := K) γ} *
      Ideal.map (sliceInclusion hd) (sliceIdeal I r γ)) γ hγ_mem hprod_mem
  · refine iSup₂_le fun γ _ ↦ ?_
    rw [sliceIdeal_def, Ideal.map_span, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [Set.mem_singleton_iff] at hf
    subst hf
    obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hg
    change prefixMonomial (K := K) γ * sliceInclusion hd (monomial η (1 : K)) ∈ realPower I r
    rw [prefixMonomial_mul_sliceInclusion_monomial, realPower_def]
    exact Ideal.subset_span ⟨combineSliceExp γ η, hη, rfl⟩

end SliceDecomposition

/-! ### 3. Slice-union generating set and non-minimality for `3 ≤ d` -/

section SliceUnionAndNonMinimality

variable {d : ℕ} {K : Type*}

/-- Union of the 2-dimensional minimal monomial generator exponents across all slice prefixes
`γ ∈ slicePrefixes I r hd`. -/
noncomputable def sliceUnionGeneratorExponents [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) : Finset (Fin d →₀ ℕ) :=
  (slicePrefixes I r hd).biUnion fun γ ↦
    @Finset.image _ _ (Classical.decEq _) (combineSliceExp γ)
      (minimalMonomialFinset (sliceIdeal I r γ))

lemma sliceUnionGeneratorExponents_def [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 2 ≤ d) :
    sliceUnionGeneratorExponents I r hd =
      (slicePrefixes I r hd).biUnion fun γ ↦
        @Finset.image _ _ (Classical.decEq _) (combineSliceExp γ)
          (minimalMonomialFinset (sliceIdeal I r γ)) := by
  rfl

@[simp]
lemma mem_sliceUnionGeneratorExponents_iff [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {hd : 2 ≤ d} {α : Fin d →₀ ℕ} :
    α ∈ sliceUnionGeneratorExponents I r hd ↔
      ∃ γ ∈ slicePrefixes I r hd,
        ∃ η ∈ minimalMonomialFinset (sliceIdeal I r γ), combineSliceExp γ η = α := by
  classical
  simp [sliceUnionGeneratorExponents_def]

/-- The slice-union monomial set generates `realPower I r` for all `2 ≤ d` and `0 ≤ r`. -/
theorem ideal_span_sliceUnionGeneratorExponents_eq_realPower [CommRing K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r)
    (hd : 2 ≤ d) :
    Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        (sliceUnionGeneratorExponents I r hd : Set (Fin d →₀ ℕ))) =
      realPower I r := by
  rw [realPower_eq_iSup_sliceIdeal hI hr hd]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨γ, hγ, η, hη, rfl⟩ := mem_sliceUnionGeneratorExponents_iff.mp (Finset.mem_coe.mp hα)
    have hη_slice : monomial η (1 : K) ∈ sliceIdeal I r γ :=
      mem_monomialUpperSet_iff.mp (minimalMonomialExponents_subset_monomialUpperSet _
        (mem_minimalMonomialFinset_iff.mp hη))
    have hprod : monomial (combineSliceExp γ η) (1 : K) ∈
        Ideal.span {prefixMonomial (K := K) γ} *
          Ideal.map (sliceInclusion hd) (sliceIdeal I r γ) := by
      rw [← prefixMonomial_mul_sliceInclusion_monomial hd γ η]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.mem_map_of_mem _ hη_slice)
    exact le_iSup₂ (f := fun γ _ ↦ Ideal.span {prefixMonomial (K := K) γ} *
      Ideal.map (sliceInclusion hd) (sliceIdeal I r γ)) γ hγ hprod
  · refine iSup₂_le fun γ hγ ↦ ?_
    have hspan_slice := (isMonomialIdeal_sliceIdeal I r γ).eq_span_minimalMonomialFinset
    conv_lhs => rw [hspan_slice]
    rw [Ideal.map_span, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [Set.mem_singleton_iff] at hf
    subst hf
    obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hg
    change prefixMonomial (K := K) γ * sliceInclusion hd (monomial η (1 : K)) ∈ _
    rw [prefixMonomial_mul_sliceInclusion_monomial]
    exact Ideal.subset_span ⟨combineSliceExp γ η,
      Finset.mem_coe.mpr (mem_sliceUnionGeneratorExponents_iff.mpr
        ⟨γ, hγ, η, Finset.mem_coe.mp hη, rfl⟩), rfl⟩

/-- Explicit non-minimality witness for `3 ≤ d`: for `I = (x_{d-2}, x_{d-3}^2)` and `r = 1`,
`sliceUnionGeneratorExponents I 1 hd` contains both `x_{d-2}` and `x_{d-3} x_{d-2}`, so it is
not an antichain and cannot equal `minimalMonomialFinset (realPower I 1)`. -/
theorem sliceUnionGeneratorExponents_not_minimal_of_three_le [CommRing K] [Nontrivial K]
    (hd : 3 ≤ d) :
    let j₁ : Fin d := secondLastCoord (by omega : 2 ≤ d)
    let j₀ : Fin d := ⟨d - 3, by omega⟩
    let I : Ideal (MvPolynomial (Fin d) K) :=
      Ideal.span {monomial (Finsupp.single j₁ 1) (1 : K),
        monomial (Finsupp.single j₀ 2) (1 : K)}
    IsMonomialIdeal I ∧
      ¬ IsAntichain (· ≤ ·)
          (sliceUnionGeneratorExponents I 1 (by omega : 2 ≤ d) : Set (Fin d →₀ ℕ)) ∧
      sliceUnionGeneratorExponents I 1 (by omega : 2 ≤ d) ≠
        minimalMonomialFinset (realPower I 1) := by
  intro j₁ j₀ I
  let e₁ : Fin d →₀ ℕ := Finsupp.single j₁ 1
  let e₀ : Fin d →₀ ℕ := Finsupp.single j₀ 2
  let S : Set (Fin d →₀ ℕ) := {e₁, e₀}
  have hne01 : j₀ ≠ j₁ := Fin.ne_of_val_ne (by simp [j₀, j₁, secondLastCoord_val]; omega)
  have hI_eq : I = Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) '' S) := by
    dsimp only [I, S, e₁, e₀]
    congr 1
    ext p
    simp
  have hI : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image S
  have hanti_S : IsAntichain (· ≤ ·) S := by
    intro a ha b hb hne hle
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · have h1 := hle j₁
      simp [e₁, e₀, hne01.symm] at h1
    · have h0 := hle j₀
      simp [e₁, e₀, hne01] at h0
    · exact hne rfl
  have hmin_I : minimalMonomialExponents I = S :=
    ((hI.eq_minimalMonomialExponents_iff).mpr ⟨hanti_S, hI_eq⟩).symm
  have hscaled_eq : scaledVertices I 1 = {e₁, e₀} := by
    ext v
    rw [mem_scaledVertices_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨α, hα, rfl⟩
      rw [mem_minimalMonomialFinset_iff, hmin_I] at hα
      rw [one_smul, natCeilVec_expToReal]
      exact hα
    · rintro (rfl | rfl)
      · refine ⟨e₁, mem_minimalMonomialFinset_iff.mpr (hmin_I ▸ Set.mem_insert _ _), ?_⟩
        rw [one_smul, natCeilVec_expToReal]
      · refine ⟨e₀, mem_minimalMonomialFinset_iff.mpr
          (hmin_I ▸ Set.mem_insert_of_mem _ rfl), ?_⟩
        rw [one_smul, natCeilVec_expToReal]
  have hne_sv : (scaledVertices I 1).Nonempty := ⟨e₁, by simp [hscaled_eq]⟩
  have hmin_zero : ∀ i : Fin d, minScaledVertexCoord I 1 i = 0 := fun i ↦ by
    apply Nat.eq_zero_of_le_zero
    by_cases hi : i = j₁
    · subst hi
      have hle := minScaledVertexCoord_le (by simp [hscaled_eq] : e₀ ∈ scaledVertices I 1) j₁
      simpa [e₀, hne01.symm] using hle
    · have hle := minScaledVertexCoord_le (by simp [hscaled_eq] : e₁ ∈ scaledVertices I 1) i
      simpa [e₁, hi] using hle
  have hj₀_max : 2 ≤ maxScaledVertexCoord I 1 j₀ := by
    have hle := le_maxScaledVertexCoord (by simp [hscaled_eq] : e₀ ∈ scaledVertices I 1) j₀
    simpa [e₀] using hle
  let γ₀ : Fin (d - 2) → ℕ := fun _ ↦ 0
  let γ₁ : Fin (d - 2) → ℕ := fun i ↦ if i.1 = d - 3 then 1 else 0
  have hγ₀_mem : γ₀ ∈ slicePrefixes I 1 (by omega : 2 ≤ d) := by
    rw [mem_slicePrefixes_iff]
    refine ⟨hne_sv, fun i ↦ ?_⟩
    simp [γ₀, hmin_zero]
  have hγ₁_mem : γ₁ ∈ slicePrefixes I 1 (by omega : 2 ≤ d) := by
    rw [mem_slicePrefixes_iff]
    refine ⟨hne_sv, fun i ↦ ?_⟩
    simp only [γ₁, hmin_zero, zero_le, true_and]
    split_ifs with hi
    · have hie : (⟨i.1, by omega⟩ : Fin d) = j₀ := Fin.ext (by simp [j₀, hi])
      rw [hie]
      omega
    · exact Nat.zero_le _
  have hNP_lin : ∀ x ∈ newtonPolyhedron I, (2 : ℝ) ≤ x j₀ + 2 * x j₁ := by
    intro x hx
    let H : Set (Fin d → ℝ) := {y : Fin d → ℝ | (2 : ℝ) ≤ y j₀ + 2 * y j₁}
    have hH_conv : Convex ℝ H := by
      intro y hy z hz a b ha hb hab
      change (2 : ℝ) ≤ (a • y + b • z) j₀ + 2 * (a • y + b • z) j₁
      have h1 : a * 2 ≤ a * (y j₀ + 2 * y j₁) := mul_le_mul_of_nonneg_left hy ha
      have h2 : b * 2 ≤ b * (z j₀ + 2 * z j₁) := mul_le_mul_of_nonneg_left hz hb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have hsub : expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ)) ⊆ H := by
      rintro _ ⟨α, hα, rfl⟩
      change (2 : ℝ) ≤ expToReal α j₀ + 2 * expToReal α j₁
      have hα_mem : monomial α (1 : K) ∈
          Ideal.span ((fun β : Fin d →₀ ℕ ↦ monomial β (1 : K)) '' S) :=
        hI_eq ▸ mem_monomialUpperSet_iff.mp hα
      rw [mem_ideal_span_monomial_image] at hα_mem
      have hsupp : α ∈ (monomial α (1 : K)).support := by
        classical
        rw [support_monomial]
        simp
      obtain ⟨β, hβS, hβα⟩ := hα_mem α hsupp
      have hj₀_le : (β j₀ : ℝ) ≤ expToReal α j₀ := by
        rw [expToReal_apply]
        exact Nat.cast_le.mpr (hβα j₀)
      have hj₁_le : (β j₁ : ℝ) ≤ expToReal α j₁ := by
        rw [expToReal_apply]
        exact Nat.cast_le.mpr (hβα j₁)
      rcases hβS with rfl | rfl
      · have hβ0 : (e₁ j₀ : ℝ) = 0 := by simp [e₁, hne01]
        have hβ1 : (e₁ j₁ : ℝ) = 1 := by simp [e₁]
        linarith
      · have hβ0 : (e₀ j₀ : ℝ) = 2 := by simp [e₀]
        have hβ1 : (e₀ j₁ : ℝ) = 0 := by simp [e₀, hne01.symm]
        linarith
    rw [newtonPolyhedron_def] at hx
    exact convexHull_min hsub hH_conv hx
  let η₁₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hη₁₀_min : ∀ γ : Fin (d - 2) → ℕ, (∀ i, γ i ≤ 1) →
      η₁₀ ∈ minimalMonomialFinset (sliceIdeal I 1 γ) := by
    intro γ hγ_le
    rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun η hη hη_le ↦ ?_⟩
    · change η₁₀ ∈ monomialUpperSet (sliceIdeal I 1 γ)
      rw [mem_monomialUpperSet_iff,
        monomial_one_mem_sliceIdeal_iff one_pos (by omega : 2 ≤ d), one_smul]
      have he₁_le : e₁ ≤ combineSliceExp γ η₁₀ := by
        intro i
        by_cases hi : i = j₁
        · subst hi
          simp [e₁, j₁, η₁₀]
        · simp [e₁, hi]
      exact expToReal_mem_newtonPolyhedron ((monomialUpperSet I).upper he₁_le
        (mem_monomialUpperSet_iff.mpr (hI_eq ▸ Ideal.subset_span
          ⟨e₁, Set.mem_insert _ _, rfl⟩)))
    · have hη_mem := mem_monomialUpperSet_iff.mp hη
      rw [monomial_one_mem_sliceIdeal_iff one_pos (by omega : 2 ≤ d), one_smul] at hη_mem
      have hlin := hNP_lin _ hη_mem
      have hj₀_val : expToReal (combineSliceExp γ η) j₀ =
          (γ ⟨d - 3, by omega⟩ : ℝ) := by
        rw [expToReal_apply]
        have h := combineSliceExp_apply_prefix γ η ⟨d - 3, by omega⟩
        change (combineSliceExp γ η j₀ : ℝ) = _
        rw [show j₀ = ⟨(⟨d - 3, by omega⟩ : Fin (d - 2)).1, by omega⟩ from rfl, h]
      have hj₁_val : expToReal (combineSliceExp γ η) j₁ = (η 0 : ℝ) := by
        simp [j₁]
      rw [hj₀_val, hj₁_val] at hlin
      have hγ_bound : (γ ⟨d - 3, by omega⟩ : ℝ) ≤ 1 := by
        exact_mod_cast hγ_le ⟨d - 3, by omega⟩
      have hη0_ge : 1 ≤ η 0 := by
        by_contra hlt
        have h0 : η 0 = 0 := by omega
        rw [h0, Nat.cast_zero] at hlin
        linarith
      intro i
      fin_cases i
      · simpa [η₁₀] using hη0_ge
      · simp [η₁₀]
  have hmem₀ : combineSliceExp γ₀ η₁₀ ∈
      sliceUnionGeneratorExponents I 1 (by omega : 2 ≤ d) :=
    mem_sliceUnionGeneratorExponents_iff.mpr
      ⟨γ₀, hγ₀_mem, η₁₀, hη₁₀_min γ₀ (fun _ ↦ by simp [γ₀]), rfl⟩
  have hmem₁ : combineSliceExp γ₁ η₁₀ ∈
      sliceUnionGeneratorExponents I 1 (by omega : 2 ≤ d) :=
    mem_sliceUnionGeneratorExponents_iff.mpr ⟨γ₁, hγ₁_mem, η₁₀, hη₁₀_min γ₁ (fun i ↦ by
      dsimp only [γ₁]; split_ifs <;> norm_num), rfl⟩
  have hle_comb :
      combineSliceExp γ₀ η₁₀ ≤ combineSliceExp γ₁ η₁₀ := by
    intro i
    simp only [combineSliceExp_apply]
    split_ifs <;> simp [γ₀, γ₁]
  have hne_comb :
      combineSliceExp γ₀ η₁₀ ≠ combineSliceExp γ₁ η₁₀ := by
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) j₀
    have hL := combineSliceExp_apply_prefix γ₀ η₁₀ ⟨d - 3, by omega⟩
    have hR := combineSliceExp_apply_prefix γ₁ η₁₀ ⟨d - 3, by omega⟩
    have hj₀' : j₀ = ⟨(⟨d - 3, by omega⟩ : Fin (d - 2)).1, by omega⟩ := rfl
    rw [hj₀'] at h0
    change combineSliceExp γ₀ η₁₀ _ =
      combineSliceExp γ₁ η₁₀ _ at h0
    rw [hL, hR] at h0
    simp [γ₀, γ₁] at h0
  have hnot_anti : ¬ IsAntichain (· ≤ ·)
      (sliceUnionGeneratorExponents I 1 (by omega : 2 ≤ d) : Set (Fin d →₀ ℕ)) := fun hanti ↦
    hanti hmem₀ hmem₁ hne_comb hle_comb
  refine ⟨hI, hnot_anti, fun heq ↦ hnot_anti ?_⟩
  rw [heq, coe_minimalMonomialFinset]
  exact isAntichain_minimalMonomialExponents (realPower I 1)

end SliceUnionAndNonMinimality

/-! ### 4. Linking Algorithm 4 to slice ideals and higher-dimensional non-minimality -/

section SliceStaircaseLink

variable {d : ℕ} {K : Type*} [CommRing K]

private lemma minimalMonomialFinset_eq_singleton_zero_of_zero_mem
    {m : ℕ} {J : Ideal (MvPolynomial (Fin m) K)} (h0 : (0 : Fin m →₀ ℕ) ∈ monomialUpperSet J) :
    minimalMonomialFinset J = {0} := by
  ext α
  rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ (h.eq_of_le h0 bot_le).symm, fun h ↦ h ▸ ⟨h0, fun _ _ _ ↦ bot_le⟩⟩

private lemma combineSliceExp_min_max_mem_staircaseStartPoints
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hd : 2 ≤ d)
    {γ : Fin (d - 2) → ℕ} (hγ : γ ∈ slicePrefixes I r hd) :
    combineSliceExp γ (Finsupp.equivFunOnFinite.symm
      ![minScaledVertexCoord I r (secondLastCoord hd),
        maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))]) ∈
      staircaseStartPoints I r hd := by
  obtain ⟨hne, hγ_bnds⟩ := mem_slicePrefixes_iff.mp hγ
  let η₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    ![minScaledVertexCoord I r (secondLastCoord hd),
      maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))]
  have hη₀0 : η₀ 0 = minScaledVertexCoord I r (secondLastCoord hd) := rfl
  have hη₀1 : η₀ 1 = maxScaledVertexCoord I r (lastCoord (by omega : 0 < d)) := rfl
  rw [mem_staircaseStartPoints_iff, mem_hyperrectLatticePoints_iff_bounds]
  refine ⟨⟨hne, fun i ↦ ?_⟩, by simp, by simp [combineSliceExp_lastCoord hd]⟩
  by_cases hi1 : i.1 < d - 2
  · have hi_eq : (⟨(⟨i.1, hi1⟩ : Fin (d - 2)).1, by omega⟩ : Fin d) = i := Fin.ext rfl
    have hval := combineSliceExp_apply_prefix γ η₀ ⟨i.1, hi1⟩
    rw [hi_eq] at hval
    rw [hval]
    exact hγ_bnds ⟨i.1, hi1⟩
  · by_cases hi2 : i.1 = d - 2
    · have hi : i = secondLastCoord hd := Fin.ext (by simp [secondLastCoord_val, hi2])
      rw [hi, combineSliceExp_secondLastCoord, hη₀0]
      exact ⟨le_rfl, minScaledVertexCoord_le_maxScaledVertexCoord hne _⟩
    · have hi : i = lastCoord (by omega : 0 < d) :=
        Fin.ext (by simp only [lastCoord_val]; omega)
      rw [hi, combineSliceExp_lastCoord hd, hη₀1]
      exact ⟨minScaledVertexCoord_le_maxScaledVertexCoord hne _, le_rfl⟩

private lemma combineSliceExp_projectSliceExp_eq_of_mem_staircaseLoopGens
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hd : 2 ≤ d) (γ : Fin (d - 2) → ℕ)
    (η₀ : Fin 2 →₀ ℕ) {β : Fin d →₀ ℕ}
    (hβ : β ∈ staircaseLoopGens I r hd
      (fun i ↦ (combineSliceExp γ η₀ i : ℤ))
      (fun i ↦ (combineSliceExp γ η₀ i : ℤ))) :
    combineSliceExp γ (projectSliceExp hd β) = β := by
  have hpref : (fun i : Fin (d - 2) ↦ β ⟨i.1, by omega⟩) = γ := by
    ext i
    have hi1 : (⟨i.1, by omega⟩ : Fin d) ≠ secondLastCoord hd :=
      Fin.ne_of_val_ne (by simp only [secondLastCoord_val]; exact Nat.ne_of_lt i.2)
    have hi2 : (⟨i.1, by omega⟩ : Fin d) ≠ lastCoord (by omega : 0 < d) :=
      Fin.ne_of_val_ne (by simp only [lastCoord_val]; omega)
    rw [staircaseLoopGens_eq_other_coord hd (combineSliceExp γ η₀) hβ hi1 hi2,
      combineSliceExp_apply_prefix]
  conv_rhs => rw [← combineSliceExp_projectSliceExp hd β]
  rw [hpref]

/-- For every slice prefix `γ ∈ slicePrefixes I r hd`, Algorithm 4's inner loop starting from
`a₀ = combineSliceExp γ (min(V, d - 2), max(V, d - 1))` computes the minimal monomial
exponents of `sliceIdeal I r hd γ`. -/
theorem image_projectSliceExp_staircaseLoopGens_eq_minimalMonomialFinset
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 2 ≤ d)
    {γ : Fin (d - 2) → ℕ} (hγ : γ ∈ slicePrefixes I r hd) :
    let a₀ := combineSliceExp γ (Finsupp.equivFunOnFinite.symm
      ![minScaledVertexCoord I r (secondLastCoord hd),
        maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))])
    a₀ ∈ staircaseStartPoints I r hd ∧
      @Finset.image _ _ (Classical.decEq _) (projectSliceExp hd)
        (staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ))) =
      minimalMonomialFinset (sliceIdeal I r γ) := by
  classical
  let η₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    ![minScaledVertexCoord I r (secondLastCoord hd),
      maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))]
  let a₀ : Fin d →₀ ℕ := combineSliceExp γ η₀
  have ha₀ : a₀ ∈ staircaseStartPoints I r hd :=
    combineSliceExp_min_max_mem_staircaseStartPoints hd hγ
  refine ⟨ha₀, ?_⟩
  let G := staircaseLoopGens I r hd (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (a₀ i : ℤ))
  have hcombine_G : ∀ β ∈ G, combineSliceExp γ (projectSliceExp hd β) = β := fun β hβ ↦
    combineSliceExp_projectSliceExp_eq_of_mem_staircaseLoopGens hd γ η₀ hβ
  have hzero_case (hlat0 : hyperrectLatticePoints I r = {0})
      (h0_np : (0 : Fin d → ℝ) ∈ r • newtonPolyhedron I) :
      @Finset.image _ _ (Classical.decEq _) (projectSliceExp hd) G =
        minimalMonomialFinset (sliceIdeal I r γ) := by
    have ha₀_0 : a₀ = 0 := by
      simpa [hlat0] using (mem_staircaseStartPoints_iff.mp ha₀).1
    have hγ_0 : γ = 0 := by
      ext i
      have hval := congrArg (fun α : Fin d →₀ ℕ ↦ α ⟨i.1, by omega⟩) ha₀_0
      simpa [a₀, combineSliceExp_apply_prefix] using hval
    have ha₀_int : (fun i ↦ (a₀ i : ℤ)) = 0 := by ext i; simp [ha₀_0]
    have ha₀_hyp : intToReal (fun i ↦ (a₀ i : ℤ)) ∈ hyperrect I r := by
      rw [intToReal_expToReal]
      exact mem_hyperrectLatticePoints_iff.mp (mem_staircaseStartPoints_iff.mp ha₀).1
    have ha₀_np : intToReal (fun i ↦ (a₀ i : ℤ)) ∈ r • newtonPolyhedron I := by
      rw [ha₀_int, map_zero]
      exact h0_np
    have hdown_not : intToReal (stepDown hd (fun i ↦ (a₀ i : ℤ))) ∉ hyperrect I r := by
      intro hmem
      obtain ⟨_, hbounds⟩ := mem_hyperrect_iff.mp hmem
      have hlo := (hbounds (lastCoord (by omega : 0 < d))).1
      simp only [intToReal_apply, stepDown_apply, ↓reduceIte, ha₀_0, Finsupp.coe_zero,
        Pi.zero_apply] at hlo
      have hlo_int : (minScaledVertexCoord I r (lastCoord (by omega : 0 < d)) : ℤ) ≤ -1 := by
        exact_mod_cast hlo
      omega
    have hloop_eq : G = {0} := by
      dsimp only [G]
      rw [staircaseLoopGens_def, staircaseLoopRun_step_int ha₀_hyp ha₀_np,
        staircaseLoopRun_step_out_of_mem hdown_not ha₀_np]
      ext β
      simp only [Finset.mem_singleton, Finsupp.ext_iff, nonnegIntToExp_apply, ha₀_0]
      simp
    have h0_comb : combineSliceExp γ 0 = 0 := by
      ext i
      simp [hγ_0, combineSliceExp_apply]
    have h0_slice : (0 : Fin 2 →₀ ℕ) ∈ monomialUpperSet (sliceIdeal I r γ) := by
      rw [mem_monomialUpperSet_iff, sliceIdeal_def]
      refine Ideal.subset_span ⟨0, ?_, rfl⟩
      change expToReal (combineSliceExp γ 0) ∈ r • newtonPolyhedron I
      rw [h0_comb, map_zero]
      exact h0_np
    rw [hloop_eq, minimalMonomialFinset_eq_singleton_zero_of_zero_mem h0_slice]
    ext η
    simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    have hproj0 : projectSliceExp hd 0 = 0 := by ext i; fin_cases i <;> simp
    rw [hproj0, eq_comm]
  by_cases hK : Nontrivial K
  · rcases hr.eq_or_lt with rfl | hr_pos
    · obtain ⟨hne, _⟩ := mem_slicePrefixes_iff.mp hγ
      have hlat0 : hyperrectLatticePoints I 0 = {0} :=
        hyperrectLatticePoints_zero_eq_singleton hne
      obtain ⟨v, hv⟩ := hne
      obtain ⟨β, hβ, _⟩ := mem_scaledVertices_iff.mp hv
      have h0_np : (0 : Fin d → ℝ) ∈ (0 : ℝ) • newtonPolyhedron I :=
        ⟨expToReal β,
          expToReal_mem_newtonPolyhedron (minimalMonomialExponents_subset_monomialUpperSet
            I (mem_minimalMonomialFinset_iff.mp hβ)),
          zero_smul ℝ _⟩
      exact hzero_case hlat0 h0_np
    · let S := @Finset.image _ _ (Classical.decEq _) (projectSliceExp hd) G
      change S = minimalMonomialFinset (sliceIdeal I r γ)
      rw [← Finset.coe_inj, coe_minimalMonomialFinset]
      refine ((isMonomialIdeal_sliceIdeal I r γ).eq_minimalMonomialExponents_iff).mpr ⟨?_, ?_⟩
      · intro η₁ hη₁ η₂ hη₂ hne hle
        simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hη₁ hη₂
        obtain ⟨β₁, hβ₁, rfl⟩ := hη₁
        obtain ⟨β₂, hβ₂, rfl⟩ := hη₂
        have hβ_le : β₁ ≤ β₂ := by
          rw [← hcombine_G β₁ hβ₁, ← hcombine_G β₂ hβ₂]
          exact (combineSliceExp_le_combineSliceExp_iff hd γ).mpr hle
        have hβ_ne : β₁ ≠ β₂ := fun heq ↦ hne (heq ▸ rfl)
        exact isAntichain_staircaseLoopGens hd ha₀ hβ₁ hβ₂ hβ_ne hβ_le
      · refine le_antisymm ?_ ?_
        · rw [sliceIdeal_def, Ideal.span_le]
          rintro _ ⟨η, hη, rfl⟩
          let α := combineSliceExp γ η
          obtain ⟨b, hb_np, hb_le⟩ := (mem_smul_newtonPolyhedron_iff_exists_le hr_pos).mp hη
          let u := natCeilVec b
          have hu_lat : u ∈ hyperrectLatticePoints I r :=
            natCeilVec_mem_hyperrectLatticePoints hr_pos.le hb_np
          have hu_le_α : u ≤ α := natCeilVec_le_iff.mpr hb_le
          have hb_NP : b ∈ r • newtonPolyhedron I := by
            obtain ⟨q, hq_np, rfl⟩ := hb_np
            exact ⟨q, newtonPolytope_subset_newtonPolyhedron I hq_np, rfl⟩
          have hu_NP : expToReal u ∈ r • newtonPolyhedron I :=
            smul_newtonPolyhedron_upward_closed hr_pos hb_NP (le_expToReal_natCeilVec b)
          let α' := combineSliceExp γ (projectSliceExp hd u)
          have hu_le_α' : u ≤ α' := fun i ↦ by
            by_cases hi1 : i.1 < d - 2
            · have hle_i := hu_le_α i
              simpa [α, α', combineSliceExp_apply, hi1] using hle_i
            · by_cases hi2 : i.1 = d - 2
              · have hi : i = secondLastCoord hd :=
                  Fin.ext (by simp [secondLastCoord_val, hi2])
                rw [hi]; simp [α']
              · have hi : i = lastCoord (by omega : 0 < d) :=
                  Fin.ext (by simp only [lastCoord_val]; omega)
                rw [hi]; simp [α', combineSliceExp_lastCoord hd]
          have hα'_le_α : α' ≤ α := fun i ↦ by
            by_cases hi1 : i.1 < d - 2
            · simp [α, α', combineSliceExp_apply, hi1]
            · by_cases hi2 : i.1 = d - 2
              · have hi : i = secondLastCoord hd :=
                  Fin.ext (by simp [secondLastCoord_val, hi2])
                rw [hi]; simpa [α'] using hu_le_α (secondLastCoord hd)
              · have hi : i = lastCoord (by omega : 0 < d) :=
                  Fin.ext (by simp only [lastCoord_val]; omega)
                rw [hi]
                simpa [α', combineSliceExp_lastCoord hd] using
                  hu_le_α (lastCoord (by omega : 0 < d))
          have hα'_NP : expToReal α' ∈ r • newtonPolyhedron I :=
            smul_newtonPolyhedron_upward_closed hr_pos hu_NP (expToReal_le_iff.mpr hu_le_α')
          obtain ⟨hne, hγ_bnds⟩ := mem_slicePrefixes_iff.mp hγ
          obtain ⟨_, hu_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp hu_lat
          have hα'_lat : α' ∈ hyperrectLatticePoints I r := by
            rw [mem_hyperrectLatticePoints_iff_bounds]
            refine ⟨hne, fun i ↦ ?_⟩
            by_cases hi1 : i.1 < d - 2
            · have hval : α' i = γ ⟨i.1, hi1⟩ := by simp [α', combineSliceExp_apply, hi1]
              have hb_i := hγ_bnds ⟨i.1, hi1⟩
              rw [show (⟨(⟨i.1, hi1⟩ : Fin (d - 2)).1, by omega⟩ : Fin d) = i from Fin.ext rfl]
                at hb_i
              rw [hval]
              exact hb_i
            · by_cases hi2 : i.1 = d - 2
              · have hi : i = secondLastCoord hd :=
                  Fin.ext (by simp [secondLastCoord_val, hi2])
                rw [hi]
                simpa [α'] using hu_bnds (secondLastCoord hd)
              · have hi : i = lastCoord (by omega : 0 < d) :=
                  Fin.ext (by simp only [lastCoord_val]; omega)
                rw [hi]
                simpa [α', combineSliceExp_lastCoord hd] using
                  hu_bnds (lastCoord (by omega : 0 < d))
          have hα'_gen : α' ∈ hyperrectGeneratorExponents I r :=
            mem_hyperrectGeneratorExponents_iff.mpr
              ⟨hα'_NP, mem_hyperrectLatticePoints_iff.mp hα'_lat⟩
          have hslice : ∀ i, i ≠ secondLastCoord hd → i ≠ lastCoord (by omega : 0 < d) →
              α' i = a₀ i := fun i hi1 hi2 ↦ by
            have hilt : i.1 < d - 2 := by
              have hne1 : i.1 ≠ d - 2 := fun h ↦ hi1 (Fin.ext (by simp [secondLastCoord_val, h]))
              have hne2 : i.1 ≠ d - 1 := fun h ↦ hi2 (Fin.ext (by simp [lastCoord_val, h]))
              omega
            simp [α', a₀, combineSliceExp_apply, hilt]
          obtain ⟨β, hβ_G, hβα'⟩ :=
            exists_staircaseLoopGens_le_of_slice hr_pos hd ha₀ hα'_gen hslice
          have hproj_le : projectSliceExp hd β ≤ η := by
            have hle := projectSliceExp_mono hd (hβα'.trans hα'_le_α)
            simpa [α] using hle
          exact monomial_one_mem_of_le hproj_le (Ideal.subset_span
            ⟨projectSliceExp hd β, by simpa [S] using ⟨β, hβ_G, rfl⟩, rfl⟩)
        · rw [Ideal.span_le]
          rintro _ ⟨η, hη, rfl⟩
          simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hη
          obtain ⟨β, hβ, rfl⟩ := hη
          have hβ_gen := staircaseLoopGens_subset_hyperrectGeneratorExponents hd ha₀ hβ
          have hβ_np := (mem_hyperrectGeneratorExponents_iff.mp hβ_gen).1
          rw [sliceIdeal_def]
          refine Ideal.subset_span ⟨projectSliceExp hd β, ?_, rfl⟩
          change expToReal (combineSliceExp γ (projectSliceExp hd β)) ∈ r • newtonPolyhedron I
          rwa [hcombine_G β hβ]
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    have hmin0 : minimalMonomialFinset I = {0} :=
      minimalMonomialFinset_eq_singleton_zero_of_zero_mem
        (mem_monomialUpperSet_iff.mpr ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸
          I.zero_mem))
    have hsv0 : scaledVertices I r = {0} := by
      rw [scaledVertices_def, hmin0, Finset.image_singleton, map_zero, smul_zero, natCeilVec_zero]
    have hne : (scaledVertices I r).Nonempty := by rw [hsv0]; exact ⟨0, by simp⟩
    have hmin_c : ∀ i, minScaledVertexCoord I r i = 0 := fun i ↦ by
      obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord hne i
      rw [hsv0, Finset.mem_singleton] at hv
      rw [← hvi, hv, Finsupp.zero_apply]
    have hmax_c : ∀ i, maxScaledVertexCoord I r i = 0 := fun i ↦ by
      rw [maxScaledVertexCoord_def, hsv0, Finset.sup_singleton, Finsupp.zero_apply]
    have hlat0 : hyperrectLatticePoints I r = {0} := by
      ext α
      rw [mem_hyperrectLatticePoints_iff_bounds]
      simp only [hne, true_and, hmin_c, hmax_c, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ by ext i; exact (h i).2, fun h i ↦ by subst h; simp⟩
    have h0_NP : (0 : Fin d → ℝ) ∈ r • newtonPolyhedron I := by
      have h0_mem : (0 : Fin d → ℝ) ∈ newtonPolyhedron I := by
        rw [newtonPolyhedron_def]
        exact subset_convexHull ℝ _ ⟨0, mem_monomialUpperSet_iff.mpr
          ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸ I.zero_mem), map_zero _⟩
      exact ⟨0, h0_mem, smul_zero r⟩
    exact hzero_case hlat0 h0_NP

/-- For all `2 ≤ d` and `0 ≤ r`, Algorithm 4's exponent set `staircaseGeneratorExponents I r hd`
coincides with `sliceUnionGeneratorExponents I r hd`. -/
theorem staircaseGeneratorExponents_eq_sliceUnionGeneratorExponents
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 2 ≤ d) :
    staircaseGeneratorExponents I r (by omega : 0 < d) =
      sliceUnionGeneratorExponents I r hd := by
  classical
  rw [staircaseGeneratorExponents_eq_of_two_le I r hd, sliceUnionGeneratorExponents_def]
  let η₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    ![minScaledVertexCoord I r (secondLastCoord hd),
      maxScaledVertexCoord I r (lastCoord (by omega : 0 < d))]
  have hη₀0 : η₀ 0 = minScaledVertexCoord I r (secondLastCoord hd) := rfl
  have hη₀1 : η₀ 1 = maxScaledVertexCoord I r (lastCoord (by omega : 0 < d)) := rfl
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨a₀, ha₀, hα⟩
    obtain ⟨ha₀_lat, ha₀_j1, ha₀_j2⟩ := mem_staircaseStartPoints_iff.mp ha₀
    obtain ⟨hne, ha₀_bnds⟩ := mem_hyperrectLatticePoints_iff_bounds.mp ha₀_lat
    let γ : Fin (d - 2) → ℕ := fun i ↦ a₀ ⟨i.1, by omega⟩
    have hγ : γ ∈ slicePrefixes I r hd :=
      mem_slicePrefixes_iff.mpr ⟨hne, fun i ↦ ha₀_bnds ⟨i.1, by omega⟩⟩
    have ha₀_eq : combineSliceExp γ η₀ = a₀ := by
      ext i
      by_cases hi1 : i.1 < d - 2
      · simp [γ, combineSliceExp_apply, hi1]
      · by_cases hi2 : i.1 = d - 2
        · have hi : i = secondLastCoord hd := Fin.ext (by simp [secondLastCoord_val, hi2])
          rw [hi, combineSliceExp_secondLastCoord, hη₀0, ha₀_j1]
        · have hi : i = lastCoord (by omega : 0 < d) :=
            Fin.ext (by simp only [lastCoord_val]; omega)
          rw [hi, combineSliceExp_lastCoord hd, hη₀1, ha₀_j2]
    have himg := (image_projectSliceExp_staircaseLoopGens_eq_minimalMonomialFinset hr hd hγ).2
    have hα' : α ∈ staircaseLoopGens I r hd
        (fun i ↦ (combineSliceExp γ η₀ i : ℤ))
        (fun i ↦ (combineSliceExp γ η₀ i : ℤ)) := by
      simpa [ha₀_eq] using hα
    refine ⟨γ, hγ, projectSliceExp hd α, ?_,
      combineSliceExp_projectSliceExp_eq_of_mem_staircaseLoopGens hd γ η₀ hα'⟩
    rw [← himg]
    convert Finset.mem_image_of_mem (projectSliceExp hd) hα'
  · rintro ⟨γ, hγ, η, hη, rfl⟩
    obtain ⟨ha₀_start, himg⟩ :=
      image_projectSliceExp_staircaseLoopGens_eq_minimalMonomialFinset hr hd hγ
    have hη' : ∃ β ∈ staircaseLoopGens I r hd (fun i ↦ (combineSliceExp γ η₀ i : ℤ))
        (fun i ↦ (combineSliceExp γ η₀ i : ℤ)), projectSliceExp hd β = η := by
      have : η ∈ @Finset.image _ _ (Classical.decEq _) (projectSliceExp hd) _ := himg ▸ hη
      simpa only [Finset.mem_image] using this
    obtain ⟨β, hβ, rfl⟩ := hη'
    refine ⟨combineSliceExp γ η₀, ha₀_start, ?_⟩
    simpa [combineSliceExp_projectSliceExp_eq_of_mem_staircaseLoopGens hd γ η₀ hβ] using hβ

/-- Proposition 4.9 (`\label{thm:staircasealg}`), non-minimality for `3 ≤ d`: on the explicit
ideal `I = (x_{d-2}, x_{d-3}^2)` at `r = 1`, Algorithm 4's returned generator set is not an
antichain and strictly differs from `minimalMonomialFinset (realPower I 1)`. -/
theorem staircaseGeneratorExponents_not_minimal_of_three_le [Nontrivial K] (hd : 3 ≤ d) :
    let j₁ : Fin d := secondLastCoord (by omega : 2 ≤ d)
    let j₀ : Fin d := ⟨d - 3, by omega⟩
    let I : Ideal (MvPolynomial (Fin d) K) :=
      Ideal.span {monomial (Finsupp.single j₁ 1) (1 : K),
        monomial (Finsupp.single j₀ 2) (1 : K)}
    IsMonomialIdeal I ∧
      ¬ IsAntichain (· ≤ ·)
          (staircaseGeneratorExponents I 1 (by omega : 0 < d) : Set (Fin d →₀ ℕ)) ∧
      staircaseGeneratorExponents I 1 (by omega : 0 < d) ≠
        minimalMonomialFinset (realPower I 1) := by
  intro j₁ j₀ I
  have hslice := sliceUnionGeneratorExponents_not_minimal_of_three_le (K := K) hd
  dsimp only at hslice ⊢
  rw [← staircaseGeneratorExponents_eq_sliceUnionGeneratorExponents (I := I) zero_le_one
    (by omega : 2 ≤ d)] at hslice
  exact hslice

end SliceStaircaseLink

end Papers.arxiv_2101_10462
