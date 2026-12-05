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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Newton Polyhedra and Minkowski Decomposition for Monomial Ideals

This module formalizes the foundational convex-geometric definitions and decomposition results of
Section 2 of Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`), building on
`MvPolynomial.IsMonomialIdeal`, `MvPolynomial.minimalMonomialExponents`, and
`TauCeti.IsRationalPolyhedron` under standard Lean axioms.

## Main declarations

- `expToReal`, `nonnegOrthant`, `newtonPolyhedron`, `newtonPolytope`: exponent-vector embedding,
  the positive orthant, the Newton polyhedron `NP(I)`, and the Newton polytope `np(I)`.
- `newtonPolyhedron_eq_newtonPolytope_add_orthant`: Minkowski-sum decomposition
  `NP(I) = np(I) + ℝ₊^d`.
- `mem_newtonPolyhedron_iff_exists_le`: coordinatewise description of `NP(I)`.
- `mem_newtonPolyhedron_caratheodory`: Carathéodory representation of points in `NP(I)`.
- `isRationalPolyhedron_newtonPolyhedron`: rationality of `NP(I)` as a polyhedron in `ℝ^d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 2 (`\label{s:NP}`), Definitions 2.1–2.2, equations `(2.1)`–`(2.3)`
  (`\label{eq:NP=np+orthant}`, `\label{eq:Caratheodory}`, `\label{eq:NP}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

/-! ### 1. Exponent-vector embedding, orthant, Newton polyhedron, and Newton polytope -/

section BasicDefs

variable {d : ℕ}

/-- Canonical additive embedding of monomial exponent vectors `Fin d →₀ ℕ` into `Fin d → ℝ`. -/
def expToReal {d : ℕ} : (Fin d →₀ ℕ) →+ (Fin d → ℝ) where
  toFun α i := (α i : ℝ)
  map_zero' := by ext i; simp
  map_add' α β := by ext i; simp

lemma expToReal_def {d : ℕ} :
    (expToReal : (Fin d →₀ ℕ) →+ (Fin d → ℝ)) =
      { toFun := fun α i ↦ (α i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun α β ↦ by ext i; simp } := by
  rfl

@[simp]
lemma expToReal_apply (α : Fin d →₀ ℕ) (i : Fin d) : expToReal α i = (α i : ℝ) := by
  rfl

lemma expToReal_injective : Function.Injective (expToReal (d := d)) := by
  intro α β h
  ext i
  exact Nat.cast_injective (congr_fun h i)

@[simp]
lemma expToReal_inj {α β : Fin d →₀ ℕ} : expToReal α = expToReal β ↔ α = β :=
  expToReal_injective.eq_iff

lemma expToReal_le_iff {α β : Fin d →₀ ℕ} : expToReal α ≤ expToReal β ↔ α ≤ β := by
  simp [Pi.le_def, Finsupp.le_def]

lemma expToReal_nonneg (α : Fin d →₀ ℕ) (i : Fin d) : 0 ≤ expToReal α i :=
  Nat.cast_nonneg _

@[simp]
lemma expToReal_nsmul (n : ℕ) (α : Fin d →₀ ℕ) :
    expToReal (n • α) = (n : ℝ) • expToReal α := by
  ext i
  simp [Finsupp.smul_apply]

private lemma expToReal_mem_ratPoints (α : Fin d →₀ ℕ) : expToReal α ∈ ratPoints (Fin d) := by
  rw [mem_ratPoints_iff]
  intro i
  exact ⟨(α i : ℚ), by simp⟩

/-- The nonnegative orthant `ℝ₊^d = {x ∈ ℝ^d | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i, 0 ≤ x i}

lemma nonnegOrthant_def (d : ℕ) :
    nonnegOrthant d = {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
  rfl

@[simp]
lemma mem_nonnegOrthant_iff {x : Fin d → ℝ} : x ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ x i := by
  rfl

lemma zero_mem_nonnegOrthant (d : ℕ) : (0 : Fin d → ℝ) ∈ nonnegOrthant d :=
  fun _ ↦ le_rfl

lemma convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

lemma add_mem_nonnegOrthant {x y : Fin d → ℝ} (hx : x ∈ nonnegOrthant d)
    (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d :=
  fun i ↦ add_nonneg (hx i) (hy i)

lemma smul_mem_nonnegOrthant {r : ℝ} (hr : 0 ≤ r) {x : Fin d → ℝ}
    (hx : x ∈ nonnegOrthant d) : r • x ∈ nonnegOrthant d :=
  fun i ↦ mul_nonneg hr (hx i)

lemma smul_nonnegOrthant {r : ℝ} (hr : 0 < r) :
    r • nonnegOrthant d = nonnegOrthant d := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact smul_mem_nonnegOrthant hr.le hy
  · intro hx
    refine ⟨r⁻¹ • x, smul_mem_nonnegOrthant (inv_nonneg.mpr hr.le) hx, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

lemma nonnegOrthant_eq_pointedCone_hull (d : ℕ) :
    nonnegOrthant d =
      (PointedCone.hull ℝ ((Finset.univ.image (fun j : Fin d ↦ Pi.single j (1 : ℝ)) :
        Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  ext x
  constructor
  · intro hx
    have hsum : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hmem : Pi.single j (1 : ℝ) ∈
        ((Finset.univ.image (fun k : Fin d ↦ Pi.single k (1 : ℝ)) :
          Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      simp
    exact PointedCone.smul_mem _ (hx j) (PointedCone.subset_hull hmem)
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y hy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
      obtain ⟨j, rfl⟩ := hy
      intro i
      by_cases hij : i = j <;> simp [hij]
    · exact zero_mem_nonnegOrthant d
    · intro y₁ y₂ _ _ h₁ h₂
      exact add_mem_nonnegOrthant h₁ h₂
    · intro a y _ hy
      exact smul_mem_nonnegOrthant a.2 hy

/-- The Newton polyhedron `NP(I)` of an ideal `I` in `MvPolynomial (Fin d) K`, defined as the
convex hull of the exponent vectors of all monomials in `I`. -/
def newtonPolyhedron {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    Set (Fin d → ℝ) :=
  convexHull ℝ (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ)))

lemma newtonPolyhedron_def {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolyhedron I = convexHull ℝ (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ))) := by
  rfl

/-- The Newton polytope `np(I)` of an ideal `I` in `MvPolynomial (Fin d) K`, defined as the
convex hull of the exponent vectors of the minimal monomial generators of `I`. -/
def newtonPolytope {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    Set (Fin d → ℝ) :=
  convexHull ℝ (expToReal '' minimalMonomialExponents I)

lemma newtonPolytope_def {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolytope I = convexHull ℝ (expToReal '' minimalMonomialExponents I) := by
  rfl

lemma convex_newtonPolyhedron {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    Convex ℝ (newtonPolyhedron I) :=
  convex_convexHull ℝ _

lemma convex_newtonPolytope {K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial (Fin d) K)) :
    Convex ℝ (newtonPolytope I) :=
  convex_convexHull ℝ _

lemma newtonPolytope_subset_newtonPolyhedron {K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolytope I ⊆ newtonPolyhedron I :=
  convexHull_mono (Set.image_mono (minimalMonomialExponents_subset_monomialUpperSet I))

lemma expToReal_mem_newtonPolyhedron {K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {α : Fin d →₀ ℕ}
    (hα : α ∈ monomialUpperSet I) : expToReal α ∈ newtonPolyhedron I :=
  subset_convexHull ℝ _ ⟨α, hα, rfl⟩

lemma expToReal_mem_newtonPolytope {K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {α : Fin d →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) : expToReal α ∈ newtonPolytope I :=
  subset_convexHull ℝ _ ⟨α, hα, rfl⟩

lemma newtonPolyhedron_subset_nonnegOrthant {K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolyhedron I ⊆ nonnegOrthant d := by
  refine convexHull_min ?_ (convex_nonnegOrthant d)
  rintro _ ⟨α, _, rfl⟩
  exact expToReal_nonneg α

lemma newtonPolytope_subset_nonnegOrthant {K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolytope I ⊆ nonnegOrthant d :=
  (newtonPolytope_subset_newtonPolyhedron I).trans (newtonPolyhedron_subset_nonnegOrthant I)

lemma newtonPolyhedron_mono {K : Type*} [CommSemiring K] {I J : Ideal (MvPolynomial (Fin d) K)}
    (hIJ : I ≤ J) : newtonPolyhedron I ⊆ newtonPolyhedron J :=
  convexHull_mono (Set.image_mono (monomialUpperSet_subset_of_le hIJ))

lemma newtonPolyhedron_bot {K : Type*} [CommSemiring K] [Nontrivial K] :
    newtonPolyhedron (⊥ : Ideal (MvPolynomial (Fin d) K)) = ∅ := by
  rw [newtonPolyhedron_def, monomialUpperSet_bot]
  simp

lemma newtonPolytope_bot {K : Type*} [CommSemiring K] [Nontrivial K] :
    newtonPolytope (⊥ : Ideal (MvPolynomial (Fin d) K)) = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  rw [← newtonPolyhedron_bot (d := d) (K := K)]
  exact newtonPolytope_subset_newtonPolyhedron ⊥

lemma newtonPolytope_top {K : Type*} [CommSemiring K] :
    newtonPolytope (⊤ : Ideal (MvPolynomial (Fin d) K)) = {0} := by
  have hmin : minimalMonomialExponents (⊤ : Ideal (MvPolynomial (Fin d) K)) = {0} := by
    ext α
    rw [mem_minimalMonomialExponents_iff, monomialUpperSet_top]
    constructor
    · intro h
      exact le_antisymm (h.2 (Set.mem_univ (0 : Fin d →₀ ℕ)) bot_le) bot_le
    · rintro rfl
      exact ⟨Set.mem_univ _, fun _ _ _ ↦ bot_le⟩
  rw [newtonPolytope_def, hmin, Set.image_singleton, map_zero, convexHull_singleton]

lemma minimalMonomialFinset_nonempty_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    (minimalMonomialFinset I).Nonempty ↔ I ≠ ⊥ := by
  constructor
  · rintro ⟨α, hα⟩ hbot
    rw [hbot, mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff] at hα
    have hmem := hα.1
    rw [monomialUpperSet_bot] at hmem
    exact hmem
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    rw [hI.eq_span_minimalMonomialFinset, hemp]
    simp

lemma newtonPolyhedron_nonempty_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    (newtonPolyhedron I).Nonempty ↔ I ≠ ⊥ := by
  constructor
  · intro hne hbot
    rw [hbot, newtonPolyhedron_bot] at hne
    exact Set.not_nonempty_empty hne
  · intro hne
    obtain ⟨α, hα⟩ := (minimalMonomialFinset_nonempty_iff hI).mpr hne
    rw [mem_minimalMonomialFinset_iff] at hα
    exact ⟨expToReal α, expToReal_mem_newtonPolyhedron
      (minimalMonomialExponents_subset_monomialUpperSet I hα)⟩

lemma newtonPolytope_nonempty_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    (newtonPolytope I).Nonempty ↔ I ≠ ⊥ := by
  constructor
  · intro hne hbot
    rw [hbot, newtonPolytope_bot] at hne
    exact Set.not_nonempty_empty hne
  · intro hne
    obtain ⟨α, hα⟩ := (minimalMonomialFinset_nonempty_iff hI).mpr hne
    rw [mem_minimalMonomialFinset_iff] at hα
    exact ⟨expToReal α, expToReal_mem_newtonPolytope hα⟩

end BasicDefs

/-! ### 2. Minkowski-sum decomposition, Carathéodory theorem, and rationality of `NP(I)` -/

section Decomposition

variable {d : ℕ} {K : Type*} [CommSemiring K]

/-- Minkowski-sum decomposition `NP(I) = np(I) + ℝ₊^d` (equation `(2.1)`). -/
theorem newtonPolyhedron_eq_newtonPolytope_add_orthant (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolyhedron I = newtonPolytope I + nonnegOrthant d := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((convex_newtonPolytope I).add (convex_nonnegOrthant d))
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le hβ
    refine Set.mem_add.mpr ⟨expToReal α, expToReal_mem_newtonPolytope hα,
      expToReal β - expToReal α, ?_, by abel⟩
    intro i
    exact sub_nonneg.mpr (expToReal_le_iff.mpr hαβ i)
  · rintro _ ⟨b, hb, u, hu, rfl⟩
    have hbNP : b ∈ newtonPolyhedron I := newtonPolytope_subset_newtonPolyhedron I hb
    -- Write `u` as a nonnegative combination of standard basis vectors and absorb into `NP(I)`.
    have hadd_nat : ∀ (x : Fin d → ℝ) (γ : Fin d →₀ ℕ),
        x ∈ newtonPolyhedron I → x + expToReal γ ∈ newtonPolyhedron I := by
      intro x γ hx
      have himg : (fun y ↦ y + expToReal γ) ''
          (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ))) ⊆
          expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ)) := by
        rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨α + γ, (monomialUpperSet I).upper le_self_add hα, map_add expToReal α γ⟩
      let T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
        (AffineEquiv.vaddConst ℝ (expToReal γ)).toAffineMap
      have htrans : x + expToReal γ ∈
          convexHull ℝ ((fun y ↦ y + expToReal γ) ''
            (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ)))) := by
        have himg_eq : (fun y ↦ y + expToReal γ) ''
            (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ))) =
            T '' (expToReal '' (monomialUpperSet I : Set (Fin d →₀ ℕ))) := by
          ext z
          simp only [Set.mem_image, T, AffineEquiv.coe_toAffineMap,
            AffineEquiv.vaddConst_apply, vadd_eq_add]
        rw [himg_eq, ← AffineMap.image_convexHull]
        refine ⟨x, hx, ?_⟩
        simp only [T, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add]
      exact convexHull_mono himg htrans
    -- Express `u` as a convex combination of `0` and `N • e_j` (scaled natural vector).
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ j : Fin d, u j)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hu j) hN
    let w0 : ℝ := 1 - (∑ j : Fin d, u j) / (N : ℝ)
    let w : Fin d → ℝ := fun j ↦ u j / (N : ℝ)
    have hw0_nonneg : 0 ≤ w0 := by
      dsimp [w0]
      have : (∑ j : Fin d, u j) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN.le
      linarith
    have hw_nonneg : ∀ j : Fin d, 0 ≤ w j := fun j ↦ div_nonneg (hu j) hN_pos.le
    have hsum_w : w0 + ∑ j : Fin d, w j = 1 := by
      dsimp [w0, w]
      rw [← Finset.sum_div]
      ring
    have hcomb : b + u = w0 • b + ∑ j : Fin d, w j • (b + expToReal (Finsupp.single j N)) := by
      ext i
      have hsingle : ∀ j : Fin d,
          expToReal (Finsupp.single j N) i = if j = i then (N : ℝ) else 0 := by
        intro j
        by_cases hji : j = i <;> simp [hji]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hsingle]
      have h1 : ∑ j : Fin d, w j * (b i + if j = i then (N : ℝ) else 0) =
          (∑ j : Fin d, w j) * b i + w i * (N : ℝ) := by
        rw [Finset.sum_mul]
        calc ∑ j : Fin d, w j * (b i + if j = i then (N : ℝ) else 0)
            = ∑ j : Fin d, (w j * b i + w j * if j = i then (N : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          _ = (∑ j : Fin d, w j * b i) +
                ∑ j : Fin d, w j * if j = i then (N : ℝ) else 0 := Finset.sum_add_distrib
          _ = (∑ j : Fin d, w j * b i) + w i * (N : ℝ) := by
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [h1]
      have hwiN : w i * (N : ℝ) = u i := div_mul_cancel₀ (u i) hN_pos.ne'
      rw [hwiN]
      have hsum_b : w0 * b i + (∑ j : Fin d, w j) * b i = b i := by
        rw [← add_mul, hsum_w, one_mul]
      linarith
    change b + u ∈ newtonPolyhedron I
    rw [hcomb]
    let f : Option (Fin d) → ℝ := Option.elim' w0 w
    let z : Option (Fin d) → (Fin d → ℝ) :=
      Option.elim' b (fun j ↦ b + expToReal (Finsupp.single j N))
    have hf0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ f o := by
      rintro (_ | j) _
      · exact hw0_nonneg
      · exact hw_nonneg j
    have hf1 : ∑ o : Option (Fin d), f o = 1 := by
      simp [f, hsum_w]
    have hz : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), z o ∈ newtonPolyhedron I := by
      rintro (_ | j) _
      · exact hbNP
      · exact hadd_nat b (Finsupp.single j N) hbNP
    have hmem := (convex_newtonPolyhedron I).sum_mem hf0 hf1 hz
    simpa [f, z] using hmem

/-- Coordinatewise characterization `NP(I) = {a ∈ ℝ^d | ∃ b ∈ np(I), b ≤ a}` (equation `(2.3)`). -/
theorem mem_newtonPolyhedron_iff_exists_le {I : Ideal (MvPolynomial (Fin d) K)} {a : Fin d → ℝ} :
    a ∈ newtonPolyhedron I ↔ ∃ b ∈ newtonPolytope I, b ≤ a := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_orthant]
  constructor
  · rintro ⟨b, hb, u, hu, rfl⟩
    exact ⟨b, hb, fun i ↦ le_add_of_nonneg_right (hu i)⟩
  · rintro ⟨b, hb, hba⟩
    exact ⟨b, hb, a - b, fun i ↦ sub_nonneg.mpr (hba i), by abel_nf⟩

lemma newtonPolyhedron_upward_closed {I : Ideal (MvPolynomial (Fin d) K)} {x y : Fin d → ℝ}
    (hx : x ∈ newtonPolyhedron I) (hxy : x ≤ y) : y ∈ newtonPolyhedron I := by
  rw [mem_newtonPolyhedron_iff_exists_le] at hx ⊢
  obtain ⟨b, hb, hbx⟩ := hx
  exact ⟨b, hb, hbx.trans hxy⟩

lemma newtonPolyhedron_top :
    newtonPolyhedron (⊤ : Ideal (MvPolynomial (Fin d) K)) = nonnegOrthant d := by
  rw [newtonPolyhedron_eq_newtonPolytope_add_orthant, newtonPolytope_top]
  ext x
  simp

/-- Carathéodory decomposition for `NP(I)` (equation `(2.2)`): for `0 < d`, every `a ∈ NP(I)` can
be written as a convex combination of `d` points of `np(I)` plus a nonnegative combination of the
standard basis vectors. -/
theorem mem_newtonPolyhedron_caratheodory (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)}
    {a : Fin d → ℝ} (ha : a ∈ newtonPolyhedron I) :
    ∃ (lam c : Fin d → ℝ) (t : Fin d → (Fin d → ℝ)),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ c j) ∧ (∑ i, lam i = 1) ∧
      (∀ i, t i ∈ newtonPolytope I) ∧
      a = (∑ i, lam i • t i) + ∑ j, c j • Pi.single j (1 : ℝ) := by
  obtain ⟨b, hb, hba⟩ := mem_newtonPolyhedron_iff_exists_le.mp ha
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single i0 1, fun j ↦ a j - b j, fun _ ↦ b, ?_, ?_, ?_, fun _ ↦ hb, ?_⟩
  · intro i
    by_cases h : i = i0 <;> simp [h]
  · intro j
    exact sub_nonneg.mpr (hba j)
  · simp [Pi.single_apply]
  · ext k
    simp [Finset.sum_apply, Pi.single_apply]

/-- The Newton polyhedron of any ideal in `K[x₁, ..., x_d]` is a rational polyhedron in `ℝ^d`. -/
theorem isRationalPolyhedron_newtonPolyhedron (I : Ideal (MvPolynomial (Fin d) K)) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d)) (newtonPolyhedron I) := by
  classical
  let V : Finset (Fin d → ℝ) := (minimalMonomialFinset I).image expToReal
  let R : Finset (Fin d → ℝ) := Finset.univ.image (fun j : Fin d ↦ Pi.single j (1 : ℝ))
  have hV_eq : (V : Set (Fin d → ℝ)) = expToReal '' minimalMonomialExponents I := by
    simp [V, coe_minimalMonomialFinset]
  have hV_rat : (V : Set (Fin d → ℝ)) ⊆ ratPoints (Fin d) := by
    rintro _ hx
    rw [hV_eq] at hx
    obtain ⟨α, _, rfl⟩ := hx
    exact expToReal_mem_ratPoints α
  have hR_rat : (R : Set (Fin d → ℝ)) ⊆ ratPoints (Fin d) := by
    rintro _ hx
    simp only [R, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [mem_ratPoints_iff]
    intro i
    by_cases hij : i = j
    · exact ⟨1, by simp [hij]⟩
    · exact ⟨0, by simp [hij]⟩
  rw [newtonPolyhedron_eq_newtonPolytope_add_orthant, newtonPolytope_def, ← hV_eq,
    nonnegOrthant_eq_pointedCone_hull]
  exact isRationalPolyhedron_convexHull_add_cone hV_rat hR_rat

lemma isClosed_newtonPolyhedron (I : Ideal (MvPolynomial (Fin d) K)) :
    IsClosed (newtonPolyhedron I) :=
  (isRationalPolyhedron_newtonPolyhedron I).isRationalNormalPolyhedron.isClosed

lemma isCompact_newtonPolytope (I : Ideal (MvPolynomial (Fin d) K)) :
    IsCompact (newtonPolytope I) := by
  rw [newtonPolytope_def]
  exact ((finite_minimalMonomialExponents I).image expToReal).isCompact_convexHull ℝ

end Decomposition

end Papers.arxiv_2101_10462
