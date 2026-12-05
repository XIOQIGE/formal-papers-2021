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

public import Papers.arxiv_2101_10462.RealPowersDefs

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Hyperrectangle and Improved Hyperrectangle Algorithms for Real Powers

This module formalizes Section 4.2 of Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang
(`arXiv:2101.10462`), introducing the hyperrectangle `hyperrect I r` of a scaled Newton
polyhedron, proving that its lattice points contain a generating set for `realPower I r`, and
verifying correctness of both the hyperrectangle algorithm and its improved last-coordinate scan.

## Main declarations

- `ceilVec`, `natCeilVec`, `scaledVertices`, `minScaledVertexCoord`, `maxScaledVertexCoord`,
  `hyperrect`, `hyperrectLatticePoints`: Definition 4.4 and coordinate bounds `(4.2)`.
- `natCeilVec_mem_hyperrectLatticePoints`, `realPower_eq_span_hyperrect`: Lemma 4.5 (1)–(2).
- `hyperrectGeneratorExponents`, `hyperrectGenerators`,
  `ideal_span_hyperrectGenerators_eq_realPower`,
  `minimalMonomialFinset_realPower_subset_hyperrectGeneratorExponents`: Algorithm 2,
  Proposition 4.6, and minimal generator containment in `hype(I, r) ∩ ℕ^d`.
- `lastCoord`, `updateCoord`, `improvedHyperrectStartPoints`, `moveUpAux`,
  `improvedHyperrectMoveUp`, `improvedHyperrectGeneratorExponents`, `improvedHyperrectGenerators`,
  `improvedHyperrectGenerators_subset_hyperrectGenerators`,
  `ideal_span_improvedHyperrectGenerators_eq_realPower`: Algorithm 3 and its correctness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 4.2, Definition 4.4 (`\label{defn:hyperrect}`, `\label{eq:minmax}`), Lemma 4.5
  (`\label{lem:hype}`), Algorithm 2 (`\label{alg:hyperrect}`), Proposition 4.6
  (`\label{prop:hyperrectalg}`), and Algorithm 3 (`\label{alg:improvedhyperrect}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise BigOperators

/-! ### 1. Scaled vertices and the hyperrectangle of `r • NP(I)` -/

section CeilingAndHyperrect

variable {d : ℕ} {K : Type*} [CommSemiring K]

/-- Coordinatewise integer ceiling vector `⌈x⌉ = (⌈x₁⌉, ..., ⌈x_d⌉)` of `x : Fin d → ℝ`. -/
noncomputable def ceilVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i ↦ ⌈x i⌉

lemma ceilVec_def {d : ℕ} (x : Fin d → ℝ) : ceilVec x = fun i ↦ ⌈x i⌉ := by
  rfl

@[simp]
lemma ceilVec_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ceilVec x i = ⌈x i⌉ := by
  rfl

/-- Coordinatewise natural-number ceiling exponent `natCeilVec x : Fin d →₀ ℕ`, truncating
negative entries to `0`. -/
noncomputable def natCeilVec {d : ℕ} (x : Fin d → ℝ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ Int.toNat ⌈x i⌉)

lemma natCeilVec_def {d : ℕ} (x : Fin d → ℝ) :
    natCeilVec x = Finsupp.equivFunOnFinite.symm (fun i ↦ Int.toNat ⌈x i⌉) := by
  rfl

@[simp]
lemma natCeilVec_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    natCeilVec x i = Int.toNat ⌈x i⌉ := by
  rfl

lemma natCeilVec_le_iff {x : Fin d → ℝ} {α : Fin d →₀ ℕ} :
    natCeilVec x ≤ α ↔ x ≤ expToReal α := by
  simp only [Finsupp.le_def, Pi.le_def, natCeilVec_apply, expToReal_apply]
  refine forall_congr' fun i ↦ ?_
  rw [Int.toNat_le, Int.ceil_le, Int.cast_natCast]

lemma le_expToReal_natCeilVec (x : Fin d → ℝ) : x ≤ expToReal (natCeilVec x) :=
  natCeilVec_le_iff.mp le_rfl

lemma natCeilVec_mono {x y : Fin d → ℝ} (hxy : x ≤ y) : natCeilVec x ≤ natCeilVec y :=
  natCeilVec_le_iff.mpr (hxy.trans (le_expToReal_natCeilVec y))

@[simp]
lemma natCeilVec_expToReal (α : Fin d →₀ ℕ) : natCeilVec (expToReal α) = α := by
  ext i
  simp [natCeilVec_apply, expToReal_apply]

@[simp]
lemma natCeilVec_zero : natCeilVec (0 : Fin d → ℝ) = 0 := by
  ext i
  simp [natCeilVec_apply]

/-- The set of scaled vertices `V(I, r) = {⌈r • α⌉ | α ∈ G(I)}` (Definition 4.4). -/
noncomputable def scaledVertices (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    Finset (Fin d →₀ ℕ) :=
  (minimalMonomialFinset I).image (fun α ↦ natCeilVec (r • expToReal α))

lemma scaledVertices_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    scaledVertices I r =
      (minimalMonomialFinset I).image (fun α ↦ natCeilVec (r • expToReal α)) := by
  rfl

@[simp]
lemma mem_scaledVertices_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {v : Fin d →₀ ℕ} :
    v ∈ scaledVertices I r ↔ ∃ α ∈ minimalMonomialFinset I, natCeilVec (r • expToReal α) = v := by
  simp [scaledVertices_def]

lemma scaledVertices_nonempty_iff [Nontrivial K] {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : IsMonomialIdeal I) (r : ℝ) :
    (scaledVertices I r).Nonempty ↔ I ≠ ⊥ := by
  rw [scaledVertices_def, Finset.image_nonempty, minimalMonomialFinset_nonempty_iff hI]

@[simp]
lemma scaledVertices_bot [Nontrivial K] (r : ℝ) :
    scaledVertices (⊥ : Ideal (MvPolynomial (Fin d) K)) r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  exact ((scaledVertices_nonempty_iff isMonomialIdeal_bot r).mp ⟨v, hv⟩) rfl

/-- Minimum `i`-th coordinate `min(V(I, r), i)` over `V(I, r)`, defaulting to `0` when empty. -/
noncomputable def minScaledVertexCoord (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (i : Fin d) :
    ℕ :=
  if h : (scaledVertices I r).Nonempty then (scaledVertices I r).inf' h (fun v ↦ v i) else 0

lemma minScaledVertexCoord_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (i : Fin d) :
    minScaledVertexCoord I r i =
      if h : (scaledVertices I r).Nonempty then (scaledVertices I r).inf' h (fun v ↦ v i)
      else 0 := by
  rfl

lemma minScaledVertexCoord_eq_inf' {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (h : (scaledVertices I r).Nonempty) (i : Fin d) :
    minScaledVertexCoord I r i = (scaledVertices I r).inf' h (fun v ↦ v i) := by
  simp [minScaledVertexCoord_def, h]

lemma minScaledVertexCoord_le {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {v : Fin d →₀ ℕ}
    (hv : v ∈ scaledVertices I r) (i : Fin d) :
    minScaledVertexCoord I r i ≤ v i := by
  rw [minScaledVertexCoord_eq_inf' ⟨v, hv⟩]
  exact Finset.inf'_le (fun u ↦ u i) hv

lemma exists_mem_scaledVertices_eq_minScaledVertexCoord {I : Ideal (MvPolynomial (Fin d) K)}
    {r : ℝ} (h : (scaledVertices I r).Nonempty) (i : Fin d) :
    ∃ v ∈ scaledVertices I r, v i = minScaledVertexCoord I r i := by
  rw [minScaledVertexCoord_eq_inf' h]
  obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' h (fun v ↦ v i)
  exact ⟨v, hv, hmin.symm⟩

/-- Maximum `i`-th coordinate `max(V(I, r), i)` over `V(I, r)`. -/
noncomputable def maxScaledVertexCoord (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (i : Fin d) :
    ℕ :=
  (scaledVertices I r).sup (fun v ↦ v i)

lemma maxScaledVertexCoord_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (i : Fin d) :
    maxScaledVertexCoord I r i = (scaledVertices I r).sup (fun v ↦ v i) := by
  rfl

lemma le_maxScaledVertexCoord {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {v : Fin d →₀ ℕ}
    (hv : v ∈ scaledVertices I r) (i : Fin d) :
    v i ≤ maxScaledVertexCoord I r i :=
  Finset.le_sup (f := fun u : Fin d →₀ ℕ ↦ u i) hv

lemma minScaledVertexCoord_le_maxScaledVertexCoord {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (h : (scaledVertices I r).Nonempty) (i : Fin d) :
    minScaledVertexCoord I r i ≤ maxScaledVertexCoord I r i := by
  obtain ⟨v, hv, hvi⟩ := exists_mem_scaledVertices_eq_minScaledVertexCoord h i
  exact hvi ▸ le_maxScaledVertexCoord hv i

/-- The hyperrectangle `hype(I, r) = ∏_{i=1}^d [min(V(I, r), i), max(V(I, r), i)]` in `ℝ^d`
(Definition 4.4), equal to `∅` when `V(I, r)` is empty. -/
def hyperrect (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) : Set (Fin d → ℝ) :=
  {c : Fin d → ℝ | (scaledVertices I r).Nonempty ∧
    ∀ i, (minScaledVertexCoord I r i : ℝ) ≤ c i ∧ c i ≤ (maxScaledVertexCoord I r i : ℝ)}

lemma hyperrect_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    hyperrect I r =
      {c : Fin d → ℝ | (scaledVertices I r).Nonempty ∧
        ∀ i, (minScaledVertexCoord I r i : ℝ) ≤ c i ∧
          c i ≤ (maxScaledVertexCoord I r i : ℝ)} := by
  rfl

@[simp]
lemma mem_hyperrect_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} {c : Fin d → ℝ} :
    c ∈ hyperrect I r ↔
      (scaledVertices I r).Nonempty ∧
        ∀ i, (minScaledVertexCoord I r i : ℝ) ≤ c i ∧
          c i ≤ (maxScaledVertexCoord I r i : ℝ) := by
  rfl

@[simp]
lemma hyperrect_bot [Nontrivial K] (r : ℝ) :
    hyperrect (⊥ : Ideal (MvPolynomial (Fin d) K)) r = ∅ := by
  ext c
  simp

/-- The finite set `S(I, r) = hype(I, r) ∩ ℕ^d` of lattice points in the hyperrectangle
(Lemma 4.5). -/
noncomputable def hyperrectLatticePoints (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    Finset (Fin d →₀ ℕ) :=
  if (scaledVertices I r).Nonempty then
    (Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (minScaledVertexCoord I r i) (maxScaledVertexCoord I r i)).image
      Finsupp.equivFunOnFinite.symm
  else ∅

lemma hyperrectLatticePoints_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    hyperrectLatticePoints I r =
      if (scaledVertices I r).Nonempty then
        (Fintype.piFinset fun i : Fin d ↦
          Finset.Icc (minScaledVertexCoord I r i) (maxScaledVertexCoord I r i)).image
          Finsupp.equivFunOnFinite.symm
      else ∅ := by
  rfl

lemma mem_hyperrectLatticePoints_iff_bounds {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {α : Fin d →₀ ℕ} :
    α ∈ hyperrectLatticePoints I r ↔
      (scaledVertices I r).Nonempty ∧
        ∀ i, minScaledVertexCoord I r i ≤ α i ∧ α i ≤ maxScaledVertexCoord I r i := by
  rw [hyperrectLatticePoints_def]
  split_ifs with hne
  · simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, hne, true_and]
    exact ⟨fun ⟨_, hf, h⟩ i ↦ h ▸ hf i, fun hα ↦ ⟨fun i ↦ α i, hα, by ext i; rfl⟩⟩
  · simp [hne]

@[simp]
lemma mem_hyperrectLatticePoints_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {α : Fin d →₀ ℕ} :
    α ∈ hyperrectLatticePoints I r ↔ expToReal α ∈ hyperrect I r := by
  rw [mem_hyperrectLatticePoints_iff_bounds, mem_hyperrect_iff]
  simp only [expToReal_apply, Nat.cast_le]

@[simp]
lemma hyperrectLatticePoints_bot [Nontrivial K] (r : ℝ) :
    hyperrectLatticePoints (⊥ : Ideal (MvPolynomial (Fin d) K)) r = ∅ := by
  ext α
  simp

end CeilingAndHyperrect

/-! ### 2. Lemma 4.5, Hyperrectangle Algorithm, and Improved Hyperrectangle Algorithm -/

section HyperrectAlgorithm

variable {d : ℕ} {K : Type*}

/-- Lemma 4.5 (1) (`\label{lem:hype}`): for `0 ≤ r` and any `p ∈ r • np(I)`, the ceiling
exponent vector `natCeilVec p` belongs to `S(I, r)`. -/
theorem natCeilVec_mem_hyperrectLatticePoints [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) {p : Fin d → ℝ}
    (hp : p ∈ r • newtonPolytope I) :
    natCeilVec p ∈ hyperrectLatticePoints I r := by
  classical
  obtain ⟨q, hq_np, rfl⟩ := hp
  have hmin_ne : (minimalMonomialFinset I).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hset_empty : minimalMonomialExponents I = ∅ := by
      rw [← coe_minimalMonomialFinset, hemp, Finset.coe_empty]
    rw [newtonPolytope_def, hset_empty, Set.image_empty, convexHull_empty] at hq_np
    exact hq_np
  rw [mem_hyperrectLatticePoints_iff_bounds]
  refine ⟨hmin_ne.image _, fun i ↦ ?_⟩
  obtain ⟨α_min, hα_min, hmin_val⟩ := Finset.exists_mem_eq_inf' hmin_ne (fun α ↦ α i)
  obtain ⟨α_max, hα_max, hmax_val⟩ := Finset.exists_mem_eq_sup _ hmin_ne (fun α ↦ α i)
  let m : Fin d → ℕ := fun j ↦ (minimalMonomialFinset I).inf' hmin_ne (fun α ↦ α j)
  let M : Fin d → ℕ := fun j ↦ (minimalMonomialFinset I).sup (fun α ↦ α j)
  let box : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ j, (m j : ℝ) ≤ x j ∧ x j ≤ (M j : ℝ)}
  have hbox_conv : Convex ℝ box := by
    intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx j).1 ha
    have h2 := mul_le_mul_of_nonneg_left (hy j).1 hb
    have h3 := mul_le_mul_of_nonneg_left (hx j).2 ha
    have h4 := mul_le_mul_of_nonneg_left (hy j).2 hb
    refine ⟨?_, ?_⟩
    · calc (m j : ℝ) = a * (m j : ℝ) + b * (m j : ℝ) := by linear_combination -(m j : ℝ) * hab
        _ ≤ a * x j + b * y j := add_le_add h1 h2
    · calc a * x j + b * y j ≤ a * (M j : ℝ) + b * (M j : ℝ) := add_le_add h3 h4
        _ = (M j : ℝ) := by linear_combination (M j : ℝ) * hab
  have hnp_sub : newtonPolytope I ⊆ box := by
    rw [newtonPolytope_def]
    refine convexHull_min ?_ hbox_conv
    rintro _ ⟨α, hα, rfl⟩ j
    have hα_mem : α ∈ minimalMonomialFinset I := mem_minimalMonomialFinset_iff.mpr hα
    refine ⟨?_, ?_⟩
    · rw [expToReal_apply]
      exact Nat.cast_le.mpr (Finset.inf'_le (fun u ↦ u j) hα_mem)
    · rw [expToReal_apply]
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun u : Fin d →₀ ℕ ↦ u j) hα_mem)
  have hq_box := hnp_sub hq_np i
  have hlo_real : (r • expToReal α_min) i ≤ (r • q) i := by
    simp only [Pi.smul_apply, smul_eq_mul, expToReal_apply]
    exact mul_le_mul_of_nonneg_left (by simpa [m, hmin_val] using hq_box.1) hr
  have hhi_real : (r • q) i ≤ (r • expToReal α_max) i := by
    simp only [Pi.smul_apply, smul_eq_mul, expToReal_apply]
    exact mul_le_mul_of_nonneg_left (by simpa [M, hmax_val] using hq_box.2) hr
  have hceil_lo : natCeilVec (r • expToReal α_min) i ≤ natCeilVec (r • q) i :=
    Int.toNat_le_toNat (Int.ceil_mono hlo_real)
  have hceil_hi : natCeilVec (r • q) i ≤ natCeilVec (r • expToReal α_max) i :=
    Int.toNat_le_toNat (Int.ceil_mono hhi_real)
  exact ⟨(minScaledVertexCoord_le (mem_scaledVertices_iff.mpr ⟨α_min, hα_min, rfl⟩) i).trans
      hceil_lo,
    hceil_hi.trans (le_maxScaledVertexCoord (mem_scaledVertices_iff.mpr ⟨α_max, hα_max, rfl⟩) i)⟩

lemma natCeilVec_mem_hyperrect [CommSemiring K] {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : 0 ≤ r) {p : Fin d → ℝ} (hp : p ∈ r • newtonPolytope I) :
    expToReal (natCeilVec p) ∈ hyperrect I r :=
  mem_hyperrectLatticePoints_iff.mp (natCeilVec_mem_hyperrectLatticePoints hr hp)

variable [CommRing K]

/-- Lemma 4.5 (2) (`\label{lem:hype}`): for a monomial ideal `I` and `0 ≤ r`, `realPower I r`
is generated by the monomials whose exponents lie in `r • NP(I) ∩ hype(I, r)`. -/
theorem realPower_eq_span_hyperrect {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I)
    {r : ℝ} (hr : 0 ≤ r) :
    realPower I r =
      Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) ''
        {α : Fin d →₀ ℕ | expToReal α ∈ r • newtonPolyhedron I ∩ hyperrect I r}) := by
  by_cases hK : Nontrivial K
  · rw [realPower_def]
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono fun _ h ↦ h.1))
    rw [Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rcases hr.eq_or_lt with rfl | hr_pos
    · obtain ⟨x, hxNP, _⟩ := hα
      have hI_ne : I ≠ ⊥ := fun hbot ↦ by rw [hbot, newtonPolyhedron_bot] at hxNP; exact hxNP
      obtain ⟨β, hβ⟩ := (minimalMonomialFinset_nonempty_iff hI).mpr hI_ne
      have h0_np : (0 : Fin d → ℝ) ∈ (0 : ℝ) • newtonPolytope I :=
        ⟨expToReal β, expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp hβ),
          zero_smul ℝ _⟩
      have h0_hyp : expToReal (0 : Fin d →₀ ℕ) ∈ hyperrect I 0 := by
        simpa [natCeilVec_zero] using natCeilVec_mem_hyperrect hr h0_np
      have h0_NP : expToReal (0 : Fin d →₀ ℕ) ∈ (0 : ℝ) • newtonPolyhedron I :=
        ⟨x, hxNP, by simp⟩
      exact monomial_one_mem_of_le bot_le (Ideal.subset_span ⟨0, ⟨h0_NP, h0_hyp⟩, rfl⟩)
    · obtain ⟨b, hb_np, hba⟩ := (mem_smul_newtonPolyhedron_iff_exists_le hr_pos).mp hα
      let γ := natCeilVec b
      have hγ_hyp : expToReal γ ∈ hyperrect I r := natCeilVec_mem_hyperrect hr hb_np
      have hb_NP : b ∈ r • newtonPolyhedron I := by
        obtain ⟨q, hq_np, rfl⟩ := hb_np
        exact ⟨q, newtonPolytope_subset_newtonPolyhedron I hq_np, rfl⟩
      have hγ_NP : expToReal γ ∈ r • newtonPolyhedron I :=
        smul_newtonPolyhedron_upward_closed hr_pos hb_NP (le_expToReal_natCeilVec b)
      exact monomial_one_mem_of_le (natCeilVec_le_iff.mpr hba)
        (Ideal.subset_span ⟨γ, ⟨hγ_NP, hγ_hyp⟩, rfl⟩)
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    exact Subsingleton.elim _ _

/-- Exponent vectors returned by the hyperrectangle algorithm (Algorithm 2):
`{α ∈ S(I, r) | α ∈ r • NP(I)}`. -/
noncomputable def hyperrectGeneratorExponents (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    Finset (Fin d →₀ ℕ) :=
  by classical
     exact (hyperrectLatticePoints I r).filter (fun α ↦ expToReal α ∈ r • newtonPolyhedron I)

lemma hyperrectGeneratorExponents_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    hyperrectGeneratorExponents I r =
      let _ := Classical.propDecidable
      (hyperrectLatticePoints I r).filter (fun α ↦ expToReal α ∈ r • newtonPolyhedron I) := by
  rfl

@[simp]
lemma mem_hyperrectGeneratorExponents_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {α : Fin d →₀ ℕ} :
    α ∈ hyperrectGeneratorExponents I r ↔
      expToReal α ∈ r • newtonPolyhedron I ∩ hyperrect I r := by
  classical
  simp only [hyperrectGeneratorExponents, Finset.mem_filter, mem_hyperrectLatticePoints_iff,
    Set.mem_inter_iff]
  exact and_comm

/-- Monomial generators returned by Algorithm 2 (`\label{alg:hyperrect}`). -/
noncomputable def hyperrectGenerators (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    Finset (MvPolynomial (Fin d) K) :=
  @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
    (hyperrectGeneratorExponents I r)

lemma hyperrectGenerators_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    hyperrectGenerators I r =
      @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
        (hyperrectGeneratorExponents I r) := by
  rfl

@[simp]
lemma mem_hyperrectGenerators_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {f : MvPolynomial (Fin d) K} :
    f ∈ hyperrectGenerators I r ↔
      ∃ α ∈ hyperrectGeneratorExponents I r, monomial α (1 : K) = f := by
  classical
  simp [hyperrectGenerators]

/-- Proposition 4.6 (`\label{prop:hyperrectalg}`): if `I` is a monomial ideal and `0 ≤ r`, then
Algorithm 2 returns a (not necessarily minimal) generating set for `realPower I r`. -/
theorem ideal_span_hyperrectGenerators_eq_realPower {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    Ideal.span (hyperrectGenerators I r : Set (MvPolynomial (Fin d) K)) = realPower I r := by
  classical
  rw [realPower_eq_span_hyperrect hI hr]
  simp only [hyperrectGenerators_def, Finset.coe_image]
  congr 1
  ext α
  simp

/-- Every minimal monomial generator exponent of `realPower I r` lies in
`hyperrectGeneratorExponents I r` (the lattice points of `r • NP(I) ∩ hype(I, r)`). -/
theorem minimalMonomialFinset_realPower_subset_hyperrectGeneratorExponents
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    minimalMonomialFinset (realPower I r) ⊆ hyperrectGeneratorExponents I r := by
  classical
  by_cases hK : Nontrivial K
  · intro α hα
    have hα_exp := mem_minimalMonomialFinset_iff.mp hα
    have hα_mem : monomial α (1 : K) ∈ realPower I r :=
      mem_monomialUpperSet_iff.mp (minimalMonomialExponents_subset_monomialUpperSet _ hα_exp)
    rw [← ideal_span_hyperrectGenerators_eq_realPower hI hr, hyperrectGenerators_def,
      @Finset.coe_image _ _ (Classical.decEq _), mem_ideal_span_monomial_image] at hα_mem
    have hsupp : α ∈ (monomial α (1 : K)).support := by simp
    obtain ⟨β, hβ_gen, hβα⟩ := hα_mem α hsupp
    have hβ_mem := mem_hyperrectGeneratorExponents_iff.mp (Finset.mem_coe.mp hβ_gen)
    have hβ_rp : β ∈ monomialUpperSet (realPower I r) := by
      rw [mem_monomialUpperSet_iff, realPower_def]
      exact Ideal.subset_span ⟨β, hβ_mem.1, rfl⟩
    have hαβ : α ≤ β := (mem_minimalMonomialExponents_iff.mp hα_exp).2 hβ_rp hβα
    exact (le_antisymm hβα hαβ) ▸ hβ_gen
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    intro α hα
    have h0 : α = 0 := by
      have h0_mem : (0 : Fin d →₀ ℕ) ∈ monomialUpperSet (realPower I r) :=
        mem_monomialUpperSet_iff.mpr
          ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸ (realPower I r).zero_mem)
      have hα_exp := mem_minimalMonomialFinset_iff.mp hα
      exact le_antisymm ((mem_minimalMonomialExponents_iff.mp hα_exp).2 h0_mem bot_le) bot_le
    subst h0
    have h0_min : (0 : Fin d →₀ ℕ) ∈ minimalMonomialFinset I := by
      rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
      exact ⟨mem_monomialUpperSet_iff.mpr
          ((Subsingleton.elim (monomial 0 (1 : K)) 0).symm ▸ I.zero_mem),
        fun _ _ _ ↦ bot_le⟩
    have h0_np_top : expToReal (0 : Fin d →₀ ℕ) ∈ newtonPolytope I :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp h0_min)
    have h0_np : (0 : Fin d → ℝ) ∈ r • newtonPolytope I := by
      exact ⟨expToReal 0, h0_np_top, by simp⟩
    have h0_hyp : expToReal (0 : Fin d →₀ ℕ) ∈ hyperrect I r := by
      simpa [natCeilVec_zero] using natCeilVec_mem_hyperrect hr h0_np
    have h0_NP : expToReal (0 : Fin d →₀ ℕ) ∈ r • newtonPolyhedron I :=
      ⟨expToReal 0, newtonPolytope_subset_newtonPolyhedron I h0_np_top, by simp⟩
    exact mem_hyperrectGeneratorExponents_iff.mpr ⟨h0_NP, h0_hyp⟩

/-! ### 3. Improved hyperrectangle algorithm (Algorithm 3) -/

/-- The last coordinate index `d - 1 : Fin d` when `0 < d`. -/
def lastCoord {d : ℕ} (hd : 0 < d) : Fin d :=
  ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

lemma lastCoord_def {d : ℕ} (hd : 0 < d) : lastCoord hd = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  rfl

@[simp]
lemma lastCoord_val {d : ℕ} (hd : 0 < d) : (lastCoord hd : ℕ) = d - 1 := by
  rfl

/-- Update a single coordinate of an exponent vector `b : Fin d →₀ ℕ`. -/
noncomputable def updateCoord {d : ℕ} (b : Fin d →₀ ℕ) (i : Fin d) (k : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Function.update b i k)

lemma updateCoord_def {d : ℕ} (b : Fin d →₀ ℕ) (i : Fin d) (k : ℕ) :
    updateCoord b i k = Finsupp.equivFunOnFinite.symm (Function.update b i k) := by
  rfl

@[simp]
lemma updateCoord_apply {d : ℕ} (b : Fin d →₀ ℕ) (i j : Fin d) (k : ℕ) :
    updateCoord b i k j = if j = i then k else b j := by
  classical
  simp [updateCoord_def, Function.update_apply]

@[simp]
lemma updateCoord_self {d : ℕ} (b : Fin d →₀ ℕ) (i : Fin d) :
    updateCoord b i (b i) = b := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- Starting points `{b ∈ S(I, r) | b_d = min(V(I, r), d)}` of Algorithm 3. -/
noncomputable def improvedHyperrectStartPoints (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) : Finset (Fin d →₀ ℕ) :=
  (hyperrectLatticePoints I r).filter
    (fun b ↦ b (lastCoord hd) = minScaledVertexCoord I r (lastCoord hd))

lemma improvedHyperrectStartPoints_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) :
    improvedHyperrectStartPoints I r hd =
      (hyperrectLatticePoints I r).filter
        (fun b ↦ b (lastCoord hd) = minScaledVertexCoord I r (lastCoord hd)) := by
  rfl

@[simp]
lemma mem_improvedHyperrectStartPoints_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 0 < d} {b : Fin d →₀ ℕ} :
    b ∈ improvedHyperrectStartPoints I r hd ↔
      b ∈ hyperrectLatticePoints I r ∧
        b (lastCoord hd) = minScaledVertexCoord I r (lastCoord hd) := by
  simp [improvedHyperrectStartPoints_def]

/-- Iterative `while`-loop kernel for Algorithm 3: increments `k` along `lastCoord hd` until
`updateCoord b (lastCoord hd) k ∈ r • NP(I)` or `k > maxScaledVertexCoord I r (lastCoord hd)`. -/
noncomputable def moveUpAux (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d)
    (b : Fin d →₀ ℕ) (k : ℕ) : ℕ :=
  @ite _ (expToReal (updateCoord b (lastCoord hd) k) ∉ r • newtonPolyhedron I ∧
      k ≤ maxScaledVertexCoord I r (lastCoord hd))
    (Classical.propDecidable _) (moveUpAux I r hd b (k + 1)) k
termination_by maxScaledVertexCoord I r (lastCoord hd) + 1 - k
decreasing_by
  omega

/-- Single-column vertical scan in Algorithm 3 (`\label{alg:improvedhyperrect}`). -/
noncomputable def improvedHyperrectMoveUp (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) (b : Fin d →₀ ℕ) : Option (Fin d →₀ ℕ) :=
  by classical
     let k := moveUpAux I r hd b (b (lastCoord hd))
     let c := updateCoord b (lastCoord hd) k
     exact if expToReal c ∈ r • newtonPolyhedron I then some c else none

lemma improvedHyperrectMoveUp_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) (b : Fin d →₀ ℕ) :
    improvedHyperrectMoveUp I r hd b =
      @ite _ (expToReal (updateCoord b (lastCoord hd)
          (moveUpAux I r hd b (b (lastCoord hd)))) ∈ r • newtonPolyhedron I)
        (Classical.propDecidable _)
        (some (updateCoord b (lastCoord hd) (moveUpAux I r hd b (b (lastCoord hd))))) none := by
  rfl

private lemma moveUpAux_ge (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d)
    (b : Fin d →₀ ℕ) (k : ℕ) :
    k ≤ moveUpAux I r hd b k := by
  rw [moveUpAux]
  split_ifs
  · exact Nat.le_trans (Nat.le_succ k) (moveUpAux_ge I r hd b (k + 1))
  · exact le_rfl
termination_by maxScaledVertexCoord I r (lastCoord hd) + 1 - k
decreasing_by
  omega

private lemma moveUpAux_le_add_one (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d)
    (b : Fin d →₀ ℕ) {k : ℕ} (hk : k ≤ maxScaledVertexCoord I r (lastCoord hd) + 1) :
    moveUpAux I r hd b k ≤ maxScaledVertexCoord I r (lastCoord hd) + 1 := by
  rw [moveUpAux]
  split_ifs with h
  · exact moveUpAux_le_add_one I r hd b (Nat.succ_le_of_lt (Nat.lt_succ_of_le h.2))
  · exact hk
termination_by maxScaledVertexCoord I r (lastCoord hd) + 1 - k
decreasing_by
  omega

private lemma moveUpAux_not_mem_of_lt (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d)
    (b : Fin d →₀ ℕ) (k m : ℕ) (hkm : k ≤ m) (hm : m < moveUpAux I r hd b k) :
    expToReal (updateCoord b (lastCoord hd) m) ∉ r • newtonPolyhedron I := by
  rw [moveUpAux] at hm
  split_ifs at hm with h
  · rcases hkm.eq_or_lt with rfl | hkm_lt
    · exact h.1
    · exact moveUpAux_not_mem_of_lt I r hd b (k + 1) m hkm_lt hm
  · omega
termination_by maxScaledVertexCoord I r (lastCoord hd) + 1 - k
decreasing_by
  omega

private lemma moveUpAux_eq_of_hit (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) (hd : 0 < d)
    (b : Fin d →₀ ℕ) (k m : ℕ) (hkm : k ≤ m)
    (hm_le : m ≤ maxScaledVertexCoord I r (lastCoord hd))
    (hm_mem : expToReal (updateCoord b (lastCoord hd) m) ∈ r • newtonPolyhedron I)
    (hbefore : ∀ j, k ≤ j → j < m →
      expToReal (updateCoord b (lastCoord hd) j) ∉ r • newtonPolyhedron I) :
    moveUpAux I r hd b k = m := by
  rw [moveUpAux]
  rcases hkm.eq_or_lt with rfl | hkm_lt
  · simp [hm_mem]
  · have hk_not := hbefore k le_rfl hkm_lt
    split_ifs with h
    · exact moveUpAux_eq_of_hit I r hd b (k + 1) m hkm_lt hm_le hm_mem
        (fun j hkj hjm ↦ hbefore j (Nat.le_of_succ_le hkj) hjm)
    · push Not at h
      have hgt : maxScaledVertexCoord I r (lastCoord hd) < k := h hk_not
      omega
termination_by maxScaledVertexCoord I r (lastCoord hd) + 1 - k
decreasing_by
  omega

private lemma updateCoord_max_add_one_mem_imp {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : 0 ≤ r) (hd : 0 < d) (b : Fin d →₀ ℕ)
    (hmem : expToReal (updateCoord b (lastCoord hd)
      (maxScaledVertexCoord I r (lastCoord hd) + 1)) ∈ r • newtonPolyhedron I) :
    expToReal (updateCoord b (lastCoord hd) (maxScaledVertexCoord I r (lastCoord hd))) ∈
      r • newtonPolyhedron I := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · obtain ⟨x, _, hx0⟩ := hmem
    have hfun := congr_fun hx0 (lastCoord hd)
    simp only [zero_smul, Pi.zero_apply, expToReal_apply] at hfun
    have h0 : (updateCoord b (lastCoord hd)
        (maxScaledVertexCoord I 0 (lastCoord hd) + 1)) (lastCoord hd) = 0 := by
      exact_mod_cast hfun.symm
    simp at h0
  · obtain ⟨q, hq_np, hq_le⟩ := (mem_smul_newtonPolyhedron_iff_exists_le hr_pos).mp hmem
    have hq_max : (natCeilVec q) (lastCoord hd) ≤ maxScaledVertexCoord I r (lastCoord hd) :=
      (mem_hyperrectLatticePoints_iff_bounds.mp
        (natCeilVec_mem_hyperrectLatticePoints hr hq_np)).2 (lastCoord hd) |>.2
    have hq_real_max : q (lastCoord hd) ≤ (maxScaledVertexCoord I r (lastCoord hd) : ℝ) := by
      calc q (lastCoord hd)
          ≤ expToReal (natCeilVec q) (lastCoord hd) := le_expToReal_natCeilVec q (lastCoord hd)
        _ ≤ (maxScaledVertexCoord I r (lastCoord hd) : ℝ) := by
            rw [expToReal_apply]
            exact Nat.cast_le.mpr hq_max
    refine (mem_smul_newtonPolyhedron_iff_exists_le hr_pos).mpr ⟨q, hq_np, fun j ↦ ?_⟩
    by_cases hj : j = lastCoord hd
    · subst hj; simpa [expToReal_apply, updateCoord_apply] using hq_real_max
    · simpa [expToReal_apply, updateCoord_apply, hj] using hq_le j

/-- Characterization of `improvedHyperrectMoveUp`: when `0 ≤ r` and `b_d ≤ max(V(I, r), d)`,
it returns `some c` iff `c = updateCoord b lastCoord k` for the least `k ∈ [b_d, max(V, d)]`
putting `c` in `r • NP(I)`. -/
theorem improvedHyperrectMoveUp_eq_some_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : 0 ≤ r) (hd : 0 < d) {b c : Fin d →₀ ℕ}
    (hb_le : b (lastCoord hd) ≤ maxScaledVertexCoord I r (lastCoord hd)) :
    improvedHyperrectMoveUp I r hd b = some c ↔
      ∃ k ∈ Finset.Icc (b (lastCoord hd)) (maxScaledVertexCoord I r (lastCoord hd)),
        expToReal (updateCoord b (lastCoord hd) k) ∈ r • newtonPolyhedron I ∧
        (∀ m, b (lastCoord hd) ≤ m → m < k →
          expToReal (updateCoord b (lastCoord hd) m) ∉ r • newtonPolyhedron I) ∧
        c = updateCoord b (lastCoord hd) k := by
  classical
  rw [improvedHyperrectMoveUp_def]
  set k0 := moveUpAux I r hd b (b (lastCoord hd))
  constructor
  · intro hsome
    split_ifs at hsome with hmem
    injection hsome with hc
    have hk0_ge := moveUpAux_ge I r hd b (b (lastCoord hd))
    have hk0_le_succ := moveUpAux_le_add_one I r hd b (Nat.le_succ_of_le hb_le)
    have hk0_le : k0 ≤ maxScaledVertexCoord I r (lastCoord hd) := by
      by_contra hgt
      have hk0_eq : k0 = maxScaledVertexCoord I r (lastCoord hd) + 1 := by omega
      have hmem_max := updateCoord_max_add_one_mem_imp hr hd b (hk0_eq ▸ hmem)
      exact (moveUpAux_not_mem_of_lt I r hd b (b (lastCoord hd))
        (maxScaledVertexCoord I r (lastCoord hd)) hb_le (by omega)) hmem_max
    refine ⟨k0, Finset.mem_Icc.mpr ⟨hk0_ge, hk0_le⟩, hmem, ?_, hc.symm⟩
    exact fun m hbm hmk ↦ moveUpAux_not_mem_of_lt I r hd b (b (lastCoord hd)) m hbm hmk
  · rintro ⟨k, hk_icc, hk_mem, hbefore, rfl⟩
    have hk_bounds := Finset.mem_Icc.mp hk_icc
    have hk0_eq : k0 = k :=
      moveUpAux_eq_of_hit I r hd b (b (lastCoord hd)) k hk_bounds.1 hk_bounds.2 hk_mem hbefore
    simp [hk0_eq, hk_mem]

/-- Exponent vectors returned by the improved hyperrectangle algorithm (Algorithm 3). -/
noncomputable def improvedHyperrectGeneratorExponents (I : Ideal (MvPolynomial (Fin d) K))
    (r : ℝ) (hd : 0 < d) : Finset (Fin d →₀ ℕ) :=
  (improvedHyperrectStartPoints I r hd).biUnion
    (fun b ↦ (improvedHyperrectMoveUp I r hd b).toFinset)

lemma improvedHyperrectGeneratorExponents_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) :
    improvedHyperrectGeneratorExponents I r hd =
      (improvedHyperrectStartPoints I r hd).biUnion
        (fun b ↦ (improvedHyperrectMoveUp I r hd b).toFinset) := by
  rfl

@[simp]
lemma mem_improvedHyperrectGeneratorExponents_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 0 < d} {α : Fin d →₀ ℕ} :
    α ∈ improvedHyperrectGeneratorExponents I r hd ↔
      ∃ b ∈ improvedHyperrectStartPoints I r hd, improvedHyperrectMoveUp I r hd b = some α := by
  simp [improvedHyperrectGeneratorExponents_def]

/-- Monomial generators returned by Algorithm 3 (`\label{alg:improvedhyperrect}`). -/
noncomputable def improvedHyperrectGenerators (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) : Finset (MvPolynomial (Fin d) K) :=
  @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
    (improvedHyperrectGeneratorExponents I r hd)

lemma improvedHyperrectGenerators_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ)
    (hd : 0 < d) :
    improvedHyperrectGenerators I r hd =
      @Finset.image _ _ (Classical.decEq _) (fun α ↦ monomial α (1 : K))
        (improvedHyperrectGeneratorExponents I r hd) := by
  rfl

@[simp]
lemma mem_improvedHyperrectGenerators_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    {hd : 0 < d} {f : MvPolynomial (Fin d) K} :
    f ∈ improvedHyperrectGenerators I r hd ↔
      ∃ α ∈ improvedHyperrectGeneratorExponents I r hd, monomial α (1 : K) = f := by
  classical
  simp [improvedHyperrectGenerators]

/-- Every generator exponent produced by Algorithm 3 belongs to the Algorithm 2 exponent set. -/
theorem improvedHyperrectGeneratorExponents_subset_hyperrectGeneratorExponents
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    improvedHyperrectGeneratorExponents I r hd ⊆ hyperrectGeneratorExponents I r := by
  intro α hα
  obtain ⟨b, hb_start, hmove⟩ := mem_improvedHyperrectGeneratorExponents_iff.mp hα
  obtain ⟨hb_lat, hb_min⟩ := mem_improvedHyperrectStartPoints_iff.mp hb_start
  have hb_bounds := mem_hyperrectLatticePoints_iff_bounds.mp hb_lat
  obtain ⟨k, hk_icc, hk_mem, _, rfl⟩ :=
    (improvedHyperrectMoveUp_eq_some_iff hr hd (hb_bounds.2 (lastCoord hd)).2).mp hmove
  have hk_bounds := Finset.mem_Icc.mp hk_icc
  have hupdate_lat : updateCoord b (lastCoord hd) k ∈ hyperrectLatticePoints I r := by
    rw [mem_hyperrectLatticePoints_iff_bounds]
    refine ⟨hb_bounds.1, fun i ↦ ?_⟩
    by_cases hi : i = lastCoord hd
    · subst hi; simp [hb_min ▸ hk_bounds.1, hk_bounds.2]
    · simp [hi, hb_bounds.2 i]
  exact mem_hyperrectGeneratorExponents_iff.mpr
    ⟨hk_mem, mem_hyperrectLatticePoints_iff.mp hupdate_lat⟩

/-- Every generator returned by Algorithm 3 belongs to the Algorithm 2 generator set. -/
theorem improvedHyperrectGenerators_subset_hyperrectGenerators
    {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    improvedHyperrectGenerators I r hd ⊆ hyperrectGenerators I r := by
  intro f hf
  obtain ⟨α, hα, rfl⟩ := mem_improvedHyperrectGenerators_iff.mp hf
  exact mem_hyperrectGenerators_iff.mpr
    ⟨α, improvedHyperrectGeneratorExponents_subset_hyperrectGeneratorExponents hr hd hα, rfl⟩

/-- Correctness of Algorithm 3 (`\label{alg:improvedhyperrect}`): for `0 < d`, a monomial ideal `I`,
and `0 ≤ r`, `improvedHyperrectGenerators I r hd` generates `realPower I r`. -/
theorem ideal_span_improvedHyperrectGenerators_eq_realPower (hd : 0 < d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 ≤ r) :
    Ideal.span (improvedHyperrectGenerators I r hd : Set (MvPolynomial (Fin d) K)) =
      realPower I r := by
  refine le_antisymm ?_ ?_
  · rw [← ideal_span_hyperrectGenerators_eq_realPower hI hr]
    exact Ideal.span_mono (Finset.coe_subset.mpr
      (improvedHyperrectGenerators_subset_hyperrectGenerators hr hd))
  · rw [← ideal_span_hyperrectGenerators_eq_realPower hI hr, Ideal.span_le]
    rintro _ hmem
    obtain ⟨α, hα, rfl⟩ := mem_hyperrectGenerators_iff.mp (Finset.mem_coe.mp hmem)
    obtain ⟨hα_NP, hα_hyp⟩ := mem_hyperrectGeneratorExponents_iff.mp hα
    have hα_bounds := mem_hyperrectLatticePoints_iff_bounds.mp
      (mem_hyperrectLatticePoints_iff.mpr hα_hyp)
    let b := updateCoord α (lastCoord hd) (minScaledVertexCoord I r (lastCoord hd))
    have hb_lat : b ∈ hyperrectLatticePoints I r := by
      rw [mem_hyperrectLatticePoints_iff_bounds]
      refine ⟨hα_bounds.1, fun i ↦ ?_⟩
      by_cases hi : i = lastCoord hd
      · subst hi; simp [b, minScaledVertexCoord_le_maxScaledVertexCoord hα_bounds.1]
      · simpa [b, hi] using hα_bounds.2 i
    have hb_start : b ∈ improvedHyperrectStartPoints I r hd :=
      mem_improvedHyperrectStartPoints_iff.mpr ⟨hb_lat, by simp [b]⟩
    have hb_le : b (lastCoord hd) ≤ maxScaledVertexCoord I r (lastCoord hd) := by
      simp [b, minScaledVertexCoord_le_maxScaledVertexCoord hα_bounds.1]
    have hupd_α : updateCoord b (lastCoord hd) (α (lastCoord hd)) = α := by
      ext j; by_cases hj : j = lastCoord hd <;> simp [b, hj]
    classical
    let S := (Finset.Icc (b (lastCoord hd)) (maxScaledVertexCoord I r (lastCoord hd))).filter
      (fun k ↦ expToReal (updateCoord b (lastCoord hd) k) ∈ r • newtonPolyhedron I)
    have hα_S : α (lastCoord hd) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
      · simpa [b] using hα_bounds.2 (lastCoord hd)
      · rwa [hupd_α]
    have hS_ne : S.Nonempty := ⟨α (lastCoord hd), hα_S⟩
    let k0 := S.min' hS_ne
    have hk0_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hmove : improvedHyperrectMoveUp I r hd b = some (updateCoord b (lastCoord hd) k0) := by
      refine (improvedHyperrectMoveUp_eq_some_iff hr hd hb_le).mpr
        ⟨k0, hk0_mem.1, hk0_mem.2, fun m hbm hmk hmem_m ↦ ?_, rfl⟩
      have hm_icc : m ∈ Finset.Icc (b (lastCoord hd)) (maxScaledVertexCoord I r (lastCoord hd)) :=
        Finset.mem_Icc.mpr ⟨hbm, le_trans hmk.le (Finset.mem_Icc.mp hk0_mem.1).2⟩
      exact absurd (S.min'_le m (Finset.mem_filter.mpr ⟨hm_icc, hmem_m⟩)) (not_le_of_gt hmk)
    have hc_gen : updateCoord b (lastCoord hd) k0 ∈ improvedHyperrectGeneratorExponents I r hd :=
      mem_improvedHyperrectGeneratorExponents_iff.mpr ⟨b, hb_start, hmove⟩
    have hc_le_α : updateCoord b (lastCoord hd) k0 ≤ α := fun i ↦ by
      by_cases hi : i = lastCoord hd
      · subst hi; simpa using S.min'_le _ hα_S
      · simp [b, hi]
    exact monomial_one_mem_of_le hc_le_α (Ideal.subset_span
      (mem_improvedHyperrectGenerators_iff.mpr ⟨_, hc_gen, rfl⟩))

end HyperrectAlgorithm

end Papers.arxiv_2101_10462
