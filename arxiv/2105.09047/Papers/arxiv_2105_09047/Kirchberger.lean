module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 2: Kirchberger's Theorem (`thm:kirchberger`, `arXiv:2105.09047`)

This module formalizes Theorem 1 (`thm:kirchberger`, Kirchberger 1903) as restated and proved
constructively in Section 2 of *Obstructing Classification via Projection* (`arXiv:2105.09047`).

## Main results

- `thm_kirchberger`: if `P, Q ⊆ ℝ^d` are finite sets with `CH(P) ∩ CH(Q) ≠ ∅`, then there exist
  subsets `P' ⊆ P` and `Q' ⊆ Q` with `CH(P') ∩ CH(Q') ≠ ∅` and `|P'| + |Q'| ≤ d + 2`.
- `thm_kirchberger_eq`: when `d + 2 ≤ |P| + |Q|`, the subsets can be chosen with exact cardinality
  `|P'| + |Q'| = d + 2`.
- `thm_kirchberger_eq_counterexample`: when `|P| + |Q| < d + 2`, the literal equality
  `|P'| + |Q'| = d + 2` cannot hold.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

variable {d : ℕ}

/-- One elimination step in Kirchberger's theorem: if `|P| + |Q| ≥ d + 3` and
`CH(P) ∩ CH(Q) ≠ ∅`, we can drop one point from either `P` or `Q` while preserving nonempty
intersection of convex hulls. -/
private lemma kirchberger_step [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {P Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hinter : (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hcard : d + 3 ≤ P.card + Q.card) :
    (∃ p ∈ P, (convexHull ℝ ((P.erase p : Finset _) : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) ∨
    (∃ q ∈ Q, (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ ((Q.erase q : Finset _) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) := by
  obtain ⟨x, hxP, hxQ⟩ := hinter
  rw [Finset.convexHull_eq] at hxP hxQ
  obtain ⟨lam, hlam_nn, hlam_sum, hlam_eq⟩ := hxP
  obtain ⟨mu, hmu_nn, hmu_sum, hmu_eq⟩ := hxQ
  by_cases hlam0 : ∃ p ∈ P, lam p = 0
  · obtain ⟨p, hpP, hlp⟩ := hlam0
    left
    refine ⟨p, hpP, x, ?_, ?_⟩
    · rw [Finset.convexHull_eq]
      have hsum' : ∑ z ∈ P.erase p, lam z = 1 := by
        rw [Finset.sum_erase_eq_sub hpP, hlp, sub_zero, hlam_sum]
      refine ⟨lam, fun z hz ↦ hlam_nn z (Finset.erase_subset p P hz), hsum', ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hsum']
      rw [Finset.centerMass_eq_of_sum_1 _ id hlam_sum] at hlam_eq
      rw [← hlam_eq]
      exact Finset.sum_erase _ (by rw [hlp, zero_smul])
    · rw [Finset.convexHull_eq]
      exact ⟨mu, hmu_nn, hmu_sum, hmu_eq⟩
  by_cases hmu0 : ∃ q ∈ Q, mu q = 0
  · obtain ⟨q, hqQ, hmq⟩ := hmu0
    right
    refine ⟨q, hqQ, x, ?_, ?_⟩
    · rw [Finset.convexHull_eq]
      exact ⟨lam, hlam_nn, hlam_sum, hlam_eq⟩
    · rw [Finset.convexHull_eq]
      have hsum' : ∑ z ∈ Q.erase q, mu z = 1 := by
        rw [Finset.sum_erase_eq_sub hqQ, hmq, sub_zero, hmu_sum]
      refine ⟨mu, fun z hz ↦ hmu_nn z (Finset.erase_subset q Q hz), hsum', ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hsum']
      rw [Finset.centerMass_eq_of_sum_1 _ id hmu_sum] at hmu_eq
      rw [← hmu_eq]
      exact Finset.sum_erase _ (by rw [hmq, zero_smul])
  push Not at hlam0 hmu0
  let L : ((P → ℝ) × (Q → ℝ)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) :=
    { toFun := fun ab ↦
        (∑ p : P, ab.1 p • (p : EuclideanSpace ℝ (Fin d)) -
            ∑ q : Q, ab.2 q • (q : EuclideanSpace ℝ (Fin d)),
          ∑ p : P, ab.1 p,
          ∑ q : Q, ab.2 q)
      map_add' := fun u v ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        · simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext <;> simp [smul_smul, Finset.smul_sum, Finset.mul_sum, smul_sub] }
  have hdim_dom : Module.finrank ℝ ((P → ℝ) × (Q → ℝ)) = P.card + Q.card := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
    simp
  have hdim_cod : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) = d + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_self]
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hdim_dom, hdim_cod] at hle
    omega
  obtain ⟨⟨a, b⟩, hab_ker, hab_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hab_ker
  have hvec : ∑ p : P, a p • (p : EuclideanSpace ℝ (Fin d)) =
      ∑ q : Q, b q • (q : EuclideanSpace ℝ (Fin d)) :=
    sub_eq_zero.mp (congr_arg Prod.fst hab_ker)
  have hasum : ∑ p : P, a p = 0 := congr_arg (fun z ↦ z.2.1) hab_ker
  have hbsum : ∑ q : Q, b q = 0 := congr_arg (fun z ↦ z.2.2) hab_ker
  have hpos_ex : (∃ p : P, 0 < a p) ∨ (∃ q : Q, 0 < b q) := by
    by_contra hno
    push Not at hno
    have ha0 : ∀ p : P, a p = 0 := fun p ↦
      le_antisymm (hno.1 p) <| by
        by_contra hlt
        push Not at hlt
        have hlt_sum : ∑ p' : P, a p' < ∑ _p' : P, (0 : ℝ) :=
          Finset.sum_lt_sum (fun p' _ ↦ hno.1 p') ⟨p, Finset.mem_univ p, hlt⟩
        rw [Finset.sum_const_zero] at hlt_sum
        linarith
    have hb0 : ∀ q : Q, b q = 0 := fun q ↦
      le_antisymm (hno.2 q) <| by
        by_contra hlt
        push Not at hlt
        have hlt_sum : ∑ q' : Q, b q' < ∑ _q' : Q, (0 : ℝ) :=
          Finset.sum_lt_sum (fun q' _ ↦ hno.2 q') ⟨q, Finset.mem_univ q, hlt⟩
        rw [Finset.sum_const_zero] at hlt_sum
        linarith
    exact hab_ne (Prod.ext (funext ha0) (funext hb0))
  let coeff : P ⊕ Q → ℝ := Sum.elim a b
  let wt : P ⊕ Q → ℝ := Sum.elim (fun p ↦ lam p.1) (fun q ↦ mu q.1)
  let posSet' : Finset (P ⊕ Q) := Finset.univ.filter (fun z ↦ 0 < coeff z)
  have hpos_ne : posSet'.Nonempty := by
    rcases hpos_ex with ⟨p, hp⟩ | ⟨q, hq⟩
    · exact ⟨Sum.inl p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    · exact ⟨Sum.inr q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := posSet'.exists_min_image (fun z ↦ wt z / coeff z) hpos_ne
  let ρ : ℝ := wt z₀ / coeff z₀
  have hcz₀ : 0 < coeff z₀ := (Finset.mem_filter.mp hz₀_mem).2
  have hρ_nonneg : 0 ≤ ρ := by
    refine div_nonneg ?_ hcz₀.le
    cases z₀ with
    | inl p => exact hlam_nn p.1 p.2
    | inr q => exact hmu_nn q.1 q.2
  let lam' : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    if hp : p ∈ P then lam p - ρ * a ⟨p, hp⟩ else 0
  let mu' : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    if hq : q ∈ Q then mu q - ρ * b ⟨q, hq⟩ else 0
  have hlam'_nn : ∀ p ∈ P, 0 ≤ lam' p := by
    intro p hp
    simp only [lam', hp, ↓reduceDIte, sub_nonneg]
    by_cases hap : 0 < a ⟨p, hp⟩
    · have hmem : Sum.inl ⟨p, hp⟩ ∈ posSet' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap⟩
      have hle : ρ ≤ lam p / a ⟨p, hp⟩ := hz₀_min (Sum.inl ⟨p, hp⟩) hmem
      exact (le_div_iff₀ hap).mp hle
    · push Not at hap
      exact (mul_nonpos_of_nonneg_of_nonpos hρ_nonneg hap).trans (hlam_nn p hp)
  have hmu'_nn : ∀ q ∈ Q, 0 ≤ mu' q := by
    intro q hq
    simp only [mu', hq, ↓reduceDIte, sub_nonneg]
    by_cases hbq : 0 < b ⟨q, hq⟩
    · have hmem : Sum.inr ⟨q, hq⟩ ∈ posSet' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbq⟩
      have hle : ρ ≤ mu q / b ⟨q, hq⟩ := hz₀_min (Sum.inr ⟨q, hq⟩) hmem
      exact (le_div_iff₀ hbq).mp hle
    · push Not at hbq
      exact (mul_nonpos_of_nonneg_of_nonpos hρ_nonneg hbq).trans (hmu_nn q hq)
  have hlam'_sum : ∑ p ∈ P, lam' p = 1 := by
    have h1 : ∑ p ∈ P, lam' p = ∑ p : P, (lam p.1 - ρ * a p) := by
      rw [← Finset.sum_coe_sort P lam']
      exact Finset.sum_congr rfl fun p _ ↦ by simp [lam', p.2]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hasum, mul_zero, sub_zero,
      Finset.sum_coe_sort P lam, hlam_sum]
  have hmu'_sum : ∑ q ∈ Q, mu' q = 1 := by
    have h1 : ∑ q ∈ Q, mu' q = ∑ q : Q, (mu q.1 - ρ * b q) := by
      rw [← Finset.sum_coe_sort Q mu']
      exact Finset.sum_congr rfl fun q _ ↦ by simp [mu', q.2]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hbsum, mul_zero, sub_zero,
      Finset.sum_coe_sort Q mu, hmu_sum]
  have hcomb_eq : ∑ p ∈ P, lam' p • p = ∑ q ∈ Q, mu' q • q := by
    have hP_eq : ∑ p ∈ P, lam' p • p =
        x - ρ • ∑ p : P, a p • (p : EuclideanSpace ℝ (Fin d)) := by
      have h1 : ∑ p ∈ P, lam' p • p =
          ∑ p : P, (lam p.1 - ρ * a p) • (p : EuclideanSpace ℝ (Fin d)) := by
        rw [← Finset.sum_coe_sort P (fun p ↦ lam' p • p)]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [lam', p.2]
      rw [h1]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [Finset.sum_coe_sort P (fun p ↦ lam p • p)]
      rw [Finset.centerMass_eq_of_sum_1 _ id hlam_sum] at hlam_eq
      simpa using congr_arg
        (fun z ↦ z - ρ • ∑ p : P, a p • (p : EuclideanSpace ℝ (Fin d))) hlam_eq
    have hQ_eq : ∑ q ∈ Q, mu' q • q =
        x - ρ • ∑ q : Q, b q • (q : EuclideanSpace ℝ (Fin d)) := by
      have h1 : ∑ q ∈ Q, mu' q • q =
          ∑ q : Q, (mu q.1 - ρ * b q) • (q : EuclideanSpace ℝ (Fin d)) := by
        rw [← Finset.sum_coe_sort Q (fun q ↦ mu' q • q)]
        exact Finset.sum_congr rfl fun q _ ↦ by simp [mu', q.2]
      rw [h1]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [Finset.sum_coe_sort Q (fun q ↦ mu q • q)]
      rw [Finset.centerMass_eq_of_sum_1 _ id hmu_sum] at hmu_eq
      simpa using congr_arg
        (fun z ↦ z - ρ • ∑ q : Q, b q • (q : EuclideanSpace ℝ (Fin d))) hmu_eq
    rw [hP_eq, hQ_eq, hvec]
  cases z₀ with
  | inl p₀ =>
    left
    have hlp0 : lam' p₀.1 = 0 := by
      simp only [lam', p₀.2, ↓reduceDIte, ρ, wt, coeff, Sum.elim_inl]
      have ha_pos : 0 < a p₀ := hcz₀
      rw [div_mul_cancel₀ _ ha_pos.ne', sub_self]
    refine ⟨p₀.1, p₀.2, ∑ p ∈ P, lam' p • p, ?_, ?_⟩
    · rw [Finset.convexHull_eq]
      have hsum' : ∑ p ∈ P.erase p₀.1, lam' p = 1 := by
        rw [Finset.sum_erase_eq_sub p₀.2, hlp0, sub_zero, hlam'_sum]
      refine ⟨lam', fun z hz ↦ hlam'_nn z (Finset.erase_subset _ _ hz), hsum', ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hsum']
      exact Finset.sum_erase _ (by rw [hlp0, zero_smul])
    · rw [Finset.convexHull_eq]
      refine ⟨mu', hmu'_nn, hmu'_sum, ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hmu'_sum]
      exact hcomb_eq.symm
  | inr q₀ =>
    right
    have hmq0 : mu' q₀.1 = 0 := by
      simp only [mu', q₀.2, ↓reduceDIte, ρ, wt, coeff, Sum.elim_inr]
      have hb_pos : 0 < b q₀ := hcz₀
      rw [div_mul_cancel₀ _ hb_pos.ne', sub_self]
    refine ⟨q₀.1, q₀.2, ∑ q ∈ Q, mu' q • q, ?_, ?_⟩
    · rw [Finset.convexHull_eq]
      refine ⟨lam', hlam'_nn, hlam'_sum, ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hlam'_sum]
      exact hcomb_eq
    · rw [Finset.convexHull_eq]
      have hsum' : ∑ q ∈ Q.erase q₀.1, mu' q = 1 := by
        rw [Finset.sum_erase_eq_sub q₀.2, hmq0, sub_zero, hmu'_sum]
      refine ⟨mu', fun z hz ↦ hmu'_nn z (Finset.erase_subset _ _ hz), hsum', ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ id hsum']
      exact Finset.sum_erase _ (by rw [hmq0, zero_smul])

/-- **Theorem 1** (`thm:kirchberger`, Kirchberger's theorem): if `P, Q ⊆ ℝ^d` are finite sets with
`CH(P) ∩ CH(Q) ≠ ∅`, then there exist subsets `P' ⊆ P` and `Q' ⊆ Q` with `CH(P') ∩ CH(Q') ≠ ∅`
and `|P'| + |Q'| ≤ d + 2`. -/
theorem thm_kirchberger (P Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hinter : (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) :
    ∃ (P' Q' : Finset (EuclideanSpace ℝ (Fin d))),
      P' ⊆ P ∧ Q' ⊆ Q ∧
        (convexHull ℝ (P' : Set (EuclideanSpace ℝ (Fin d))) ∩
          convexHull ℝ (Q' : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
        P'.card + Q'.card ≤ d + 2 := by
  classical
  have hmain : ∀ n : ℕ, ∀ P Q : Finset (EuclideanSpace ℝ (Fin d)),
      P.card + Q.card = n →
      (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
      ∃ P' Q' : Finset (EuclideanSpace ℝ (Fin d)),
        P' ⊆ P ∧ Q' ⊆ Q ∧
          (convexHull ℝ (P' : Set (EuclideanSpace ℝ (Fin d))) ∩
            convexHull ℝ (Q' : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
          P'.card + Q'.card ≤ d + 2 := by
    intro n
    induction n with
    | zero =>
      intro P Q hcard hinter'
      exact ⟨P, Q, Finset.Subset.rfl, Finset.Subset.rfl, hinter', by omega⟩
    | succ n ih =>
      intro P Q hcard hinter'
      by_cases hle : P.card + Q.card ≤ d + 2
      · exact ⟨P, Q, Finset.Subset.rfl, Finset.Subset.rfl, hinter', hle⟩
      · have hge : d + 3 ≤ P.card + Q.card := by omega
        rcases kirchberger_step hinter' hge with ⟨p, hpP, hinter1⟩ | ⟨q, hqQ, hinter1⟩
        · have hc : (P.erase p).card + Q.card = n := by
            have := Finset.card_erase_add_one hpP
            omega
          obtain ⟨P', Q', hP', hQ', hi', hle'⟩ := ih (P.erase p) Q hc hinter1
          exact ⟨P', Q', hP'.trans (Finset.erase_subset p P), hQ', hi', hle'⟩
        · have hc : P.card + (Q.erase q).card = n := by
            have := Finset.card_erase_add_one hqQ
            omega
          obtain ⟨P', Q', hP', hQ', hi', hle'⟩ := ih P (Q.erase q) hc hinter1
          exact ⟨P', Q', hP', hQ'.trans (Finset.erase_subset q Q), hi', hle'⟩
  exact hmain (P.card + Q.card) P Q rfl hinter

/-- **Theorem 1** (`thm:kirchberger`, exact-cardinality form): when `|P| + |Q| ≥ d + 2`, the
subsets `P' ⊆ P` and `Q' ⊆ Q` can be chosen with `|P'| + |Q'| = d + 2`. -/
theorem thm_kirchberger_eq (P Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hinter : (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty)
    (hcard : d + 2 ≤ P.card + Q.card) :
    ∃ (P' Q' : Finset (EuclideanSpace ℝ (Fin d))),
      P' ⊆ P ∧ Q' ⊆ Q ∧
        (convexHull ℝ (P' : Set (EuclideanSpace ℝ (Fin d))) ∩
          convexHull ℝ (Q' : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
        P'.card + Q'.card = d + 2 := by
  classical
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hinter₀, hle₀⟩ := thm_kirchberger P Q hinter
  have hpad : ∀ m : ℕ, ∀ P₁ Q₁ : Finset (EuclideanSpace ℝ (Fin d)),
      P₁ ⊆ P → Q₁ ⊆ Q →
      (convexHull ℝ (P₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (Q₁ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
      P₁.card + Q₁.card + m = d + 2 →
      ∃ P' Q' : Finset (EuclideanSpace ℝ (Fin d)),
        P' ⊆ P ∧ Q' ⊆ Q ∧
          (convexHull ℝ (P' : Set (EuclideanSpace ℝ (Fin d))) ∩
            convexHull ℝ (Q' : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
          P'.card + Q'.card = d + 2 := by
    intro m
    induction m with
    | zero =>
      intro P₁ Q₁ hP₁ hQ₁ hi₁ heq
      exact ⟨P₁, Q₁, hP₁, hQ₁, hi₁, by omega⟩
    | succ m ih =>
      intro P₁ Q₁ hP₁ hQ₁ hi₁ heq
      have hlt : P₁.card + Q₁.card < P.card + Q.card := by omega
      by_cases hP_lt : P₁.card < P.card
      · have hne : (P \ P₁).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
          not_le_of_gt hP_lt (Finset.card_le_card hsub)
        obtain ⟨p, hp⟩ := hne
        rw [Finset.mem_sdiff] at hp
        refine ih (insert p P₁) Q₁ (Finset.insert_subset hp.1 hP₁) hQ₁ ?_ ?_
        · exact hi₁.mono (Set.inter_subset_inter
            (convexHull_mono (by simp [Finset.coe_insert])) Set.Subset.rfl)
        · rw [Finset.card_insert_of_notMem hp.2]; omega
      · have hQ_lt : Q₁.card < Q.card := by omega
        have hne : (Q \ Q₁).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
          not_le_of_gt hQ_lt (Finset.card_le_card hsub)
        obtain ⟨q, hq⟩ := hne
        rw [Finset.mem_sdiff] at hq
        refine ih P₁ (insert q Q₁) hP₁ (Finset.insert_subset hq.1 hQ₁) ?_ ?_
        · exact hi₁.mono (Set.inter_subset_inter Set.Subset.rfl
            (convexHull_mono (by simp [Finset.coe_insert])))
        · rw [Finset.card_insert_of_notMem hq.2]; omega
  exact hpad (d + 2 - (P₀.card + Q₀.card)) P₀ Q₀ hP₀ hQ₀ hinter₀ (by omega)

/-- Counterexample showing that the literal equality `|P'| + |Q'| = d + 2` in `thm:kirchberger`
cannot hold without the cardinality hypothesis `d + 2 ≤ |P| + |Q|`. -/
theorem thm_kirchberger_eq_counterexample :
    ∃ (P Q : Finset (EuclideanSpace ℝ (Fin 2))),
      Disjoint P Q ∧
      (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ¬ ∃ (P' Q' : Finset (EuclideanSpace ℝ (Fin 2))),
        P' ⊆ P ∧ Q' ⊆ Q ∧ P'.card + Q'.card = 4 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  refine ⟨{p0, p1}, {q0}, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP hxQ
    rcases hxP with rfl | rfl
    · have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hxQ
      simp [p0, q0] at this
    · have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hxQ
      simp [p1, q0] at this
  · refine ⟨q0, ?_, subset_convexHull ℝ _ (by simp)⟩
    have hmid : q0 = (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p1 := by
      ext i; fin_cases i <;> simp [p0, p1, q0]
    rw [hmid]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨P', Q', hP', hQ', hcard⟩
    have h1 : P'.card ≤ 2 := (Finset.card_le_card hP').trans Finset.card_le_two
    have h2 : Q'.card ≤ 1 := (Finset.card_le_card hQ').trans (by simp)
    omega

end Papers.arxiv_2105_09047

end
