module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "Tight quasi-symmetric
   designs", arXiv:2101.01946v1, https://arxiv.org/abs/2101.01946v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_01946.DelsarteBounds
public import Papers.arxiv_2101_01946.TriangularEigenspaces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples, Joint Non-Vacuity Witnesses, and Counterexamples to Unqualified Statements

This module provides:

1. **Joint non-vacuity witnesses** verifying that all hypotheses of Theorem 1
   (`theorem_one`), Goethals–Seidel strong regularity (`blockGraph_isStronglyRegular`), and
   Proposition 2 (`proposition_two`) are jointly satisfiable on genuine finite designs:
   - `tight_example_fin6_k4`: the complete family of `4`-subsets on `Fin 6` (Cameron's trivial
     tight `4`-design of all `(v - 2)`-subsets at `v = 6`), simultaneously satisfying the tight
     equality cases of Theorem 1 and Proposition 2.
   - `non_tight_quasiSymmetric_ag23`: the affine plane `AG(2, 3)` on `ZMod 3 × ZMod 3` (`v = 9`,
     `k = 3`, `l = 1`, `b = 12 < 36`, intersection sizes `{0, 1}`), a non-trivial non-tight
     quasi-symmetric design.

2. **Public counterexamples** (under standard Lean axioms) establishing the necessity of the
   boundary hypotheses and sign correction in `README.md` (`## Formalization Notes`):
   - `counterexample_prop2_literal_fin6_k2` and `counterexample_prop2_literal_fin5_k3`:
     quasi-symmetric designs with `#B = v.choose 2` at `k = 2` (`v = 6`) and `k = 3` (`v = 5`)
     that are not `4`-designs (showing `4 ≤ k` is sharp in Proposition 2).
   - `counterexample_thm1_lower_bound_fin5_k4`: a strength-`4`, degree-`1` design on `Fin 5`
     (`k = 4`) violating `v.choose (t / 2) ≤ #B` (showing `k + t / 2 ≤ v` is needed in Theorem 1).
   - `counterexample_thm1_equality_fin6_k2`: a strength-`2`, degree-`2` design on `Fin 6`
     (`k = 2`, satisfying `k + t / 2 ≤ v`) with `#B = v.choose s` but `#B ≠ v.choose (t / 2)`
     (showing `2 * s ≤ k` is needed for the upper-to-lower equality in Theorem 1).
   - `counterexample_blockGraph_eigenvalue_typo_fin5_k3`: explicit `w ∈ blockV1 B` (`w ≠ 0`) on
     the complete `3`-subset design of `Fin 5` refuting the printed eigenvalue formula
     `(r - λ - k - x) / (y - x)` in `main.tex:99` and confirming `(r - λ - k + x) / (y - x)`.
-/

public section

namespace Papers.arxiv_2101_01946

open Finset Matrix

section CompleteFamilyHelpers

private lemma inter_card_bounds_powersetCard {n k : ℕ}
    {b₁ b₂ : Finset (Fin n)} (hb₁ : b₁ ∈ (univ : Finset (Fin n)).powersetCard k)
    (hb₂ : b₂ ∈ (univ : Finset (Fin n)).powersetCard k) (hne : b₁ ≠ b₂) :
    2 * k ≤ n + #(b₁ ∩ b₂) ∧ #(b₁ ∩ b₂) < k := by
  have hc₁ : #b₁ = k := (mem_powersetCard.mp hb₁).2
  have hc₂ : #b₂ = k := (mem_powersetCard.mp hb₂).2
  have hu : #(b₁ ∪ b₂) ≤ n := by
    calc
      #(b₁ ∪ b₂) ≤ #(univ : Finset (Fin n)) := card_le_card (subset_univ _)
      _ = n := by simp
  have hsum := card_union_add_card_inter b₁ b₂
  refine ⟨by omega, ?_⟩
  by_contra hge
  push Not at hge
  have heq : b₁ ∩ b₂ = b₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hsub : b₁ ⊆ b₂ := heq ▸ inter_subset_right
  exact hne (eq_of_subset_of_card_le hsub (by omega))

private lemma not_isTDesign_of_lt {V : Type*} [Fintype V] {B : Finset (Finset V)}
    {t v k : ℕ} (htv : t ≤ v) (hkt : k < t) : ¬ ∃ l : ℕ, B.IsTDesign t v k l := by
  rintro ⟨l, hD⟩
  have hle := (hD.le_of_isTDesign htv).1
  omega

private lemma mem_intersectionSizes_of_witness {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {b₁ b₂ : Finset V} {m : ℕ}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) (hcard : #(b₁ ∩ b₂) = m) :
    m ∈ intersectionSizes B := by
  rw [mem_intersectionSizes]
  exact ⟨b₁, hb₁, b₂, hb₂, hne, hcard⟩

private lemma isTDesign_powersetCard_fin {n t k l : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hl : (n - t).choose (k - t) = l) :
    ((univ : Finset (Fin n)).powersetCard k).IsTDesign t n k l := by
  have h := Finset.isTDesign_powersetCard_univ (V := Fin n) (t := t) (k := k)
    htk (by simpa using hkn)
  simpa [Fintype.card_fin, hl] using h

end CompleteFamilyHelpers

section JointNonVacuity

/-- **Joint non-vacuity witness** for both Theorem 1 (`theorem_one`) and Proposition 2
(`proposition_two`): the complete family `B` of all `4`-subsets of `Fin 6` (Cameron's trivial
tight `4`-design of all `(v - 2)`-subsets at `v = 6`, `main.tex:62-63`) is a quasi-symmetric
`2-(6, 4, 6)` design of degree `2` and strength `4` with `#B = 6.choose 2 = 15`, satisfying all
hypotheses of `theorem_one`, `blockGraph_isStronglyRegular`, and `proposition_two`. -/
theorem tight_example_fin6_k4 :
    let B : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 4
    IsQuasiSymmetricDesign B 6 4 6 ∧
      4 ≤ 4 ∧
      #B = (6 : ℕ).choose 2 ∧
      B.IsTDesign 4 6 4 1 ∧
      HasStrength B 6 4 4 ∧
      4 + 4 / 2 ≤ 6 ∧
      2 * designDegree B ≤ 4 ∧
      intersectionSizes B = {2, 3} ∧
      (blockGraph B 3).IsStronglyRegular := by
  intro B
  have hD2 : B.IsTDesign 2 6 4 6 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hD4 : B.IsTDesign 4 6 4 1 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hinter : intersectionSizes B = {2, 3} := by
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      have ⟨h1, h2⟩ := inter_card_bounds_powersetCard hb₁ hb₂ hne
      omega
    · rintro (rfl | rfl)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2, 3} : Finset (Fin 6))) (b₂ := ({0, 1, 4, 5} : Finset (Fin 6)))
          (by decide) (by decide) (by decide) (by decide)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2, 3} : Finset (Fin 6))) (b₂ := ({0, 1, 2, 4} : Finset (Fin 6)))
          (by decide) (by decide) (by decide) (by decide)
  have hdeg : designDegree B = 2 := by
    rw [designDegree_def, hinter]
    decide
  have hQS : IsQuasiSymmetricDesign B 6 4 6 :=
    isQuasiSymmetricDesign_iff.mpr ⟨hD2, hdeg⟩
  have hcard : #B = (6 : ℕ).choose 2 := by
    simp only [B, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hstr : HasStrength B 6 4 4 := by
    rw [hasStrength_def]
    refine ⟨by omega, ⟨1, hD4⟩, fun t' ht' htv' ↦ not_isTDesign_of_lt htv' (by omega)⟩
  have hinter_pair : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = 2 ∨ #(b₁.1 ∩ b₂.1) = 3 := by
    intro b₁ b₂ hne
    have hmem : #(b₁.1 ∩ b₂.1) ∈ intersectionSizes B :=
      mem_intersectionSizes_of_witness b₁.2 b₂.2 (fun h ↦ hne (Subtype.ext h)) rfl
    rw [hinter] at hmem
    simpa using hmem
  have hsrg : (blockGraph B 3).IsStronglyRegular :=
    blockGraph_isStronglyRegular hQS (by omega : 2 < 3) hinter_pair
  exact ⟨hQS, le_rfl, hcard, hD4, hstr, by omega, by omega, hinter, hsrg⟩

/-- The `12` lines of the affine plane `AG(2, 3)` on `ZMod 3 × ZMod 3`: the `3` vertical lines
`{p | p.1 = c}` and the `9` non-vertical lines `{p | p.2 = m * p.1 + b}`. -/
def ag23Blocks : Finset (Finset (ZMod 3 × ZMod 3)) :=
  (univ.image fun c : ZMod 3 ↦ univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 = c) ∪
    (univ.image fun mb : ZMod 3 × ZMod 3 ↦
      univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = mb.1 * p.1 + mb.2)

private lemma ag23_card_block {L : Finset (ZMod 3 × ZMod 3)} (hL : L ∈ ag23Blocks) : #L = 3 := by
  simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and] at hL
  rcases hL with ⟨c, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
  · have hbij : (univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 = c) =
        univ.image (fun y : ZMod 3 ↦ (c, y)) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [hbij, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    simp
  · have hbij : (univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = m * p.1 + b) =
        univ.image (fun x : ZMod 3 ↦ (x, m * x + b)) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [hbij, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    simp

private lemma ag23_card : #ag23Blocks = 12 := by
  have h1 : #(univ.image fun c : ZMod 3 ↦ univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 = c) = 3 := by
    rw [card_image_of_injective]
    · simp
    · intro c₁ c₂ h
      dsimp only at h
      have hmem : (c₁, (0 : ZMod 3)) ∈ univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 = c₂ := by
        rw [← h]; simp
      simpa using hmem
  have h2 : #(univ.image fun mb : ZMod 3 × ZMod 3 ↦
      univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = mb.1 * p.1 + mb.2) = 9 := by
    rw [card_image_of_injective]
    · simp
    · intro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h
      dsimp only at h
      have h0 : ((0 : ZMod 3), b₁) ∈
          univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = m₂ * p.1 + b₂ := by
        rw [← h]; simp
      have hb : b₁ = b₂ := by simpa using h0
      subst hb
      have h1' : ((1 : ZMod 3), m₁ + b₁) ∈
          univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = m₂ * p.1 + b₁ := by
        rw [← h]; simp
      have hm : m₁ + b₁ = m₂ + b₁ := by simpa using h1'
      exact Prod.ext (add_right_cancel hm) rfl
  have hdisj : Disjoint
      (univ.image fun c : ZMod 3 ↦ univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.1 = c)
      (univ.image fun mb : ZMod 3 × ZMod 3 ↦
        univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = mb.1 * p.1 + mb.2) := by
    rw [disjoint_left]
    intro L hLv hLn
    simp only [mem_image, mem_univ, true_and] at hLv hLn
    obtain ⟨c, rfl⟩ := hLv
    obtain ⟨⟨m, b⟩, heq⟩ := hLn
    have hp0 : (c, m * c + b + 1) ∈
        univ.filter fun p : ZMod 3 × ZMod 3 ↦ p.2 = m * p.1 + b := by
      rw [heq]; simp
    simp only [mem_filter, mem_univ, true_and] at hp0
    have : (1 : ZMod 3) = 0 := by
      have hsub := congr_arg (fun z : ZMod 3 ↦ z - (m * c + b)) hp0
      simp only [add_sub_cancel_left, sub_self] at hsub
      exact hsub
    exact absurd this (by decide)
  rw [ag23Blocks, card_union_of_disjoint hdisj, h1, h2]

private lemma ag23_unique_line (p q : ZMod 3 × ZMod 3) (hpq : p ≠ q) :
    #(ag23Blocks.filter ({p, q} ⊆ ·)) = 1 := by
  have hsub : ∀ L : Finset (ZMod 3 × ZMod 3), ({p, q} ⊆ L) ↔ p ∈ L ∧ q ∈ L := by
    intro L; simp [insert_subset_iff]
  by_cases hx : p.1 = q.1
  · set L₀ : Finset (ZMod 3 × ZMod 3) := univ.filter fun r : ZMod 3 × ZMod 3 ↦ r.1 = p.1
    have hfilt : ag23Blocks.filter ({p, q} ⊆ ·) = {L₀} := by
      ext L
      simp only [mem_filter, hsub, mem_singleton]
      constructor
      · rintro ⟨hL, hp, hq⟩
        simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and] at hL
        rcases hL with ⟨c, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
        · simp only [mem_filter, mem_univ, true_and] at hp
          simp only [L₀, ← hp]
        · simp only [mem_filter, mem_univ, true_and] at hp hq
          have hy : p.2 = q.2 := by rw [hp, hq, hx]
          exact absurd (Prod.ext hx hy) hpq
      · rintro rfl
        refine ⟨?_, by simp [L₀], by simp [L₀, hx.symm]⟩
        simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
        exact Or.inl ⟨p.1, rfl⟩
    rw [hfilt, card_singleton]
  · have hdx : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hinv : ∀ d : ZMod 3, d ≠ 0 → d * d = 1 := by decide
    let m₀ : ZMod 3 := (q.2 - p.2) * (q.1 - p.1)
    let b₀ : ZMod 3 := p.2 - m₀ * p.1
    set L₀ : Finset (ZMod 3 × ZMod 3) :=
      univ.filter fun r : ZMod 3 × ZMod 3 ↦ r.2 = m₀ * r.1 + b₀
    have hq_on : q.2 = m₀ * q.1 + b₀ := by
      have hsq : (q.1 - p.1) * (q.1 - p.1) = 1 := hinv (q.1 - p.1) hdx
      calc
        q.2 = p.2 + (q.2 - p.2) * 1 := by ring
        _ = p.2 + (q.2 - p.2) * ((q.1 - p.1) * (q.1 - p.1)) := by rw [hsq]
        _ = m₀ * q.1 + b₀ := by dsimp only [m₀, b₀]; ring
    have hfilt : ag23Blocks.filter ({p, q} ⊆ ·) = {L₀} := by
      ext L
      simp only [mem_filter, hsub, mem_singleton]
      constructor
      · rintro ⟨hL, hp, hq⟩
        simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and] at hL
        rcases hL with ⟨c, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
        · simp only [mem_filter, mem_univ, true_and] at hp hq
          exact absurd (hp.trans hq.symm) hx
        · simp only [mem_filter, mem_univ, true_and] at hp hq
          have hdiff : q.2 - p.2 = m * (q.1 - p.1) := by rw [hq, hp]; ring
          have hsq : (q.1 - p.1) * (q.1 - p.1) = 1 := hinv (q.1 - p.1) hdx
          have hm : m = m₀ := by
            calc
              m = m * 1 := by ring
              _ = m * ((q.1 - p.1) * (q.1 - p.1)) := by rw [hsq]
              _ = (m * (q.1 - p.1)) * (q.1 - p.1) := by ring
              _ = m₀ := by rw [← hdiff]
          have hb : b = b₀ := by
            subst hm
            dsimp only [b₀]
            rw [hp]
            ring
          subst hm hb
          rfl
      · rintro rfl
        refine ⟨?_, ?_, ?_⟩
        · simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
          exact Or.inr ⟨(m₀, b₀), rfl⟩
        · simp only [L₀, mem_filter, mem_univ, true_and, b₀]
          ring
        · simp only [L₀, mem_filter, mem_univ, true_and]
          exact hq_on
    rw [hfilt, card_singleton]

/-- Non-trivial, non-tight quasi-symmetric design witness: the affine plane `AG(2, 3)` on
`ZMod 3 × ZMod 3` (`v = 9`, `k = 3`, `l = 1`) has degree `2` with intersection sizes `{0, 1}`,
`#ag23Blocks = 12 < 9.choose 2 = 36`, and strongly regular block graph. -/
theorem non_tight_quasiSymmetric_ag23 :
    IsQuasiSymmetricDesign ag23Blocks 9 3 1 ∧
      #ag23Blocks = 12 ∧
      #ag23Blocks < (9 : ℕ).choose 2 ∧
      intersectionSizes ag23Blocks = {0, 1} ∧
      (blockGraph ag23Blocks 1).IsStronglyRegular := by
  have hBIBD : ag23Blocks.IsBIBD 9 3 1 := by
    change ag23Blocks.IsTDesign 2 9 3 1
    rw [Finset.isTDesign_iff]
    refine ⟨by simp, by omega, fun L hL ↦ ag23_card_block hL, fun T hT ↦ ?_⟩
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hT
    exact ag23_unique_line p q hpq
  have hinter : intersectionSizes ag23Blocks = {0, 1} := by
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨L₁, hL₁, L₂, hL₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      by_contra hnot
      have hge : 2 ≤ #(L₁ ∩ L₂) := by omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hge
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hTcard
      have h1 : L₁ ∈ ag23Blocks.filter ({p, q} ⊆ ·) :=
        mem_filter.mpr ⟨hL₁, hTsub.trans inter_subset_left⟩
      have h2 : L₂ ∈ ag23Blocks.filter ({p, q} ⊆ ·) :=
        mem_filter.mpr ⟨hL₂, hTsub.trans inter_subset_right⟩
      have hc1 : #(ag23Blocks.filter ({p, q} ⊆ ·)) = 1 := ag23_unique_line p q hpq
      obtain ⟨L, hL⟩ := card_eq_one.mp hc1
      rw [hL, mem_singleton] at h1 h2
      exact hne (h1.trans h2.symm)
    · rintro (rfl | rfl)
      · let L₀ : Finset (ZMod 3 × ZMod 3) := univ.filter fun p ↦ p.1 = 0
        let L₁ : Finset (ZMod 3 × ZMod 3) := univ.filter fun p ↦ p.1 = 1
        refine mem_intersectionSizes_of_witness (b₁ := L₀) (b₂ := L₁) ?_ ?_ ?_ ?_
        · simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
          exact Or.inl ⟨0, rfl⟩
        · simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
          exact Or.inl ⟨1, rfl⟩
        · intro heq
          have : ((0 : ZMod 3), (0 : ZMod 3)) ∈ L₁ := by rw [← heq]; simp [L₀]
          simp [L₁] at this
        · have hemp : L₀ ∩ L₁ = ∅ := by
            ext ⟨x, y⟩
            simp only [L₀, L₁, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
              not_and]
            intro h0 h1
            exact absurd (h0.symm.trans h1) (by decide)
          rw [hemp, card_empty]
      · let L₀ : Finset (ZMod 3 × ZMod 3) := univ.filter fun p ↦ p.1 = 0
        let Lh : Finset (ZMod 3 × ZMod 3) := univ.filter fun p ↦ p.2 = 0 * p.1 + 0
        refine mem_intersectionSizes_of_witness (b₁ := L₀) (b₂ := Lh) ?_ ?_ ?_ ?_
        · simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
          exact Or.inl ⟨0, rfl⟩
        · simp only [ag23Blocks, mem_union, mem_image, mem_univ, true_and]
          exact Or.inr ⟨(0, 0), rfl⟩
        · intro heq
          have : ((0 : ZMod 3), (1 : ZMod 3)) ∈ Lh := by rw [← heq]; simp [L₀]
          simp [Lh] at this
        · have hsing : L₀ ∩ Lh = {(0, 0)} := by
            ext ⟨x, y⟩
            simp [L₀, Lh, Prod.ext_iff]
          rw [hsing, card_singleton]
  have hdeg : designDegree ag23Blocks = 2 := by
    rw [designDegree_def, hinter]
    decide
  have hQS : IsQuasiSymmetricDesign ag23Blocks 9 3 1 :=
    isQuasiSymmetricDesign_iff.mpr ⟨hBIBD, hdeg⟩
  have hinter_pair : ∀ b₁ b₂ : ag23Blocks, b₁ ≠ b₂ →
      #(b₁.1 ∩ b₂.1) = 0 ∨ #(b₁.1 ∩ b₂.1) = 1 := by
    intro b₁ b₂ hne
    have hmem : #(b₁.1 ∩ b₂.1) ∈ intersectionSizes ag23Blocks :=
      mem_intersectionSizes_of_witness b₁.2 b₂.2 (fun h ↦ hne (Subtype.ext h)) rfl
    rw [hinter] at hmem
    simpa using hmem
  exact ⟨hQS, ag23_card, by rw [ag23_card]; decide, hinter,
    blockGraph_isStronglyRegular hQS (by omega : 0 < 1) hinter_pair⟩

end JointNonVacuity

section ErrataCounterexamples

/-- **Counterexample to literal Proposition 2 at `k = 2`** (`## Formalization Notes` Item 1):
on `V = Fin 6`, the complete family `B` of all `2`-subsets is a quasi-symmetric `2-(6, 2, 1)`
design with `#B = 6.choose 2 = 15`, yet it is not a `4`-design (since `k = 2 < 4`). -/
theorem counterexample_prop2_literal_fin6_k2 :
    let B : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 2
    IsQuasiSymmetricDesign B 6 2 1 ∧
      #B = (6 : ℕ).choose 2 ∧
      ¬ ∃ l₄ : ℕ, B.IsTDesign 4 6 2 l₄ := by
  intro B
  have hD2 : B.IsTDesign 2 6 2 1 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hinter : intersectionSizes B = {0, 1} := by
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      have ⟨_, h2⟩ := inter_card_bounds_powersetCard hb₁ hb₂ hne
      omega
    · rintro (rfl | rfl)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1} : Finset (Fin 6))) (b₂ := ({2, 3} : Finset (Fin 6)))
          (by decide) (by decide) (by decide) (by decide)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1} : Finset (Fin 6))) (b₂ := ({0, 2} : Finset (Fin 6)))
          (by decide) (by decide) (by decide) (by decide)
  have hdeg : designDegree B = 2 := by
    rw [designDegree_def, hinter]
    decide
  exact ⟨isQuasiSymmetricDesign_iff.mpr ⟨hD2, hdeg⟩, by simp [B],
    not_isTDesign_of_lt (by omega) (by omega)⟩

/-- **Counterexample to literal Proposition 2 at `k = 3`** (`## Formalization Notes` Item 1):
on `V = Fin 5`, the complete family `B` of all `3`-subsets is a quasi-symmetric `2-(5, 3, 3)`
design with `#B = 5.choose 2 = 10`, yet it is not a `4`-design (since `k = 3 < 4`). -/
theorem counterexample_prop2_literal_fin5_k3 :
    let B : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 3
    IsQuasiSymmetricDesign B 5 3 3 ∧
      #B = (5 : ℕ).choose 2 ∧
      ¬ ∃ l₄ : ℕ, B.IsTDesign 4 5 3 l₄ := by
  intro B
  have hD2 : B.IsTDesign 2 5 3 3 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hinter : intersectionSizes B = {1, 2} := by
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      have ⟨h1, h2⟩ := inter_card_bounds_powersetCard hb₁ hb₂ hne
      omega
    · rintro (rfl | rfl)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2} : Finset (Fin 5))) (b₂ := ({0, 3, 4} : Finset (Fin 5)))
          (by decide) (by decide) (by decide) (by decide)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2} : Finset (Fin 5))) (b₂ := ({0, 1, 3} : Finset (Fin 5)))
          (by decide) (by decide) (by decide) (by decide)
  have hdeg : designDegree B = 2 := by
    rw [designDegree_def, hinter]
    decide
  exact ⟨isQuasiSymmetricDesign_iff.mpr ⟨hD2, hdeg⟩,
    by simp only [B, card_powersetCard, card_univ, Fintype.card_fin]; decide,
    not_isTDesign_of_lt (by omega) (by omega)⟩

/-- **Counterexample to the unguarded lower bound in Theorem 1**
(`README.md` `## Formalization Notes` Item 2):
on `V = Fin 5`, the complete family `B` of all `4`-subsets has strength `t = 4` (`e = 2`),
degree `s = 1`, and `#B = 5 < 10 = 5.choose 2`, violating `v.choose (t / 2) ≤ #B` when
`k + t / 2 ≤ v` is omitted. -/
theorem counterexample_thm1_lower_bound_fin5_k4 :
    let B : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 4
    HasStrength B 5 4 4 ∧
      designDegree B = 1 ∧
      ¬ ((5 : ℕ).choose (4 / 2) ≤ #B) := by
  intro B
  have hD4 : B.IsTDesign 4 5 4 1 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hstr : HasStrength B 5 4 4 := by
    rw [hasStrength_def]
    refine ⟨by omega, ⟨1, hD4⟩, fun t' ht' htv' ↦ not_isTDesign_of_lt htv' (by omega)⟩
  have hinter : intersectionSizes B = {3} := by
    ext m
    simp only [mem_singleton]
    constructor
    · intro hm
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      have ⟨h1, h2⟩ := inter_card_bounds_powersetCard hb₁ hb₂ hne
      omega
    · rintro rfl
      exact mem_intersectionSizes_of_witness
        (b₁ := ({0, 1, 2, 3} : Finset (Fin 5))) (b₂ := ({0, 1, 2, 4} : Finset (Fin 5)))
        (by decide) (by decide) (by decide) (by decide)
  have hdeg : designDegree B = 1 := by
    rw [designDegree_def, hinter]
    decide
  exact ⟨hstr, hdeg,
    by simp only [B, card_powersetCard, card_univ, Fintype.card_fin]; decide⟩

/-- **Counterexample to the unguarded upper-to-lower equality in Theorem 1**
(`README.md` `## Formalization Notes` Item 2):
on `V = Fin 6`, the complete family `B` of all `2`-subsets has strength `t = 2` (`e = 1`),
degree `s = 2`, satisfies `k + t / 2 = 3 ≤ 6`, and achieves `#B = 15 = 6.choose 2`, yet
`#B ≠ 6 = 6.choose 1` (showing `2 * s ≤ k` is needed). -/
theorem counterexample_thm1_equality_fin6_k2 :
    let B : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 2
    HasStrength B 6 2 2 ∧
      designDegree B = 2 ∧
      2 + 2 / 2 ≤ 6 ∧
      #B = (6 : ℕ).choose (designDegree B) ∧
      #B ≠ (6 : ℕ).choose (2 / 2) := by
  intro B
  have hD2 : B.IsTDesign 2 6 2 1 :=
    isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
  have hstr : HasStrength B 6 2 2 := by
    rw [hasStrength_def]
    refine ⟨by omega, ⟨1, hD2⟩, fun t' ht' htv' ↦ not_isTDesign_of_lt htv' (by omega)⟩
  have hQS := counterexample_prop2_literal_fin6_k2.1
  have hdeg : designDegree B = 2 := (isQuasiSymmetricDesign_iff.mp hQS).2
  refine ⟨hstr, hdeg, by omega, ?_, ?_⟩
  · rw [hdeg]; simp [B]
  · simp only [B, card_powersetCard, card_univ, Fintype.card_fin]; decide

/-- **Counterexample to the printed block-graph eigenvalue sign in `main.tex:99`**
(`README.md` `## Formalization Notes` Item 3): on the quasi-symmetric `2-(5, 3, 3)` design `B`
of all `3`-subsets of `Fin 5` (`r = 6`, `λ = 3`, `k = 3`, `x = 1`, `y = 2`), the nonzero vector
`w = blockPointIndicator B 0 - blockPointIndicator B 1 ∈ blockV1 B` satisfies
`A *ᵥ w = ((r - λ - k + x) / (y - x)) • w` (`= 1 • w`), refuting the printed eigenvalue
`(r - λ - k - x) / (y - x)` (`= -1`). -/
theorem counterexample_blockGraph_eigenvalue_typo_fin5_k3 :
    let B : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 3
    let w : B → ℝ := blockPointIndicator B 0 - blockPointIndicator B 1
    IsQuasiSymmetricDesign B 5 3 3 ∧
      intersectionSizes B = {1, 2} ∧
      (∀ p : Fin 5, #(B.filter (p ∈ ·)) = 6) ∧
      w ∈ blockV1 B ∧
      w ≠ 0 ∧
      (blockGraph B 2).adjMatrix ℝ *ᵥ w =
        (((6 : ℝ) - 3 - 3 + 1) / (2 - 1)) • w ∧
      (blockGraph B 2).adjMatrix ℝ *ᵥ w ≠
        (((6 : ℝ) - 3 - 3 - 1) / (2 - 1)) • w := by
  intro B w
  have hQS : IsQuasiSymmetricDesign B 5 3 3 := counterexample_prop2_literal_fin5_k3.1
  have hB : B.IsBIBD 5 3 3 := (isQuasiSymmetricDesign_iff.mp hQS).1
  have hinter : intersectionSizes B = {1, 2} := by
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_intersectionSizes.mp hm
      have ⟨h1, h2⟩ := inter_card_bounds_powersetCard hb₁ hb₂ hne
      omega
    · rintro (rfl | rfl)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2} : Finset (Fin 5))) (b₂ := ({0, 3, 4} : Finset (Fin 5)))
          (by decide) (by decide) (by decide) (by decide)
      · exact mem_intersectionSizes_of_witness
          (b₁ := ({0, 1, 2} : Finset (Fin 5))) (b₂ := ({0, 1, 3} : Finset (Fin 5)))
          (by decide) (by decide) (by decide) (by decide)
  have hr : ∀ p : Fin 5, #(B.filter (p ∈ ·)) = 6 := by
    have hD1 : B.IsTDesign 1 5 3 6 :=
      isTDesign_powersetCard_fin (by decide) (by decide) (by decide)
    intro p
    have hp := hD1.card_filter_subset_eq (T := {p}) (card_singleton p)
    simpa [singleton_subset_iff] using hp
  have hwV1 : w ∈ blockV1 B := by
    rw [mem_blockV1]
    refine ⟨(mem_blockV01_iff_exists_mulVec B w).mpr ?_, ?_⟩
    · refine ⟨Pi.single (0 : Fin 5) (1 : ℝ) - Pi.single (1 : Fin 5) (1 : ℝ), ?_⟩
      rw [pointBlockIncidence_transpose_mulVec_eq_sum]
      ext b
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w]
      rw [Finset.sum_congr rfl fun x _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib]
      simp [Pi.single_apply]
    · have hdot_pt : ∀ p : Fin 5, dotProduct (allOnesVec B) (blockPointIndicator B p) = 6 := by
        intro p
        simp only [dotProduct, allOnesVec_apply, blockPointIndicator_apply, one_mul,
          Finset.sum_boole]
        have hcard : #(Finset.univ.filter fun b : B ↦ p ∈ b.1) = #(B.filter (p ∈ ·)) := by
          refine Finset.card_bij (fun b _ ↦ b.1) ?_ ?_ ?_
          · intro b hb
            simp only [mem_filter, mem_univ, true_and] at hb ⊢
            exact ⟨b.2, hb⟩
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro β hβ
            simp only [mem_filter] at hβ
            exact ⟨⟨β, hβ.1⟩, by simp [hβ.2], rfl⟩
        rw [hcard, hr p]
        norm_num
      simp only [w, dotProduct_sub, hdot_pt 0, hdot_pt 1, sub_self]
  have hwne : w ≠ 0 := by
    intro h0
    let b₀ : B := ⟨({0, 2, 3} : Finset (Fin 5)), by decide⟩
    have hb₀ : w b₀ = 0 := congr_fun h0 b₀
    have hval : w b₀ = 1 := by
      simp only [w, Pi.sub_apply, blockPointIndicator_apply, b₀]
      have h0in : (0 : Fin 5) ∈ ({0, 2, 3} : Finset (Fin 5)) := by decide
      have h1out : (1 : Fin 5) ∉ ({0, 2, 3} : Finset (Fin 5)) := by decide
      simp [h0in, h1out]
    linarith
  have hinter_pair : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = 1 ∨ #(b₁.1 ∩ b₂.1) = 2 := by
    intro b₁ b₂ hne
    have hmem : #(b₁.1 ∩ b₂.1) ∈ intersectionSizes B :=
      mem_intersectionSizes_of_witness b₁.2 b₂.2 (fun h ↦ hne (Subtype.ext h)) rfl
    rw [hinter] at hmem
    simpa using hmem
  have heig : (blockGraph B 2).adjMatrix ℝ *ᵥ w =
      (((6 : ℝ) - 3 - 3 + 1) / (2 - 1)) • w := by
    simpa using blockGraph_adjMatrix_on_blockV1 hB (by omega : 0 < 6) hr (by omega : 1 < 2)
      hinter_pair hwV1
  have hne_printed : (blockGraph B 2).adjMatrix ℝ *ᵥ w ≠
      (((6 : ℝ) - 3 - 3 - 1) / (2 - 1)) • w := by
    rw [heig]
    intro heq
    have hsub : ((((6 : ℝ) - 3 - 3 + 1) / (2 - 1)) -
        (((6 : ℝ) - 3 - 3 - 1) / (2 - 1))) • w = 0 := by
      rw [sub_smul, heq, sub_self]
    have hcoeff : (((6 : ℝ) - 3 - 3 + 1) / (2 - 1)) - (((6 : ℝ) - 3 - 3 - 1) / (2 - 1)) = 2 := by
      norm_num
    rw [hcoeff] at hsub
    exact hwne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  exact ⟨hQS, hinter, hr, hwV1, hwne, heig, hne_printed⟩

end ErrataCounterexamples

end Papers.arxiv_2101_01946
