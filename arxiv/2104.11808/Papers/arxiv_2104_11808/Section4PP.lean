module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.AppendixA

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 1): Central Relations and Subdirect Irredundant Subpowers

Formalizes the purely relational primitive-positive definability results of Section 4 and
Appendix B of *Unifying the Three Algebraic Approaches to the CSP via Minimal Taylor Algebras*.

## Main results

* `Papers.arxiv_2104_11808.prop_linked_implies_central_multisorted` and
  `prop_linked_implies_central_single` (Proposition B.3): a linked proper subdirect relation is
  either left central or defines a proper subdirect symmetric central relation.
* `Papers.arxiv_2104_11808.prop_center` (Proposition 4.2): a linked proper subdirect binary
  relation pp-defines a proper subdirect central relation that is symmetric or transitive.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u v w

/-! ### Helper Lemmas on Linkedness and Common-Neighbor Relations -/

private theorem nonempty_of_proper_prod {A : Type v} {C : Type w} {R : Set (A × C)}
    (hprop : IsProper R) : Nonempty A ∧ Nonempty C := by
  have hne : ∃ p : A × C, p ∉ R := by
    by_contra hall
    push Not at hall
    exact hprop (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨⟨a, c⟩, _⟩ := hne
  exact ⟨⟨a⟩, ⟨c⟩⟩

private theorem exists_common_neighbor_central {A : Type v} {C : Type w} [Finite C] [Nonempty C]
    {R : Set (A × C)} (hfull : relComp (relInv R) R = Set.univ)
    (hnolc : ¬ IsLeftCentral R) :
    ∃ E : Finset C,
      let T : Set (C × C) :=
        {p | ∃ a : A, (a, p.1) ∈ R ∧ (a, p.2) ∈ R ∧ ∀ c ∈ E, (a, c) ∈ R}
      IsProper T ∧ IsSubdirect₂ T ∧ (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ IsCentral T := by
  classical
  have : Fintype C := Fintype.ofFinite C
  let S (D : Finset C) : Set (C × C) :=
    {p | ∃ a : A, (a, p.1) ∈ R ∧ (a, p.2) ∈ R ∧ ∀ c ∈ D, (a, c) ∈ R}
  have hS0 : S ∅ = Set.univ := by
    ext ⟨x, y⟩
    simp only [S, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      and_true, Set.mem_univ, iff_true]
    have hxy : (x, y) ∈ relComp (relInv R) R := by rw [hfull]; exact Set.mem_univ _
    exact hxy
  have hSall : S Finset.univ ≠ Set.univ := by
    intro hall
    obtain ⟨c₀⟩ := ‹Nonempty C›
    have hc : (c₀, c₀) ∈ S Finset.univ := by rw [hall]; exact Set.mem_univ _
    obtain ⟨a, _, _, ha⟩ := hc
    exact hnolc ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  have hmax : ∃ D : Finset C, S D = Set.univ ∧ ∀ e : C, e ∉ D → S (insert e D) ≠ Set.univ := by
    suffices ∀ k : ℕ, ∀ D : Finset C, S D = Set.univ → Fintype.card C - D.card ≤ k →
        ∃ D' : Finset C, S D' = Set.univ ∧ ∀ e : C, e ∉ D' → S (insert e D') ≠ Set.univ by
      exact this (Fintype.card C) ∅ hS0 (by simp)
    intro k
    induction k with
    | zero =>
      intro D hD hle
      refine ⟨D, hD, fun e he => ?_⟩
      have hcard : D.card = Fintype.card C := by
        have := Finset.card_le_univ D; omega
      have hDall : D = Finset.univ := Finset.eq_univ_of_card D hcard
      exact (he (hDall ▸ Finset.mem_univ e)).elim
    | succ k ih =>
      intro D hD hle
      by_cases hstep : ∀ e : C, e ∉ D → S (insert e D) ≠ Set.univ
      · exact ⟨D, hD, hstep⟩
      · push Not at hstep
        obtain ⟨e, he, hSe⟩ := hstep
        have hcard : (insert e D).card = D.card + 1 := Finset.card_insert_of_notMem he
        have hle_univ : (insert e D).card ≤ Fintype.card C := Finset.card_le_univ _
        exact ih (insert e D) hSe (by omega)
  obtain ⟨D, hDfull, hDmax⟩ := hmax
  have hDne : D ≠ Finset.univ := fun heq => hSall (heq ▸ hDfull)
  obtain ⟨e, heD⟩ : ∃ e : C, e ∉ D := by
    by_contra hall
    push Not at hall
    exact hDne (Finset.eq_univ_iff_forall.mpr hall)
  have helc : ∀ y : C, (e, y) ∈ S (insert e D) := by
    intro y
    have h : (e, y) ∈ S D := by rw [hDfull]; exact Set.mem_univ _
    obtain ⟨a, hae, hay, haD⟩ := h
    refine ⟨a, hae, hay, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcD
    · exact hae
    · exact haD c hcD
  refine ⟨insert e D, hDmax e heD, ?_, ?_, ?_⟩
  · exact ⟨fun x => ⟨e, by obtain ⟨a, hae, hax, haE⟩ := helc x; exact ⟨a, hax, hae, haE⟩⟩,
      fun y => ⟨e, helc y⟩⟩
  · intro x y ⟨a, h1, h2, h3⟩
    exact ⟨a, h2, h1, h3⟩
  · exact ⟨⟨e, helc⟩, ⟨e, fun x => by
      obtain ⟨a, hae, hax, haE⟩ := helc x; exact ⟨a, hax, hae, haE⟩⟩⟩

private theorem linked_rev_full {A : Type v} {C : Type w} {R : Set (A × C)}
    (hsub : IsSubdirect₂ R) (hlink : IsLinked R) :
    ∃ k : ℕ, relIterComp (relComp (relInv R) R) k = Set.univ := by
  obtain ⟨k, hk⟩ := hlink
  have hfst : Prod.fst '' R = Set.univ := by
    ext a
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
      iff_true]
    exact hsub.1 a
  rw [hfst, Set.univ_prod_univ] at hk
  have hshift : ∀ m : ℕ, ∀ c₁ c₂ : C,
      (∃ a₁ a₂ : A, (a₁, c₁) ∈ R ∧ (a₁, a₂) ∈ relIterComp (relSub R R) m ∧ (a₂, c₂) ∈ R) →
      (c₁, c₂) ∈ relIterComp (relComp (relInv R) R) (m + 1) := by
    intro m
    induction m with
    | zero =>
      rintro c₁ c₂ ⟨a₁, a₂, h1, ⟨c, hc1, hc2⟩, h2⟩
      exact ⟨c, ⟨a₁, h1, hc1⟩, ⟨a₂, hc2, h2⟩⟩
    | succ m ih =>
      rintro c₁ c₂ ⟨a₁, a₂, h1, ⟨a₃, hm, ⟨c, hc1, hc2⟩⟩, h2⟩
      exact ⟨c, ih c₁ c ⟨a₁, a₃, h1, hm, hc1⟩, ⟨a₂, hc2, h2⟩⟩
  refine ⟨k + 1, ?_⟩
  ext ⟨c₁, c₂⟩
  simp only [Set.mem_univ, iff_true]
  obtain ⟨a₁, ha₁⟩ := hsub.2 c₁
  obtain ⟨a₂, ha₂⟩ := hsub.2 c₂
  exact hshift k c₁ c₂ ⟨a₁, a₂, ha₁, hk ▸ Set.mem_univ (a₁, a₂), ha₂⟩

private theorem relIterComp_refl_symm {C : Type w} {Q : Set (C × C)}
    (hQrefl : ∀ c : C, (c, c) ∈ Q) (hQsym : ∀ x y, (x, y) ∈ Q → (y, x) ∈ Q) :
    (∀ k c, (c, c) ∈ relIterComp Q k) ∧
    (∀ k x y, (x, y) ∈ relIterComp Q k → (y, x) ∈ relIterComp Q k) ∧
    (∀ k₁ k₂, relComp (relIterComp Q k₁) (relIterComp Q k₂) = relIterComp Q (k₁ + k₂ + 1)) ∧
    (∀ {k₁ k₂}, k₁ ≤ k₂ → relIterComp Q k₁ ⊆ relIterComp Q k₂) := by
  have hrefl : ∀ k c, (c, c) ∈ relIterComp Q k := by
    intro k
    induction k with
    | zero => exact hQrefl
    | succ k ih => intro c; exact ⟨c, ih c, hQrefl c⟩
  have hadd : ∀ k₁ k₂,
      relComp (relIterComp Q k₁) (relIterComp Q k₂) = relIterComp Q (k₁ + k₂ + 1) := by
    intro k₁ k₂
    induction k₂ with
    | zero => rfl
    | succ k₂ ih =>
      ext ⟨x, z⟩
      constructor
      · rintro ⟨y, h1, ⟨w, h2, h3⟩⟩
        have hxw : (x, w) ∈ relIterComp Q (k₁ + k₂ + 1) := by rw [← ih]; exact ⟨y, h1, h2⟩
        exact ⟨w, hxw, h3⟩
      · rintro ⟨w, h1, h2⟩
        have h1' : (x, w) ∈ relIterComp Q (k₁ + k₂ + 1) := by
          rwa [Nat.add_assoc]
        rw [← ih] at h1'
        obtain ⟨y, hy1, hy2⟩ := h1'
        exact ⟨y, hy1, ⟨w, hy2, h2⟩⟩
  have hsym : ∀ k x y, (x, y) ∈ relIterComp Q k → (y, x) ∈ relIterComp Q k := by
    intro k
    induction k with
    | zero => exact hQsym
    | succ k ih =>
      intro x y ⟨z, h1, h2⟩
      have hmem : (y, x) ∈ relComp (relIterComp Q 0) (relIterComp Q k) :=
        ⟨z, hQsym _ _ h2, ih _ _ h1⟩
      rw [hadd 0 k, show 0 + k + 1 = k + 1 by omega] at hmem
      exact hmem
  have hmono : ∀ {k₁ k₂}, k₁ ≤ k₂ → relIterComp Q k₁ ⊆ relIterComp Q k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact fun _ h => h
    | step _ ih => intro p hp; exact ⟨p.2, ih hp, hQrefl p.2⟩
  exact ⟨hrefl, hsym, hadd, hmono⟩

private theorem ppDef_common_neighbor {A : Type v} {ℱ : RelFamily A} {R : Set (A × A)}
    (hR : PPDef ℱ 2 (binToRel2 R)) (E : Finset A) :
    PPDef ℱ 2 (binToRel2
      {p : A × A | ∃ a : A, (a, p.1) ∈ R ∧ (a, p.2) ∈ R ∧ ∀ c ∈ E, (a, c) ∈ R}) := by
  let S3_1 : Set (Fin 3 → A) := {x | x ∘ (![2, 0] : Fin 2 → Fin 3) ∈ binToRel2 R}
  let S3_2 : Set (Fin 3 → A) := {x | x ∘ (![2, 1] : Fin 2 → Fin 3) ∈ binToRel2 R}
  let S3_E : Set (Fin 3 → A) :=
    ⋂ c ∈ E, relProj (![0, 1, 2] : Fin 3 → Fin 4)
      ({y : Fin 4 → A | y ∘ (![2, 3] : Fin 2 → Fin 4) ∈ binToRel2 R} ∩
       {y : Fin 4 → A | y 3 = c})
  have hS3 : PPDef ℱ 3 (S3_1 ∩ (S3_2 ∩ S3_E)) :=
    PPDef.inter (PPDef.subst ![2, 0] hR)
      (PPDef.inter (PPDef.subst ![2, 1] hR)
        (ppDef_finset_iInter E fun c _ =>
          PPDef.project ![0, 1, 2] (PPDef.inter (PPDef.subst ![2, 3] hR) (PPDef.const 3 c))))
  have heq : binToRel2
      {p : A × A | ∃ a : A, (a, p.1) ∈ R ∧ (a, p.2) ∈ R ∧ ∀ c ∈ E, (a, c) ∈ R} =
      relProj (![0, 1] : Fin 2 → Fin 3) (S3_1 ∩ (S3_2 ∩ S3_E)) := by
    ext x
    simp only [mem_binToRel2_iff, mem_relProj_iff, S3_1, S3_2, S3_E, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨a, h1, h2, hE⟩
      refine ⟨![x 0, x 1, a], ⟨h1, h2, fun c hc => ?_⟩, ?_⟩
      · refine ⟨![x 0, x 1, a, c], ⟨hE c hc, rfl⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · ext i; fin_cases i <;> rfl
    · rintro ⟨y, ⟨h1, h2, hE⟩, hy⟩
      have hy0 : y 0 = x 0 := congrFun hy 0
      have hy1 : y 1 = x 1 := congrFun hy 1
      refine ⟨y 2, ?_, ?_, fun c hc => ?_⟩
      · rw [← hy0]; exact h1
      · rw [← hy1]; exact h2
      · obtain ⟨z, ⟨hzR, hz3⟩, hzy⟩ := hE c hc
        have hz2 : z 2 = y 2 := congrFun hzy 2
        rw [← hz2, ← hz3]; exact hzR
  rw [heq]
  exact PPDef.project ![0, 1] hS3

/-! ### Proposition B.3: Linked Proper Relations Yield Central Relations -/

/-- Proposition B.3 (single-sorted `PPDef` version): if `R ⊆_sd A × A` is proper and linked, then
either `R` is left central or `R` pp-defines a proper subdirect symmetric central relation `T` on
`A`. -/
theorem prop_linked_implies_central_single {A : Type v} [Finite A] {R : Set (A × A)}
    (hsub : IsSubdirect₂ R) (hprop : IsProper R) (hlink : IsLinked R) :
    IsLeftCentral R ∨
      ∃ T : Set (A × A),
        PPDef {⟨2, binToRel2 R⟩} 2 (binToRel2 T) ∧
        IsProper T ∧ IsSubdirect₂ T ∧ (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ IsCentral T := by
  classical
  by_cases hlc : IsLeftCentral R
  · exact Or.inl hlc
  · right
    have : Nonempty A := (nonempty_of_proper_prod hprop).2
    let Q := relComp (relInv R) R
    have hQpp : PPDef {⟨2, binToRel2 R⟩} 2 (binToRel2 Q) :=
      ppDef_relComp (ppDef_relInv (PPDef.basic (Set.mem_singleton _)))
        (PPDef.basic (Set.mem_singleton _))
    by_cases hQfull : Q = Set.univ
    · obtain ⟨E, hTprop, hTsub, hTsym, hTcent⟩ :=
        exists_common_neighbor_central hQfull hlc
      exact ⟨_, ppDef_common_neighbor (PPDef.basic (Set.mem_singleton _)) E,
        hTprop, hTsub, hTsym, hTcent⟩
    · have hQrefl : ∀ c : A, (c, c) ∈ Q := fun c => by
        obtain ⟨a, ha⟩ := hsub.2 c; exact ⟨a, ha, ha⟩
      have hQsym : ∀ x y, (x, y) ∈ Q → (y, x) ∈ Q := fun x y ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩
      have hfull_ex := linked_rev_full hsub hlink
      let k := Nat.find hfull_ex
      have hk : relIterComp Q k = Set.univ := Nat.find_spec hfull_ex
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk
        exact hQfull hk
      let S := relIterComp Q (k - 1)
      have hSprop : IsProper S := Nat.find_min hfull_ex (by omega)
      have hSpp : PPDef {⟨2, binToRel2 R⟩} 2 (binToRel2 S) := ppDef_relIterComp hQpp (k - 1)
      obtain ⟨hrefl, hsym, hadd, hmono⟩ := relIterComp_refl_symm hQrefl hQsym
      have hSsub : IsSubdirect₂ S := ⟨fun a => ⟨a, hrefl _ a⟩, fun a => ⟨a, hrefl _ a⟩⟩
      have hSsym : ∀ x y, (x, y) ∈ S → (y, x) ∈ S := hsym (k - 1)
      by_cases hSlc : IsLeftCentral S
      · refine ⟨S, hSpp, hSprop, hSsub, hSsym, hSlc, ?_⟩
        obtain ⟨a, ha⟩ := hSlc
        exact ⟨a, fun x => hSsym a x (ha x)⟩
      · have hSsq : relComp (relInv S) S = Set.univ := by
          have hinv : relInv S = S := by ext ⟨x, y⟩; exact ⟨hSsym y x, hSsym x y⟩
          rw [hinv, hadd (k - 1) (k - 1)]
          exact Set.eq_univ_of_subset (hmono (by omega : k ≤ (k - 1) + (k - 1) + 1)) hk
        obtain ⟨E, hTprop, hTsub, hTsym, hTcent⟩ :=
          exists_common_neighbor_central hSsq hSlc
        exact ⟨_, ppDef_common_neighbor hSpp E, hTprop, hTsub, hTsym, hTcent⟩

/-- Proposition B.3 (multisorted algebra version): if `R ≤_sd 𝒜 × 𝒞` is proper and linked with `𝒞`
finite and idempotent, then either `R` is left central or there exists a proper subdirect symmetric
central subuniverse `T ≤_sd 𝒞 × 𝒞`. -/
theorem prop_linked_implies_central_multisorted {σ : AlgSignature.{u}} {A : Type v} {C : Type w}
    [Finite C] {𝒜 : FinAlg σ A} {𝒞 : FinAlg σ C} (hCid : 𝒞.IsIdempotent)
    {R : Set (A × C)} (hR : (𝒜.prod 𝒞).IsSubuniverse R)
    (hsub : IsSubdirect₂ R) (hprop : IsProper R) (hlink : IsLinked R) :
    IsLeftCentral R ∨
      ∃ T : Set (C × C),
        (𝒞.prod 𝒞).IsSubuniverse T ∧
        IsProper T ∧ IsSubdirect₂ T ∧ (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ IsCentral T := by
  classical
  by_cases hlc : IsLeftCentral R
  · exact Or.inl hlc
  · right
    have : Nonempty C := (nonempty_of_proper_prod hprop).2
    let Q := relComp (relInv R) R
    have hQsub : (𝒞.prod 𝒞).IsSubuniverse Q := isSubuniverse_relComp (isSubuniverse_relInv hR) hR
    by_cases hQfull : Q = Set.univ
    · obtain ⟨E, hTprop, hTsub, hTsym, hTcent⟩ :=
        exists_common_neighbor_central hQfull hlc
      refine ⟨_, ?_, hTprop, hTsub, hTsym, hTcent⟩
      intro s x hx
      choose a ha1 ha2 haE using hx
      refine ⟨𝒜.interp s a, hR s (fun i => (a i, (x i).1)) ha1,
        hR s (fun i => (a i, (x i).2)) ha2, fun c hc => ?_⟩
      have h := hR s (fun i => (a i, c)) (fun i => haE i c hc)
      change (𝒜.interp s a, 𝒞.interp s (fun _ => c)) ∈ R at h
      rwa [hCid s c] at h
    · have hQrefl : ∀ c : C, (c, c) ∈ Q := fun c => by
        obtain ⟨a, ha⟩ := hsub.2 c; exact ⟨a, ha, ha⟩
      have hQsym : ∀ x y, (x, y) ∈ Q → (y, x) ∈ Q := fun x y ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩
      have hfull_ex := linked_rev_full hsub hlink
      let k := Nat.find hfull_ex
      have hk : relIterComp Q k = Set.univ := Nat.find_spec hfull_ex
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk
        exact hQfull hk
      let S := relIterComp Q (k - 1)
      have hSprop : IsProper S := Nat.find_min hfull_ex (by omega)
      have hSsub_alg : (𝒞.prod 𝒞).IsSubuniverse S := isSubuniverse_relIterComp hQsub (k - 1)
      obtain ⟨hrefl, hsym, hadd, hmono⟩ := relIterComp_refl_symm hQrefl hQsym
      have hSsub : IsSubdirect₂ S := ⟨fun a => ⟨a, hrefl _ a⟩, fun a => ⟨a, hrefl _ a⟩⟩
      have hSsym : ∀ x y, (x, y) ∈ S → (y, x) ∈ S := hsym (k - 1)
      by_cases hSlc : IsLeftCentral S
      · refine ⟨S, hSsub_alg, hSprop, hSsub, hSsym, hSlc, ?_⟩
        obtain ⟨a, ha⟩ := hSlc
        exact ⟨a, fun x => hSsym a x (ha x)⟩
      · have hSsq : relComp (relInv S) S = Set.univ := by
          have hinv : relInv S = S := by ext ⟨x, y⟩; exact ⟨hSsym y x, hSsym x y⟩
          rw [hinv, hadd (k - 1) (k - 1)]
          exact Set.eq_univ_of_subset (hmono (by omega : k ≤ (k - 1) + (k - 1) + 1)) hk
        obtain ⟨E, hTprop, hTsub, hTsym, hTcent⟩ :=
          exists_common_neighbor_central hSsq hSlc
        refine ⟨_, ?_, hTprop, hTsub, hTsym, hTcent⟩
        intro s x hx
        choose a ha1 ha2 haE using hx
        refine ⟨𝒞.interp s a, hSsub_alg s (fun i => (a i, (x i).1)) ha1,
          hSsub_alg s (fun i => (a i, (x i).2)) ha2, fun c hc => ?_⟩
        have h := hSsub_alg s (fun i => (a i, c)) (fun i => haE i c hc)
        change (𝒞.interp s a, 𝒞.interp s (fun _ => c)) ∈ S at h
        rwa [hCid s c] at h

/-! ### Proposition 4.2: Symmetric or Transitive Proper Subdirect Central Relation -/

/-- Proposition 4.2: let `R ⊆_sd A²` be linked and proper (on finite `A`). Then `R` pp-defines a
subdirect proper central relation `T` on `A` which is symmetric or transitive. -/
theorem prop_center {A : Type v} [Finite A] {R : Set (A × A)}
    (hsub : IsSubdirect₂ R) (hprop : IsProper R) (hlink : IsLinked R) :
    ∃ T : Set (A × A),
      PPDef {⟨2, binToRel2 R⟩} 2 (binToRel2 T) ∧
      IsSubdirect₂ T ∧ IsProper T ∧ IsCentral T ∧
      ((∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∨ (∀ x y z, (x, y) ∈ T → (y, z) ∈ T → (x, z) ∈ T)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Nonempty A := (nonempty_of_proper_prod hprop).1
  let ℱ : RelFamily A := {⟨2, binToRel2 R⟩}
  -- First reduce to having at least one proper subdirect central relation pp-definable from `R`
  have hex_cent : ∃ S : Set (A × A),
      PPDef ℱ 2 (binToRel2 S) ∧ IsSubdirect₂ S ∧ IsProper S ∧ IsCentral S := by
    by_cases hlc : IsLeftCentral R
    · by_cases hrc : IsRightCentral R
      · exact ⟨R, PPDef.basic (Set.mem_singleton _), hsub, hprop, hlc, hrc⟩
      · have hinv_sub : IsSubdirect₂ (relInv R) := ⟨hsub.2, hsub.1⟩
        have hinv_prop : IsProper (relInv R) := fun hall => hprop <| by
          ext ⟨x, y⟩; exact ⟨fun _ => Set.mem_univ _, fun _ => by
            have : (y, x) ∈ relInv R := hall ▸ Set.mem_univ _; exact this⟩
        have hinv_link : IsLinked (relInv R) := by
          obtain ⟨k, hk⟩ := linked_rev_full hsub hlink
          refine ⟨k, ?_⟩
          have hfst : Prod.fst '' relInv R = Set.univ := by
            ext c
            simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
              iff_true]
            exact hsub.2 c
          rw [hfst, Set.univ_prod_univ]
          exact hk
        have hinv_nolc : ¬ IsLeftCentral (relInv R) := hrc
        rcases prop_linked_implies_central_single hinv_sub hinv_prop hinv_link with hbad |
            ⟨T, hTpp, hTprop, hTsub, _, hTcent⟩
        · exact absurd hbad hinv_nolc
        · refine ⟨T, hTpp.trans fun p hp => ?_, hTsub, hTprop, hTcent⟩
          rw [Set.mem_singleton_iff.mp hp]
          exact ppDef_relInv (PPDef.basic (Set.mem_singleton _))
    · rcases prop_linked_implies_central_single hsub hprop hlink with hbad |
          ⟨T, hTpp, hTprop, hTsub, _, hTcent⟩
      · exact absurd hbad hlc
      · exact ⟨T, hTpp, hTsub, hTprop, hTcent⟩
  -- Pick `S` maximizing `|leftCenter S|`
  let Good (S : Set (A × A)) : Prop :=
    PPDef ℱ 2 (binToRel2 S) ∧ IsSubdirect₂ S ∧ IsProper S ∧ IsCentral S
  let lcCard (S : Set (A × A)) : ℕ := (Finset.univ.filter (· ∈ leftCenter S)).card
  have hmax : ∃ S : Set (A × A), Good S ∧ ∀ S', Good S' → lcCard S' ≤ lcCard S := by
    suffices ∀ k : ℕ, ∀ S : Set (A × A), Good S → Fintype.card A - lcCard S ≤ k →
        ∃ S₀, Good S₀ ∧ ∀ S', Good S' → lcCard S' ≤ lcCard S₀ by
      obtain ⟨S, hS⟩ := hex_cent
      exact this (Fintype.card A) S hS (Nat.sub_le _ _)
    intro k
    induction k with
    | zero =>
      intro S hS hle
      refine ⟨S, hS, fun S' _ => ?_⟩
      have h1 : lcCard S' ≤ Fintype.card A := Finset.card_le_univ _
      have h2 : lcCard S ≤ Fintype.card A := Finset.card_le_univ _
      omega
    | succ k ih =>
      intro S hS hle
      by_cases hbest : ∀ S', Good S' → lcCard S' ≤ lcCard S
      · exact ⟨S, hS, hbest⟩
      · push Not at hbest
        obtain ⟨S', hS', hlt⟩ := hbest
        have h2 : lcCard S' ≤ Fintype.card A := Finset.card_le_univ _
        exact ih S' hS' (by omega)
  obtain ⟨R₀, ⟨hR₀pp, hR₀sub, hR₀prop, hR₀cent⟩, hR₀max⟩ := hmax
  -- Consider the squaring sequence `Q 0 = R₀`, `Q (i + 1) = Q i + Q i`
  let Q : ℕ → Set (A × A) := fun i => Nat.recOn i R₀ (fun _ prev => relComp prev prev)
  have hQprops : ∀ i : ℕ,
      PPDef ℱ 2 (binToRel2 (Q i)) ∧ IsSubdirect₂ (Q i) ∧
      leftCenter R₀ ⊆ leftCenter (Q i) ∧ rightCenter R₀ ⊆ rightCenter (Q i) := by
    intro i
    induction i with
    | zero => exact ⟨hR₀pp, hR₀sub, Set.Subset.rfl, Set.Subset.rfl⟩
    | succ i ih =>
      obtain ⟨hpp, hsubi, hlci, hrci⟩ := ih
      refine ⟨ppDef_relComp hpp hpp, ?_, ?_, ?_⟩
      · exact ⟨fun a => by
            obtain ⟨b, hab⟩ := hsubi.1 a; obtain ⟨c, hbc⟩ := hsubi.1 b; exact ⟨c, b, hab, hbc⟩,
          fun c => by
            obtain ⟨b, hbc⟩ := hsubi.2 c; obtain ⟨a, hab⟩ := hsubi.2 b; exact ⟨a, b, hab, hbc⟩⟩
      · intro a ha b
        exact ⟨a, hlci ha a, hlci ha b⟩
      · intro b hb a
        exact ⟨b, hrci hb a, hrci hb b⟩
  -- Consider iterated powers `E k = relIterComp R₀ k`: either some `E k = univ` (giving a proper
  -- squaring step `S` with `S + S = univ`), or all `E k` are proper (yielding a transitive
  -- idempotent power `E m + E m = E m`).
  let E : ℕ → Set (A × A) := relIterComp R₀
  have hEadd : ∀ k₁ k₂, relComp (E k₁) (E k₂) = E (k₁ + k₂ + 1) := by
    intro k₁ k₂
    induction k₂ with
    | zero => rfl
    | succ k₂ ih =>
      ext ⟨x, z⟩
      constructor
      · rintro ⟨y, h1, ⟨w, h2, h3⟩⟩
        have hxw : (x, w) ∈ E (k₁ + k₂ + 1) := by rw [← ih]; exact ⟨y, h1, h2⟩
        exact ⟨w, by change (x, w) ∈ E (k₁ + (k₂ + 1)); rwa [← Nat.add_assoc], h3⟩
      · rintro ⟨w, h1, h2⟩
        have h1' : (x, w) ∈ E (k₁ + k₂ + 1) := by
          change (x, w) ∈ E (k₁ + (k₂ + 1)) at h1
          rwa [← Nat.add_assoc] at h1
        rw [← ih] at h1'
        obtain ⟨y, hy1, hy2⟩ := h1'
        exact ⟨y, hy1, ⟨w, hy2, h2⟩⟩
  have hEprops : ∀ k : ℕ,
      PPDef ℱ 2 (binToRel2 (E k)) ∧ IsSubdirect₂ (E k) ∧
      leftCenter R₀ ⊆ leftCenter (E k) ∧ rightCenter R₀ ⊆ rightCenter (E k) := by
    intro k
    induction k with
    | zero => exact ⟨hR₀pp, hR₀sub, Set.Subset.rfl, Set.Subset.rfl⟩
    | succ k ih =>
      obtain ⟨hpp, hsubk, hlck, hrck⟩ := ih
      refine ⟨ppDef_relComp hpp hR₀pp, ?_, ?_, ?_⟩
      · exact ⟨fun a => by
            obtain ⟨b, hab⟩ := hsubk.1 a; obtain ⟨c, hbc⟩ := hR₀sub.1 b; exact ⟨c, b, hab, hbc⟩,
          fun c => by
            obtain ⟨b, hbc⟩ := hR₀sub.2 c; obtain ⟨a, hab⟩ := hsubk.2 b; exact ⟨a, b, hab, hbc⟩⟩
      · intro a ha b
        exact ⟨a, hlck ha a, ha b⟩
      · intro b hb a
        exact ⟨b, hrck hb a, hb b⟩
  by_cases hEuniv : ∃ k : ℕ, E k = Set.univ
  · -- Some `E k = univ`, hence some doubling `Q N = univ`
    obtain ⟨k₀, hk₀⟩ := hEuniv
    have hEuniv_ge : ∀ m : ℕ, k₀ ≤ m → E m = Set.univ := by
      intro m hm
      induction hm with
      | refl => exact hk₀
      | step _ ih =>
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        obtain ⟨b, hby⟩ := hR₀sub.2 y
        have hxb : (x, b) ∈ E _ := ih ▸ Set.mem_univ (x, b)
        exact ⟨b, hxb, hby⟩
    have hQeqE : ∀ i : ℕ, Q i = E (2 ^ i - 1) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        change relComp (Q i) (Q i) = E (2 ^ (i + 1) - 1)
        rw [ih, hEadd]
        congr 1
        have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        omega
    have hQuniv : ∃ i : ℕ, Q i = Set.univ := by
      refine ⟨k₀ + 1, ?_⟩
      rw [hQeqE (k₀ + 1)]
      apply hEuniv_ge
      have hlt : k₀ + 1 < 2 ^ (k₀ + 1) := Nat.lt_two_pow_self
      omega
    let N := @Nat.find (fun i => Q i = Set.univ) (Classical.decPred _) hQuniv
    have hN : Q N = Set.univ :=
      @Nat.find_spec (fun i => Q i = Set.univ) (Classical.decPred _) hQuniv
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hN
      exact hR₀prop hN
    let S := Q (N - 1)
    have hSprop : IsProper S :=
      @Nat.find_min (fun i => Q i = Set.univ) (Classical.decPred _) hQuniv (N - 1) (by omega)
    obtain ⟨hSpp, hSsub, hSlc_sub, hSrc_sub⟩ := hQprops (N - 1)
    have hScent : IsCentral S :=
      ⟨hR₀cent.1.mono hSlc_sub, hR₀cent.2.mono hSrc_sub⟩
    have hSsq : relComp S S = Set.univ := by
      have h1 : Q N = relComp S S := by
        have hNeq : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hNeq]
      rw [← h1, hN]
    let B := rightCenter S
    by_cases hBS : setImage B S = Set.univ
    · -- Case 1: `B + S = A`
      let S' : Set (A × A) := S ∩ relInv S
      have hS'pp : PPDef ℱ 2 (binToRel2 S') := by
        have heq : binToRel2 S' = binToRel2 S ∩ binToRel2 (relInv S) := rfl
        rw [heq]
        exact PPDef.inter hSpp (ppDef_relInv hSpp)
      have hS'prop : IsProper S' := fun hall => hSprop <|
        Set.eq_univ_of_subset Set.inter_subset_left hall
      have hS'sym : ∀ x y, (x, y) ∈ S' → (y, x) ∈ S' := fun _ _ ⟨h1, h2⟩ => ⟨h2, h1⟩
      have hS'sub : IsSubdirect₂ S' := by
        have h1 : ∀ a : A, ∃ b : A, (a, b) ∈ S' := fun a => by
          have haa : (a, a) ∈ relComp S S := hSsq ▸ Set.mem_univ _
          obtain ⟨b, hab, hba⟩ := haa
          exact ⟨b, hab, hba⟩
        exact ⟨h1, fun a => by obtain ⟨b, hab⟩ := h1 a; exact ⟨b, hS'sym a b hab⟩⟩
      have hS'link : IsLinked S' := by
        refine ⟨1, ?_⟩
        have hfst : Prod.fst '' S' = Set.univ := by
          ext a
          simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
            iff_true]
          exact hS'sub.1 a
        rw [hfst, Set.univ_prod_univ]
        ext ⟨a, a'⟩
        simp only [Set.mem_univ, iff_true]
        have haB : a ∈ setImage B S := hBS ▸ Set.mem_univ a
        have ha'B : a' ∈ setImage B S := hBS ▸ Set.mem_univ a'
        obtain ⟨b, hbB, hba⟩ := haB
        obtain ⟨b', hb'B, hb'a'⟩ := ha'B
        have hab' : (a, b) ∈ S' := ⟨hbB a, hba⟩
        have hbb' : (b', b) ∈ S' := ⟨hbB b', hb'B b⟩
        have hb'b' : (b', b') ∈ S' := ⟨hb'B b', hb'B b'⟩
        have ha'b' : (a', b') ∈ S' := ⟨hb'B a', hb'a'⟩
        exact ⟨b', ⟨b, hab', hbb'⟩, ⟨b', hb'b', ha'b'⟩⟩
      by_cases hS'lc : IsLeftCentral S'
      · refine ⟨S', hS'pp, hS'sub, hS'prop, ⟨hS'lc, ?_⟩, Or.inl hS'sym⟩
        obtain ⟨a, ha⟩ := hS'lc
        exact ⟨a, fun x => hS'sym a x (ha x)⟩
      · rcases prop_linked_implies_central_single hS'sub hS'prop hS'link with hbad |
            ⟨T, hTpp, hTprop, hTsub, hTsym, hTcent⟩
        · exact absurd hbad hS'lc
        · refine ⟨T, hTpp.trans fun p hp => ?_, hTsub, hTprop, hTcent, Or.inl hTsym⟩
          rw [Set.mem_singleton_iff.mp hp]
          exact hS'pp
    · -- Case 2: `B + S ≠ A` — derive contradiction with maximality of `lcCard R₀`
      exfalso
      let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
      let T (j : ℕ) : Set (A × A) :=
        {p | ∃ z : A, (p.1, z) ∈ S ∧ (z, p.2) ∈ S ∧
          ∀ i : Fin (Fintype.card A), i.1 < j → (eA i, z) ∈ S}
      have hT0 : T 0 = Set.univ := by
        ext ⟨x, y⟩
        simp only [T, Set.mem_ofPred_eq, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
          and_true, Set.mem_univ, iff_true]
        have hmem : (x, y) ∈ relComp S S := hSsq ▸ Set.mem_univ (x, y)
        exact hmem
      have hTfull : T (Fintype.card A) ≠ Set.univ := by
        intro hall
        have hc_ex : ∃ c : A, c ∉ setImage B S := by
          by_contra hallc
          push Not at hallc
          exact hBS (Set.eq_univ_iff_forall.mpr hallc)
        obtain ⟨c, hc⟩ := hc_ex
        obtain ⟨x₀⟩ := ‹Nonempty A›
        have hmem : (x₀, c) ∈ T (Fintype.card A) := hall ▸ Set.mem_univ _
        obtain ⟨z, _, hzc, hzall⟩ := hmem
        have hzB : z ∈ B := fun a => by
          have := hzall (eA.symm a) (eA.symm a).2
          simpa using this
        exact hc ⟨z, hzB, hzc⟩
      have hex_j : ∃ j : ℕ, T j ≠ Set.univ := ⟨Fintype.card A, hTfull⟩
      let j := Nat.find hex_j
      have hjprop : T j ≠ Set.univ := Nat.find_spec hex_j
      have hjpos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0] at hjprop
        exact hjprop hT0
      have hjle : j ≤ Fintype.card A := Nat.find_min' hex_j hTfull
      have hjprev : T (j - 1) = Set.univ := by
        by_contra hne
        exact Nat.find_min hex_j (by omega) hne
      let idx : Fin (Fintype.card A) := ⟨j - 1, by omega⟩
      let aj : A := eA idx
      -- `T j` is pp-definable from `ℱ`
      have hTjpp : PPDef ℱ 2 (binToRel2 (T j)) := by
        let D : Finset (Fin (Fintype.card A)) := Finset.univ.filter (fun i => i.1 < j)
        let S3_1 : Set (Fin 3 → A) := {x | x ∘ (![0, 2] : Fin 2 → Fin 3) ∈ binToRel2 S}
        let S3_2 : Set (Fin 3 → A) := {x | x ∘ (![2, 1] : Fin 2 → Fin 3) ∈ binToRel2 S}
        let S3_D : Set (Fin 3 → A) :=
          ⋂ i ∈ D, relProj (![0, 1, 2] : Fin 3 → Fin 4)
            ({y : Fin 4 → A | y ∘ (![3, 2] : Fin 2 → Fin 4) ∈ binToRel2 S} ∩
             {y : Fin 4 → A | y 3 = eA i})
        have hS3 : PPDef ℱ 3 (S3_1 ∩ (S3_2 ∩ S3_D)) :=
          PPDef.inter (PPDef.subst ![0, 2] hSpp)
            (PPDef.inter (PPDef.subst ![2, 1] hSpp)
              (ppDef_finset_iInter D fun i _ =>
                PPDef.project ![0, 1, 2]
                  (PPDef.inter (PPDef.subst ![3, 2] hSpp) (PPDef.const 3 (eA i)))))
        have heq : binToRel2 (T j) =
            relProj (![0, 1] : Fin 2 → Fin 3) (S3_1 ∩ (S3_2 ∩ S3_D)) := by
          ext x
          simp only [mem_binToRel2_iff, T, mem_relProj_iff, S3_1, S3_2, S3_D, D, Set.mem_ofPred_eq,
            Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, h1, h2, hD⟩
            refine ⟨![x 0, x 1, z], ⟨h1, h2, fun i hi => ?_⟩, ?_⟩
            · refine ⟨![x 0, x 1, z, eA i], ⟨hD i hi, rfl⟩, ?_⟩
              ext r; fin_cases r <;> rfl
            · ext r; fin_cases r <;> rfl
          · rintro ⟨y, ⟨h1, h2, hD⟩, hy⟩
            have hy0 : y 0 = x 0 := congrFun hy 0
            have hy1 : y 1 = x 1 := congrFun hy 1
            refine ⟨y 2, ?_, ?_, fun i hi => ?_⟩
            · rw [← hy0]; exact h1
            · rw [← hy1]; exact h2
            · obtain ⟨w, ⟨hwS, hw3⟩, hwy⟩ := hD i hi
              have hw2 : w 2 = y 2 := congrFun hwy 2
              rw [← hw2, ← hw3]; exact hwS
        rw [heq]
        exact PPDef.project ![0, 1] hS3
      -- `aj ∈ leftCenter (T j)`
      have haj_lc : aj ∈ leftCenter (T j) := by
        intro y
        have hprev : (aj, y) ∈ T (j - 1) := hjprev ▸ Set.mem_univ _
        obtain ⟨z, haz, hzy, hall⟩ := hprev
        refine ⟨z, haz, hzy, fun i hi => ?_⟩
        by_cases hlt : i.1 < j - 1
        · exact hall i hlt
        · have hieq : i = idx := Fin.ext (by dsimp [idx]; omega)
          rw [hieq]; exact haz
      -- `leftCenter S ⊆ leftCenter (T j)`
      have hlc_sub : leftCenter S ⊆ leftCenter (T j) := by
        intro a ha y
        obtain ⟨z, _, hzy, hall⟩ := haj_lc y
        exact ⟨z, ha z, hzy, hall⟩
      -- `rightCenter S ⊆ rightCenter (T j)`
      have hrc_sub : rightCenter S ⊆ rightCenter (T j) := by
        intro b hb x
        exact ⟨b, hb x, hb b, fun i _ => hb (eA i)⟩
      -- `aj ∉ leftCenter S`
      have haj_not_lc : aj ∉ leftCenter S := by
        intro haj
        apply hjprop
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        have hprev : (x, y) ∈ T (j - 1) := hjprev ▸ Set.mem_univ _
        obtain ⟨z, hxz, hzy, hall⟩ := hprev
        refine ⟨z, hxz, hzy, fun i hi => ?_⟩
        by_cases hlt : i.1 < j - 1
        · exact hall i hlt
        · have hieq : i = idx := Fin.ext (by dsimp [idx]; omega)
          rw [hieq]; exact haj z
      -- `T j` is subdirect and central, hence `Good (T j)`
      have hTjgood : Good (T j) := by
        refine ⟨hTjpp, ⟨?_, ?_⟩, hjprop, ⟨⟨aj, haj_lc⟩, hScent.2.mono hrc_sub⟩⟩
        · intro x
          obtain ⟨b, hb⟩ := hScent.2
          exact ⟨b, hrc_sub hb x⟩
        · intro y
          exact ⟨aj, haj_lc y⟩
      -- Contradiction with maximality of `lcCard R₀`
      have hle_max := hR₀max (T j) hTjgood
      have hsub_fin : Finset.univ.filter (· ∈ leftCenter R₀) ⊂
          Finset.univ.filter (· ∈ leftCenter (T j)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨aj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj_lc⟩, ?_⟩
          intro hmem
          exact haj_not_lc (hSlc_sub (Finset.mem_filter.mp hmem).2)
        · intro x hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlc_sub (hSlc_sub (Finset.mem_filter.mp hx).2)⟩
      have hlt_card : lcCard R₀ < lcCard (T j) := Finset.card_lt_card hsub_fin
      omega
  · -- No `E k = univ`: find an idempotent `E m` (`E m + E m = E m`), hence transitive!
    push Not at hEuniv
    have hcard_lt : Fintype.card (Set (A × A)) <
        Fintype.card (Fin (Fintype.card (Set (A × A)) + 1)) := by
      rw [Fintype.card_fin]; omega
    have hex_eq : ∃ i j : ℕ, i < j ∧ E i = E j := by
      obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun idx : Fin (Fintype.card (Set (A × A)) + 1) => E idx.1) hcard_lt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, hEq⟩
      · exact ⟨j.1, i.1, hgt, hEq.symm⟩
    obtain ⟨i, j, hij, hEij⟩ := hex_eq
    let d := j - i
    have hdpos : 0 < d := by omega
    have hEshift : ∀ n : ℕ, E (i + n) = E (i + n + d) := by
      intro n
      induction n with
      | zero => simpa [d, Nat.add_sub_cancel' (Nat.le_of_lt hij)] using hEij
      | succ n ih =>
        calc E (i + (n + 1)) = E ((i + n) + 0 + 1) := by congr 1
          _ = relComp (E (i + n)) (E 0) := (hEadd (i + n) 0).symm
          _ = relComp (E (i + n + d)) (E 0) := by rw [ih]
          _ = E ((i + n + d) + 0 + 1) := hEadd (i + n + d) 0
          _ = E (i + (n + 1) + d) := by congr 1; omega
    have hEmul : ∀ q : ℕ, ∀ n : ℕ, E (i + n) = E (i + n + q * d) := by
      intro q
      induction q with
      | zero => intro n; simp
      | succ q ih =>
        intro n
        calc E (i + n) = E (i + n + q * d) := ih n
          _ = E (i + (n + q * d)) := by congr 1; omega
          _ = E (i + (n + q * d) + d) := hEshift (n + q * d)
          _ = E (i + n + (q + 1) * d) := by congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    let m := (i + 1) * d - 1
    have hge_i : i ≤ m := by
      have h1 : i + 1 ≤ (i + 1) * d := Nat.le_mul_of_pos_right (i + 1) hdpos
      omega
    have htrans_eq : relComp (E m) (E m) = E m := by
      rw [hEadd]
      have h1 : m = i + (m - i) := by omega
      have h2 : m + m + 1 = i + (m - i) + (i + 1) * d := by
        have h1' : 1 ≤ (i + 1) * d := Nat.mul_pos (Nat.succ_pos i) hdpos
        omega
      rw [h2, ← hEmul (i + 1) (m - i), ← h1]
    obtain ⟨hEpp, hEsub, hElc, hErc⟩ := hEprops m
    refine ⟨E m, hEpp, hEsub, hEuniv m, ⟨hR₀cent.1.mono hElc, hR₀cent.2.mono hErc⟩, Or.inr ?_⟩
    intro x y z hxy hyz
    have hmem : (x, z) ∈ relComp (E m) (E m) := ⟨y, hxy, hyz⟩
    rwa [htrans_eq] at hmem

end Papers.arxiv_2104_11808
