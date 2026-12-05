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

public import Papers.arxiv_2104_11808.Section4Subdirect

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 3): Majority/Semilattice Edges and the Four Types Theorem

Formalizes the polynomial-completeness criterion, Theorem 4.10 (`thm:maj`), Theorem 4.11
(`thm:semilat`), and Corollary 4.12 (`cor:4types`, The Four Types Theorem) of *Unifying the Three
Algebraic Approaches to the CSP via Minimal Taylor Algebras*.

## Main results

* `Papers.arxiv_2104_11808.isPolynomiallyComplete_of_no_proper_irredundant_subdirect`:
  algebras with no proper irredundant subdirect subpowers are polynomially complete.
* `Papers.arxiv_2104_11808.thm_maj` (Theorem 4.10): produces a ternary operation acting as
  majority on all pairs `(a, b) ∉ μ_𝒜`.
* `Papers.arxiv_2104_11808.thm_semilat` (Theorem 4.11): produces a `μ_𝒜`-class `B` such that
  every `(a, b)` with `a ∉ B, b ∈ B` is a semilattice edge witnessed by the identity congruence.
* `Papers.arxiv_2104_11808.cor_4types` (Corollary 4.12): The Four Types Theorem.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u v

/-! ### Polynomial Completeness and Simplicity -/

/-- If `𝒜` has no proper irredundant subdirect subpowers of positive arity, then `𝒜` is
polynomially complete (Section 4.2). -/
theorem isPolynomiallyComplete_of_no_proper_irredundant_subdirect
    {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hno : ∀ (m : ℕ) (R : Set (Fin m → A)), 0 < m → 𝒜.IsSubpower R →
      IsSubdirect R → IsIrredundant R → ¬ IsProper R) :
    𝒜.IsPolynomiallyComplete := by
  classical
  have : Fintype A := Fintype.ofFinite A
  intro n hn f
  by_cases hsubA : Subsingleton A
  · refine ⟨0, fun x => x ⟨0, hn⟩, Fin.elim0, 𝒜.clone.proj ⟨0, hn⟩, fun x => ?_⟩
    exact Subsingleton.elim _ _
  · have hntA : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsubA
    have : Nonempty A := inferInstance
    let K := Fintype.card (Fin n → A)
    have hKpos : 0 < K := Fintype.card_pos
    let eF : Fin K ≃ (Fin n → A) := (Fintype.equivFin (Fin n → A)).symm
    let M := Fintype.card A
    let c : Fin M → A := (Fintype.equivFin A).symm
    let P : Set (Fin K → A) :=
      {g | ∃ t ∈ 𝒜.clone.ops (n + M), ∀ k : Fin K, g k = t (Fin.append (eF k) c)}
    have hPsub : 𝒜.IsSubpower P := by
      intro op xs hxs
      have hxs' : ∀ i, ∃ t ∈ 𝒜.clone.ops (n + M),
          ∀ k : Fin K, xs i k = t (Fin.append (eF k) c) := hxs
      choose ts hts hts_eq using hxs'
      refine ⟨fun z => 𝒜.interp op (fun i => ts i z),
        𝒜.clone.comp (σ.arity_pos op) (by omega) (𝒜.interp_mem_clone op) hts, fun k => ?_⟩
      change 𝒜.interp op (fun i => xs i k) = 𝒜.interp op (fun i => ts i (Fin.append (eF k) c))
      congr 1; funext i; exact hts_eq i k
    have hconst : ∀ a : A, (fun _ : Fin K => a) ∈ P := by
      intro a
      let j : Fin M := Fintype.equivFin A a
      refine ⟨fun z => z (Fin.natAdd n j), 𝒜.clone.proj (Fin.natAdd n j), fun k => ?_⟩
      dsimp only
      rw [Fin.append_right]
      exact (Equiv.symm_apply_apply (Fintype.equivFin A) a).symm
    have hPsubd : IsSubdirect P := fun k a => ⟨fun _ => a, hconst a, rfl⟩
    have hPirr : IsIrredundant P := by
      rintro ⟨k₁, k₂, hne, e, he⟩
      have he_id : ∀ a : A, e a = a := fun a =>
        ((he a a).mp ⟨fun _ => a, hconst a, rfl, rfl⟩).symm
      have hneF : eF k₁ ≠ eF k₂ := fun h => hne (eF.injective h)
      have hex : ∃ r : Fin n, eF k₁ r ≠ eF k₂ r := by
        by_contra hall
        push Not at hall
        exact hneF (funext hall)
      obtain ⟨r, hr⟩ := hex
      let g : Fin K → A := fun k => eF k r
      have hgP : g ∈ P := by
        refine ⟨fun z => z (Fin.castAdd M r), 𝒜.clone.proj (Fin.castAdd M r), fun k => ?_⟩
        dsimp only
        rw [Fin.append_left]
      have h := (he (g k₁) (g k₂)).mp ⟨g, hgP, rfl, rfl⟩
      rw [he_id] at h
      exact hr h.symm
    have hPuniv : P = Set.univ := by
      by_contra hprop
      exact hno K P hKpos hPsub hPsubd hPirr hprop
    have hfP : (fun k => f (eF k)) ∈ P := hPuniv ▸ Set.mem_univ _
    obtain ⟨t, ht, hteq⟩ := hfP
    refine ⟨M, t, c, ht, fun x => ?_⟩
    have h := hteq (eF.symm x)
    simpa only [Equiv.apply_symm_apply] using h

/-- If a nontrivial algebra has no proper irredundant subdirect binary subpower, then it is
simple. -/
theorem isSimple_of_no_proper_irredundant_binary
    {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A} [Nontrivial A]
    (hno : ∀ R : Set (Fin 2 → A), 𝒜.IsSubpower R → IsSubdirect R → IsIrredundant R →
      ¬ IsProper R) :
    𝒜.IsSimple := by
  refine ⟨inferInstance, fun θ => ?_⟩
  by_cases htop : θ = FinAlg.Congruence.top 𝒜
  · exact Or.inr htop
  · left
    by_contra hbot
    let R : Set (Fin 2 → A) := {x | θ.rel (x 0) (x 1)}
    have hRsub : 𝒜.IsSubpower R := by
      intro op xs hxs
      exact θ.compat op (fun i => xs i 0) (fun i => xs i 1) hxs
    have hRsubd : IsSubdirect R := by
      intro i a
      exact ⟨fun _ => a, θ.iseqv.refl a, rfl⟩
    have hRprop : IsProper R := by
      intro hall
      apply htop
      apply FinAlg.Congruence.ext
      funext a b
      exact propext ⟨fun _ => trivial, fun _ => by
        have hmem : ![a, b] ∈ R := hall ▸ Set.mem_univ ![a, b]
        exact hmem⟩
    have hRirr : IsIrredundant R := by
      rintro ⟨i, j, hne, e, he⟩
      have he_id : ∀ a : A, e a = a := fun a =>
        ((he a a).mp ⟨fun _ => a, θ.iseqv.refl a, rfl, rfl⟩).symm
      apply hbot
      apply FinAlg.Congruence.ext
      funext a b
      refine propext ⟨fun h => ?_, fun h => h ▸ θ.iseqv.refl a⟩
      have hrel : ∃ x ∈ R, x i = a ∧ x j = b := by
        fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · exact ⟨![a, b], h, rfl, rfl⟩
        · exact ⟨![b, a], θ.iseqv.symm h, rfl, rfl⟩
        · exact (hne rfl).elim
      have hba := (he a b).mp hrel
      rw [he_id] at hba
      exact hba.symm
    exact hno R hRsub hRsubd hRirr hRprop

/-! ### Theorem 4.10: Majority Edges from No Proper Irredundant Subdirect Subpowers -/

private def majVal {A : Type v} [DecidableEq A] (u : Fin 3 → A) : A :=
  if u 0 = u 1 then u 0 else if u 0 = u 2 then u 0 else u 1

private theorem majVal_comp_equiv {A : Type v} [DecidableEq A] (e : A ≃ A) (u : Fin 3 → A) :
    majVal (e ∘ u) = e (majVal u) := by
  unfold majVal
  simp only [Function.comp_apply, e.injective.eq_iff]
  split_ifs <;> rfl

/-- Helper: `Set.range ![a, b] = {a, b}`. -/
theorem range_pair_eq {α : Type*} (a b : α) : Set.range (![a, b] : Fin 2 → α) = {a, b} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Theorem 4.10 (`thm:maj`): if `𝒜` has no proper irredundant subdirect subpowers of positive
arity, then there is a ternary term operation `t ∈ Clo₃(𝒜)` acting as a majority operation on
every pair `(a, b) ∉ μ_𝒜`. -/
theorem thm_maj {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hno : ∀ (n : ℕ) (R : Set (Fin n → A)), 0 < n → 𝒜.IsSubpower R →
      IsSubdirect R → IsIrredundant R → ¬ IsProper R) :
    ∃ t : (Fin 3 → A) → A, t ∈ 𝒜.clone.ops 3 ∧
      ∀ a b : A, ¬ 𝒜.connBySubuniv a b →
        t ![a, a, b] = a ∧ t ![a, b, a] = a ∧ t ![b, a, a] = a := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let I : Finset (Fin 3 → A) := Finset.univ.filter fun u =>
    ∃ a b : A, ¬ 𝒜.connBySubuniv a b ∧
      (u = ![a, a, b] ∨ u = ![a, b, a] ∨ u = ![b, a, a])
  have hind : ∀ (m : ℕ) (J : Finset (Fin 3 → A)), J.card ≤ m → J ⊆ I →
      ∃ t ∈ 𝒜.clone.ops 3, ∀ u ∈ J, t u = majVal u := by
    intro m
    induction m with
    | zero =>
      intro J hJ _
      have hJe : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      subst hJe
      exact ⟨fun x => x 0, 𝒜.clone.proj 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | succ m ih =>
      intro J hJle hJI
      by_cases hJm : J.card ≤ m
      · exact ih J hJm hJI
      · have hJpos : 0 < J.card := by omega
        let eJ : Fin J.card ≃ J :=
          (Fin.castOrderIso (Fintype.card_coe J).symm).toEquiv.trans (Fintype.equivFin J).symm
        let emb : Fin J.card → (Fin 3 → A) := fun k => (eJ k).1
        have hemb_inj : Function.Injective emb := fun k₁ k₂ h => eJ.injective (Subtype.ext h)
        let S : Set (Fin J.card → A) :=
          {w | ∃ t ∈ 𝒜.clone.ops 3, ∀ k : Fin J.card, w k = t (emb k)}
        have hSsub : 𝒜.IsSubpower S := by
          intro op xs hxs
          have hxs' : ∀ i, ∃ t ∈ 𝒜.clone.ops 3, ∀ k, xs i k = t (emb k) := hxs
          choose ts hts hts_eq using hxs'
          refine ⟨fun z => 𝒜.interp op (fun i => ts i z),
            𝒜.clone.comp (σ.arity_pos op) (by decide) (𝒜.interp_mem_clone op) hts, fun k => ?_⟩
          change 𝒜.interp op (fun i => xs i k) = 𝒜.interp op (fun i => ts i (emb k))
          congr 1; funext i; exact hts_eq i k
        have hSsubd : IsSubdirect S := by
          intro k c
          have hkI : emb k ∈ I := hJI (eJ k).2
          obtain ⟨a, b, hμ, hcase⟩ := (Finset.mem_filter.mp hkI).2
          have hsg : 𝒜.sgPair a b = Set.univ := by
            by_contra hne
            exact hμ (Relation.EqvGen.rel a b hne)
          have hc_sg : c ∈ 𝒜.Sg (Set.range (![a, b] : Fin 2 → A)) := by
            rw [range_pair_eq]
            change c ∈ 𝒜.sgPair a b
            rw [hsg]; exact Set.mem_univ c
          obtain ⟨f, hf, hfc⟩ := (𝒜.mem_sg_range_iff (by decide) ![a, b] c).mp hc_sg
          rcases hcase with h1 | h2 | h3
          · let t : (Fin 3 → A) → A := fun x => f (x ∘ (![0, 2] : Fin 2 → Fin 3))
            have ht : t ∈ 𝒜.clone.ops 3 :=
              𝒜.clone.minor (m := 2) (n := 3) (by decide) (by decide) hf ![0, 2]
            refine ⟨fun r => t (emb r), ⟨t, ht, fun _ => rfl⟩, ?_⟩
            have heq : emb k ∘ (![0, 2] : Fin 2 → Fin 3) = ![a, b] := by
              rw [h1]; ext r; fin_cases r <;> rfl
            simp only [t, heq, hfc]
          · let t : (Fin 3 → A) → A := fun x => f (x ∘ (![0, 1] : Fin 2 → Fin 3))
            have ht : t ∈ 𝒜.clone.ops 3 :=
              𝒜.clone.minor (m := 2) (n := 3) (by decide) (by decide) hf ![0, 1]
            refine ⟨fun r => t (emb r), ⟨t, ht, fun _ => rfl⟩, ?_⟩
            have heq : emb k ∘ (![0, 1] : Fin 2 → Fin 3) = ![a, b] := by
              rw [h2]; ext r; fin_cases r <;> rfl
            simp only [t, heq, hfc]
          · let t : (Fin 3 → A) → A := fun x => f (x ∘ (![1, 0] : Fin 2 → Fin 3))
            have ht : t ∈ 𝒜.clone.ops 3 :=
              𝒜.clone.minor (m := 2) (n := 3) (by decide) (by decide) hf ![1, 0]
            refine ⟨fun r => t (emb r), ⟨t, ht, fun _ => rfl⟩, ?_⟩
            have heq : emb k ∘ (![1, 0] : Fin 2 → Fin 3) = ![a, b] := by
              rw [h3]; ext r; fin_cases r <;> rfl
            simp only [t, heq, hfc]
        by_cases hSirr : IsIrredundant S
        · have hSuniv : S = Set.univ := by
            by_contra hprop
            exact hno J.card S hJpos hSsub hSsubd hSirr hprop
          have hmajS : (fun k => majVal (emb k)) ∈ S := hSuniv ▸ Set.mem_univ _
          obtain ⟨t, ht, hteq⟩ := hmajS
          refine ⟨t, ht, fun u hu => ?_⟩
          let k := eJ.symm ⟨u, hu⟩
          have hku : emb k = u := by simp [emb, k]
          have h : majVal (emb k) = t (emb k) := hteq k
          rw [hku] at h
          exact h.symm
        · obtain ⟨k₁, k₂, hne, e, he⟩ := of_not_not hSirr
          have hemb_eq : emb k₂ = e ∘ emb k₁ := by
            funext r
            let w : Fin J.card → A := fun k => emb k r
            have hwS : w ∈ S := ⟨fun z => z r, 𝒜.clone.proj r, fun _ => rfl⟩
            exact (he (emb k₁ r) (emb k₂ r)).mp ⟨w, hwS, rfl, rfl⟩
          let J' := J.erase (emb k₂)
          have hJ'card : J'.card ≤ m := by
            rw [Finset.card_erase_of_mem (eJ k₂).2]
            omega
          obtain ⟨t, ht, htJ'⟩ := ih J' hJ'card ((Finset.erase_subset _ _).trans hJI)
          refine ⟨t, ht, fun u hu => ?_⟩
          by_cases hu2 : u = emb k₂
          · subst hu2
            have hk1J' : emb k₁ ∈ J' :=
              Finset.mem_erase.mpr ⟨fun h => hne (hemb_inj h), (eJ k₁).2⟩
            have h1 := htJ' (emb k₁) hk1J'
            have h2 := (he (t (emb k₁)) (t (emb k₂))).mp
              ⟨fun k => t (emb k), ⟨t, ht, fun _ => rfl⟩, rfl, rfl⟩
            rw [h2, h1, hemb_eq, majVal_comp_equiv]
          · exact htJ' u (Finset.mem_erase.mpr ⟨hu2, hu⟩)
  obtain ⟨t, ht, htI⟩ := hind I.card I le_rfl (Finset.Subset.refl I)
  refine ⟨t, ht, fun a b hμ => ?_⟩
  have hne : a ≠ b := fun h => hμ (h ▸ Relation.EqvGen.refl a)
  have h1 : ![a, a, b] ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hμ, Or.inl rfl⟩
  have h2 : ![a, b, a] ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hμ, Or.inr (Or.inl rfl)⟩
  have h3 : ![b, a, a] ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hμ, Or.inr (Or.inr rfl)⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [majVal] using htI _ h1
  · simpa [majVal, hne] using htI _ h2
  · simpa [majVal, hne.symm] using htI _ h3

/-! ### Theorem 4.11: Semilattice Edges in Simple Algebras with Binary Subdirect Subpowers -/

/-- Helper: `Congruence.bot 𝒜` is proper on any algebra with two distinct elements. -/
theorem bot_isProper_of_ne {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    {a b : A} (hne : a ≠ b) : (FinAlg.Congruence.bot 𝒜).IsProper := by
  intro htop
  have h : (FinAlg.Congruence.bot 𝒜).rel a b := by rw [htop]; trivial
  exact hne h

/-- Helper: a binary operation acting as a join semilattice with top `b` on `{a, b}` witnesses
a semilattice edge `(a, b)` for the identity congruence `Congruence.bot` whenever `a ≠ b`. -/
theorem isSemilatticeEdgeWitness_bot {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {a b : A} (hne : a ≠ b) {f : (Fin 2 → A) → A} (hf : f ∈ 𝒜.clone.ops 2)
    (haa : f ![a, a] = a) (hab : f ![a, b] = b) (hba : f ![b, a] = b) (hbb : f ![b, b] = b) :
    𝒜.IsSemilatticeEdgeWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) := by
  refine ⟨bot_isProper_of_ne (𝒜.sgPairAlg a b) (a := ⟨a, 𝒜.left_mem_sgPair a b⟩)
    (b := ⟨b, 𝒜.right_mem_sgPair a b⟩) (fun h => hne (congrArg Subtype.val h)),
    f, hf, Subtype.ext haa, Subtype.ext hab, Subtype.ext hba, Subtype.ext hbb⟩

/-- Helper: a ternary operation acting as majority on `{a, b}` witnesses a majority edge `(a, b)`
for the identity congruence `Congruence.bot` whenever `a ≠ b`. -/
theorem isMajorityEdgeWitness_bot {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {a b : A} (hne : a ≠ b) {m : (Fin 3 → A) → A} (hm : m ∈ 𝒜.clone.ops 3)
    (h1 : m ![a, a, b] = a) (h2 : m ![a, b, a] = a) (h3 : m ![b, a, a] = a)
    (h4 : m ![b, b, a] = b) (h5 : m ![b, a, b] = b) (h6 : m ![a, b, b] = b) :
    𝒜.IsMajorityEdgeWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) := by
  refine ⟨bot_isProper_of_ne (𝒜.sgPairAlg a b) (a := ⟨a, 𝒜.left_mem_sgPair a b⟩)
    (b := ⟨b, 𝒜.right_mem_sgPair a b⟩) (fun h => hne (congrArg Subtype.val h)),
    m, hm, fun x y hx hy => ?_⟩
  have hmid : ∀ c : A, m ![c, c, c] = c := fun c => by
    have h := (FinAlg.mem_clone_iff.mp hm).idempotent hid c
    convert h using 1; congr 1; funext i; fin_cases i <;> rfl
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [hx, hy, hmid]
  · exact ⟨Subtype.ext (by simp [hx, hy, h1]), Subtype.ext (by simp [hx, hy, h2]),
      Subtype.ext (by simp [hx, hy, h3])⟩
  · exact ⟨Subtype.ext (by simp [hx, hy, h4]), Subtype.ext (by simp [hx, hy, h5]),
      Subtype.ext (by simp [hx, hy, h6])⟩
  · refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [hx, hy, hmid]

/-- Diagonal action of a term operation of `𝒜` on `𝒜.prod 𝒜`. -/
private theorem termOp_prod_diag {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f) :
    (𝒜.prod 𝒜).TermOp n (fun x => (f (fun i => (x i).1), f (fun i => (x i).2))) := by
  induction hf with
  | proj i => exact FinAlg.TermOp.proj i
  | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih

/-- Theorem 4.11 (`thm:semilat`): if `𝒜` is simple with `|A| > 2` and admits a proper irredundant
subdirect binary subpower, then there is a `μ_𝒜`-class `B` such that every `(a, b)` with `a ∉ B`
and `b ∈ B` is a semilattice edge witnessed by the identity congruence `Congruence.bot`. -/
theorem thm_semilat {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hsimple : 𝒜.IsSimple) (hcard : 2 < Nat.card A)
    {R₀ : Set (Fin 2 → A)} (hR₀sub : 𝒜.IsSubpower R₀) (hR₀subd : IsSubdirect R₀)
    (hR₀irr : IsIrredundant R₀) (hR₀prop : IsProper R₀) :
    ∃ x₀ : A, ∀ b : A, 𝒜.connBySubuniv x₀ b → ∀ a : A, ¬ 𝒜.connBySubuniv x₀ a →
      𝒜.IsSemilatticeEdgeWitness a b (FinAlg.Congruence.bot (𝒜.sgPairAlg a b)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hcardF : 2 < Fintype.card A := by rwa [Nat.card_eq_fintype_card] at hcard
  have hneA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  by_cases hμfull : ∀ x y : A, 𝒜.connBySubuniv x y
  · exact ⟨Classical.arbitrary A, fun _ _ a ha => (ha (hμfull _ a)).elim⟩
  · push Not at hμfull
    obtain ⟨u₀, v₀, hμ₀⟩ := hμfull
    have hbin_sub : ∀ R : Set (A × A), (𝒜.prod 𝒜).IsSubuniverse R ↔ 𝒜.IsSubpower (binToRel2 R) :=
      fun R => by
        constructor
        · intro hR op xs hxs
          exact hR op (fun i => (xs i 0, xs i 1)) hxs
        · intro hR op ps hps
          exact hR op (fun i => ![((ps i).1), ((ps i).2)]) hps
    have hbin_subd : ∀ R : Set (A × A), IsSubdirect₂ R ↔ IsSubdirect (binToRel2 R) := fun R => by
      constructor
      · intro hR i a
        fin_cases i
        · obtain ⟨b, hab⟩ := hR.1 a; exact ⟨![a, b], hab, rfl⟩
        · obtain ⟨b, hba⟩ := hR.2 a; exact ⟨![b, a], hba, rfl⟩
      · intro hR
        constructor
        · intro a; obtain ⟨x, hx, hx0⟩ := hR 0 a; exact ⟨x 1, hx0 ▸ hx⟩
        · intro b; obtain ⟨x, hx, hx1⟩ := hR 1 b; exact ⟨x 0, hx1 ▸ hx⟩
    have hbin_prop : ∀ R : Set (A × A), R ≠ Set.univ ↔ IsProper (binToRel2 R) := fun R => by
      constructor
      · intro hne hall; apply hne; ext ⟨a, b⟩
        simp only [Set.mem_univ, iff_true]
        have hmem : ![a, b] ∈ binToRel2 R := hall ▸ Set.mem_univ ![a, b]
        exact hmem
      · intro hprop hall; apply hprop; ext x
        simp only [Set.mem_univ, iff_true]
        have hmem : (x 0, x 1) ∈ R := hall ▸ Set.mem_univ (x 0, x 1)
        exact hmem
    -- Helper: extract binary generating term when `¬ μ_𝒜(x, y)`.
    have hex_gen : ∀ {x y : A}, ¬ 𝒜.connBySubuniv x y →
        ∀ z : A, ∃ f ∈ 𝒜.clone.ops 2, f ![x, y] = z := by
      intro x y hμ z
      have hsg : 𝒜.sgPair x y = Set.univ := by
        by_contra hne; exact hμ (Relation.EqvGen.rel x y hne)
      have hz : z ∈ 𝒜.Sg (Set.range (![x, y] : Fin 2 → A)) := by
        rw [range_pair_eq]; change z ∈ 𝒜.sgPair x y; rw [hsg]; exact Set.mem_univ z
      exact (𝒜.mem_sg_range_iff (by decide) ![x, y] z).mp hz
    -- Basic observation: `(a, b), (a', b) ∈ R` with `¬ μ(a, a')` implies `b ∈ rightCenter R`.
    have hobs_right : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R →
        ∀ {a a' b : A}, (a, b) ∈ R → (a', b) ∈ R → ¬ 𝒜.connBySubuniv a a' →
        b ∈ rightCenter R := by
      intro R hR a a' b hab ha'b hμ x
      obtain ⟨f, hf, hfx⟩ := hex_gen hμ x
      have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
      have hmem := hR.termOp hft (x := fun i : Fin 2 => if i = 0 then (a, b) else (a', b))
        (fun i => by fin_cases i <;> assumption)
      have h1 : f (fun i : Fin 2 => (if i = 0 then (a, b) else (a', b)).1) = x := by
        rw [← hfx]; congr 1; funext i; fin_cases i <;> rfl
      have h2 : f (fun i : Fin 2 => (if i = 0 then (a, b) else (a', b)).2) = b := by
        have hidf := (FinAlg.mem_clone_iff.mp hf).idempotent hid b
        convert hidf using 1; congr 1; funext i; fin_cases i <;> rfl
      change (f (fun i => (if i = 0 then (a, b) else (a', b)).1),
        f (fun i => (if i = 0 then (a, b) else (a', b)).2)) ∈ R at hmem
      rwa [h1, h2] at hmem
    have hobs_left : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R →
        ∀ {a b b' : A}, (a, b) ∈ R → (a, b') ∈ R → ¬ 𝒜.connBySubuniv b b' →
        a ∈ leftCenter R := fun {R} hR {a b b'} hab hab' hμ =>
      hobs_right (isSubuniverse_relInv hR) hab hab' hμ
    -- Claim 1: every irredundant, proper subdirect binary subuniverse is central.
    have hclaim1 : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R → IsSubdirect₂ R →
        IsIrredundant (binToRel2 R) → R ≠ Set.univ →
        (leftCenter R).Nonempty ∧ (rightCenter R).Nonempty := by
      intro R hR hRsubd hRirr _
      have hlink : IsLinked R := isLinked_of_simple_irredundant hsimple hR hRsubd hRirr
      have hright_aux : ∀ {S : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse S → IsSubdirect₂ S →
          IsLinked S → (rightCenter S).Nonempty := by
        intro S hS hSsubd hSlink
        obtain ⟨k, hkeq⟩ := hSlink
        have hfst_univ : Prod.fst '' S = Set.univ := by
          ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
            Set.mem_univ, iff_true]; exact hSsubd.1 x
        have huv : (u₀, v₀) ∈ relIterComp (relSub S S) k := by
          rw [hkeq, hfst_univ]; exact ⟨Set.mem_univ _, Set.mem_univ _⟩
        have hrtg : ∀ m x y, (x, y) ∈ relIterComp (relSub S S) m →
            Relation.ReflTransGen (fun p q => (p, q) ∈ relSub S S) x y := by
          intro m
          induction m with
          | zero => intro x y h; exact Relation.ReflTransGen.single h
          | succ m ih =>
            rintro x y ⟨z, hxz, hzy⟩
            exact (ih x z hxz).tail hzy
        have heqv := hrtg k u₀ v₀ huv
        have hex : ∃ a a' : A, (a, a') ∈ relSub S S ∧ ¬ 𝒜.connBySubuniv a a' := by
          by_contra hall; push Not at hall
          have hμ_all : ∀ v, Relation.ReflTransGen (fun p q => (p, q) ∈ relSub S S) u₀ v →
              𝒜.connBySubuniv u₀ v := by
            intro v hv
            induction hv with
            | refl => exact Relation.EqvGen.refl _
            | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (hall _ _ hstep)
          exact hμ₀ (hμ_all v₀ heqv)
        obtain ⟨a, a', ⟨b, hab, ha'b⟩, hμaa'⟩ := hex
        exact ⟨b, hobs_right hS hab ha'b hμaa'⟩
      have hRinv_sub : (𝒜.prod 𝒜).IsSubuniverse (relInv R) := isSubuniverse_relInv hR
      have hRinv_subd : IsSubdirect₂ (relInv R) := ⟨hRsubd.2, hRsubd.1⟩
      have hRinv_irr : IsIrredundant (binToRel2 (relInv R)) := by
        rintro ⟨i, j, hne, e, he⟩
        apply hRirr; refine ⟨j, i, hne.symm, e, fun a b => ?_⟩
        rw [← he a b]
        constructor
        · rintro ⟨x, hx, hxi, hxj⟩
          refine ⟨![x 1, x 0], hx, ?_, ?_⟩ <;> (fin_cases i <;> fin_cases j <;> simp_all)
        · rintro ⟨x, hx, hxj, hxi⟩
          refine ⟨![x 1, x 0], hx, ?_, ?_⟩ <;> (fin_cases i <;> fin_cases j <;> simp_all)
      have hlink_inv : IsLinked (relInv R) :=
        isLinked_of_simple_irredundant hsimple hRinv_sub hRinv_subd hRinv_irr
      exact ⟨hright_aux hRinv_sub hRinv_subd hlink_inv, hright_aux hR hRsubd hlink⟩
    -- Claim 2: elements in the same center are `μ_𝒜`-related.
    have hclaim2_left : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R → R ≠ Set.univ →
        ∀ {a a' : A}, a ∈ leftCenter R → a' ∈ leftCenter R → 𝒜.connBySubuniv a a' := by
      intro R hR hRprop a a' ha ha'
      by_contra hμ
      apply hRprop; ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
      exact hobs_right hR (ha y) (ha' y) hμ x
    have hclaim2_right : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R → R ≠ Set.univ →
        ∀ {b b' : A}, b ∈ rightCenter R → b' ∈ rightCenter R → 𝒜.connBySubuniv b b' := by
      intro R hR hRprop b b' hb hb'
      exact hclaim2_left (isSubuniverse_relInv hR)
        (fun h => hRprop (by
          ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
          exact (h ▸ Set.mem_univ (y, x) : (y, x) ∈ relInv R))) hb hb'
    -- Claim 3: `a ∈ leftCenter R` and `a' ∈ rightCenter R` implies `μ_𝒜(a, a')`.
    have hclaim3 : ∀ {R : Set (A × A)}, (𝒜.prod 𝒜).IsSubuniverse R → R ≠ Set.univ →
        ∀ {a a' : A}, a ∈ leftCenter R → a' ∈ rightCenter R → 𝒜.connBySubuniv a a' := by
      intro R hR hRprop a a' ha ha'
      by_contra hμ
      have hdiag : ∀ b : A, (b, b) ∈ R := by
        intro b
        obtain ⟨f, hf, hfb⟩ := hex_gen hμ b
        have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
        have hmem := hR.termOp hft (x := fun i : Fin 2 => if i = 0 then (a, a) else (a', a'))
          (fun i => by fin_cases i <;> first | exact ha a | exact ha' a')
        have h1 : f (fun i : Fin 2 => (if i = 0 then (a, a) else (a', a')).1) = b := by
          rw [← hfb]; congr 1; funext i; fin_cases i <;> rfl
        have h2 : f (fun i : Fin 2 => (if i = 0 then (a, a) else (a', a')).2) = b := by
          rw [← hfb]; congr 1; funext i; fin_cases i <;> rfl
        change (f (fun i => (if i = 0 then (a, a) else (a', a')).1),
          f (fun i => (if i = 0 then (a, a) else (a', a')).2)) ∈ R at hmem
        rwa [h1, h2] at hmem
      have hleft_of_not : ∀ x : A, ¬ 𝒜.connBySubuniv x a' →
          x ∈ leftCenter R ∧ 𝒜.connBySubuniv x a := fun x hx =>
        let hxl := hobs_left hR (hdiag x) (ha' x) hx
        ⟨hxl, hclaim2_left hR hRprop hxl ha⟩
      have hright_of_not : ∀ y : A, ¬ 𝒜.connBySubuniv y a →
          y ∈ rightCenter R ∧ 𝒜.connBySubuniv y a' := fun y hy =>
        let hyr := hobs_right hR (hdiag y) (ha y) hy
        ⟨hyr, hclaim2_right hR hRprop hyr ha'⟩
      have hRchar : ∀ x y : A, (x, y) ∈ R ↔ 𝒜.connBySubuniv x a ∨ 𝒜.connBySubuniv y a' := by
        intro x y
        constructor
        · intro hxy
          by_contra hnot; push Not at hnot
          obtain ⟨hxa, hya'⟩ := hnot
          have hyr : y ∈ rightCenter R := hobs_right hR hxy (ha y) hxa
          exact hya' (hclaim2_right hR hRprop hyr ha')
        · rintro (hxa | hya')
          · have hxnot : ¬ 𝒜.connBySubuniv x a' := fun h =>
              hμ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxa) h)
            exact (hleft_of_not x hxnot).1 y
          · have hynot : ¬ 𝒜.connBySubuniv y a := fun h =>
              hμ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hya')
            exact (hright_of_not y hynot).1 x
      let E : Set (A × A) := R ∩ relInv R
      have hEchar : ∀ x y : A, (x, y) ∈ E ↔ (𝒜.connBySubuniv x a ↔ 𝒜.connBySubuniv y a) := by
        intro x y
        simp only [E, Set.mem_inter_iff, mem_relInv_iff, hRchar]
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · intro hxa
            rcases h2 with hya | hxa'
            · exact hya
            · exact (hμ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxa) hxa')).elim
          · intro hya
            rcases h1 with hxa | hya'
            · exact hxa
            · exact (hμ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hya) hya')).elim
        · intro hiff
          by_cases hxa : 𝒜.connBySubuniv x a
          · exact ⟨Or.inl hxa, Or.inl (hiff.mp hxa)⟩
          · have hya : ¬ 𝒜.connBySubuniv y a := fun h => hxa (hiff.mpr h)
            exact ⟨Or.inr (hright_of_not y hya).2, Or.inr (hright_of_not x hxa).2⟩
      have hEsub : (𝒜.prod 𝒜).IsSubuniverse E := hR.inter (isSubuniverse_relInv hR)
      let θ : 𝒜.Congruence :=
        { rel := fun x y => (x, y) ∈ E
          iseqv := ⟨fun x => (hEchar x x).mpr Iff.rfl,
            fun h => (hEchar _ _).mpr ((hEchar _ _).mp h).symm,
            fun h1 h2 => (hEchar _ _).mpr (((hEchar _ _).mp h1).trans ((hEchar _ _).mp h2))⟩
          compat := fun op xs ys hxy => hEsub op (fun i => (xs i, ys i)) hxy }
      rcases hsimple.2 θ with hbot | htop
      · let fBool : A → Bool := fun x => decide (𝒜.connBySubuniv x a)
        have hinj : Function.Injective fBool := by
          intro x y hxy
          have hiff : 𝒜.connBySubuniv x a ↔ 𝒜.connBySubuniv y a := by simpa [fBool] using hxy
          have hrel : θ.rel x y := (hEchar x y).mpr hiff
          rw [hbot] at hrel; exact hrel
        have hle := Fintype.card_le_of_injective fBool hinj
        rw [Fintype.card_bool] at hle; omega
      · have hrel : θ.rel a a' := by rw [htop]; trivial
        exact hμ (Relation.EqvGen.symm _ _ (((hEchar a a').mp hrel).mp (Relation.EqvGen.refl a)))
    -- Claim 5: any redundant subdirect `S ≤_sd 𝒜²` preserves the `μ_𝒜`-class of `leftCenter R`.
    have hclaim5 : ∀ {R S : Set (A × A)},
        (𝒜.prod 𝒜).IsSubuniverse R → IsSubdirect₂ R → IsIrredundant (binToRel2 R) → R ≠ Set.univ →
        ∀ {a₀ : A}, a₀ ∈ leftCenter R →
        (𝒜.prod 𝒜).IsSubuniverse S → IsSubdirect₂ S → ¬ IsIrredundant (binToRel2 S) →
        ∀ x y : A, (x, y) ∈ S → (𝒜.connBySubuniv a₀ x ↔ 𝒜.connBySubuniv a₀ y) := by
      intro R S hR hRsubd hRirr hRprop a₀ ha₀ hS _ hSred
      obtain ⟨i, j, hne, e, he⟩ := of_not_not hSred
      have hex_e : ∃ e' : A ≃ A, ∀ x y : A, (x, y) ∈ S ↔ y = e' x := by
        fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · refine ⟨e, fun x y => ?_⟩
          rw [← he x y]
          refine ⟨fun hxy => ⟨![x, y], hxy, rfl, rfl⟩, fun ⟨w, hw, hw0, hw1⟩ => ?_⟩
          have h0 : w 0 = x := hw0
          have h1 : w 1 = y := hw1
          change (w 0, w 1) ∈ S at hw; rwa [h0, h1] at hw
        · refine ⟨e.symm, fun x y => ?_⟩
          constructor
          · intro hxy
            have h : x = e y := (he y x).mp ⟨![x, y], hxy, rfl, rfl⟩
            exact (e.symm_apply_eq.mpr h).symm
          · intro hy
            obtain ⟨w, hw, hw1, hw0⟩ := (he y x).mpr (e.symm_apply_eq.mp hy.symm)
            have h0 : w 0 = x := hw0
            have h1 : w 1 = y := hw1
            change (w 0, w 1) ∈ S at hw; rwa [h0, h1] at hw
        · exact (hne rfl).elim
      obtain ⟨e', he'⟩ := hex_e
      have he'_hom : ∀ {m : ℕ} {f : (Fin m → A) → A}, f ∈ 𝒜.clone.ops m →
          ∀ xs : Fin m → A, f (e' ∘ xs) = e' (f xs) := by
        intro m f hf xs
        have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
        have hmem := hS.termOp hft (x := fun k => (xs k, e' (xs k)))
          (fun k => (he' (xs k) (e' (xs k))).mpr rfl)
        exact (he' _ _).mp hmem
      have he'_sg : ∀ a b c : A, c ∈ 𝒜.sgPair a b ↔ e' c ∈ 𝒜.sgPair (e' a) (e' b) := by
        intro a b c
        change c ∈ 𝒜.Sg {a, b} ↔ e' c ∈ 𝒜.Sg {e' a, e' b}
        rw [← range_pair_eq, ← range_pair_eq,
          𝒜.mem_sg_range_iff (by decide), 𝒜.mem_sg_range_iff (by decide)]
        constructor
        · rintro ⟨f, hf, rfl⟩
          refine ⟨f, hf, ?_⟩
          have h := he'_hom hf ![a, b]
          convert h using 2; ext k; fin_cases k <;> rfl
        · rintro ⟨f, hf, hfe⟩
          refine ⟨f, hf, e'.injective ?_⟩
          rw [← hfe, ← he'_hom hf ![a, b]]
          congr 1; funext k; fin_cases k <;> rfl
      have he'_μ : ∀ x y : A, 𝒜.connBySubuniv x y ↔ 𝒜.connBySubuniv (e' x) (e' y) := by
        have hfwd : ∀ (e₀ : A ≃ A),
            (∀ a b c, c ∈ 𝒜.sgPair a b ↔ e₀ c ∈ 𝒜.sgPair (e₀ a) (e₀ b)) →
            ∀ x y, 𝒜.connBySubuniv x y → 𝒜.connBySubuniv (e₀ x) (e₀ y) := by
          intro e₀ hsg x y h
          induction h with
          | rel a b hab =>
            refine Relation.EqvGen.rel (e₀ a) (e₀ b) fun hall => hab ?_
            ext c; simp only [Set.mem_univ, iff_true]
            exact (hsg a b c).mpr (hall ▸ Set.mem_univ (e₀ c))
          | refl a => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        intro x y
        refine ⟨hfwd e' he'_sg x y, fun h => ?_⟩
        have hinv_sg : ∀ a b c, c ∈ 𝒜.sgPair a b ↔
            e'.symm c ∈ 𝒜.sgPair (e'.symm a) (e'.symm b) := fun a b c => by
          simpa only [Equiv.apply_symm_apply] using
            (he'_sg (e'.symm a) (e'.symm b) (e'.symm c)).symm
        simpa only [Equiv.symm_apply_apply] using hfwd e'.symm hinv_sg (e' x) (e' y) h
      let R' := relComp R S
      have hR'sub : (𝒜.prod 𝒜).IsSubuniverse R' := isSubuniverse_relComp hR hS
      have hR'prop : R' ≠ Set.univ := by
        intro hall; apply hRprop; ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
        obtain ⟨z, hxz, hzy⟩ := (hall ▸ Set.mem_univ (x, e' y) : (x, e' y) ∈ R')
        have : z = y := e'.injective ((he' z (e' y)).mp hzy).symm
        rwa [← this]
      obtain ⟨_, ⟨b₀, hb₀⟩⟩ := hclaim1 hR hRsubd hRirr hRprop
      have ha₀' : a₀ ∈ leftCenter R' := fun y =>
        ⟨e'.symm y, ha₀ (e'.symm y), (he' _ _).mpr (e'.apply_symm_apply y).symm⟩
      have hb₀' : e' b₀ ∈ rightCenter R' := fun x => ⟨b₀, hb₀ x, (he' _ _).mpr rfl⟩
      have hμ_ab : 𝒜.connBySubuniv a₀ b₀ := hclaim3 hR hRprop ha₀ hb₀
      have hμ_aeb : 𝒜.connBySubuniv a₀ (e' b₀) := hclaim3 hR'sub hR'prop ha₀' hb₀'
      have hμ_ea : 𝒜.connBySubuniv a₀ (e' a₀) :=
        Relation.EqvGen.trans _ _ _ hμ_aeb (Relation.EqvGen.symm _ _ ((he'_μ a₀ b₀).mp hμ_ab))
      intro x y hxy
      rw [(he' x y).mp hxy]
      exact ⟨fun hax => Relation.EqvGen.trans _ _ _ hμ_ea ((he'_μ a₀ x).mp hax),
        fun haex => (he'_μ a₀ x).mpr
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hμ_ea) haex)⟩
    -- Claim 6: all irredundant proper subdirect binary subuniverses share the same `μ_𝒜`-class.
    have hclaim6 : ∀ {R S : Set (A × A)},
        (𝒜.prod 𝒜).IsSubuniverse R → IsSubdirect₂ R → IsIrredundant (binToRel2 R) → R ≠ Set.univ →
        (𝒜.prod 𝒜).IsSubuniverse S → IsSubdirect₂ S → IsIrredundant (binToRel2 S) → S ≠ Set.univ →
        ∀ {a₀ c₀ : A}, a₀ ∈ leftCenter R → c₀ ∈ leftCenter S → 𝒜.connBySubuniv a₀ c₀ := by
      intro R S hR hRsubd hRirr hRprop hS hSsubd hSirr hSprop a₀ c₀ ha₀ hc₀
      by_contra hμac
      obtain ⟨_, ⟨b₀, hb₀⟩⟩ := hclaim1 hR hRsubd hRirr hRprop
      obtain ⟨_, ⟨d₀, hd₀⟩⟩ := hclaim1 hS hSsubd hSirr hSprop
      have hμab : 𝒜.connBySubuniv a₀ b₀ := hclaim3 hR hRprop ha₀ hb₀
      have hμcd : 𝒜.connBySubuniv c₀ d₀ := hclaim3 hS hSprop hc₀ hd₀
      have hμdb : ¬ 𝒜.connBySubuniv d₀ b₀ := fun h =>
        hμac (Relation.EqvGen.trans _ _ _ hμab
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h)
            (Relation.EqvGen.symm _ _ hμcd)))
      let T : Set (A × A) := R ∩ S
      have hTsub : (𝒜.prod 𝒜).IsSubuniverse T := hR.inter hS
      have hT1 : (a₀, d₀) ∈ T := ⟨ha₀ d₀, hd₀ a₀⟩
      have hT2 : (c₀, b₀) ∈ T := ⟨hb₀ c₀, hc₀ b₀⟩
      have hTsubd : IsSubdirect₂ T := by
        constructor
        · intro x
          obtain ⟨f, hf, hfx⟩ := hex_gen hμac x
          have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
          have hmem := hTsub.termOp hft (x := fun i : Fin 2 => if i = 0 then (a₀, d₀) else (c₀, b₀))
            (fun i => by fin_cases i <;> first | exact hT1 | exact hT2)
          have h1 : f (fun i : Fin 2 => (if i = 0 then (a₀, d₀) else (c₀, b₀)).1) = x := by
            rw [← hfx]; congr 1; funext i; fin_cases i <;> rfl
          refine ⟨f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).2), ?_⟩
          change (f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).1),
            f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).2)) ∈ T at hmem
          rwa [h1] at hmem
        · intro y
          obtain ⟨f, hf, hfy⟩ := hex_gen hμdb y
          have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
          have hmem := hTsub.termOp hft (x := fun i : Fin 2 => if i = 0 then (a₀, d₀) else (c₀, b₀))
            (fun i => by fin_cases i <;> first | exact hT1 | exact hT2)
          have h2 : f (fun i : Fin 2 => (if i = 0 then (a₀, d₀) else (c₀, b₀)).2) = y := by
            rw [← hfy]; congr 1; funext i; fin_cases i <;> rfl
          refine ⟨f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).1), ?_⟩
          change (f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).1),
            f (fun i => (if i = 0 then (a₀, d₀) else (c₀, b₀)).2)) ∈ T at hmem
          rwa [h2] at hmem
      have hTprop : T ≠ Set.univ := fun h => hRprop (Set.eq_univ_of_subset Set.inter_subset_left h)
      by_cases hTirr : IsIrredundant (binToRel2 T)
      · obtain ⟨⟨z, hz⟩, _⟩ := hclaim1 hTsub hTsubd hTirr hTprop
        have h1 : 𝒜.connBySubuniv a₀ z := hclaim2_left hR hRprop ha₀ (fun y => (hz y).1)
        have h2 : 𝒜.connBySubuniv z c₀ :=
          Relation.EqvGen.symm _ _ (hclaim2_left hS hSprop hc₀ (fun y => (hz y).2))
        exact hμac (Relation.EqvGen.trans _ _ _ h1 h2)
      · have had : 𝒜.connBySubuniv a₀ d₀ :=
          (hclaim5 hR hRsubd hRirr hRprop ha₀ hTsub hTsubd hTirr a₀ d₀ hT1).mp
            (Relation.EqvGen.refl a₀)
        exact hμac (Relation.EqvGen.trans _ _ _ had (Relation.EqvGen.symm _ _ hμcd))
    -- Finish Theorem 4.11 using `R₀`.
    let R₀' : Set (A × A) := rel2ToBin R₀
    have hR₀'eq : binToRel2 R₀' = R₀ := binToRel2_rel2ToBin R₀
    have hR₀'sub : (𝒜.prod 𝒜).IsSubuniverse R₀' := (hbin_sub R₀').mpr (hR₀'eq ▸ hR₀sub)
    have hR₀'subd : IsSubdirect₂ R₀' := (hbin_subd R₀').mpr (hR₀'eq ▸ hR₀subd)
    have hR₀'irr : IsIrredundant (binToRel2 R₀') := hR₀'eq ▸ hR₀irr
    have hR₀'prop : R₀' ≠ Set.univ := (hbin_prop R₀').mpr (hR₀'eq ▸ hR₀prop)
    obtain ⟨⟨x₀, hx₀⟩, _⟩ := hclaim1 hR₀'sub hR₀'subd hR₀'irr hR₀'prop
    refine ⟨x₀, fun b hμb a hμa => ?_⟩
    have hμab : ¬ 𝒜.connBySubuniv a b := fun h =>
      hμa (Relation.EqvGen.trans _ _ _ hμb (Relation.EqvGen.symm _ _ h))
    have hne : a ≠ b := fun h => hμab (h ▸ Relation.EqvGen.refl a)
    let R : Set (A × A) := (𝒜.prod 𝒜).Sg {(a, b), (b, a)}
    have hRsub : (𝒜.prod 𝒜).IsSubuniverse R := (𝒜.prod 𝒜).sg_isSubuniverse _
    have habR : (a, b) ∈ R := (𝒜.prod 𝒜).subset_sg _ (Set.mem_insert _ _)
    have hbaR : (b, a) ∈ R :=
      (𝒜.prod 𝒜).subset_sg _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hRsubd : IsSubdirect₂ R := by
      constructor
      · intro x
        obtain ⟨f, hf, hfx⟩ := hex_gen hμab x
        have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
        have hmem := hRsub.termOp hft (x := fun i : Fin 2 => if i = 0 then (a, b) else (b, a))
          (fun i => by fin_cases i <;> first | exact habR | exact hbaR)
        have h1 : f (fun i : Fin 2 => (if i = 0 then (a, b) else (b, a)).1) = x := by
          rw [← hfx]; congr 1; funext i; fin_cases i <;> rfl
        refine ⟨f (fun i => (if i = 0 then (a, b) else (b, a)).2), ?_⟩
        change (f (fun i => (if i = 0 then (a, b) else (b, a)).1),
          f (fun i => (if i = 0 then (a, b) else (b, a)).2)) ∈ R at hmem
        rwa [h1] at hmem
      · intro y
        obtain ⟨f, hf, hfy⟩ := hex_gen hμab y
        have hft := termOp_prod_diag (FinAlg.mem_clone_iff.mp hf)
        have hmem := hRsub.termOp hft (x := fun i : Fin 2 => if i = 0 then (b, a) else (a, b))
          (fun i => by fin_cases i <;> first | exact hbaR | exact habR)
        have h2 : f (fun i : Fin 2 => (if i = 0 then (b, a) else (a, b)).2) = y := by
          rw [← hfy]; congr 1; funext i; fin_cases i <;> rfl
        refine ⟨f (fun i => (if i = 0 then (b, a) else (a, b)).1), ?_⟩
        change (f (fun i => (if i = 0 then (b, a) else (a, b)).1),
          f (fun i => (if i = 0 then (b, a) else (a, b)).2)) ∈ R at hmem
        rwa [h2] at hmem
    have hRirr : IsIrredundant (binToRel2 R) := by
      intro hred
      exact hμa ((hclaim5 hR₀'sub hR₀'subd hR₀'irr hR₀'prop hx₀ hRsub hRsubd
        (fun h => h hred) b a hbaR).mp hμb)
    have hbbR : (b, b) ∈ R := by
      by_cases hRuniv : R = Set.univ
      · exact hRuniv ▸ Set.mem_univ (b, b)
      · obtain ⟨⟨c₀, hc₀⟩, _⟩ := hclaim1 hRsub hRsubd hRirr hRuniv
        have hμc : 𝒜.connBySubuniv x₀ c₀ :=
          hclaim6 hR₀'sub hR₀'subd hR₀'irr hR₀'prop hRsub hRsubd hRirr hRuniv hx₀ hc₀
        have hμac : ¬ 𝒜.connBySubuniv a c₀ := fun h =>
          hμa (Relation.EqvGen.trans _ _ _ hμc (Relation.EqvGen.symm _ _ h))
        exact hobs_right hRsub habR (hc₀ b) hμac b
    have hbb_rg : (b, b) ∈ (𝒜.prod 𝒜).Sg (Set.range (![(a, b), (b, a)] : Fin 2 → A × A)) := by
      rw [range_pair_eq]; exact hbbR
    obtain ⟨g, hg, hgb⟩ :=
      ((𝒜.prod 𝒜).mem_sg_range_iff (by decide) ![(a, b), (b, a)] (b, b)).mp hbb_rg
    have hterm_prod : ∀ {n : ℕ} {h : (Fin n → A × A) → A × A},
        (𝒜.prod 𝒜).TermOp n h → ∃ f : (Fin n → A) → A, 𝒜.TermOp n f ∧
          ∀ ps, h ps = (f (fun i => (ps i).1), f (fun i => (ps i).2)) := by
      intro n h hh
      induction hh with
      | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ => rfl⟩
      | comp op hn gs ih =>
        choose fs hfs hfeq using ih
        refine ⟨fun x => 𝒜.interp op (fun i => fs i x), FinAlg.TermOp.comp op hn hfs, fun ps => ?_⟩
        ext <;> (change 𝒜.interp op _ = 𝒜.interp op _; congr 1; funext i; simp [hfeq i ps])
    obtain ⟨f, hf, hfeq⟩ := hterm_prod (FinAlg.mem_clone_iff.mp hg)
    have hf_mem : f ∈ 𝒜.clone.ops 2 := FinAlg.mem_clone_iff.mpr hf
    have hpair := (hfeq ![(a, b), (b, a)]).symm.trans hgb
    have hab_eq : f ![a, b] = b := by
      have h1 := congrArg Prod.fst hpair
      convert h1 using 1; congr 1; ext i; fin_cases i <;> rfl
    have hba_eq : f ![b, a] = b := by
      have h2 := congrArg Prod.snd hpair
      convert h2 using 1; congr 1; ext i; fin_cases i <;> rfl
    have haa_eq : f ![a, a] = a := by
      convert hf.idempotent hid a using 1; congr 1; funext i; fin_cases i <;> rfl
    have hbb_eq : f ![b, b] = b := by
      convert hf.idempotent hid b using 1; congr 1; funext i; fin_cases i <;> rfl
    exact isSemilatticeEdgeWitness_bot hne hf_mem haa_eq hab_eq hba_eq hbb_eq

/-! ### Corollary 4.12: The Four Types Theorem -/

/-- Any positive-arity subdirect irredundant relation pp-definable from the empty family of
relations on a nontrivial set is full (`Set.univ`). -/
theorem eq_univ_of_ppDef_empty {B : Type v} [Nontrivial B] {l : ℕ} (hl : 0 < l)
    {U : Set (Fin l → B)} (hU : PPDef (∅ : RelFamily B) l U)
    (hUsubd : IsSubdirect U) (hUirr : IsIrredundant U) : U = Set.univ := by
  have hchar : ∀ {k : ℕ} {V : Set (Fin k → B)}, PPDef (∅ : RelFamily B) k V →
      V = ∅ ∨ ∃ (eqs : Set (Fin k × Fin k)) (consts : Set (Fin k × B)),
        V = {x | (∀ p ∈ eqs, x p.1 = x p.2) ∧ (∀ p ∈ consts, x p.1 = p.2)} := by
    intro k V hV
    induction hV with
    | basic hmem => exact False.elim hmem
    | univ => exact Or.inr ⟨∅, ∅, by ext x; simp⟩
    | eq i j => exact Or.inr ⟨{(i, j)}, ∅, by ext x; simp⟩
    | const i c => exact Or.inr ⟨∅, {(i, c)}, by ext x; simp⟩
    | inter _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨e1, c1, rfl⟩
      · exact Or.inl (Set.empty_inter _)
      · rcases ih2 with rfl | ⟨e2, c2, rfl⟩
        · exact Or.inl (Set.inter_empty _)
        · refine Or.inr ⟨e1 ∪ e2, c1 ∪ c2, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
          exact ⟨fun ⟨⟨he1, hc1⟩, ⟨he2, hc2⟩⟩ =>
              ⟨fun p hp => hp.elim (he1 p) (he2 p), fun p hp => hp.elim (hc1 p) (hc2 p)⟩,
            fun ⟨he, hc⟩ =>
              ⟨⟨fun p hp => he p (Or.inl hp), fun p hp => hc p (Or.inl hp)⟩,
               ⟨fun p hp => he p (Or.inr hp), fun p hp => hc p (Or.inr hp)⟩⟩⟩
    | subst p _ ih =>
      rcases ih with rfl | ⟨e1, c1, rfl⟩
      · exact Or.inl (by ext x; simp)
      · refine Or.inr ⟨{q | ∃ r ∈ e1, q = (p r.1, p r.2)},
          {q | ∃ r ∈ c1, q = (p r.1, r.2)}, ?_⟩
        ext x; simp only [Set.mem_ofPred_eq, Function.comp_apply]
        constructor
        · rintro ⟨he, hc⟩
          exact ⟨by rintro _ ⟨r, hr, rfl⟩; exact he r hr,
            by rintro _ ⟨r, hr, rfl⟩; exact hc r hr⟩
        · rintro ⟨he, hc⟩
          exact ⟨fun r hr => he _ ⟨r, hr, rfl⟩, fun r hr => hc _ ⟨r, hr, rfl⟩⟩
    | @project l₁ l₂ S' p _ ih =>
      rcases ih with rfl | ⟨e1, c1, rfl⟩
      · exact Or.inl (by ext y; simp [mem_relProj_iff])
      · let E : Fin l₁ → Fin l₁ → Prop := Relation.EqvGen (fun i j => (i, j) ∈ e1)
        have hE_eq : ∀ x : Fin l₁ → B, (∀ q ∈ e1, x q.1 = x q.2) →
            ∀ i j, E i j → x i = x j := by
          intro x hx i j hij
          induction hij with
          | rel a b hab => exact hx (a, b) hab
          | refl _ => rfl
          | symm _ _ _ ih' => exact ih'.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        by_cases hsat : ∃ x₀ : Fin l₁ → B,
            (∀ q ∈ e1, x₀ q.1 = x₀ q.2) ∧ (∀ q ∈ c1, x₀ q.1 = q.2)
        · obtain ⟨x₀, hx₀e, hx₀c⟩ := hsat
          refine Or.inr ⟨{q | E (p q.1) (p q.2)},
            {q | ∃ i c, E (p q.1) i ∧ (i, c) ∈ c1 ∧ q.2 = c}, ?_⟩
          ext y; simp only [mem_relProj_iff]
          constructor
          · rintro ⟨x, ⟨hxe, hxc⟩, rfl⟩
            refine ⟨fun q hq => hE_eq x hxe _ _ hq, ?_⟩
            rintro q ⟨i, c, hEi, hic, hqc⟩
            rw [hqc]
            exact (hE_eq x hxe _ _ hEi).trans (hxc (i, c) hic)
          · rintro ⟨hye, hyc⟩
            classical
            let x : Fin l₁ → B := fun i =>
              if h1 : ∃ j : Fin l₂, E i (p j) then y h1.choose
              else if h2 : ∃ k c, E i k ∧ (k, c) ∈ c1 then h2.choose_spec.choose
              else x₀ i
            have hx_const : ∀ i j, E i j → x i = x j := by
              intro i j hij
              have hiff1 : (∃ r : Fin l₂, E i (p r)) ↔ (∃ r : Fin l₂, E j (p r)) :=
                ⟨fun ⟨r, hr⟩ =>
                  ⟨r, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) hr⟩,
                 fun ⟨r, hr⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hij hr⟩⟩
              have hiff2 : (∃ k c, E i k ∧ (k, c) ∈ c1) ↔ (∃ k c, E j k ∧ (k, c) ∈ c1) :=
                ⟨fun ⟨k, c, hk, hc⟩ =>
                  ⟨k, c, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) hk, hc⟩,
                 fun ⟨k, c, hk, hc⟩ => ⟨k, c, Relation.EqvGen.trans _ _ _ hij hk, hc⟩⟩
              by_cases h1 : ∃ r : Fin l₂, E i (p r)
              · have h1' : ∃ r : Fin l₂, E j (p r) := hiff1.mp h1
                simp only [x, h1, h1', ↓reduceDIte]
                exact hye (h1.choose, h1'.choose)
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1.choose_spec)
                    (Relation.EqvGen.trans _ _ _ hij h1'.choose_spec))
              · have h1' : ¬ ∃ r : Fin l₂, E j (p r) := fun h => h1 (hiff1.mpr h)
                by_cases h2 : ∃ k c, E i k ∧ (k, c) ∈ c1
                · have h2' : ∃ k c, E j k ∧ (k, c) ∈ c1 := hiff2.mp h2
                  simp only [x, h1, h1', h2, h2', ↓reduceDIte]
                  have h3 := h2.choose_spec.choose_spec
                  have h3' := h2'.choose_spec.choose_spec
                  have hx01 := (hE_eq x₀ hx₀e _ _ h3.1).trans (hx₀c _ h3.2)
                  have hx02 := (hE_eq x₀ hx₀e _ _ h3'.1).trans (hx₀c _ h3'.2)
                  exact hx01.symm.trans ((hE_eq x₀ hx₀e _ _ hij).trans hx02)
                · have h2' : ¬ ∃ k c, E j k ∧ (k, c) ∈ c1 := fun h => h2 (hiff2.mpr h)
                  simp only [x, h1, h1', h2, h2', ↓reduceDIte]
                  exact hE_eq x₀ hx₀e _ _ hij
            refine ⟨x, ⟨fun q hq => hx_const _ _ (Relation.EqvGen.rel _ _ hq),
              fun q hq => ?_⟩, funext fun r => ?_⟩
            · by_cases h1 : ∃ j : Fin l₂, E q.1 (p j)
              · simp only [x, h1, ↓reduceDIte]
                exact hyc (h1.choose, q.2)
                  ⟨q.1, q.2, Relation.EqvGen.symm _ _ h1.choose_spec, hq, rfl⟩
              · have h2 : ∃ k c, E q.1 k ∧ (k, c) ∈ c1 :=
                  ⟨q.1, q.2, Relation.EqvGen.refl _, hq⟩
                simp only [x, h1, h2, ↓reduceDIte]
                have h3 := h2.choose_spec.choose_spec
                exact ((hE_eq x₀ hx₀e _ _ h3.1).trans (hx₀c _ h3.2)).symm.trans (hx₀c q hq)
            · have h1 : ∃ j : Fin l₂, E (p r) (p j) := ⟨r, Relation.EqvGen.refl _⟩
              change x (p r) = y r
              simp only [x, h1, ↓reduceDIte]
              exact hye (h1.choose, r) (Relation.EqvGen.symm _ _ h1.choose_spec)
        · refine Or.inl ?_
          ext y; simp only [mem_relProj_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, hx, _⟩; exact hsat ⟨x, hx⟩
  rcases hchar hU with rfl | ⟨eqs, consts, rfl⟩
  · exfalso
    obtain ⟨b₁, _, _⟩ := ‹Nontrivial B›
    obtain ⟨_, hx, _⟩ := hUsubd ⟨0, hl⟩ b₁
    exact hx
  · ext x
    simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · by_cases hpe : p.1 = p.2
      · rw [hpe]
      · exfalso; apply hUirr; refine ⟨p.1, p.2, hpe, Equiv.refl B, fun a b => ?_⟩
        constructor
        · rintro ⟨w, ⟨hwe, _⟩, hw1, hw2⟩
          exact hw2.symm.trans ((hwe p hp).symm.trans hw1)
        · intro hab
          rw [hab]
          obtain ⟨w, hw, hw1⟩ := hUsubd p.1 a
          exact ⟨w, hw, hw1, (hw.1 p hp).symm.trans hw1⟩
    · exfalso
      obtain ⟨b₁, b₂, hbne⟩ := ‹Nontrivial B›
      have hex : ∃ c : B, c ≠ p.2 := by
        by_cases h : b₁ = p.2
        · exact ⟨b₂, fun h' => hbne (h.trans h'.symm)⟩
        · exact ⟨b₁, h⟩
      obtain ⟨c, hc⟩ := hex
      obtain ⟨w, ⟨_, hwc⟩, hwp⟩ := hUsubd p.1 c
      exact hc (hwp.symm.trans (hwc p hp))

/-- Corollary 4.12 (`cor:4types`, The Four Types Theorem): every finite nontrivial idempotent
algebra either (a) has a nontrivial 2-absorbing subuniverse, (b) has a nontrivial center (which is
a Taylor center when `𝒜` is Taylor), (c) has a proper abelian quotient, or (d) has a proper
polynomially complete quotient. -/
theorem cor_4types {σ : AlgSignature.{u}} {A : Type v} [Finite A] [Nontrivial A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    (∃ B : Set A, IsNontrivial B ∧ 𝒜.Absorbs 2 B) ∨
    (∃ B : Set A, IsNontrivial B ∧ 𝒜.IsCenter B ∧ (𝒜.IsTaylor → 𝒜.IsTaylorCenter B)) ∨
    (∃ α : 𝒜.Congruence, α.IsProper ∧ (𝒜.quotient α).IsAbelian) ∨
    (∃ α : 𝒜.Congruence, α.IsProper ∧ (𝒜.quotient α).IsPolynomiallyComplete) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₀, b₀, hab₀⟩ := ‹Nontrivial A›
  obtain ⟨α, _, hαmax⟩ := 𝒜.exists_maximal_congruence (FinAlg.Congruence.bot 𝒜)
    (bot_isProper_of_ne 𝒜 hab₀)
  let B := Quotient α.toSetoid
  let ℬ := 𝒜.quotient α
  have hℬsimple : ℬ.IsSimple := 𝒜.quotient_isSimple_of_isMaximal hαmax
  have hℬid : ℬ.IsIdempotent := 𝒜.quotient_idempotent hid α
  let q : 𝒜.Hom ℬ := 𝒜.quotientHom α
  have hq_surj : Function.Surjective q.toFun := Quotient.mk_surjective
  have hq_term : ∀ {n : ℕ} {f : (Fin n → B) → B}, ℬ.TermOp n f →
      ∃ g : (Fin n → A) → A, 𝒜.TermOp n g ∧ ∀ x, q.toFun (g x) = f (q.toFun ∘ x) := by
    intro n f hf
    induction hf with
    | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ => rfl⟩
    | comp op hn hs ih =>
      choose gs hgs hgeq using ih
      refine ⟨fun x => 𝒜.interp op (fun i => gs i x), FinAlg.TermOp.comp op hn hgs, fun x => ?_⟩
      rw [q.map_interp]
      congr 1; funext i; exact hgeq i x
  by_cases hno : ∀ (m : ℕ) (R : Set (Fin m → B)), 0 < m → ℬ.IsSubpower R →
      IsSubdirect R → IsIrredundant R → ¬ IsProper R
  · exact Or.inr (Or.inr (Or.inr
      ⟨α, hαmax.1, isPolynomiallyComplete_of_no_proper_irredundant_subdirect hno⟩))
  · push Not at hno
    obtain ⟨m, R, hmpos, hRsub, hRsubd, hRirr, hRprop⟩ := hno
    rcases thm_subdirect hmpos hRsubd hRirr hRprop with
        ⟨R', hR'pp, hR'subd, hR'irr, hR'prop⟩ | ⟨k, Ts, hTs, hTppR, hRppT⟩
    · have hR'sub : ℬ.IsSubpower R' :=
        PPDef.isSubpower hℬid (fun T hT => by rcases hT with rfl; exact hRsub) hR'pp
      have hR'2subd : IsSubdirect₂ (rel2ToBin R') := by
        constructor
        · intro x; obtain ⟨w, hw, hw0⟩ := hR'subd 0 x
          refine ⟨w 1, ?_⟩
          change ![x, w 1] ∈ R'
          have : ![x, w 1] = w := by ext i; fin_cases i <;> first | exact hw0.symm | rfl
          rwa [this]
        · intro y; obtain ⟨w, hw, hw1⟩ := hR'subd 1 y
          refine ⟨w 0, ?_⟩
          change ![w 0, y] ∈ R'
          have : ![w 0, y] = w := by ext i; fin_cases i <;> first | rfl | exact hw1.symm
          rwa [this]
      have hlink : IsLinked (rel2ToBin R') :=
        isLinked_of_simple_irredundant hℬsimple
          ((isSubpower_binToRel2_iff ℬ _).mp (by simpa using hR'sub))
          hR'2subd (by simpa using hR'irr)
      have hR'2prop : rel2ToBin R' ≠ Set.univ := by
        intro hall; apply hR'prop; ext w
        simp only [Set.mem_univ, iff_true]
        have h : (w 0, w 1) ∈ rel2ToBin R' := hall ▸ Set.mem_univ (w 0, w 1)
        have heq : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
        rwa [mem_rel2ToBin_iff, heq] at h
      have : Nontrivial B := hℬsimple.1
      have : Nonempty B := inferInstance
      obtain ⟨S, hSpp, hSsubd, hSprop, hScent, _⟩ :=
        prop_center hR'2subd hR'2prop hlink
      have hSleft : IsLeftCentral S := hScent.1
      have hSsub_pow : ℬ.IsSubpower (binToRel2 S) :=
        PPDef.isSubpower hℬid (fun T hT => by
          rcases hT with rfl
          simpa using hR'sub) hSpp
      have hSsub : (ℬ.prod ℬ).IsSubuniverse S := fun op ps hps =>
        hSsub_pow op (fun i => ![((ps i).1), ((ps i).2)]) hps
      by_cases hℬabs2 : ∃ D : Set B, IsNontrivial D ∧ ℬ.Absorbs 2 D
      · obtain ⟨D, ⟨⟨d₁, hd₁⟩, hDprop⟩, hDsub, ⟨f, hf, hfabs⟩⟩ := hℬabs2
        let D' : Set A := q.toFun ⁻¹' D
        have hD'ne : D'.Nonempty := by
          obtain ⟨a₁, ha₁⟩ := hq_surj d₁; exact ⟨a₁, by simpa [D', ha₁] using hd₁⟩
        have hD'prop : IsProper D' := by
          intro hall; apply hDprop; ext y; simp only [Set.mem_univ, iff_true]
          obtain ⟨x, rfl⟩ := hq_surj y
          have hx : x ∈ D' := hall ▸ Set.mem_univ x
          exact hx
        have hD'sub : 𝒜.IsSubuniverse D' := by
          intro op xs hxs
          change q.toFun (𝒜.interp op xs) ∈ D
          rw [q.map_interp]; exact hDsub op (fun i => q.toFun (xs i)) hxs
        obtain ⟨g, hg, hgeq⟩ := hq_term (FinAlg.mem_clone_iff.mp hf)
        refine Or.inl ⟨D', ⟨hD'ne, hD'prop⟩, hD'sub, g, FinAlg.mem_clone_iff.mpr hg,
          fun xs hxs => ?_⟩
        change q.toFun (g xs) ∈ D
        rw [hgeq]; exact hfabs (q.toFun ∘ xs) (fun i j hij => hxs i j hij)
      · push Not at hℬabs2
        let B₀ : Set B := leftCenter S
        have hB₀ne : B₀.Nonempty := hSleft
        have hB₀prop : IsProper B₀ := by
          intro hall; apply hSprop; ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
          have hx : x ∈ B₀ := hall ▸ Set.mem_univ x
          exact hx y
        let B₁ : Set A := q.toFun ⁻¹' B₀
        have hB₁ne : B₁.Nonempty := by
          obtain ⟨b₀, hb₀⟩ := hB₀ne; obtain ⟨a₀, ha₀⟩ := hq_surj b₀
          exact ⟨a₀, by simpa [B₁, ha₀] using hb₀⟩
        have hB₁prop : IsProper B₁ := by
          intro hall; apply hB₀prop; ext y; simp only [Set.mem_univ, iff_true]
          obtain ⟨x, rfl⟩ := hq_surj y
          have hx : x ∈ B₁ := hall ▸ Set.mem_univ x
          exact hx
        let Rlift : Set (A × B) := {p | (q.toFun p.1, p.2) ∈ S}
        have hRlift_sub : (𝒜.prod ℬ).IsSubuniverse Rlift := by
          intro op ps hps
          change (q.toFun (𝒜.interp op (fun i => (ps i).1)), ℬ.interp op (fun i => (ps i).2)) ∈ S
          rw [q.map_interp]
          exact hSsub op (fun i => (q.toFun (ps i).1, (ps i).2)) hps
        have hRlift_subd : IsSubdirect₂ Rlift := by
          constructor
          · intro a; obtain ⟨y, hy⟩ := hSsubd.1 (q.toFun a); exact ⟨y, hy⟩
          · intro y; obtain ⟨x, hx⟩ := hSsubd.2 y; obtain ⟨a, rfl⟩ := hq_surj x; exact ⟨a, hx⟩
        have hB₁eq : B₁ = leftCenter Rlift := by ext a; rfl
        have hno2 : ∀ D : Set B, ℬ.Absorbs 2 D → ¬ IsNontrivial D :=
          fun D hD hnt => hℬabs2 D hnt hD
        refine Or.inr (Or.inl ⟨B₁, ⟨hB₁ne, hB₁prop⟩,
          ⟨B, inferInstance, inferInstance, ℬ, Rlift, hℬid, hno2, hRlift_sub, hRlift_subd, hB₁eq⟩,
          fun hT => ⟨B, inferInstance, inferInstance, ℬ, Rlift, hℬid,
            hT.quotient α, hno2, hRlift_sub, hRlift_subd, hB₁eq⟩⟩)
    · have : Nontrivial B := hℬsimple.1
      have : Nonempty B := inferInstance
      have hkpos : 0 < k := by
        by_contra hk0
        have hkzero : k = 0 := by omega
        subst hkzero
        have : Nontrivial B := hℬsimple.1
        have hemp : Set.range (fun i : Fin 0 => (⟨3, Ts i⟩ : Σ r, Set (Fin r → B))) = ∅ := by
          ext ⟨_, _⟩; simp
        have hpp0 : PPDef (∅ : RelFamily B) m R := hemp ▸ hRppT ⟨m, R⟩ (Set.mem_singleton _)
        exact hRprop (eq_univ_of_ppDef_empty hmpos hpp0 hRsubd hRirr)
      have hT0sub : ℬ.IsSubpower (Ts ⟨0, hkpos⟩) :=
        PPDef.isSubpower hℬid (fun T hT => by rcases hT with rfl; exact hRsub)
          (hTppR ⟨3, Ts ⟨0, hkpos⟩⟩ ⟨⟨0, hkpos⟩, rfl⟩)
      exact Or.inr (Or.inr (Or.inl
        ⟨α, hαmax.1, prop_impliesAbelian hT0sub (hTs ⟨0, hkpos⟩).2⟩))

end Papers.arxiv_2104_11808
