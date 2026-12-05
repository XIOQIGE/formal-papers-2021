module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01209.FourCycleCriterion
public import Papers.arxiv_2108_01209.ResidueObstructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Single `(1, C₄)` One-Factorizations from Horton Starters

This module formalizes the positive Section 2 results of `arXiv:2108.01209v1` (*On $(1,C_4)$
one-factorization and two orthogonal $(2,C_4)$ one-factorization of complete graphs* by Adrián
Vázquez-Ávila) under standard Lean axioms, using the shared alternating `4`-cycle counting API
from `FourCycleCriterion` and the finite-field residue obstructions from `ResidueObstructions`
(the complementary `q = 11` / `K₁₂` obstruction is formalized in `ElevenObstruction`):

1. Theorem 2.4 (`hortonFactor_isLCk_one_four_of_cubic`) and Example 1 (`F₁₉`, `β = 8`): when
   `|F| ≡ 3 (mod 8)`, `|F| ≥ 11`, and `β ∈ NQR(F) \ {-1}` satisfies `β² - β + 1 = 0`, the Horton
   `1`-factorization `F(S_β)` is `(1, C₄)`, with unique `C₄` vertex set `{∞, 0, 4, 13}` in
   `F₀ ⊔ F₄` over `F₁₉`.
2. Lemma 2.5 (`hortonFactor_isLCk_one_four_of_mem_hortonM1Set`) and Example 2 (`F₅₉`, `β = 32`):
   when `|F| ≡ 11 (mod 24)` and `β ∈ M₁(F)` (`β ∈ NQR(F) \ {-1}`, `β - 1 ∈ NQR(F)`,
   `β² + 1 ∈ QR(F)`), `F(S_β)` is `(1, C₄)`, with unique `C₄` vertex set `{5, 31, 36, 42}` in
   `F₀ ⊔ F₄` over `F₅₉`.
3. Repaired Theorem 1.4 / 2.7 (`exists_isLCkOneFactorization_one_four`,
   `exists_isLCkOneFactorization_one_four_of_ne_eleven`): every finite field `F` with
   `|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `|F| ≥ 59` (equivalently `|F| ≠ 11`) admits a
   `(1, C₄)` `1`-factorization of `K_{|F| + 1}`.

## Main declarations

* `Papers.arxiv_2108_01209.hortonFactor_isLCk_one_four_of_cubic`: Theorem 2.4.
* `Papers.arxiv_2108_01209.hortonFactor_isLCk_one_four_of_mem_hortonM1Set`: Lemma 2.5.
* `Papers.arxiv_2108_01209.exists_isLCkOneFactorization_one_four`,
  `Papers.arxiv_2108_01209.exists_isLCkOneFactorization_one_four_of_ne_eleven`: repaired
  Theorem 1.4 / 2.7.
* `Papers.arxiv_2108_01209.example_nineteen_isLCk_one_four`,
  `Papers.arxiv_2108_01209.example_nineteen_unique_c4_verts`: Example 1 (`F₁₉`, `β = 8`).
* `Papers.arxiv_2108_01209.example_fifty_nine_isLCk_one_four`,
  `Papers.arxiv_2108_01209.example_fifty_nine_unique_c4_verts`: Example 2 (`F₅₉`, `β = 32`).

## Source correspondence

* Section 2, Theorem 2.4 — `hortonFactor_isLCk_one_four_of_cubic`.
* Section 2, Example 1 — `example_nineteen_isLCk_one_four`, `example_nineteen_unique_c4_verts`.
* Section 2, Lemma 2.5 — `hortonFactor_isLCk_one_four_of_mem_hortonM1Set`.
* Section 2, Example 2 — `example_fifty_nine_isLCk_one_four`,
  `example_fifty_nine_unique_c4_verts`.
* Section 1 & 2, Theorem 1.4 / Theorem 2.7 —
  `exists_isLCkOneFactorization_one_four`, `exists_isLCkOneFactorization_one_four_of_ne_eleven`
  (see `ElevenObstruction` for the `q = 11` obstruction refuting the unrestricted statement).

## Formalization Notes

* In `arXiv:2108.01209v1`, Theorem 1.4 and Theorem 2.7 claim existence of a `(1, C₄)`
  one-factorization of `K_{q + 1}` for all prime powers `q ≡ 3 (mod 8)` with `q ≡ -1 (mod 12)`
  (`q ≡ 11 (mod 24)`). At `q = 11`, no `(1, C₄)` `1`-factorization of `K₁₂` exists at all (proved
  in `ElevenObstruction`). The Horton construction succeeds sharply for every finite field with
  `|F| ≡ 11 (mod 24)` and `|F| ≥ 59` (equivalently `|F| ≠ 11`,
  `exists_isLCkOneFactorization_one_four`).
-/

public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### 1. Alternating `4`-Cycles in Horton `1`-Factorizations: Theorem 2.4 and Lemma 2.5 -/

section HortonFourCycles

variable {F : Type*} [Field F] [Fintype F]

/-- Every alternating `4`-cycle in `F₀ ⊔ Fᵢ` either contains `none` (`∞`) or contains an element
`some a` with `a ∈ QR(F)`. -/
private lemma hortonFactor_altFourCycle_exists_qr
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {i : F} {v₀ : Option F}
    (hv : IsAltFourCycle ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0)
      ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i) v₀) :
    none ∈ ({v₀,
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 v₀,
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i
        ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 v₀),
      (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0
        ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i
          ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 v₀))} : Set (Option F))
    ∨
    ∃ a : F, a ∈ qrSet F ∧
      IsAltFourCycle ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0)
        ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i) (some a) ∧
      v₀ ∈ ({some a,
        (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 (some a),
        (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i
          ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 (some a)),
        (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0
          ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner i
            ((hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1.factorPartner 0 (some a)))} :
          Set (Option F)) := by
  classical
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  set σ₀ := hS.factorPartner 0
  set σᵢ := hS.factorPartner i
  obtain ⟨h1, _, _, _⟩ := isAltFourCycle_orbit_mem (hS.isOneFactor_factorPartner 0)
    (hS.isOneFactor_factorPartner i) hv
  by_cases hnone : none ∈ ({v₀, σ₀ v₀, σᵢ (σ₀ v₀), σ₀ (σᵢ (σ₀ v₀))} : Set (Option F))
  · exact Or.inl hnone
  · right
    have hcases : ∀ w : Option F, w ≠ none → (∃ x : F, w = some x) := by
      intro w hw; cases w with
      | none => exact (hw rfl).elim
      | some x => exact ⟨x, rfl⟩
    have hv0_ne : v₀ ≠ none := fun h ↦ hnone (Or.inl h.symm)
    have hv1_ne : σ₀ v₀ ≠ none := fun h ↦ hnone (Or.inr (Or.inl h.symm))
    obtain ⟨x₀, hx₀⟩ := hcases v₀ hv0_ne
    obtain ⟨x₁, hx₁⟩ := hcases (σ₀ v₀) hv1_ne
    have hx₀_ne0 : x₀ ≠ 0 := by
      rintro rfl
      rw [hx₀] at hx₁
      dsimp only [σ₀] at hx₁
      rw [IsGroupStarter.factorPartner_some_self] at hx₁
      cases hx₁
    have hx₁_eq : x₁ = hS.partner x₀ := by
      have htmp : some x₁ = hS.factorPartner 0 (some x₀) := by rw [← hx₀, ← hx₁]
      rw [IsGroupStarter.factorPartner_some_of_ne _ hx₀_ne0, sub_zero, add_zero,
        Option.some.injEq] at htmp
      exact htmp
    have hxmem : x₀ ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hx₀_ne0
    rcases hxmem with hxqr | hxnqr
    · refine ⟨x₀, hxqr, hx₀ ▸ hv, ?_⟩; rw [hx₀]; exact Or.inl rfl
    · have hx₁qr : x₁ ∈ qrSet F := by
        rw [hx₁_eq, hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hxnqr]
        exact nqrSet_mul_nqrSet hxnqr (nqrSet_inv hβ)
      refine ⟨x₁, hx₁qr, hx₁ ▸ h1, ?_⟩
      have h0 : σ₀ (some x₁) = some x₀ := by
        calc σ₀ (some x₁) = σ₀ (σ₀ v₀) := by rw [hx₁]
          _ = v₀ := (hS.isOneFactor_factorPartner 0).1 _
          _ = some x₀ := hx₀
      rw [h0]; exact Or.inr (Or.inl hx₀)

/-- Sign-labeled (`t₁, t₂, t₃ ∈ {-1, 1}`) characterization of an alternating `4`-cycle
`some a` (`a ∈ QR(F)`) in `F₀ ⊔ Fᵢ` that avoids `∞` (`none`). -/
private lemma hortonFactor_altFourCycle_some_qr_avoid_none_iff
    (hq4 : Fintype.card F % 4 = 3) (hq3 : Fintype.card F ≠ 3)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1)
    {i a : F} (ha : a ∈ qrSet F) :
    let hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
    (IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) (some a) ∧
      none ∉ ({some a, hS.factorPartner 0 (some a),
        hS.factorPartner i (hS.factorPartner 0 (some a)),
        hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a)))} :
          Set (Option F))) ↔
      ∃ t₁ t₂ t₃ : ℤ, (t₁ = 1 ∨ t₁ = -1) ∧ (t₂ = 1 ∨ t₂ = -1) ∧ (t₃ = 1 ∨ t₃ = -1) ∧
        a * β ≠ i ∧ a ≠ i ∧ (a - i) * β ^ t₂ + i ≠ 0 ∧
        (t₁ = 1 ↔ a * β - i ∈ qrSet F) ∧
        (t₂ = 1 ↔ a - i ∈ qrSet F) ∧
        (t₃ = 1 ↔ (a - i) * β ^ t₂ + i ∈ qrSet F) ∧
        ((a - i) * β ^ t₂ + i) * β ^ t₃ = (a * β - i) * β ^ t₁ + i ∧
        some (a * β) ≠ hS.factorPartner i (some a) := by
  classical
  intro hS
  have ha0 : a ≠ 0 := ha.1
  have hstep0 : hS.factorPartner 0 (some a) = some (a * β) := by
    rw [IsGroupStarter.factorPartner_some_of_ne _ ha0, sub_zero, add_zero,
      hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 ha]
  have hpow1 : (β : F) ^ (1 : ℤ) = β := zpow_one β
  have hpowm1 : (β : F) ^ (-1 : ℤ) = β⁻¹ := zpow_neg_one β
  have hsign_mem : ∀ x : F, x ≠ 0 →
      ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ (t = 1 ↔ x ∈ qrSet F) ∧
        hS.partner x = x * β ^ t := by
    intro x hx0
    have hx : x ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hx0
    rcases hx with hqr | hnqr
    · exact ⟨1, Or.inl rfl, ⟨fun _ ↦ hqr, fun _ ↦ rfl⟩,
        by rw [hpow1, hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 hqr]⟩
    · exact ⟨-1, Or.inr rfl,
        ⟨fun h ↦ by norm_num at h,
          fun h ↦ False.elim (disjoint_qrSet_nqrSet.notMem_of_mem_left h hnqr)⟩,
        by rw [hpowm1, hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hnqr]⟩
  constructor
  · rintro ⟨hcyc_all, hno_none⟩
    rcases isAltFourCycle_iff.mp hcyc_all with ⟨hne, hcyc⟩
    have hno2 : hS.factorPartner i (hS.factorPartner 0 (some a)) ≠ none :=
      fun h ↦ hno_none (Or.inr (Or.inr (Or.inl h.symm)))
    have hno3 : hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a))) ≠ none :=
      fun h ↦ hno_none (Or.inr (Or.inr (Or.inr h.symm)))
    have hab_ne_i : a * β ≠ i := by
      intro heq
      apply hno2; rw [hstep0, heq, IsGroupStarter.factorPartner_some_self]
    have ha_ne_i : a ≠ i := by
      intro heq
      have hnone : hS.factorPartner i (some a) = none := by
        rw [heq, IsGroupStarter.factorPartner_some_self]
      have h1 := congrArg (hS.factorPartner i) hcyc
      rw [(hS.isOneFactor_factorPartner i).1, hnone] at h1
      exact hno3 h1
    obtain ⟨t₁, ht₁, hqr₁, hp₁⟩ := hsign_mem (a * β - i) (sub_ne_zero.mpr hab_ne_i)
    obtain ⟨t₂, ht₂, hqr₂, hp₂⟩ := hsign_mem (a - i) (sub_ne_zero.mpr ha_ne_i)
    have hstep1 : hS.factorPartner i (some (a * β)) =
        some ((a * β - i) * β ^ t₁ + i) := by
      rw [IsGroupStarter.factorPartner_some_of_ne _ hab_ne_i, hp₁]
    have hstep_back : hS.factorPartner i (some a) =
        some ((a - i) * β ^ t₂ + i) := by
      rw [IsGroupStarter.factorPartner_some_of_ne _ ha_ne_i, hp₂]
    have hmid_eq : hS.factorPartner 0 (some ((a - i) * β ^ t₂ + i)) =
        some ((a * β - i) * β ^ t₁ + i) := by
      have h1 := congrArg (hS.factorPartner i) hcyc
      rw [(hS.isOneFactor_factorPartner i).1, hstep0, hstep1, hstep_back] at h1
      have h2 := congrArg (hS.factorPartner 0) h1.symm
      rwa [(hS.isOneFactor_factorPartner 0).1] at h2
    have hmid_ne0 : (a - i) * β ^ t₂ + i ≠ 0 := by
      intro h0
      rw [h0, IsGroupStarter.factorPartner_some_self] at hmid_eq
      cases hmid_eq
    obtain ⟨t₃, ht₃, hqr₃, hp₃⟩ := hsign_mem ((a - i) * β ^ t₂ + i) hmid_ne0
    rw [IsGroupStarter.factorPartner_some_of_ne _ hmid_ne0, sub_zero, add_zero, hp₃,
      Option.some.injEq] at hmid_eq
    refine ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hab_ne_i, ha_ne_i, hmid_ne0, hqr₁, hqr₂, hqr₃, hmid_eq, ?_⟩
    rwa [← hstep0]
  · rintro ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hab_ne_i, ha_ne_i, hmid_ne0, hqr₁, hqr₂, hqr₃, heq_cyc,
      hne_step⟩
    have hp_val : ∀ (x : F) (hx : x ≠ 0) (t : ℤ), (t = 1 ∨ t = -1) → (t = 1 ↔ x ∈ qrSet F) →
        hS.partner x = x * β ^ t := by
      intro x hx t ht hqr
      rcases ht with rfl | rfl
      · rw [hpow1, hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 (hqr.mp rfl)]
      · have hnx : x ∈ nqrSet F := by
          have hmem : x ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hx
          exact hmem.resolve_left fun h ↦ by have := hqr.mpr h; norm_num at this
        rw [hpowm1, hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 hnx]
    have hp₁ := hp_val (a * β - i) (sub_ne_zero.mpr hab_ne_i) t₁ ht₁ hqr₁
    have hp₂ := hp_val (a - i) (sub_ne_zero.mpr ha_ne_i) t₂ ht₂ hqr₂
    have hp₃ := hp_val ((a - i) * β ^ t₂ + i) hmid_ne0 t₃ ht₃ hqr₃
    have hstep1 : hS.factorPartner i (some (a * β)) =
        some ((a * β - i) * β ^ t₁ + i) := by
      rw [IsGroupStarter.factorPartner_some_of_ne _ hab_ne_i, hp₁]
    have hstep_back : hS.factorPartner i (some a) =
        some ((a - i) * β ^ t₂ + i) := by
      rw [IsGroupStarter.factorPartner_some_of_ne _ ha_ne_i, hp₂]
    have hstep_mid : hS.factorPartner 0 (some ((a - i) * β ^ t₂ + i)) =
        some ((a * β - i) * β ^ t₁ + i) := by
      rw [IsGroupStarter.factorPartner_some_of_ne _ hmid_ne0, sub_zero, add_zero, hp₃, heq_cyc]
    have hstep2 : hS.factorPartner 0 (some ((a * β - i) * β ^ t₁ + i)) =
        some ((a - i) * β ^ t₂ + i) := by
      calc hS.factorPartner 0 (some ((a * β - i) * β ^ t₁ + i))
          = hS.factorPartner 0 (hS.factorPartner 0 (some ((a - i) * β ^ t₂ + i))) := by
            rw [hstep_mid]
        _ = some ((a - i) * β ^ t₂ + i) := (hS.isOneFactor_factorPartner 0).1 _
    have hstep3 : hS.factorPartner i (some ((a - i) * β ^ t₂ + i)) = some a := by
      calc hS.factorPartner i (some ((a - i) * β ^ t₂ + i))
          = hS.factorPartner i (hS.factorPartner i (some a)) := by rw [hstep_back]
        _ = some a := (hS.isOneFactor_factorPartner i).1 _
    refine ⟨isAltFourCycle_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rwa [hstep0]
    · rw [hstep0, hstep1, hstep2, hstep3]
    · rw [hstep0, hstep1, hstep2]
      simp

/-- Sign-elimination identity for alternating `4`-cycles avoiding `∞`: if `(t₁, t₂, t₃) ∈ {±1}³`
solves `((a - i) * β ^ t₂ + i) * β ^ t₃ = (a * β - i) * β ^ t₁ + i`, then
`t₁ + 1 ≠ t₂ + t₃` (provided `β ∈ NQR(F)`, `i ≠ 0`, and `|F| ≡ 3 (mod 4)`). -/
private lemma hortonFactor_sign_sum_ne
    (hq4 : Fintype.card F % 4 = 3)
    {β i a : F} (hβ : β ∈ nqrSet F) (hi0 : i ≠ 0)
    {t₁ t₂ t₃ : ℤ} (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) (ht₃ : t₃ = 1 ∨ t₃ = -1)
    (heq : ((a - i) * β ^ t₂ + i) * β ^ t₃ = (a * β - i) * β ^ t₁ + i) :
    t₁ + 1 ≠ t₂ + t₃ := by
  intro hsum
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have hβ_ne1 : β ≠ 1 := fun h ↦ hβ (h ▸ IsSquare.one)
  have hpow : β ^ (t₁ + 1) = β ^ (t₂ + t₃) := by rw [hsum]
  have hid : a * (β ^ (t₁ + 1) - β ^ (t₂ + t₃)) +
      i * (β ^ (t₂ + t₃) - β ^ t₃ - β ^ t₁ + 1) = 0 := by
    have h1 : ((a - i) * β ^ t₂ + i) * β ^ t₃ =
        a * β ^ (t₂ + t₃) - i * β ^ (t₂ + t₃) + i * β ^ t₃ := by
      rw [add_mul, sub_mul, sub_mul, mul_assoc, mul_assoc, ← zpow_add₀ hβ0]
    have h2 : (a * β - i) * β ^ t₁ + i =
        a * β ^ (t₁ + 1) - i * β ^ t₁ + i := by
      rw [sub_mul, mul_assoc, ← zpow_one_add₀ hβ0, add_comm 1 t₁]
    linear_combination h1 - h2 - heq
  rw [hpow, sub_self, mul_zero, zero_add] at hid
  have hcoeff : β ^ (t₂ + t₃) - β ^ t₃ - β ^ t₁ + 1 = 0 := (mul_eq_zero.mp hid).resolve_left hi0
  have hcoeff' : β ^ (t₁ + 1) - β ^ t₃ - β ^ t₁ + 1 = 0 := by rwa [hsum]
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl <;>
    simp only [Int.reduceAdd, Int.reduceNeg, zpow_one, zpow_zero, zpow_neg_one, zpow_two]
      at hsum hcoeff'
  · exact hβ_ne1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hcoeff')))
  · norm_num at hsum
  · norm_num at hsum
  · norm_num at hsum
  · norm_num at hsum
  · have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_card_mod_four_eq_three hq4)
    have hmul : 2 * (β - 1) = 0 := by
      calc 2 * (β - 1) = 2 * β - 2 * (β⁻¹ * β) := by rw [inv_mul_cancel₀ hβ0, mul_one]; ring
        _ = (1 - β⁻¹ - β⁻¹ + 1) * β := by ring
        _ = 0 := by rw [hcoeff', zero_mul]
    exact hβ_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2))
  · have hmul : (β - 1) ^ 2 = 0 := by
      calc (β - 1) ^ 2 = β ^ 2 - 2 * β + β⁻¹ * β := by rw [inv_mul_cancel₀ hβ0]; ring
        _ = -(1 - β - β⁻¹ + 1) * β := by ring
        _ = 0 := by rw [hcoeff']; ring
    exact hβ_ne1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hmul))
  · norm_num at hsum

/-- Elimination of all five candidate sign triples `(t₁, t₂, t₃) ∈ {±1}³` with `t₁ + 1 ≠ t₂ + t₃`
when `|F| ≡ 3 (mod 8)` and `β² - β + 1 = 0`: no alternating `4`-cycle avoids `∞`. -/
private lemma hortonFactor_no_avoid_none_of_cubic
    (hq8 : Fintype.card F % 8 = 3)
    {β i a : F} (hβ : β ∈ nqrSet F) (hcubic : β ^ 2 - β + 1 = 0)
    (hi : i ∈ qrSet F) (ha : a ∈ qrSet F)
    {t₁ t₂ t₃ : ℤ} (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) (ht₃ : t₃ = 1 ∨ t₃ = -1)
    (hqr₁ : t₁ = 1 ↔ a * β - i ∈ qrSet F)
    (hqr₂ : t₂ = 1 ↔ a - i ∈ qrSet F)
    (hqr₃ : t₃ = 1 ↔ (a - i) * β ^ t₂ + i ∈ qrSet F)
    (heq : ((a - i) * β ^ t₂ + i) * β ^ t₃ = (a * β - i) * β ^ t₁ + i) :
    False := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have h2nqr : (2 : F) ∈ nqrSet F := not_isSquare_two_of_card_mod_eight_eq_three hq8
  have h2ne0 : (2 : F) ≠ 0 := nqrSet_ne_zero h2nqr
  have hm1_nqr : (-1 : F) ∈ nqrSet F := neg_one_mem_nqrSet_iff.mpr hq4
  have hsum_ne : t₁ + 1 ≠ t₂ + t₃ :=
    hortonFactor_sign_sum_ne hq4 hβ hi.1 ht₁ ht₂ ht₃ heq
  have hsub1_qr : β - 1 ∈ qrSet F := by
    have hsq : β - 1 = β ^ 2 := by linear_combination -hcubic
    rw [hsq]; exact ⟨pow_ne_zero 2 hβ0, ⟨β, sq β⟩⟩
  have hsub1_ne0 : β - 1 ≠ 0 := hsub1_qr.1
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl
  · exact hsum_ne rfl
  · simp only [zpow_one, zpow_neg_one] at heq
    have h1 : (a - i) * β + i = ((a * β - i) * β + i) * β := by
      calc (a - i) * β + i = (((a - i) * β + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β + i) * β := by rw [heq]
    have hfac : β * ((a * β - i) - 2 * (a - i)) = 0 := by
      linear_combination -h1 + (-a * β + i) * hcubic
    have hmul : a * β - i = 2 * (a - i) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hβ0)
    have hL : a * β - i ∈ qrSet F := hqr₁.mp rfl
    have hR : 2 * (a - i) ∈ nqrSet F := nqrSet_mul_qrSet h2nqr (hqr₂.mp rfl)
    exact disjoint_qrSet_nqrSet.notMem_of_mem_left hL (hmul ▸ hR)
  · simp only [zpow_one, zpow_neg_one] at heq hqr₂
    have h1 : (a - i) + i * β = (a * β - i) * β + i := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (a * β - i) * β + i := heq
    have h2i_eq : (β - 1) * (2 * i - a * (β + 1)) = 0 := by linear_combination h1
    have h2i : 2 * i = a * (β + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2i_eq).resolve_left hsub1_ne0)
    have hami : a - i = (-1) * (2 : F)⁻¹ * a * β ^ 2 := by
      have hinv2 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2ne0
      have hlin : 2 * (a - i) = -a * β ^ 2 := by linear_combination -h2i + a * hcubic
      calc a - i = (2 * (a - i)) * 2⁻¹ := by rw [mul_right_comm, hinv2, one_mul]
        _ = (-a * β ^ 2) * 2⁻¹ := by rw [hlin]
        _ = (-1) * (2 : F)⁻¹ * a * β ^ 2 := by ring
    have hami_qr : a - i ∈ qrSet F := by
      rw [hami]
      exact qrSet_mul_qrSet
        (qrSet_mul_qrSet (nqrSet_mul_nqrSet hm1_nqr (nqrSet_inv h2nqr)) ha)
        ⟨pow_ne_zero 2 hβ0, ⟨β, sq β⟩⟩
    have : (-1 : ℤ) = 1 := hqr₂.mpr hami_qr
    norm_num at this
  · simp only [zpow_one, zpow_neg_one] at heq hqr₂
    have h1 : (a - i) * β⁻¹ + i = ((a * β - i) * β + i) * β := by
      calc (a - i) * β⁻¹ + i = (((a - i) * β⁻¹ + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β + i) * β := by rw [heq]
    have h4 : (a - i) + i * β = (a * β - i) * β ^ 3 + i * β ^ 2 := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (((a * β - i) * β + i) * β) * β := by rw [h1]
        _ = (a * β - i) * β ^ 3 + i * β ^ 2 := by ring
    have hami : a - i = -a * β := by
      linear_combination h4 + (a * β ^ 2 + a * β - i * β) * hcubic
    have hami_qr : a - i ∈ qrSet F := by
      rw [hami, show -a * β = (-1) * (a * β) by ring]
      exact nqrSet_mul_nqrSet hm1_nqr (qrSet_mul_nqrSet ha hβ)
    exact absurd (hqr₂.mpr hami_qr) (by decide)
  · simp only [zpow_one, zpow_neg_one] at heq hqr₃
    have h1 : ((a - i) * β + i) * β = (a * β - i) * β⁻¹ + i := heq
    have h2 : ((a - i) * β + i) * β ^ 2 = (a * β - i) + i * β := by
      calc ((a - i) * β + i) * β ^ 2 = (((a - i) * β + i) * β) * β := by ring
        _ = ((a * β - i) * β⁻¹ + i) * β := by rw [h1]
        _ = (a * β - i) + i * β := by rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
    have hi_eq : i = a * (β + 1) := by
      linear_combination h2 + (-a * (β + 1) + i * β) * hcubic
    have hmid : (a - i) * β + i = 2 * a := by
      linear_combination (1 - β) * hi_eq - a * hcubic
    have hmid_nqr : (a - i) * β + i ∈ nqrSet F := hmid ▸ nqrSet_mul_qrSet h2nqr ha
    exact disjoint_qrSet_nqrSet.notMem_of_mem_left (hqr₃.mp trivial) hmid_nqr
  · exact absurd rfl hsum_ne
  · exact absurd rfl hsum_ne
  · simp only [zpow_neg_one] at heq hqr₂
    have h1 : (a - i) * β⁻¹ + i = ((a * β - i) * β⁻¹ + i) * β := by
      calc (a - i) * β⁻¹ + i = (((a - i) * β⁻¹ + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β⁻¹ + i) * β := by rw [heq]
    have h2 : (a - i) + i * β = (a * β - i) * β + i * β ^ 2 := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (((a * β - i) * β⁻¹ + i) * β) * β := by rw [h1]
        _ = (a * β - i) * (β⁻¹ * β) * β + i * β ^ 2 := by ring
        _ = (a * β - i) * β + i * β ^ 2 := by rw [inv_mul_cancel₀ hβ0, mul_one]
    have hlin : β * (a - i) = 2 * a := by
      linear_combination -h2 - (a + i) * hcubic
    have hami_qr : a - i ∈ qrSet F := by
      have hdiv : a - i = (2 * a) * β⁻¹ := by
        calc a - i = (β * (a - i)) * β⁻¹ := by
              rw [mul_comm β, mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
          _ = (2 * a) * β⁻¹ := by rw [hlin]
      rw [hdiv]; exact nqrSet_mul_nqrSet (nqrSet_mul_qrSet h2nqr ha) (nqrSet_inv hβ)
    exact absurd (hqr₂.mpr hami_qr) (by decide)

/-- **Theorem 2.4**: Let `F` be a finite field with `|F| ≡ 3 (mod 8)` and
`11 ≤ |F|`. If `β ∈ NQR(F) \ {-1}` satisfies `β² - β + 1 = 0` (which automatically forces
`3 ∈ NQR(F)`), then the uniform `1`-factorization induced by the Horton starter `S_β` is `(1, C₄)`.
-/
theorem hortonFactor_isLCk_one_four_of_cubic
    (hq8 : Fintype.card F % 8 = 3) (hq11 : 11 ≤ Fintype.card F)
    {β : F} (hβ : β ∈ nqrSet F) (hβ1 : β ≠ -1) (hcubic : β ^ 2 - β + 1 = 0) :
    IsLCkOneFactorization (⊤ : SimpleGraph (Option F)) 1 4
      (hortonStarter_isStrongStarter (by omega) (by omega) hβ hβ1).1.factor := by
  classical
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F ≠ 3 := by omega
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  have hunif : IsUniformOneFactorization (⊤ : SimpleGraph (Option F)) hS.factor :=
    hortonFactor_isUniform hq4 hq3 hβ hβ1
  have hnone_cyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner 1) none :=
    (hortonFactor_isAltFourCycle_none_iff hq4 hq3 hβ hβ1 one_mem_qrSet).mpr hcubic
  have hc4 : (hS.factor 0 ⊔ hS.factor 1).copyCount (cycleGraph 4) = 1 := by
    change ((hS.isOneFactor_factorPartner 0).toSimpleGraph ⊔
      (hS.isOneFactor_factorPartner 1).toSimpleGraph).copyCount (cycleGraph 4) = 1
    rw [copyCount_sup_cycleGraph_four_eq_one_iff (hS.isOneFactor_factorPartner 0)
      (hS.isOneFactor_factorPartner 1)]
    refine ⟨none, hnone_cyc, fun w hw ↦ ?_⟩
    rcases hortonFactor_altFourCycle_exists_qr hq4 hq3 hβ hβ1 hw with hnone | ⟨a, ha, ha_cyc, hmem⟩
    · have horb := isAltFourCycle_orbit_eq_of_mem (hS.isOneFactor_factorPartner 0)
        (hS.isOneFactor_factorPartner 1) hw hnone
      rw [horb]
      exact Or.inl rfl
    · by_cases hnone_a : none ∈ ({some a, hS.factorPartner 0 (some a),
          hS.factorPartner 1 (hS.factorPartner 0 (some a)),
          hS.factorPartner 0 (hS.factorPartner 1 (hS.factorPartner 0 (some a)))} : Set (Option F))
      · have horb := isAltFourCycle_orbit_eq_of_mem (hS.isOneFactor_factorPartner 0)
          (hS.isOneFactor_factorPartner 1) ha_cyc hnone_a
        rwa [horb]
      · obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, _, _, _, hqr₁, hqr₂, hqr₃, heq, _⟩ :=
          (hortonFactor_altFourCycle_some_qr_avoid_none_iff hq4 hq3 hβ hβ1 ha).mp ⟨ha_cyc, hnone_a⟩
        exact (hortonFactor_no_avoid_none_of_cubic hq8 hβ hcubic one_mem_qrSet ha ht₁ ht₂ ht₃
          hqr₁ hqr₂ hqr₃ heq).elim
  refine IsUniformOneFactorization.isLCkOneFactorization_of_pair hunif
    (k := 4) (l := 1) (by decide) ?_ zero_ne_one hc4
  rw [Fintype.card_option]
  omega

/-- Classification of the surviving sign cases in Lemma 2.5 (`β ∈ hortonM1Set F`,
`|F| ≡ 11 (mod 24)`). -/
private lemma hortonFactor_hortonM1Set_cases
    (hq : Fintype.card F % 24 = 11)
    {β : F} (hβ_mem : β ∈ hortonM1Set F)
    {i a : F} (hi : i ∈ qrSet F) (ha : a ∈ qrSet F)
    {t₁ t₂ t₃ : ℤ} (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) (ht₃ : t₃ = 1 ∨ t₃ = -1)
    (hqr₂ : t₂ = 1 ↔ a - i ∈ qrSet F)
    (heq : ((a - i) * β ^ t₂ + i) * β ^ t₃ = (a * β - i) * β ^ t₁ + i) :
    (β + 1 ∈ nqrSet F ∧ (2 * i = a * (β + 1) ∨ a * β * (β + 1) = i * (β ^ 2 + 1))) ∨
    (β + 1 ∈ qrSet F ∧ (i * (β - 1) = a * β * (β + 1) ∨ -a * (β + 1) = i * (β - 1))) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hβ : β ∈ nqrSet F := hβ_mem.1
  have hβ1 : β ≠ -1 := hβ_mem.2.1
  have hβsub1 : β - 1 ∈ nqrSet F := hβ_mem.2.2.1
  have hβsq1 : β ^ 2 + 1 ∈ qrSet F :=
    ⟨sq_add_one_ne_zero_of_card_mod_four_eq_three hq4 β, hβ_mem.2.2.2⟩
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have hβ_ne1 : β ≠ 1 := ne_one_of_mem_hortonM1Set hβ_mem
  have hm1_nqr : (-1 : F) ∈ nqrSet F := neg_one_mem_nqrSet_iff.mpr hq4
  have h2nqr : (2 : F) ∈ nqrSet F := not_isSquare_two_of_card_mod_eight_eq_three (by omega)
  have hβadd1_ne0 : β + 1 ≠ 0 := fun h0 ↦ hβ1 (by linear_combination h0)
  have hsum_ne : t₁ + 1 ≠ t₂ + t₃ :=
    hortonFactor_sign_sum_ne hq4 hβ hi.1 ht₁ ht₂ ht₃ heq
  have hmem_add1 : β + 1 ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hβadd1_ne0
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rcases ht₃ with rfl | rfl
  · exact absurd rfl hsum_ne
  · simp only [zpow_one, zpow_neg_one] at heq
    have h1 : (a - i) * β + i = ((a * β - i) * β + i) * β := by
      calc (a - i) * β + i = (((a - i) * β + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β + i) * β := by rw [heq]
    have hfac : (β - 1) * (i * (β - 1) - a * β * (β + 1)) = 0 := by linear_combination h1
    have hrel : i * (β - 1) = a * β * (β + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ_ne1))
    have hL_nqr : i * (β - 1) ∈ nqrSet F := qrSet_mul_nqrSet hi hβsub1
    have hR_nqr : a * β * (β + 1) ∈ nqrSet F := hrel ▸ hL_nqr
    have hab_nqr : a * β ∈ nqrSet F := qrSet_mul_nqrSet ha hβ
    have hadd1_qr : β + 1 ∈ qrSet F := hmem_add1.resolve_right fun hadd1_nqr ↦
      disjoint_qrSet_nqrSet.notMem_of_mem_left (nqrSet_mul_nqrSet hab_nqr hadd1_nqr) hR_nqr
    exact Or.inr ⟨hadd1_qr, Or.inl hrel⟩
  · simp only [zpow_one, zpow_neg_one] at heq
    have h1 : (a - i) + i * β = (a * β - i) * β + i := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (a * β - i) * β + i := heq
    have h2i_eq : (β - 1) * (2 * i - a * (β + 1)) = 0 := by linear_combination h1
    have h2i : 2 * i = a * (β + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2i_eq).resolve_left (sub_ne_zero.mpr hβ_ne1))
    have hL_nqr : 2 * i ∈ nqrSet F := nqrSet_mul_qrSet h2nqr hi
    have hR_nqr : a * (β + 1) ∈ nqrSet F := h2i ▸ hL_nqr
    have hadd1_nqr : β + 1 ∈ nqrSet F := hmem_add1.resolve_left fun hadd1_qr ↦
      disjoint_qrSet_nqrSet.notMem_of_mem_left (qrSet_mul_qrSet ha hadd1_qr) hR_nqr
    exact Or.inl ⟨hadd1_nqr, Or.inl h2i⟩
  · simp only [zpow_one, zpow_neg_one] at heq hqr₂
    have h1 : (a - i) * β⁻¹ + i = ((a * β - i) * β + i) * β := by
      calc (a - i) * β⁻¹ + i = (((a - i) * β⁻¹ + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β + i) * β := by rw [heq]
    have h2 : (a - i) + i * β = ((a * β - i) * β + i) * β ^ 2 := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (((a * β - i) * β + i) * β) * β := by rw [h1]
        _ = ((a * β - i) * β + i) * β ^ 2 := by ring
    have hfac : (β - 1) * (β ^ 2 + 1) * (i - a * (β + 1)) = 0 := by
      linear_combination h2
    have hi_eq : i = a * (β + 1) :=
      sub_eq_zero.mp (((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr hβ_ne1) hβsq1.1)))
    have hami_qr : a - i ∈ qrSet F := by
      have hami : a - i = (-1) * (a * β) := by linear_combination -hi_eq
      rw [hami]
      exact nqrSet_mul_nqrSet hm1_nqr (qrSet_mul_nqrSet ha hβ)
    exact absurd (hqr₂.mpr hami_qr) (by decide)
  · simp only [zpow_one, zpow_neg_one] at heq
    have h1 : ((a - i) * β + i) * β ^ 2 = (a * β - i) + i * β := by
      calc ((a - i) * β + i) * β ^ 2 = (((a - i) * β + i) * β) * β := by ring
        _ = ((a * β - i) * β⁻¹ + i) * β := by rw [heq]
        _ = (a * β - i) + i * β := by rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
    have hfac : (β - 1) * (a * β * (β + 1) - i * (β ^ 2 + 1)) = 0 := by
      linear_combination h1
    have hrel : a * β * (β + 1) = i * (β ^ 2 + 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ_ne1))
    have hR_qr : i * (β ^ 2 + 1) ∈ qrSet F := qrSet_mul_qrSet hi hβsq1
    have hL_qr : a * β * (β + 1) ∈ qrSet F := hrel ▸ hR_qr
    have hab_nqr : a * β ∈ nqrSet F := qrSet_mul_nqrSet ha hβ
    have hadd1_nqr : β + 1 ∈ nqrSet F := hmem_add1.resolve_left fun hadd1_qr ↦
      disjoint_qrSet_nqrSet.notMem_of_mem_left hL_qr (nqrSet_mul_qrSet hab_nqr hadd1_qr)
    exact Or.inl ⟨hadd1_nqr, Or.inr hrel⟩
  · exact absurd rfl hsum_ne
  · exact absurd rfl hsum_ne
  · simp only [zpow_neg_one] at heq
    have h1 : (a - i) * β⁻¹ + i = ((a * β - i) * β⁻¹ + i) * β := by
      calc (a - i) * β⁻¹ + i = (((a - i) * β⁻¹ + i) * β⁻¹) * β := by
            rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = ((a * β - i) * β⁻¹ + i) * β := by rw [heq]
    have h2 : (a - i) + i * β = (a * β - i) * β + i * β ^ 2 := by
      calc (a - i) + i * β = ((a - i) * β⁻¹ + i) * β := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
        _ = (((a * β - i) * β⁻¹ + i) * β) * β := by rw [h1]
        _ = (a * β - i) * (β⁻¹ * β) * β + i * β ^ 2 := by ring
        _ = (a * β - i) * β + i * β ^ 2 := by rw [inv_mul_cancel₀ hβ0, mul_one]
    have hfac : (β - 1) * (-a * (β + 1) - i * (β - 1)) = 0 := by linear_combination h2
    have hrel : -a * (β + 1) = i * (β - 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ_ne1))
    have hR_nqr : i * (β - 1) ∈ nqrSet F := qrSet_mul_nqrSet hi hβsub1
    have hL_nqr : -a * (β + 1) ∈ nqrSet F := hrel ▸ hR_nqr
    have hna_nqr : -a ∈ nqrSet F := (neg_mem_nqrSet_iff hq4).mpr ha
    have hadd1_qr : β + 1 ∈ qrSet F := hmem_add1.resolve_right fun hadd1_nqr ↦
      disjoint_qrSet_nqrSet.notMem_of_mem_left (nqrSet_mul_nqrSet hna_nqr hadd1_nqr) hL_nqr
    exact Or.inr ⟨hadd1_qr, Or.inr hrel⟩

/-- Existence and uniqueness of the alternating `4`-cycle in `F₀ ⊔ Fᵢ` (`i ∈ QR(F)`) when
`|F| ≡ 11 (mod 24)` and `β ∈ hortonM1Set F`. -/
private lemma hortonFactor_exists_unique_altFourCycle_of_mem_hortonM1Set
    (hq : Fintype.card F % 24 = 11)
    {β : F} (hβ_mem : β ∈ hortonM1Set F) {i : F} (hi : i ∈ qrSet F) :
    let hS := (hortonStarter_isStrongStarter (by omega) (by omega) hβ_mem.1 hβ_mem.2.1).1
    ∃ v₀ : Option F, IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) v₀ ∧
      ∀ w : Option F, IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) w →
        w ∈ ({v₀, hS.factorPartner 0 v₀, hS.factorPartner i (hS.factorPartner 0 v₀),
          hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 v₀))} : Set (Option F)) := by
  classical
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F ≠ 3 := by omega
  have hβ : β ∈ nqrSet F := hβ_mem.1
  have hβ1 : β ≠ -1 := hβ_mem.2.1
  have hβsub1 : β - 1 ∈ nqrSet F := hβ_mem.2.2.1
  have hβsq1 : β ^ 2 + 1 ∈ qrSet F :=
    ⟨sq_add_one_ne_zero_of_card_mod_four_eq_three hq4 β, hβ_mem.2.2.2⟩
  have hβ0 : β ≠ 0 := nqrSet_ne_zero hβ
  have hβ_ne1 : β ≠ 1 := ne_one_of_mem_hortonM1Set hβ_mem
  have hm1_nqr : (-1 : F) ∈ nqrSet F := neg_one_mem_nqrSet_iff.mpr hq4
  have h2nqr : (2 : F) ∈ nqrSet F := not_isSquare_two_of_card_mod_eight_eq_three (by omega)
  have hβadd1_ne0 : β + 1 ≠ 0 := fun h0 ↦ hβ1 (by linear_combination h0)
  have hcubic : β ^ 2 - β + 1 ≠ 0 :=
    sq_sub_add_one_ne_zero_of_card_mod_twelve_eq_eleven (by omega) hβ
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ hβ1).1
  have hno_none : ∀ w : Option F,
      IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) w →
        none ∉ ({w, hS.factorPartner 0 w, hS.factorPartner i (hS.factorPartner 0 w),
          hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 w))} :
            Set (Option F)) := by
    intro w hw hnone_in
    obtain ⟨h1, h2, h3, _⟩ := isAltFourCycle_orbit_mem (hS.isOneFactor_factorPartner 0)
      (hS.isOneFactor_factorPartner i) hw
    have hnone_cyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) none := by
      rcases hnone_in with h0 | h0 | h0 | h0
      · rwa [h0]
      · rwa [h0]
      · rwa [h0]
      · rw [Set.mem_singleton_iff] at h0; rwa [h0]
    exact hcubic ((hortonFactor_isAltFourCycle_none_iff hq4 hq3 hβ hβ1 hi).mp hnone_cyc)
  have hmem_add1 : β + 1 ∈ qrSet F ∪ nqrSet F := by rw [qrSet_union_nqrSet]; exact hβadd1_ne0
  rcases hmem_add1 with hadd1_qr | hadd1_nqr
  · let a₀ : F := i * (β - 1) * (β * (β + 1))⁻¹
    have hden0 : β * (β + 1) ≠ 0 := mul_ne_zero hβ0 hβadd1_ne0
    have ha₀_qr : a₀ ∈ qrSet F :=
      nqrSet_mul_nqrSet (qrSet_mul_nqrSet hi hβsub1) (nqrSet_inv (nqrSet_mul_qrSet hβ hadd1_qr))
    have ha₀_eq : a₀ * β * (β + 1) = i * (β - 1) := by
      calc a₀ * β * (β + 1) = (i * (β - 1)) * ((β * (β + 1))⁻¹ * (β * (β + 1))) := by ring
        _ = i * (β - 1) := by rw [inv_mul_cancel₀ hden0, mul_one]
    have ha₀β_sub : a₀ * β - i = (-2 * i) * (β + 1)⁻¹ := by
      have h1 : (a₀ * β - i) * (β + 1) = -2 * i := by linear_combination ha₀_eq
      calc a₀ * β - i = ((a₀ * β - i) * (β + 1)) * (β + 1)⁻¹ :=
            (mul_inv_cancel_right₀ hβadd1_ne0 _).symm
        _ = (-2 * i) * (β + 1)⁻¹ := by rw [h1]
    have ha₀_sub : a₀ - i = (-i * (β ^ 2 + 1)) * (β * (β + 1))⁻¹ := by
      have h1 : (a₀ - i) * (β * (β + 1)) = -i * (β ^ 2 + 1) := by linear_combination ha₀_eq
      calc a₀ - i = ((a₀ - i) * (β * (β + 1))) * (β * (β + 1))⁻¹ :=
            (mul_inv_cancel_right₀ hden0 _).symm
        _ = (-i * (β ^ 2 + 1)) * (β * (β + 1))⁻¹ := by rw [h1]
    have ha₀_mid : (a₀ - i) * β + i = (-i * β * (β - 1)) * (β + 1)⁻¹ := by
      have h1 : ((a₀ - i) * β + i) * (β + 1) = -i * β * (β - 1) := by linear_combination ha₀_eq
      calc (a₀ - i) * β + i = (((a₀ - i) * β + i) * (β + 1)) * (β + 1)⁻¹ :=
            (mul_inv_cancel_right₀ hβadd1_ne0 _).symm
        _ = (-i * β * (β - 1)) * (β + 1)⁻¹ := by rw [h1]
    have ha₀β_sub_qr : a₀ * β - i ∈ qrSet F := by
      rw [ha₀β_sub, show -2 * i = (-1) * (2 * i) by ring]
      exact qrSet_mul_qrSet (nqrSet_mul_nqrSet hm1_nqr (nqrSet_mul_qrSet h2nqr hi))
        (qrSet_inv hadd1_qr)
    have ha₀_sub_qr : a₀ - i ∈ qrSet F := by
      rw [ha₀_sub, show -i * (β ^ 2 + 1) = (-1) * (i * (β ^ 2 + 1)) by ring]
      exact nqrSet_mul_nqrSet (nqrSet_mul_qrSet hm1_nqr (qrSet_mul_qrSet hi hβsq1))
        (nqrSet_inv (nqrSet_mul_qrSet hβ hadd1_qr))
    have ha₀_mid_nqr : (a₀ - i) * β + i ∈ nqrSet F := by
      rw [ha₀_mid, show -i * β * (β - 1) = (-1) * (i * β * (β - 1)) by ring]
      exact nqrSet_mul_qrSet
        (nqrSet_mul_qrSet hm1_nqr (nqrSet_mul_nqrSet (qrSet_mul_nqrSet hi hβ) hβsub1))
        (qrSet_inv hadd1_qr)
    have ha₀_cyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) (some a₀) := by
      have ha₀_mid' : (a₀ - i) * β ^ (1 : ℤ) + i ∈ nqrSet F := by
        simpa [zpow_one] using ha₀_mid_nqr
      refine ((hortonFactor_altFourCycle_some_qr_avoid_none_iff hq4 hq3 hβ hβ1 ha₀_qr).mpr
        ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, sub_ne_zero.mp ha₀β_sub_qr.1,
          sub_ne_zero.mp ha₀_sub_qr.1, nqrSet_ne_zero ha₀_mid',
          ⟨fun _ ↦ ha₀β_sub_qr, fun _ ↦ rfl⟩,
          ⟨fun _ ↦ ha₀_sub_qr, fun _ ↦ rfl⟩,
          ⟨fun h ↦ by norm_num at h,
            fun h ↦ False.elim (disjoint_qrSet_nqrSet.notMem_of_mem_left h ha₀_mid')⟩,
          ?_, ?_⟩).1
      · simp only [zpow_one, zpow_neg_one]
        apply mul_right_cancel₀ hβ0
        calc (((a₀ - i) * β + i) * β⁻¹) * β = (a₀ - i) * β + i := by
              rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
          _ = ((a₀ * β - i) * β + i) * β := by linear_combination -(β - 1) * ha₀_eq
      · rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp ha₀_sub_qr.1),
          hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 ha₀_sub_qr, ne_eq, Option.some.injEq]
        intro heq
        have hbad : i * (β - 1) = 0 := by linear_combination heq
        exact mul_ne_zero hi.1 (nqrSet_ne_zero hβsub1) hbad
    refine ⟨some a₀, ha₀_cyc, fun w hw ↦ ?_⟩
    have hnone_w := hno_none w hw
    have hqr_w : ∃ a : F, a ∈ qrSet F ∧
        IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) (some a) ∧
        w ∈ ({some a, hS.factorPartner 0 (some a),
          hS.factorPartner i (hS.factorPartner 0 (some a)),
          hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a)))} :
            Set (Option F)) := by
      rcases hortonFactor_altFourCycle_exists_qr hq4 hq3 hβ hβ1 hw with hmem | hres
      · exact (hnone_w hmem).elim
      · exact hres
    rcases hqr_w with ⟨a, ha, ha_cyc, hmem⟩
    have hnone_a := hno_none (some a) ha_cyc
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, _, _, _, _, hqr₂, _, heq, _⟩ :=
      (hortonFactor_altFourCycle_some_qr_avoid_none_iff hq4 hq3 hβ hβ1 ha).mp ⟨ha_cyc, hnone_a⟩
    rcases hortonFactor_hortonM1Set_cases hq hβ_mem hi ha ht₁ ht₂ ht₃ hqr₂ heq with
      ⟨hbad, _⟩ | ⟨_, hrel⟩
    · exact (disjoint_qrSet_nqrSet.notMem_of_mem_left hadd1_qr hbad).elim
    · rcases hrel with hcase3 | hcase5
      · have ha_eq : a = a₀ := by
          apply mul_right_cancel₀ hden0
          calc a * (β * (β + 1)) = a * β * (β + 1) := by ring
            _ = i * (β - 1) := hcase3.symm
            _ = a₀ * (β * (β + 1)) := by linear_combination -ha₀_eq
        rw [ha_eq] at hmem; exact hmem
      · have ha_eq : a = (a₀ * β - i) * β + i := by
          have hmul : a * (β + 1) = ((a₀ * β - i) * β + i) * (β + 1) := by
            linear_combination -hcase5 - β * ha₀_eq
          exact mul_right_cancel₀ hβadd1_ne0 hmul
        have ha_in_orb : some a ∈ ({some a₀, hS.factorPartner 0 (some a₀),
            hS.factorPartner i (hS.factorPartner 0 (some a₀)),
            hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a₀)))} :
              Set (Option F)) := by
          have h0 : hS.factorPartner 0 (some a₀) = some (a₀ * β) := by
            rw [IsGroupStarter.factorPartner_some_of_ne _ ha₀_qr.1, sub_zero, add_zero,
              hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 ha₀_qr]
          have h1 : hS.factorPartner i (some (a₀ * β)) = some ((a₀ * β - i) * β + i) := by
            rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp ha₀β_sub_qr.1),
              hortonStarter_partner_of_mem_qrSet hq4 hq3 hβ hβ1 ha₀β_sub_qr]
          rw [h0, h1, ← ha_eq]
          exact Or.inr (Or.inr (Or.inl rfl))
        have horb := isAltFourCycle_orbit_eq_of_mem (hS.isOneFactor_factorPartner 0)
          (hS.isOneFactor_factorPartner i) ha₀_cyc ha_in_orb
        rw [← horb]; exact hmem
  · let a₀ : F := 2 * i * (β + 1)⁻¹
    have ha₀_qr : a₀ ∈ qrSet F :=
      nqrSet_mul_nqrSet (nqrSet_mul_qrSet h2nqr hi) (nqrSet_inv hadd1_nqr)
    have ha₀_eq : a₀ * (β + 1) = 2 * i := by
      calc a₀ * (β + 1) = (2 * i) * ((β + 1)⁻¹ * (β + 1)) := by ring
        _ = 2 * i := by rw [inv_mul_cancel₀ hβadd1_ne0, mul_one]
    have ha₀β_sub : a₀ * β - i = i * (β - 1) * (β + 1)⁻¹ := by
      have h1 : (a₀ * β - i) * (β + 1) = i * (β - 1) := by linear_combination β * ha₀_eq
      calc a₀ * β - i = ((a₀ * β - i) * (β + 1)) * (β + 1)⁻¹ :=
            (mul_inv_cancel_right₀ hβadd1_ne0 _).symm
        _ = i * (β - 1) * (β + 1)⁻¹ := by rw [h1]
    have ha₀_sub : a₀ - i = (-1) * i * (β - 1) * (β + 1)⁻¹ := by
      have h1 : (a₀ - i) * (β + 1) = -i * (β - 1) := by linear_combination ha₀_eq
      calc a₀ - i = ((a₀ - i) * (β + 1)) * (β + 1)⁻¹ := (mul_inv_cancel_right₀ hβadd1_ne0 _).symm
        _ = (-1) * i * (β - 1) * (β + 1)⁻¹ := by rw [h1]; ring
    have ha₀_mid : (a₀ - i) * β⁻¹ + i = i * (β ^ 2 + 1) * (β * (β + 1))⁻¹ := by
      have hden0 : β * (β + 1) ≠ 0 := mul_ne_zero hβ0 hβadd1_ne0
      have h1 : ((a₀ - i) * β⁻¹ + i) * (β * (β + 1)) = i * (β ^ 2 + 1) := by
        calc ((a₀ - i) * β⁻¹ + i) * (β * (β + 1))
            = (a₀ - i) * (β + 1) * (β⁻¹ * β) + i * β * (β + 1) := by ring
          _ = (a₀ - i) * (β + 1) + i * β * (β + 1) := by rw [inv_mul_cancel₀ hβ0, mul_one]
          _ = i * (β ^ 2 + 1) := by linear_combination ha₀_eq
      calc (a₀ - i) * β⁻¹ + i
          = (((a₀ - i) * β⁻¹ + i) * (β * (β + 1))) * (β * (β + 1))⁻¹ :=
            (mul_inv_cancel_right₀ hden0 _).symm
        _ = i * (β ^ 2 + 1) * (β * (β + 1))⁻¹ := by rw [h1]
    have ha₀β_sub_qr : a₀ * β - i ∈ qrSet F := by
      rw [ha₀β_sub, mul_assoc]
      exact qrSet_mul_qrSet hi (nqrSet_mul_nqrSet hβsub1 (nqrSet_inv hadd1_nqr))
    have ha₀_sub_nqr : a₀ - i ∈ nqrSet F := by
      rw [ha₀_sub, show (-1) * i * (β - 1) * (β + 1)⁻¹ = (-1) * (i * ((β - 1) * (β + 1)⁻¹)) by
        ring]
      exact nqrSet_mul_qrSet hm1_nqr
        (qrSet_mul_qrSet hi (nqrSet_mul_nqrSet hβsub1 (nqrSet_inv hadd1_nqr)))
    have ha₀_mid_qr : (a₀ - i) * β⁻¹ + i ∈ qrSet F := by
      rw [ha₀_mid]
      exact qrSet_mul_qrSet (qrSet_mul_qrSet hi hβsq1)
        (qrSet_inv (nqrSet_mul_nqrSet hβ hadd1_nqr))
    have ha₀_cyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) (some a₀) := by
      have ha₀_mid' : (a₀ - i) * β ^ (-1 : ℤ) + i ∈ qrSet F := by
        simpa [zpow_neg_one] using ha₀_mid_qr
      refine ((hortonFactor_altFourCycle_some_qr_avoid_none_iff hq4 hq3 hβ hβ1 ha₀_qr).mpr
        ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, sub_ne_zero.mp ha₀β_sub_qr.1,
          sub_ne_zero.mp (nqrSet_ne_zero ha₀_sub_nqr), ha₀_mid'.1,
          ⟨fun _ ↦ ha₀β_sub_qr, fun _ ↦ rfl⟩,
          ⟨fun h ↦ by norm_num at h,
            fun h ↦ False.elim (disjoint_qrSet_nqrSet.notMem_of_mem_left h ha₀_sub_nqr)⟩,
          ⟨fun _ ↦ ha₀_mid', fun _ ↦ rfl⟩, ?_, ?_⟩).1
      · simp only [zpow_one, zpow_neg_one]
        calc ((a₀ - i) * β⁻¹ + i) * β = (a₀ - i) * (β⁻¹ * β) + i * β := by ring
          _ = (a₀ - i) + i * β := by rw [inv_mul_cancel₀ hβ0, mul_one]
          _ = (a₀ * β - i) * β + i := by linear_combination -(β - 1) * ha₀_eq
      · rw [IsGroupStarter.factorPartner_some_of_ne _ (sub_ne_zero.mp (nqrSet_ne_zero ha₀_sub_nqr)),
          hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 ha₀_sub_nqr, ne_eq, Option.some.injEq]
        intro heq
        have hmul : (β - 1) * (a₀ * (β + 1) - i) = 0 := by
          have heq' : a₀ * β * β = ((a₀ - i) * β⁻¹ + i) * β := congrArg (· * β) heq
          rw [add_mul, inv_mul_cancel_right₀ hβ0] at heq'
          linear_combination heq'
        have hi_eq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hβ_ne1))
        have hbad2 : (2 : F) * i = i := ha₀_eq.symm.trans hi_eq
        have : i = 0 := by linear_combination hbad2
        exact hi.1 this
    refine ⟨some a₀, ha₀_cyc, fun w hw ↦ ?_⟩
    have hnone_w := hno_none w hw
    have hqr_w : ∃ a : F, a ∈ qrSet F ∧
        IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner i) (some a) ∧
        w ∈ ({some a, hS.factorPartner 0 (some a),
          hS.factorPartner i (hS.factorPartner 0 (some a)),
          hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a)))} :
            Set (Option F)) := by
      rcases hortonFactor_altFourCycle_exists_qr hq4 hq3 hβ hβ1 hw with hmem | hres
      · exact (hnone_w hmem).elim
      · exact hres
    rcases hqr_w with ⟨a, ha, ha_cyc, hmem⟩
    have hnone_a := hno_none (some a) ha_cyc
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, _, _, _, _, hqr₂, _, heq, _⟩ :=
      (hortonFactor_altFourCycle_some_qr_avoid_none_iff hq4 hq3 hβ hβ1 ha).mp ⟨ha_cyc, hnone_a⟩
    rcases hortonFactor_hortonM1Set_cases hq hβ_mem hi ha ht₁ ht₂ ht₃ hqr₂ heq with
      ⟨_, hrel⟩ | ⟨hbad, _⟩
    · rcases hrel with hcase1 | hcase4
      · have ha_eq : a = a₀ := by
          apply mul_right_cancel₀ hβadd1_ne0
          exact hcase1.symm.trans ha₀_eq.symm
        rw [ha_eq] at hmem; exact hmem
      · have ha_eq : a = (a₀ - i) * β⁻¹ + i := by
          have hden0 : β * (β + 1) ≠ 0 := mul_ne_zero hβ0 hβadd1_ne0
          apply mul_right_cancel₀ hden0
          calc a * (β * (β + 1)) = a * β * (β + 1) := by ring
            _ = i * (β ^ 2 + 1) := hcase4
            _ = ((a₀ - i) * (β⁻¹ * β) + i * β) * (β + 1) := by
              rw [inv_mul_cancel₀ hβ0, mul_one]; linear_combination -ha₀_eq
            _ = ((a₀ - i) * β⁻¹ + i) * (β * (β + 1)) := by ring
        have ha_in_orb : some a ∈ ({some a₀, hS.factorPartner 0 (some a₀),
            hS.factorPartner i (hS.factorPartner 0 (some a₀)),
            hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a₀)))} :
              Set (Option F)) := by
          have hstep_back : hS.factorPartner i (some a₀) = some ((a₀ - i) * β⁻¹ + i) := by
            rw [IsGroupStarter.factorPartner_some_of_ne _
                (sub_ne_zero.mp (nqrSet_ne_zero ha₀_sub_nqr)),
              hortonStarter_partner_of_mem_nqrSet hq4 hq3 hβ hβ1 ha₀_sub_nqr]
          have hstep3 : hS.factorPartner 0 (hS.factorPartner i (hS.factorPartner 0 (some a₀))) =
              some ((a₀ - i) * β⁻¹ + i) := by
            have := (isAltFourCycle_iff.mp ha₀_cyc).2
            have hinv := congrArg (hS.factorPartner i) this
            rw [(hS.isOneFactor_factorPartner i).1, hstep_back] at hinv
            exact hinv
          rw [hstep3, ← ha_eq]
          exact Or.inr (Or.inr (Or.inr rfl))
        have horb := isAltFourCycle_orbit_eq_of_mem (hS.isOneFactor_factorPartner 0)
          (hS.isOneFactor_factorPartner i) ha₀_cyc ha_in_orb
        rw [← horb]; exact hmem
    · exact (disjoint_qrSet_nqrSet.notMem_of_mem_left hbad hadd1_nqr).elim

/-- **Lemma 2.5**: Let `|F| ≡ 11 (mod 24)` (`|F| ≡ 3 (mod 8)` and
`|F| ≡ -1 (mod 12)`), and let `β ∈ hortonM1Set F`. Then the `1`-factorization induced by
`hortonStarter β` is `(1, C₄)`. -/
theorem hortonFactor_isLCk_one_four_of_mem_hortonM1Set
    (hq : Fintype.card F % 24 = 11) {β : F} (hβ_mem : β ∈ hortonM1Set F) :
    IsLCkOneFactorization (⊤ : SimpleGraph (Option F)) 1 4
      (hortonStarter_isStrongStarter (by omega) (by omega) hβ_mem.1 hβ_mem.2.1).1.factor := by
  classical
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F ≠ 3 := by omega
  set hS := (hortonStarter_isStrongStarter hq4 hq3 hβ_mem.1 hβ_mem.2.1).1
  have hunif : IsUniformOneFactorization (⊤ : SimpleGraph (Option F)) hS.factor :=
    hortonFactor_isUniform hq4 hq3 hβ_mem.1 hβ_mem.2.1
  have hc4 : (hS.factor 0 ⊔ hS.factor 1).copyCount (cycleGraph 4) = 1 := by
    change ((hS.isOneFactor_factorPartner 0).toSimpleGraph ⊔
      (hS.isOneFactor_factorPartner 1).toSimpleGraph).copyCount (cycleGraph 4) = 1
    rw [copyCount_sup_cycleGraph_four_eq_one_iff (hS.isOneFactor_factorPartner 0)
      (hS.isOneFactor_factorPartner 1)]
    exact hortonFactor_exists_unique_altFourCycle_of_mem_hortonM1Set hq hβ_mem one_mem_qrSet
  refine IsUniformOneFactorization.isLCkOneFactorization_of_pair hunif
    (k := 4) (l := 1) (by decide) ?_ zero_ne_one hc4
  rw [Fintype.card_option]
  omega

/-- **Repaired Theorem 1.4 / Theorem 2.7**: For every finite field `F`
with `|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `59 ≤ |F|`, there exists a `(1, C₄)`
`1`-factorization of `K_{|F| + 1}`. -/
theorem exists_isLCkOneFactorization_one_four
    (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (h59 : 59 ≤ Fintype.card F) :
    ∃ (I : Type _) (_ : Fintype I) (Ffac : I → SimpleGraph (Option F)),
      IsLCkOneFactorization (⊤ : SimpleGraph (Option F)) 1 4 Ffac := by
  obtain ⟨β, hβ_mem⟩ := hortonM1Set_nonempty hq8 hq12 h59
  have hq : Fintype.card F % 24 = 11 := by omega
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hq3 : Fintype.card F ≠ 3 := by omega
  let e : ULift (Fin (Fintype.card F)) ≃ F := Equiv.ulift.trans (Fintype.equivFin F).symm
  exact ⟨ULift (Fin (Fintype.card F)), Fintype.ofEquiv F e.symm,
    (hortonStarter_isStrongStarter hq4 hq3 hβ_mem.1 hβ_mem.2.1).1.factor ∘ e,
    (hortonFactor_isLCk_one_four_of_mem_hortonM1Set hq hβ_mem).comp_equiv e⟩

/-- Equivalent sharp form of repaired Theorem 1.4 / Theorem 2.7: for every finite field `F` with
`|F| ≡ 3 (mod 8)`, `|F| ≡ 11 (mod 12)`, and `|F| ≠ 11`, there exists a `(1, C₄)` `1`-factorization
of `K_{|F| + 1}`. -/
theorem exists_isLCkOneFactorization_one_four_of_ne_eleven
    (hq8 : Fintype.card F % 8 = 3) (hq12 : Fintype.card F % 12 = 11)
    (hne11 : Fintype.card F ≠ 11) :
    ∃ (I : Type _) (_ : Fintype I) (Ffac : I → SimpleGraph (Option F)),
      IsLCkOneFactorization (⊤ : SimpleGraph (Option F)) 1 4 Ffac :=
  exists_isLCkOneFactorization_one_four hq8 hq12
    ((fifty_nine_le_card_iff_card_ne_eleven (by omega)).mpr hne11)

end HortonFourCycles

/-! ### 2. Examples 1 & 2 (`F₁₉`, `β = 8` and `F₅₉`, `β = 32`) -/

section Examples

local instance instFactPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance instFactPrime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

/-- When two `1`-factors have `copyCount (cycleGraph 4) = 1`, every copy of `C₄` in their union
has vertex set equal to the alternating `4`-cycle orbit of any alternating `4`-cycle vertex `v₀`.
-/
private lemma range_copy_eq_orbit_of_copyCount_eq_one {V : Type*} [Fintype V]
    {σ₁ σ₂ : V → V} (h₁ : (⊤ : SimpleGraph V).IsOneFactor σ₁)
    (h₂ : (⊤ : SimpleGraph V).IsOneFactor σ₂)
    (hcnt : (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph).copyCount (cycleGraph 4) = 1)
    {v₀ : V} (hv₀ : IsAltFourCycle σ₁ σ₂ v₀)
    (C : Copy (cycleGraph 4) (h₁.toSimpleGraph ⊔ h₂.toSimpleGraph)) :
    Set.range C = ({v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))} : Set V) := by
  obtain ⟨u, hu, huniq⟩ := (copyCount_sup_cycleGraph_four_eq_one_iff h₁ h₂).mp hcnt
  have horb := isAltFourCycle_orbit_eq_of_mem h₁ h₂ hu (huniq v₀ hv₀)
  have hsub : Set.range C ⊆ ({v₀, σ₁ v₀, σ₂ (σ₁ v₀), σ₁ (σ₂ (σ₁ v₀))} : Set V) := by
    intro x hx
    rw [horb]
    exact huniq x (isAltFourCycle_of_mem_range_copy h₁ h₂ C hx)
  have hcardC : (Set.range C).ncard = 4 := by
    rw [Set.ncard_range_of_injective (show Function.Injective C from C.injective),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardO := (isAltFourCycle_orbit_mem h₁ h₂ hv₀).2.2.2
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcardC, hcardO]) (Set.toFinite _)

/-- **Example 1** (`arXiv:2108.01209v1`, Section 2): over `F₁₉`, `β = 8` satisfies
`β ∈ NQR(F₁₉) \ {-1}` and `β² - β + 1 = 0`, inducing a `(1, C₄)` `1`-factorization of `K₂₀`. -/
theorem example_nineteen_isLCk_one_four :
    IsLCkOneFactorization (⊤ : SimpleGraph (Option (ZMod 19))) 1 4
      (hortonStarter_isStrongStarter (F := ZMod 19) (by decide) (by decide)
        eight_zmod_nineteen_sq_sub_add_one_eq_zero.1
        eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.1).1.factor :=
  hortonFactor_isLCk_one_four_of_cubic (by decide) (by decide)
    eight_zmod_nineteen_sq_sub_add_one_eq_zero.1
    eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.1
    eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.2

/-- **Example 1** (`arXiv:2108.01209v1`, Section 2): in `F₀ ⊔ F₄` over `F₁₉` with `β = 8`, the
unique `4`-cycle has vertex set `{∞, 0, 4, 13}`. -/
theorem example_nineteen_unique_c4_verts :
    let hS := (hortonStarter_isStrongStarter (F := ZMod 19) (by decide) (by decide)
      eight_zmod_nineteen_sq_sub_add_one_eq_zero.1
      eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.1).1
    ∀ C : Copy (cycleGraph 4) (hS.factor 0 ⊔ hS.factor 4),
      Set.range C = ({none, some 0, some 4, some 13} : Set (Option (ZMod 19))) := by
  intro hS C
  have hβ := eight_zmod_nineteen_sq_sub_add_one_eq_zero.1
  have hβ1 := eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.1
  have hcubic := eight_zmod_nineteen_sq_sub_add_one_eq_zero.2.2
  have h4qr : (4 : ZMod 19) ∈ qrSet (ZMod 19) := ⟨by decide, ⟨2, by decide⟩⟩
  have hcnt : (hS.factor 0 ⊔ hS.factor 4).copyCount (cycleGraph 4) = 1 :=
    example_nineteen_isLCk_one_four.2.2.2 (by decide)
  have hcyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner 4) none :=
    (hortonFactor_isAltFourCycle_none_iff (by decide) (by decide) hβ hβ1 h4qr).mpr hcubic
  have hrange := range_copy_eq_orbit_of_copyCount_eq_one
    (hS.isOneFactor_factorPartner 0) (hS.isOneFactor_factorPartner 4) hcnt hcyc C
  have h1 : hS.factorPartner 0 none = some 0 := IsGroupStarter.factorPartner_none hS 0
  have h2 : hS.factorPartner 4 (some 0) = some 13 := by
    have hn : (0 - 4 : ZMod 19) ∈ nqrSet (ZMod 19) := by
      have := (neg_mem_nqrSet_iff (F := ZMod 19) (by decide)).mpr h4qr
      simpa using this
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide),
      hortonStarter_partner_of_mem_nqrSet (by decide) (by decide) hβ hβ1 hn]
    have hinv : (8 : ZMod 19)⁻¹ = 12 := by
      apply mul_left_cancel₀ (by decide : (8 : ZMod 19) ≠ 0)
      rw [mul_inv_cancel₀ (by decide)]; decide
    rw [hinv]; decide
  have h3 : hS.factorPartner 0 (some 13) = some 4 := by
    have hn : (13 : ZMod 19) ∈ nqrSet (ZMod 19) := by
      have : (4 : ZMod 19) * 8 = 13 := by decide
      rw [← this]; exact qrSet_mul_nqrSet h4qr hβ
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide), sub_zero, add_zero,
      hortonStarter_partner_of_mem_nqrSet (by decide) (by decide) hβ hβ1 hn]
    have hinv : (8 : ZMod 19)⁻¹ = 12 := by
      apply mul_left_cancel₀ (by decide : (8 : ZMod 19) ≠ 0)
      rw [mul_inv_cancel₀ (by decide)]; decide
    rw [hinv]; decide
  exact hrange.trans (by rw [h1, h2, h3]; ext x; simp [or_comm])

/-- **Example 2** (`arXiv:2108.01209v1`, Section 2): over `F₅₉`, `β = 32 ∈ M₁(F₅₉)` induces a
`(1, C₄)` `1`-factorization of `K₆₀`. -/
theorem example_fifty_nine_isLCk_one_four :
    IsLCkOneFactorization (⊤ : SimpleGraph (Option (ZMod 59))) 1 4
      (hortonStarter_isStrongStarter (F := ZMod 59) (by decide) (by decide)
        (hortonM2Set_subset_hortonM1Set (ZMod 59) thirty_two_mem_hortonM2Set_zmod_fifty_nine).1
        (hortonM2Set_subset_hortonM1Set (ZMod 59)
          thirty_two_mem_hortonM2Set_zmod_fifty_nine).2.1).1.factor :=
  hortonFactor_isLCk_one_four_of_mem_hortonM1Set (by decide)
    (hortonM2Set_subset_hortonM1Set (ZMod 59) thirty_two_mem_hortonM2Set_zmod_fifty_nine)

/-- **Example 2** (`arXiv:2108.01209v1`, Section 2): in `F₀ ⊔ F₄` over `F₅₉` with `β = 32`, the
unique `4`-cycle has vertex set `{5, 31, 36, 42}`. -/
theorem example_fifty_nine_unique_c4_verts :
    let hM := hortonM2Set_subset_hortonM1Set (ZMod 59) thirty_two_mem_hortonM2Set_zmod_fifty_nine
    let hS := (hortonStarter_isStrongStarter (F := ZMod 59) (by decide) (by decide) hM.1 hM.2.1).1
    ∀ C : Copy (cycleGraph 4) (hS.factor 0 ⊔ hS.factor 4),
      Set.range C = ({some 5, some 31, some 36, some 42} : Set (Option (ZMod 59))) := by
  intro hM hS C
  have hβ := hM.1
  have hβ1 := hM.2.1
  have hcnt : (hS.factor 0 ⊔ hS.factor 4).copyCount (cycleGraph 4) = 1 :=
    example_fifty_nine_isLCk_one_four.2.2.2 (by decide)
  have h36qr : (36 : ZMod 59) ∈ qrSet (ZMod 59) := ⟨by decide, ⟨6, by decide⟩⟩
  have h27qr : (27 : ZMod 59) ∈ qrSet (ZMod 59) := ⟨by decide, ⟨26, by decide⟩⟩
  have h5qr : (5 : ZMod 59) ∈ qrSet (ZMod 59) := ⟨by decide, ⟨8, by decide⟩⟩
  have h1qr : (1 : ZMod 59) ∈ qrSet (ZMod 59) := one_mem_qrSet
  have h42nqr : (42 : ZMod 59) ∈ nqrSet (ZMod 59) := by
    have : (5 : ZMod 59) * 32 = 42 := by decide
    rw [← this]; exact qrSet_mul_nqrSet h5qr hβ
  have hinv32 : (32 : ZMod 59)⁻¹ = 24 := by
    apply mul_left_cancel₀ (by decide : (32 : ZMod 59) ≠ 0)
    rw [mul_inv_cancel₀ (by decide)]; decide
  have h1 : hS.factorPartner 0 (some 36) = some 31 := by
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide), sub_zero, add_zero,
      hortonStarter_partner_of_mem_qrSet (by decide) (by decide) hβ hβ1 h36qr]
    decide
  have h2 : hS.factorPartner 4 (some 31) = some 42 := by
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide),
      show (31 - 4 : ZMod 59) = 27 by decide,
      hortonStarter_partner_of_mem_qrSet (by decide) (by decide) hβ hβ1 h27qr]
    decide
  have h3 : hS.factorPartner 0 (some 42) = some 5 := by
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide), sub_zero, add_zero,
      hortonStarter_partner_of_mem_nqrSet (by decide) (by decide) hβ hβ1 h42nqr, hinv32]
    decide
  have h4 : hS.factorPartner 4 (some 5) = some 36 := by
    rw [IsGroupStarter.factorPartner_some_of_ne hS (by decide),
      show (5 - 4 : ZMod 59) = 1 by decide,
      hortonStarter_partner_of_mem_qrSet (by decide) (by decide) hβ hβ1 h1qr]
    decide
  have hcyc : IsAltFourCycle (hS.factorPartner 0) (hS.factorPartner 4) (some 36) := by
    rw [isAltFourCycle_iff, h1, h2, h3, h4]
    refine ⟨?_, rfl⟩
    have h4_36 : hS.factorPartner 4 (some 36) = some 5 := by
      calc hS.factorPartner 4 (some 36) = hS.factorPartner 4 (hS.factorPartner 4 (some 5)) := by
            rw [h4]
        _ = some 5 := (hS.isOneFactor_factorPartner 4).1 _
    rw [h4_36]; decide
  have hrange := range_copy_eq_orbit_of_copyCount_eq_one
    (hS.isOneFactor_factorPartner 0) (hS.isOneFactor_factorPartner 4) hcnt hcyc C
  exact hrange.trans (by rw [h1, h2, h3]; ext x; simp [or_comm, or_left_comm])

end Examples

end Papers.arxiv_2108_01209

end
