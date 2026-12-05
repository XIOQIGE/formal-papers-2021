module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.WitnessDA

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Lemma 4.3, `DA` is an `sp`-Variety, and `DA` is Tame (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module formalizes Lemma 4.3 and deduces that `DA`
(`MonoidVariety.da`) is an `sp`-variety and tame:

* **Lemma 4.3 (`\label{lem:DA-Witness_languages_non-membership}`)**:
  `da_witness_languages_non_membership`, proving from first principles that if `S¹ ∉ DA` for a
  finite non-empty semigroup `S`, then one of `langCAB`, `langBAB`, or `langModA k` (`k ≥ 2`) is
  recognized by a morphism `μ : Σ* →* S¹` mapping `Σ⁺` into `S`.
* `isSpVariety_da : IsSpVariety MonoidVariety.da` and `isTame_da : IsTame MonoidVariety.da`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

private lemma range_coeHom_of_ne_one {S : Type*} [Semigroup S] {z : SemigroupWithOne S}
    (hz : z ≠ 1) : z ∈ Set.range (SemigroupWithOne.coeHom S) := by
  by_cases hId : HasIdentity S
  · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (z.valid hId)
    exact ⟨s, SemigroupWithOne.ext hs.symm⟩
  · cases hv : z.val with
    | none =>
      exfalso
      apply hz
      apply SemigroupWithOne.ext
      rw [hv, SemigroupWithOne.val_one_of_not_hasIdentity hId]
    | some s => exact ⟨s, SemigroupWithOne.ext hv.symm⟩

private lemma range_coeHom_ideal {S : Type*} [Semigroup S] {z : SemigroupWithOne S}
    (hz : z ∈ Set.range (SemigroupWithOne.coeHom S)) (u v : SemigroupWithOne S) :
    u * z ∈ Set.range (SemigroupWithOne.coeHom S) ∧
      z * v ∈ Set.range (SemigroupWithOne.coeHom S) := by
  rcases hz with ⟨s, rfl⟩
  refine ⟨?_, ?_⟩
  · cases huv : u.val with
    | none =>
      refine ⟨s, SemigroupWithOne.ext ?_⟩
      change some s = SemigroupWithOne.optMul u.val (some s)
      rw [huv]; rfl
    | some a =>
      refine ⟨a * s, SemigroupWithOne.ext ?_⟩
      change some (a * s) = SemigroupWithOne.optMul u.val (some s)
      rw [huv]; rfl
  · cases hvv : v.val with
    | none =>
      refine ⟨s, SemigroupWithOne.ext ?_⟩
      change some s = SemigroupWithOne.optMul (some s) v.val
      rw [hvv]; rfl
    | some b =>
      refine ⟨s * b, SemigroupWithOne.ext ?_⟩
      change some (s * b) = SemigroupWithOne.optMul (some s) v.val
      rw [hvv]; rfl

/-- **Lemma 4.3 (`\label{lem:DA-Witness_languages_non-membership}`, Section 4, p. 13)**: let `S`
be a finite non-empty semigroup such that `S¹ ∉ DA`. Then one of `langCAB`, `langBAB`, or
`langModA k` for some `k ≥ 2` is recognized by a morphism `μ : FreeMonoid Σ →* S¹` mapping every
letter (and hence every non-empty word) into `S`. -/
theorem da_witness_languages_non_membership (S : Type*) [Semigroup S] [Finite S]
    (hnotDA : ¬ MonoidVariety.da.Contains (SemigroupWithOne S)) :
    (∃ (g : Fin 3 → S) (F : Set (SemigroupWithOne S)),
      ((FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language (Fin 3)) = langCAB) ∨
    (∃ (g : Bool → S) (F : Set (SemigroupWithOne S)),
      ((FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language Bool) = langBAB) ∨
    (∃ (k : ℕ) (_ : 2 ≤ k) (g : Bool → S) (F : Set (SemigroupWithOne S)),
      ((FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language Bool) = langModA k) := by
  classical
  let M := SemigroupWithOne S
  have hnot_isDA : ¬ IsDA M := fun h ↦ hnotDA ((MonoidVariety.contains_da_iff M).mpr h)
  let ω := Semigroup.idempotentPower M
  have hω_pos : 0 < ω := Semigroup.idempotentPower_pos M
  by_cases hAper : IsAperiodic M
  · -- Aperiodic case: `IsAperiodic M` and `¬ IsDA M`
    have hex_viol : ∃ x y : M, (x * y) ^ ω ≠ (x * y) ^ ω * x * (x * y) ^ ω := by
      by_contra hall
      exact hnot_isDA fun x y ↦ not_ne_iff.mp fun hne ↦ hall ⟨x, y, hne⟩
    obtain ⟨x, y, hxy_ne⟩ := hex_viol
    let e := (x * y) ^ ω
    have he_idem : IsIdempotentElem e := isIdempotentElem_pow_idempotentPower (x * y)
    have hexe_ne : e * x * e ≠ e := fun hEq ↦ hxy_ne hEq.symm
    have hx_leR_e : LeR x e := by
      have hsplit : (x * y) ^ ω = x * (y * (x * y) ^ (ω - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ', mul_assoc]
      exact ⟨y * (x * y) ^ (ω - 1), hsplit⟩
    have he_ne_one : e ≠ 1 := fun he1 ↦ by
      have hJ : EqJ 1 x := ⟨⟨1, x, by simp⟩, he1 ▸ leJ_of_leR hx_leR_e⟩
      have hx1 : x = 1 := (eq_of_eqH_of_isAperiodic hAper
        ⟨eqR_of_leR_of_eqJ ⟨x, (one_mul x).symm⟩ hJ,
          eqL_of_leL_of_eqJ ⟨x, (mul_one x).symm⟩ hJ⟩).symm
      apply hexe_ne
      rw [he1, hx1, mul_one, mul_one]
    have he_range : e ∈ Set.range (SemigroupWithOne.coeHom S) := range_coeHom_of_ne_one he_ne_one
    let I : Set M := {z : M | ¬ LeJ z e}
    have hI_ideal : ∀ {z : M}, z ∈ I → ∀ u v : M, u * z * v ∈ I := fun {z} hz u v hle ↦
      hz (leJ_trans ⟨u, v, rfl⟩ hle)
    have he_not_I : e ∉ I := fun h ↦ h (leJ_refl e)
    have hcorner_dichot : ∀ z : M, e * z * e = e ∨ e * z * e ∈ I := fun z ↦ by
      by_cases hI : e * z * e ∈ I
      · exact Or.inr hI
      · have hleJ : LeJ (e * z * e) e := not_not.mp hI
        have hEqJ : EqJ e (e * z * e) :=
          ⟨⟨e, z * e, by rw [he_idem.eq, mul_assoc]⟩, hleJ⟩
        have hR : LeR e (e * z * e) := ⟨z * e, mul_assoc e z e⟩
        have hL : LeL e (e * z * e) := ⟨e * z, rfl⟩
        exact Or.inl (eq_of_eqH_of_isAperiodic hAper
          ⟨eqR_of_leR_of_eqJ hR hEqJ, eqL_of_leL_of_eqJ hL hEqJ⟩).symm
    have hexe_I : e * x * e ∈ I := (hcorner_dichot x).resolve_left hexe_ne
    obtain ⟨r₀, hr₀⟩ := hx_leR_e
    let u₁ : M := e
    let v₁ : M := r₀ * e
    have hu₁_x_v₁ : u₁ * x * v₁ = e := by
      dsimp [u₁, v₁]
      rw [mul_assoc e x (r₀ * e), ← mul_assoc x r₀ e, ← hr₀, he_idem.eq, he_idem.eq]
    have hex_pq : ∃ p q : M, e * p = p ∧ q * e = q ∧ p * q = e ∧ p * e * q ∈ I := by
      have hmid_eq : e * ((u₁ * e) * x * v₁) * e = (u₁ * e) * x * v₁ := by
        dsimp [u₁, v₁]
        rw [he_idem.eq, ← mul_assoc e (e * x) (r₀ * e), ← mul_assoc e e x, he_idem.eq,
          mul_assoc (e * x) (r₀ * e) e, mul_assoc r₀ e e, he_idem.eq]
      rcases hcorner_dichot ((u₁ * e) * x * v₁) with hmid_e | hmid_I
      · rw [hmid_eq] at hmid_e
        refine ⟨u₁ * e * x, v₁, ?_, ?_, hmid_e, ?_⟩
        · dsimp [u₁]; rw [he_idem.eq, ← mul_assoc e e x, he_idem.eq]
        · dsimp [v₁]; rw [mul_assoc, he_idem.eq]
        · have hassoc : (u₁ * e * x) * e * v₁ = u₁ * (e * x * e) * v₁ := by simp [mul_assoc]
          rw [hassoc]
          exact hI_ideal hexe_I u₁ v₁
      · rw [hmid_eq] at hmid_I
        refine ⟨u₁, x * v₁, he_idem.eq, ?_, ?_, ?_⟩
        · dsimp [v₁]; simp [mul_assoc, he_idem.eq]
        · rw [← mul_assoc]; exact hu₁_x_v₁
        · simpa [mul_assoc] using hmid_I
    obtain ⟨p₀, q₀, hep₀, hq₀e, hp₀q₀, hp₀eq₀_I⟩ := hex_pq
    have hfinish_pe : ∀ (p q : M),
        e * p = p → q * e = q → p * q = e → p * e ∈ I →
        (∃ (g : Fin 3 → S) (F : Set M),
          ((FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) ∘ FreeMonoid.ofList) ⁻¹' F :
            _root_.Language (Fin 3)) = langCAB) ∨
        (∃ (g : Bool → S) (F : Set M),
          ((FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) ∘ FreeMonoid.ofList) ⁻¹' F :
            _root_.Language Bool) = langBAB) := by
      intro p q hep hqe hpq hpe_I
      have hpω_I : p ^ ω ∈ I := by
        have hpω_e : p ^ ω * e ∈ I := by
          have hsp : p ^ ω * e = p ^ (ω - 1) * (p * e) * 1 := by
            rw [mul_one, ← mul_assoc]
            conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ]
          rw [hsp]
          exact hI_ideal hpe_I _ 1
        by_contra hnotI
        have hleJ : LeJ (p ^ ω) e := not_not.mp hnotI
        have hepω : e * p ^ ω = p ^ ω := by
          conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ']
          rw [← mul_assoc, hep, ← pow_succ', Nat.sub_add_cancel hω_pos]
        have hEqR : EqR e (p ^ ω) :=
          eqR_of_leR_of_eqJ ⟨p ^ ω, hepω.symm⟩ ⟨⟨1, p ^ ω, by simp [hepω]⟩, hleJ⟩
        obtain ⟨u, hu⟩ := hEqR.2
        have hfe : p ^ ω * e = e := by
          calc
            p ^ ω * e = p ^ ω * (p ^ ω * u) := by rw [hu]
            _ = (p ^ ω * p ^ ω) * u := (mul_assoc _ _ _).symm
            _ = p ^ ω * u := by rw [(isIdempotentElem_pow_idempotentPower p).eq]
            _ = e := hu.symm
        rw [hfe] at hpω_e
        exact he_not_I hpω_e
      have hp1_notI : p ^ 1 ∉ I := by
        rw [pow_one]
        intro hpI
        exact he_not_I (by simpa [hpq] using hI_ideal hpI 1 q)
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ p ^ (m + 1) ∈ I := ⟨ω - 1, by
        by_cases hω1 : ω = 1
        · exfalso; rw [hω1] at hpω_I; exact hp1_notI hpω_I
        · omega,
        by
          by_cases hω1 : ω = 1
          · exfalso; rw [hω1] at hpω_I; exact hp1_notI hpω_I
          · rwa [Nat.sub_add_cancel (by omega)]⟩
      obtain ⟨m, ⟨hm_pos, hpm1_I⟩, hm_min⟩ :
          ∃ m : ℕ, (1 ≤ m ∧ p ^ (m + 1) ∈ I) ∧ ∀ k < m, ¬ (1 ≤ k ∧ p ^ (k + 1) ∈ I) :=
        ⟨Nat.find hex_m, Nat.find_spec hex_m, fun k hk ↦ Nat.find_min hex_m hk⟩
      have hpm_notI : p ^ m ∉ I := by
        rcases eq_or_lt_of_le hm_pos with h1 | hgt
        · rw [← h1]; exact hp1_notI
        · intro hI_m
          have hlt : m - 1 < m := by omega
          have hsub : m - 1 + 1 = m := by omega
          exact hm_min (m - 1) hlt ⟨by omega, hsub ▸ hI_m⟩
      let p₁ := p ^ m
      have hep₁ : e * p₁ = p₁ := by
        dsimp [p₁]
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        rw [← mul_assoc, hep, ← pow_succ', Nat.sub_add_cancel hm_pos]
      have hEqR_p₁ : EqR e p₁ :=
        eqR_of_leR_of_eqJ ⟨p₁, hep₁.symm⟩ ⟨⟨1, p₁, by simp [hep₁]⟩, not_not.mp hpm_notI⟩
      obtain ⟨q_raw, hq_raw⟩ := hEqR_p₁.2
      let q₁ := q_raw * e
      have hq₁e : q₁ * e = q₁ := by dsimp [q₁]; rw [mul_assoc, he_idem.eq]
      have hp₁q₁ : p₁ * q₁ = e := by dsimp [q₁]; rw [← mul_assoc, ← hq_raw, he_idem.eq]
      have hp₁e_I : p₁ * e ∈ I := by
        have hsp : p₁ * e = p ^ (m - 1) * (p * e) * 1 := by
          dsimp [p₁]; rw [mul_one, ← mul_assoc]
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
        rw [hsp]; exact hI_ideal hpe_I _ 1
      have hp₁p₁_I : p₁ * p₁ ∈ I := by
        have hsp : p₁ * p₁ = 1 * p ^ (m + 1) * p ^ (m - 1) := by
          dsimp [p₁]; rw [one_mul, ← pow_add, ← pow_add, show m + m = (m + 1) + (m - 1) by omega]
        rw [hsp]; exact hI_ideal hpm1_I 1 _
      obtain ⟨s_p₁, hs_p₁⟩ := hep₁ ▸ (range_coeHom_ideal he_range 1 p₁).2
      obtain ⟨s_q₁, hs_q₁⟩ := hq₁e ▸ (range_coeHom_ideal he_range q₁ 1).1
      obtain ⟨s_e, hs_e⟩ := he_range
      have heq₁_eq : e * (e * q₁) * e = e * q₁ := by rw [← mul_assoc, he_idem.eq, mul_assoc, hq₁e]
      rcases hcorner_dichot (e * q₁) with heq₁_e | heq₁_I
      · rw [heq₁_eq] at heq₁_e
        refine Or.inr ⟨fun b ↦ if b then s_p₁ else s_q₁, {z : M | e * z * e = e}, ?_⟩
        let μ := FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ fun b : Bool ↦
          if b then s_p₁ else s_q₁)
        have hμ_t : μ (FreeMonoid.of true) = p₁ := by dsimp [μ]; simp [hs_p₁]
        have hμ_f : μ (FreeMonoid.of false) = q₁ := by dsimp [μ]; simp [hs_q₁]
        ext w
        change e * μ (FreeMonoid.ofList w) * e = e ↔ InDeltaStar deltaBAB w
        constructor
        · intro hev
          by_contra hnot
          suffices ∀ (n : ℕ) (u : List Bool), u.length = n → ¬ InDeltaStar deltaBAB u →
              e * μ (FreeMonoid.ofList u) * e ∈ I by
            exact he_not_I (hev ▸ this w.length w rfl hnot)
          intro n; induction n using Nat.strongRecOn with
          | ind n ih =>
            intro u hlen hu_not
            rcases u with _ | ⟨b, rest⟩
            · exact absurd .nil hu_not
            · cases b
              · have hrest_not : ¬ InDeltaStar deltaBAB rest := fun hr ↦
                  hu_not (.append false_mem_deltaBAB hr)
                have h1 : FreeMonoid.ofList (false :: rest) =
                    FreeMonoid.of false * FreeMonoid.ofList rest := rfl
                rw [h1, map_mul, hμ_f, ← mul_assoc e q₁, heq₁_e]
                exact ih rest.length (by simp [← hlen]) rest rfl hrest_not
              · rcases rest with _ | ⟨b₂, rest'⟩
                · have h1 : FreeMonoid.ofList [true] = FreeMonoid.of true := rfl
                  rw [h1, hμ_t, hep₁]
                  exact hp₁e_I
                · cases b₂
                  · have hrest'_not : ¬ InDeltaStar deltaBAB rest' := fun hr ↦
                      hu_not (.append
                        true_false_mem_deltaBAB hr)
                    have h1 : FreeMonoid.ofList (true :: false :: rest') =
                        FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ_t, hμ_f, hp₁q₁, ← mul_assoc e e, he_idem.eq]
                    exact ih rest'.length
                      (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl
                      hrest'_not
                  · have h1 : FreeMonoid.ofList (true :: true :: rest') =
                        FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ_t]
                    have hassoc : e * (p₁ * p₁ * μ (FreeMonoid.ofList rest')) * e =
                        e * (p₁ * p₁) * (μ (FreeMonoid.ofList rest') * e) := by simp [mul_assoc]
                    rw [hassoc]
                    exact hI_ideal hp₁p₁_I e _
        · intro h
          induction h with
          | nil => simp [he_idem.eq]
          | @append u v hu _ ih =>
            rw [mem_deltaBAB_iff] at hu
            rcases hu with rfl | rfl
            · rw [FreeMonoid.ofList_append, map_mul]
              change e * (μ (FreeMonoid.of false) * μ (FreeMonoid.ofList v)) * e = e
              rw [hμ_f, ← mul_assoc e q₁, heq₁_e]
              exact ih
            · rw [FreeMonoid.ofList_append, map_mul]
              have htf : FreeMonoid.ofList [true, false] =
                  FreeMonoid.of true * FreeMonoid.of false := rfl
              rw [htf, map_mul, hμ_t, hμ_f, hp₁q₁, ← mul_assoc e e, he_idem.eq]
              exact ih
      · rw [heq₁_eq] at heq₁_I
        let g : Fin 3 → S := fun i ↦ if i = 0 then s_p₁ else if i = 1 then s_q₁ else s_e
        refine Or.inl ⟨g, {z : M | e * z * e = e}, ?_⟩
        let μ := FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g)
        have hμ0 : μ (FreeMonoid.of 0) = p₁ := by dsimp [μ, g]; simp [hs_p₁]
        have hμ1 : μ (FreeMonoid.of 1) = q₁ := by dsimp [μ, g]; simp [hs_q₁]
        have hμ2 : μ (FreeMonoid.of 2) = e := by dsimp [μ, g]; simp [hs_e]
        ext w
        change e * μ (FreeMonoid.ofList w) * e = e ↔ InDeltaStar deltaCAB w
        constructor
        · intro hev
          by_contra hnot
          suffices ∀ (n : ℕ) (u : List (Fin 3)), u.length = n → ¬ InDeltaStar deltaCAB u →
              e * μ (FreeMonoid.ofList u) * e ∈ I by
            exact he_not_I (hev ▸ this w.length w rfl hnot)
          intro n; induction n using Nat.strongRecOn with
          | ind n ih =>
            intro u hlen hu_not
            rcases u with _ | ⟨c, rest⟩
            · exact absurd .nil hu_not
            · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> decide) with rfl | rfl | rfl
              · rcases rest with _ | ⟨c₂, rest'⟩
                · have h1 : FreeMonoid.ofList [0] = FreeMonoid.of (0 : Fin 3) := rfl
                  rw [h1, hμ0, hep₁]; exact hp₁e_I
                · rcases (show c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 by fin_cases c₂ <;> decide) with
                    rfl | rfl | rfl
                  · have h1 : FreeMonoid.ofList (0 :: 0 :: rest') =
                        FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ0]
                    have hassoc : e * (p₁ * p₁ * μ (FreeMonoid.ofList rest')) * e =
                        e * (p₁ * p₁) * (μ (FreeMonoid.ofList rest') * e) := by simp [mul_assoc]
                    rw [hassoc]; exact hI_ideal hp₁p₁_I e _
                  · have hrest'_not : ¬ InDeltaStar deltaCAB rest' := fun hr ↦
                      hu_not (.append
                        zero_one_mem_deltaCAB hr)
                    have h1 : FreeMonoid.ofList (0 :: 1 :: rest') =
                        FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ0, hμ1, hp₁q₁, ← mul_assoc e e, he_idem.eq]
                    exact ih rest'.length
                      (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl
                      hrest'_not
                  · have h1 : FreeMonoid.ofList (0 :: 2 :: rest') =
                        FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ0, hμ2]
                    have hassoc : e * (p₁ * e * μ (FreeMonoid.ofList rest')) * e =
                        e * (p₁ * e) * (μ (FreeMonoid.ofList rest') * e) := by simp [mul_assoc]
                    rw [hassoc]; exact hI_ideal hp₁e_I e _
              · have h1 : FreeMonoid.ofList (1 :: rest) =
                    FreeMonoid.of 1 * FreeMonoid.ofList rest := rfl
                rw [h1, map_mul, hμ1]
                have hassoc : e * (q₁ * μ (FreeMonoid.ofList rest)) * e =
                    1 * (e * q₁) * (μ (FreeMonoid.ofList rest) * e) := by simp [mul_assoc]
                rw [hassoc]; exact hI_ideal heq₁_I 1 _
              · have hrest_not : ¬ InDeltaStar deltaCAB rest := fun hr ↦
                  hu_not (.append two_mem_deltaCAB hr)
                have h1 : FreeMonoid.ofList (2 :: rest) =
                    FreeMonoid.of 2 * FreeMonoid.ofList rest := rfl
                rw [h1, map_mul, hμ2, ← mul_assoc e e, he_idem.eq]
                exact ih rest.length (by simp [← hlen]) rest rfl hrest_not
        · intro h
          induction h with
          | nil => simp [he_idem.eq]
          | @append u v hu _ ih =>
            rw [mem_deltaCAB_iff] at hu
            rcases hu with rfl | rfl
            · rw [FreeMonoid.ofList_append, map_mul]
              change e * (μ (FreeMonoid.of 2) * μ (FreeMonoid.ofList v)) * e = e
              rw [hμ2, ← mul_assoc e e, he_idem.eq]; exact ih
            · rw [FreeMonoid.ofList_append, map_mul]
              have h01 : FreeMonoid.ofList [0, 1] =
                  FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 := rfl
              rw [h01, map_mul, hμ0, hμ1, hp₁q₁, ← mul_assoc e e, he_idem.eq]; exact ih
    have hp₀e_eq : e * (p₀ * e) * e = p₀ * e := by rw [← mul_assoc, hep₀, mul_assoc, he_idem.eq]
    rcases hcorner_dichot (p₀ * e) with hp₀e_e | hp₀e_I
    · rw [hp₀e_eq] at hp₀e_e
      have heq₀_I : e * q₀ ∈ I := by rwa [hp₀e_e] at hp₀eq₀_I
      have hq₀ω_I : q₀ ^ ω ∈ I := by
        have he_q₀ω : e * q₀ ^ ω ∈ I := by
          have hsp : e * q₀ ^ ω = 1 * (e * q₀) * q₀ ^ (ω - 1) := by
            rw [one_mul, mul_assoc]
            conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ']
          rw [hsp]; exact hI_ideal heq₀_I 1 _
        by_contra hnotI
        have hleJ : LeJ (q₀ ^ ω) e := not_not.mp hnotI
        have hq₀ωe : q₀ ^ ω * e = q₀ ^ ω := by
          conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ]
          rw [mul_assoc, hq₀e, ← pow_succ, Nat.sub_add_cancel hω_pos]
        have hEqL : EqL e (q₀ ^ ω) :=
          eqL_of_leL_of_eqJ ⟨q₀ ^ ω, hq₀ωe.symm⟩ ⟨⟨q₀ ^ ω, 1, by simp [hq₀ωe]⟩, hleJ⟩
        obtain ⟨u, hu⟩ := hEqL.2
        have hef : e * q₀ ^ ω = e := by
          calc
            e * q₀ ^ ω = (u * q₀ ^ ω) * q₀ ^ ω := by rw [hu]
            _ = u * (q₀ ^ ω * q₀ ^ ω) := mul_assoc _ _ _
            _ = u * q₀ ^ ω := by rw [(isIdempotentElem_pow_idempotentPower q₀).eq]
            _ = e := hu.symm
        rw [hef] at he_q₀ω
        exact he_not_I he_q₀ω
      have hq1_notI : q₀ ^ 1 ∉ I := by
        rw [pow_one]
        intro hqI
        exact he_not_I (by simpa [hp₀q₀] using hI_ideal hqI p₀ 1)
      have hex_m : ∃ m : ℕ, 1 ≤ m ∧ q₀ ^ (m + 1) ∈ I := ⟨ω - 1, by
        by_cases hω1 : ω = 1
        · exfalso; rw [hω1] at hq₀ω_I; exact hq1_notI hq₀ω_I
        · omega,
        by
          by_cases hω1 : ω = 1
          · exfalso; rw [hω1] at hq₀ω_I; exact hq1_notI hq₀ω_I
          · rwa [Nat.sub_add_cancel (by omega)]⟩
      obtain ⟨m, ⟨hm_pos, hqm1_I⟩, hm_min⟩ :
          ∃ m : ℕ, (1 ≤ m ∧ q₀ ^ (m + 1) ∈ I) ∧ ∀ k < m, ¬ (1 ≤ k ∧ q₀ ^ (k + 1) ∈ I) :=
        ⟨Nat.find hex_m, Nat.find_spec hex_m, fun k hk ↦ Nat.find_min hex_m hk⟩
      have hqm_notI : q₀ ^ m ∉ I := by
        rcases eq_or_lt_of_le hm_pos with h1 | hgt
        · rw [← h1]; exact hq1_notI
        · intro hI_m
          have hlt : m - 1 < m := by omega
          have hsub : m - 1 + 1 = m := by omega
          exact hm_min (m - 1) hlt ⟨by omega, hsub ▸ hI_m⟩
      let q₂ := q₀ ^ m
      have hq₂e : q₂ * e = q₂ := by
        dsimp [q₂]
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
        rw [mul_assoc, hq₀e, ← pow_succ, Nat.sub_add_cancel hm_pos]
      have hEqL_q₂ : EqL e q₂ :=
        eqL_of_leL_of_eqJ ⟨q₂, hq₂e.symm⟩ ⟨⟨q₂, 1, by simp [hq₂e]⟩, not_not.mp hqm_notI⟩
      obtain ⟨p_raw, hp_raw⟩ := hEqL_q₂.2
      let p₂ := e * p_raw
      have hep₂ : e * p₂ = p₂ := by dsimp [p₂]; rw [← mul_assoc, he_idem.eq]
      have hp₂q₂ : p₂ * q₂ = e := by dsimp [p₂]; rw [mul_assoc, ← hp_raw, he_idem.eq]
      have hq₂q₂_I : q₂ * q₂ ∈ I := by
        have hsp : q₂ * q₂ = 1 * q₀ ^ (m + 1) * q₀ ^ (m - 1) := by
          dsimp [q₂]; rw [one_mul, ← pow_add, ← pow_add, show m + m = (m + 1) + (m - 1) by omega]
        rw [hsp]; exact hI_ideal hqm1_I 1 _
      have hp₂e_eq : e * (p₂ * e) * e = p₂ * e := by rw [← mul_assoc, hep₂, mul_assoc, he_idem.eq]
      rcases hcorner_dichot (p₂ * e) with hp₂e_e | hp₂e_I
      · rw [hp₂e_eq] at hp₂e_e
        have hp₂_idem : p₂ * p₂ = p₂ := by
          calc
            p₂ * p₂ = p₂ * (e * p₂) := by rw [hep₂]
            _ = (p₂ * e) * p₂ := (mul_assoc _ _ _).symm
            _ = e * p₂ := by rw [hp₂e_e]
            _ = p₂ := hep₂
        let f := q₂ * p₂
        have hf_idem : f * f = f := by
          dsimp [f]; rw [mul_assoc q₂ p₂, ← mul_assoc p₂ q₂ p₂, hp₂q₂, hep₂]
        have hf_p₂ : f * p₂ = f := by dsimp [f]; rw [mul_assoc, hp₂_idem]
        have hp₂fq₂ : p₂ * f * q₂ = e := by
          dsimp [f]; rw [← mul_assoc p₂ q₂ p₂, hp₂q₂, hep₂, hp₂q₂]
        obtain ⟨s_p₂, hs_p₂⟩ := hep₂ ▸ (range_coeHom_ideal he_range 1 p₂).2
        obtain ⟨s_q₂, hs_q₂⟩ := hq₂e ▸ (range_coeHom_ideal he_range q₂ 1).1
        refine Or.inr (Or.inl ⟨fun b ↦ if b then s_q₂ else s_p₂,
          {z : M | p₂ * (f * z) * q₂ = e}, ?_⟩)
        let μ := FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ fun b : Bool ↦
          if b then s_q₂ else s_p₂)
        have hμ_t : μ (FreeMonoid.of true) = q₂ := by dsimp [μ]; simp [hs_q₂]
        have hμ_f : μ (FreeMonoid.of false) = p₂ := by dsimp [μ]; simp [hs_p₂]
        ext w
        change p₂ * (f * μ (FreeMonoid.ofList w)) * q₂ = e ↔ InDeltaStar deltaBAB w
        constructor
        · intro hev
          by_contra hnot
          suffices ∀ (n : ℕ) (u : List Bool), u.length = n → ¬ InDeltaStar deltaBAB u →
              p₂ * (f * μ (FreeMonoid.ofList u)) * q₂ ∈ I by
            exact he_not_I (hev ▸ this w.length w rfl hnot)
          intro n; induction n using Nat.strongRecOn with
          | ind n ih =>
            intro u hlen hu_not
            rcases u with _ | ⟨b, rest⟩
            · exact absurd .nil hu_not
            · cases b
              · have hrest_not : ¬ InDeltaStar deltaBAB rest := fun hr ↦
                  hu_not (.append false_mem_deltaBAB hr)
                have h1 : FreeMonoid.ofList (false :: rest) =
                    FreeMonoid.of false * FreeMonoid.ofList rest := rfl
                rw [h1, map_mul, hμ_f, ← mul_assoc f p₂, hf_p₂]
                exact ih rest.length (by simp [← hlen]) rest rfl hrest_not
              · rcases rest with _ | ⟨b₂, rest'⟩
                · have h1 : FreeMonoid.ofList [true] = FreeMonoid.of true := rfl
                  rw [h1, hμ_t]
                  have heq_q2 : p₂ * (f * q₂) * q₂ = p₂ * (q₂ * q₂) * 1 := by
                    dsimp [f]; rw [mul_one, mul_assoc q₂ p₂ q₂, hp₂q₂, hq₂e, mul_assoc]
                  rw [heq_q2]; exact hI_ideal hq₂q₂_I p₂ 1
                · cases b₂
                  · have hrest'_not : ¬ InDeltaStar deltaBAB rest' := fun hr ↦
                      hu_not (.append
                        true_false_mem_deltaBAB hr)
                    have h1 : FreeMonoid.ofList (true :: false :: rest') =
                        FreeMonoid.of true * FreeMonoid.of false * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ_t, hμ_f]
                    have hff : f * (q₂ * p₂ * μ (FreeMonoid.ofList rest')) =
                        f * μ (FreeMonoid.ofList rest') := by
                      change f * (f * _) = _; rw [← mul_assoc, hf_idem]
                    rw [hff]
                    exact ih rest'.length
                      (by rw [← hlen, List.length_cons, List.length_cons]; omega) rest' rfl
                      hrest'_not
                  · have h1 : FreeMonoid.ofList (true :: true :: rest') =
                        FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.ofList rest' := by
                      rw [mul_assoc]; rfl
                    rw [h1, map_mul, map_mul, hμ_t]
                    have hassoc : p₂ * (f * (q₂ * q₂ * μ (FreeMonoid.ofList rest'))) * q₂ =
                        (p₂ * f) * (q₂ * q₂) * (μ (FreeMonoid.ofList rest') * q₂) := by
                      simp [mul_assoc]
                    rw [hassoc]; exact hI_ideal hq₂q₂_I _ _
        · intro h
          suffices f * μ (FreeMonoid.ofList w) = f by rw [this]; exact hp₂fq₂
          induction h with
          | nil => simp
          | @append u v hu _ ih =>
            rw [mem_deltaBAB_iff] at hu
            rcases hu with rfl | rfl
            · rw [FreeMonoid.ofList_append, map_mul]
              change f * (μ (FreeMonoid.of false) * μ (FreeMonoid.ofList v)) = f
              rw [hμ_f, ← mul_assoc f p₂, hf_p₂]; exact ih
            · rw [FreeMonoid.ofList_append, map_mul]
              have htf : FreeMonoid.ofList [true, false] =
                  FreeMonoid.of true * FreeMonoid.of false := rfl
              rw [htf, map_mul, hμ_t, hμ_f]
              change f * (f * μ (FreeMonoid.ofList v)) = f
              rw [← mul_assoc, hf_idem]; exact ih
      · rw [hp₂e_eq] at hp₂e_I
        rcases hfinish_pe p₂ q₂ hep₂ hq₂e hp₂q₂ hp₂e_I with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    · rw [hp₀e_eq] at hp₀e_I
      rcases hfinish_pe p₀ q₀ hep₀ hq₀e hp₀q₀ hp₀e_I with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · -- Non-aperiodic case: `¬ IsAperiodic M`
    have hex_m : ∃ m : M, m ^ ω ≠ m ^ (ω + 1) := by
      by_contra hall
      exact hAper fun m ↦ not_ne_iff.mp fun hne ↦ hall ⟨m, hne⟩
    obtain ⟨m, hm_ne⟩ := hex_m
    have hω_ge2 : 2 ≤ ω := by
      by_cases h1 : ω = 1
      · exfalso
        have hid : IsIdempotentElem (m ^ ω) := isIdempotentElem_pow_idempotentPower m
        rw [h1, pow_one] at hid hm_ne
        exact hm_ne (by rw [pow_succ, pow_one, hid.eq])
      · omega
    have hex_k : ∃ k : ℕ, 2 ≤ k ∧ m ^ (ω + k) = m ^ ω :=
      ⟨ω, hω_ge2, by rw [pow_add, (isIdempotentElem_pow_idempotentPower m).eq]⟩
    let k₀ := Nat.find hex_k
    obtain ⟨hk₀_ge2, hmk₀⟩ := Nat.find_spec hex_k
    have hmin_k₀ : ∀ r : ℕ, 1 ≤ r → r < k₀ → m ^ (ω + r) ≠ m ^ ω := fun r hr1 hr_lt hEq ↦ by
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · exact hm_ne hEq.symm
      · exact Nat.find_min hex_k hr_lt ⟨hr2, hEq⟩
    have hm_ne_one : m ≠ 1 := fun hm1 ↦ hm_ne (by rw [hm1, one_pow, one_pow])
    have hm_pow_range : ∀ t : ℕ, 1 ≤ t → m ^ t ∈ Set.range (SemigroupWithOne.coeHom S) := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [pow_add, pow_one]
      exact (range_coeHom_ideal (range_coeHom_of_ne_one hm_ne_one) 1 (m ^ d)).2
    obtain ⟨s_e, hs_e⟩ := hm_pow_range ω hω_pos
    obtain ⟨s_a, hs_a⟩ := hm_pow_range (ω + 1) (Nat.succ_pos ω)
    refine Or.inr (Or.inr ⟨k₀, hk₀_ge2, fun b ↦ if b then s_a else s_e, {1, m ^ ω}, ?_⟩)
    let μ := FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ fun b : Bool ↦
      if b then s_a else s_e)
    have hμ_t : μ (FreeMonoid.of true) = m ^ (ω + 1) := by dsimp [μ]; simp [hs_a]
    have hμ_f : μ (FreeMonoid.of false) = m ^ ω := by dsimp [μ]; simp [hs_e]
    have he_absorb : ∀ r : ℕ, m ^ ω * m ^ (ω + r) = m ^ (ω + r) := fun r ↦ by
      rw [pow_add m ω r, ← mul_assoc, (isIdempotentElem_pow_idempotentPower m).eq, ← pow_add]
    have hμ_ne : ∀ {w : List Bool}, w ≠ [] → μ (FreeMonoid.ofList w) = m ^ (ω + w.count true) := by
      intro w
      induction w with
      | nil => intro h; exact absurd rfl h
      | cons b rest ih =>
        intro _
        rcases rest with _ | ⟨b₂, rest'⟩
        · cases b
          · simp [hμ_f]
          · simp [hμ_t]
        · have ih' := ih (List.cons_ne_nil b₂ rest')
          have h1 : FreeMonoid.ofList (b :: b₂ :: rest') =
              FreeMonoid.of b * FreeMonoid.ofList (b₂ :: rest') := rfl
          rw [h1, map_mul, ih']
          cases b
          · rw [hμ_f, he_absorb]
            simp
          · rw [hμ_t]
            calc
              m ^ (ω + 1) * m ^ (ω + (b₂ :: rest').count true) =
                  m ^ ω * m ^ (ω + ((b₂ :: rest').count true + 1)) := by
                rw [← pow_add, ← pow_add]
                congr 1
                omega
              _ = m ^ (ω + (true :: b₂ :: rest').count true) := by
                rw [he_absorb, List.count_cons_self]
    have hmod_pow : ∀ c : ℕ, m ^ (ω + c) = m ^ (ω + c % k₀) := by
      intro c
      induction c using Nat.strongRecOn with
      | ind c ih =>
        rcases lt_or_ge c k₀ with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]
        · have hsub : ω + c = (ω + k₀) + (c - k₀) := by omega
          rw [hsub, pow_add, hmk₀, ← pow_add, ih (c - k₀) (by omega),
            Nat.mod_eq_sub_mod hge]
    ext w
    change μ (FreeMonoid.ofList w) ∈ ({1, m ^ ω} : Set M) ↔ w.count true % k₀ = 0
    rcases w with _ | ⟨b, rest⟩
    · simp
    · rw [hμ_ne (List.cons_ne_nil b rest), hmod_pow]
      let r := (b :: rest).count true % k₀
      have hr_lt : r < k₀ := Nat.mod_lt _ (by omega)
      change m ^ (ω + r) = 1 ∨ m ^ (ω + r) = m ^ ω ↔ r = 0
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, Nat.add_zero]
        exact iff_of_true (Or.inr rfl) rfl
      · refine iff_of_false ?_ (Nat.ne_of_gt hr_pos)
        rintro (h1 | heq)
        · have hmω_1 : m ^ ω = 1 := by
            calc
              m ^ ω = m ^ ω * 1 := (mul_one _).symm
              _ = m ^ ω * m ^ (ω + r) := by rw [h1]
              _ = m ^ (ω + r) := he_absorb r
              _ = 1 := h1
          exact hmin_k₀ r hr_pos hr_lt (h1.trans hmω_1.symm)
        · exact hmin_k₀ r hr_pos hr_lt heq

/-- **`DA` is an `sp`-variety of finite monoids** (Section 4, pp. 13–14). -/
theorem isSpVariety_da : IsSpVariety MonoidVariety.da := by
  intro S _ _ _ hWS
  by_contra hnotDA
  have hcl := lemma_simple_closure_P MonoidVariety.da
  rcases da_witness_languages_non_membership S hnotDA with
    ⟨g, F, hEq⟩ | ⟨g, F, hEq⟩ | ⟨k, hk, g, F, hEq⟩
  · let φ : _root_.Language.Hom (Fin 3) S := _root_.Language.Hom.lift (fun i ↦ [g i])
    have hφ_lm : IsLmMorphism φ := ⟨1, fun i ↦ by change ([g i] ++ []).length = 1; rfl⟩
    have hpre_eq : (((SemigroupWithOne.evalMorph S ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language S).preimage φ) = langCAB := by
      rw [← hEq]
      ext w
      change SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ w)) ∈ F ↔
        FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList w) ∈ F
      have hev : ∀ u : List (Fin 3),
          SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ u)) =
            FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList u) := by
        intro u; induction u with
        | nil => simp
        | cons a u ih =>
          rw [← List.singleton_append, _root_.Language.Hom.map_append, FreeMonoid.ofList_append,
            map_mul, FreeMonoid.ofList_append, map_mul, ih]
          have hφa : φ [a] = [g a] := rfl
          have hofa : FreeMonoid.ofList [g a] = FreeMonoid.of (g a) := rfl
          have hofa' : FreeMonoid.ofList [a] = FreeMonoid.of a := rfl
          rw [hφa, hofa, hofa', SemigroupWithOne.evalMorph_of, FreeMonoid.lift_eval_of]
          rfl
      rw [hev w]
    have hmem : langCAB ∈ ProgVariety (Fin 3) MonoidVariety.da :=
      hpre_eq ▸ hcl.2.2.2.2.2 (Fin 3) S hφ_lm (hWS ⟨F, rfl⟩)
    exact not_mem_progVariety_da_langCAB hmem
  · let φ : _root_.Language.Hom Bool S := _root_.Language.Hom.lift (fun b ↦ [g b])
    have hφ_lm : IsLmMorphism φ := ⟨1, fun b ↦ by change ([g b] ++ []).length = 1; rfl⟩
    have hpre_eq : (((SemigroupWithOne.evalMorph S ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language S).preimage φ) = langBAB := by
      rw [← hEq]
      ext w
      change SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ w)) ∈ F ↔
        FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList w) ∈ F
      have hev : ∀ u : List Bool,
          SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ u)) =
            FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList u) := by
        intro u; induction u with
        | nil => simp
        | cons a u ih =>
          rw [← List.singleton_append, _root_.Language.Hom.map_append, FreeMonoid.ofList_append,
            map_mul, FreeMonoid.ofList_append, map_mul, ih]
          have hφa : φ [a] = [g a] := rfl
          have hofa : FreeMonoid.ofList [g a] = FreeMonoid.of (g a) := rfl
          have hofa' : FreeMonoid.ofList [a] = FreeMonoid.of a := rfl
          rw [hφa, hofa, hofa', SemigroupWithOne.evalMorph_of, FreeMonoid.lift_eval_of]
          rfl
      rw [hev w]
    have hmem : langBAB ∈ ProgVariety Bool MonoidVariety.da :=
      hpre_eq ▸ hcl.2.2.2.2.2 Bool S hφ_lm (hWS ⟨F, rfl⟩)
    exact not_mem_progVariety_da_langBAB hmem
  · let φ : _root_.Language.Hom Bool S := _root_.Language.Hom.lift (fun b ↦ [g b])
    have hφ_lm : IsLmMorphism φ := ⟨1, fun b ↦ by change ([g b] ++ []).length = 1; rfl⟩
    have hpre_eq : (((SemigroupWithOne.evalMorph S ∘ FreeMonoid.ofList) ⁻¹' F :
        _root_.Language S).preimage φ) = langModA k := by
      rw [← hEq]
      ext w
      change SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ w)) ∈ F ↔
        FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList w) ∈ F
      have hev : ∀ u : List Bool,
          SemigroupWithOne.evalMorph S (FreeMonoid.ofList (φ u)) =
            FreeMonoid.lift (SemigroupWithOne.coeHom S ∘ g) (FreeMonoid.ofList u) := by
        intro u; induction u with
        | nil => simp
        | cons a u ih =>
          rw [← List.singleton_append, _root_.Language.Hom.map_append, FreeMonoid.ofList_append,
            map_mul, FreeMonoid.ofList_append, map_mul, ih]
          have hφa : φ [a] = [g a] := rfl
          have hofa : FreeMonoid.ofList [g a] = FreeMonoid.of (g a) := rfl
          have hofa' : FreeMonoid.ofList [a] = FreeMonoid.of a := rfl
          rw [hφa, hofa, hofa', SemigroupWithOne.evalMorph_of, FreeMonoid.lift_eval_of]
          rfl
      rw [hev w]
    have hmem : langModA k ∈ ProgVariety Bool MonoidVariety.da :=
      hpre_eq ▸ hcl.2.2.2.2.2 Bool S hφ_lm (hWS ⟨F, rfl⟩)
    exact not_mem_progVariety_da_langModA hk hmem

/-- **`DA` is a tame variety of finite monoids** (Proposition 3.9 + `isSpVariety_da`). -/
theorem isTame_da : IsTame MonoidVariety.da :=
  isTame_of_isSpVariety isSpVariety_da

end Papers.arxiv_2101_07495
