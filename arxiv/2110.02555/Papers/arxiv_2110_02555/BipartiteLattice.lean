module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Doubled Bipartite Stable-Matching Lattice and Self-Symmetric Clamping

Lattice foundations for the polynomial-time 2-approximation algorithm for U-shaped Optimal SRI and
LC-SRI (Section 4.2, Theorem 9 of `arXiv:2110.02555`, following Teo–Sethuraman):

* Doubled bipartite matchings `IsBipMatching J μ`, transpose `bipTranspose`, and bipartite stability
  `IsBipStable J μ` on a well-formed SRI instance `J`.
* Conway's distributive lattice operations `bipMeet` (`⊓`) and `bipJoin` (`⊔`), transpose duality,
  self-symmetric clamping `clampMatching`, and the clamped SRI subinstance `clampInstance J μ`.

## Main definitions

* `bipInv`, `bipTranspose`, `IsBipMatching`, `IsBipStable`, `bipMeet`, `bipJoin`.
* `clampMatching`, `clampInstance`.

## Main results

* `bipMeet_isBipStable_and_transpose`, `bipJoin_isBipStable_and_transpose`.
* `clampMatching_spec`, `clampInstance_isWellFormed`, `clampInstance_admits`.
* `isStable_of_clampInstance_isStable`.
-/

public section

namespace Papers.arxiv_2110_02555

open SRIInstance

/-! ### Doubled bipartite matchings, transpose, and stability -/

/-- Inverse lookup of receiver `j`'s proposer under bipartite matching `μ` on `{0, …, n - 1}`. -/
@[expose] def bipInv (n : ℕ) (μ : List (Option ℕ)) (j : ℕ) : Option ℕ :=
  (List.range n).find? fun i => μ.getD i none == some j

/-- Transpose `μᵀ` of a bipartite matching `μ` on `{0, …, n - 1}`. -/
@[expose] def bipTranspose (n : ℕ) (μ : List (Option ℕ)) : List (Option ℕ) :=
  (List.range n).map fun j => bipInv n μ j

/-- A bipartite matching of the doubled instance `J_dup`: a list `μ` of length `J.numAgents`
injectively assigning each agent `i` with `J.prefList i ≠ []` a partner `j ∈ J.prefList i`, and
`none` to agents with empty preference lists. -/
@[expose] def IsBipMatching (J : SRIInstance) (μ : List (Option ℕ)) : Prop :=
  μ.length = J.numAgents ∧
  (∀ i < J.numAgents,
    (J.prefList i = [] → μ.getD i none = none) ∧
    (J.prefList i ≠ [] → ∃ j ∈ J.prefList i, μ.getD i none = some j)) ∧
  (∀ i₁ < J.numAgents, ∀ i₂ < J.numAgents, ∀ j,
    μ.getD i₁ none = some j → μ.getD i₂ none = some j → i₁ = i₂)

/-- Bipartite stability on the doubled instance `J_dup`: no acceptable pair `(i, j)` simultaneously
improves proposer `i` over `μ(i)` and receiver `j` over `μ⁻¹(j)`. -/
@[expose] def IsBipStable (J : SRIInstance) (μ : List (Option ℕ)) : Prop :=
  IsBipMatching J μ ∧
  ∀ i < J.numAgents, ∀ j ∈ J.prefList i, ∀ j' i',
    μ.getD i none = some j' → bipInv J.numAgents μ j = some i' →
    ¬ (J.Prefers i j j' ∧ J.Prefers j i i')

theorem IsBipMatching.mem_pref_of_eq_some {J : SRIInstance} {μ : List (Option ℕ)}
    (hM : IsBipMatching J μ) {i j : ℕ} (hi : i < J.numAgents) (h : μ.getD i none = some j) :
    j ∈ J.prefList i := by
  by_cases hemp : J.prefList i = []
  · rw [(hM.2.1 i hi).1 hemp] at h; cases h
  · obtain ⟨j', hj', h'⟩ := (hM.2.1 i hi).2 hemp
    rw [h'] at h; cases Option.some.inj h; exact hj'

theorem IsBipMatching.surj_on_nonempty {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hM : IsBipMatching J μ) {j : ℕ} (hj : j < J.numAgents)
    (hne : J.prefList j ≠ []) : ∃ i < J.numAgents, μ.getD i none = some j := by
  let A : Finset ℕ := (Finset.range J.numAgents).filter fun a => J.prefList a ≠ []
  let f : ℕ → ℕ := fun i => (μ.getD i none).getD 0
  have hmaps : Set.MapsTo f (A : Set ℕ) (A : Set ℕ) := by
    intro i hi
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨b, hb, hEq⟩ := (hM.2.1 i hi.1).2 hi.2
    have hb_lt : b < J.numAgents := (hwf.2.1 i hi.1 b hb).1
    have hi_in_b : i ∈ J.prefList b := (hwf.2.2 i hi.1 b hb_lt).mp hb
    have hb_ne : J.prefList b ≠ [] := List.ne_nil_of_mem hi_in_b
    simpa only [f, hEq, Option.getD_some] using ⟨hb_lt, hb_ne⟩
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    obtain ⟨b₁, _, h1⟩ := (hM.2.1 i₁ hi₁.1).2 hi₁.2
    obtain ⟨b₂, _, h2⟩ := (hM.2.1 i₂ hi₂.1).2 hi₂.2
    simp only [f, h1, h2, Option.getD_some] at hEq
    exact hM.2.2 i₁ hi₁.1 i₂ hi₂.1 b₂ (hEq ▸ h1) h2
  have hsurj : Set.SurjOn f (A : Set ℕ) (A : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le f hmaps hinj le_rfl
  have hjA : j ∈ (A : Set ℕ) := by
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; exact ⟨hj, hne⟩
  obtain ⟨i, hiA, hfi⟩ := hsurj hjA
  simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hiA
  obtain ⟨b, _, h1⟩ := (hM.2.1 i hiA.1).2 hiA.2
  simp only [f, h1, Option.getD_some] at hfi
  exact ⟨i, hiA.1, hfi ▸ h1⟩

theorem bipInv_eq_some_iff {J : SRIInstance} {μ : List (Option ℕ)}
    (hM : IsBipMatching J μ) {i j : ℕ} :
    bipInv J.numAgents μ j = some i ↔ i < J.numAgents ∧ μ.getD i none = some j := by
  unfold bipInv
  constructor
  · intro h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_range, beq_iff_eq] at hm hp
    exact ⟨hm, hp⟩
  · rintro ⟨hi, hEq⟩
    have hex : ∃ a ∈ List.range J.numAgents, (μ.getD a none == some j) = true :=
      ⟨i, List.mem_range.mpr hi, by rw [hEq]; exact beq_self_eq_true _⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have ha_lt : a < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some ha)
    have hp := List.find?_some ha
    have ha_eq : μ.getD a none = some j := beq_iff_eq.mp hp
    have : a = i := hM.2.2 a ha_lt i hi j ha_eq hEq
    rwa [this] at ha

theorem bipTranspose_length (n : ℕ) (μ : List (Option ℕ)) :
    (bipTranspose n μ).length = n := by
  simp [bipTranspose]

theorem bipTranspose_getD {n j : ℕ} (μ : List (Option ℕ)) (hj : j < n) :
    (bipTranspose n μ).getD j none = bipInv n μ j := by
  unfold bipTranspose
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

theorem IsBipMatching.transpose {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hM : IsBipMatching J μ) :
    IsBipMatching J (bipTranspose J.numAgents μ) := by
  refine ⟨bipTranspose_length _ _, fun j hj => ⟨fun hemp => ?_, fun hne => ?_⟩, ?_⟩
  · rw [bipTranspose_getD μ hj]
    cases h : bipInv J.numAgents μ j with
    | none => rfl
    | some i =>
      obtain ⟨hi, hEq⟩ := (bipInv_eq_some_iff hM).mp h
      have hj_in := hM.mem_pref_of_eq_some hi hEq
      have hi_in := (hwf.2.2 i hi j hj).mp hj_in
      rw [hemp] at hi_in; simp at hi_in
  · obtain ⟨i, hi, hEq⟩ := hM.surj_on_nonempty hwf hj hne
    have hj_in := hM.mem_pref_of_eq_some hi hEq
    exact ⟨i, (hwf.2.2 i hi j hj).mp hj_in, by
      rw [bipTranspose_getD μ hj]; exact (bipInv_eq_some_iff hM).mpr ⟨hi, hEq⟩⟩
  · intro j₁ hj₁ j₂ hj₂ i h1 h2
    rw [bipTranspose_getD μ hj₁] at h1
    rw [bipTranspose_getD μ hj₂] at h2
    obtain ⟨_, e1⟩ := (bipInv_eq_some_iff hM).mp h1
    obtain ⟨_, e2⟩ := (bipInv_eq_some_iff hM).mp h2
    rw [e1] at e2
    exact Option.some.inj e2

theorem bipInv_transpose {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hM : IsBipMatching J μ) {i : ℕ} (hi : i < J.numAgents) :
    bipInv J.numAgents (bipTranspose J.numAgents μ) i = μ.getD i none := by
  have hMt := hM.transpose hwf
  cases h : μ.getD i none with
  | none =>
    cases h2 : bipInv J.numAgents (bipTranspose J.numAgents μ) i with
    | none => rfl
    | some j =>
      obtain ⟨hj, hEq⟩ := (bipInv_eq_some_iff hMt).mp h2
      rw [bipTranspose_getD μ hj] at hEq
      obtain ⟨_, hEq'⟩ := (bipInv_eq_some_iff hM).mp hEq
      rw [h] at hEq'; cases hEq'
  | some j =>
    have hj : j < J.numAgents := (hwf.2.1 i hi j (hM.mem_pref_of_eq_some hi h)).1
    exact (bipInv_eq_some_iff hMt).mpr ⟨hj, by
      rw [bipTranspose_getD μ hj]; exact (bipInv_eq_some_iff hM).mpr ⟨hi, h⟩⟩

theorem bipTranspose_involutive {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hM : IsBipMatching J μ) :
    bipTranspose J.numAgents (bipTranspose J.numAgents μ) = μ := by
  apply List.ext_getElem (by rw [bipTranspose_length, hM.1])
  intro i hi₁ hi₂
  have hi : i < J.numAgents := by rwa [bipTranspose_length] at hi₁
  rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂,
    bipTranspose_getD _ hi, bipInv_transpose hwf hM hi]

theorem IsBipStable.transpose {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hS : IsBipStable J μ) :
    IsBipStable J (bipTranspose J.numAgents μ) := by
  refine ⟨hS.1.transpose hwf, fun j hj i hi_in i' j' h1 h2 => ?_⟩
  have hi : i < J.numAgents := (hwf.2.1 j hj i hi_in).1
  rw [bipTranspose_getD μ hj] at h1
  rw [bipInv_transpose hwf hS.1 hi] at h2
  have hj_in : j ∈ J.prefList i := (hwf.2.2 j hj i hi).mp hi_in
  rintro ⟨hp1, hp2⟩
  exact hS.2 i hi j hj_in j' i' h2 h1 ⟨hp2, hp1⟩

theorem isBipStable_of_isStable {J : SRIInstance} {M : SRIMatching}
    (hwf : J.IsWellFormed) (hM : J.IsStable M)
    (hfull : ∀ i < J.numAgents, (M.ofPartner i).isSome ↔ J.prefList i ≠ []) :
    IsBipStable J M.partner ∧ bipTranspose J.numAgents M.partner = M.partner := by
  have hbm : IsBipMatching J M.partner := by
    refine ⟨hM.1.1, fun i hi => ⟨fun hemp => ?_, fun hne => ?_⟩, fun i₁ hi₁ i₂ hi₂ j h1 h2 => ?_⟩
    · cases h : M.ofPartner i with
      | none => exact h
      | some b =>
        have := (hfull i hi).mp (by simp [h])
        exact absurd hemp this
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hfull i hi).mpr hne)
      exact ⟨b, (hM.1.acceptable hb).mem_left, hb⟩
    · have s1 := hM.1.symm h1; have s2 := hM.1.symm h2
      rw [s1] at s2; exact Option.some.inj s2
  have htr : bipTranspose J.numAgents M.partner = M.partner := by
    apply List.ext_getElem (by rw [bipTranspose_length, hM.1.1])
    intro j hj₁ hj₂
    have hj : j < J.numAgents := by rwa [bipTranspose_length] at hj₁
    rw [← List.getD_eq_getElem _ none hj₁, ← List.getD_eq_getElem _ none hj₂,
      bipTranspose_getD _ hj]
    cases h : M.ofPartner j with
    | none =>
      cases h2 : bipInv J.numAgents M.partner j with
      | none => exact h.symm
      | some i =>
        obtain ⟨_, hEq⟩ := (bipInv_eq_some_iff hbm).mp h2
        have := hM.1.symm hEq; rw [h] at this; cases this
    | some i =>
      have hi : i < J.numAgents := (hM.1.acceptable h).lt_right
      change bipInv J.numAgents M.partner j = M.ofPartner j
      rw [h]
      exact (bipInv_eq_some_iff hbm).mpr ⟨hi, hM.1.symm h⟩
  refine ⟨⟨hbm, fun i hi j hj_in j' i' h1 h2 ⟨hp1, hp2⟩ => ?_⟩, htr⟩
  obtain ⟨_, h2'⟩ := (bipInv_eq_some_iff hbm).mp h2
  have hj_sym : M.ofPartner j = some i' := hM.1.symm h2'
  have hacc : J.Acceptable i j := (hwf.acceptable_iff hi).mpr hj_in
  exact hM.not_blockingPair ⟨hwf.ne_of_acceptable hacc, hacc,
    ⟨hacc.mem_left, by rw [show M.ofPartner i = some j' from h1]; exact hp1⟩,
    ⟨hacc.mem_right, by rw [hj_sym]; exact hp2⟩⟩

theorem isStable_of_isBipStable_symm {J : SRIInstance} {μ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (hS : IsBipStable J μ) (hsym : bipTranspose J.numAgents μ = μ) :
    J.IsStable ⟨μ⟩ := by
  have hmatch : J.IsMatching ⟨μ⟩ := by
    refine ⟨hS.1.1, fun a ha b hab => ?_⟩
    have hb_in : b ∈ J.prefList a := hS.1.mem_pref_of_eq_some ha hab
    have hacc : J.Acceptable a b := (hwf.acceptable_iff ha).mpr hb_in
    have hinv : bipInv J.numAgents μ b = some a := (bipInv_eq_some_iff hS.1).mpr ⟨ha, hab⟩
    have hba : (⟨μ⟩ : SRIMatching).ofPartner b = some a := by
      change μ.getD b none = some a
      rw [← hsym, bipTranspose_getD μ hacc.lt_right, hinv]
    exact ⟨hwf.ne_of_acceptable hacc, hacc, hba⟩
  refine ⟨hmatch, fun a ha b hb hbp => ?_⟩
  have ha_ne : J.prefList a ≠ [] := List.ne_nil_of_mem hbp.2.1.mem_left
  have hb_ne : J.prefList b ≠ [] := List.ne_nil_of_mem hbp.2.1.mem_right
  obtain ⟨a', _, ha'⟩ := (hS.1.2.1 a ha).2 ha_ne
  obtain ⟨b', _, hb'⟩ := (hS.1.2.1 b hb).2 hb_ne
  have hinv_b : bipInv J.numAgents μ b = some b' := by
    rw [← bipTranspose_getD μ hb, hsym]; exact hb'
  have hpa := hbp.2.2.1; have hpb := hbp.2.2.2
  change J.PrefersOpt a b (μ.getD a none) at hpa
  change J.PrefersOpt b a (μ.getD b none) at hpb
  rw [ha'] at hpa; rw [hb'] at hpb
  exact hS.2 a ha b hbp.2.1.mem_left a' b' ha' hinv_b ⟨hpa.2, hpb.2⟩

/-! ### Conway's distributive lattice (`bipMeet`, `bipJoin`) and clamping -/

/-- Proposer-meet `μ₁ ⊓ μ₂`: each proposer receives the better of its two partners. -/
@[expose] def bipMeet (J : SRIInstance) (μ₁ μ₂ : List (Option ℕ)) : List (Option ℕ) :=
  (List.range J.numAgents).map fun i =>
    match μ₁.getD i none, μ₂.getD i none with
    | some a, some b => some (if J.rank i a ≤ J.rank i b then a else b)
    | _, _ => none

/-- Proposer-join `μ₁ ⊔ μ₂`: each proposer receives the worse of its two partners. -/
@[expose] def bipJoin (J : SRIInstance) (μ₁ μ₂ : List (Option ℕ)) : List (Option ℕ) :=
  (List.range J.numAgents).map fun i =>
    match μ₁.getD i none, μ₂.getD i none with
    | some a, some b => some (if J.rank i a ≤ J.rank i b then b else a)
    | _, _ => none

theorem rank_lt_rank_iff_prefers {J : SRIInstance} {a x y : ℕ}
    (hx : x ∈ J.prefList a) (hy : y ∈ J.prefList a) :
    J.rank a x < J.rank a y ↔ J.Prefers a x y := by
  unfold rank Prefers
  simp only [hx, hy, ↓reduceIte]
  constructor
  · intro h; exact ⟨trivial, trivial, by omega⟩
  · rintro ⟨_, _, h⟩; omega

theorem rank_eq_rank_iff {J : SRIInstance} {a x y : ℕ}
    (hx : x ∈ J.prefList a) (hy : y ∈ J.prefList a) :
    J.rank a x = J.rank a y ↔ x = y := by
  unfold rank
  simp only [hx, hy, ↓reduceIte]
  constructor
  · intro h
    have hidx : (J.prefList a).idxOf x = (J.prefList a).idxOf y := by omega
    have h1 := List.getElem_idxOf (xs := J.prefList a) (List.idxOf_lt_length_of_mem hx)
    have h2 := List.getElem_idxOf (xs := J.prefList a) (List.idxOf_lt_length_of_mem hy)
    rw [← h1, ← h2]; congr 1
  · rintro rfl; rfl

theorem bipMeet_getD {J : SRIInstance} {μ₁ μ₂ : List (Option ℕ)} {i : ℕ} (hi : i < J.numAgents) :
    (bipMeet J μ₁ μ₂).getD i none =
      match μ₁.getD i none, μ₂.getD i none with
      | some a, some b => some (if J.rank i a ≤ J.rank i b then a else b)
      | _, _ => none := by
  unfold bipMeet
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem bipJoin_getD {J : SRIInstance} {μ₁ μ₂ : List (Option ℕ)} {i : ℕ} (hi : i < J.numAgents) :
    (bipJoin J μ₁ μ₂).getD i none =
      match μ₁.getD i none, μ₂.getD i none with
      | some a, some b => some (if J.rank i a ≤ J.rank i b then b else a)
      | _, _ => none := by
  unfold bipJoin
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- **Conway's Lattice Theorem (meet)**: the proposer-meet `μ₁ ⊓ μ₂` of two bipartite stable
matchings is bipartite stable, and its transpose equals the receiver-join `μ₁ᵀ ⊔ μ₂ᵀ`. -/
theorem bipMeet_isBipStable_and_transpose {J : SRIInstance} {μ₁ μ₂ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (h1 : IsBipStable J μ₁) (h2 : IsBipStable J μ₂) :
    IsBipStable J (bipMeet J μ₁ μ₂) ∧
    bipTranspose J.numAgents (bipMeet J μ₁ μ₂) =
      bipJoin J (bipTranspose J.numAgents μ₁) (bipTranspose J.numAgents μ₂) := by
  set μ := bipMeet J μ₁ μ₂
  have hmatch : IsBipMatching J μ := by
    refine ⟨by simp [μ, bipMeet], fun i hi => ⟨fun hemp => ?_, fun hne => ?_⟩, ?_⟩
    · rw [bipMeet_getD hi, (h1.1.2.1 i hi).1 hemp]
    · obtain ⟨a, ha, h1i⟩ := (h1.1.2.1 i hi).2 hne
      obtain ⟨b, hb, h2i⟩ := (h2.1.2.1 i hi).2 hne
      rw [bipMeet_getD hi, h1i, h2i]
      dsimp only
      split_ifs <;> [exact ⟨a, ha, rfl⟩; exact ⟨b, hb, rfl⟩]
    · intro i₁ hi₁ i₂ hi₂ j hm1 hm2
      by_contra hne_i
      rw [bipMeet_getD hi₁] at hm1
      rw [bipMeet_getD hi₂] at hm2
      have hne1 : J.prefList i₁ ≠ [] := fun hemp => by
        rw [(h1.1.2.1 i₁ hi₁).1 hemp] at hm1; cases hm1
      have hne2 : J.prefList i₂ ≠ [] := fun hemp => by
        rw [(h1.1.2.1 i₂ hi₂).1 hemp] at hm2; cases hm2
      obtain ⟨a₁, ha₁, e11⟩ := (h1.1.2.1 i₁ hi₁).2 hne1
      obtain ⟨b₁, hb₁, e21⟩ := (h2.1.2.1 i₁ hi₁).2 hne1
      obtain ⟨a₂, ha₂, e12⟩ := (h1.1.2.1 i₂ hi₂).2 hne2
      obtain ⟨b₂, hb₂, e22⟩ := (h2.1.2.1 i₂ hi₂).2 hne2
      rw [e11, e21] at hm1; rw [e12, e22] at hm2
      have hv1 := Option.some.inj hm1
      have hv2 := Option.some.inj hm2
      have hj_in_1 : j ∈ J.prefList i₁ := by split_ifs at hv1 <;> subst hv1 <;> assumption
      have hj_in_2 : j ∈ J.prefList i₂ := by split_ifs at hv2 <;> subst hv2 <;> assumption
      have hj_lt : j < J.numAgents := (hwf.2.1 i₁ hi₁ j hj_in_1).1
      have hi1_in : i₁ ∈ J.prefList j := (hwf.2.2 i₁ hi₁ j hj_lt).mp hj_in_1
      have hi2_in : i₂ ∈ J.prefList j := (hwf.2.2 i₂ hi₂ j hj_lt).mp hj_in_2
      have hrcmp : J.Prefers j i₁ i₂ ∨ J.Prefers j i₂ i₁ := by
        have hneq : J.rank j i₁ ≠ J.rank j i₂ := fun hr =>
          hne_i ((rank_eq_rank_iff hi1_in hi2_in).mp hr)
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · exact Or.inl ((rank_lt_rank_iff_prefers hi1_in hi2_in).mp hlt)
        · exact Or.inr ((rank_lt_rank_iff_prefers hi2_in hi1_in).mp hgt)
      split_ifs at hv1 with hr1 <;> split_ifs at hv2 with hr2
      · exact hne_i (h1.1.2.2 i₁ hi₁ i₂ hi₂ j (hv1 ▸ e11) (hv2 ▸ e12))
      · subst a₁; subst b₂
        have h1_lt : J.rank i₁ j < J.rank i₁ b₁ := by
          rcases lt_or_eq_of_le hr1 with h | h
          · exact h
          · have hab := (rank_eq_rank_iff ha₁ hb₁).mp h
            exact absurd (h2.1.2.2 i₁ hi₁ i₂ hi₂ j (hab ▸ e21) e22) hne_i
        have h2_lt : J.rank i₂ j < J.rank i₂ a₂ := by omega
        rcases hrcmp with hp | hp
        · exact h2.2 i₁ hi₁ j ha₁ b₁ i₂ e21 ((bipInv_eq_some_iff h2.1).mpr ⟨hi₂, e22⟩)
            ⟨(rank_lt_rank_iff_prefers ha₁ hb₁).mp h1_lt, hp⟩
        · exact h1.2 i₂ hi₂ j hb₂ a₂ i₁ e12 ((bipInv_eq_some_iff h1.1).mpr ⟨hi₁, e11⟩)
            ⟨(rank_lt_rank_iff_prefers hb₂ ha₂).mp h2_lt, hp⟩
      · subst b₁; subst a₂
        have h1_lt : J.rank i₁ j < J.rank i₁ a₁ := by omega
        have h2_lt : J.rank i₂ j < J.rank i₂ b₂ := by
          rcases lt_or_eq_of_le hr2 with h | h
          · exact h
          · have hab := (rank_eq_rank_iff ha₂ hb₂).mp h
            exact absurd (h2.1.2.2 i₁ hi₁ i₂ hi₂ j e21 (hab ▸ e22)) hne_i
        rcases hrcmp with hp | hp
        · exact h1.2 i₁ hi₁ j hb₁ a₁ i₂ e11 ((bipInv_eq_some_iff h1.1).mpr ⟨hi₂, e12⟩)
            ⟨(rank_lt_rank_iff_prefers hb₁ ha₁).mp h1_lt, hp⟩
        · exact h2.2 i₂ hi₂ j ha₂ b₂ i₁ e22 ((bipInv_eq_some_iff h2.1).mpr ⟨hi₁, e21⟩)
            ⟨(rank_lt_rank_iff_prefers ha₂ hb₂).mp h2_lt, hp⟩
      · exact hne_i (h2.1.2.2 i₁ hi₁ i₂ hi₂ j (hv1 ▸ e21) (hv2 ▸ e22))
  have htr : bipTranspose J.numAgents μ =
      bipJoin J (bipTranspose J.numAgents μ₁) (bipTranspose J.numAgents μ₂) := by
    apply List.ext_getElem (by rw [bipTranspose_length]; simp [bipJoin])
    intro j hj₁ hj₂
    have hj : j < J.numAgents := by rwa [bipTranspose_length] at hj₁
    rw [← List.getD_eq_getElem _ none hj₁, ← List.getD_eq_getElem _ none hj₂,
      bipTranspose_getD μ hj, bipJoin_getD hj, bipTranspose_getD μ₁ hj, bipTranspose_getD μ₂ hj]
    by_cases hemp : J.prefList j = []
    · have h1n : bipInv J.numAgents μ₁ j = none := by
        rw [← bipTranspose_getD μ₁ hj]; exact ((h1.1.transpose hwf).2.1 j hj).1 hemp
      have hmn : bipInv J.numAgents μ j = none := by
        rw [← bipTranspose_getD μ hj]; exact ((hmatch.transpose hwf).2.1 j hj).1 hemp
      rw [h1n, hmn]
    · obtain ⟨i₁, hi₁, e1⟩ := h1.1.surj_on_nonempty hwf hj hemp
      obtain ⟨i₂, hi₂, e2⟩ := h2.1.surj_on_nonempty hwf hj hemp
      obtain ⟨i, hi, em⟩ := hmatch.surj_on_nonempty hwf hj hemp
      have hinv1 : bipInv J.numAgents μ₁ j = some i₁ := (bipInv_eq_some_iff h1.1).mpr ⟨hi₁, e1⟩
      have hinv2 : bipInv J.numAgents μ₂ j = some i₂ := (bipInv_eq_some_iff h2.1).mpr ⟨hi₂, e2⟩
      have hinvm : bipInv J.numAgents μ j = some i := (bipInv_eq_some_iff hmatch).mpr ⟨hi, em⟩
      rw [hinv1, hinv2, hinvm]
      have hi1_in : i₁ ∈ J.prefList j := (hwf.2.2 i₁ hi₁ j hj).mp (h1.1.mem_pref_of_eq_some hi₁ e1)
      have hi2_in : i₂ ∈ J.prefList j := (hwf.2.2 i₂ hi₂ j hj).mp (h2.1.mem_pref_of_eq_some hi₂ e2)
      have hj_in_i : j ∈ J.prefList i := hmatch.mem_pref_of_eq_some hi em
      have hi_ne : J.prefList i ≠ [] := List.ne_nil_of_mem hj_in_i
      obtain ⟨a, ha, ea⟩ := (h1.1.2.1 i hi).2 hi_ne
      obtain ⟨b, hb, eb⟩ := (h2.1.2.1 i hi).2 hi_ne
      rw [bipMeet_getD hi, ea, eb] at em
      have hv := Option.some.inj em
      split_ifs at hv with hri
      · have hi_eq : i = i₁ := h1.1.2.2 i hi i₁ hi₁ j (hv ▸ ea) e1
        subst hi_eq
        by_cases h12 : i = i₂
        · subst h12; simp
        · have hlt_i : J.rank i j < J.rank i b := by
            rcases lt_or_eq_of_le (hv ▸ hri) with hlt | hEq
            · exact hlt
            · have hjb := (rank_eq_rank_iff hj_in_i hb).mp hEq
              exact absurd (h2.1.2.2 i hi i₂ hi₂ j (hjb ▸ eb) e2) h12
          have hno : ¬ J.Prefers j i i₂ := fun hp =>
            h2.2 i hi j hj_in_i b i₂ eb hinv2 ⟨(rank_lt_rank_iff_prefers hj_in_i hb).mp hlt_i, hp⟩
          have hr_j : ¬ J.rank j i < J.rank j i₂ := fun hlt =>
            hno ((rank_lt_rank_iff_prefers hi1_in hi2_in).mp hlt)
          have hneq_j : J.rank j i ≠ J.rank j i₂ := fun hr =>
            h12 ((rank_eq_rank_iff hi1_in hi2_in).mp hr)
          have hle_j : J.rank j i₂ ≤ J.rank j i := by omega
          have hnot_le : ¬ J.rank j i ≤ J.rank j i₂ := by omega
          simp [hnot_le]
      · have hi_eq : i = i₂ := h2.1.2.2 i hi i₂ hi₂ j (hv ▸ eb) e2
        subst hi_eq
        have hlt_i : J.rank i j < J.rank i a := by rw [← hv]; omega
        by_cases h12 : i₁ = i
        · subst h12; simp
        · have hno : ¬ J.Prefers j i i₁ := fun hp =>
            h1.2 i hi j hj_in_i a i₁ ea hinv1 ⟨(rank_lt_rank_iff_prefers hj_in_i ha).mp hlt_i, hp⟩
          have hr_j : ¬ J.rank j i < J.rank j i₁ := fun hlt =>
            hno ((rank_lt_rank_iff_prefers hi2_in hi1_in).mp hlt)
          have hle_j : J.rank j i₁ ≤ J.rank j i := by omega
          simp [hle_j]
  refine ⟨⟨hmatch, fun i hi j hj_in j' i' hmi hinv ⟨hp1, hp2⟩ => ?_⟩, htr⟩
  have hi_ne : J.prefList i ≠ [] := List.ne_nil_of_mem hj_in
  have hj_lt : j < J.numAgents := (hwf.2.1 i hi j hj_in).1
  have hj_ne : J.prefList j ≠ [] := List.ne_nil_of_mem ((hwf.2.2 i hi j hj_lt).mp hj_in)
  obtain ⟨a₁, ha₁, e1i⟩ := (h1.1.2.1 i hi).2 hi_ne
  obtain ⟨a₂, ha₂, e2i⟩ := (h2.1.2.1 i hi).2 hi_ne
  obtain ⟨b₁, hb₁, e1j⟩ := h1.1.surj_on_nonempty hwf hj_lt hj_ne
  obtain ⟨b₂, hb₂, e2j⟩ := h2.1.surj_on_nonempty hwf hj_lt hj_ne
  have hi1_in : b₁ ∈ J.prefList j := (hwf.2.2 b₁ hb₁ j hj_lt).mp (h1.1.mem_pref_of_eq_some hb₁ e1j)
  have hi2_in : b₂ ∈ J.prefList j := (hwf.2.2 b₂ hb₂ j hj_lt).mp (h2.1.mem_pref_of_eq_some hb₂ e2j)
  have hinv1 : bipInv J.numAgents μ₁ j = some b₁ := (bipInv_eq_some_iff h1.1).mpr ⟨hb₁, e1j⟩
  have hinv2 : bipInv J.numAgents μ₂ j = some b₂ := (bipInv_eq_some_iff h2.1).mpr ⟨hb₂, e2j⟩
  rw [bipMeet_getD hi, e1i, e2i] at hmi
  have hj'_eq := Option.some.inj hmi
  have hpi1 : J.Prefers i j a₁ := by
    have hlt := (rank_lt_rank_iff_prefers hj_in (hmatch.mem_pref_of_eq_some hi
      (by rw [bipMeet_getD hi, e1i, e2i]; exact hmi))).mpr hp1
    apply (rank_lt_rank_iff_prefers hj_in ha₁).mp
    split_ifs at hj'_eq <;> subst hj'_eq <;> omega
  have hpi2 : J.Prefers i j a₂ := by
    have hlt := (rank_lt_rank_iff_prefers hj_in (hmatch.mem_pref_of_eq_some hi
      (by rw [bipMeet_getD hi, e1i, e2i]; exact hmi))).mpr hp1
    apply (rank_lt_rank_iff_prefers hj_in ha₂).mp
    split_ifs at hj'_eq <;> subst hj'_eq <;> omega
  have htr_j : bipInv J.numAgents μ j =
      some (if J.rank j b₁ ≤ J.rank j b₂ then b₂ else b₁) := by
    rw [← bipTranspose_getD μ hj_lt, htr, bipJoin_getD hj_lt,
      bipTranspose_getD μ₁ hj_lt, bipTranspose_getD μ₂ hj_lt, hinv1, hinv2]
  rw [hinv] at htr_j
  have hi'_eq := Option.some.inj htr_j
  split_ifs at hi'_eq with hrj
  · exact h2.2 i hi j hj_in a₂ b₂ e2i hinv2 ⟨hpi2, hi'_eq ▸ hp2⟩
  · exact h1.2 i hi j hj_in a₁ b₁ e1i hinv1 ⟨hpi1, hi'_eq ▸ hp2⟩

/-- **Conway's Lattice Theorem (join)**: by transpose duality, `μ₁ ⊔ μ₂` is bipartite stable and
its transpose equals `μ₁ᵀ ⊓ μ₂ᵀ`. -/
theorem bipJoin_isBipStable_and_transpose {J : SRIInstance} {μ₁ μ₂ : List (Option ℕ)}
    (hwf : J.IsWellFormed) (h1 : IsBipStable J μ₁) (h2 : IsBipStable J μ₂) :
    IsBipStable J (bipJoin J μ₁ μ₂) ∧
    bipTranspose J.numAgents (bipJoin J μ₁ μ₂) =
      bipMeet J (bipTranspose J.numAgents μ₁) (bipTranspose J.numAgents μ₂) := by
  have ⟨hstab_m, htr_m⟩ :=
    bipMeet_isBipStable_and_transpose hwf (h1.transpose hwf) (h2.transpose hwf)
  rw [bipTranspose_involutive hwf h1.1, bipTranspose_involutive hwf h2.1] at htr_m
  refine ⟨htr_m ▸ hstab_m.transpose hwf, ?_⟩
  rw [← htr_m, bipTranspose_involutive hwf hstab_m.1]

/-- **Self-symmetric lattice clamping (Teo–Sethuraman Lemma)**: clamping any symmetric stable
matching `M₀` between `μ_bot = μ ⊓ μᵀ` and `μ_top = μ ⊔ μᵀ` produces a symmetric stable matching
of `J` whose partner for every agent lies in the rank interval `[rank(μ_bot), rank(μ_top)]`. -/
theorem clampMatching_spec {J : SRIInstance} {μ : List (Option ℕ)} {M₀ : SRIMatching}
    (hwf : J.IsWellFormed) (hμ : IsBipStable J μ) (hM₀ : J.IsStable M₀)
    (hfull : ∀ i < J.numAgents, (M₀.ofPartner i).isSome ↔ J.prefList i ≠ []) :
    let μ_bot := bipMeet J μ (bipTranspose J.numAgents μ)
    let μ_top := bipJoin J μ (bipTranspose J.numAgents μ)
    let μ_tilde := bipMeet J (bipJoin J M₀.partner μ_bot) μ_top
    J.IsStable ⟨μ_tilde⟩ ∧
    ∀ i < J.numAgents, J.prefList i ≠ [] →
      ∃ b t m, μ_bot.getD i none = some b ∧ μ_top.getD i none = some t ∧
        μ_tilde.getD i none = some m ∧ J.rank i b ≤ J.rank i m ∧ J.rank i m ≤ J.rank i t := by
  intro μ_bot μ_top μ_tilde
  obtain ⟨hM0_bip, hM0_sym⟩ := isBipStable_of_isStable hwf hM₀ hfull
  have hμT := hμ.transpose hwf
  obtain ⟨hbot_s, hbot_tr⟩ := bipMeet_isBipStable_and_transpose hwf hμ hμT
  obtain ⟨htop_s, htop_tr⟩ := bipJoin_isBipStable_and_transpose hwf hμ hμT
  rw [bipTranspose_involutive hwf hμ.1] at hbot_tr htop_tr
  have hbot_comm : μ_bot = bipMeet J (bipTranspose J.numAgents μ) μ := by
    apply List.ext_getElem (by simp [μ_bot, bipMeet])
    intro i hi₁ hi₂
    have hi : i < J.numAgents := by simpa [μ_bot, bipMeet] using hi₁
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂,
      bipMeet_getD hi, bipMeet_getD hi]
    by_cases hemp : J.prefList i = []
    · rw [(hμ.1.2.1 i hi).1 hemp, (hμT.1.2.1 i hi).1 hemp]
    · obtain ⟨a, ha, e1⟩ := (hμ.1.2.1 i hi).2 hemp
      obtain ⟨b, hb, e2⟩ := (hμT.1.2.1 i hi).2 hemp
      rw [e1, e2]
      by_cases hle : J.rank i a ≤ J.rank i b
      · rcases lt_or_eq_of_le hle with hlt | hEq
        · simp [hle, show ¬ J.rank i b ≤ J.rank i a by omega]
        · have hab := (rank_eq_rank_iff ha hb).mp hEq
          simp [hab]
      · simp [hle, show J.rank i b ≤ J.rank i a by omega]
  have htop_comm : μ_top = bipJoin J (bipTranspose J.numAgents μ) μ := by
    apply List.ext_getElem (by simp [μ_top, bipJoin])
    intro i hi₁ hi₂
    have hi : i < J.numAgents := by simpa [μ_top, bipJoin] using hi₁
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂,
      bipJoin_getD hi, bipJoin_getD hi]
    by_cases hemp : J.prefList i = []
    · rw [(hμ.1.2.1 i hi).1 hemp, (hμT.1.2.1 i hi).1 hemp]
    · obtain ⟨a, ha, e1⟩ := (hμ.1.2.1 i hi).2 hemp
      obtain ⟨b, hb, e2⟩ := (hμT.1.2.1 i hi).2 hemp
      rw [e1, e2]
      by_cases hle : J.rank i a ≤ J.rank i b
      · rcases lt_or_eq_of_le hle with hlt | hEq
        · simp [hle, show ¬ J.rank i b ≤ J.rank i a by omega]
        · have hab := (rank_eq_rank_iff ha hb).mp hEq
          simp [hab]
      · simp [hle, show J.rank i b ≤ J.rank i a by omega]
  rw [← htop_comm] at hbot_tr
  rw [← hbot_comm] at htop_tr
  obtain ⟨hjoin_s, hjoin_tr⟩ := bipJoin_isBipStable_and_transpose hwf hM0_bip hbot_s
  obtain ⟨htilde_s, htilde_tr⟩ := bipMeet_isBipStable_and_transpose hwf hjoin_s htop_s
  rw [hjoin_tr, hM0_sym, hbot_tr, htop_tr] at htilde_tr
  -- Pointwise distributivity on the linear rank order: `(x ⊔ bot) ⊓ top = (x ⊓ top) ⊔ bot`.
  have hsym_tilde : bipTranspose J.numAgents μ_tilde = μ_tilde := by
    rw [htilde_tr]
    apply List.ext_getElem (by simp [μ_tilde, bipMeet, bipJoin])
    intro i hi₁ hi₂
    have hi : i < J.numAgents := by simpa [bipJoin] using hi₁
    rw [← List.getD_eq_getElem _ none hi₁, ← List.getD_eq_getElem _ none hi₂]
    by_cases hemp : J.prefList i = []
    · have h0 := (hM0_bip.1.2.1 i hi).1 hemp
      have hL : (bipJoin J (bipMeet J M₀.partner μ_top) μ_bot).getD i none = none := by
        rw [bipJoin_getD hi, bipMeet_getD hi, h0]
      have hR : μ_tilde.getD i none = none := by
        dsimp only [μ_tilde]
        rw [bipMeet_getD hi, bipJoin_getD hi, h0]
      exact hL.trans hR.symm
    · obtain ⟨a, ha, ea⟩ := (hμ.1.2.1 i hi).2 hemp
      obtain ⟨b, hb, eb⟩ := (hμT.1.2.1 i hi).2 hemp
      obtain ⟨x, hx, ex⟩ := (hM0_bip.1.2.1 i hi).2 hemp
      have hbot_i : μ_bot.getD i none = some (if J.rank i a ≤ J.rank i b then a else b) := by
        rw [bipMeet_getD hi, ea, eb]
      have htop_i : μ_top.getD i none = some (if J.rank i a ≤ J.rank i b then b else a) := by
        rw [bipJoin_getD hi, ea, eb]
      set lo := if J.rank i a ≤ J.rank i b then a else b
      set hi_v := if J.rank i a ≤ J.rank i b then b else a
      have hlo_le_hi : J.rank i lo ≤ J.rank i hi_v := by
        dsimp only [lo, hi_v]; split_ifs <;> omega
      have hlo_in : lo ∈ J.prefList i := by dsimp only [lo]; split_ifs <;> assumption
      have hhi_in : hi_v ∈ J.prefList i := by dsimp only [hi_v]; split_ifs <;> assumption
      simp only [μ_tilde, bipJoin_getD hi, bipMeet_getD hi, ex, hbot_i, htop_i]
      split_ifs <;> try rfl
      all_goals
        first
        | omega
        | (congr 1; exact (rank_eq_rank_iff (by assumption) (by assumption)).mp (by omega))
  refine ⟨isStable_of_isBipStable_symm hwf htilde_s hsym_tilde, fun i hi hne => ?_⟩
  obtain ⟨a, _, ea⟩ := (hμ.1.2.1 i hi).2 hne
  obtain ⟨b, _, eb⟩ := (hμT.1.2.1 i hi).2 hne
  obtain ⟨x, _, ex⟩ := (hM0_bip.1.2.1 i hi).2 hne
  have hbot_i : μ_bot.getD i none = some (if J.rank i a ≤ J.rank i b then a else b) := by
    rw [bipMeet_getD hi, ea, eb]
  have htop_i : μ_top.getD i none = some (if J.rank i a ≤ J.rank i b then b else a) := by
    rw [bipJoin_getD hi, ea, eb]
  set lo := if J.rank i a ≤ J.rank i b then a else b
  set hi_v := if J.rank i a ≤ J.rank i b then b else a
  have hlo_le_hi : J.rank i lo ≤ J.rank i hi_v := by dsimp only [lo, hi_v]; split_ifs <;> omega
  have hti : μ_tilde.getD i none =
      some (if J.rank i (if J.rank i x ≤ J.rank i lo then lo else x) ≤ J.rank i hi_v then
        (if J.rank i x ≤ J.rank i lo then lo else x) else hi_v) := by
    simp only [μ_tilde, bipMeet_getD hi, bipJoin_getD hi, ex, hbot_i, htop_i]
  refine ⟨lo, hi_v, _, hbot_i, htop_i, hti, ?_, ?_⟩ <;> split_ifs <;> omega

/-- Clamped SRI subinstance `clampInstance J μ`: restricts each preference list `J.prefList i` to
pairs `{i, j}` lying bilaterally within `[rank(μ_bot), rank(μ_top)]`. -/
@[expose] def clampInstance (J : SRIInstance) (μ : List (Option ℕ)) : SRIInstance :=
  let μT := bipTranspose J.numAgents μ
  let μ_bot := bipMeet J μ μT
  let μ_top := bipJoin J μ μT
  let inRange (i j : ℕ) : Bool :=
    match μ_bot.getD i none, μ_top.getD i none with
    | some lo, some hi => decide (J.rank i lo ≤ J.rank i j) && decide (J.rank i j ≤ J.rank i hi)
    | _, _ => false
  ⟨(List.range J.numAgents).map fun i =>
    (J.prefList i).filter fun j => inRange i j && inRange j i⟩

theorem clampInstance_numAgents (J : SRIInstance) (μ : List (Option ℕ)) :
    (clampInstance J μ).numAgents = J.numAgents := by
  simp [clampInstance, numAgents]

theorem clampInstance_prefList {J : SRIInstance} {μ : List (Option ℕ)} {i : ℕ}
    (hi : i < J.numAgents) :
    (clampInstance J μ).prefList i =
      (J.prefList i).filter fun j =>
        (match (bipMeet J μ (bipTranspose J.numAgents μ)).getD i none,
               (bipJoin J μ (bipTranspose J.numAgents μ)).getD i none with
         | some lo, some hi =>
           decide (J.rank i lo ≤ J.rank i j) && decide (J.rank i j ≤ J.rank i hi)
         | _, _ => false) &&
        (match (bipMeet J μ (bipTranspose J.numAgents μ)).getD j none,
               (bipJoin J μ (bipTranspose J.numAgents μ)).getD j none with
         | some lo, some hi =>
           decide (J.rank j lo ≤ J.rank j i) && decide (J.rank j i ≤ J.rank j hi)
         | _, _ => false) := by
  unfold clampInstance prefList
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem prefers_of_sublist {J : SRIInstance} {a x y : ℕ} {l : List ℕ}
    (hnd : (J.prefList a).Nodup) (hsub : l.Sublist (J.prefList a))
    (hx : x ∈ l) (hy : y ∈ l) : l.idxOf x < l.idxOf y ↔ J.Prefers a x y := by
  have hxJ : x ∈ J.prefList a := hsub.subset hx
  have hyJ : y ∈ J.prefList a := hsub.subset hy
  have hmono_gen : ∀ {L l' : List ℕ}, L.Nodup → l'.Sublist L →
      ∀ u v, u ∈ l' → v ∈ l' → l'.idxOf u < l'.idxOf v → L.idxOf u < L.idxOf v := by
    intro L l' hndL hsub' u v hu hv hlt
    have hnd_l : l'.Nodup := hndL.sublist hsub'
    induction hsub' with
    | slnil => cases hu
    | cons z hs ih =>
      rw [List.nodup_cons] at hndL
      have hzu : z ≠ u := fun h => hndL.1 (h ▸ hs.subset hu)
      have hzv : z ≠ v := fun h => hndL.1 (h ▸ hs.subset hv)
      rw [List.idxOf_cons_ne _ hzu, List.idxOf_cons_ne _ hzv]
      exact Nat.succ_lt_succ (ih hndL.2 hu hv hlt hnd_l)
    | cons_cons z hs ih =>
      rw [List.nodup_cons] at hndL hnd_l
      by_cases hzu : z = u
      · subst hzu
        have hzv : z ≠ v := fun h => by subst h; omega
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hzv]
        exact Nat.zero_lt_succ _
      · have hzv : z ≠ v := fun h => by
          subst h; rw [List.idxOf_cons_self] at hlt; omega
        rw [List.idxOf_cons_ne _ hzu, List.idxOf_cons_ne _ hzv] at hlt ⊢
        have hu' : u ∈ _ := (List.mem_cons.mp hu).resolve_left (Ne.symm hzu)
        have hv' : v ∈ _ := (List.mem_cons.mp hv).resolve_left (Ne.symm hzv)
        exact Nat.succ_lt_succ (ih hndL.2 hu' hv' (Nat.lt_of_succ_lt_succ hlt) hnd_l.2)
  have hmono := hmono_gen hnd hsub
  constructor
  · intro hlt; exact ⟨hxJ, hyJ, hmono x y hx hy hlt⟩
  · rintro ⟨_, _, hltJ⟩
    by_contra hge
    have hle : l.idxOf y ≤ l.idxOf x := Nat.not_lt.mp hge
    rcases lt_or_eq_of_le hle with hlt | hEq
    · have := hmono y x hy hx hlt; omega
    · have h1 := List.getElem_idxOf (xs := l) (List.idxOf_lt_length_of_mem hx)
      have h2 := List.getElem_idxOf (xs := l) (List.idxOf_lt_length_of_mem hy)
      have hxy : x = y := by rw [← h1, ← h2]; congr 1; exact hEq.symm
      subst hxy; omega

theorem clampInstance_isWellFormed {J : SRIInstance} (hwf : J.IsWellFormed)
    (μ : List (Option ℕ)) : (clampInstance J μ).IsWellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [clampInstance_numAgents] at ha
    rw [clampInstance_prefList ha]
    exact (hwf.1 a ha).filter _
  · intro a ha b hb
    rw [clampInstance_numAgents] at ha ⊢
    rw [clampInstance_prefList ha, List.mem_filter] at hb
    exact hwf.2.1 a ha b hb.1
  · intro a ha b hb
    rw [clampInstance_numAgents] at ha hb
    rw [clampInstance_prefList ha, clampInstance_prefList hb, List.mem_filter, List.mem_filter,
      hwf.2.2 a ha b hb, Bool.and_eq_true, Bool.and_eq_true]
    tauto

theorem clampInstance_admits {J : SRIInstance} {μ : List (Option ℕ)} {M₀ : SRIMatching}
    (hwf : J.IsWellFormed) (hμ : IsBipStable J μ) (hM₀ : J.IsStable M₀)
    (hfull : ∀ i < J.numAgents, (M₀.ofPartner i).isSome ↔ J.prefList i ≠ []) :
    ∃ M, (clampInstance J μ).IsStable M ∧
      ∀ i < J.numAgents, (M.ofPartner i).isSome ↔ J.prefList i ≠ [] := by
  set μ_bot := bipMeet J μ (bipTranspose J.numAgents μ)
  set μ_top := bipJoin J μ (bipTranspose J.numAgents μ)
  set μ_tilde := bipMeet J (bipJoin J M₀.partner μ_bot) μ_top
  obtain ⟨hstab_J, hbounds⟩ := clampMatching_spec hwf hμ hM₀ hfull
  have hwf_c := clampInstance_isWellFormed hwf μ
  have hmatch_c : (clampInstance J μ).IsMatching ⟨μ_tilde⟩ := by
    refine ⟨by rw [clampInstance_numAgents]; exact hstab_J.1.1, fun a ha b hab => ?_⟩
    rw [clampInstance_numAgents] at ha
    have hacc_J := hstab_J.1.acceptable hab
    have hba := hstab_J.1.symm hab
    have ha_ne : J.prefList a ≠ [] := List.ne_nil_of_mem hacc_J.mem_left
    have hb_ne : J.prefList b ≠ [] := List.ne_nil_of_mem hacc_J.mem_right
    obtain ⟨loa, hia, ma, hloa, hhia, hma, hlo_a, hhi_a⟩ := hbounds a ha ha_ne
    obtain ⟨lob, hib, mb, hlob, hhib, hmb, hlo_b, hhi_b⟩ := hbounds b hacc_J.lt_right hb_ne
    have hma_eq : ma = b := Option.some.inj (hma.symm.trans hab)
    have hmb_eq : mb = a := Option.some.inj (hmb.symm.trans hba)
    subst ma; subst mb
    have hb_in_c : b ∈ (clampInstance J μ).prefList a := by
      rw [clampInstance_prefList ha, List.mem_filter]
      exact ⟨hacc_J.mem_left, by
        simp only [hloa, hhia, hlob, hhib, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hlo_a, hhi_a⟩, ⟨hlo_b, hhi_b⟩⟩⟩
    have hacc_c : (clampInstance J μ).Acceptable a b :=
      (hwf_c.acceptable_iff (by rw [clampInstance_numAgents]; exact ha)).mpr hb_in_c
    exact ⟨hstab_J.1.ne_partner hab, hacc_c, hba⟩
  refine ⟨⟨μ_tilde⟩, ⟨hmatch_c, fun a ha b hb hbp => ?_⟩, fun i hi => ?_⟩
  · rw [clampInstance_numAgents] at ha hb
    have hsub_a : ((clampInstance J μ).prefList a).Sublist (J.prefList a) := by
      rw [clampInstance_prefList ha]; exact List.filter_sublist
    have hsub_b : ((clampInstance J μ).prefList b).Sublist (J.prefList b) := by
      rw [clampInstance_prefList hb]; exact List.filter_sublist
    have hacc_J : J.Acceptable a b := (hwf.acceptable_iff ha).mpr (hsub_a.subset hbp.2.1.mem_left)
    have hpo_down : ∀ {u v : ℕ}, u < J.numAgents →
        ((clampInstance J μ).prefList u).Sublist (J.prefList u) →
        (clampInstance J μ).PrefersOpt u v ((⟨μ_tilde⟩ : SRIMatching).ofPartner u) →
        J.PrefersOpt u v ((⟨μ_tilde⟩ : SRIMatching).ofPartner u) := by
      intro u v hu hsub hpo
      cases hm : (⟨μ_tilde⟩ : SRIMatching).ofPartner u with
      | none => exact ⟨hsub.subset hpo.1, trivial⟩
      | some w =>
        rw [hm] at hpo
        exact ⟨hsub.subset hpo.1,
          (prefers_of_sublist (hwf.1 u hu) hsub hpo.2.1 hpo.2.2.1).mp hpo.2.2.2⟩
    exact hstab_J.not_blockingPair ⟨hbp.1, hacc_J,
      hpo_down ha hsub_a hbp.2.2.1, hpo_down hb hsub_b hbp.2.2.2⟩
  · constructor
    · intro hs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      exact List.ne_nil_of_mem (hstab_J.1.acceptable hb).mem_left
    · intro hne
      obtain ⟨_, _, m, _, _, hm, _, _⟩ := hbounds i hi hne
      change (μ_tilde.getD i none).isSome
      rw [hm]; rfl

/-- Every stable matching `M` of `clampInstance J μ` is stable in `J`, matches every agent with
non-empty preference list, and assigns each such agent a partner whose rank lies in
`[rank(μ_bot), rank(μ_top)]`. -/
theorem isStable_of_clampInstance_isStable {J : SRIInstance} {μ : List (Option ℕ)}
    {M₀ M : SRIMatching} (hwf : J.IsWellFormed) (hμ : IsBipStable J μ) (hM₀ : J.IsStable M₀)
    (hfull : ∀ i < J.numAgents, (M₀.ofPartner i).isSome ↔ J.prefList i ≠ [])
    (hM : (clampInstance J μ).IsStable M) :
    J.IsStable M ∧
    (∀ i < J.numAgents, (M.ofPartner i).isSome ↔ J.prefList i ≠ []) ∧
    (∀ i < J.numAgents, J.prefList i ≠ [] →
      ∃ lo hi m,
        (bipMeet J μ (bipTranspose J.numAgents μ)).getD i none = some lo ∧
        (bipJoin J μ (bipTranspose J.numAgents μ)).getD i none = some hi ∧
        M.ofPartner i = some m ∧ J.rank i lo ≤ J.rank i m ∧ J.rank i m ≤ J.rank i hi) := by
  set μT := bipTranspose J.numAgents μ
  set μ_bot := bipMeet J μ μT
  set μ_top := bipJoin J μ μT
  obtain ⟨M₁, hM₁_stab, hM₁_full⟩ := clampInstance_admits hwf hμ hM₀ hfull
  have hsame : ∀ i < J.numAgents, (M.ofPartner i).isSome ↔ J.prefList i ≠ [] := by
    intro i hi
    rw [← hM₁_full i hi]
    have hi_c : i < (clampInstance J μ).numAgents := by rw [clampInstance_numAgents]; exact hi
    have hEq := matchedSet_eq_of_isStable hM hM₁_stab
    constructor
    · intro h
      have hm : i ∈ (clampInstance J μ).matchedSet M :=
        mem_matchedSet_iff.mpr ⟨hi_c, Option.isSome_iff_exists.mp h⟩
      rw [hEq, mem_matchedSet_iff] at hm
      exact Option.isSome_iff_exists.mpr hm.2
    · intro h
      have hm : i ∈ (clampInstance J μ).matchedSet M₁ :=
        mem_matchedSet_iff.mpr ⟨hi_c, Option.isSome_iff_exists.mp h⟩
      rw [← hEq, mem_matchedSet_iff] at hm
      exact Option.isSome_iff_exists.mpr hm.2
  have hμT := hμ.transpose hwf
  have hrange : ∀ i < J.numAgents, J.prefList i ≠ [] →
      ∃ lo hi m, μ_bot.getD i none = some lo ∧ μ_top.getD i none = some hi ∧
        M.ofPartner i = some m ∧ J.rank i lo ≤ J.rank i m ∧ J.rank i m ≤ J.rank i hi := by
    intro i hi hne
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((hsame i hi).mpr hne)
    have hm_c : m ∈ (clampInstance J μ).prefList i := (hM.1.acceptable hm).mem_left
    rw [clampInstance_prefList hi, List.mem_filter] at hm_c
    obtain ⟨a, _, ea⟩ := (hμ.1.2.1 i hi).2 hne
    obtain ⟨b, _, eb⟩ := (hμT.1.2.1 i hi).2 hne
    have hbi : μ_bot.getD i none = some (if J.rank i a ≤ J.rank i b then a else b) := by
      rw [bipMeet_getD hi, ea, eb]
    have hti : μ_top.getD i none = some (if J.rank i a ≤ J.rank i b then b else a) := by
      rw [bipJoin_getD hi, ea, eb]
    have hc := hm_c.2
    dsimp only [μ_bot, μ_top, μT] at hbi hti
    rw [hbi, hti] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨_, _, m, hbi, hti, hm, hc.1.1, hc.1.2⟩
  have hmatch_J : J.IsMatching M := by
    refine ⟨by rw [← clampInstance_numAgents J μ]; exact hM.1.1, fun a ha b hab => ?_⟩
    have hacc_c := hM.1.acceptable hab
    have hb_in : b ∈ J.prefList a := by
      have hm := hacc_c.mem_left
      rw [clampInstance_prefList ha, List.mem_filter] at hm; exact hm.1
    exact ⟨hM.1.ne_partner hab, (hwf.acceptable_iff ha).mpr hb_in, hM.1.symm hab⟩
  refine ⟨⟨hmatch_J, fun a ha b hb hbp => ?_⟩, hsame, hrange⟩
  have ha_ne : J.prefList a ≠ [] := List.ne_nil_of_mem hbp.2.1.mem_left
  have hb_ne : J.prefList b ≠ [] := List.ne_nil_of_mem hbp.2.1.mem_right
  obtain ⟨loa, hia, ma, hloa, hhia, hma, hlo_a, hhi_a⟩ := hrange a ha ha_ne
  obtain ⟨lob, hib, mb, hlob, hhib, hmb, hlo_b, hhi_b⟩ := hrange b hb hb_ne
  have hpa := hbp.2.2.1; have hpb := hbp.2.2.2
  rw [hma] at hpa; rw [hmb] at hpb
  have hlt_a : J.rank a b < J.rank a ma :=
    (rank_lt_rank_iff_prefers hbp.2.1.mem_left (hmatch_J.acceptable hma).mem_left).mpr hpa.2
  have hlt_b : J.rank b a < J.rank b mb :=
    (rank_lt_rank_iff_prefers hbp.2.1.mem_right (hmatch_J.acceptable hmb).mem_left).mpr hpb.2
  have hlt_hia : J.rank a b < J.rank a hia := lt_of_lt_of_le hlt_a hhi_a
  have hlt_hib : J.rank b a < J.rank b hib := lt_of_lt_of_le hlt_b hhi_b
  by_cases hboth_lo : J.rank a loa ≤ J.rank a b ∧ J.rank b lob ≤ J.rank b a
  · -- Then `(a, b)` IS present in `clampInstance J μ` and blocks `M` there!
    have hb_in_c : b ∈ (clampInstance J μ).prefList a := by
      rw [clampInstance_prefList ha, List.mem_filter]
      refine ⟨hbp.2.1.mem_left, ?_⟩
      dsimp only [μ_bot, μ_top, μT] at hloa hhia hlob hhib
      rw [hloa, hhia, hlob, hhib]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hboth_lo.1, hlt_hia.le⟩, ⟨hboth_lo.2, hlt_hib.le⟩⟩
    have ha_c : a < (clampInstance J μ).numAgents := by rw [clampInstance_numAgents]; exact ha
    have hb_c : b < (clampInstance J μ).numAgents := by rw [clampInstance_numAgents]; exact hb
    have hacc_c : (clampInstance J μ).Acceptable a b :=
      ((clampInstance_isWellFormed hwf μ).acceptable_iff ha_c).mpr hb_in_c
    have hsub_a : ((clampInstance J μ).prefList a).Sublist (J.prefList a) := by
      rw [clampInstance_prefList ha]; exact List.filter_sublist
    have hsub_b : ((clampInstance J μ).prefList b).Sublist (J.prefList b) := by
      rw [clampInstance_prefList hb]; exact List.filter_sublist
    have hpo_ac : (clampInstance J μ).PrefersOpt a b (M.ofPartner a) := by
      rw [hma]
      exact ⟨hacc_c.mem_left, hacc_c.mem_left, (hM.1.acceptable hma).mem_left,
        (prefers_of_sublist (hwf.1 a ha) hsub_a hacc_c.mem_left (hM.1.acceptable hma).mem_left).mpr
          hpa.2⟩
    have hpo_bc : (clampInstance J μ).PrefersOpt b a (M.ofPartner b) := by
      rw [hmb]
      exact ⟨hacc_c.mem_right, hacc_c.mem_right, (hM.1.acceptable hmb).mem_left,
        (prefers_of_sublist (hwf.1 b hb) hsub_b hacc_c.mem_right (hM.1.acceptable hmb).mem_left).mpr
          hpb.2⟩
    exact hM.not_blockingPair ⟨hbp.1, hacc_c, hpo_ac, hpo_bc⟩
  · -- WLOG one side beats its `μ_bot`; stability of `μ` and `μᵀ` forces the other side `≥ μ_top`.
    have hcontra_side : ∀ {u v lou hiv : ℕ}, u < J.numAgents → v < J.numAgents →
        v ∈ J.prefList u → μ_bot.getD u none = some lou → μ_top.getD v none = some hiv →
        J.rank u v < J.rank u lou → J.rank v u < J.rank v hiv → False := by
      intro u v lou hiv hu hv hv_in hlou hhiv hlt_u hlt_v
      have hu_ne : J.prefList u ≠ [] := List.ne_nil_of_mem hv_in
      have hv_ne : J.prefList v ≠ [] := List.ne_nil_of_mem ((hwf.2.2 u hu v hv).mp hv_in)
      obtain ⟨u1, hu1, eu1⟩ := (hμ.1.2.1 u hu).2 hu_ne
      obtain ⟨u2, hu2, eu2⟩ := (hμT.1.2.1 u hu).2 hu_ne
      obtain ⟨v1, hv1, ev1⟩ := (hμ.1.2.1 v hv).2 hv_ne
      obtain ⟨v2, hv2, ev2⟩ := (hμT.1.2.1 v hv).2 hv_ne
      rw [bipMeet_getD hu, eu1, eu2] at hlou
      rw [bipJoin_getD hv, ev1, ev2] at hhiv
      have hlu := Option.some.inj hlou
      have hhv := Option.some.inj hhiv
      have hpu1 : J.Prefers u v u1 :=
        (rank_lt_rank_iff_prefers hv_in hu1).mp (by split_ifs at hlu <;> subst hlu <;> omega)
      have hpu2 : J.Prefers u v u2 :=
        (rank_lt_rank_iff_prefers hv_in hu2).mp (by split_ifs at hlu <;> subst hlu <;> omega)
      have hinv1 : bipInv J.numAgents μ v = some v2 := by
        rw [← bipTranspose_getD μ hv]; exact ev2
      have hinv2 : bipInv J.numAgents μT v = some v1 := by
        rw [bipInv_transpose hwf hμ.1 hv]; exact ev1
      have hno1 : ¬ J.Prefers v u v2 := fun hp => hμ.2 u hu v hv_in u1 v2 eu1 hinv1 ⟨hpu1, hp⟩
      have hno2 : ¬ J.Prefers v u v1 := fun hp => hμT.2 u hu v hv_in u2 v1 eu2 hinv2 ⟨hpu2, hp⟩
      have hu_in_v : u ∈ J.prefList v := (hwf.2.2 u hu v hv).mp hv_in
      have hr1 : ¬ J.rank v u < J.rank v v2 :=
        fun h => hno1 ((rank_lt_rank_iff_prefers hu_in_v hv2).mp h)
      have hr2 : ¬ J.rank v u < J.rank v v1 :=
        fun h => hno2 ((rank_lt_rank_iff_prefers hu_in_v hv1).mp h)
      split_ifs at hhv <;> subst hhv <;> omega
    by_cases ha_lt : J.rank a b < J.rank a loa
    · exact hcontra_side ha hb hbp.2.1.mem_left hloa hhib ha_lt hlt_hib
    · have hb_lt : J.rank b a < J.rank b lob := by omega
      exact hcontra_side hb ha hbp.2.1.mem_right hlob hhia hb_lt hlt_hia

end Papers.arxiv_2110_02555
