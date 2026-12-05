module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jheng Lin, Cheng-Shang Chang, "PPoL: A
   Periodic Channel Hopping Sequence with Nearly Full Rendezvous Diversity", arXiv:2104.08461
   (v1), https://arxiv.org/abs/2104.08461. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Infinite
public import Papers.arxiv_2104_08461.PPoLSequence

/-!
# Remapped PPoL Channel Hopping Sequences and MTTR Bounds

This module formalizes the remapped PPoL channel hopping construction (`Algorithm 2`), the two-line
rendezvous lemma (`Lemma 2`), the `m ^ 2 + m + 1` (and `N ^ 2 + 3N + 3` when `N + 1` is a prime
power) maximum time-to-rendezvous bound for two commonly available channels (`Theorem 2`), and the
all-common-channel rendezvous corollary when `max(|c₁|, |c₂|) ≤ (N + 2) / 2` (`Corollary 1`) in
`arXiv:2104.08461v1`.

## Main declarations

- `smallestPrimePowGe` and `smallestPrimePowGe_period_eq_of_isPrimePow`: the smallest prime power
  `m ≥ n` and the resulting period `N ^ 2 + 3N + 3` when `n = N + 1` is a prime power.
- `IsValidPPoLRemapping`, `canonicalPPoLRemapping`, and `remappedPPoLSeq`: valid channel remappings
  in Algorithm 2 and the resulting remapped PPoL sequences.
- `mem_rendezvousChannels_two_lines`: two-line rendezvous lemma (`Lemma 2`).
- `rendezvous_remappedPPoL` and `rendezvous_within_MTTR_primePow`: guaranteed rendezvous within
  `m ^ 2 + m + 1` (and `N ^ 2 + 3N + 3` for prime power `N + 1`) time slots when `|c₁ ∩ c₂| ≥ 2`
  (`Theorem 2`).
- `rendezvous_all_common_remappedPPoL`: rendezvous on every common channel when
  `max(|c₁|, |c₂|) ≤ (N + 2) / 2` (`Corollary 1`).

## Source correspondence

- Algorithm 2 (``): `smallestPrimePowGe`, `IsValidPPoLRemapping`,
  `canonicalPPoLRemapping`, `remappedPPoLSeq`.
- Lemma 2 (``, ``, ``):
  `mem_rendezvousChannels_two_lines`.
- Theorem 2 (``): `rendezvous_remappedPPoL`, `rendezvous_within_MTTR_primePow`.
- Corollary 1 (``, ``):
  `rendezvous_all_common_remappedPPoL`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_08461

open scoped Finset

section PrimePowerBound

/-- For every natural number `n`, there exists a prime power `m ≥ n`. -/
theorem exists_primePow_ge (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ IsPrimePow m := by
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  exact ⟨p, hnp, hp.isPrimePow⟩

/-- The smallest prime power `m ≥ n`. -/
@[expose]
noncomputable def smallestPrimePowGe (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_primePow_ge n)

/-- Definitional unfolding of `smallestPrimePowGe`. -/
lemma smallestPrimePowGe_def (n : ℕ) :
    smallestPrimePowGe n = by
      classical
      exact Nat.find (exists_primePow_ge n) := rfl

/-- `smallestPrimePowGe n` is at least `n`. -/
theorem le_smallestPrimePowGe (n : ℕ) : n ≤ smallestPrimePowGe n := by
  classical
  exact (Nat.find_spec (exists_primePow_ge n)).1

/-- `smallestPrimePowGe n` is a prime power. -/
theorem isPrimePow_smallestPrimePowGe (n : ℕ) : IsPrimePow (smallestPrimePowGe n) := by
  classical
  exact (Nat.find_spec (exists_primePow_ge n)).2

/-- Any prime power `m ≥ n` bounds `smallestPrimePowGe n` from above. -/
theorem smallestPrimePowGe_le_of_isPrimePow {n m : ℕ} (hnm : n ≤ m) (hm : IsPrimePow m) :
    smallestPrimePowGe n ≤ m := by
  classical
  exact Nat.find_min' (exists_primePow_ge n) ⟨hnm, hm⟩

/-- When `n` itself is a prime power, `smallestPrimePowGe n = n`. -/
@[simp, grind =]
theorem smallestPrimePowGe_eq_of_isPrimePow {n : ℕ} (hn : IsPrimePow n) :
    smallestPrimePowGe n = n :=
  le_antisymm (smallestPrimePowGe_le_of_isPrimePow le_rfl hn) (le_smallestPrimePowGe n)

/-- When `N + 1` is a prime power and `m = smallestPrimePowGe (N + 1)`, the period
`m ^ 2 + m + 1` equals `N ^ 2 + 3 * N + 3`. -/
theorem smallestPrimePowGe_period_eq_of_isPrimePow {N : ℕ} (hN : IsPrimePow (N + 1)) :
    (smallestPrimePowGe (N + 1)) ^ 2 + smallestPrimePowGe (N + 1) + 1 = N ^ 2 + 3 * N + 3 := by
  rw [smallestPrimePowGe_eq_of_isPrimePow hN]
  ring

end PrimePowerBound

section RemappingDefinition

/-- Canonical embedding of the `N` commonly labeled channels `Fin N` into the `m + 1` PPoL
channels `Fin (m + 1)` when `N + 1 ≤ m`. -/
@[expose]
def embedChannel {N m : ℕ} (hNm : N + 1 ≤ m) : Fin N ↪ Fin (m + 1) :=
  Fin.castLEEmb (by omega)

/-- Characterization of a valid channel remapping `r : Fin (m + 1) → Fin (m + 1)` in Algorithm 2
for a user's nonempty available channel set `avail : Finset (Fin N)`:
- every channel is mapped into `avail.map (embedChannel hNm)`,
- every available channel is left fixed, and
- in Case 2 (`2 * #avail ≤ N + 2`), there is an injective assignment `partner : avail → Fin (m + 1)`
  of unavailable channels (`partner c ∉ avail.map (embedChannel hNm)`) mapped onto each available
  channel (`r (partner c) = embedChannel hNm c.1`). -/
@[expose]
def IsValidPPoLRemapping (N m : ℕ) (hNm : N + 1 ≤ m) (avail : Finset (Fin N))
    (r : Fin (m + 1) → Fin (m + 1)) : Prop :=
  let availExt := avail.map (embedChannel hNm)
  (∀ x : Fin (m + 1), r x ∈ availExt) ∧
  (∀ c ∈ avail, r (embedChannel hNm c) = embedChannel hNm c) ∧
  (2 * #avail ≤ N + 2 →
    ∃ partner : avail → Fin (m + 1),
      Function.Injective partner ∧
      ∀ c : avail, partner c ∉ availExt ∧ r (partner c) = embedChannel hNm c.1)

/-- Definitional unfolding of `IsValidPPoLRemapping`. -/
lemma isValidPPoLRemapping_def (N m : ℕ) (hNm : N + 1 ≤ m) (avail : Finset (Fin N))
    (r : Fin (m + 1) → Fin (m + 1)) :
    IsValidPPoLRemapping N m hNm avail r =
      (let availExt := avail.map (embedChannel hNm)
      (∀ x : Fin (m + 1), r x ∈ availExt) ∧
      (∀ c ∈ avail, r (embedChannel hNm c) = embedChannel hNm c) ∧
      (2 * #avail ≤ N + 2 →
        ∃ partner : avail → Fin (m + 1),
          Function.Injective partner ∧
          ∀ c : avail, partner c ∉ availExt ∧ r (partner c) = embedChannel hNm c.1)) := rfl

/-- Canonical deterministic realization of Algorithm 2's remapping function for any nonempty
available channel set `avail : Finset (Fin N)`. -/
noncomputable def canonicalPPoLRemapping (N m : ℕ) (hNm : N + 1 ≤ m) (avail : Finset (Fin N))
    (havail : avail.Nonempty) (x : Fin (m + 1)) : Fin (m + 1) := by
  classical
  let availExt : Finset (Fin (m + 1)) := avail.map (embedChannel hNm)
  let compExt : Finset (Fin (m + 1)) := Finset.univ \ availExt
  let embA : Fin #availExt ↪o Fin (m + 1) := availExt.orderEmbOfFin rfl
  let embC : Fin #compExt ↪o Fin (m + 1) := compExt.orderEmbOfFin rfl
  exact if hx : x ∈ availExt then x
    else if hcase : 2 * #avail ≤ N + 2 then
      if hidx : ∃ j : Fin #availExt, embC ⟨j.1, by
          have hcardA : #availExt = #avail := Finset.card_map _
          have hcardC : #compExt = (m + 1) - #availExt := by
            simp [compExt, Finset.card_sdiff]
          omega⟩ = x then
        embA (Classical.choose hidx)
      else embedChannel hNm havail.choose
    else embedChannel hNm havail.choose

/-- `canonicalPPoLRemapping` satisfies `IsValidPPoLRemapping` for every nonempty available channel
set `avail`. -/
theorem isValidPPoLRemapping_canonicalPPoLRemapping (N m : ℕ) (hNm : N + 1 ≤ m)
    (avail : Finset (Fin N)) (havail : avail.Nonempty) :
    IsValidPPoLRemapping N m hNm avail (canonicalPPoLRemapping N m hNm avail havail) := by
  classical
  let availExt : Finset (Fin (m + 1)) := avail.map (embedChannel hNm)
  let compExt : Finset (Fin (m + 1)) := Finset.univ \ availExt
  let embA : Fin #availExt ↪o Fin (m + 1) := availExt.orderEmbOfFin rfl
  let embC : Fin #compExt ↪o Fin (m + 1) := compExt.orderEmbOfFin rfl
  have hcardA : #availExt = #avail := Finset.card_map _
  have hcardC : #compExt = (m + 1) - #availExt := by
    simp [compExt, Finset.card_sdiff]
  have hdefault : embedChannel hNm havail.choose ∈ availExt :=
    Finset.mem_map.mpr ⟨havail.choose, havail.choose_spec, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only [canonicalPPoLRemapping]
    split_ifs with hx hcase hidx
    · exact hx
    · exact Finset.orderEmbOfFin_mem availExt rfl _
    · exact hdefault
    · exact hdefault
  · intro c hc
    have hmem : embedChannel hNm c ∈ availExt := Finset.mem_map.mpr ⟨c, hc, rfl⟩
    dsimp only [canonicalPPoLRemapping]
    split_ifs with hnot
    · rfl
    · exact absurd hmem hnot
  · intro hcase
    have hle : #availExt ≤ #compExt := by omega
    let partner : avail → Fin (m + 1) := fun c ↦
      have hcA : embedChannel hNm c.1 ∈ availExt := Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩
      have hrange : embedChannel hNm c.1 ∈ Set.range embA := by
        rw [Finset.range_orderEmbOfFin]
        exact hcA
      let j := Classical.choose hrange
      embC ⟨j.1, lt_of_lt_of_le j.2 hle⟩
    refine ⟨partner, ?_, ?_⟩
    · intro c₁ c₂ hpartner
      have hc₁ : embedChannel hNm c₁.1 ∈ Set.range embA := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_map.mpr ⟨c₁.1, c₁.2, rfl⟩
      have hc₂ : embedChannel hNm c₂.1 ∈ Set.range embA := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_map.mpr ⟨c₂.1, c₂.2, rfl⟩
      dsimp only [partner] at hpartner
      have hj_fin : (⟨(Classical.choose hc₁).1, lt_of_lt_of_le (Classical.choose hc₁).2 hle⟩ :
          Fin #compExt) =
          ⟨(Classical.choose hc₂).1, lt_of_lt_of_le (Classical.choose hc₂).2 hle⟩ :=
        embC.injective hpartner
      have hval_eq : (Classical.choose hc₁).1 = (Classical.choose hc₂).1 :=
        congrArg (Fin.val (n := #compExt)) hj_fin
      have hj : Classical.choose hc₁ = Classical.choose hc₂ := Fin.ext hval_eq
      have hch1 := Classical.choose_spec hc₁
      have hch2 := Classical.choose_spec hc₂
      rw [hj, hch2] at hch1
      exact Subtype.ext ((embedChannel hNm).injective hch1.symm)
    · intro c
      have hcA : embedChannel hNm c.1 ∈ availExt := Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩
      have hrange : embedChannel hNm c.1 ∈ Set.range embA := by
        rw [Finset.range_orderEmbOfFin]
        exact hcA
      let j := Classical.choose hrange
      have hj_spec : embA j = embedChannel hNm c.1 := Classical.choose_spec hrange
      have hmemC : partner c ∈ compExt := Finset.orderEmbOfFin_mem compExt rfl _
      have hnotA : partner c ∉ availExt := (Finset.mem_sdiff.mp hmemC).2
      refine ⟨hnotA, ?_⟩
      dsimp only [canonicalPPoLRemapping]
      have hex : ∃ k : Fin #availExt, embC ⟨k.1, by omega⟩ = partner c := ⟨j, rfl⟩
      split_ifs with h1
      · exact absurd h1 hnotA
      · have hk_eq : Classical.choose hex = j := by
          have hspec := Classical.choose_spec hex
          have hfin : (⟨(Classical.choose hex).1, by omega⟩ : Fin #compExt) =
              ⟨j.1, lt_of_lt_of_le j.2 hle⟩ :=
            embC.injective hspec
          exact Fin.ext (congrArg (Fin.val (n := #compExt)) hfin)
        rw [hk_eq, hj_spec]

/-- The remapped PPoL channel-hopping sequence obtained by post-composing `ppolSeq m hm` with a
remapping function `r : Fin (m + 1) → Fin (m + 1)`. -/
@[expose]
noncomputable def remappedPPoLSeq (m : ℕ) (hm : IsPrimePow m)
    (r : Fin (m + 1) → Fin (m + 1)) (t : ZMod (m ^ 2 + m + 1)) : Fin (m + 1) :=
  r (ppolSeq m hm t)

/-- Definitional unfolding of `remappedPPoLSeq`. -/
lemma remappedPPoLSeq_def (m : ℕ) (hm : IsPrimePow m)
    (r : Fin (m + 1) → Fin (m + 1)) (t : ZMod (m ^ 2 + m + 1)) :
    remappedPPoLSeq m hm r t = r (ppolSeq m hm t) := rfl

/-- If `r` satisfies `IsValidPPoLRemapping N m hNm avail r`, then for every available channel
`c ∈ avail` and every time slot `t` in the punctured pencil line of `c`, `remappedPPoLSeq m hm r t`
equals `embedChannel hNm c`. -/
lemma remappedPPoLSeq_eq_of_mem_puncturedPencilLine {N m : ℕ} (hm : IsPrimePow m)
    (hNm : N + 1 ≤ m) {avail : Finset (Fin N)} {r : Fin (m + 1) → Fin (m + 1)}
    (hr : IsValidPPoLRemapping N m hNm avail r) {c : Fin N} (hc : c ∈ avail)
    {t : ZMod (m ^ 2 + m + 1)}
    (ht : t ∈ puncturedPencilLine (normalizedSingerSet m hm)
      (normalizedSingerEnum m hm (embedChannel hNm c))) :
    remappedPPoLSeq m hm r t = embedChannel hNm c := by
  have hppol : ppolSeq m hm t = embedChannel hNm c := by
    by_cases h0 : embedChannel hNm c = 0
    · rw [h0]
      rw [ppolSeq_def, ppolSeqOfEnum_eq_zero_iff
        (isPerfectDifferenceSet_normalizedSingerSet m hm)
        (mem_normalizedSingerSet_iff m hm)
        (normalizedSingerEnum_zero m hm)]
      rw [h0, normalizedSingerEnum_zero, mem_puncturedPencilLine_iff, add_zero] at ht
      exact ht.2
    · rw [ppolSeq_def, ppolSeqOfEnum_eq_iff_of_ne_zero
        (isPerfectDifferenceSet_normalizedSingerSet m hm)
        (mem_normalizedSingerSet_iff m hm)
        (normalizedSingerEnum_zero m hm) h0]
      exact ht
  rw [remappedPPoLSeq_def, hppol]
  exact hr.2.1 c hc

/-- In Case 2 (`2 * #avail ≤ N + 2`), if `r` satisfies `IsValidPPoLRemapping N m hNm avail r`,
then every available channel `c ∈ avail` appears on at least two distinct punctured pencil lines
`puncturedPencilLine D (a i) ∪ puncturedPencilLine D (a i₂)` with `i₂ ≠ i`. -/
lemma exists_two_lines_of_case2 {N m : ℕ} (hm : IsPrimePow m) (hNm : N + 1 ≤ m)
    {avail : Finset (Fin N)} {r : Fin (m + 1) → Fin (m + 1)}
    (hr : IsValidPPoLRemapping N m hNm avail r) (hcase : 2 * #avail ≤ N + 2)
    {c : Fin N} (hc : c ∈ avail) :
    ∃ i₂ : Fin (m + 1), i₂ ≠ embedChannel hNm c ∧
      ∀ t ∈ puncturedPencilLine (normalizedSingerSet m hm)
          (normalizedSingerEnum m hm (embedChannel hNm c)) ∪
        puncturedPencilLine (normalizedSingerSet m hm) (normalizedSingerEnum m hm i₂),
        remappedPPoLSeq m hm r t = embedChannel hNm c := by
  obtain ⟨partner, _, hpartner⟩ := hr.2.2 hcase
  let cSub : avail := ⟨c, hc⟩
  have hnotA : partner cSub ∉ avail.map (embedChannel hNm) := (hpartner cSub).1
  have hrp : r (partner cSub) = embedChannel hNm c := (hpartner cSub).2
  have hne : partner cSub ≠ embedChannel hNm c := fun h ↦
    hnotA (h ▸ Finset.mem_map.mpr ⟨c, hc, rfl⟩)
  refine ⟨partner cSub, hne, fun t ht ↦ ?_⟩
  rcases Finset.mem_union.mp ht with ht1 | ht2
  · exact remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr hc ht1
  · have hppol : ppolSeq m hm t = partner cSub := by
      by_cases h0 : partner cSub = 0
      · rw [h0]
        rw [ppolSeq_def, ppolSeqOfEnum_eq_zero_iff
          (isPerfectDifferenceSet_normalizedSingerSet m hm)
          (mem_normalizedSingerSet_iff m hm)
          (normalizedSingerEnum_zero m hm)]
        rw [h0, normalizedSingerEnum_zero, mem_puncturedPencilLine_iff, add_zero] at ht2
        exact ht2.2
      · rw [ppolSeq_def, ppolSeqOfEnum_eq_iff_of_ne_zero
          (isPerfectDifferenceSet_normalizedSingerSet m hm)
          (mem_normalizedSingerSet_iff m hm)
          (normalizedSingerEnum_zero m hm) h0]
        exact ht2
    rw [remappedPPoLSeq_def, hppol, hrp]

end RemappingDefinition

section TwoLineRendezvousAndMTTR

/-- Lemma 2 (``): suppose `c₁` takes value `ch` on
`puncturedPencilLine D (a i)` and `c₂` takes value `ch` on
`puncturedPencilLine D (a i) ∪ puncturedPencilLine D (a i₂)` for some `i₂ ≠ i`. Then for every
clock drift `d = a k - a j` with `k ≠ i`, channel `ch` is a rendezvous channel between `c₁` and
`c₂` under drift `d`. -/
theorem mem_rendezvousChannels_two_lines {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {D : Finset (ZMod (m ^ 2 + m + 1))} {a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)}
    (hD : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) D)
    (ha_mem : ∀ x, x ∈ D ↔ ∃ r, a r = x)
    {c₁ c₂ : ZMod (m ^ 2 + m + 1) → α} {ch : α}
    {i i₂ : Fin (m + 1)} (hi₂ : i₂ ≠ i)
    (hc₁ : ∀ t ∈ puncturedPencilLine D (a i), c₁ t = ch)
    (hc₂ : ∀ t ∈ puncturedPencilLine D (a i) ∪ puncturedPencilLine D (a i₂), c₂ t = ch)
    {j k : Fin (m + 1)} (hki : k ≠ i)
    {d : ZMod (m ^ 2 + m + 1)} (hd : d = a k - a j) :
    ch ∈ rendezvousChannels c₁ c₂ d := by
  rw [mem_rendezvousChannels_iff]
  by_cases hji : j ≠ i
  · refine ⟨a j - a i, ?_, ?_⟩
    · apply hc₁
      rw [mem_puncturedPencilLine_iff]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hji), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a j)).mpr ⟨j, rfl⟩
    · apply hc₂
      apply Finset.mem_union_left
      rw [mem_puncturedPencilLine_iff]
      have htd : (a j - a i) + d = a k - a i := by
        rw [hd]
        ring
      rw [htd]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hki), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a k)).mpr ⟨k, rfl⟩
  · push Not at hji
    subst hji
    set δ : ZMod (m ^ 2 + m + 1) := 2 * a j - a i₂ - a k
    have hδ_ne : δ ≠ 0 := by
      intro hδ0
      have heq : a j - a i₂ = a k - a j := by
        calc a j - a i₂ = δ + (a k - a j) := by dsimp [δ]; ring
          _ = a k - a j := by rw [hδ0, zero_add]
      have hne : a k - a j ≠ 0 := sub_ne_zero.mpr (a.injective.ne hki)
      have hjD : a j ∈ D := (ha_mem (a j)).mpr ⟨j, rfl⟩
      have hi₂D : a i₂ ∈ D := (ha_mem (a i₂)).mpr ⟨i₂, rfl⟩
      have hkD : a k ∈ D := (ha_mem (a k)).mpr ⟨k, rfl⟩
      have hjk := (unique_difference_representation hD hjD hi₂D hkD hjD heq (heq ▸ hne)).1
      exact hki (a.injective hjk.symm)
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁D, hx₂D, hx₁₂⟩, _⟩ := existsUnique_sub_eq hD hδ_ne
    obtain ⟨l₁, rfl⟩ := (ha_mem x₁).mp hx₁D
    obtain ⟨l₂, rfl⟩ := (ha_mem x₂).mp hx₂D
    have hl₁_ne : l₁ ≠ j := by
      intro hl₁j
      have heq : a i₂ - a l₂ = a j - a k := by
        calc a i₂ - a l₂ = (a l₁ - a l₂) - δ + (a j - a k) := by rw [hl₁j]; dsimp [δ]; ring
          _ = 0 + (a j - a k) := by rw [hx₁₂, sub_self]
          _ = a j - a k := zero_add _
      have hne : a j - a k ≠ 0 := sub_ne_zero.mpr (a.injective.ne hki.symm)
      have hi₂D : a i₂ ∈ D := (ha_mem (a i₂)).mpr ⟨i₂, rfl⟩
      have hl₂D : a l₂ ∈ D := (ha_mem (a l₂)).mpr ⟨l₂, rfl⟩
      have hjD : a j ∈ D := (ha_mem (a j)).mpr ⟨j, rfl⟩
      have hkD : a k ∈ D := (ha_mem (a k)).mpr ⟨k, rfl⟩
      have hi₂j := (unique_difference_representation hD hi₂D hl₂D hjD hkD heq (heq ▸ hne)).1
      exact hi₂ (a.injective hi₂j)
    have hl₂_ne : l₂ ≠ i₂ := by
      intro hl₂i₂
      have heq : a l₁ - a j = a j - a k := by
        calc a l₁ - a j = (a l₁ - a l₂) - δ + (a j - a k) := by rw [hl₂i₂]; dsimp [δ]; ring
          _ = 0 + (a j - a k) := by rw [hx₁₂, sub_self]
          _ = a j - a k := zero_add _
      have hne : a j - a k ≠ 0 := sub_ne_zero.mpr (a.injective.ne hki.symm)
      have hl₁D : a l₁ ∈ D := (ha_mem (a l₁)).mpr ⟨l₁, rfl⟩
      have hjD : a j ∈ D := (ha_mem (a j)).mpr ⟨j, rfl⟩
      have hkD : a k ∈ D := (ha_mem (a k)).mpr ⟨k, rfl⟩
      have hjk := (unique_difference_representation hD hl₁D hjD hjD hkD heq (heq ▸ hne)).2
      exact hki (a.injective hjk.symm)
    refine ⟨a l₁ - a j, ?_, ?_⟩
    · apply hc₁
      rw [mem_puncturedPencilLine_iff]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hl₁_ne), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a l₁)).mpr ⟨l₁, rfl⟩
    · apply hc₂
      apply Finset.mem_union_right
      rw [mem_puncturedPencilLine_iff]
      have htd : (a l₁ - a j) + d = a l₂ - a i₂ := by
        calc (a l₁ - a j) + d = (a l₁ - a j) + (a k - a j) := by rw [hd]
          _ = (a l₁ - a l₂) - δ + (a l₂ - a i₂) := by dsimp [δ]; ring
          _ = 0 + (a l₂ - a i₂) := by rw [hx₁₂, sub_self]
          _ = a l₂ - a i₂ := zero_add _
      rw [htd]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hl₂_ne), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a l₂)).mpr ⟨l₂, rfl⟩

/-- Theorem 2 (``): if two users with available channel sets
`c₁, c₂ : Finset (Fin N)` have at least two commonly available channels (`2 ≤ #(c₁ ∩ c₂)`) and
use valid remapped PPoL sequences (`Algorithm 2`) with `N + 1 ≤ m` and `IsPrimePow m`, then for
every relative clock drift `d : ZMod (m ^ 2 + m + 1)`, they rendezvous on some commonly available
channel within the period `m ^ 2 + m + 1`. -/
theorem rendezvous_remappedPPoL {N m : ℕ} (hm : IsPrimePow m) (hNm : N + 1 ≤ m)
    {c₁ c₂ : Finset (Fin N)} (hcommon : 2 ≤ #(c₁ ∩ c₂))
    {r₁ r₂ : Fin (m + 1) → Fin (m + 1)}
    (hr₁ : IsValidPPoLRemapping N m hNm c₁ r₁)
    (hr₂ : IsValidPPoLRemapping N m hNm c₂ r₂)
    (d : ZMod (m ^ 2 + m + 1)) :
    ∃ ch ∈ c₁ ∩ c₂, ∃ t : ZMod (m ^ 2 + m + 1),
      remappedPPoLSeq m hm r₁ t = embedChannel hNm ch ∧
      remappedPPoLSeq m hm r₂ (t + d) = embedChannel hNm ch := by
  let D := normalizedSingerSet m hm
  let a := normalizedSingerEnum m hm
  have hD := isPerfectDifferenceSet_normalizedSingerSet m hm
  have ha_mem := mem_normalizedSingerSet_iff m hm
  have ha0 := normalizedSingerEnum_zero m hm
  have hm2 : 2 ≤ m := hm.two_le
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨ch, hch⟩ := Finset.card_pos.mp (by omega : 0 < #(c₁ ∩ c₂))
    rw [Finset.mem_inter] at hch
    have hne_line : (puncturedPencilLine D (a (embedChannel hNm ch))).Nonempty := by
      rw [← Finset.card_pos, puncturedPencilLine_def, Finset.card_erase_of_mem,
        pencilLine_def, card_shiftSet, hD.card]
      · omega
      · rw [zero_mem_pencilLine_iff]
        exact (ha_mem _).mpr ⟨embedChannel hNm ch, rfl⟩
    obtain ⟨t, ht⟩ := hne_line
    refine ⟨ch, Finset.mem_inter.mpr hch, t, ?_, ?_⟩
    · exact remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₁ hch.1 ht
    · rw [add_zero]
      exact remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₂ hch.2 ht
  · by_cases hsum : N + 3 ≤ #c₁ + #c₂
    · have hunion : #(c₁ ∪ c₂) ≤ N := by
        calc #(c₁ ∪ c₂) ≤ #(Finset.univ : Finset (Fin N)) := Finset.card_le_univ _
          _ = N := Finset.card_fin N
      have hcard_inter : 3 ≤ #(c₁ ∩ c₂) := by
        have h := Finset.card_union_add_card_inter c₁ c₂
        omega
      let embCommon : Finset (Fin (m + 1)) := (c₁ ∩ c₂).map (embedChannel hNm)
      have hemb_card : 3 ≤ #embCommon := by
        rwa [Finset.card_map]
      obtain ⟨⟨ak, aj⟩, ⟨hakD, hajD, hd_eq⟩, _⟩ := existsUnique_sub_eq hD hd0
      obtain ⟨k, rfl⟩ := (ha_mem ak).mp hakD
      obtain ⟨j, rfl⟩ := (ha_mem aj).mp hajD
      dsimp only at hd_eq
      have hsub_ne : (embCommon \ {j, k}).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : #(embCommon \ {j, k}) ≥ #embCommon - #({j, k} : Finset (Fin (m + 1))) :=
          Finset.le_card_sdiff _ _
        have h2 : #({j, k} : Finset (Fin (m + 1))) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨i, hi⟩ := hsub_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      obtain ⟨ch, hch, rfl⟩ := Finset.mem_map.mp hi.1
      have hmem_rend := mem_rendezvousChannels_ppolSeqOfEnum hD ha_mem ha0
        (Ne.symm hi.2.1) (Ne.symm hi.2.2) hd_eq.symm
      rw [mem_rendezvousChannels_iff] at hmem_rend
      obtain ⟨t, ht1, ht2⟩ := hmem_rend
      rw [Finset.mem_inter] at hch
      refine ⟨ch, Finset.mem_inter.mpr hch, t, ?_, ?_⟩
      · rw [remappedPPoLSeq_def, ppolSeq_def, ht1]
        exact hr₁.2.1 ch hch.1
      · rw [remappedPPoLSeq_def, ppolSeq_def, ht2]
        exact hr₂.2.1 ch hch.2
    · push Not at hsum
      obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.one_lt_card.mp (by omega : 1 < #(c₁ ∩ c₂))
      by_cases hn2 : 2 * #c₂ ≤ N + 2
      · obtain ⟨α₂, hα₂_ne, hα₂_lines⟩ := exists_two_lines_of_case2 hm hNm hr₂ hn2
          (Finset.mem_inter.mp hα).2
        obtain ⟨β₂, hβ₂_ne, hβ₂_lines⟩ := exists_two_lines_of_case2 hm hNm hr₂ hn2
          (Finset.mem_inter.mp hβ).2
        obtain ⟨⟨ak, aj⟩, ⟨hakD, hajD, hd_eq⟩, _⟩ := existsUnique_sub_eq hD hd0
        obtain ⟨k, rfl⟩ := (ha_mem ak).mp hakD
        obtain ⟨j, rfl⟩ := (ha_mem aj).mp hajD
        dsimp only at hd_eq
        by_cases hkα : k = embedChannel hNm α
        · have hkβ : k ≠ embedChannel hNm β := fun h ↦
            hαβ ((embedChannel hNm).injective (hkα.symm.trans h))
          have hrend := mem_rendezvousChannels_two_lines hD ha_mem hβ₂_ne
            (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₁
              (Finset.mem_inter.mp hβ).1 ht)
            hβ₂_lines hkβ hd_eq.symm
          rw [mem_rendezvousChannels_iff] at hrend
          obtain ⟨t, ht1, ht2⟩ := hrend
          exact ⟨β, hβ, t, ht1, ht2⟩
        · have hrend := mem_rendezvousChannels_two_lines hD ha_mem hα₂_ne
            (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₁
              (Finset.mem_inter.mp hα).1 ht)
            hα₂_lines hkα hd_eq.symm
          rw [mem_rendezvousChannels_iff] at hrend
          obtain ⟨t, ht1, ht2⟩ := hrend
          exact ⟨α, hα, t, ht1, ht2⟩
      · have hn1 : 2 * #c₁ ≤ N + 2 := by omega
        obtain ⟨α₁, hα₁_ne, hα₁_lines⟩ := exists_two_lines_of_case2 hm hNm hr₁ hn1
          (Finset.mem_inter.mp hα).1
        obtain ⟨β₁, hβ₁_ne, hβ₁_lines⟩ := exists_two_lines_of_case2 hm hNm hr₁ hn1
          (Finset.mem_inter.mp hβ).1
        have hnd0 : -d ≠ 0 := neg_ne_zero.mpr hd0
        obtain ⟨⟨ak, aj⟩, ⟨hakD, hajD, hnd_eq⟩, _⟩ := existsUnique_sub_eq hD hnd0
        obtain ⟨k, rfl⟩ := (ha_mem ak).mp hakD
        obtain ⟨j, rfl⟩ := (ha_mem aj).mp hajD
        dsimp only at hnd_eq
        by_cases hkα : k = embedChannel hNm α
        · have hkβ : k ≠ embedChannel hNm β := fun h ↦
            hαβ ((embedChannel hNm).injective (hkα.symm.trans h))
          have hrend := mem_rendezvousChannels_two_lines hD ha_mem hβ₁_ne
            (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₂
              (Finset.mem_inter.mp hβ).2 ht)
            hβ₁_lines hkβ hnd_eq.symm
          rw [← mem_rendezvousChannels_swap_iff, mem_rendezvousChannels_iff] at hrend
          obtain ⟨t, ht1, ht2⟩ := hrend
          exact ⟨β, hβ, t, ht1, ht2⟩
        · have hrend := mem_rendezvousChannels_two_lines hD ha_mem hα₁_ne
            (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₂
              (Finset.mem_inter.mp hα).2 ht)
            hα₁_lines hkα hnd_eq.symm
          rw [← mem_rendezvousChannels_swap_iff, mem_rendezvousChannels_iff] at hrend
          obtain ⟨t, ht1, ht2⟩ := hrend
          exact ⟨α, hα, t, ht1, ht2⟩

/-- MTTR bound (`N ^ 2 + 3 * N + 3`) when `N + 1` is a prime power and
`m = smallestPrimePowGe (N + 1)` (`Theorem 2`): for any natural clock drift `d : ℕ`, the periodic
remapped PPoL sequences rendezvous on a common channel at some time slot `t < N ^ 2 + 3 * N + 3`. -/
theorem rendezvous_within_MTTR_primePow {N : ℕ} (hN : IsPrimePow (N + 1))
    {c₁ c₂ : Finset (Fin N)} (hcommon : 2 ≤ #(c₁ ∩ c₂))
    {r₁ r₂ : Fin (smallestPrimePowGe (N + 1) + 1) → Fin (smallestPrimePowGe (N + 1) + 1)}
    (hr₁ : IsValidPPoLRemapping N (smallestPrimePowGe (N + 1)) (le_smallestPrimePowGe (N + 1))
      c₁ r₁)
    (hr₂ : IsValidPPoLRemapping N (smallestPrimePowGe (N + 1)) (le_smallestPrimePowGe (N + 1))
      c₂ r₂)
    (d : ℕ) :
    ∃ ch ∈ c₁ ∩ c₂, ∃ t < N ^ 2 + 3 * N + 3,
      remappedPPoLSeq (smallestPrimePowGe (N + 1)) (isPrimePow_smallestPrimePowGe (N + 1))
        r₁ t = embedChannel (le_smallestPrimePowGe (N + 1)) ch ∧
      remappedPPoLSeq (smallestPrimePowGe (N + 1)) (isPrimePow_smallestPrimePowGe (N + 1))
        r₂ ((t + d : ℕ)) = embedChannel (le_smallestPrimePowGe (N + 1)) ch := by
  set m := smallestPrimePowGe (N + 1)
  have hm : IsPrimePow m := isPrimePow_smallestPrimePowGe (N + 1)
  have hNm : N + 1 ≤ m := le_smallestPrimePowGe (N + 1)
  have hp_eq : m ^ 2 + m + 1 = N ^ 2 + 3 * N + 3 :=
    smallestPrimePowGe_period_eq_of_isPrimePow hN
  obtain ⟨ch, hch, tMod, ht1, ht2⟩ :=
    rendezvous_remappedPPoL hm hNm hcommon hr₁ hr₂ (d : ZMod (m ^ 2 + m + 1))
  refine ⟨ch, hch, tMod.val, hp_eq ▸ tMod.val_lt, ?_, ?_⟩
  · simpa [ZMod.natCast_zmod_val] using ht1
  · simpa [Nat.cast_add, ZMod.natCast_zmod_val] using ht2

/-- Corollary 1 (``): if both users have at most `(N + 2) / 2` available
channels (`2 * max #c₁ #c₂ ≤ N + 2`), then they are guaranteed to rendezvous on every commonly
available channel `ch ∈ c₁ ∩ c₂` within `m ^ 2 + m + 1` time slots for every clock drift `d`. -/
theorem rendezvous_all_common_remappedPPoL {N m : ℕ} (hm : IsPrimePow m) (hNm : N + 1 ≤ m)
    {c₁ c₂ : Finset (Fin N)} (hmax : 2 * max #c₁ #c₂ ≤ N + 2)
    {r₁ r₂ : Fin (m + 1) → Fin (m + 1)}
    (hr₁ : IsValidPPoLRemapping N m hNm c₁ r₁)
    (hr₂ : IsValidPPoLRemapping N m hNm c₂ r₂)
    {ch : Fin N} (hch : ch ∈ c₁ ∩ c₂) (d : ZMod (m ^ 2 + m + 1)) :
    ∃ t : ZMod (m ^ 2 + m + 1),
      remappedPPoLSeq m hm r₁ t = embedChannel hNm ch ∧
      remappedPPoLSeq m hm r₂ (t + d) = embedChannel hNm ch := by
  let D := normalizedSingerSet m hm
  let a := normalizedSingerEnum m hm
  have hD := isPerfectDifferenceSet_normalizedSingerSet m hm
  have ha_mem := mem_normalizedSingerSet_iff m hm
  have hm2 : 2 ≤ m := hm.two_le
  rw [Finset.mem_inter] at hch
  have hn1 : 2 * #c₁ ≤ N + 2 := by
    have := Nat.le_max_left #c₁ #c₂
    omega
  have hn2 : 2 * #c₂ ≤ N + 2 := by
    have := Nat.le_max_right #c₁ #c₂
    omega
  obtain ⟨i₁, hi₁_ne, hi₁_lines⟩ := exists_two_lines_of_case2 hm hNm hr₁ hn1 hch.1
  obtain ⟨i₂, hi₂_ne, hi₂_lines⟩ := exists_two_lines_of_case2 hm hNm hr₂ hn2 hch.2
  by_cases hd0 : d = 0
  · subst hd0
    have hne_line : (puncturedPencilLine D (a (embedChannel hNm ch))).Nonempty := by
      rw [← Finset.card_pos, puncturedPencilLine_def, Finset.card_erase_of_mem,
        pencilLine_def, card_shiftSet, hD.card]
      · omega
      · rw [zero_mem_pencilLine_iff]
        exact (ha_mem _).mpr ⟨embedChannel hNm ch, rfl⟩
    obtain ⟨t, ht⟩ := hne_line
    refine ⟨t, ?_, ?_⟩
    · exact remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₁ hch.1 ht
    · rw [add_zero]
      exact remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₂ hch.2 ht
  · obtain ⟨⟨ak, aj⟩, ⟨hakD, hajD, hd_eq⟩, _⟩ := existsUnique_sub_eq hD hd0
    obtain ⟨k, rfl⟩ := (ha_mem ak).mp hakD
    obtain ⟨j, rfl⟩ := (ha_mem aj).mp hajD
    dsimp only at hd_eq
    by_cases hki : k = embedChannel hNm ch
    · have hji : j ≠ embedChannel hNm ch := by
        intro hj_eq
        apply hd0
        rw [← hd_eq, hki, hj_eq, sub_self]
      have hnd_eq : -d = a j - a k := by
        rw [← hd_eq]
        ring
      have hrend := mem_rendezvousChannels_two_lines hD ha_mem hi₁_ne
        (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₂ hch.2 ht)
        hi₁_lines hji hnd_eq
      rw [← mem_rendezvousChannels_swap_iff, mem_rendezvousChannels_iff] at hrend
      exact hrend
    · have hrend := mem_rendezvousChannels_two_lines hD ha_mem hi₂_ne
        (fun t ht ↦ remappedPPoLSeq_eq_of_mem_puncturedPencilLine hm hNm hr₁ hch.1 ht)
        hi₂_lines hki hd_eq.symm
      rw [mem_rendezvousChannels_iff] at hrend
      exact hrend

end TwoLineRendezvousAndMTTR

end Papers.arxiv_2104_08461
