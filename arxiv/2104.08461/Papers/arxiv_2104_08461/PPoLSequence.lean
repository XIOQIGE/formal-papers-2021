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

public import Papers.arxiv_2104_08461.DifferenceSetPlane

/-!
# The PPoL Channel Hopping Sequence and Rendezvous Diversity

This module formalizes periodic channel hopping (CH) sequences, degree-of-rendezvous (`DoR(d)`),
the period lower bound for full rendezvous diversity, the PPoL construction from packing a pencil of
lines in a finite projective plane, its `DoR(d) ≥ m - 1` lower bound, and the `m = 3, p = 13`
benchmark example (`arXiv:2104.08461v1`).

## Main declarations

- `rendezvousChannels` and `degreeOfRendezvous`: common rendezvous channels and `DoR(d)` under
  clock drift `d : ZMod p`.
- `HasFullRendezvousDiversity` and `fullRendezvousDiversity_period_ge`: full rendezvous diversity
  and the `N ^ 2 + N ≤ p` period lower bound for `N ≥ 2` channels.
- `ppolSeqOfEnum` and `ppolSeq`: the PPoL channel hopping sequence (`Algorithm 1`).
- `mem_rendezvousChannels_ppolSeqOfEnum`: rendezvous criterion for channel `i` (`Lemma 1`).
- `degreeOfRendezvous_ppolSeq_ge`: the `m - 1 ≤ DoR(d)` bound for prime powers `m` (`Theorem 1`).
- `exampleDiffSetThirteen` and `degreeOfRendezvous_examplePPoLSeqThirteen`: exact verification of
  the `D = {0, 1, 4, 6} ⊆ ZMod 13` benchmark (`Table I`).

## Source correspondence

- Section I (``): `rendezvousChannels`, `degreeOfRendezvous`,
  `HasFullRendezvousDiversity`, `fullRendezvousDiversity_period_ge`.
- Algorithm 1 (``, ``): `ppolSeqOfEnum`, `ppolSeq`.
- Table I (``): `exampleDiffSetThirteen`,
  `degreeOfRendezvous_examplePPoLSeqThirteen`.
- Lemma 1 (``, ``):
  `mem_rendezvousChannels_ppolSeqOfEnum`.
- Theorem 1 (``): `degreeOfRendezvous_ppolSeq_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_08461

open scoped Finset

section RendezvousDefinitions

/-- The set of rendezvous channels between two periodic channel-hopping sequences
`c₁, c₂ : ZMod p → α` under relative clock drift `d : ZMod p`. -/
@[expose]
def rendezvousChannels {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c₁ c₂ : ZMod p → α) (d : ZMod p) : Finset α :=
  Finset.univ.filter fun i ↦ ∃ t : ZMod p, c₁ t = i ∧ c₂ (t + d) = i

/-- Definitional unfolding of `rendezvousChannels`. -/
lemma rendezvousChannels_def {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c₁ c₂ : ZMod p → α) (d : ZMod p) :
    rendezvousChannels c₁ c₂ d =
      Finset.univ.filter fun i ↦ ∃ t : ZMod p, c₁ t = i ∧ c₂ (t + d) = i := rfl

/-- Membership characterization for `rendezvousChannels`. -/
@[simp, grind =]
lemma mem_rendezvousChannels_iff {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : ZMod p → α} {d : ZMod p} {i : α} :
    i ∈ rendezvousChannels c₁ c₂ d ↔ ∃ t : ZMod p, c₁ t = i ∧ c₂ (t + d) = i := by
  simp [rendezvousChannels]

/-- Symmetry of `rendezvousChannels` under swapping `c₁`, `c₂` and negating clock drift `d`. -/
lemma mem_rendezvousChannels_swap_iff {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : ZMod p → α} {d : ZMod p} {i : α} :
    i ∈ rendezvousChannels c₁ c₂ d ↔ i ∈ rendezvousChannels c₂ c₁ (-d) := by
  simp only [mem_rendezvousChannels_iff]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t + d, h2, ?_⟩
    simpa [add_assoc] using h1
  · rintro ⟨t', h2, h1⟩
    refine ⟨t' + -d, h1, ?_⟩
    simpa [add_assoc] using h2

/-- The degree-of-rendezvous `DoR(d)` of a periodic channel-hopping sequence `c : ZMod p → α`
under relative clock drift `d : ZMod p`. -/
@[expose]
def degreeOfRendezvous {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c : ZMod p → α) (d : ZMod p) : ℕ :=
  #(rendezvousChannels c c d)

/-- Definitional unfolding of `degreeOfRendezvous`. -/
lemma degreeOfRendezvous_def {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c : ZMod p → α) (d : ZMod p) :
    degreeOfRendezvous c d = #(rendezvousChannels c c d) := rfl

/-- A periodic channel-hopping sequence `c : ZMod p → α` achieves full rendezvous diversity if
`degreeOfRendezvous c d = Fintype.card α` for every nonzero clock drift `d : ZMod p`. -/
@[expose]
def HasFullRendezvousDiversity {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c : ZMod p → α) : Prop :=
  ∀ d : ZMod p, d ≠ 0 → degreeOfRendezvous c d = Fintype.card α

/-- Definitional unfolding of `HasFullRendezvousDiversity`. -/
lemma hasFullRendezvousDiversity_def {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    (c : ZMod p → α) :
    HasFullRendezvousDiversity c =
      (∀ d : ZMod p, d ≠ 0 → degreeOfRendezvous c d = Fintype.card α) := rfl

/-- Characterization of `HasFullRendezvousDiversity`. -/
@[simp, grind =]
lemma hasFullRendezvousDiversity_iff {p : ℕ} [NeZero p] {α : Type*} [Fintype α] [DecidableEq α]
    {c : ZMod p → α} :
    HasFullRendezvousDiversity c ↔
      ∀ d : ZMod p, d ≠ 0 → degreeOfRendezvous c d = Fintype.card α := Iff.rfl

/-- Period lower bound for full rendezvous diversity: if `N = Fintype.card α ≥ 2`, period `p ≥ 2`,
and `c : ZMod p → α` achieves full rendezvous diversity, then `N ^ 2 + N ≤ p` (and in particular
`N ^ 2 < p`). -/
theorem fullRendezvousDiversity_period_ge {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {α : Type*}
    [Fintype α] [DecidableEq α] (hN : 2 ≤ Fintype.card α) {c : ZMod p → α}
    (hfull : HasFullRendezvousDiversity c) :
    (Fintype.card α) ^ 2 + Fintype.card α ≤ p := by
  set N := Fintype.card α
  let fiber : α → Finset (ZMod p) := fun i ↦ Finset.univ.filter fun t ↦ c t = i
  have hsum : ∑ i : α, #(fiber i) = p := by
    have hpart : (Finset.univ : Finset α).biUnion fiber = Finset.univ := by
      ext t
      simp [fiber]
    calc ∑ i : α, #(fiber i) = #((Finset.univ : Finset α).biUnion fiber) := by
          rw [Finset.card_biUnion]
          intro i _ j _ hij
          simp only [Function.onFun, Finset.disjoint_left, fiber, Finset.mem_filter]
          rintro t ⟨_, hti⟩ ⟨_, htj⟩
          exact hij (hti.symm.trans htj)
      _ = #(Finset.univ : Finset (ZMod p)) := by rw [hpart]
      _ = p := ZMod.card p
  have hex_min : ∃ i₀ : α, N * #(fiber i₀) ≤ p := by
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega : 0 < N)
    by_contra hno
    push Not at hno
    have hlt : ∑ _i : α, p < ∑ i : α, N * #(fiber i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum] at hlt
    have hN_eq : Fintype.card α = N := rfl
    rw [hN_eq] at hlt
    omega
  obtain ⟨i₀, hi₀⟩ := hex_min
  have hdiff_bound : p - 1 ≤ #(fiber i₀) * (#(fiber i₀) - 1) := by
    let S := fiber i₀
    let nz : Finset (ZMod p) := Finset.univ.erase 0
    have hsub : nz ⊆ S.offDiag.image fun q ↦ q.2 - q.1 := by
      intro d hd
      rw [Finset.mem_erase] at hd
      have hdeg := hfull d hd.1
      rw [degreeOfRendezvous_def] at hdeg
      have hall : rendezvousChannels c c d = Finset.univ :=
        Finset.eq_univ_of_card _ hdeg
      have hi₀_mem : i₀ ∈ rendezvousChannels c c d := hall ▸ Finset.mem_univ i₀
      rw [mem_rendezvousChannels_iff] at hi₀_mem
      obtain ⟨t, ht1, ht2⟩ := hi₀_mem
      rw [Finset.mem_image]
      refine ⟨(t, t + d), Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩, add_sub_cancel_left t d⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ (t + d), ht2⟩
      · intro heq
        apply hd.1
        have h0 : t + d - t = t - t := congrArg (· - t) heq.symm
        simpa using h0
    calc p - 1 = #nz := by simp [nz, ZMod.card]
      _ ≤ #(S.offDiag.image fun q ↦ q.2 - q.1) := Finset.card_le_card hsub
      _ ≤ #S.offDiag := Finset.card_image_le
      _ = #S * #S - #S := Finset.offDiag_card S
      _ = #S * (#S - 1) := (Nat.mul_sub_one #S #S).symm
  set k := #(fiber i₀)
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with hk0 | hk1'
    · rw [hk0] at hdiff_bound
      simp at hdiff_bound
      omega
    · rw [hk1'] at hdiff_bound
      simp at hdiff_bound
      omega
  have hp_le : p ≤ k * (k - 1) + 1 := by omega
  have hNk : N * k ≤ k * (k - 1) + 1 := le_trans hi₀ hp_le
  have hN_lt_k : N + 1 ≤ k := by
    zify [show 1 ≤ k by omega] at hNk
    nlinarith
  have hsq : N ^ 2 + N = N * (N + 1) := by ring
  rw [hsq]
  exact le_trans (Nat.mul_le_mul_left N hN_lt_k) hi₀

end RendezvousDefinitions

section PPoLConstruction

/-- Algorithm 1 (``): the PPoL channel hopping sequence associated to a
`(m ^ 2 + m + 1, m + 1, 1)`-perfect difference set `D` with `0 ∈ D` and an enumeration
`a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)` with `a 0 = 0`. Channel `0` is assigned to `D` and
channel `i ≠ 0` is assigned to `puncturedPencilLine D (a i)`. -/
@[expose]
noncomputable def ppolSeqOfEnum {m : ℕ} (D : Finset (ZMod (m ^ 2 + m + 1)))
    (a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)) (t : ZMod (m ^ 2 + m + 1)) : Fin (m + 1) := by
  classical
  exact if t ∈ D then 0
    else if h : ∃ i : Fin (m + 1), i ≠ 0 ∧ t ∈ puncturedPencilLine D (a i) then
      Classical.choose h
    else 0

/-- Definitional unfolding of `ppolSeqOfEnum`. -/
lemma ppolSeqOfEnum_def {m : ℕ} (D : Finset (ZMod (m ^ 2 + m + 1)))
    (a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)) (t : ZMod (m ^ 2 + m + 1)) :
    ppolSeqOfEnum D a t = by
      classical
      exact if t ∈ D then 0
        else if h : ∃ i : Fin (m + 1), i ≠ 0 ∧ t ∈ puncturedPencilLine D (a i) then
          Classical.choose h
        else 0 := rfl

/-- Characterization of when `ppolSeqOfEnum D a t = 0`: precisely when `t ∈ D`. -/
lemma ppolSeqOfEnum_eq_zero_iff {m : ℕ} {D : Finset (ZMod (m ^ 2 + m + 1))}
    {a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)}
    (hD : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) D)
    (ha_mem : ∀ x, x ∈ D ↔ ∃ i, a i = x) (ha0 : a 0 = 0)
    (t : ZMod (m ^ 2 + m + 1)) :
    ppolSeqOfEnum D a t = 0 ↔ t ∈ D := by
  classical
  have h0D : (0 : ZMod (m ^ 2 + m + 1)) ∈ D := (ha_mem 0).mpr ⟨0, ha0⟩
  simp only [ppolSeqOfEnum]
  split_ifs with htD hex
  · exact iff_of_true rfl htD
  · exact iff_of_false (Classical.choose_spec hex).1 htD
  · exfalso
    rcases existsUnique_pencil_mem hD h0D t with ⟨h1, _⟩ | ⟨_, x, ⟨hx, htx⟩, _⟩
    · exact htD h1
    · rw [Finset.mem_erase] at hx
      obtain ⟨i, rfl⟩ := (ha_mem x).mp hx.2
      have hi0 : i ≠ 0 := fun h ↦ hx.1 (h ▸ ha0)
      exact hex ⟨i, hi0, htx⟩

/-- Characterization of when `ppolSeqOfEnum D a t = i` for `i ≠ 0`: precisely when
`t ∈ puncturedPencilLine D (a i)`. -/
lemma ppolSeqOfEnum_eq_iff_of_ne_zero {m : ℕ} {D : Finset (ZMod (m ^ 2 + m + 1))}
    {a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)}
    (hD : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) D)
    (ha_mem : ∀ x, x ∈ D ↔ ∃ i, a i = x) (ha0 : a 0 = 0)
    {i : Fin (m + 1)} (hi : i ≠ 0) (t : ZMod (m ^ 2 + m + 1)) :
    ppolSeqOfEnum D a t = i ↔ t ∈ puncturedPencilLine D (a i) := by
  classical
  have h0D : (0 : ZMod (m ^ 2 + m + 1)) ∈ D := (ha_mem 0).mpr ⟨0, ha0⟩
  have haiD : a i ∈ D := (ha_mem (a i)).mpr ⟨i, rfl⟩
  have hai0 : a i ≠ 0 := fun h ↦ hi (a.injective (h.trans ha0.symm))
  simp only [ppolSeqOfEnum]
  split_ifs with htD hex
  · constructor
    · intro h0
      exact absurd h0.symm hi
    · intro hti
      exact absurd htD (Finset.disjoint_left.mp
        (disjoint_self_puncturedPencilLine hD h0D haiD hai0) · hti)
  · constructor
    · rintro rfl
      exact (Classical.choose_spec hex).2
    · intro hti
      set j := Classical.choose hex
      have hj : j ≠ 0 ∧ t ∈ puncturedPencilLine D (a j) := Classical.choose_spec hex
      have hajD : a j ∈ D := (ha_mem (a j)).mpr ⟨j, rfl⟩
      by_contra hji
      have hdisj := disjoint_puncturedPencilLine hD hajD haiD (a.injective.ne hji)
      exact Finset.disjoint_left.mp hdisj hj.2 hti
  · constructor
    · intro h0
      exact absurd h0.symm hi
    · intro hti
      exact absurd ⟨i, hi, hti⟩ hex

/-- Canonical normalized Singer `(m ^ 2 + m + 1, m + 1, 1)`-perfect difference set and its
increasing enumeration `a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)` with `a 0 = 0` and `a 1 = 1`,
defined for any prime power `m`. -/
noncomputable def normalizedSingerPair (m : ℕ) (hm : IsPrimePow m) :
    { pair : Finset (ZMod (m ^ 2 + m + 1)) × (Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)) //
      IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) pair.1 ∧
      (∀ x, x ∈ pair.1 ↔ ∃ i, pair.2 i = x) ∧
      StrictMono (fun i ↦ (pair.2 i).val) ∧
      pair.2 0 = 0 ∧
      pair.2 ⟨1, by have := hm.two_le; omega⟩ = 1 } := by
  classical
  have hm1 : 1 ≤ m := by have := hm.two_le; omega
  have hSinger : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) (Finset.singerDifferenceSet m) :=
    Finset.isDifferenceSet_singerDifferenceSet hm
  have hex := exists_normalized_perfectDifferenceSet hm1 hSinger
  exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
    Classical.choose_spec (Classical.choose_spec hex)⟩

/-- The canonical normalized Singer difference set for a prime power `m`. -/
noncomputable def normalizedSingerSet (m : ℕ) (hm : IsPrimePow m) :
    Finset (ZMod (m ^ 2 + m + 1)) :=
  (normalizedSingerPair m hm).1.1

/-- The canonical increasing enumeration `Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)` of
`normalizedSingerSet m hm`. -/
noncomputable def normalizedSingerEnum (m : ℕ) (hm : IsPrimePow m) :
    Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1) :=
  (normalizedSingerPair m hm).1.2

/-- `normalizedSingerSet m hm` is a `(m ^ 2 + m + 1, m + 1, 1)`-perfect difference set. -/
theorem isPerfectDifferenceSet_normalizedSingerSet (m : ℕ) (hm : IsPrimePow m) :
    IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) (normalizedSingerSet m hm) :=
  (normalizedSingerPair m hm).2.1

/-- Membership in `normalizedSingerSet m hm` is characterized by the range of
`normalizedSingerEnum m hm`. -/
lemma mem_normalizedSingerSet_iff (m : ℕ) (hm : IsPrimePow m) (x : ZMod (m ^ 2 + m + 1)) :
    x ∈ normalizedSingerSet m hm ↔ ∃ i, normalizedSingerEnum m hm i = x :=
  (normalizedSingerPair m hm).2.2.1 x

/-- The zeroth element of `normalizedSingerEnum m hm` is `0`. -/
@[simp, grind =]
lemma normalizedSingerEnum_zero (m : ℕ) (hm : IsPrimePow m) :
    normalizedSingerEnum m hm 0 = 0 :=
  (normalizedSingerPair m hm).2.2.2.2.1

/-- The first element of `normalizedSingerEnum m hm` is `1`. -/
@[simp, grind =]
lemma normalizedSingerEnum_one (m : ℕ) (hm : IsPrimePow m) :
    normalizedSingerEnum m hm ⟨1, by have := hm.two_le; omega⟩ = 1 :=
  (normalizedSingerPair m hm).2.2.2.2.2

/-- Algorithm 1 (``): the canonical PPoL channel-hopping sequence of period
`m ^ 2 + m + 1` on `m + 1` channels for a prime power `m`. -/
@[expose]
noncomputable def ppolSeq (m : ℕ) (hm : IsPrimePow m) :
    ZMod (m ^ 2 + m + 1) → Fin (m + 1) :=
  ppolSeqOfEnum (normalizedSingerSet m hm) (normalizedSingerEnum m hm)

/-- Definitional unfolding of `ppolSeq`. -/
lemma ppolSeq_def (m : ℕ) (hm : IsPrimePow m) :
    ppolSeq m hm = ppolSeqOfEnum (normalizedSingerSet m hm) (normalizedSingerEnum m hm) := rfl

/-- Lemma 1 (``): if `d = a k - a j` in `ZMod (m ^ 2 + m + 1)` with `j ≠ i`
and `k ≠ i`, then channel `i` is a rendezvous channel of `ppolSeqOfEnum D a` under clock drift `d`,
witnessed at time slot `t = a j - a i`. -/
theorem mem_rendezvousChannels_ppolSeqOfEnum {m : ℕ} {D : Finset (ZMod (m ^ 2 + m + 1))}
    {a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)}
    (hD : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) D)
    (ha_mem : ∀ x, x ∈ D ↔ ∃ i, a i = x) (ha0 : a 0 = 0)
    {i j k : Fin (m + 1)} (hji : j ≠ i) (hki : k ≠ i)
    {d : ZMod (m ^ 2 + m + 1)} (hd : d = a k - a j) :
    i ∈ rendezvousChannels (ppolSeqOfEnum D a) (ppolSeqOfEnum D a) d := by
  rw [mem_rendezvousChannels_iff]
  refine ⟨a j - a i, ?_, ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      rw [ppolSeqOfEnum_eq_zero_iff hD ha_mem ha0, ha0, sub_zero]
      exact (ha_mem (a j)).mpr ⟨j, rfl⟩
    · rw [ppolSeqOfEnum_eq_iff_of_ne_zero hD ha_mem ha0 hi0, mem_puncturedPencilLine_iff]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hji), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a j)).mpr ⟨j, rfl⟩
  · have htd : (a j - a i) + d = a k - a i := by
      rw [hd]
      ring
    rw [htd]
    by_cases hi0 : i = 0
    · subst hi0
      rw [ppolSeqOfEnum_eq_zero_iff hD ha_mem ha0, ha0, sub_zero]
      exact (ha_mem (a k)).mpr ⟨k, rfl⟩
    · rw [ppolSeqOfEnum_eq_iff_of_ne_zero hD ha_mem ha0 hi0, mem_puncturedPencilLine_iff]
      refine ⟨sub_ne_zero.mpr (a.injective.ne hki), ?_⟩
      rw [sub_add_cancel]
      exact (ha_mem (a k)).mpr ⟨k, rfl⟩

/-- Theorem 1 (``, general perfect-difference-set form): for any nonzero clock
drift `d : ZMod (m ^ 2 + m + 1)`, `degreeOfRendezvous (ppolSeqOfEnum D a) d ≥ m - 1`. -/
theorem degreeOfRendezvous_ppolSeqOfEnum_ge {m : ℕ} {D : Finset (ZMod (m ^ 2 + m + 1))}
    {a : Fin (m + 1) ↪ ZMod (m ^ 2 + m + 1)}
    (hD : IsPerfectDifferenceSet (m ^ 2 + m + 1) (m + 1) D)
    (ha_mem : ∀ x, x ∈ D ↔ ∃ i, a i = x) (ha0 : a 0 = 0)
    {d : ZMod (m ^ 2 + m + 1)} (hd : d ≠ 0) :
    m - 1 ≤ degreeOfRendezvous (ppolSeqOfEnum D a) d := by
  obtain ⟨⟨ak, aj⟩, ⟨hakD, hajD, hd_eq⟩, _⟩ := existsUnique_sub_eq hD hd
  obtain ⟨k, rfl⟩ := (ha_mem ak).mp hakD
  obtain ⟨j, rfl⟩ := (ha_mem aj).mp hajD
  have hsub : ((Finset.univ.erase j).erase k) ⊆
      rendezvousChannels (ppolSeqOfEnum D a) (ppolSeqOfEnum D a) d := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    exact mem_rendezvousChannels_ppolSeqOfEnum hD ha_mem ha0 hi.2.1.symm hi.1.symm hd_eq.symm
  rw [degreeOfRendezvous_def]
  calc m - 1 ≤ #((Finset.univ.erase j).erase k) := by
        have h1 : #(Finset.univ.erase j : Finset (Fin (m + 1))) = m := by simp
        by_cases hkj : k ∈ (Finset.univ.erase j : Finset (Fin (m + 1)))
        · rw [Finset.card_erase_of_mem hkj, h1]
        · rw [Finset.erase_eq_of_notMem hkj, h1]
          omega
    _ ≤ #(rendezvousChannels (ppolSeqOfEnum D a) (ppolSeqOfEnum D a) d) :=
        Finset.card_le_card hsub

/-- Theorem 1 (``): for any prime power `m` and any nonzero clock drift
`d : ZMod (m ^ 2 + m + 1)`, the degree-of-rendezvous `DoR(d)` of `ppolSeq m hm` on `m + 1`
channels is at least `m - 1`. -/
theorem degreeOfRendezvous_ppolSeq_ge (m : ℕ) (hm : IsPrimePow m)
    {d : ZMod (m ^ 2 + m + 1)} (hd : d ≠ 0) :
    m - 1 ≤ degreeOfRendezvous (ppolSeq m hm) d :=
  degreeOfRendezvous_ppolSeqOfEnum_ge
    (isPerfectDifferenceSet_normalizedSingerSet m hm)
    (mem_normalizedSingerSet_iff m hm)
    (normalizedSingerEnum_zero m hm) hd

end PPoLConstruction

section BenchmarkTableI

/-- The `(13, 4, 1)`-perfect difference set `D = {0, 1, 4, 6} ⊆ ZMod 13` from Table I (`m = 3`). -/
@[expose]
def exampleDiffSetThirteen : Finset (ZMod 13) := {0, 1, 4, 6}

/-- Increasing enumeration `0 ↦ 0, 1 ↦ 1, 2 ↦ 4, 3 ↦ 6` of `exampleDiffSetThirteen`. -/
@[expose]
def exampleEnumThirteen : Fin 4 ↪ ZMod 13 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 6
  inj' := by decide

/-- `exampleDiffSetThirteen` is a `(13, 4, 1)`-perfect difference set. -/
theorem isPerfectDifferenceSet_exampleDiffSetThirteen :
    IsPerfectDifferenceSet 13 4 exampleDiffSetThirteen :=
  Finset.isDifferenceSet_zero_one_four_six_zmod_thirteen

/-- Membership in `exampleDiffSetThirteen` is characterized by the range of
`exampleEnumThirteen`. -/
lemma mem_exampleDiffSetThirteen_iff (x : ZMod 13) :
    x ∈ exampleDiffSetThirteen ↔ ∃ i, exampleEnumThirteen i = x := by
  constructor
  · intro hx
    simp only [exampleDiffSetThirteen, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> decide

/-- Explicit 13-element sequence `[0, 0, 2, 1, 0, 1, 0, 3, 3, 2, 2, 3, 1]` from Table I. -/
@[expose]
def exampleTableSeqThirteen (t : ZMod 13) : Fin 4 :=
  (![0, 0, 2, 1, 0, 1, 0, 3, 3, 2, 2, 3, 1] : Fin 13 → Fin 4) t

/-- Pointwise agreement between `ppolSeqOfEnum exampleDiffSetThirteen exampleEnumThirteen` and
`exampleTableSeqThirteen` (`Table I`). -/
theorem examplePPoLSeqThirteen_eq (t : ZMod 13) :
    ppolSeqOfEnum (m := 3) exampleDiffSetThirteen exampleEnumThirteen t =
      exampleTableSeqThirteen t := by
  have hD : IsPerfectDifferenceSet (3 ^ 2 + 3 + 1) (3 + 1) exampleDiffSetThirteen :=
    isPerfectDifferenceSet_exampleDiffSetThirteen
  have hmem : ∀ x, x ∈ exampleDiffSetThirteen ↔ ∃ i, exampleEnumThirteen i = x :=
    mem_exampleDiffSetThirteen_iff
  have h0 : exampleEnumThirteen 0 = 0 := rfl
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨
      t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by
    revert t
    decide
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show exampleTableSeqThirteen 0 = 0 from rfl, ppolSeqOfEnum_eq_zero_iff hD hmem h0]; decide
  · rw [show exampleTableSeqThirteen 1 = 0 from rfl, ppolSeqOfEnum_eq_zero_iff hD hmem h0]; decide
  · rw [show exampleTableSeqThirteen 2 = 2 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 3 = 1 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 4 = 0 from rfl, ppolSeqOfEnum_eq_zero_iff hD hmem h0]; decide
  · rw [show exampleTableSeqThirteen 5 = 1 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 6 = 0 from rfl, ppolSeqOfEnum_eq_zero_iff hD hmem h0]; decide
  · rw [show exampleTableSeqThirteen 7 = 3 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 8 = 3 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 9 = 2 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 10 = 2 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 11 = 3 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide
  · rw [show exampleTableSeqThirteen 12 = 1 from rfl,
      ppolSeqOfEnum_eq_iff_of_ne_zero hD hmem h0 (by decide)]; decide

/-- Sharpness benchmark (`Table I`): for `D = {0, 1, 4, 6} ⊆ ZMod 13` (`m = 3`), every nonzero
clock drift `d : ZMod 13` satisfies `2 ≤ degreeOfRendezvous`, with equality `degreeOfRendezvous = 2`
attained at `d = 2`. -/
theorem degreeOfRendezvous_examplePPoLSeqThirteen {d : ZMod 13} (hd : d ≠ 0) :
    2 ≤ degreeOfRendezvous (ppolSeqOfEnum (m := 3) exampleDiffSetThirteen exampleEnumThirteen) d ∧
      degreeOfRendezvous (ppolSeqOfEnum (m := 3) exampleDiffSetThirteen exampleEnumThirteen) 2 =
        2 := by
  have hcongr : ppolSeqOfEnum (m := 3) exampleDiffSetThirteen exampleEnumThirteen =
      exampleTableSeqThirteen :=
    funext examplePPoLSeqThirteen_eq
  rw [hcongr]
  refine ⟨?_, by decide⟩
  fin_cases d
  · exact absurd rfl hd
  all_goals decide

end BenchmarkTableI

end Papers.arxiv_2104_08461
