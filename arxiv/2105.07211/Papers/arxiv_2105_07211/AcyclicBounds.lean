module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.PolymatroidBound

/-!
# Acyclic Sets, MAIS Bound, and `g`-Chain Height (`arXiv:2105.07211v1`)

Acyclic message subsets, the relative MAIS function `hMAIS`, the non-secure MAIS capacity bound,
monotonicity across inclusions, and the conditional `g`-chain height function `hSecure`
(`main_results.tex`, Section II-B and Section III) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsAcyclicSeqWrt`, `IsAcyclicWrt`, `IsAcyclic`, `exists_pair_acyclic_and_compl`,
  `isAcyclic_pair_of`.
- `hMAIS`, `cMAIS`, `g_union_eq_of_isAcyclicSeqWrt`, `g_ge_add_mul_hMAIS`, `rate_le_cMAIS`,
  `symmetricCapacity_le_cMAIS`, `hMAIS_eq_zero_of_gRel`, `hMAIS_eq_zero_of_gSubsetRel`.
- `hStep`, `IsGChain`, `gRel_or_subset_iff_gSubsetRel_or_subset`, `chainHeight`, `g_chain_ineq`,
  `hSecure`, `g_add_mul_hSecure_le_one`, `le_hSecure_of_isGChain_of_isFeasible`,
  `hSecure_eq_sSup_of_isFeasible`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`:
  - Section II-B:
    - Definition 2: `IsAcyclicSeqWrt`, `IsAcyclicWrt`, `IsAcyclic`.
    - MAIS Proposition (unnumbered, equation `\label{eq:def:mais:K:S}`): `hMAIS`, `cMAIS`,
      `rate_le_cMAIS`, `symmetricCapacity_le_cMAIS`.
  - Section III:
    - Lemma 2 (`\label{lem:g:difference}`, equations `\label{eq:lem:g:difference:1}` and
      `\label{eq:lem:g:difference:2}`): `g_ge_add_mul_hMAIS`, `hMAIS_eq_zero_of_gRel`,
      `hMAIS_eq_zero_of_gSubsetRel`.
    - Lemma 3 (`\label{lem:g:chain}`, equation `\label{eq:def:h}`): `hStep`, `IsGChain`,
      `gRel_or_subset_iff_gSubsetRel_or_subset`, `chainHeight`, `g_chain_ineq`.
    - Secure chain height (equation `\label{eq:def:h:secure}`): `hSecure`,
      `g_add_mul_hSecure_le_one`, `le_hSecure_of_isGChain_of_isFeasible`,
      `hSecure_eq_sSup_of_isFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators

section AcyclicSets

variable {n m : ℕ}

/-- A sequence `seq : Fin k → Fin n` is acyclic with respect to `S` on problem `P` if it is
injective, disjoint from `S`, and each element `seq ℓ` is requested by some party `j` whose
side information is disjoint from `S` and from the prefix `seq 0, ..., seq ℓ`. -/
def IsAcyclicSeqWrt (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) {k : ℕ}
    (seq : Fin k → Fin n) : Prop :=
  Function.Injective seq ∧ Disjoint (Finset.univ.image seq) S ∧
    ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.req j ∧ Disjoint S (P.side j) ∧
      ∀ r : Fin k, r ≤ ℓ → seq r ∉ P.side j

/-- Definitional unfolding of `IsAcyclicSeqWrt`. -/
lemma isAcyclicSeqWrt_def (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) {k : ℕ}
    (seq : Fin k → Fin n) :
    IsAcyclicSeqWrt P S seq =
      (Function.Injective seq ∧ Disjoint (Finset.univ.image seq) S ∧
        ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.req j ∧ Disjoint S (P.side j) ∧
          ∀ r : Fin k, r ≤ ℓ → seq r ∉ P.side j) := by rfl

/-- Equivalence characterization of `IsAcyclicSeqWrt`. -/
lemma isAcyclicSeqWrt_iff (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) {k : ℕ}
    (seq : Fin k → Fin n) :
    IsAcyclicSeqWrt P S seq ↔
      Function.Injective seq ∧ Disjoint (Finset.univ.image seq) S ∧
        ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.req j ∧ Disjoint S (P.side j) ∧
          ∀ r : Fin k, r ≤ ℓ → seq r ∉ P.side j := by rfl

/-- Equivalent formulation of `IsAcyclicSeqWrt` using `S ∪ prefix ⊆ P.interf j ∪ P.req j`. -/
lemma isAcyclicSeqWrt_iff_subset (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) {k : ℕ}
    (seq : Fin k → Fin n) :
    IsAcyclicSeqWrt P S seq ↔
      Function.Injective seq ∧ Disjoint (Finset.univ.image seq) S ∧
        ∀ ℓ : Fin k, ∃ j : Fin m, seq ℓ ∈ P.req j ∧
          S ∪ (Finset.univ.filter (· ≤ ℓ)).image seq ⊆ P.interf j ∪ P.req j := by
  rw [isAcyclicSeqWrt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ ?_
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [P.interf_union_req_eq_side_compl j, Finset.union_subset_iff,
    Finset.subset_compl_iff_disjoint_left, Finset.subset_compl_iff_disjoint_right]
  refine and_congr disjoint_comm ?_
  simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun h a ⟨r, hr, ha⟩ ↦ ha ▸ h r hr, fun h r hr ↦ h ⟨r, hr, rfl⟩⟩

/-- A message subset `K` is acyclic with respect to `S` on problem `P` if its elements can be
ordered as an acyclic sequence `seq : Fin K.card → Fin n` with respect to `S`. -/
def IsAcyclicWrt (P : SecureIndexCodingProblem n m) (K S : Finset (Fin n)) : Prop :=
  ∃ seq : Fin K.card → Fin n, Finset.univ.image seq = K ∧ IsAcyclicSeqWrt P S seq

/-- Definitional unfolding of `IsAcyclicWrt`. -/
lemma isAcyclicWrt_def (P : SecureIndexCodingProblem n m) (K S : Finset (Fin n)) :
    IsAcyclicWrt P K S =
      (∃ seq : Fin K.card → Fin n, Finset.univ.image seq = K ∧ IsAcyclicSeqWrt P S seq) := by
  rfl

/-- Equivalence characterization of `IsAcyclicWrt`. -/
lemma isAcyclicWrt_iff (P : SecureIndexCodingProblem n m) (K S : Finset (Fin n)) :
    IsAcyclicWrt P K S ↔
      ∃ seq : Fin K.card → Fin n, Finset.univ.image seq = K ∧ IsAcyclicSeqWrt P S seq := by
  rfl

/-- The empty set is acyclic with respect to any subset `S`. -/
@[simp] lemma isAcyclicWrt_empty (P : SecureIndexCodingProblem n m) (S : Finset (Fin n)) :
    IsAcyclicWrt P ∅ S := by
  let seq : Fin (∅ : Finset (Fin n)).card → Fin n := fun i ↦ Fin.elim0 (i.cast Finset.card_empty)
  refine ⟨seq, ?_, fun i _ ↦ Fin.elim0 (i.cast Finset.card_empty), ?_,
    fun ℓ ↦ Fin.elim0 (ℓ.cast Finset.card_empty)⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists]
    intro i; exact Fin.elim0 (i.cast Finset.card_empty)
  · rw [Finset.disjoint_left]; intro x hx
    obtain ⟨i, _, _⟩ := Finset.mem_image.mp hx
    exact Fin.elim0 (i.cast Finset.card_empty)

/-- Any set acyclic with respect to `S` is disjoint from `S`. -/
lemma disjoint_of_isAcyclicWrt {P : SecureIndexCodingProblem n m} {K S : Finset (Fin n)}
    (h : IsAcyclicWrt P K S) : Disjoint K S := by
  obtain ⟨seq, himg, _, hdisj, _⟩ := (isAcyclicWrt_iff P K S).mp h
  rw [← himg]; exact hdisj

/-- A singleton `{a}` is acyclic with respect to `S` iff `a ∉ S` and some party requests `a`
with side information disjoint from `S`. -/
lemma isAcyclicWrt_singleton_iff (P : SecureIndexCodingProblem n m) (a : Fin n)
    (S : Finset (Fin n)) :
    IsAcyclicWrt P {a} S ↔ a ∉ S ∧ ∃ j : Fin m, a ∈ P.req j ∧ Disjoint S (P.side j) := by
  rw [isAcyclicWrt_iff]
  have hcard1 : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
  let i₀ : Fin ({a} : Finset (Fin n)).card := ⟨0, by rw [hcard1]; exact Nat.zero_lt_one⟩
  constructor
  · rintro ⟨seq, himg, _, hdisj, hreq⟩
    have ha : seq i₀ = a := by
      have hmem : seq i₀ ∈ ({a} : Finset (Fin n)) := by
        rw [← himg]; exact Finset.mem_image_of_mem seq (Finset.mem_univ i₀)
      exact Finset.mem_singleton.mp hmem
    have haS : a ∉ S := fun hmem ↦
      Finset.disjoint_left.mp hdisj (by rw [himg]; exact Finset.mem_singleton_self a) hmem
    obtain ⟨j, hj, hS, _⟩ := hreq i₀
    exact ⟨haS, j, ha ▸ hj, hS⟩
  · rintro ⟨ha, j, hj, hS⟩
    refine ⟨fun _ ↦ a, ?_, ?_, ?_, fun _ ↦ ?_⟩
    · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨i₀, h.symm⟩⟩
    · intro x y _
      have hx : x.1 < 1 := hcard1 ▸ x.2
      have hy : y.1 < 1 := hcard1 ▸ y.2
      exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]; intro x hx
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; exact ha
    · refine ⟨j, hj, hS, fun _ _ ↦ Finset.disjoint_left.mp (P.disjoint_req_side j) hj⟩

/-- Convenient criterion to prove `IsAcyclicWrt P K S` from an explicit duplicate-free list. -/
lemma isAcyclicWrt_of_list (P : SecureIndexCodingProblem n m) {K S : Finset (Fin n)}
    (L : List (Fin n)) (hnodup : L.Nodup) (hset : L.toFinset = K) (hdisj : ∀ a ∈ L, a ∉ S)
    (hreq : ∀ ℓ : Fin L.length, ∃ j : Fin m,
      L[ℓ] ∈ P.req j ∧ Disjoint S (P.side j) ∧ ∀ r : Fin L.length, r ≤ ℓ → L[r] ∉ P.side j) :
    IsAcyclicWrt P K S := by
  have hlen : L.length = K.card := by rw [← hset, List.toFinset_card_of_nodup hnodup]
  let seq : Fin K.card → Fin n := fun i ↦ L[i.1]'(by rw [hlen]; exact i.2)
  refine (isAcyclicWrt_iff P K S).mpr ⟨seq, ?_, ?_, ?_, ?_⟩
  · ext x
    have hxK : x ∈ K ↔ x ∈ L := by rw [← hset, List.mem_toFinset]
    rw [Finset.mem_image, hxK, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i.1, hlen.symm ▸ i.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hlen ▸ hk⟩, Finset.mem_univ _, rfl⟩
  · intro i j hij
    have hi : i.1 < L.length := by rw [hlen]; exact i.2
    have hj : j.1 < L.length := by rw [hlen]; exact j.2
    have hij' : (fun p : Fin L.length ↦ L[p]) ⟨i.1, hi⟩ =
        (fun p : Fin L.length ↦ L[p]) ⟨j.1, hj⟩ := hij
    have heq := (List.nodup_iff_injective_getElem.mp hnodup) hij'
    have hval : (⟨i.1, hi⟩ : Fin L.length).1 = (⟨j.1, hj⟩ : Fin L.length).1 :=
      congrArg Fin.val heq
    exact Fin.ext hval
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hdisj _ (List.getElem_mem _)
  · intro ℓ
    have hℓ : ℓ.1 < L.length := by rw [hlen]; exact ℓ.2
    obtain ⟨j, hj1, hj2, hj3⟩ := hreq ⟨ℓ.1, hℓ⟩
    refine ⟨j, hj1, hj2, fun r hr ↦ hj3 ⟨r.1, by rw [hlen]; exact r.2⟩ hr⟩

/-- A message subset `K` is acyclic if it is acyclic with respect to the empty set. -/
def IsAcyclic (P : SecureIndexCodingProblem n m) (K : Finset (Fin n)) : Prop :=
  IsAcyclicWrt P K ∅

/-- Definitional unfolding of `IsAcyclic`. -/
lemma isAcyclic_def (P : SecureIndexCodingProblem n m) (K : Finset (Fin n)) :
    IsAcyclic P K = IsAcyclicWrt P K ∅ := by rfl

/-- Equivalence characterization of `IsAcyclic`. -/
@[simp] lemma isAcyclic_iff (P : SecureIndexCodingProblem n m) (K : Finset (Fin n)) :
    IsAcyclic P K ↔ IsAcyclicWrt P K ∅ := by rfl

/-- Every acyclic set `K` of cardinality at least `2` admits two distinct elements `a, b ∈ K`
such that `{a, b}` is acyclic and `K \ {a, b}` is acyclic with respect to `{a, b}`. -/
theorem exists_pair_acyclic_and_compl {P : SecureIndexCodingProblem n m} {K : Finset (Fin n)}
    (hK : IsAcyclic P K) (hcard : 2 ≤ K.card) :
    ∃ a b : Fin n, a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ IsAcyclic P {a, b} ∧
      IsAcyclicWrt P (K \ {a, b}) {a, b} := by
  obtain ⟨seq, himg, hinj, _, hreq⟩ := (isAcyclicWrt_iff P K ∅).mp ((isAcyclic_iff P K).mp hK)
  let a := seq ⟨0, by omega⟩
  let b := seq ⟨1, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have hval := congrArg Fin.val (hinj h)
    dsimp at hval; omega
  have haK : a ∈ K :=
    himg ▸ Finset.mem_image_of_mem seq (Finset.mem_univ (⟨0, by omega⟩ : Fin K.card))
  have hbK : b ∈ K :=
    himg ▸ Finset.mem_image_of_mem seq (Finset.mem_univ (⟨1, by omega⟩ : Fin K.card))
  have hpair_card : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hpair_sub : ({a, b} : Finset (Fin n)) ⊆ K :=
    Finset.insert_subset_iff.mpr ⟨haK, Finset.singleton_subset_iff.mpr hbK⟩
  have hsdiff_card : (K \ {a, b}).card = K.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hpair_card]
  refine ⟨a, b, hab, haK, hbK, ?_, ?_⟩
  · rw [isAcyclic_iff, isAcyclicWrt_iff]
    let seq2 : Fin ({a, b} : Finset (Fin n)).card → Fin n :=
      fun ℓ ↦ if ℓ.1 = 0 then a else b
    refine ⟨seq2, ?_, ?_, Finset.disjoint_empty_right _, fun ℓ ↦ ?_⟩
    · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, seq2]
      constructor
      · rintro ⟨ℓ, rfl⟩; split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨0, hpair_card ▸ by decide⟩, rfl⟩
        · exact ⟨⟨1, hpair_card ▸ by decide⟩, rfl⟩
    · intro x y hxy
      by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
      · exact Fin.ext (by omega)
      · simp only [seq2, hx, hy, ↓reduceIte] at hxy; exact False.elim (hab hxy)
      · simp only [seq2, hx, hy, ↓reduceIte] at hxy; exact False.elim (hab hxy.symm)
      · have hxc : x.1 < 2 := hpair_card ▸ x.2
        have hyc : y.1 < 2 := hpair_card ▸ y.2
        exact Fin.ext (by omega)
    · by_cases hℓ : ℓ.1 = 0
      · obtain ⟨j, hj1, hj2, hj3⟩ := hreq ⟨0, by omega⟩
        refine ⟨j, by simpa [seq2, hℓ] using hj1, hj2, fun r hr ↦ ?_⟩
        have hr0 : r.1 = 0 := by omega
        simpa [seq2, hr0] using hj3 ⟨0, by omega⟩ le_rfl
      · obtain ⟨j, hj1, hj2, hj3⟩ := hreq ⟨1, by omega⟩
        refine ⟨j, by simpa [seq2, hℓ] using hj1, hj2, fun r _ ↦ ?_⟩
        by_cases hr0 : r.1 = 0
        · simpa [seq2, hr0] using hj3 ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (by decide))
        · simpa [seq2, hr0] using hj3 ⟨1, by omega⟩ le_rfl
  · rw [isAcyclicWrt_iff]
    let seq' : Fin (K \ {a, b}).card → Fin n := fun t ↦ seq ⟨2 + t.1, by omega⟩
    have himg' : Finset.univ.image seq' = K \ {a, b} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨himg ▸ Finset.mem_image_of_mem seq
          (Finset.mem_univ (⟨2 + t.1, by omega⟩ : Fin K.card)), ?_, ?_⟩
        · intro h; have hval : 2 + t.1 = 0 := congrArg Fin.val (hinj h); omega
        · intro h; have hval : 2 + t.1 = 1 := congrArg Fin.val (hinj h); omega
      · rintro ⟨hxK, hxa, hxb⟩
        have hx' : x ∈ Finset.univ.image seq := himg.symm ▸ hxK
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
        have hk0 : k.1 ≠ 0 := fun h ↦ hxa (congrArg seq (Fin.ext h))
        have hk1 : k.1 ≠ 1 := fun h ↦ hxb (congrArg seq (Fin.ext h))
        refine ⟨⟨k.1 - 2, by omega⟩, ?_⟩
        exact congrArg seq (Fin.ext (by change 2 + (k.1 - 2) = k.1; omega))
    refine ⟨seq', himg', ?_, ?_, fun ℓ ↦ ?_⟩
    · intro x y hxy
      have hval : 2 + x.1 = 2 + y.1 := congrArg Fin.val (hinj hxy)
      exact Fin.ext (by omega)
    · rw [himg', Finset.disjoint_left]
      intro x hx hmem; exact (Finset.mem_sdiff.mp hx).2 hmem
    · obtain ⟨j, hj1, _, hj3⟩ := hreq ⟨2 + ℓ.1, by omega⟩
      refine ⟨j, hj1, ?_, fun r hr ↦
        hj3 ⟨2 + r.1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.add_le_add_left hr 2))⟩
      rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hj3 ⟨0, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
      · rw [Finset.mem_singleton.mp hx]
        exact hj3 ⟨1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))

/-- Sufficient condition for a two-element set `{a, b}` to be acyclic. -/
lemma isAcyclic_pair_of {P : SecureIndexCodingProblem n m} {a b : Fin n} (hab : a ≠ b)
    (ha : ∃ j₁ : Fin m, a ∈ P.req j₁) (hb : ∃ j₂ : Fin m, b ∈ P.req j₂ ∧ a ∉ P.side j₂) :
    IsAcyclic P {a, b} := by
  obtain ⟨j₁, hj₁⟩ := ha; obtain ⟨j₂, hj₂, ha_ns⟩ := hb
  rw [isAcyclic_iff]
  refine isAcyclicWrt_of_list P [a, b] (by simp [hab]) (by ext x; simp) (by simp) fun ℓ ↦ ?_
  fin_cases ℓ
  · refine ⟨j₁, hj₁, Finset.disjoint_empty_left _, fun r hr ↦ ?_⟩
    have hr0 : r.1 = 0 := Nat.le_zero.mp hr
    have hreq0 : r = ⟨0, by simp⟩ := Fin.ext hr0
    subst hreq0; exact Finset.disjoint_left.mp (P.disjoint_req_side j₁) hj₁
  · refine ⟨j₂, hj₂, Finset.disjoint_empty_left _, fun r _ ↦ ?_⟩
    fin_cases r
    · exact ha_ns
    · exact Finset.disjoint_left.mp (P.disjoint_req_side j₂) hj₂

end AcyclicSets

section MAISAndLemma2

variable {n m : ℕ}

/-- Relative MAIS value `h_MAIS(S, S')`: maximum cardinality of a subset `K ⊆ S' \ S` that is
acyclic with respect to `S`. -/
noncomputable def hMAIS (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) : ℕ :=
  by classical exact ((S' \ S).powerset.filter fun K ↦ IsAcyclicWrt P K S).sup Finset.card

/-- Definitional unfolding of `hMAIS`. -/
lemma hMAIS_def (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) :
    hMAIS P S S' =
      by classical exact ((S' \ S).powerset.filter fun K ↦ IsAcyclicWrt P K S).sup Finset.card :=
  by rfl

/-- Lower bound on `hMAIS P S S'` from any acyclic witness `K ⊆ S' \ S`. -/
lemma le_hMAIS_of_isAcyclicWrt {P : SecureIndexCodingProblem n m} {K S S' : Finset (Fin n)}
    (hsub : K ⊆ S' \ S) (hK : IsAcyclicWrt P K S) : K.card ≤ hMAIS P S S' := by
  classical
  rw [hMAIS_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hK⟩)

/-- Existence of an acyclic subset `K ⊆ S' \ S` attaining `hMAIS P S S'`. -/
lemma exists_isAcyclicWrt_card_eq_hMAIS (P : SecureIndexCodingProblem n m)
    (S S' : Finset (Fin n)) :
    ∃ K : Finset (Fin n), K ⊆ S' \ S ∧ IsAcyclicWrt P K S ∧ K.card = hMAIS P S S' := by
  classical
  let F := (S' \ S).powerset.filter fun K ↦ IsAcyclicWrt P K S
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isAcyclicWrt_empty P S⟩⟩
  obtain ⟨K, hK, hsup⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  obtain ⟨hsub, hacyc⟩ := Finset.mem_filter.mp hK
  exact ⟨K, Finset.mem_powerset.mp hsub, hacyc, by rw [hMAIS_def, hsup]⟩

/-- `hMAIS P S S'` never exceeds `(S' \ S).card`. -/
lemma hMAIS_le_card_sdiff (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) :
    hMAIS P S S' ≤ (S' \ S).card := by
  obtain ⟨K, hsub, _, hcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS P S S'
  exact hcard ▸ Finset.card_le_card hsub

/-- Monotonicity of `hMAIS P S` in its second argument. -/
lemma hMAIS_mono_right (P : SecureIndexCodingProblem n m) (S : Finset (Fin n))
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) : hMAIS P S S₁ ≤ hMAIS P S S₂ := by
  obtain ⟨K, hsub, hacyc, hcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS P S S₁
  exact hcard ▸ le_hMAIS_of_isAcyclicWrt
    (hsub.trans (Finset.sdiff_subset_sdiff h Finset.Subset.rfl)) hacyc

/-- `hMAIS P ∅ ∅ = 0`. -/
@[simp] lemma hMAIS_empty_self (P : SecureIndexCodingProblem n m) : hMAIS P ∅ ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using hMAIS_le_card_sdiff P ∅ ∅)

/-- Non-secure MAIS upper bound `C_MAIS = 1 / h_MAIS(∅, [n])`. -/
noncomputable def cMAIS (P : SecureIndexCodingProblem n m) : ℝ :=
  (1 : ℝ) / (hMAIS P ∅ Finset.univ : ℝ)

/-- Definitional unfolding of `cMAIS`. -/
lemma cMAIS_def (P : SecureIndexCodingProblem n m) :
    cMAIS P = (1 : ℝ) / (hMAIS P ∅ Finset.univ : ℝ) := by rfl

/-- If `P` has a legitimate receiver, `1 ≤ hMAIS P ∅ Finset.univ`. -/
lemma one_le_hMAIS_of_hasLegitReceiver {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : 1 ≤ hMAIS P ∅ Finset.univ := by
  obtain ⟨j, i, hi⟩ := (P.hasLegitReceiver_iff).mp hleg
  have ha : IsAcyclicWrt P {i} ∅ := (isAcyclicWrt_singleton_iff P i ∅).mpr
    ⟨Finset.notMem_empty i, j, hi, Finset.disjoint_empty_left _⟩
  simpa using le_hMAIS_of_isAcyclicWrt (Finset.subset_univ _) ha

/-- If `P` has a legitimate receiver, `cMAIS P ≤ 1`. -/
lemma cMAIS_le_one_of_hasLegitReceiver {P : SecureIndexCodingProblem n m}
    (hleg : P.HasLegitReceiver) : cMAIS P ≤ 1 := by
  rw [cMAIS_def, div_le_one (Nat.cast_pos.mpr (one_le_hMAIS_of_hasLegitReceiver hleg))]
  exact_mod_cast one_le_hMAIS_of_hasLegitReceiver hleg

/-- Exact rate-sum expansion of an S-PM function along an acyclic sequence with respect to `S`. -/
theorem g_union_eq_of_isAcyclicSeqWrt {P : SecureIndexCodingProblem n m} {R : Fin n → ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P R g) {S : Finset (Fin n)} :
    ∀ {k : ℕ} {seq : Fin k → Fin n}, IsAcyclicSeqWrt P S seq →
      g (S ∪ Finset.univ.image seq) = g S + ∑ ℓ : Fin k, R (seq ℓ)
  | 0, seq, _ => by
      have himg : Finset.univ.image seq = ∅ := Finset.image_eq_empty.mpr Finset.univ_eq_empty
      rw [himg]; simp
  | k + 1, seq, hseq => by
      obtain ⟨hinj, hdisj, hreq⟩ := (isAcyclicSeqWrt_iff P S seq).mp hseq
      let seq' : Fin k → Fin n := fun r ↦ seq r.castSucc
      have hseq' : IsAcyclicSeqWrt P S seq' := by
        refine (isAcyclicSeqWrt_iff P S seq').mpr ⟨fun a b hab ↦ ?_, ?_, fun ℓ ↦ ?_⟩
        · exact Fin.ext (Fin.val_castSucc a ▸ Fin.val_castSucc b ▸ congrArg Fin.val (hinj hab))
        · rw [Finset.disjoint_left]
          intro x hx
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image_of_mem seq (Finset.mem_univ _))
        · obtain ⟨j, hj1, hj2, hj3⟩ := hreq ℓ.castSucc
          exact ⟨j, hj1, hj2, fun r hr ↦ hj3 r.castSucc hr⟩
      have ih := g_union_eq_of_isAcyclicSeqWrt hg hseq'
      obtain ⟨j, hj1, hj2, hj3⟩ := hreq (Fin.last k)
      let B := S ∪ Finset.univ.image seq'
      have hW : ({seq (Fin.last k)} : Finset (Fin n)) ⊆ P.req j :=
        Finset.singleton_subset_iff.mpr hj1
      have hB : B ⊆ (P.interf j ∪ P.req j) \ {seq (Fin.last k)} := by
        intro x hx
        rw [Finset.mem_sdiff, P.interf_union_req_eq_side_compl j, Finset.mem_compl,
          Finset.mem_singleton]
        rcases Finset.mem_union.mp hx with hxS | hxI
        · refine ⟨Finset.disjoint_left.mp hj2 hxS, fun h ↦ ?_⟩
          exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem seq (Finset.mem_univ _))
            (h ▸ hxS)
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxI
          refine ⟨hj3 r.castSucc (Fin.le_last r.castSucc), fun h ↦ ?_⟩
          have hrk : r.castSucc = Fin.last k := hinj h
          exact Fin.castSucc_lt_last r |>.ne hrk
      have hdiff := hg.rate_eq hW hB
      rw [Finset.sum_singleton] at hdiff
      have hunion : B ∪ {seq (Fin.last k)} = S ∪ Finset.univ.image seq := by
        ext x; simp only [B, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ((hx | ⟨r, rfl⟩) | rfl)
          · exact Or.inl hx
          · exact Or.inr ⟨r.castSucc, rfl⟩
          · exact Or.inr ⟨Fin.last k, rfl⟩
        · rintro (hx | ⟨ℓ, rfl⟩)
          · exact Or.inl (Or.inl hx)
          · refine Fin.lastCases (Or.inr rfl) (fun r ↦ Or.inl (Or.inr ⟨r, rfl⟩)) ℓ
      rw [← hunion, Fin.sum_univ_castSucc]; linarith

/-- Relative S-PM inequality: `g S + R * hMAIS P S S' ≤ g S'` whenever `S ⊆ S'`. -/
theorem g_ge_add_mul_hMAIS {P : SecureIndexCodingProblem n m} {R : ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P (fun _ ↦ R) g) {S S' : Finset (Fin n)} (hSS' : S ⊆ S') :
    g S + R * (hMAIS P S S' : ℝ) ≤ g S' := by
  obtain ⟨K, hsub, hacyc, hcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS P S S'
  obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff P K S).mp hacyc
  have heq := g_union_eq_of_isAcyclicSeqWrt hg hseq
  rw [himg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hcard]
    at heq
  have hunion : S ∪ K ⊆ S' := Finset.union_subset hSS' (hsub.trans Finset.sdiff_subset)
  exact heq ▸ hg.mono hunion

/-- Any securely achievable symmetric rate is upper bounded by `cMAIS P`. -/
theorem rate_le_cMAIS {P : SecureIndexCodingProblem n m} (hleg : P.HasLegitReceiver) {R : ℝ}
    (hR : IsSymmAchievable P R) : R ≤ cMAIS P := by
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  have hineq := g_ge_add_mul_hMAIS hg (Finset.empty_subset (Finset.univ : Finset (Fin n)))
  rw [hg.map_empty, zero_add] at hineq
  have hle1 : R * (hMAIS P ∅ Finset.univ : ℝ) ≤ 1 := hineq.trans hg.map_univ_le
  have hpos : (0 : ℝ) < (hMAIS P ∅ Finset.univ : ℝ) :=
    Nat.cast_pos.mpr (one_le_hMAIS_of_hasLegitReceiver hleg)
  rw [cMAIS_def, le_div_iff₀ hpos]; exact hle1

/-- Symmetric secure capacity is upper bounded by `cMAIS P`. -/
theorem symmetricCapacity_le_cMAIS {P : SecureIndexCodingProblem n m} (hleg : P.HasLegitReceiver) :
    symmetricCapacity P ≤ cMAIS P := by
  rw [symmetricCapacity_def]
  exact csSup_le ⟨0, isSymmAchievable_zero P⟩ fun _ hR ↦ rate_le_cMAIS hleg hR

/-- If some strictly positive symmetric rate is achievable and `S ⊆ S'` with `gRel P S S'`,
then `hMAIS P S S' = 0`. -/
lemma hMAIS_eq_zero_of_pos_symm_of_gRel {P : SecureIndexCodingProblem n m} {R : ℝ} (hRpos : 0 < R)
    (hR : IsSymmAchievable P R) {S S' : Finset (Fin n)} (hSS' : S ⊆ S') (hrel : gRel P S S') :
    hMAIS P S S' = 0 := by
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  have hineq := g_ge_add_mul_hMAIS hg hSS'
  rw [g_eq_of_gRel hg hrel] at hineq
  have hnonpos : R * (hMAIS P S S' : ℝ) ≤ 0 := by linarith
  have hle0 : (hMAIS P S S' : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hRpos
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)

/-- Under feasibility (`0 < symmetricCapacity P`), `S ⊆ S'` and `gRel P S S'` force
`hMAIS P S S' = 0`. -/
theorem hMAIS_eq_zero_of_gRel {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    {S S' : Finset (Fin n)} (hSS' : S ⊆ S') (hrel : gRel P S S') : hMAIS P S S' = 0 := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  exact hMAIS_eq_zero_of_pos_symm_of_gRel hRpos hR hSS' hrel

/-- Under feasibility (`0 < symmetricCapacity P`), `S ⊆ S'` and `gSubsetRel P S S'` force
`hMAIS P S S' = 0`. -/
theorem hMAIS_eq_zero_of_gSubsetRel {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    {S S' : Finset (Fin n)} (hSS' : S ⊆ S') (hrel : gSubsetRel P S S') :
    hMAIS P S S' = 0 :=
  hMAIS_eq_zero_of_gRel hfeas hSS' (gRel_of_gSubsetRel hrel)

end MAISAndLemma2

section HChainAndHSecure

variable {n m : ℕ}

/-- Step height function `h(S, S')`: equals `hMAIS P S S'` when `S ⊆ S'`, and `0` otherwise. -/
noncomputable def hStep (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) : ℕ :=
  by classical exact if S ⊆ S' then hMAIS P S S' else 0

/-- Definitional unfolding of `hStep`. -/
lemma hStep_def (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) :
    hStep P S S' = by classical exact if S ⊆ S' then hMAIS P S S' else 0 := by rfl

/-- Evaluation of `hStep P S S'` when `S ⊆ S'`. -/
@[simp] lemma hStep_of_subset (P : SecureIndexCodingProblem n m) {S S' : Finset (Fin n)}
    (h : S ⊆ S') : hStep P S S' = hMAIS P S S' := by
  classical rw [hStep_def]; exact ite_eq_left_iff.mpr fun hns ↦ absurd h hns

/-- Evaluation of `hStep P S S'` when `¬ S ⊆ S'`. -/
@[simp] lemma hStep_of_not_subset (P : SecureIndexCodingProblem n m) {S S' : Finset (Fin n)}
    (h : ¬ S ⊆ S') : hStep P S S' = 0 := by
  classical rw [hStep_def]; exact ite_eq_right_iff.mpr fun hs ↦ absurd hs h

/-- Under feasibility, `gRel P S S'` forces `hStep P S S' = 0`. -/
lemma hStep_eq_zero_of_gRel {P : SecureIndexCodingProblem n m} (hfeas : IsFeasible P)
    {S S' : Finset (Fin n)} (hrel : gRel P S S') : hStep P S S' = 0 := by
  by_cases hsub : S ⊆ S'
  · rw [hStep_of_subset P hsub]; exact hMAIS_eq_zero_of_gRel hfeas hsub hrel
  · exact hStep_of_not_subset P hsub

/-- Upper bound `hStep P S S' ≤ n`. -/
lemma hStep_le_card (P : SecureIndexCodingProblem n m) (S S' : Finset (Fin n)) :
    hStep P S S' ≤ n := by
  by_cases hsub : S ⊆ S'
  · rw [hStep_of_subset P hsub]
    exact (hMAIS_le_card_sdiff P S S').trans
      ((Finset.card_le_univ (S' \ S)).trans_eq (Fintype.card_fin n))
  · rw [hStep_of_not_subset P hsub]; exact Nat.zero_le n

/-- Equivalence between `gRel P A B ∨ A ⊆ B` and `gSubsetRel P A B ∨ A ⊆ B` (since `A = B`
already implies `A ⊆ B`). -/
lemma gRel_or_subset_iff_gSubsetRel_or_subset (P : SecureIndexCodingProblem n m)
    (A B : Finset (Fin n)) :
    (gRel P A B ∨ A ⊆ B) ↔ (gSubsetRel P A B ∨ A ⊆ B) := by
  rw [gRel_def]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun heq ↦ Or.inr heq.subset) Or.inl) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr⟩

/-- A list `L` of message subsets forms a `g`-chain on `P` if every consecutive pair `(A, B)`
satisfies `gRel P A B ∨ A ⊆ B`. -/
def IsGChain (P : SecureIndexCodingProblem n m) : List (Finset (Fin n)) → Prop
  | [] | [_] => True
  | A :: B :: rest => (gRel P A B ∨ A ⊆ B) ∧ IsGChain P (B :: rest)

/-- Empty list is a `g`-chain. -/
@[simp] lemma isGChain_nil (P : SecureIndexCodingProblem n m) : IsGChain P [] := trivial

/-- Singleton list is a `g`-chain. -/
@[simp] lemma isGChain_singleton (P : SecureIndexCodingProblem n m) (A : Finset (Fin n)) :
    IsGChain P [A] := trivial

/-- Cons-cons unfolding of `IsGChain`. -/
@[simp] lemma isGChain_cons_cons (P : SecureIndexCodingProblem n m) (A B : Finset (Fin n))
    (rest : List (Finset (Fin n))) :
    IsGChain P (A :: B :: rest) ↔ (gRel P A B ∨ A ⊆ B) ∧ IsGChain P (B :: rest) :=
  Iff.rfl

/-- Concatenating two `g`-chains joined at a shared pivot `B`. -/
lemma isGChain_append_cons (P : SecureIndexCodingProblem n m) :
    ∀ (L₁ : List (Finset (Fin n))) {B : Finset (Fin n)} {L₂ : List (Finset (Fin n))},
      IsGChain P (L₁ ++ [B]) → IsGChain P (B :: L₂) → IsGChain P (L₁ ++ B :: L₂)
  | [], _, _, _, h₂ => h₂
  | [_], _, _, h₁, h₂ => ⟨h₁.1, h₂⟩
  | _ :: C :: rest, _, _, h₁, h₂ =>
      ⟨h₁.1, isGChain_append_cons P (C :: rest) h₁.2 h₂⟩

/-- Concatenating two `g`-chains whose boundary pair satisfies `gRel P A B ∨ A ⊆ B`. -/
lemma isGChain_append (P : SecureIndexCodingProblem n m) :
    ∀ {L₁ L₂ : List (Finset (Fin n))}, IsGChain P L₁ → IsGChain P L₂ →
      (∀ A B, L₁.getLast? = some A → L₂.head? = some B → gRel P A B ∨ A ⊆ B) →
      IsGChain P (L₁ ++ L₂)
  | [], _, _, h₂, _ => h₂
  | L₁, [], h₁, _, _ => by simpa using h₁
  | [A], B :: L₂, _, h₂, hlink => ⟨hlink A B rfl rfl, h₂⟩
  | A :: C :: rest, B :: L₂, h₁, h₂, hlink =>
      ⟨h₁.1, isGChain_append P h₁.2 h₂ fun X Y hX hY ↦
        hlink X Y (by simpa [List.getLast?_cons_cons] using hX) hY⟩

/-- Cumulative step height `∑ hStep P L[j] L[j+1]` along a `g`-chain `L`. -/
noncomputable def chainHeight (P : SecureIndexCodingProblem n m) : List (Finset (Fin n)) → ℕ
  | [] | [_] => 0
  | A :: B :: rest => hStep P A B + chainHeight P (B :: rest)

/-- Empty list has chain height `0`. -/
@[simp] lemma chainHeight_nil (P : SecureIndexCodingProblem n m) : chainHeight P [] = 0 := by rfl

/-- Singleton list has chain height `0`. -/
@[simp] lemma chainHeight_singleton (P : SecureIndexCodingProblem n m) (A : Finset (Fin n)) :
    chainHeight P [A] = 0 := by rfl

/-- Cons-cons unfolding of `chainHeight`. -/
@[simp] lemma chainHeight_cons_cons (P : SecureIndexCodingProblem n m) (A B : Finset (Fin n))
    (rest : List (Finset (Fin n))) :
    chainHeight P (A :: B :: rest) = hStep P A B + chainHeight P (B :: rest) := by rfl

/-- Additivity of `chainHeight` across a shared pivot `B`. -/
lemma chainHeight_append_cons (P : SecureIndexCodingProblem n m)
    (L₁ : List (Finset (Fin n))) (B : Finset (Fin n)) (L₂ : List (Finset (Fin n))) :
    chainHeight P (L₁ ++ B :: L₂) = chainHeight P (L₁ ++ [B]) + chainHeight P (B :: L₂) := by
  induction L₁ with
  | nil => simp
  | cons A rest ih =>
      cases rest with
      | nil => simp
      | cons C rest' =>
          have ih' := ih
          simp only [List.cons_append, chainHeight_cons_cons] at ih' ⊢
          omega

private lemma g_add_mul_hStep_le {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) {A B : Finset (Fin n)}
    (h : gRel P A B ∨ A ⊆ B) : g A + R * (hStep P A B : ℝ) ≤ g B := by
  by_cases hsub : A ⊆ B
  · rw [hStep_of_subset P hsub]; exact g_ge_add_mul_hMAIS hg hsub
  · rw [hStep_of_not_subset P hsub, Nat.cast_zero, mul_zero, add_zero]
    exact (g_eq_of_gRel hg (h.resolve_right hsub)).le

/-- Chain inequality for S-PM functions: along any `g`-chain `L` from `A` to `B`,
`g A + R * chainHeight P L ≤ g B`. -/
theorem g_chain_ineq {P : SecureIndexCodingProblem n m} {R : ℝ} {g : Finset (Fin n) → ℝ}
    (hg : IsSPMFunction P (fun _ ↦ R) g) {A B : Finset (Fin n)}
    {L : List (Finset (Fin n))} (hhead : L.head? = some A) (hlast : L.getLast? = some B)
    (hchain : IsGChain P L) : g A + R * (chainHeight P L : ℝ) ≤ g B := by
  induction L generalizing A with
  | nil => simp at hhead
  | cons X rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          simp
      | cons Y rest' =>
          have hlast' : (Y :: rest').getLast? = some B := by
            simpa [List.getLast?_cons_cons] using hlast
          have hstep := g_add_mul_hStep_le hg hchain.1
          have ih' := ih rfl hlast' hchain.2
          simp only [chainHeight_cons_cons, Nat.cast_add]
          linarith

/-- Conditional maximum chain height `h(L₁)` over duplicate-free `g`-chains starting at `L₁`. -/
noncomputable def hSecure (P : SecureIndexCodingProblem n m) (L₁ : Finset (Fin n)) : ℕ :=
  sSup { k : ℕ | ∃ L : List (Finset (Fin n)),
    L.Nodup ∧ L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k }

/-- Definitional unfolding of `hSecure`. -/
lemma hSecure_def (P : SecureIndexCodingProblem n m) (L₁ : Finset (Fin n)) :
    hSecure P L₁ = sSup { k : ℕ | ∃ L : List (Finset (Fin n)),
      L.Nodup ∧ L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k } := by
  rfl

private lemma chainHeight_le_length_mul (P : SecureIndexCodingProblem n m) :
    ∀ L : List (Finset (Fin n)), chainHeight P L ≤ L.length * n
  | [] => by simp
  | [_] => by simp
  | A :: B :: rest => by
      have h1 := hStep_le_card P A B
      have h2 := chainHeight_le_length_mul P (B :: rest)
      simp only [chainHeight_cons_cons, List.length_cons] at h2 ⊢
      nlinarith

/-- The set of chain heights of duplicate-free `g`-chains starting at `L₁` is bounded above. -/
lemma bddAbove_chainHeight_nodup (P : SecureIndexCodingProblem n m) (L₁ : Finset (Fin n)) :
    BddAbove { k : ℕ | ∃ L : List (Finset (Fin n)),
      L.Nodup ∧ L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k } := by
  refine ⟨Fintype.card (Finset (Fin n)) * n, ?_⟩
  rintro k ⟨L, hnodup, _, _, rfl⟩
  have hlen : L.length ≤ Fintype.card (Finset (Fin n)) := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ L.toFinset
  exact (chainHeight_le_length_mul P L).trans (Nat.mul_le_mul_right n hlen)

/-- Lower bound on `hSecure P L₁` from any duplicate-free `g`-chain starting at `L₁`. -/
lemma le_hSecure_of_isGChain_nodup {P : SecureIndexCodingProblem n m} {L₁ : Finset (Fin n)}
    {L : List (Finset (Fin n))} (hnodup : L.Nodup) (hhead : L.head? = some L₁)
    (hchain : IsGChain P L) : chainHeight P L ≤ hSecure P L₁ := by
  rw [hSecure_def]
  exact le_csSup (bddAbove_chainHeight_nodup P L₁) ⟨L, hnodup, hhead, hchain, rfl⟩

/-- Existence of a duplicate-free `g`-chain starting at `L₁` attaining `hSecure P L₁`. -/
lemma exists_isGChain_nodup_eq_hSecure (P : SecureIndexCodingProblem n m)
    (L₁ : Finset (Fin n)) :
    ∃ L : List (Finset (Fin n)),
      L.Nodup ∧ L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = hSecure P L₁ := by
  let S : Set ℕ := { k : ℕ | ∃ L : List (Finset (Fin n)),
    L.Nodup ∧ L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k }
  have hne : S.Nonempty := ⟨0, [L₁], List.nodup_singleton L₁, rfl, isGChain_singleton P L₁, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_chainHeight_nodup P L₁)

/-- For any S-PM function `g` with uniform rate `R`, `g L₁ + R * hSecure P L₁ ≤ 1`. -/
theorem g_add_mul_hSecure_le_one {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) (L₁ : Finset (Fin n)) :
    g L₁ + R * (hSecure P L₁ : ℝ) ≤ 1 := by
  obtain ⟨L, _, hhead, hchain, hht⟩ := exists_isGChain_nodup_eq_hSecure P L₁
  have hne : L ≠ [] := fun h ↦ by simp [h] at hhead
  have ⟨B, hlast⟩ : ∃ B, L.getLast? = some B := by
    cases h : L.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some B => exact ⟨B, rfl⟩
  have hineq := g_chain_ineq hg hhead hlast hchain
  rw [hht] at hineq
  exact hineq.trans (hg.le_one B)

private lemma exists_nodup_isGChain_of_pos_symm {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hRpos : 0 < R) (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ (k : ℕ) (L : List (Finset (Fin n))), L.length ≤ k → L ≠ [] → IsGChain P L →
      ∃ L' : List (Finset (Fin n)),
        L'.Nodup ∧ L'.head? = L.head? ∧ (∀ X ∈ L', X ∈ L) ∧
          IsGChain P L' ∧ chainHeight P L' = chainHeight P L
  | _, [], _, hne, _ => absurd rfl hne
  | k + 1, A :: rest, hlen, _, hchain => by
      by_cases hmem : A ∈ rest
      · obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hmem
        have hpref_chain : ∀ (X : Finset (Fin n)) (p q : List (Finset (Fin n))),
            IsGChain P (X :: (p ++ A :: q)) → IsGChain P (X :: (p ++ [A])) := by
          intro X p q hc
          induction p generalizing X with
          | nil => exact ⟨hc.1, isGChain_singleton P A⟩
          | cons Y p' ihp => exact ⟨hc.1, ihp Y hc.2⟩
        have hdrop_chain : ∀ (X : Finset (Fin n)) (p q : List (Finset (Fin n))),
            IsGChain P (X :: (p ++ A :: q)) → IsGChain P (A :: q) := by
          intro X p q hc
          induction p generalizing X with
          | nil => exact hc.2
          | cons Y p' ihp => exact ihp Y hc.2
        have hseg_last : (A :: (l₁ ++ [A])).getLast? = some A := by
          have haux : ∀ (X : Finset (Fin n)) (p : List (Finset (Fin n))),
              (X :: (p ++ [A])).getLast? = some A := by
            intro X p
            induction p generalizing X with
            | nil => simp
            | cons Y p' ih => simpa using ih Y
          exact haux A l₁
        have hineq := g_chain_ineq hg rfl hseg_last (hpref_chain A l₁ l₂ hchain)
        have hseg0 : chainHeight P (A :: (l₁ ++ [A])) = 0 := by
          have hnonpos : R * (chainHeight P (A :: (l₁ ++ [A])) : ℝ) ≤ 0 := by linarith
          exact Nat.eq_zero_of_le_zero
            (by exact_mod_cast nonpos_of_mul_nonpos_right hnonpos hRpos)
        have hsplit := chainHeight_append_cons P (A :: l₁) A l₂
        change chainHeight P (A :: (l₁ ++ A :: l₂)) =
          chainHeight P (A :: (l₁ ++ [A])) + chainHeight P (A :: l₂) at hsplit
        rw [hseg0, zero_add] at hsplit
        have hlen' : (A :: l₂).length ≤ k := by
          simp only [List.length_cons, List.length_append] at hlen ⊢; omega
        obtain ⟨L', hnodup', hhead', hsub', hchain', hht'⟩ :=
          exists_nodup_isGChain_of_pos_symm hRpos hg k (A :: l₂) hlen' (List.cons_ne_nil _ _)
            (hdrop_chain A l₁ l₂ hchain)
        refine ⟨L', hnodup', hhead', fun X hX ↦ ?_, hchain', hht'.trans hsplit.symm⟩
        rcases List.mem_cons.mp (hsub' X hX) with rfl | hXl2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hXl2))
      · cases rest with
        | nil => exact ⟨[A], List.nodup_singleton A, rfl, fun _ h ↦ h, hchain, rfl⟩
        | cons B rest' =>
            have hlen' : (B :: rest').length ≤ k := by
              simp only [List.length_cons] at hlen ⊢; omega
            obtain ⟨L_r, hnodup_r, hhead_r, hsub_r, hchain_r, hht_r⟩ :=
              exists_nodup_isGChain_of_pos_symm hRpos hg k (B :: rest') hlen'
                (List.cons_ne_nil _ _) hchain.2
            cases L_r with
            | nil => simp at hhead_r
            | cons B' tail_r =>
                have hBB' : B' = B := by simpa using hhead_r
                subst hBB'
                have hAnmem : A ∉ B' :: tail_r := fun h ↦ hmem (hsub_r A h)
                refine ⟨A :: B' :: tail_r, List.nodup_cons.mpr ⟨hAnmem, hnodup_r⟩, rfl,
                  fun X hX ↦ ?_, ⟨hchain.1, hchain_r⟩, ?_⟩
                · rcases List.mem_cons.mp hX with rfl | hXr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hsub_r X hXr)
                · simp [hht_r]

/-- Under feasibility, any `g`-chain starting at `L₁` (even with repeated subsets) has height at
most `hSecure P L₁`. -/
theorem le_hSecure_of_isGChain_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {L₁ : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hhead : L.head? = some L₁) (hchain : IsGChain P L) : chainHeight P L ≤ hSecure P L₁ := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_isSymmAchievable_of_isFeasible hfeas
  obtain ⟨g, hg⟩ := exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  have hne : L ≠ [] := fun h ↦ by simp [h] at hhead
  obtain ⟨L', hnodup', hhead', _, hchain', hht'⟩ :=
    exists_nodup_isGChain_of_pos_symm hRpos hg L.length L le_rfl hne hchain
  rw [← hht']
  exact le_hSecure_of_isGChain_nodup hnodup' (hhead'.trans hhead) hchain'

/-- Under feasibility, `chainHeight P (L₁ :: rest) ≤ hSecure P L₁` for any `g`-chain. -/
lemma chainHeight_le_hSecure_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) {L₁ : Finset (Fin n)} {rest : List (Finset (Fin n))}
    (hchain : IsGChain P (L₁ :: rest)) : chainHeight P (L₁ :: rest) ≤ hSecure P L₁ :=
  le_hSecure_of_isGChain_of_isFeasible hfeas rfl hchain

/-- Under feasibility (`0 < symmetricCapacity P`), `hSecure P L₁` coincides with the unrestricted
supremum of `chainHeight P L` over all `g`-chains `L` starting at `L₁`. -/
theorem hSecure_eq_sSup_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) (L₁ : Finset (Fin n)) :
    hSecure P L₁ = sSup { k : ℕ | ∃ L : List (Finset (Fin n)),
      L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k } := by
  have hbdd : BddAbove { k : ℕ | ∃ L : List (Finset (Fin n)),
      L.head? = some L₁ ∧ IsGChain P L ∧ chainHeight P L = k } := by
    refine ⟨hSecure P L₁, ?_⟩
    rintro k ⟨L, hhead, hchain, rfl⟩
    exact le_hSecure_of_isGChain_of_isFeasible hfeas hhead hchain
  refine le_antisymm ?_ ?_
  · obtain ⟨L, _, hhead, hchain, hht⟩ := exists_isGChain_nodup_eq_hSecure P L₁
    rw [← hht]
    exact le_csSup hbdd ⟨L, hhead, hchain, rfl⟩
  · refine csSup_le ⟨0, [L₁], rfl, isGChain_singleton P L₁, rfl⟩ ?_
    rintro k ⟨L, hhead, hchain, rfl⟩
    exact le_hSecure_of_isGChain_of_isFeasible hfeas hhead hchain

end HChainAndHSecure

end Papers.arxiv_2105_07211

end

