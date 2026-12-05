module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.TwoQueryAdaptive
public import Papers.arxiv_2111_01060.TwoQueryDist

import all Papers.arxiv_2111_01060.Defs
import all Papers.arxiv_2111_01060.DeletionMap
import all Papers.arxiv_2111_01060.Preliminaries

/-!
# Two-Query Strip Partition and Claim 1 (Section 3.2, `clm:fraction`)

This module defines the $O(\log m)$ geometric gap-strip partition $P_j$ of pairs in
$[2m] \times [2m]$ and proves Claim 1 from Section 3.2 of Blocki, Cheng, Grigorescu, Li, Zheng,
and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions
and Deletions* (`arXiv:2111.01060`), under standard Lean axioms, together with instantiations
for public-key, private-key, and oblivious-channel-on-average $2$-query insdel LDCs.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryPairStart`, `Papers.arxiv_2111_01060.twoQueryPairEnd`,
  `Papers.arxiv_2111_01060.twoQueryPairGap`: Canonical `(k, ℓ, d)` coordinates of a $2$-element
  index subset.
* `Papers.arxiv_2111_01060.twoQueryNumStrips`, `Papers.arxiv_2111_01060.twoQueryStrip`,
  `Papers.arxiv_2111_01060.twoQueryGamma`: Strip count $t = \lceil \log_c(2m) \rceil$, strip
  $P_j$, and constant $\gamma(\delta, \varepsilon)$.
* `Papers.arxiv_2111_01060.claim_fraction_of_delHitProb`,
  `Papers.arxiv_2111_01060.claim_fraction_of_isNonAdaptiveInsdelLDC`,
  `Papers.arxiv_2111_01060.claim_fraction_of_privKey`,
  `Papers.arxiv_2111_01060.claim_fraction_of_channel`: Claim 1 in general hitting-probability
  form and for each $2$-query insdel LDC model.

## Source correspondence

* Strip partition and Claim 1 (`\label{clm:fraction}`, `2querylb.tex:106-121`) ↔
  `twoQueryNumStrips`, `twoQueryStrip`, `twoQueryGamma`, `claim_fraction_of_delHitProb`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Pair coordinates and geometric gap strips -/

/-- Smaller coordinate of a 2-element subset `Q ⊆ Fin M`. -/
def twoQueryPairStart {M : ℕ} (Q : {Q : Finset (Fin M) // Q.card = 2}) : Fin M :=
  (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).coord 0

/-- Larger coordinate of a 2-element subset `Q ⊆ Fin M`. -/
def twoQueryPairEnd {M : ℕ} (Q : {Q : Finset (Fin M) // Q.card = 2}) : Fin M :=
  (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).coord 1

/-- Inter-coordinate gap `twoQueryPairEnd Q - twoQueryPairStart Q ≥ 1`. -/
def twoQueryPairGap {M : ℕ} (Q : {Q : Finset (Fin M) // Q.card = 2}) : ℕ :=
  (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).gaps 0

theorem twoQueryPairStart_lt_end {M : ℕ}
    (Q : {Q : Finset (Fin M) // Q.card = 2}) :
    twoQueryPairStart Q < twoQueryPairEnd Q :=
  (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).coord_strictMono (by decide : (0 : Fin 2) < 1)

theorem twoQueryPairGap_pos {M : ℕ}
    (Q : {Q : Finset (Fin M) // Q.card = 2}) :
    1 ≤ twoQueryPairGap Q :=
  (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).gaps_pos 0

theorem twoQueryPairGap_eq_sub {M : ℕ}
    (Q : {Q : Finset (Fin M) // Q.card = 2}) :
    twoQueryPairGap Q = (twoQueryPairEnd Q).1 - (twoQueryPairStart Q).1 := by
  dsimp only [twoQueryPairStart, twoQueryPairEnd, twoQueryPairGap]
  rw [GapTuple.coord_def, GapTuple.coord_def]
  have h0 : (∑ j : Fin (2 - 1), if j.1 < (0 : Fin 2).1 then
      (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).gaps j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
  have h1 : (∑ j : Fin (2 - 1), if j.1 < (1 : Fin 2).1 then
      (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).gaps j else 0) =
      (GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2).gaps 0 := by
    rw [Finset.sum_eq_single (0 : Fin (2 - 1))
      (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [h0, h1]
  omega

theorem twoQueryPair_eq_pair {M : ℕ}
    (Q : {Q : Finset (Fin M) // Q.card = 2}) :
    Q.1 = {twoQueryPairStart Q, twoQueryPairEnd Q} := by
  let T := GapTuple.ofFinset (by decide : 1 ≤ 2) Q.1 Q.2
  have hto : T.toFinset = Q.1 := by
    change ((gapTupleEquivFinset (by decide : 1 ≤ 2))
      ((gapTupleEquivFinset (by decide : 1 ≤ 2)).symm Q)).1 = Q.1
    rw [Equiv.apply_symm_apply]
  rw [← hto]
  ext x
  rw [GapTuple.mem_toFinset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, twoQueryPairStart, twoQueryPairEnd]
  exact ⟨fun ⟨r, hr⟩ ↦ by fin_cases r <;> [exact Or.inl hr.symm; exact Or.inr hr.symm],
    fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) (fun hx ↦ ⟨1, hx.symm⟩)⟩

theorem twoQueryPair_injective {M : ℕ} :
    Function.Injective (fun Q : {Q : Finset (Fin M) // Q.card = 2} ↦
      (twoQueryPairStart Q, twoQueryPairEnd Q)) := by
  intro Q₁ Q₂ h
  apply Subtype.ext
  rw [twoQueryPair_eq_pair Q₁, twoQueryPair_eq_pair Q₂]
  have h1 : twoQueryPairStart Q₁ = twoQueryPairStart Q₂ := congrArg Prod.fst h
  have h2 : twoQueryPairEnd Q₁ = twoQueryPairEnd Q₂ := congrArg Prod.snd h
  rw [h1, h2]

private theorem pair_eq_of_lt {α : Type*} [LinearOrder α] {a b x y : α}
    (hab : a < b) (hxy : x < y) (heq : ({a, b} : Finset α) = {x, y}) :
    a = x ∧ b = y := by
  have ha : a ∈ ({x, y} : Finset α) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({x, y} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hx : x ∈ ({a, b} : Finset α) := heq.symm ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({a, b} : Finset α) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd hab (lt_asymm hxy)
  · exact absurd hab (lt_irrefl _)

private theorem twoQueryPair_liftRuleQueries {m : ℕ} (hqm : 2 ≤ m)
    (D : Finset (Fin (2 * m))) (hD : D.card ≤ m) (r : NonAdaptiveRule Bool Bool m 2) :
    let Q₀ : {Q : Finset (Fin m) // Q.card = 2} :=
      ⟨(r.toExactQueryRule hqm).queries, (r.toExactQueryRule hqm).card_eq⟩
    let Q' := liftRuleQueries hqm D hD r
    twoQueryPairStart Q' = delPreimage D ⟨(twoQueryPairStart Q₀).1, by omega⟩ ∧
      twoQueryPairEnd Q' = delPreimage D ⟨(twoQueryPairEnd Q₀).1, by omega⟩ ∧
      twoQueryPairGap Q' =
        (delPreimage D ⟨(twoQueryPairEnd Q₀).1, by omega⟩).1 -
          (delPreimage D ⟨(twoQueryPairStart Q₀).1, by omega⟩).1 := by
  intro Q₀ Q'
  have hQ'_set : Q'.1 = {delPreimage D ⟨(twoQueryPairStart Q₀).1, by omega⟩,
      delPreimage D ⟨(twoQueryPairEnd Q₀).1, by omega⟩} := by
    change liftQuerySet D hD (r.toExactQueryRule hqm).queries = _
    ext z
    rw [mem_liftQuerySet_iff]
    have hQ₀_set := twoQueryPair_eq_pair Q₀
    simp only [Q₀] at hQ₀_set
    rw [hQ₀_set]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨twoQueryPairStart Q₀, Or.inl rfl, rfl⟩
      · exact ⟨twoQueryPairEnd Q₀, Or.inr rfl, rfl⟩
  rw [twoQueryPair_eq_pair Q'] at hQ'_set
  have hlt1 := twoQueryPairStart_lt_end Q'
  have hlt2 : delPreimage D ⟨(twoQueryPairStart Q₀).1, by omega⟩ <
      delPreimage D ⟨(twoQueryPairEnd Q₀).1, by omega⟩ :=
    delPreimage_strictMono D (Fin.mk_lt_mk.mpr (twoQueryPairStart_lt_end Q₀))
  obtain ⟨hs, he⟩ := pair_eq_of_lt hlt1 hlt2 hQ'_set
  refine ⟨hs, he, ?_⟩
  rw [twoQueryPairGap_eq_sub Q', hs, he]

/-- Number of gap strips `t = ⌈log_c(2m)⌉`. -/
noncomputable def twoQueryNumStrips (m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (twoQueryGapConst ε))

theorem twoQueryNumStrips_def (m : ℕ) (ε : ℝ) :
    twoQueryNumStrips m ε = Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (twoQueryGapConst ε)) := by
  rfl

/-- Gap strip `P_j = {(k, d) : c^j ≤ d < c^{j+1}}` (0-indexed) over `2`-element subsets of
`Fin (2 * m)`. -/
noncomputable def twoQueryStrip (m : ℕ) (c : ℝ) (j : ℕ) :
    Finset {Q : Finset (Fin (2 * m)) // Q.card = 2} :=
  Finset.univ.filter fun Q ↦
    c ^ j ≤ (twoQueryPairGap Q : ℝ) ∧ (twoQueryPairGap Q : ℝ) < c ^ (j + 1)

theorem mem_twoQueryStrip_iff {m : ℕ} {c : ℝ} {j : ℕ}
    {Q : {Q : Finset (Fin (2 * m)) // Q.card = 2}} :
    Q ∈ twoQueryStrip m c j ↔
      c ^ j ≤ (twoQueryPairGap Q : ℝ) ∧ (twoQueryPairGap Q : ℝ) < c ^ (j + 1) := by
  simp [twoQueryStrip]

/-- Strip density constant `γ(δ, ε) = ε / (8 c'(δ) c(ε)^2)`. -/
noncomputable def twoQueryGamma (δ ε : ℝ) : ℝ :=
  ε / (8 * twoQueryAntiConcConst δ * twoQueryGapConst ε ^ 2)

theorem twoQueryGamma_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < twoQueryGamma δ ε := by
  have hc := two_lt_twoQueryGapConst hε0 hε1
  have hc' := twoQueryAntiConcConst_pos hδ0
  dsimp only [twoQueryGamma]
  positivity

theorem twoQueryGamma_le_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    twoQueryGamma δ ε ≤ 1 := by
  have hc : 2 < twoQueryGapConst ε := two_lt_twoQueryGapConst hε0 hε1
  have hcsq : 4 < twoQueryGapConst ε ^ 2 := by nlinarith only [hc]
  have hanti : 64 ≤ twoQueryAntiConcConst δ := by
    rw [twoQueryAntiConcConst_def]
    rw [le_div_iff₀ (sq_pos_of_pos hδ0)]
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
    nlinarith only [hδsq]
  have hden : 2048 ≤ 8 * twoQueryAntiConcConst δ * twoQueryGapConst ε ^ 2 := by
    nlinarith only [hcsq, hanti]
  dsimp only [twoQueryGamma]
  rw [div_le_one (by positivity)]
  linarith

private theorem card_ico_one_ceil_lt {B : ℝ} (hB : 0 < B) :
    ((Finset.Ico 1 (Nat.ceil B)).card : ℝ) < B := by
  rw [Nat.card_Ico]
  have hceil_pos : 1 ≤ Nat.ceil B := Nat.ceil_pos.mpr hB
  have hlt := Nat.ceil_lt_add_one hB.le
  rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  linarith

theorem card_filter_pairStart_eq_le {M : ℕ} (k : Fin M) {B : ℝ} (hB : 0 < B) :
    ((Finset.univ.filter fun Q : {Q : Finset (Fin M) // Q.card = 2} ↦
        twoQueryPairStart Q = k ∧ (twoQueryPairGap Q : ℝ) < B).card : ℝ) ≤ B := by
  let s := Finset.univ.filter fun Q : {Q : Finset (Fin M) // Q.card = 2} ↦
    twoQueryPairStart Q = k ∧ (twoQueryPairGap Q : ℝ) < B
  have hinj : Set.InjOn twoQueryPairGap (s : Set {Q : Finset (Fin M) // Q.card = 2}) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hgap
    rw [Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
    apply twoQueryPair_injective
    dsimp only
    ext1
    · exact hQ₁.2.1.trans hQ₂.2.1.symm
    · have hg1 := twoQueryPairGap_eq_sub Q₁
      have hg2 := twoQueryPairGap_eq_sub Q₂
      have hlt1 := twoQueryPairStart_lt_end Q₁
      have hlt2 := twoQueryPairStart_lt_end Q₂
      have hs_eq : (twoQueryPairStart Q₁).1 = (twoQueryPairStart Q₂).1 :=
        congrArg Fin.val (hQ₁.2.1.trans hQ₂.2.1.symm)
      apply Fin.ext
      change (twoQueryPairEnd Q₁).1 = (twoQueryPairEnd Q₂).1
      omega
  have hmap : s.card ≤ (Finset.Ico 1 (Nat.ceil B)).card := by
    calc
      s.card = (s.image twoQueryPairGap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico 1 (Nat.ceil B)).card := by
          refine Finset.card_le_card fun d hd ↦ ?_
          rw [Finset.mem_image] at hd
          rcases hd with ⟨Q, hQ, rfl⟩
          rw [Finset.mem_filter] at hQ
          exact Finset.mem_Ico.mpr ⟨twoQueryPairGap_pos Q, Nat.lt_ceil.mpr hQ.2.2⟩
  exact (Nat.cast_le.mpr hmap).trans (card_ico_one_ceil_lt hB).le

theorem card_filter_pairEnd_eq_le {M : ℕ} (ℓ : Fin M) {B : ℝ} (hB : 0 < B) :
    ((Finset.univ.filter fun Q : {Q : Finset (Fin M) // Q.card = 2} ↦
        twoQueryPairEnd Q = ℓ ∧ (twoQueryPairGap Q : ℝ) < B).card : ℝ) ≤ B := by
  let s := Finset.univ.filter fun Q : {Q : Finset (Fin M) // Q.card = 2} ↦
    twoQueryPairEnd Q = ℓ ∧ (twoQueryPairGap Q : ℝ) < B
  have hinj : Set.InjOn twoQueryPairGap (s : Set {Q : Finset (Fin M) // Q.card = 2}) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hgap
    rw [Finset.mem_coe, Finset.mem_filter] at hQ₁ hQ₂
    apply twoQueryPair_injective
    dsimp only
    ext1
    · have hg1 := twoQueryPairGap_eq_sub Q₁
      have hg2 := twoQueryPairGap_eq_sub Q₂
      have hlt1 := twoQueryPairStart_lt_end Q₁
      have hlt2 := twoQueryPairStart_lt_end Q₂
      have he_eq : (twoQueryPairEnd Q₁).1 = (twoQueryPairEnd Q₂).1 :=
        congrArg Fin.val (hQ₁.2.1.trans hQ₂.2.1.symm)
      apply Fin.ext
      change (twoQueryPairStart Q₁).1 = (twoQueryPairStart Q₂).1
      omega
    · exact hQ₁.2.1.trans hQ₂.2.1.symm
  have hmap : s.card ≤ (Finset.Ico 1 (Nat.ceil B)).card := by
    calc
      s.card = (s.image twoQueryPairGap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico 1 (Nat.ceil B)).card := by
          refine Finset.card_le_card fun d hd ↦ ?_
          rw [Finset.mem_image] at hd
          rcases hd with ⟨Q, hQ, rfl⟩
          rw [Finset.mem_filter] at hQ
          exact Finset.mem_Ico.mpr ⟨twoQueryPairGap_pos Q, Nat.lt_ceil.mpr hQ.2.2⟩
  exact (Nat.cast_le.mpr hmap).trans (card_ico_one_ceil_lt hB).le

theorem card_twoQueryStrip_le (m : ℕ) {c : ℝ} (hc : 1 < c) (j : ℕ) :
    ((twoQueryStrip m c j).card : ℝ) ≤ 2 * (m : ℝ) * c ^ (j + 1) := by
  have hc_pow : 0 < c ^ (j + 1) := pow_pos (by linarith) _
  have hpart : (twoQueryStrip m c j).card =
      ∑ k : Fin (2 * m), (Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
        twoQueryPairStart Q = k ∧
          c ^ j ≤ (twoQueryPairGap Q : ℝ) ∧ (twoQueryPairGap Q : ℝ) < c ^ (j + 1)).card := by
    rw [twoQueryStrip, ← Finset.card_biUnion]
    · congr 1; ext Q; simp [and_comm]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun Q h1 h2 ↦ hne ?_
      rw [Finset.mem_filter] at h1 h2
      exact h1.2.1.symm.trans h2.2.1
  rw [hpart, Nat.cast_sum]
  calc
    ∑ k : Fin (2 * m), ((Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
        twoQueryPairStart Q = k ∧
          c ^ j ≤ (twoQueryPairGap Q : ℝ) ∧ (twoQueryPairGap Q : ℝ) < c ^ (j + 1)).card : ℝ)
      ≤ ∑ k : Fin (2 * m), ((Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
          twoQueryPairStart Q = k ∧ (twoQueryPairGap Q : ℝ) < c ^ (j + 1)).card : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro Q hQ; rw [Finset.mem_filter] at hQ ⊢; exact ⟨hQ.1, hQ.2.1, hQ.2.2.2⟩
    _ ≤ ∑ _k : Fin (2 * m), c ^ (j + 1) :=
        Finset.sum_le_sum fun k _ ↦ card_filter_pairStart_eq_le k hc_pow
    _ = 2 * (m : ℝ) * c ^ (j + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem twoQueryNumStrips_pos {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ twoQueryNumStrips m ε := by
  have hc : 1 < twoQueryGapConst ε := one_lt_twoQueryGapConst hε0 hε1
  have hlogc : 0 < Real.log (twoQueryGapConst ε) := Real.log_pos hc
  have h2m : 1 < 2 * (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlogm : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos h2m
  exact Nat.ceil_pos.mpr (div_pos hlogm hlogc)

private theorem two_mul_le_pow_numStrips {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 * (m : ℝ) ≤ twoQueryGapConst ε ^ twoQueryNumStrips m ε := by
  have hc : 1 < twoQueryGapConst ε := one_lt_twoQueryGapConst hε0 hε1
  have hlogc : 0 < Real.log (twoQueryGapConst ε) := Real.log_pos hc
  have h2m : 0 < 2 * (m : ℝ) := by positivity
  have hle : Real.log (2 * (m : ℝ)) ≤
      (twoQueryNumStrips m ε : ℝ) * Real.log (twoQueryGapConst ε) := by
    have h1 := Nat.le_ceil (Real.log (2 * (m : ℝ)) / Real.log (twoQueryGapConst ε))
    change Real.log (2 * (m : ℝ)) / Real.log (twoQueryGapConst ε) ≤ (twoQueryNumStrips m ε : ℝ)
      at h1
    rwa [div_le_iff₀ hlogc] at h1
  rw [← Real.log_pow] at hle
  exact (Real.log_le_log_iff h2m (pow_pos (by linarith) _)).mp hle

private theorem exists_strip_index_of_lt_pow {c x : ℝ} (_hc : 1 < c) {t : ℕ}
    (hx1 : 1 ≤ x) (hxt : x < c ^ t) :
    ∃ j : ℕ, j < t ∧ c ^ j ≤ x ∧ x < c ^ (j + 1) := by
  induction t with
  | zero => simp at hxt; linarith
  | succ t ih =>
    by_cases hlt : x < c ^ t
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨t, Nat.lt_succ_self t, not_lt.mp hlt, hxt⟩

/-! ### Claim 1 (`clm:fraction`) -/

/-- **Claim 1** (`clm:fraction`, `2querylb.tex:108-121`): if `delHitProb` under `twoQueryDelPMF`
is at least `5 * ε / 4`, then there exists a strip `j : Fin (twoQueryNumStrips m ε)` whose
intersection with `stdGoodSet C 2 ε i` has size at least `γ(δ, ε) * m * c^{j+1}`. -/
theorem claim_fraction_of_delHitProb {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool)) (i : Fin n)
    (μDec : PMF (NonAdaptiveRule Bool Bool m 2))
    (hhit : 5 * ε / 4 ≤ delHitProb C (by omega : 2 ≤ m) ε i (twoQueryDelPMF m hδ0.le hδ1) μDec) :
    ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ) := by
  classical
  let h2m : 2 ≤ m := by omega
  let instFin : Fintype (NonAdaptiveRule Bool Bool m 2) :=
    @Fintype.ofFinite _ nonAdaptiveRule_finite
  let Ddist := twoQueryDelPMF m hδ0.le hδ1
  let c := twoQueryGapConst ε
  have hc1 : 1 < c := one_lt_twoQueryGapConst hε0 hε1
  have hsum_mu : (∑ r : NonAdaptiveRule Bool Bool m 2, (μDec r).toReal) = 1 := by
    have hts := μDec.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ ↦ μDec.apply_ne_top r), hts, ENNReal.toReal_one]
  let ruleHit (r : NonAdaptiveRule Bool Bool m 2) : ℝ :=
    ∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries h2m D hD r ∈ stdGoodSet C 2 ε i then (Ddist D).toReal else 0
      else 0
  have hdel_rew : delHitProb C h2m ε i Ddist μDec =
      ∑ r : NonAdaptiveRule Bool Bool m 2, (μDec r).toReal * ruleHit r := by
    rw [delHitProb_eq_sum_rule]
    have hterm : ∀ D : Finset (Fin (2 * m)),
        (Ddist D).toReal * (if hD : D.card ≤ m then
          ∑' r : NonAdaptiveRule Bool Bool m 2,
            if liftRuleQueries h2m D hD r ∈ stdGoodSet C 2 ε i then (μDec r).toReal else 0
          else 0) =
        ∑ r : NonAdaptiveRule Bool Bool m 2, (μDec r).toReal *
          if hD : D.card ≤ m then
            if liftRuleQueries h2m D hD r ∈ stdGoodSet C 2 ε i then (Ddist D).toReal else 0
          else 0 := fun D ↦ by
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
      · simp [hD]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  have hex_r : ∃ r : NonAdaptiveRule Bool Bool m 2, 5 * ε / 4 ≤ ruleHit r := by
    by_contra hnot
    push Not at hnot
    have hlt : (∑ r : NonAdaptiveRule Bool Bool m 2, (μDec r).toReal * ruleHit r) <
        ∑ r : NonAdaptiveRule Bool Bool m 2, (μDec r).toReal * (5 * ε / 4) := by
      have hpos : ∃ r : NonAdaptiveRule Bool Bool m 2, μDec r ≠ 0 := μDec.support_nonempty
      rcases hpos with ⟨r₀, hr₀⟩
      have hr₀_pos : 0 < (μDec r₀).toReal := ENNReal.toReal_pos hr₀ (μDec.apply_ne_top r₀)
      exact Finset.sum_lt_sum
        (fun r _ ↦ mul_le_mul_of_nonneg_left (hnot r).le ENNReal.toReal_nonneg)
        ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hnot r₀) hr₀_pos⟩
    rw [← Finset.sum_mul, hsum_mu, one_mul, ← hdel_rew] at hlt
    linarith
  obtain ⟨r, hr⟩ := hex_r
  let Q₀ : {Q : Finset (Fin m) // Q.card = 2} :=
    ⟨(r.toExactQueryRule h2m).queries, (r.toExactQueryRule h2m).card_eq⟩
  let k₁ := twoQueryPairStart Q₀
  let k₂ := twoQueryPairEnd Q₀
  have hk : k₁ < k₂ := twoQueryPairStart_lt_end Q₀
  let d : ℕ := k₂.1 - k₁.1
  have hd_pos : 1 ≤ d := by have : k₁.1 < k₂.1 := hk; dsimp only [d]; omega
  let A : Finset {Q : Finset (Fin (2 * m)) // Q.card = 2} :=
    (stdGoodSet C 2 ε i).filter fun Q ↦
      d ≤ twoQueryPairGap Q ∧ (twoQueryPairGap Q : ℝ) ≤ c * (d : ℝ)
  have hgap_ge : ∀ (D : Finset (Fin (2 * m))) (hD : D.card ≤ m),
      d ≤ twoQueryPairGap (liftRuleQueries h2m D hD r) := fun D hD ↦ by
    have hgap := (twoQueryPair_liftRuleQueries h2m D hD r).2.2
    have hsub := delPreimage_sub_eq_add_card_inter_Ioo D
      (k₁ := (⟨k₁.1, by omega⟩ : Fin (2 * m - D.card)))
      (k₂ := (⟨k₂.1, by omega⟩ : Fin (2 * m - D.card))) (Fin.mk_lt_mk.mpr hk)
    dsimp only [k₁, k₂, Q₀] at hsub
    dsimp only [d, k₁, k₂, Q₀]
    rw [hgap]
    omega
  have hgap_tail : (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if c * (d : ℝ) < (twoQueryPairGap (liftRuleQueries h2m D hD r) : ℝ) then
          (Ddist D).toReal else 0
      else 0) ≤ ε := by
    have h := twoQueryDelPMF_prob_delPreimage_gap_gt_le hδ0 hδ1 hε0 hε1 hk
    refine le_trans (Finset.sum_le_sum fun D _ ↦ ?_) h
    by_cases hD : D.card ≤ m
    · simp only [hD, ↓reduceDIte]
      have hgap := (twoQueryPair_liftRuleQueries h2m D hD r).2.2
      rw [hgap]
    · simp [hD]
  have hA_prob : ε / 4 ≤ ∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries h2m D hD r ∈ A then (Ddist D).toReal else 0
      else 0 := by
    have hsplit : ruleHit r ≤ (∑ D : Finset (Fin (2 * m)),
        if hD : D.card ≤ m then
          if liftRuleQueries h2m D hD r ∈ A then (Ddist D).toReal else 0
        else 0) + (∑ D : Finset (Fin (2 * m)),
        if hD : D.card ≤ m then
          if c * (d : ℝ) < (twoQueryPairGap (liftRuleQueries h2m D hD r) : ℝ) then
            (Ddist D).toReal else 0
        else 0) := by
      dsimp only [ruleHit]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D _ ↦ ?_
      have hnn : 0 ≤ (Ddist D).toReal := ENNReal.toReal_nonneg
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte, A, Finset.mem_filter]
        have hge := hgap_ge D hD
        by_cases hg : liftRuleQueries h2m D hD r ∈ stdGoodSet C 2 ε i <;>
          by_cases hle : (twoQueryPairGap (liftRuleQueries h2m D hD r) : ℝ) ≤ c * (d : ℝ)
        · have hnot : ¬ (c * (d : ℝ) < (twoQueryPairGap (liftRuleQueries h2m D hD r) : ℝ)) :=
            not_lt.mpr hle
          simp [hg, hge, hle, hnot]
        · have hlt : c * (d : ℝ) < (twoQueryPairGap (liftRuleQueries h2m D hD r) : ℝ) :=
            lt_of_not_ge hle
          simp [hg, hle, hlt]
        · simp [hg, hle]; split_ifs <;> linarith
        · simp [hg, hle]; split_ifs <;> linarith
      · simp [hD]
    linarith
  have hA_sum_pair : (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if liftRuleQueries h2m D hD r ∈ A then (Ddist D).toReal else 0
      else 0) ≤
      ∑ _Q ∈ A, twoQueryAntiConcConst δ / ((m : ℝ) * (d : ℝ)) := by
    have heq_sum : (∑ D : Finset (Fin (2 * m)),
        if hD : D.card ≤ m then
          if liftRuleQueries h2m D hD r ∈ A then (Ddist D).toReal else 0
        else 0) =
        ∑ Q ∈ A, ∑ D : Finset (Fin (2 * m)),
          if hD : D.card ≤ m then
            if liftRuleQueries h2m D hD r = Q then (Ddist D).toReal else 0
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases hD : D.card ≤ m
      · simp only [hD, ↓reduceDIte]
        by_cases hmem : liftRuleQueries h2m D hD r ∈ A
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
            Finset.sum_eq_single (liftRuleQueries h2m D hD r)
              (fun Q _ hne ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm)))
              (fun hn ↦ False.elim (hn hmem))]
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem h))]
          symm
          refine Finset.sum_eq_zero fun Q hQ ↦
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hmem (h ▸ hQ)))
      · simp [hD]
    rw [heq_sum]
    refine Finset.sum_le_sum fun Q _ ↦ ?_
    have hp := twoQueryDelPMF_prob_delPreimage_pair_eq_le hδ0 hδ1 hk
      (twoQueryPairStart Q) (twoQueryPairEnd Q)
    refine le_trans (Finset.sum_le_sum fun D _ ↦ ?_) hp
    by_cases hD : D.card ≤ m
    · simp only [hD, ↓reduceDIte]
      have hpair := twoQueryPair_liftRuleQueries h2m D hD r
      by_cases hQ : liftRuleQueries h2m D hD r = Q
      · have hs : delPreimage D ⟨k₁.1, by omega⟩ = twoQueryPairStart Q := by
          rw [← hQ]; exact hpair.1.symm
        have he : delPreimage D ⟨k₂.1, by omega⟩ = twoQueryPairEnd Q := by
          rw [← hQ]; exact hpair.2.1.symm
        simp [hQ, hs, he, Ddist]
      · have hne : ¬ (delPreimage D ⟨k₁.1, by omega⟩ = twoQueryPairStart Q ∧
            delPreimage D ⟨k₂.1, by omega⟩ = twoQueryPairEnd Q) := by
          rintro ⟨hs, he⟩
          apply hQ
          apply twoQueryPair_injective
          ext1
          · exact hpair.1.trans hs
          · exact hpair.2.1.trans he
        simp [hQ, hne]
    · simp [hD]
  have hA_card : ε * (m : ℝ) * (d : ℝ) / (4 * twoQueryAntiConcConst δ) ≤ (A.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul] at hA_sum_pair
    have hc' := twoQueryAntiConcConst_pos hδ0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hd_posR : (0 : ℝ) < (d : ℝ) := by positivity
    have hmul : ε / 4 ≤ (A.card : ℝ) * (twoQueryAntiConcConst δ / ((m : ℝ) * (d : ℝ))) :=
      hA_prob.trans hA_sum_pair
    rw [div_le_iff₀ (by positivity)]
    have h1 : ε * ((m : ℝ) * (d : ℝ)) ≤
        4 * (A.card : ℝ) * twoQueryAntiConcConst δ := by
      have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 4 * ((m : ℝ) * (d : ℝ)))
      field_simp [hm_pos.ne', hd_posR.ne'] at this
      linarith
    linarith
  let t := twoQueryNumStrips m ε
  have h2m_pow : 2 * (m : ℝ) ≤ c ^ t := two_mul_le_pow_numStrips hm hε0 hε1
  have hd_lt_pow : (d : ℝ) < c ^ t := by
    have hd_lt_m : d < m := by dsimp only [d]; omega
    have hm_lt : (d : ℝ) < 2 * (m : ℝ) := by
      have : (d : ℝ) < (m : ℝ) := by exact_mod_cast hd_lt_m
      linarith [show (0 : ℝ) < (m : ℝ) by positivity]
    exact hm_lt.trans_le h2m_pow
  obtain ⟨j', hj'_lt, hj'_lo, hj'_hi⟩ :=
    exists_strip_index_of_lt_pow hc1 (by exact_mod_cast hd_pos) hd_lt_pow
  let S_idx : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ j.1 = j' ∨ j.1 = j' + 1
  have hS_idx_ne : S_idx.Nonempty :=
    ⟨⟨j', hj'_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  have hS_idx_card : S_idx.card ≤ 2 := by
    have hsub : S_idx.image Fin.val ⊆ {j', j' + 1} := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      rcases hj.2 with h | h <;> simp [h]
    calc
      S_idx.card = (S_idx.image Fin.val).card :=
        (Finset.card_image_of_injective S_idx Fin.val_injective).symm
      _ ≤ ({j', j' + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := (Finset.card_insert_le j' {j' + 1}).trans (by simp)
  have hA_cov : ∀ Q ∈ A, ∃ j ∈ S_idx, Q ∈ twoQueryStrip m c j.1 ∩ stdGoodSet C 2 ε i :=
    fun Q hQ ↦ by
      rw [Finset.mem_filter] at hQ
      have hgap_lt_2m : (twoQueryPairGap Q : ℝ) < 2 * (m : ℝ) := by
        have h1 := twoQueryPairGap_eq_sub Q
        have hlt := (twoQueryPairEnd Q).2
        have : twoQueryPairGap Q < 2 * m := by omega
        exact_mod_cast this
      have hgap_lt_ct : (twoQueryPairGap Q : ℝ) < c ^ t := hgap_lt_2m.trans_le h2m_pow
      by_cases hsmall : (twoQueryPairGap Q : ℝ) < c ^ (j' + 1)
      · refine ⟨⟨j', hj'_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
          Finset.mem_inter.mpr ⟨mem_twoQueryStrip_iff.mpr
            ⟨hj'_lo.trans (by exact_mod_cast hQ.2.1), hsmall⟩, hQ.1⟩⟩
      · have hge_pow : c ^ (j' + 1) ≤ (twoQueryPairGap Q : ℝ) := not_lt.mp hsmall
        have hpow_lt : c ^ (j' + 1) < c ^ t := hge_pow.trans_lt hgap_lt_ct
        have hj'1_lt : j' + 1 < t := (pow_lt_pow_iff_right₀ hc1).mp hpow_lt
        have hlt_j2 : (twoQueryPairGap Q : ℝ) < c ^ (j' + 1 + 1) := by
          have h1 : c * (d : ℝ) < c * c ^ (j' + 1) := mul_lt_mul_of_pos_left hj'_hi (by linarith)
          have h2 : c * c ^ (j' + 1) = c ^ (j' + 1 + 1) := by ring
          exact hQ.2.2.trans_lt (h1.trans_eq h2)
        refine ⟨⟨j' + 1, hj'1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
          Finset.mem_inter.mpr ⟨mem_twoQueryStrip_iff.mpr ⟨hge_pow, hlt_j2⟩, hQ.1⟩⟩
  have hsum_A : (A.card : ℝ) ≤
      ∑ j ∈ S_idx, ((twoQueryStrip m c j.1 ∩ stdGoodSet C 2 ε i).card : ℝ) := by
    have hsub : A ⊆ S_idx.biUnion fun j ↦ twoQueryStrip m c j.1 ∩ stdGoodSet C 2 ε i :=
      fun Q hQ ↦ Finset.mem_biUnion.mpr (hA_cov Q hQ)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hex_j : ∃ j ∈ S_idx,
      (A.card : ℝ) / 2 ≤ ((twoQueryStrip m c j.1 ∩ stdGoodSet C 2 ε i).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty hS_idx_ne hnot
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle2 : (S_idx.card : ℝ) * ((A.card : ℝ) / 2) ≤ 2 * ((A.card : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS_idx_card) (by positivity)
    linarith
  obtain ⟨j, hjS, hj_card⟩ := hex_j
  have hj_le : j.1 + 1 ≤ j' + 2 := by
    rw [Finset.mem_filter] at hjS
    rcases hjS.2 with h | h <;> omega
  have hpow_le : c ^ (j.1 + 1) ≤ c ^ 2 * (d : ℝ) := by
    calc
      c ^ (j.1 + 1) ≤ c ^ (j' + 2) := pow_le_pow_right₀ hc1.le hj_le
      _ = c ^ 2 * c ^ j' := by ring
      _ ≤ c ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hj'_lo (by positivity)
  have hc' := twoQueryAntiConcConst_pos hδ0
  have hgamma_le : twoQueryGamma δ ε * (m : ℝ) * c ^ (j.1 + 1) ≤ (A.card : ℝ) / 2 := by
    calc
      twoQueryGamma δ ε * (m : ℝ) * c ^ (j.1 + 1)
        ≤ twoQueryGamma δ ε * (m : ℝ) * (c ^ 2 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (twoQueryGamma_pos hδ0 hε0 hε1).le (Nat.cast_nonneg m))
      _ = (ε * (m : ℝ) * (d : ℝ) / (4 * twoQueryAntiConcConst δ)) / 2 := by
          dsimp only [twoQueryGamma]; change (ε / (8 * twoQueryAntiConcConst δ * c ^ 2)) * (m : ℝ) *
            (c ^ 2 * (d : ℝ)) = _; field_simp [hc'.ne', (by linarith : c ≠ 0)]; ring
      _ ≤ (A.card : ℝ) / 2 := div_le_div_of_nonneg_right hA_card (by norm_num)
  exact ⟨j, hgamma_le.trans hj_card⟩

/-- Claim 1 instantiated for non-adaptive public-key `(2, δ, ε)` insdel LDCs when
`twoQueryBadProbThresh δ (ε / 4) ≤ m`. -/
theorem claim_fraction_of_isNonAdaptiveInsdelLDC {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : twoQueryBadProbThresh δ (ε / 4) ≤ m)
    {C : (Fin n → Bool) → (Fin m → Bool)} {Dec : NonAdaptiveDecoder Bool Bool n 2}
    (hDec : ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → Bool),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε)
    (i : Fin n) :
    ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ) := by
  have hbad := badDelProb_twoQueryDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 4) hm_bad
  have hgood : 1 - ε / 4 ≤ goodDelProb m δ (twoQueryDelPMF m hδ0.le hδ1) := by
    rw [← one_sub_badDelProb_eq_goodDelProb]; linarith
  have hhit := prob_hit_goodSet_of_isNonAdaptiveInsdelLDC hDec (by omega : 2 ≤ m) hε0
    (twoQueryDelPMF m hδ0.le hδ1) hgood i
  have h54 : 5 * ε / 4 ≤ (3 * ε / 2) * (1 - ε / 4) := by nlinarith only [hε0, hε1]
  exact claim_fraction_of_delHitProb hm hδ0 hδ1 hε0 hε1 C i (Dec m i) (h54.trans hhit)

/-- Claim 1 instantiated for non-adaptive private-key `(2, δ, ε)` insdel LDCs when
`μ_err ≤ ε / 16` and `twoQueryBadProbThresh δ (ε / 32) ≤ m`. -/
theorem claim_fraction_of_privKey {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / 16) (hm_bad : twoQueryBadProbThresh δ (ε / 32) ≤ m)
    {S : NonAdaptivePrivKeyScheme Key Bool n m 2}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    ∃ R : Key, ∀ i : Fin n, ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet (S.enc R) 2 ε i).card : ℝ) := by
  have hbad := badDelProb_twoQueryDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 32) hm_bad
  obtain ⟨R, hR⟩ := exists_key_hit_goodSet_of_privKey hS (by omega : 2 ≤ m) hε0 hε1
    (twoQueryDelPMF m hδ0.le hδ1) hbad
  refine ⟨R, fun i ↦ ?_⟩
  have hhit : 5 * ε / 4 ≤ delHitProb (S.enc R) (by omega : 2 ≤ m) ε i
      (twoQueryDelPMF m hδ0.le hδ1) (S.dec R m i) := by
    linarith [hR i]
  exact claim_fraction_of_delHitProb hm hδ0 hδ1 hε0 hε1 (S.enc R) i (S.dec R m i) hhit

/-- Claim 1 instantiated for non-adaptive `(2, ε)` channel-on-average LDCs under
`obliviousDelChannel (twoQueryDelPMF m _ _)` when `twoQueryBadProbThresh δ (ε / 8) ≤ m`. -/
theorem claim_fraction_of_channel {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm_bad : twoQueryBadProbThresh δ (ε / 8) ≤ m)
    {C : (Fin n → Bool) → (Fin m → Bool)} {Dec : NonAdaptiveDecoder Bool Bool n 2}
    (hDec : ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (obliviousDelChannel (twoQueryDelPMF m hδ0.le hδ1) (C x) y).toReal *
          nonAdaptiveDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε)
    (i : Fin n) :
    ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ) := by
  have hbad := badDelProb_twoQueryDelPMF_le_of_ge hδ0 hδ1 (by linarith : 0 < ε / 8) hm_bad
  have hhit := prob_hit_goodSet_of_channel (twoQueryDelPMF m hδ0.le hδ1) hDec (by omega : 2 ≤ m)
    hε0 hbad i
  have h54 : 5 * ε / 4 ≤ 3 * ε / 2 - 2 * (ε / 8) := by linarith
  exact claim_fraction_of_delHitProb hm hδ0 hδ1 hε0 hε1 C i (Dec m i) (h54.trans hhit)

end Papers.arxiv_2111_01060
