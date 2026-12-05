module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multiparty secret
   sharing based on hidden multipliers", arXiv:2108.06967, https://arxiv.org/abs/2108.06967.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2108_06967.HiddenMultiplier
public import Papers.arxiv_2108_06967.MultipartySchemes
public import Papers.arxiv_2108_06967.Primality

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum.Prime

/-!
# Dynamic `(k, n)`-Threshold Secret Sharing Scheme (Section 5)

Formalization of Section 5 (`sec:5`, `main.tex:299-335`) of Vitaly Roman'kov,
*Multiparty secret sharing based on hidden multipliers* (`arXiv:2108.06967`).

## Main definitions

* `Papers.arxiv_2108_06967.thresholdFamily`: the ascending set family
  `T(k) = {V ⊆ Fin n | V.card < k}` of cardinality `∑ m ∈ Finset.range k, n.choose m`
  (with `|T(n)| = 2 ^ n - 1`).
* `Papers.arxiv_2108_06967.thresholdPartySet`: party `j`'s cover subset
  `T_j(k) = {V ∈ T(k) | j ∉ V}`.
* `Papers.arxiv_2108_06967.thresholdBarT`, `Papers.arxiv_2108_06967.thresholdShare`,
  `Papers.arxiv_2108_06967.thresholdCiphertext`, and
  `Papers.arxiv_2108_06967.thresholdEval`: reusable share construction, dynamic threshold
  encryption, and coalition decryption.

## Main results

* `Papers.arxiv_2108_06967.thresholdFamily_card`,
  `Papers.arxiv_2108_06967.thresholdFamily_top_card`,
  `Papers.arxiv_2108_06967.threshold_union_eq_iff`, and
  `Papers.arxiv_2108_06967.lemma1_threshold_cover`: Lemma 1 (`main.tex:303-315`) and the
  ascending chain `T(1) ⊂ T(2) ⊂ ... ⊂ T(n)` with `|T(n)| = 2 ^ n - 1`.
* `Papers.arxiv_2108_06967.threshold_accessStructure_pullback`: structural bridge identifying
  the pullback of `AccessStructure.ofSets {T(k)}` along `thresholdPartySet n n` with
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold (Fin n) k`.
* `Papers.arxiv_2108_06967.threshold_recover`: recovery for every qualified coalition
  `C` (`k ≤ C.card`) using fixed reusable shares independent of `k`.
* `Papers.arxiv_2108_06967.threshold_literal_unqualified_counterexample`: concrete counterexample
  in `(ZMod 6091)ˣ` (`n = 2, k = 2, d = 29, t = (2, 3, 5)`) showing that under the literal
  congruence `barT j * inv j ≡ 1 [MOD d]` alone (even with canonical least positive inverses),
  singleton unqualified coalitions recover the secret.
* `Papers.arxiv_2108_06967.exists_coprime_threshold_inverses`,
  `Papers.arxiv_2108_06967.threshold_unqualified_not_mem`,
  `Papers.arxiv_2108_06967.threshold_recover_iff_authorized`, and
  `Papers.arxiv_2108_06967.threshold_scheme_nonvacuous`: CRT existence of coprime modular
  inverses, complete `(k, n)`-threshold characterization under the repaired share condition, and
  concrete non-degenerate instantiation on `(ZMod 6091)ˣ`.
-/

public section

namespace Papers.arxiv_2108_06967

/-! ### Lemma 1: Ascending Threshold Cover Family (`main.tex:303-315`) -/

/-- The `k`-th set `T(k)` in the ascending threshold cover family over `n` participants
(`main.tex:304-315`): all subsets `V ⊆ Fin n` with `V.card < k`. -/
def thresholdFamily (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun V : Finset (Fin n) ↦ V.card < k)

/-- Participant `j`'s subset `T_j(k) ⊆ T(k)` (`main.tex:304, 324`):
all subsets `V ∈ thresholdFamily n k` not containing `j`. -/
def thresholdPartySet (n k : ℕ) (j : Fin n) : Finset (Finset (Fin n)) :=
  (thresholdFamily n k).filter (fun V ↦ j ∉ V)

/-- Membership characterization of `thresholdFamily n k`: `V ∈ T(k)` iff `V.card < k`. -/
theorem mem_thresholdFamily_iff {n k : ℕ} {V : Finset (Fin n)} :
    V ∈ thresholdFamily n k ↔ V.card < k := by
  simp only [thresholdFamily, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization of `thresholdPartySet n k j`: `V ∈ T_j(k)` iff `V.card < k` and
`j ∉ V`. -/
theorem mem_thresholdPartySet_iff {n k : ℕ} {j : Fin n} {V : Finset (Fin n)} :
    V ∈ thresholdPartySet n k j ↔ V.card < k ∧ j ∉ V := by
  simp only [thresholdPartySet, Finset.mem_filter, mem_thresholdFamily_iff]

/-- Monotonicity of `T(k)` in `k` (`main.tex:315`). -/
theorem thresholdFamily_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    thresholdFamily n k₁ ⊆ thresholdFamily n k₂ := by
  intro V hV
  rw [mem_thresholdFamily_iff] at hV ⊢
  omega

/-- Strict monotonicity `T(k₁) ⊂ T(k₂)` for `k₁ < k₂ ≤ n` (`main.tex:315`). -/
theorem thresholdFamily_strictMono {n k₁ k₂ : ℕ} (h : k₁ < k₂) (hk₂ : k₂ ≤ n) :
    thresholdFamily n k₁ ⊂ thresholdFamily n k₂ := by
  rw [Finset.ssubset_iff_of_subset (thresholdFamily_mono (le_of_lt h))]
  have hle : k₁ ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨V, _, hVcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨V, ?_, ?_⟩
  · rw [mem_thresholdFamily_iff, hVcard]; exact h
  · rw [mem_thresholdFamily_iff, hVcard]; omega

/-- Monotonicity of each party's subset `T_j(k)` in `k` (`main.tex:325`). -/
theorem thresholdPartySet_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (j : Fin n) :
    thresholdPartySet n k₁ j ⊆ thresholdPartySet n k₂ j := by
  intro V hV
  rw [mem_thresholdPartySet_iff] at hV ⊢
  exact ⟨lt_of_lt_of_le hV.1 h, hV.2⟩

/-- Each `T_j(k)` is the restriction of the top-level set `T_j(n)` to `T(k)` (`main.tex:325`). -/
theorem thresholdPartySet_eq_inter {n k : ℕ} (hkn : k ≤ n) (j : Fin n) :
    thresholdPartySet n k j = thresholdPartySet n n j ∩ thresholdFamily n k := by
  ext V
  simp only [Finset.mem_inter, mem_thresholdPartySet_iff, mem_thresholdFamily_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le h1 hkn, h2⟩, h1⟩,
    fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

/-- Exact cardinality of `T(k)`: `|T(k)| = ∑ m ∈ Finset.range k, n.choose m`
(`main.tex:312-315`). -/
theorem thresholdFamily_card (n k : ℕ) :
    (thresholdFamily n k).card = ∑ m ∈ Finset.range k, n.choose m := by
  have hbi : thresholdFamily n k =
      (Finset.range k).biUnion (fun m ↦ (Finset.univ : Finset (Fin n)).powersetCard m) := by
    ext V
    simp only [mem_thresholdFamily_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ ⟨V.card, h, rfl⟩, fun ⟨m, hm, hcard⟩ ↦ hcard ▸ hm⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro V hV₁ hV₂
    rw [Finset.mem_powersetCard] at hV₁ hV₂
    exact hne (hV₁.2.symm.trans hV₂.2)

/-- Top-level cardinality `|T(n)| = 2 ^ n - 1` (`main.tex:315, 321`). -/
theorem thresholdFamily_top_card (n : ℕ) :
    (thresholdFamily n n).card = 2 ^ n - 1 := by
  rw [thresholdFamily_card]
  have hsum := Nat.sum_range_choose n
  rw [Finset.sum_range_succ, Nat.choose_self] at hsum
  omega

/-- Exact threshold cover characterization for `T_j(k)` (`main.tex:304`):
the union of `T_j(k)` over `j ∈ C` equals `T(k)` if and only if `k ≤ C.card`. -/
theorem threshold_union_eq_iff (n k : ℕ) (C : Finset (Fin n)) :
    C.biUnion (thresholdPartySet n k) = thresholdFamily n k ↔ k ≤ C.card := by
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have hCmem : C ∈ thresholdFamily n k := mem_thresholdFamily_iff.mpr hlt
    rw [← heq, Finset.mem_biUnion] at hCmem
    obtain ⟨j, hjC, hjT⟩ := hCmem
    exact (mem_thresholdPartySet_iff.mp hjT).2 hjC
  · intro hge
    ext V
    simp only [Finset.mem_biUnion, mem_thresholdPartySet_iff, mem_thresholdFamily_iff]
    constructor
    · rintro ⟨_, _, hVk, _⟩
      exact hVk
    · intro hVk
      have hnot_sub : ¬ C ⊆ V := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨j, hjC, hjV⟩ := Finset.not_subset.mp hnot_sub
      exact ⟨j, hjC, hVk, hjV⟩

/-- Any coalition of strictly fewer than `k` participants has union strictly smaller than `T(k)`
(`main.tex:304`). -/
theorem threshold_union_ssubset_of_card_lt {n k : ℕ} {C : Finset (Fin n)} (hlt : C.card < k) :
    C.biUnion (thresholdPartySet n k) ⊂ thresholdFamily n k := by
  have hsub : C.biUnion (thresholdPartySet n k) ⊆ thresholdFamily n k := by
    intro V hV
    rw [Finset.mem_biUnion] at hV
    obtain ⟨j, _, hjV⟩ := hV
    exact mem_thresholdFamily_iff.mpr (mem_thresholdPartySet_iff.mp hjV).1
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨C, mem_thresholdFamily_iff.mpr hlt, ?_⟩
  rw [Finset.mem_biUnion]
  rintro ⟨j, hjC, hjT⟩
  exact (mem_thresholdPartySet_iff.mp hjT).2 hjC

/-- Top-level cover characterization (`main.tex:324-334`):
the union of the reusable top-level sets `T_j(n)` over `j ∈ C` contains `T(k)` if and only if
`k ≤ C.card` (for `k ≤ n`). -/
theorem threshold_top_union_cover_iff {n k : ℕ} (hkn : k ≤ n) (C : Finset (Fin n)) :
    thresholdFamily n k ⊆ C.biUnion (thresholdPartySet n n) ↔ k ≤ C.card := by
  constructor
  · intro hsub
    by_contra hlt
    push Not at hlt
    have hCmem : C ∈ C.biUnion (thresholdPartySet n n) := hsub (mem_thresholdFamily_iff.mpr hlt)
    rw [Finset.mem_biUnion] at hCmem
    obtain ⟨j, hjC, hjT⟩ := hCmem
    exact (mem_thresholdPartySet_iff.mp hjT).2 hjC
  · intro hge V hV
    have hmem : V ∈ C.biUnion (thresholdPartySet n k) := by
      rw [(threshold_union_eq_iff n k C).mpr hge]
      exact hV
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨j, hjC, hjT⟩ := hmem
    exact ⟨j, hjC, thresholdPartySet_mono hkn j hjT⟩

/-- Lemma 1 (`main.tex:303-305`): for any `n : ℕ` and `1 ≤ k ≤ n`, there exists a finite set `T`
represented as the union of `n` subsets `Tj 0, ..., Tj (n - 1)` such that the union of any `≥ k`
subsets equals `T`, while the union of any `< k` subsets is strictly smaller than `T`. -/
theorem lemma1_threshold_cover (n k : ℕ) (hkn : k ≤ n) :
    ∃ (T : Finset (Finset (Fin n))) (Tj : Fin n → Finset (Finset (Fin n))),
      T.card = ∑ m ∈ Finset.range k, n.choose m ∧
      (∀ j, Tj j ⊆ T) ∧
      Finset.univ.biUnion Tj = T ∧
      (∀ C : Finset (Fin n), k ≤ C.card → C.biUnion Tj = T) ∧
      (∀ C : Finset (Fin n), C.card < k → C.biUnion Tj ⊂ T) := by
  refine ⟨thresholdFamily n k, thresholdPartySet n k, thresholdFamily_card n k, ?_, ?_, ?_, ?_⟩
  · intro j V hV
    exact mem_thresholdFamily_iff.mpr (mem_thresholdPartySet_iff.mp hV).1
  · exact (threshold_union_eq_iff n k Finset.univ).mpr
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hkn)
  · intro C hC
    exact (threshold_union_eq_iff n k C).mpr hC
  · intro C hC
    exact threshold_union_ssubset_of_card_lt hC

/-- Structural bridge to `Cslib.Crypto.Protocols.SecretSharing.AccessStructure`:
pulling back `AccessStructure.ofSets {thresholdFamily n k}` along the reusable assignment
`j ↦ thresholdPartySet n n j` yields `AccessStructure.threshold (Fin n) k`. -/
theorem threshold_accessStructure_pullback (n k : ℕ) (hkn : k ≤ n) :
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.pullback
      (thresholdPartySet n n)
      (Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets {thresholdFamily n k}) =
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold (Fin n) k := by
  ext C
  simp only [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.pullback_authorized_iff,
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets_authorized_iff,
    Set.mem_singleton_iff, exists_eq_left,
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_authorized_iff]
  exact threshold_top_union_cover_iff hkn C

/-! ### Dynamic `(k, n)`-Threshold Secret Sharing Protocol (`main.tex:317-335`) -/

/-- Participant `j`'s base product `t̄_j = ∏ V ∈ T_j(n), t V` (`main.tex:325`). -/
def thresholdBarT {n : ℕ} (t : Finset (Fin n) → ℕ) (j : Fin n) : ℕ :=
  ∏ V ∈ thresholdPartySet n n j, t V

/-- Participant `j`'s reusable share `t̃_j = t̄_j * inv j` (`main.tex:325-326`), distributed once
and reused for every threshold `k ∈ {1, ..., n}`. -/
def thresholdShare {n : ℕ} (t : Finset (Fin n) → ℕ) (inv : Fin n → ℕ) (j : Fin n) : ℕ :=
  thresholdBarT t j * inv j

/-- Session ciphertext for threshold `k` (`main.tex:330`):
`c = (∏ V ∈ T(k), g V) * m`. -/
def thresholdCiphertext {G : Type*} [CommMonoid G] (n k : ℕ)
    (g : Finset (Fin n) → G) (m : G) : G :=
  (∏ V ∈ thresholdFamily n k, g V) * m

/-- Coalition evaluation in the threshold scheme (`main.tex:334`):
`c ^ (∏ j ∈ C, share j)`. -/
def thresholdEval {n : ℕ} {G : Type*} [Monoid G]
    (share : Fin n → ℕ) (C : Finset (Fin n)) (c : G) : G :=
  c ^ (∏ j ∈ C, share j)

/-- For any qualified coalition `C` (`k ≤ C.card ≤ n`), every `t V` (`V ∈ T(k)`) divides the
product of `C`'s shares (`main.tex:334`). -/
theorem threshold_dvd_of_card_ge {n k : ℕ} {t : Finset (Fin n) → ℕ} {inv : Fin n → ℕ}
    {C : Finset (Fin n)} {V : Finset (Fin n)}
    (hkn : k ≤ n) (hC : k ≤ C.card) (hV : V ∈ thresholdFamily n k) :
    t V ∣ ∏ j ∈ C, thresholdShare t inv j := by
  have hcov : V ∈ C.biUnion (thresholdPartySet n n) :=
    (threshold_top_union_cover_iff hkn C).mpr hC hV
  rw [Finset.mem_biUnion] at hcov
  obtain ⟨j, hjC, hjV⟩ := hcov
  have hd1 : t V ∣ thresholdBarT t j := Finset.dvd_prod_of_mem t hjV
  have hd2 : thresholdBarT t j ∣ thresholdShare t inv j := dvd_mul_right _ _
  have hd3 : thresholdShare t inv j ∣ ∏ l ∈ C, thresholdShare t inv l :=
    Finset.dvd_prod_of_mem (thresholdShare t inv) hjC
  exact dvd_trans (dvd_trans hd1 hd2) hd3

/-- Qualified recovery in the dynamic `(k, n)`-threshold scheme (`main.tex:334`):
for any threshold `k ≤ n` and any coalition `C` of size `k ≤ C.card`, sequentially raising the
session ciphertext `c` to the pre-distributed shares `thresholdShare t inv j` (`j ∈ C`) recovers
the secret `m`. -/
theorem threshold_recover {n k d : ℕ} {G : Type*} [CommMonoid G]
    {t : Finset (Fin n) → ℕ} {inv : Fin n → ℕ} {g : Finset (Fin n) → G} {m : G}
    {C : Finset (Fin n)}
    (hkn : k ≤ n) (hC : k ≤ C.card)
    (hg : ∀ V ∈ thresholdFamily n k, g V ^ t V = 1)
    (hmod : ∀ j ∈ C, thresholdShare t inv j ≡ 1 [MOD d])
    (hm : m ^ d = 1) :
    thresholdEval (thresholdShare t inv) C (thresholdCiphertext n k g m) = m := by
  unfold thresholdEval thresholdCiphertext
  rw [mul_pow]
  have hg1 : (∏ V ∈ thresholdFamily n k, g V) ^ (∏ j ∈ C, thresholdShare t inv j) = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one (fun V hV ↦ ?_)
    rcases threshold_dvd_of_card_ge (inv := inv) hkn hC hV with ⟨q, hq⟩
    rw [hq, pow_mul, hg V hV, one_pow]
  have hprod_mod : (∏ j ∈ C, thresholdShare t inv j) ≡ 1 [MOD d] :=
    Finset.prod_induction (p := fun x ↦ x ≡ 1 [MOD d]) (f := thresholdShare t inv) (s := C)
      (fun _ _ ha hb ↦ by simpa only [mul_one] using ha.mul hb)
      rfl hmod
  rw [hg1, one_mul, pow_eq_self_of_modEq_one hm hprod_mod]

/-- Counterexample to the unqualified-coalition security claim under the literal share definition
`barT j * inv j ≡ 1 [MOD d]` alone (`main.tex:325-326, 334`):
for `n = 2`, `k = 2`, `p = 6091` (`p - 1 = 29 * 30 * 7`), `d = 29`, pairwise coprime orders
`t ∅ = 2`, `t {0} = 3`, `t {1} = 5` (all coprime to `29`), and canonical least positive modular
inverses `inv 0 = 3` (`10 * 3 ≡ 1 [MOD 29]`) and `inv 1 = 5` (`6 * 5 ≡ 1 [MOD 29]`), EVERY
singleton coalition `{0}` or `{1}` (size `1 < 2`) has share `30 = 2 * 3 * 5` divisible by all
`t V` and recovers `m` for nontrivial hidden multipliers `g V ≠ 1` and nontrivial secret `m ≠ 1`. -/
theorem threshold_literal_unqualified_counterexample :
    ∃ (t : Finset (Fin 2) → ℕ) (inv : Fin 2 → ℕ)
      (g : Finset (Fin 2) → (ZMod 6091)ˣ) (m : (ZMod 6091)ˣ),
      (∀ V ∈ thresholdFamily 2 2, 1 < t V ∧ Nat.Coprime (t V) 29) ∧
      (∀ V₁ ∈ thresholdFamily 2 2, ∀ V₂ ∈ thresholdFamily 2 2,
        V₁ ≠ V₂ → Nat.Coprime (t V₁) (t V₂)) ∧
      (∀ j : Fin 2, 1 ≤ inv j ∧ inv j < 29 ∧ thresholdShare t inv j ≡ 1 [MOD 29]) ∧
      (∀ V ∈ thresholdFamily 2 2, orderOf (g V) = t V ∧ g V ≠ 1) ∧
      orderOf m = 29 ∧ m ≠ 1 ∧
      ({(0 : Fin 2)} : Finset (Fin 2)).card < 2 ∧
      thresholdEval (thresholdShare t inv) {0} (thresholdCiphertext 2 2 g m) = m ∧
      thresholdEval (thresholdShare t inv) {1} (thresholdCiphertext 2 2 g m) = m := by
  let t : Finset (Fin 2) → ℕ := fun V ↦
    if V = ∅ then 2 else if V = {0} then 3 else 5
  let inv : Fin 2 → ℕ := fun j ↦ if j = 0 then 3 else 5
  have hp : Nat.Prime 6091 := by norm_num
  have hfac : 6091 - 1 =
      29 * (∏ V : Finset (Fin 2), if V ∈ thresholdFamily 2 2 then t V else 1) * 7 := by
    decide
  have hgt_all : ∀ V ∈ thresholdFamily 2 2, 1 < t V := by decide
  have hdvd_all : ∀ V ∈ thresholdFamily 2 2, t V ∣ 30 := by decide
  obtain ⟨_, f, u, _, _, _, hord_f, _, hord_u⟩ :=
    exists_cyclic_subgroups_zmod_units hp hfac
  refine ⟨t, inv, u, f, ?_, ?_, ?_, ?_, hord_f, ?_, by decide, ?_, ?_⟩
  · intro V hV
    revert V hV
    decide
  · intro V₁ hV₁ V₂ hV₂ hne
    revert V₁ hV₁ V₂ hV₂ hne
    decide
  · intro j
    fin_cases j <;> decide
  · intro V hV
    have hordV : orderOf (u V) = t V := by
      have h := (hord_u V).1
      simpa only [hV, ↓reduceIte] using h
    refine ⟨hordV, ?_⟩
    intro hu1
    have hgt : 1 < t V := hgt_all V hV
    rw [hu1, orderOf_one] at hordV
    omega
  · intro hf1
    rw [hf1, orderOf_one] at hord_f
    omega
  · have hshare0 : thresholdShare t inv 0 = 30 := by decide
    have hm29 : f ^ 29 = 1 := hord_f ▸ pow_orderOf_eq_one f
    unfold thresholdEval thresholdCiphertext
    rw [Finset.prod_singleton, hshare0, mul_pow, ← Finset.prod_pow]
    have hg1 : ∏ V ∈ thresholdFamily 2 2, u V ^ 30 = 1 := by
      refine Finset.prod_eq_one (fun V hV ↦ ?_)
      have hordV : orderOf (u V) = t V := by
        have h := (hord_u V).1
        simpa only [hV, ↓reduceIte] using h
      exact orderOf_dvd_iff_pow_eq_one.mp (hordV ▸ hdvd_all V hV)
    rw [hg1, one_mul, pow_eq_self_of_modEq_one hm29 (by decide : 30 ≡ 1 [MOD 29])]
  · have hshare1 : thresholdShare t inv 1 = 30 := by decide
    have hm29 : f ^ 29 = 1 := hord_f ▸ pow_orderOf_eq_one f
    unfold thresholdEval thresholdCiphertext
    rw [Finset.prod_singleton, hshare1, mul_pow, ← Finset.prod_pow]
    have hg1 : ∏ V ∈ thresholdFamily 2 2, u V ^ 30 = 1 := by
      refine Finset.prod_eq_one (fun V hV ↦ ?_)
      have hordV : orderOf (u V) = t V := by
        have h := (hord_u V).1
        simpa only [hV, ↓reduceIte] using h
      exact orderOf_dvd_iff_pow_eq_one.mp (hordV ▸ hdvd_all V hV)
    rw [hg1, one_mul, pow_eq_self_of_modEq_one hm29 (by decide : 30 ≡ 1 [MOD 29])]

/-- CRT existence of coprime threshold modular inverses (sharp repair of `main.tex:325-326`):
whenever every `t V` (`V ∈ T(n)`) is coprime to `d`, there exist lifts `inv j` satisfying both
`thresholdShare t inv j ≡ 1 [MOD d]` and `Nat.Coprime (inv j) (t V)` for all `V ∈ T(n)`. -/
theorem exists_coprime_threshold_inverses {n d : ℕ} {t : Finset (Fin n) → ℕ}
    (ht_d : ∀ V ∈ thresholdFamily n n, Nat.Coprime (t V) d) :
    ∃ inv : Fin n → ℕ,
      (∀ j : Fin n, thresholdShare t inv j ≡ 1 [MOD d]) ∧
      (∀ j : Fin n, ∀ V ∈ thresholdFamily n n, Nat.Coprime (inv j) (t V)) := by
  let T_tot : ℕ := ∏ V ∈ thresholdFamily n n, t V
  have hdT : Nat.Coprime d T_tot :=
    Nat.Coprime.prod_right (fun V hV ↦ (ht_d V hV).symm)
  have hbar_d : ∀ j : Fin n, Nat.Coprime (thresholdBarT t j) d := fun j ↦
    Nat.Coprime.prod_left (fun V hV ↦ ht_d V (mem_thresholdFamily_iff.mpr
      (mem_thresholdPartySet_iff.mp hV).1))
  have hex : ∀ j : Fin n, ∃ w : ℕ,
      thresholdBarT t j * w ≡ 1 [MOD d] ∧
      ∀ V ∈ thresholdFamily n n, Nat.Coprime w (t V) := fun j ↦ by
    obtain ⟨u, hu⟩ := exists_decrypt_exp (hbar_d j).symm
    set crt := Nat.chineseRemainder hdT u 1
    refine ⟨crt.1, (Nat.ModEq.mul_left _ crt.2.1).trans hu, fun V hV ↦ ?_⟩
    have hcop_T : Nat.Coprime crt.1 T_tot := by
      rw [Nat.Coprime, ← Nat.dvd_one]
      have hd1 : Nat.gcd crt.1 T_tot ∣ crt.1 := Nat.gcd_dvd_left crt.1 T_tot
      have hd2 : Nat.gcd crt.1 T_tot ∣ T_tot := Nat.gcd_dvd_right crt.1 T_tot
      exact Nat.modEq_zero_iff_dvd.mp
        ((crt.2.2.of_dvd hd2).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd1))
    exact hcop_T.coprime_dvd_right (Finset.dvd_prod_of_mem t hV)
  choose inv hmod hcop using hex
  exact ⟨inv, hmod, hcop⟩

/-- Unqualified coalition coprimality under repaired coprime inverses (`main.tex:334`):
if `C.card < k ≤ n`, then `t C` is coprime to `∏ j ∈ C, thresholdShare t inv j` (and hence does not
divide it whenever `1 < t C`). -/
theorem threshold_unqualified_coprime {n k : ℕ} {t : Finset (Fin n) → ℕ} {inv : Fin n → ℕ}
    {C : Finset (Fin n)}
    (hkn : k ≤ n) (hClt : C.card < k)
    (ht_cop : ∀ V₁ ∈ thresholdFamily n n, ∀ V₂ ∈ thresholdFamily n n,
      V₁ ≠ V₂ → Nat.Coprime (t V₁) (t V₂))
    (hinv_cop : ∀ j ∈ C, Nat.Coprime (inv j) (t C)) :
    Nat.Coprime (t C) (∏ j ∈ C, thresholdShare t inv j) := by
  have hCn : C ∈ thresholdFamily n n := mem_thresholdFamily_iff.mpr (lt_of_lt_of_le hClt hkn)
  refine Nat.Coprime.prod_right (fun j hjC ↦ ?_)
  unfold thresholdShare thresholdBarT
  refine Nat.Coprime.mul_right ?_ (hinv_cop j hjC).symm
  refine Nat.Coprime.prod_right (fun V hV ↦ ?_)
  have hVn : V ∈ thresholdFamily n n :=
    mem_thresholdFamily_iff.mpr (mem_thresholdPartySet_iff.mp hV).1
  have hne : C ≠ V := fun h ↦ (mem_thresholdPartySet_iff.mp hV).2 (h ▸ hjC)
  exact ht_cop C hCn V hVn hne

/-- Unqualified coalition failure under repaired coprime inverses (`main.tex:334`):
if `C.card < k ≤ n` and the hidden multiplier `g C ≠ 1`, then `C`'s output does not lie in the
secret subgroup `F` (and in particular differs from `m`). -/
theorem threshold_unqualified_not_mem {n k d : ℕ} {G : Type*} [CommGroup G]
    {F : Subgroup G} {t : Finset (Fin n) → ℕ} {inv : Fin n → ℕ}
    {g : Finset (Fin n) → G} {m : G} {C : Finset (Fin n)}
    (hkn : k ≤ n) (hClt : C.card < k)
    (ht_cop : ∀ V₁ ∈ thresholdFamily n n, ∀ V₂ ∈ thresholdFamily n n,
      V₁ ≠ V₂ → Nat.Coprime (t V₁) (t V₂))
    (ht_d : ∀ V ∈ thresholdFamily n n, Nat.Coprime (t V) d)
    (hinv_cop : ∀ j ∈ C, Nat.Coprime (inv j) (t C))
    (hg : ∀ V ∈ thresholdFamily n k, g V ^ t V = 1)
    (hgC : g C ≠ 1) (hF : ∀ x ∈ F, x ^ d = 1) (hm : m ∈ F) :
    thresholdEval (thresholdShare t inv) C (thresholdCiphertext n k g m) ∉ F := by
  have hCk : C ∈ thresholdFamily n k := mem_thresholdFamily_iff.mpr hClt
  have hCn : C ∈ thresholdFamily n n := mem_thresholdFamily_iff.mpr (lt_of_lt_of_le hClt hkn)
  unfold thresholdEval thresholdCiphertext
  have hsplit : (∏ V ∈ thresholdFamily n k, g V) * m =
      g C * ((∏ V ∈ (thresholdFamily n k).erase C, g V) * m) := by
    rw [← Finset.mul_prod_erase (thresholdFamily n k) g hCk, mul_assoc]
  rw [hsplit]
  set b := d * ∏ V ∈ (thresholdFamily n k).erase C, t V
  refine not_mem_of_coprime_exponent_factor (a := t C) (b := b) hgC (hg C hCk) ?_ ?_ ?_ ?_
  · rw [mul_pow]
    have h1 : (∏ V ∈ (thresholdFamily n k).erase C, g V) ^ b = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one (fun V hV ↦ ?_)
      have hVk : V ∈ thresholdFamily n k := Finset.mem_of_mem_erase hV
      rcases dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t hV) d with ⟨q, hq⟩
      change g V ^ (d * ∏ i ∈ (thresholdFamily n k).erase C, t i) = 1
      rw [hq, pow_mul, hg V hVk, one_pow]
    have h2 : m ^ b = 1 := by simp only [b, pow_mul, hF m hm, one_pow]
    rw [h1, h2, mul_one]
  · intro x hx
    simp only [b, pow_mul, hF x hx, one_pow]
  · refine (ht_d C hCn).mul_right ?_
    refine Nat.Coprime.prod_right (fun V hV ↦ ?_)
    have hVn : V ∈ thresholdFamily n n := thresholdFamily_mono hkn (Finset.mem_of_mem_erase hV)
    exact ht_cop C hCn V hVn (Finset.ne_of_mem_erase hV).symm
  · exact threshold_unqualified_coprime hkn hClt ht_cop hinv_cop

/-- Complete dynamic `(k, n)`-threshold characterization (`main.tex:330-335`), bridged to
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold`:
with a single reusable share assignment `thresholdShare t inv` satisfying the repaired coprime
inverse condition, for EVERY threshold `k ≤ n`, every coalition `C`, nontrivial multipliers
`g V ≠ 1`, and every secret `m ∈ F`, coalition `C` recovers `m` if and only if `C` is authorized
in `AccessStructure.threshold (Fin n) k` (i.e. `k ≤ C.card`). -/
theorem threshold_recover_iff_authorized {n k d : ℕ} {G : Type*} [CommGroup G]
    {F : Subgroup G} {t : Finset (Fin n) → ℕ} {inv : Fin n → ℕ}
    {g : Finset (Fin n) → G} {m : G} {C : Finset (Fin n)}
    (hkn : k ≤ n)
    (ht_cop : ∀ V₁ ∈ thresholdFamily n n, ∀ V₂ ∈ thresholdFamily n n,
      V₁ ≠ V₂ → Nat.Coprime (t V₁) (t V₂))
    (ht_d : ∀ V ∈ thresholdFamily n n, Nat.Coprime (t V) d)
    (hmod : ∀ j : Fin n, thresholdShare t inv j ≡ 1 [MOD d])
    (hinv_cop : ∀ j : Fin n, ∀ V ∈ thresholdFamily n n,
      V ∉ thresholdPartySet n n j → Nat.Coprime (inv j) (t V))
    (hg : ∀ V ∈ thresholdFamily n k, g V ^ t V = 1)
    (hg_ne : ∀ V ∈ thresholdFamily n k, g V ≠ 1)
    (hF : ∀ x ∈ F, x ^ d = 1) (hm : m ∈ F) :
    thresholdEval (thresholdShare t inv) C (thresholdCiphertext n k g m) = m ↔
      (Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold (Fin n) k).authorized C := by
  rw [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_authorized_iff]
  constructor
  · intro hrec
    by_contra hlt
    push Not at hlt
    have hCk : C ∈ thresholdFamily n k := mem_thresholdFamily_iff.mpr hlt
    have hCn : C ∈ thresholdFamily n n := thresholdFamily_mono hkn hCk
    have hnotmem : thresholdEval (thresholdShare t inv) C (thresholdCiphertext n k g m) ∉ F :=
      threshold_unqualified_not_mem hkn hlt ht_cop ht_d
        (fun j hjC ↦ hinv_cop j C hCn (fun hmem ↦ (mem_thresholdPartySet_iff.mp hmem).2 hjC))
        hg (hg_ne C hCk) hF hm
    rw [hrec] at hnotmem
    exact hnotmem hm
  · intro hC
    exact threshold_recover hkn hC hg (fun j _ ↦ hmod j) (hF m hm)

/-- Joint non-vacuity witness for the repaired dynamic `(k, n)`-threshold scheme on `(ZMod 6091)ˣ`
(`n = 2`, `d = 29`, `t ∅ = 2`, `t {0} = 3`, `t {1} = 5`, repaired inverses `inv 0 = 32`,
`inv 1 = 34`): the SAME reusable shares simultaneously satisfy `threshold_recover_iff_authorized`
for both `k = 1` and `k = 2` on nontrivial multipliers and a nontrivial secret of order `29`. -/
theorem threshold_scheme_nonvacuous :
    ∃ (F : Subgroup (ZMod 6091)ˣ) (t : Finset (Fin 2) → ℕ) (inv : Fin 2 → ℕ)
      (g : Finset (Fin 2) → (ZMod 6091)ˣ) (m : (ZMod 6091)ˣ),
      m ∈ F ∧ m ≠ 1 ∧
      (∀ V ∈ thresholdFamily 2 2, g V ≠ 1) ∧
      (∀ C : Finset (Fin 2),
        thresholdEval (thresholdShare t inv) C (thresholdCiphertext 2 1 g m) = m ↔ 1 ≤ C.card) ∧
      (∀ C : Finset (Fin 2),
        thresholdEval (thresholdShare t inv) C (thresholdCiphertext 2 2 g m) = m ↔ 2 ≤ C.card) := by
  let t : Finset (Fin 2) → ℕ := fun V ↦
    if V = ∅ then 2 else if V = {0} then 3 else 5
  let inv : Fin 2 → ℕ := fun j ↦ if j = 0 then 32 else 34
  have hp : Nat.Prime 6091 := by norm_num
  have hfac : 6091 - 1 =
      29 * (∏ V : Finset (Fin 2), if V ∈ thresholdFamily 2 2 then t V else 1) * 7 := by
    decide
  obtain ⟨_, f, u, _, _, _, hord_f, _, hord_u⟩ :=
    exists_cyclic_subgroups_zmod_units hp hfac
  let F : Subgroup (ZMod 6091)ˣ := Subgroup.zpowers f
  have hF : ∀ x ∈ F, x ^ 29 = 1 := by
    rintro x ⟨k, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hord_f, pow_orderOf_eq_one, one_zpow]
  have ht_cop : ∀ V₁ ∈ thresholdFamily 2 2, ∀ V₂ ∈ thresholdFamily 2 2,
      V₁ ≠ V₂ → Nat.Coprime (t V₁) (t V₂) := by decide
  have ht_d : ∀ V ∈ thresholdFamily 2 2, Nat.Coprime (t V) 29 := by decide
  have hmod : ∀ j : Fin 2, thresholdShare t inv j ≡ 1 [MOD 29] := by
    intro j; fin_cases j <;> decide
  have hinv_cop : ∀ j : Fin 2, ∀ V ∈ thresholdFamily 2 2,
      V ∉ thresholdPartySet 2 2 j → Nat.Coprime (inv j) (t V) := by decide
  have hu_pow : ∀ V ∈ thresholdFamily 2 2, u V ^ t V = 1 := by
    intro V hV
    have hordV : orderOf (u V) = t V := by
      have h := (hord_u V).1
      simpa only [hV, ↓reduceIte] using h
    exact hordV ▸ pow_orderOf_eq_one (u V)
  have hgt_all : ∀ V ∈ thresholdFamily 2 2, 1 < t V := by decide
  have hu_ne : ∀ V ∈ thresholdFamily 2 2, u V ≠ 1 := by
    intro V hV hu1
    have hordV : orderOf (u V) = t V := by
      have h := (hord_u V).1
      simpa only [hV, ↓reduceIte] using h
    have hgt : 1 < t V := hgt_all V hV
    rw [hu1, orderOf_one] at hordV
    omega
  refine ⟨F, t, inv, u, f, Subgroup.mem_zpowers f, ?_, hu_ne, ?_, ?_⟩
  · intro hf1; rw [hf1, orderOf_one] at hord_f; omega
  · intro C
    have h1 := threshold_recover_iff_authorized (k := 1) (C := C) (by decide) ht_cop ht_d hmod
      hinv_cop (fun V hV ↦ hu_pow V (thresholdFamily_mono (by decide) hV))
      (fun V hV ↦ hu_ne V (thresholdFamily_mono (by decide) hV)) hF (Subgroup.mem_zpowers f)
    simpa only [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_authorized_iff]
      using h1
  · intro C
    have h2 := threshold_recover_iff_authorized (k := 2) (C := C) le_rfl ht_cop ht_d hmod
      hinv_cop hu_pow hu_ne hF (Subgroup.mem_zpowers f)
    simpa only [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_authorized_iff]
      using h2

end Papers.arxiv_2108_06967
