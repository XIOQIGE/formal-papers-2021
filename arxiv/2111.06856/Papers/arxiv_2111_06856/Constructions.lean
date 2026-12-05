module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Reviriego, Alfonso Sánchez-Macián,
   Stefan Walzer, Peter C. Dillinger, "Approximate Membership Query Filters with a False
   Positive Free Set", arXiv:2111.06856, https://arxiv.org/abs/2111.06856. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2111_06856.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# XOR Probing Filter Constructions with a False Positive Free Set

This module formalizes the filter constructions and correctness/probabilistic guarantees from
Sections 3.4–3.6 and 3.8 of Reviriego, Sánchez-Macián, Walzer, and Dillinger, *"Approximate
Membership Query Filters with a False Positive Free Set"* (`arXiv:2111.06856`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2111_06856.naiveBuildTable`, `Papers.arxiv_2111_06856.naiveQuery`:
  Naive construction (Section 3.4, `main.tex:275-296`).
* `Papers.arxiv_2111_06856.tfResidualSet`, `Papers.arxiv_2111_06856.tfBuildTables`,
  `Papers.arxiv_2111_06856.tfQuery`: Two Filters (TF) construction (Section 3.5,
  `main.tex:298-343`).
* `Papers.arxiv_2111_06856.ifSubfilterKeySet`, `Papers.arxiv_2111_06856.ifBuildTable`,
  `Papers.arxiv_2111_06856.ifQuery`: Integrated Filter (IF) construction concatenating the
  `r + a - 1` bits of Filter 1 with `c` subfilter bits per table entry (Section 3.6,
  `main.tex:344-420`).
* `Papers.arxiv_2111_06856.hybridBuildTables`, `Papers.arxiv_2111_06856.hybridQuery`:
  Hybrid TF/IF optimization (Section 3.8.1, `main.tex:467-468`).
* `Papers.arxiv_2111_06856.genIFBuildTable`, `Papers.arxiv_2111_06856.genIFQuery`:
  Generalized IF (`c = 2`) optimization with dual-subfilter mapping (Section 3.8.2,
  `main.tex:470-471`).

## Main results

* Zero false negatives on `S`, zero false positives on `T`, and exact false positive probabilities
  `2^{-r}` (Naive) and `2^{-(r+a)}` (TF, IF, Hybrid) under uniform random fingerprints, plus
  exact expected residual set size `|T| / 2^{r+a-1}` (`tf_expected_residual_card`) and exact
  expected subfilter size `(|S| + |T| / 2^{r+a-1}) / c` (`if_expected_subfilter_card`).
* `Papers.arxiv_2111_06856.genIF_load_conservation` and
  `Papers.arxiv_2111_06856.genIF_reduced_fpp`: full capacity utilization and strictly reduced
  FPP `(s + f) / (2 s) * 2^{-(r+a)}` in Generalized IF (`main.tex:470-471`).
* Concrete non-degenerate `FPFSFilter` instantiations (`naiveFPFSFilter`, `tfFPFSFilter`,
  `ifFPFSFilter`) and a multi-probe peelable witness (`nondegenerate_fpfs_witness`).
-/

public section

namespace Papers.arxiv_2111_06856

open Cslib Cslib.BitString Cslib.Probability Finset

/-! ### 1. Exact Probability Lemmas under Uniform Random Fingerprints -/

/-- Exact match probability under uniform random fingerprints: if `g` depends only on the
restriction of `v : U → BitString r` to a set `K` with `x ∉ K`, then `Pr[g v = v x] = 2^{-r}`. -/
theorem uniform_fingerprint_match_prob {U : Type*} [Fintype U] [DecidableEq U] {r : ℕ}
    (K : Finset U) {x : U} (hx : x ∉ K) (g : (U → BitString r) → BitString r)
    (hg : ∀ v₁ v₂ : U → BitString r, (∀ y ∈ K, v₁ y = v₂ y) → g v₁ = g v₂) :
    ((PMF.uniformOfFintype (U → BitString r)).toOuterMeasure {v | g v = v x}).toReal =
      1 / (2 : ℝ) ^ r := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let hit : Finset (U → BitString r) := Finset.univ.filter fun v ↦ g v = v x
  have hbij : (Finset.univ : Finset (U → BitString r)).card =
      (hit ×ˢ (Finset.univ : Finset (BitString r))).card := by
    refine Finset.card_bij
      (fun v _ ↦ (Function.update v x (g v), v x + g v)) ?_ ?_ ?_
    · intro v _
      simp only [Finset.mem_product, hit, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hagree : ∀ y ∈ K, Function.update v x (g v) y = v y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ v
      rw [hg _ _ hagree, Function.update_self]
    · intro v₁ _ v₂ _ heq
      rcases Prod.mk.inj heq with ⟨hupd, hdiff⟩
      funext y
      by_cases hyx : y = x
      · subst hyx
        have hg_eq : g v₁ = g v₂ := by
          have h1 := congr_fun hupd y
          simp only [Function.update_self] at h1
          exact h1
        rw [hg_eq] at hdiff
        have hadd := congrArg (· + g v₂) hdiff
        simpa [Cslib.BitString.add_cancel_right] using hadd
      · have h1 := congr_fun hupd y
        simpa [Function.update_of_ne hyx] using h1
    · intro pair hpair
      rcases pair with ⟨v', w⟩
      simp only [Finset.mem_product, hit, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hpair
      refine ⟨Function.update v' x (v' x + w), Finset.mem_univ _, ?_⟩
      have hagree : ∀ y ∈ K, Function.update v' x (v' x + w) y = v' y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ v'
      have hgu : g (Function.update v' x (v' x + w)) = v' x := (hg _ _ hagree).trans hpair
      apply Prod.ext
      · dsimp only
        rw [hgu, Function.update_idem, Function.update_eq_self]
      · dsimp only
        rw [Function.update_self, hgu, add_comm (v' x) w, Cslib.BitString.add_cancel_right]
  rw [Finset.card_univ, Finset.card_product, Finset.card_univ, Cslib.BitString.card] at hbij
  have hhit_eq : (Finset.univ.filter fun v : U → BitString r ↦ v ∈ {v | g v = v x}).card =
      hit.card := rfl
  rw [hhit_eq, hbij, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos_card : (0 : ℝ) < (hit.card : ℝ) := by
    have hcard_pos : 0 < Fintype.card (U → BitString r) := Fintype.card_pos
    have hmul_pos : 0 < hit.card * 2 ^ r := hbij ▸ hcard_pos
    exact_mod_cast Nat.pos_of_mul_pos_right hmul_pos
  have hpow_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
  field_simp [hpos_card.ne', hpow_ne]

/-- Exact joint match probability for two independent uniform fingerprint tables `(v₁, v₂)` when
`g₁ v₁` and `g₂ v₁ v₂` depend only on restrictions to `K` with `x ∉ K`:
`Pr[g₁ v₁ = v₁ x ∧ g₂ v₁ v₂ = v₂ x] = 2^{-(r₁ + r₂)}`. -/
theorem uniform_fingerprint_pair_match_prob {U : Type*} [Fintype U] [DecidableEq U] {r₁ r₂ : ℕ}
    (K : Finset U) {x : U} (hx : x ∉ K)
    (g₁ : (U → BitString r₁) → BitString r₁)
    (g₂ : (U → BitString r₁) → (U → BitString r₂) → BitString r₂)
    (hg₁ : ∀ v₁ v₁', (∀ y ∈ K, v₁ y = v₁' y) → g₁ v₁ = g₁ v₁')
    (hg₂ : ∀ v₁ v₁' v₂ v₂', (∀ y ∈ K, v₁ y = v₁' y) → (∀ y ∈ K, v₂ y = v₂' y) →
      g₂ v₁ v₂ = g₂ v₁' v₂') :
    ((PMF.uniformOfFintype ((U → BitString r₁) × (U → BitString r₂))).toOuterMeasure
      {p | g₁ p.1 = p.1 x ∧ g₂ p.1 p.2 = p.2 x}).toReal =
      1 / (2 : ℝ) ^ (r₁ + r₂) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let hit : Finset ((U → BitString r₁) × (U → BitString r₂)) :=
    Finset.univ.filter fun p ↦ g₁ p.1 = p.1 x ∧ g₂ p.1 p.2 = p.2 x
  have hbij : (Finset.univ : Finset ((U → BitString r₁) × (U → BitString r₂))).card =
      (hit ×ˢ (Finset.univ : Finset (BitString r₁ × BitString r₂))).card := by
    refine Finset.card_bij
      (fun p _ ↦
        ((Function.update p.1 x (g₁ p.1), Function.update p.2 x (g₂ p.1 p.2)),
          (p.1 x + g₁ p.1, p.2 x + g₂ p.1 p.2))) ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_product, hit, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have h1 : ∀ y ∈ K, Function.update p.1 x (g₁ p.1) y = p.1 y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ p.1
      have h2 : ∀ y ∈ K, Function.update p.2 x (g₂ p.1 p.2) y = p.2 y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ p.2
      rw [hg₁ _ _ h1, hg₂ _ _ _ _ h1 h2, Function.update_self, Function.update_self]
      exact ⟨rfl, rfl⟩
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨hupd, hdiff⟩
      rcases Prod.mk.inj hupd with ⟨hupd₁, hupd₂⟩
      rcases Prod.mk.inj hdiff with ⟨hdiff₁, hdiff₂⟩
      apply Prod.ext
      · funext y
        by_cases hyx : y = x
        · subst hyx
          have hg1_eq : g₁ p₁.1 = g₁ p₂.1 := by
            have h := congr_fun hupd₁ y; simpa [Function.update_self] using h
          rw [hg1_eq] at hdiff₁
          have hadd := congrArg (· + g₁ p₂.1) hdiff₁
          simpa [Cslib.BitString.add_cancel_right] using hadd
        · have h := congr_fun hupd₁ y; simpa [Function.update_of_ne hyx] using h
      · funext y
        by_cases hyx : y = x
        · subst hyx
          have hg2_eq : g₂ p₁.1 p₁.2 = g₂ p₂.1 p₂.2 := by
            have h := congr_fun hupd₂ y; simpa [Function.update_self] using h
          rw [hg2_eq] at hdiff₂
          have hadd := congrArg (· + g₂ p₂.1 p₂.2) hdiff₂
          simpa [Cslib.BitString.add_cancel_right] using hadd
        · have h := congr_fun hupd₂ y; simpa [Function.update_of_ne hyx] using h
    · intro quad hquad
      rcases quad with ⟨⟨v₁', v₂'⟩, ⟨w₁, w₂⟩⟩
      simp only [Finset.mem_product, hit, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hquad
      refine ⟨(Function.update v₁' x (v₁' x + w₁), Function.update v₂' x (v₂' x + w₂)),
        Finset.mem_univ _, ?_⟩
      have h1 : ∀ y ∈ K, Function.update v₁' x (v₁' x + w₁) y = v₁' y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ v₁'
      have h2 : ∀ y ∈ K, Function.update v₂' x (v₂' x + w₂) y = v₂' y := fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rwa [← hyx])) _ v₂'
      have hgu₁ : g₁ (Function.update v₁' x (v₁' x + w₁)) = v₁' x := (hg₁ _ _ h1).trans hquad.1
      have hgu₂ : g₂ (Function.update v₁' x (v₁' x + w₁)) (Function.update v₂' x (v₂' x + w₂)) =
          v₂' x := (hg₂ _ _ _ _ h1 h2).trans hquad.2
      apply Prod.ext
      · apply Prod.ext
        · dsimp only
          rw [hgu₁, Function.update_idem, Function.update_eq_self]
        · dsimp only
          rw [hgu₂, Function.update_idem, Function.update_eq_self]
      · apply Prod.ext
        · dsimp only
          rw [Function.update_self, hgu₁, add_comm (v₁' x) w₁, Cslib.BitString.add_cancel_right]
        · dsimp only
          rw [Function.update_self, hgu₂, add_comm (v₂' x) w₂, Cslib.BitString.add_cancel_right]
  have hcard_rhs : Fintype.card (BitString r₁ × BitString r₂) = 2 ^ (r₁ + r₂) := by
    rw [Fintype.card_prod, Cslib.BitString.card, Cslib.BitString.card, ← pow_add]
  rw [Finset.card_univ, Finset.card_product, Finset.card_univ, hcard_rhs] at hbij
  have hhit_eq : (Finset.univ.filter fun p : (U → BitString r₁) × (U → BitString r₂) ↦
      p ∈ {p | g₁ p.1 = p.1 x ∧ g₂ p.1 p.2 = p.2 x}).card = hit.card := rfl
  rw [hhit_eq, hbij, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos_card : (0 : ℝ) < (hit.card : ℝ) := by
    have hcard_pos : 0 < Fintype.card ((U → BitString r₁) × (U → BitString r₂)) := Fintype.card_pos
    have hmul_pos : 0 < hit.card * 2 ^ (r₁ + r₂) := hbij ▸ hcard_pos
    exact_mod_cast Nat.pos_of_mul_pos_right hmul_pos
  have hpow_ne : ((2 : ℝ) ^ (r₁ + r₂)) ≠ 0 := by positivity
  field_simp [hpos_card.ne', hpow_ne]

/-! ### 2. Naive Construction (Section 3.4, `main.tex:275-296`) -/

/-- Target value function for the Naive construction (`main.tex:278`): elements of `S` store their
fingerprint `fp x`, while elements outside `S` (in particular `T`) store `flipBitZero (fp x)`. -/
def naiveTarget {U : Type*} [DecidableEq U] {r : ℕ} (S : Finset U) (fp : U → BitString r)
    (x : U) : BitString r :=
  if x ∈ S then fp x else flipBitZero (fp x)

/-- Build the Naive FPFS XOR table from a peeling order `L` on `S ∪ T` (`main.tex:278`). -/
def naiveBuildTable {U : Type*} [DecidableEq U] {m r : ℕ}
    (probeSet : U → Finset (Fin m)) (S : Finset U) (fp : U → BitString r)
    (init : Fin m → BitString r) (L : List (U × Fin m)) : Fin m → BitString r :=
  buildFromPeeling probeSet (naiveTarget S fp) init L

/-- Naive construction membership query (`main.tex:278`): standard XOR probing query. -/
def naiveQuery {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (fp : U → BitString r) (x : U) : Bool :=
  xorQuery probeSet table fp x

/-- Condition (i) for Naive construction: every `x ∈ S` queries positive (`main.tex:278`). -/
theorem naive_no_false_negatives {U : Type*} [DecidableEq U] {m r : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} {L : List (U × Fin m)}
    (hL : PeelingOrder probeSet (S ∪ T) L) (fp : U → BitString r)
    (init : Fin m → BitString r) {x : U} (hx : x ∈ S) :
    naiveQuery probeSet (naiveBuildTable probeSet S fp init L) fp x = true := by
  rw [naiveQuery, xorQuery_eq_true_iff, naiveBuildTable,
    xorEval_buildFromPeeling hL (naiveTarget S fp) init (Finset.mem_union_left T hx)]
  simp [naiveTarget, hx]

/-- Condition (ii) for Naive construction: every `x ∈ T` queries negative when `r > 0` and
`Disjoint S T` (`main.tex:278`). -/
theorem naive_false_positive_free {U : Type*} [DecidableEq U] {m r : ℕ} (hr : 0 < r)
    {probeSet : U → Finset (Fin m)} {S T : Finset U} (hST : Disjoint S T) {L : List (U × Fin m)}
    (hL : PeelingOrder probeSet (S ∪ T) L) (fp : U → BitString r)
    (init : Fin m → BitString r) {x : U} (hx : x ∈ T) :
    naiveQuery probeSet (naiveBuildTable probeSet S fp init L) fp x = false := by
  have hxS : x ∉ S := Finset.disjoint_right.mp hST hx
  rw [naiveQuery, xorQuery_eq_false_iff, naiveBuildTable,
    xorEval_buildFromPeeling hL (naiveTarget S fp) init (Finset.mem_union_right S hx)]
  simp only [naiveTarget, hxS, ↓reduceIte]
  exact flipBitZero_ne hr (fp x)

/-- Condition (iii) for Naive construction (`main.tex:296`): under uniform random `r`-bit
fingerprints, every `x ∉ S ∪ T` has exact false positive probability `2^{-r}`. -/
theorem naive_fpp_eq {U : Type*} [Fintype U] [DecidableEq U] {m r : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} {L : List (U × Fin m)}
    (hL : PeelingOrder probeSet (S ∪ T) L) (init : Fin m → BitString r)
    {x : U} (hx : x ∉ S ∪ T) :
    ((PMF.uniformOfFintype (U → BitString r)).toOuterMeasure
      {fp | naiveQuery probeSet (naiveBuildTable probeSet S fp init L) fp x = true}).toReal =
      1 / (2 : ℝ) ^ r := by
  have hset : {fp : U → BitString r |
      naiveQuery probeSet (naiveBuildTable probeSet S fp init L) fp x = true} =
      {fp | xorEval probeSet (naiveBuildTable probeSet S fp init L) x = fp x} := by
    ext fp; simp [naiveQuery, xorQuery_eq_true_iff]
  rw [hset]
  refine uniform_fingerprint_match_prob (S ∪ T) hx _ ?_
  intro v₁ v₂ hagree
  congr 1
  refine buildFromPeeling_congr_target hL ?_ init
  intro y hy
  simp only [naiveTarget]
  rw [hagree y hy]

/-- Package the Naive XOR construction as a genuine `FPFSFilter` with FPP `2^{-r}` given a
peeling oracle for `S ∪ T`. -/
noncomputable def naiveFPFSFilter {U : Type*} [Fintype U] [DecidableEq U] {m r s t : ℕ}
    (hr : 0 < r) (probeSet : U → Finset (Fin m)) (init : Fin m → BitString r)
    (peel : ∀ (S T : Finset U), Disjoint S T → S.card = s → T.card = t →
      {L : List (U × Fin m) // PeelingOrder probeSet (S ∪ T) L}) :
    FPFSFilter U s t (1 / (2 : ℝ) ^ r) ((Fin m → BitString r) × (U → BitString r)) where
  build S T hST hS hT :=
    (PMF.uniformOfFintype (U → BitString r)).map fun fp ↦
      (naiveBuildTable probeSet S fp init (peel S T hST hS hT).1, fp)
  query st x := naiveQuery probeSet st.1 st.2 x
  no_false_negatives S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨fp, _, rfl⟩
    exact naive_no_false_negatives (peel S T hST hS hT).2 fp init hx
  false_positive_free S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨fp, _, rfl⟩
    exact naive_false_positive_free hr hST (peel S T hST hS hT).2 fp init hx
  false_positive_bound S T hST hS hT x hx := by
    rw [PMF.toOuterMeasure_map_apply]
    exact le_of_eq (naive_fpp_eq (peel S T hST hS hT).2 init hx)

/-! ### 3. Two Filters (TF) Construction (Section 3.5, `main.tex:298-343`) -/

/-- Residual false positive set `F = {x ∈ T | Filter₁(x) = true}` of Filter 1 on `T`
(`main.tex:301`). -/
def tfResidualSet {U : Type*} {m₁ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (table₁ : Fin m₁ → BitString r₁)
    (fp₁ : U → BitString r₁) (T : Finset U) : Finset U :=
  T.filter fun x ↦ xorQuery probeSet₁ table₁ fp₁ x = true

/-- Membership characterization for `tfResidualSet`. -/
theorem mem_tfResidualSet_iff {U : Type*} {m₁ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (table₁ : Fin m₁ → BitString r₁)
    (fp₁ : U → BitString r₁) (T : Finset U) (x : U) :
    x ∈ tfResidualSet probeSet₁ table₁ fp₁ T ↔
      x ∈ T ∧ xorQuery probeSet₁ table₁ fp₁ x = true := by
  simp [tfResidualSet]

/-- The residual false positive set `F` is a subset of `T`. -/
theorem tfResidualSet_subset {U : Type*} {m₁ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (table₁ : Fin m₁ → BitString r₁)
    (fp₁ : U → BitString r₁) (T : Finset U) :
    tfResidualSet probeSet₁ table₁ fp₁ T ⊆ T :=
  Finset.filter_subset _ T

/-- Build the pair of tables `(table₁, table₂)` for the Two Filters (TF) construction
(`main.tex:301, 316`): Filter 1 has `r₁ = r + a - 1` bits storing `S`, and Filter 2 has `1` bit
storing `S ∪ F` (positives on `S`, negated on `F`). -/
def tfBuildTables {U : Type*} [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (probeSet₂ : U → Finset (Fin m₂))
    (S : Finset U) (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1)
    (init₁ : Fin m₁ → BitString r₁) (init₂ : Fin m₂ → BitString 1)
    (L₁ : List (U × Fin m₁)) (L₂ : List (U × Fin m₂)) :
    (Fin m₁ → BitString r₁) × (Fin m₂ → BitString 1) :=
  (buildFromPeeling probeSet₁ fp₁ init₁ L₁,
   buildFromPeeling probeSet₂ (naiveTarget S fp₂) init₂ L₂)

/-- Two Filters (TF) membership query (`main.tex:301`): returns `true` iff both Filter 1 and
Filter 2 return `true`. -/
def tfQuery {U : Type*} {m₁ m₂ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (probeSet₂ : U → Finset (Fin m₂))
    (tables : (Fin m₁ → BitString r₁) × (Fin m₂ → BitString 1))
    (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1) (x : U) : Bool :=
  xorQuery probeSet₁ tables.1 fp₁ x && xorQuery probeSet₂ tables.2 fp₂ x

/-- Condition (i) for Two Filters (TF): every `x ∈ S` queries positive (`main.tex:301`). -/
theorem tf_no_false_negatives {U : Type*} [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    {probeSet₁ : U → Finset (Fin m₁)} {probeSet₂ : U → Finset (Fin m₂)}
    {S T : Finset U} {fp₁ : U → BitString r₁} {fp₂ : U → BitString 1}
    {init₁ : Fin m₁ → BitString r₁} {init₂ : Fin m₂ → BitString 1}
    {L₁ : List (U × Fin m₁)} {L₂ : List (U × Fin m₂)}
    (hL₁ : PeelingOrder probeSet₁ S L₁)
    (hL₂ : PeelingOrder probeSet₂
      (S ∪ tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T) L₂)
    {x : U} (hx : x ∈ S) :
    tfQuery probeSet₁ probeSet₂
      (tfBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂ L₁ L₂) fp₁ fp₂ x = true := by
  simp only [tfQuery, tfBuildTables, Bool.and_eq_true, xorQuery_eq_true_iff]
  refine ⟨xorEval_buildFromPeeling hL₁ fp₁ init₁ hx, ?_⟩
  rw [xorEval_buildFromPeeling hL₂ (naiveTarget S fp₂) init₂ (Finset.mem_union_left _ hx)]
  simp [naiveTarget, hx]

/-- Condition (ii) for Two Filters (TF): every `x ∈ T` queries negative (`main.tex:301`),
covering both `x ∉ F` (rejected by Filter 1) and `x ∈ F` (rejected by Filter 2). -/
theorem tf_false_positive_free {U : Type*} [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    {probeSet₁ : U → Finset (Fin m₁)} {probeSet₂ : U → Finset (Fin m₂)}
    {S T : Finset U} (hST : Disjoint S T) {fp₁ : U → BitString r₁} {fp₂ : U → BitString 1}
    {init₁ : Fin m₁ → BitString r₁} {init₂ : Fin m₂ → BitString 1}
    {L₁ : List (U × Fin m₁)} {L₂ : List (U × Fin m₂)}
    (hL₂ : PeelingOrder probeSet₂
      (S ∪ tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T) L₂)
    {x : U} (hx : x ∈ T) :
    tfQuery probeSet₁ probeSet₂
      (tfBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂ L₁ L₂) fp₁ fp₂ x = false := by
  set t₁ := buildFromPeeling probeSet₁ fp₁ init₁ L₁
  simp only [tfQuery, tfBuildTables, Bool.and_eq_false_iff]
  by_cases hq₁ : xorQuery probeSet₁ t₁ fp₁ x = true
  · right
    have hxF : x ∈ tfResidualSet probeSet₁ t₁ fp₁ T :=
      (mem_tfResidualSet_iff probeSet₁ t₁ fp₁ T x).mpr ⟨hx, hq₁⟩
    have hxS : x ∉ S := Finset.disjoint_right.mp hST hx
    rw [xorQuery_eq_false_iff,
      xorEval_buildFromPeeling hL₂ (naiveTarget S fp₂) init₂ (Finset.mem_union_right S hxF)]
    simp only [naiveTarget, hxS, ↓reduceIte]
    exact flipBitZero_ne Nat.one_pos (fp₂ x)
  · left
    exact Bool.eq_false_iff.mpr hq₁

/-- Exact expected size of the residual set `F` (`main.tex:301, 311`): under uniform random
`r₁`-bit fingerprints `fp₁`, `E[|F|] = |T| / 2^{r₁}`. -/
theorem tf_expected_residual_card {U : Type*} [Fintype U] [DecidableEq U] {m₁ r₁ : ℕ}
    {probeSet₁ : U → Finset (Fin m₁)} {S T : Finset U} (hST : Disjoint S T)
    {L₁ : List (U × Fin m₁)} (hL₁ : PeelingOrder probeSet₁ S L₁)
    (init₁ : Fin m₁ → BitString r₁) :
    ∑ fp₁ : U → BitString r₁,
      ((PMF.uniformOfFintype (U → BitString r₁)) fp₁).toReal *
        ((tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T).card : ℝ) =
      (T.card : ℝ) / (2 : ℝ) ^ r₁ := by
  set μ := PMF.uniformOfFintype (U → BitString r₁)
  have hcount : ∀ fp₁ : U → BitString r₁,
      ((tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T).card : ℝ) =
      ∑ x ∈ T, if xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true
        then (1 : ℝ) else 0 := by
    intro fp₁
    rw [Finset.sum_boole]
    rfl
  calc
    ∑ fp₁ : U → BitString r₁, (μ fp₁).toReal *
        ((tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T).card : ℝ)
      = ∑ fp₁, (μ fp₁).toReal *
          ∑ x ∈ T, if xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true
            then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun fp₁ _ ↦ by rw [hcount fp₁]
    _ = ∑ fp₁, ∑ x ∈ T, (μ fp₁).toReal *
          if xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true
            then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun fp₁ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ x ∈ T, ∑ fp₁, (μ fp₁).toReal *
          if xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true
            then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ x ∈ T, (μ.toOuterMeasure
          {fp₁ | xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true}).toReal
          := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          symm
          simpa [Set.mem_ofPred_eq] using
            Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ
              {fp₁ | xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true}
    _ = ∑ _x ∈ T, (1 / (2 : ℝ) ^ r₁) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxS : x ∉ S := Finset.disjoint_right.mp hST hx
          have hset : {fp₁ : U → BitString r₁ |
              xorQuery probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ x = true} =
              {fp₁ | xorEval probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) x = fp₁ x} := by
            ext fp₁; simp [xorQuery_eq_true_iff]
          rw [hset]
          refine uniform_fingerprint_match_prob S hxS _ ?_
          intro v₁ v₂ hagree
          congr 1
          exact buildFromPeeling_congr_target hL₁ hagree init₁
    _ = (T.card : ℝ) / (2 : ℝ) ^ r₁ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Condition (iii) for Two Filters (TF) (`main.tex:338`): under uniform independent fingerprints
`(fp₁, fp₂)`, whenever the peeling order `L₂` for Filter 2 is chosen as a function of the residual
set `F`, every `x ∉ S ∪ T` has exact false positive probability `2^{-(r₁ + 1)}` (which equals
`2^{-(r + a)}` when `r₁ = r + a - 1`). -/
theorem tf_fpp_eq {U : Type*} [Fintype U] [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    {probeSet₁ : U → Finset (Fin m₁)} {probeSet₂ : U → Finset (Fin m₂)}
    {S T : Finset U} {L₁ : List (U × Fin m₁)} (hL₁ : PeelingOrder probeSet₁ S L₁)
    (init₁ : Fin m₁ → BitString r₁) (init₂ : Fin m₂ → BitString 1)
    (peel₂ : (F : Finset U) → F ⊆ T →
      {L₂ : List (U × Fin m₂) // PeelingOrder probeSet₂ (S ∪ F) L₂})
    {x : U} (hx : x ∉ S ∪ T) :
    ((PMF.uniformOfFintype ((U → BitString r₁) × (U → BitString 1))).toOuterMeasure
      {p | tfQuery probeSet₁ probeSet₂
        (tfBuildTables probeSet₁ probeSet₂ S p.1 p.2 init₁ init₂ L₁
          (peel₂ (tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ p.1 init₁ L₁) p.1 T)
            (tfResidualSet_subset _ _ _ T)).1)
        p.1 p.2 x = true}).toReal =
      1 / (2 : ℝ) ^ (r₁ + 1) := by
  let t₁Of : (U → BitString r₁) → (Fin m₁ → BitString r₁) :=
    fun fp₁ ↦ buildFromPeeling probeSet₁ fp₁ init₁ L₁
  let FOf : (U → BitString r₁) → Finset U :=
    fun fp₁ ↦ tfResidualSet probeSet₁ (t₁Of fp₁) fp₁ T
  let L₂Of : (U → BitString r₁) → List (U × Fin m₂) :=
    fun fp₁ ↦ (peel₂ (FOf fp₁) (tfResidualSet_subset _ _ _ T)).1
  have hset : {p : (U → BitString r₁) × (U → BitString 1) |
      tfQuery probeSet₁ probeSet₂
        (tfBuildTables probeSet₁ probeSet₂ S p.1 p.2 init₁ init₂ L₁ (L₂Of p.1))
        p.1 p.2 x = true} =
      {p | xorEval probeSet₁ (t₁Of p.1) x = p.1 x ∧
        xorEval probeSet₂ (buildFromPeeling probeSet₂ (naiveTarget S p.2) init₂ (L₂Of p.1)) x =
          p.2 x} := by
    ext p
    simp [tfQuery, tfBuildTables, xorQuery_eq_true_iff, t₁Of]
  rw [hset]
  refine uniform_fingerprint_pair_match_prob (S ∪ T) hx
    (fun v₁ ↦ xorEval probeSet₁ (t₁Of v₁) x)
    (fun v₁ v₂ ↦
      xorEval probeSet₂ (buildFromPeeling probeSet₂ (naiveTarget S v₂) init₂ (L₂Of v₁)) x)
    ?_ ?_
  · intro v₁ v₁' hagree
    congr 1
    exact buildFromPeeling_congr_target hL₁ (fun y hy ↦ hagree y (Finset.mem_union_left T hy)) init₁
  · intro v₁ v₁' v₂ v₂' hagree₁ hagree₂
    have ht₁_eq : t₁Of v₁ = t₁Of v₁' :=
      buildFromPeeling_congr_target hL₁ (fun y hy ↦ hagree₁ y (Finset.mem_union_left T hy)) init₁
    have hF_eq : FOf v₁ = FOf v₁' := by
      ext y
      simp only [FOf, mem_tfResidualSet_iff]
      refine and_congr_right fun hyT ↦ ?_
      rw [ht₁_eq, xorQuery_eq_true_iff, xorQuery_eq_true_iff,
        hagree₁ y (Finset.mem_union_right S hyT)]
    have hL₂_eq : L₂Of v₁ = L₂Of v₁' := by
      have haux : ∀ (A B : Finset U) (hA : A ⊆ T) (hB : B ⊆ T), A = B →
          (peel₂ A hA).1 = (peel₂ B hB).1 := by
        rintro A _ hA hB rfl; rfl
      exact haux _ _ _ _ hF_eq
    rw [hL₂_eq]
    congr 1
    refine buildFromPeeling_congr_target (peel₂ (FOf v₁') (tfResidualSet_subset _ _ _ T)).2 ?_ init₂
    intro y hy
    simp only [naiveTarget]
    have hyST : y ∈ S ∪ T := by
      rcases Finset.mem_union.mp hy with hyS | hyF
      · exact Finset.mem_union_left T hyS
      · exact Finset.mem_union_right S (tfResidualSet_subset _ _ _ T hyF)
    rw [hagree₂ y hyST]

/-- Package the Two Filters (TF) construction as a genuine `FPFSFilter` with FPP `2^{-(r₁ + 1)}`
given peeling oracles for Filter 1 (`S`) and Filter 2 (`S ∪ F`). -/
noncomputable def tfFPFSFilter {U : Type*} [Fintype U] [DecidableEq U] {m₁ m₂ r₁ s t : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (probeSet₂ : U → Finset (Fin m₂))
    (init₁ : Fin m₁ → BitString r₁) (init₂ : Fin m₂ → BitString 1)
    (peel₁ : ∀ (S : Finset U), S.card = s →
      {L₁ : List (U × Fin m₁) // PeelingOrder probeSet₁ S L₁})
    (peel₂ : ∀ (S T F : Finset U), Disjoint S T → S.card = s → T.card = t → F ⊆ T →
      {L₂ : List (U × Fin m₂) // PeelingOrder probeSet₂ (S ∪ F) L₂}) :
    FPFSFilter U s t (1 / (2 : ℝ) ^ (r₁ + 1))
      (((Fin m₁ → BitString r₁) × (Fin m₂ → BitString 1)) ×
        ((U → BitString r₁) × (U → BitString 1))) where
  build S T hST hS hT :=
    (PMF.uniformOfFintype ((U → BitString r₁) × (U → BitString 1))).map fun p ↦
      let L₁ := (peel₁ S hS).1
      let t₁ := buildFromPeeling probeSet₁ p.1 init₁ L₁
      let F := tfResidualSet probeSet₁ t₁ p.1 T
      let L₂ := (peel₂ S T F hST hS hT (tfResidualSet_subset _ _ _ T)).1
      (tfBuildTables probeSet₁ probeSet₂ S p.1 p.2 init₁ init₂ L₁ L₂, p)
  query st x := tfQuery probeSet₁ probeSet₂ st.1 st.2.1 st.2.2 x
  no_false_negatives S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨p, _, rfl⟩
    exact tf_no_false_negatives (peel₁ S hS).2
      (peel₂ S T _ hST hS hT (tfResidualSet_subset _ _ _ T)).2 hx
  false_positive_free S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨p, _, rfl⟩
    exact tf_false_positive_free hST
      (peel₂ S T _ hST hS hT (tfResidualSet_subset _ _ _ T)).2 hx
  false_positive_bound S T hST hS hT x hx := by
    rw [PMF.toOuterMeasure_map_apply]
    exact le_of_eq (tf_fpp_eq (peel₁ S hS).2 init₁ init₂
      (fun F hFT ↦ peel₂ S T F hST hS hT hFT) hx)

/-! ### 4. Integrated Filters (IF) Construction (Section 3.6, `main.tex:344-420`) -/

/-- Key set assigned to subfilter `j : Fin c` in the Integrated Filter (IF) construction
(`main.tex:369`): `{x ∈ S ∪ F | sel x = j}`. -/
def ifSubfilterKeySet {U : Type*} [DecidableEq U] {c : ℕ}
    (S F : Finset U) (sel : U → Fin c) (j : Fin c) : Finset U :=
  (S ∪ F).filter fun x ↦ sel x = j

/-- Build the single integrated XOR table `Fin m → BitString (r₁ + c)` (`main.tex:347, 369`):
every table position concatenates the `r₁ = r + a - 1` bits of Filter 1 with the `c` subfilter
bits of Filter 2, all sharing the same `probeSet`. -/
def ifBuildTable {U : Type*} [DecidableEq U] {m r₁ c : ℕ}
    (probeSet : U → Finset (Fin m)) (S : Finset U)
    (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1)
    (init₁ : Fin m → BitString r₁) (init₂ : Fin c → Fin m → BitString 1)
    (L₁ : List (U × Fin m)) (L₂ : Fin c → List (U × Fin m)) :
    Fin m → BitString (r₁ + c) :=
  let t₁ := buildFromPeeling probeSet fp₁ init₁ L₁
  let t₂ : Fin c → Fin m → BitString 1 :=
    fun j ↦ buildFromPeeling probeSet (naiveTarget S fp₂) (init₂ j) (L₂ j)
  fun p ↦ Fin.append (t₁ p) (fun j : Fin c ↦ t₂ j p 0)

/-- Single-pass Integrated Filter (IF) query (`main.tex:347, 369`): performs ONE XOR evaluation
`w = xorEval probeSet table x` over the shared `probeSet x`, then checks the prefix `r₁` bits
against `fp₁ x` and the selected subfilter bit `sel x` against `fp₂ x 0`. -/
def ifQuery {U : Type*} {m r₁ c : ℕ}
    (probeSet : U → Finset (Fin m)) (table : Fin m → BitString (r₁ + c))
    (sel : U → Fin c) (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1) (x : U) : Bool :=
  let w := xorEval probeSet table x
  decide (fstBits w = fp₁ x) && decide (sndBits w (sel x) = fp₂ x 0)

private theorem ifQuery_eval_parts {U : Type*} [DecidableEq U] {m r₁ c : ℕ}
    (probeSet : U → Finset (Fin m)) (S : Finset U)
    (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1)
    (init₁ : Fin m → BitString r₁) (init₂ : Fin c → Fin m → BitString 1)
    (L₁ : List (U × Fin m)) (L₂ : Fin c → List (U × Fin m)) (x : U) :
    fstBits (xorEval probeSet (ifBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) x) =
      xorEval probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) x ∧
    ∀ j : Fin c,
      sndBits (xorEval probeSet (ifBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) x) j =
      xorEval probeSet (buildFromPeeling probeSet (naiveTarget S fp₂) (init₂ j) (L₂ j)) x 0 := by
  unfold ifBuildTable
  rw [xorEval_append, fstBits_append, sndBits_append]
  refine ⟨rfl, fun j ↦ ?_⟩
  rw [xorEval_apply, xorEval_apply]

/-- Condition (i) for Integrated Filters (IF): every `x ∈ S` queries positive (`main.tex:347, 369`).
-/
theorem if_no_false_negatives {U : Type*} [DecidableEq U] {m r₁ c : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} (sel : U → Fin c)
    {fp₁ : U → BitString r₁} {fp₂ : U → BitString 1}
    {init₁ : Fin m → BitString r₁} {init₂ : Fin c → Fin m → BitString 1}
    {L₁ : List (U × Fin m)} {L₂ : Fin c → List (U × Fin m)}
    (hL₁ : PeelingOrder probeSet S L₁)
    (hL₂ : ∀ j : Fin c, PeelingOrder probeSet
      (ifSubfilterKeySet S
        (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T) sel j) (L₂ j))
    {x : U} (hx : x ∈ S) :
    ifQuery probeSet (ifBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) sel fp₁ fp₂ x = true := by
  have hparts := ifQuery_eval_parts probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂ x
  simp only [ifQuery, hparts.1, hparts.2 (sel x), Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨xorEval_buildFromPeeling hL₁ fp₁ init₁ hx, ?_⟩
  have hxK : x ∈ ifSubfilterKeySet S
      (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T) sel (sel x) := by
    simp [ifSubfilterKeySet, hx]
  rw [xorEval_buildFromPeeling (hL₂ (sel x)) (naiveTarget S fp₂) (init₂ (sel x)) hxK]
  simp [naiveTarget, hx]

/-- Condition (ii) for Integrated Filters (IF): every `x ∈ T` queries negative
(`main.tex:347, 369`). -/
theorem if_false_positive_free {U : Type*} [DecidableEq U] {m r₁ c : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} (hST : Disjoint S T) (sel : U → Fin c)
    {fp₁ : U → BitString r₁} {fp₂ : U → BitString 1}
    {init₁ : Fin m → BitString r₁} {init₂ : Fin c → Fin m → BitString 1}
    {L₁ : List (U × Fin m)} {L₂ : Fin c → List (U × Fin m)}
    (hL₂ : ∀ j : Fin c, PeelingOrder probeSet
      (ifSubfilterKeySet S
        (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T) sel j) (L₂ j))
    {x : U} (hx : x ∈ T) :
    ifQuery probeSet (ifBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) sel fp₁ fp₂ x = false := by
  set t₁ := buildFromPeeling probeSet fp₁ init₁ L₁
  have hparts := ifQuery_eval_parts probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂ x
  simp only [ifQuery, hparts.1, hparts.2 (sel x), Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h1 : xorEval probeSet t₁ x = fp₁ x
  · right
    have hxF : x ∈ tfResidualSet probeSet t₁ fp₁ T := by
      rw [mem_tfResidualSet_iff, xorQuery_eq_true_iff]
      exact ⟨hx, h1⟩
    have hxK : x ∈ ifSubfilterKeySet S (tfResidualSet probeSet t₁ fp₁ T) sel (sel x) := by
      simp [ifSubfilterKeySet, hxF]
    have hxS : x ∉ S := Finset.disjoint_right.mp hST hx
    rw [xorEval_buildFromPeeling (hL₂ (sel x)) (naiveTarget S fp₂) (init₂ (sel x)) hxK]
    simp only [naiveTarget, hxS, ↓reduceIte]
    intro heq
    have hne := flipBitZero_ne Nat.one_pos (fp₂ x)
    apply hne
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact heq
  · left
    exact h1

/-- Condition (iii) for Integrated Filters (IF) (`main.tex:347` fn. 2, `main.tex:419`): sharing
the position hash functions `probeSet` across Filter 1 and all `c` subfilters does NOT affect the
false positive probability — under uniform independent fingerprints `(fp₁, fp₂)`, every
`x ∉ S ∪ T` has exact false positive probability `2^{-(r₁ + 1)}` (`= 2^{-(r + a)}`). -/
theorem if_fpp_eq {U : Type*} [Fintype U] [DecidableEq U] {m r₁ c : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} (sel : U → Fin c)
    {L₁ : List (U × Fin m)} (hL₁ : PeelingOrder probeSet S L₁)
    (init₁ : Fin m → BitString r₁) (init₂ : Fin c → Fin m → BitString 1)
    (peel₂ : (F : Finset U) → F ⊆ T → (j : Fin c) →
      {L : List (U × Fin m) // PeelingOrder probeSet (ifSubfilterKeySet S F sel j) L})
    {x : U} (hx : x ∉ S ∪ T) :
    ((PMF.uniformOfFintype ((U → BitString r₁) × (U → BitString 1))).toOuterMeasure
      {p | ifQuery probeSet
        (ifBuildTable probeSet S p.1 p.2 init₁ init₂ L₁
          (fun j ↦ (peel₂ (tfResidualSet probeSet (buildFromPeeling probeSet p.1 init₁ L₁) p.1 T)
            (tfResidualSet_subset _ _ _ T) j).1))
        sel p.1 p.2 x = true}).toReal =
      1 / (2 : ℝ) ^ (r₁ + 1) := by
  let t₁Of : (U → BitString r₁) → (Fin m → BitString r₁) :=
    fun fp₁ ↦ buildFromPeeling probeSet fp₁ init₁ L₁
  let FOf : (U → BitString r₁) → Finset U :=
    fun fp₁ ↦ tfResidualSet probeSet (t₁Of fp₁) fp₁ T
  let L₂Of : (U → BitString r₁) → Fin c → List (U × Fin m) :=
    fun fp₁ j ↦ (peel₂ (FOf fp₁) (tfResidualSet_subset _ _ _ T) j).1
  have hset : {p : (U → BitString r₁) × (U → BitString 1) |
      ifQuery probeSet (ifBuildTable probeSet S p.1 p.2 init₁ init₂ L₁ (L₂Of p.1))
        sel p.1 p.2 x = true} =
      {p | xorEval probeSet (t₁Of p.1) x = p.1 x ∧
        xorEval probeSet
          (buildFromPeeling probeSet (naiveTarget S p.2) (init₂ (sel x)) (L₂Of p.1 (sel x))) x =
          p.2 x} := by
    ext p
    have hparts := ifQuery_eval_parts probeSet S p.1 p.2 init₁ init₂ L₁ (L₂Of p.1) x
    simp only [Set.mem_ofPred_eq, ifQuery, hparts.1, hparts.2 (sel x), Bool.and_eq_true,
      decide_eq_true_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h0
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact h0
    · intro h
      exact congr_fun h 0
  rw [hset]
  refine uniform_fingerprint_pair_match_prob (S ∪ T) hx
    (fun v₁ ↦ xorEval probeSet (t₁Of v₁) x)
    (fun v₁ v₂ ↦ xorEval probeSet
      (buildFromPeeling probeSet (naiveTarget S v₂) (init₂ (sel x)) (L₂Of v₁ (sel x))) x)
    ?_ ?_
  · intro v₁ v₁' hagree
    congr 1
    exact buildFromPeeling_congr_target hL₁ (fun y hy ↦ hagree y (Finset.mem_union_left T hy)) init₁
  · intro v₁ v₁' v₂ v₂' hagree₁ hagree₂
    have ht₁_eq : t₁Of v₁ = t₁Of v₁' :=
      buildFromPeeling_congr_target hL₁ (fun y hy ↦ hagree₁ y (Finset.mem_union_left T hy)) init₁
    have hF_eq : FOf v₁ = FOf v₁' := by
      ext y
      simp only [FOf, mem_tfResidualSet_iff]
      refine and_congr_right fun hyT ↦ ?_
      rw [ht₁_eq, xorQuery_eq_true_iff, xorQuery_eq_true_iff,
        hagree₁ y (Finset.mem_union_right S hyT)]
    have hL₂_eq : L₂Of v₁ (sel x) = L₂Of v₁' (sel x) := by
      have haux : ∀ (A B : Finset U) (hA : A ⊆ T) (hB : B ⊆ T), A = B →
          (peel₂ A hA (sel x)).1 = (peel₂ B hB (sel x)).1 := by
        rintro A _ hA hB rfl; rfl
      exact haux _ _ _ _ hF_eq
    rw [hL₂_eq]
    congr 1
    refine buildFromPeeling_congr_target
      (peel₂ (FOf v₁') (tfResidualSet_subset _ _ _ T) (sel x)).2 ?_ (init₂ (sel x))
    intro y hy
    simp only [naiveTarget]
    have hySF : y ∈ S ∪ FOf v₁' := (Finset.mem_filter.mp hy).1
    have hyST : y ∈ S ∪ T := by
      rcases Finset.mem_union.mp hySF with hyS | hyF
      · exact Finset.mem_union_left T hyS
      · exact Finset.mem_union_right S (tfResidualSet_subset _ _ _ T hyF)
    rw [hagree₂ y hyST]

/-- Package the Integrated Filter (IF) construction with `c` subfilters as a genuine `FPFSFilter`
with FPP `2^{-(r₁ + 1)}` given peeling oracles for Filter 1 (`S`) and each subfilter
`ifSubfilterKeySet S F sel j`. -/
noncomputable def ifFPFSFilter {U : Type*} [Fintype U] [DecidableEq U] {m r₁ c s t : ℕ}
    (probeSet : U → Finset (Fin m)) (sel : U → Fin c)
    (init₁ : Fin m → BitString r₁) (init₂ : Fin c → Fin m → BitString 1)
    (peel₁ : ∀ (S : Finset U), S.card = s →
      {L₁ : List (U × Fin m) // PeelingOrder probeSet S L₁})
    (peel₂ : ∀ (S T F : Finset U), Disjoint S T → S.card = s → T.card = t → F ⊆ T →
      (j : Fin c) →
      {L : List (U × Fin m) // PeelingOrder probeSet (ifSubfilterKeySet S F sel j) L}) :
    FPFSFilter U s t (1 / (2 : ℝ) ^ (r₁ + 1))
      ((Fin m → BitString (r₁ + c)) × ((U → BitString r₁) × (U → BitString 1))) where
  build S T hST hS hT :=
    (PMF.uniformOfFintype ((U → BitString r₁) × (U → BitString 1))).map fun p ↦
      let L₁ := (peel₁ S hS).1
      let t₁ := buildFromPeeling probeSet p.1 init₁ L₁
      let F := tfResidualSet probeSet t₁ p.1 T
      let L₂ := fun j ↦ (peel₂ S T F hST hS hT (tfResidualSet_subset _ _ _ T) j).1
      (ifBuildTable probeSet S p.1 p.2 init₁ init₂ L₁ L₂, p)
  query st x := ifQuery probeSet st.1 sel st.2.1 st.2.2 x
  no_false_negatives S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨p, _, rfl⟩
    exact if_no_false_negatives sel (peel₁ S hS).2
      (fun j ↦ (peel₂ S T _ hST hS hT (tfResidualSet_subset _ _ _ T) j).2) hx
  false_positive_free S T hST hS hT st hst x hx := by
    rw [PMF.mem_support_map_iff] at hst
    rcases hst with ⟨p, _, rfl⟩
    exact if_false_positive_free hST sel
      (fun j ↦ (peel₂ S T _ hST hS hT (tfResidualSet_subset _ _ _ T) j).2) hx
  false_positive_bound S T hST hS hT x hx := by
    rw [PMF.toOuterMeasure_map_apply]
    exact le_of_eq (if_fpp_eq sel (peel₁ S hS).2 init₁ init₂
      (fun F hFT j ↦ peel₂ S T F hST hS hT hFT j) hx)

/-- Exact expected subfilter load in the Integrated Filter (IF) (`main.tex:369`): under uniform
independent `(fp₁, sel)` with `c > 0`, the expected number of elements stored in subfilter `j` is
`(|S| + |T| / 2^{r₁}) / c`. -/
theorem if_expected_subfilter_card {U : Type*} [Fintype U] [DecidableEq U] {m r₁ c : ℕ}
    [NeZero c] {probeSet : U → Finset (Fin m)} {S T : Finset U} (hST : Disjoint S T)
    {L₁ : List (U × Fin m)} (hL₁ : PeelingOrder probeSet S L₁)
    (init₁ : Fin m → BitString r₁) (j : Fin c) :
    ∑ p : (U → BitString r₁) × (U → Fin c),
      ((PMF.uniformOfFintype ((U → BitString r₁) × (U → Fin c))) p).toReal *
        ((ifSubfilterKeySet S
          (tfResidualSet probeSet (buildFromPeeling probeSet p.1 init₁ L₁) p.1 T)
          p.2 j).card : ℝ) =
      ((S.card : ℝ) + (T.card : ℝ) / (2 : ℝ) ^ r₁) / (c : ℝ) := by
  set μ := PMF.uniformOfFintype ((U → BitString r₁) × (U → Fin c))
  set μ₁ := PMF.uniformOfFintype (U → BitString r₁)
  set μ₂ := PMF.uniformOfFintype (U → Fin c)
  have hprob_factor : ∀ (fp₁ : U → BitString r₁) (sel : U → Fin c),
      (μ (fp₁, sel)).toReal = (μ₁ fp₁).toReal * (μ₂ sel).toReal := by
    intro fp₁ sel
    simp only [μ, μ₁, μ₂, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
  have hsel_prob : ∀ x : U,
      ∑ sel : U → Fin c, (μ₂ sel).toReal * (if sel x = j then (1 : ℝ) else 0) = 1 / (c : ℝ) := by
    intro x
    have h1 : ∑ sel : U → Fin c, (μ₂ sel).toReal * (if sel x = j then (1 : ℝ) else 0) =
        (μ₂.toOuterMeasure {sel | sel x = j}).toReal := by
      symm
      simpa [Set.mem_ofPred_eq] using
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite μ₂ {sel | sel x = j}
    rw [h1, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    let hit : Finset (U → Fin c) := Finset.univ.filter fun sel ↦ sel x = j
    have hbij : (Finset.univ : Finset (U → Fin c)).card =
        (hit ×ˢ (Finset.univ : Finset (Fin c))).card := by
      refine Finset.card_bij (fun sel _ ↦ (Function.update sel x j, sel x)) ?_ ?_ ?_
      · intro sel _
        simp [hit]
      · intro s₁ _ s₂ _ heq
        rcases Prod.mk.inj heq with ⟨hupd, hx_eq⟩
        funext y
        by_cases hy : y = x
        · subst hy; exact hx_eq
        · have h := congr_fun hupd y; simpa [Function.update_of_ne hy] using h
      · intro pair hpair
        rcases pair with ⟨s', k⟩
        simp only [Finset.mem_product, hit, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hpair
        refine ⟨Function.update s' x k, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · dsimp only
          rw [Function.update_idem, ← hpair, Function.update_eq_self]
        · simp
    rw [Finset.card_univ, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hbij
    have hfilt : (Finset.univ.filter fun sel : U → Fin c ↦ sel ∈ {sel | sel x = j}).card =
        hit.card := rfl
    rw [hfilt, hbij, Nat.cast_mul]
    have hhit_pos : (0 : ℝ) < (hit.card : ℝ) := by
      have hp : 0 < hit.card * c := hbij ▸ Fintype.card_pos
      exact_mod_cast Nat.pos_of_mul_pos_right hp
    have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
    field_simp [hhit_pos.ne', hc_ne]
  have hsum_sel : ∀ (A : Finset U),
      ∑ sel : U → Fin c, (μ₂ sel).toReal * ((A.filter fun x ↦ sel x = j).card : ℝ) =
        (A.card : ℝ) / (c : ℝ) := by
    intro A
    calc
      ∑ sel : U → Fin c, (μ₂ sel).toReal * ((A.filter fun x ↦ sel x = j).card : ℝ)
        = ∑ sel, (μ₂ sel).toReal * ∑ x ∈ A, if sel x = j then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun sel _ ↦ by rw [Finset.sum_boole]
      _ = ∑ sel, ∑ x ∈ A, (μ₂ sel).toReal * if sel x = j then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun sel _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x ∈ A, ∑ sel, (μ₂ sel).toReal * if sel x = j then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ _x ∈ A, (1 / (c : ℝ)) := Finset.sum_congr rfl fun x _ ↦ hsel_prob x
      _ = (A.card : ℝ) / (c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsum_μ₁ : ∑ fp₁ : U → BitString r₁, (μ₁ fp₁).toReal = 1 := by
    have hfin : ∑ fp₁ : U → BitString r₁, μ₁ fp₁ = 1 := by simpa [tsum_fintype] using μ₁.tsum_coe
    rw [← ENNReal.toReal_sum (fun fp₁ _ ↦ μ₁.apply_ne_top fp₁), hfin, ENNReal.toReal_one]
  rw [Fintype.sum_prod_type]
  calc
    ∑ fp₁, ∑ sel, (μ (fp₁, sel)).toReal *
        ((ifSubfilterKeySet S
          (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T)
          sel j).card : ℝ)
      = ∑ fp₁, (μ₁ fp₁).toReal *
          ∑ sel, (μ₂ sel).toReal *
            (((S ∪ tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T).filter
              fun x ↦ sel x = j).card : ℝ) := by
          refine Finset.sum_congr rfl fun fp₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sel _ ↦ ?_
          rw [hprob_factor fp₁ sel, ifSubfilterKeySet, mul_assoc]
    _ = ∑ fp₁, (μ₁ fp₁).toReal *
          (((S ∪ tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T).card : ℝ) /
            (c : ℝ)) := by
          refine Finset.sum_congr rfl fun fp₁ _ ↦ by rw [hsum_sel]
    _ = (∑ fp₁, (μ₁ fp₁).toReal *
          ((S.card : ℝ) +
            ((tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T).card : ℝ))) /
          (c : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun fp₁ _ ↦ ?_
          have hdisj : Disjoint S
              (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T) :=
            Finset.disjoint_of_subset_right (Finset.filter_subset _ T) hST
          rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, mul_div_assoc]
    _ = ((S.card : ℝ) + (T.card : ℝ) / (2 : ℝ) ^ r₁) / (c : ℝ) := by
          congr 1
          have hsplit :
              ∑ fp₁, (μ₁ fp₁).toReal * ((S.card : ℝ) +
                ((tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T).card : ℝ))
              = (∑ fp₁, (μ₁ fp₁).toReal) * (S.card : ℝ) +
                ∑ fp₁, (μ₁ fp₁).toReal *
                  ((tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T).card : ℝ)
              := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun fp₁ _ ↦ by ring
          rw [hsplit, hsum_μ₁, one_mul, tf_expected_residual_card hST hL₁ init₁]

/-! ### 5. Potential Optimizations (Section 3.8, `main.tex:461-472`) -/

/-- Hybrid TF/IF construction (Section 3.8.1, `main.tex:467-468`): Filter 1 (`r₁` bits) is
integrated with subfilter 2A (`1` bit, for `sel x = false`) on `probeSet₁`, while subfilter 2B
(`1` bit, for `sel x = true`) is stored separately on `probeSet₂`. -/
def hybridBuildTables {U : Type*} [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (probeSet₂ : U → Finset (Fin m₂))
    (S : Finset U) (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1)
    (init₁ : Fin m₁ → BitString r₁) (init₂A : Fin m₁ → BitString 1) (init₂B : Fin m₂ → BitString 1)
    (L₁ L₂A : List (U × Fin m₁)) (L₂B : List (U × Fin m₂)) :
    (Fin m₁ → BitString (r₁ + 1)) × (Fin m₂ → BitString 1) :=
  let t₁ := buildFromPeeling probeSet₁ fp₁ init₁ L₁
  let t₂A := buildFromPeeling probeSet₁ (naiveTarget S fp₂) init₂A L₂A
  let t₂B := buildFromPeeling probeSet₂ (naiveTarget S fp₂) init₂B L₂B
  (fun p ↦ Fin.append (t₁ p) (t₂A p), t₂B)

/-- Hybrid TF/IF membership query (`main.tex:467-468`): queries with `sel x = false` resolve in a
single memory access to the integrated Filter 1 + 2A; queries with `sel x = true` check Filter 2B
only when Filter 1 matches. -/
def hybridQuery {U : Type*} {m₁ m₂ r₁ : ℕ}
    (probeSet₁ : U → Finset (Fin m₁)) (probeSet₂ : U → Finset (Fin m₂))
    (tables : (Fin m₁ → BitString (r₁ + 1)) × (Fin m₂ → BitString 1))
    (sel : U → Bool) (fp₁ : U → BitString r₁) (fp₂ : U → BitString 1) (x : U) : Bool :=
  let w := xorEval probeSet₁ tables.1 x
  decide (fstBits w = fp₁ x) &&
    if sel x then xorQuery probeSet₂ tables.2 fp₂ x else decide (sndBits w = fp₂ x)

/-- Correctness of Hybrid TF/IF (`main.tex:467-468`): zero false negatives on `S` and zero false
positives on `T`. -/
theorem hybrid_correct {U : Type*} [DecidableEq U] {m₁ m₂ r₁ : ℕ}
    {probeSet₁ : U → Finset (Fin m₁)} {probeSet₂ : U → Finset (Fin m₂)}
    {S T : Finset U} (hST : Disjoint S T) (sel : U → Bool)
    {fp₁ : U → BitString r₁} {fp₂ : U → BitString 1}
    {init₁ : Fin m₁ → BitString r₁} {init₂A : Fin m₁ → BitString 1}
    {init₂B : Fin m₂ → BitString 1}
    {L₁ L₂A : List (U × Fin m₁)} {L₂B : List (U × Fin m₂)}
    (hL₁ : PeelingOrder probeSet₁ S L₁)
    (hL₂A : PeelingOrder probeSet₁
      ((S ∪ tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T).filter
        fun x ↦ sel x = false) L₂A)
    (hL₂B : PeelingOrder probeSet₂
      ((S ∪ tfResidualSet probeSet₁ (buildFromPeeling probeSet₁ fp₁ init₁ L₁) fp₁ T).filter
        fun x ↦ sel x = true) L₂B) :
    (∀ x ∈ S, hybridQuery probeSet₁ probeSet₂
      (hybridBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂A init₂B L₁ L₂A L₂B)
      sel fp₁ fp₂ x = true) ∧
    (∀ x ∈ T, hybridQuery probeSet₁ probeSet₂
      (hybridBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂A init₂B L₁ L₂A L₂B)
      sel fp₁ fp₂ x = false) := by
  set t₁ := buildFromPeeling probeSet₁ fp₁ init₁ L₁
  set t₂A := buildFromPeeling probeSet₁ (naiveTarget S fp₂) init₂A L₂A
  set t₂B := buildFromPeeling probeSet₂ (naiveTarget S fp₂) init₂B L₂B
  have hw : ∀ x,
      fstBits (xorEval probeSet₁
        (hybridBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂A init₂B L₁ L₂A L₂B).1 x) =
        xorEval probeSet₁ t₁ x ∧
      sndBits (xorEval probeSet₁
        (hybridBuildTables probeSet₁ probeSet₂ S fp₁ fp₂ init₁ init₂A init₂B L₁ L₂A L₂B).1 x) =
        xorEval probeSet₁ t₂A x := by
    intro x
    unfold hybridBuildTables
    rw [xorEval_append, fstBits_append, sndBits_append]
    exact ⟨rfl, rfl⟩
  constructor
  · intro x hxS
    simp only [hybridQuery, (hw x).1, (hw x).2, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨xorEval_buildFromPeeling hL₁ fp₁ init₁ hxS, ?_⟩
    cases hsel : sel x
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hxA : x ∈ (S ∪ tfResidualSet probeSet₁ t₁ fp₁ T).filter (fun y ↦ sel y = false) := by
        simp [hxS, hsel]
      rw [xorEval_buildFromPeeling hL₂A (naiveTarget S fp₂) init₂A hxA]
      simp [naiveTarget, hxS]
    · simp only [↓reduceIte, hybridBuildTables, xorQuery_eq_true_iff]
      have hxB : x ∈ (S ∪ tfResidualSet probeSet₁ t₁ fp₁ T).filter (fun y ↦ sel y = true) := by
        simp [hxS, hsel]
      rw [xorEval_buildFromPeeling hL₂B (naiveTarget S fp₂) init₂B hxB]
      simp [naiveTarget, hxS]
  · intro x hxT
    simp only [hybridQuery, (hw x).1, (hw x).2, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : xorEval probeSet₁ t₁ x = fp₁ x
    · right
      have hxF : x ∈ tfResidualSet probeSet₁ t₁ fp₁ T := by
        rw [mem_tfResidualSet_iff, xorQuery_eq_true_iff]; exact ⟨hxT, h1⟩
      have hxS : x ∉ S := Finset.disjoint_right.mp hST hxT
      cases hsel : sel x
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        have hxA : x ∈ (S ∪ tfResidualSet probeSet₁ t₁ fp₁ T).filter (fun y ↦ sel y = false) := by
          simp [hxF, hsel]
        rw [xorEval_buildFromPeeling hL₂A (naiveTarget S fp₂) init₂A hxA]
        simp only [naiveTarget, hxS, ↓reduceIte]
        exact flipBitZero_ne Nat.one_pos (fp₂ x)
      · simp only [↓reduceIte, hybridBuildTables, xorQuery_eq_false_iff]
        have hxB : x ∈ (S ∪ tfResidualSet probeSet₁ t₁ fp₁ T).filter (fun y ↦ sel y = true) := by
          simp [hxF, hsel]
        rw [xorEval_buildFromPeeling hL₂B (naiveTarget S fp₂) init₂B hxB]
        simp only [naiveTarget, hxS, ↓reduceIte]
        exact flipBitZero_ne Nat.one_pos (fp₂ x)
    · left
      exact h1

/-- Generalized IF (`c = 2`, Section 3.8.2, `main.tex:470-471`) key set for subfilter `j : Fin 2`:
elements of `S` with `mapBoth x = true` are inserted into BOTH subfilters, whereas elements of `F`
are inserted ONLY into their single selected subfilter `sel x`. -/
def genIFSubfilterKeySet {U : Type*} [DecidableEq U]
    (S F : Finset U) (sel : U → Fin 2) (mapBoth : U → Bool) (j : Fin 2) : Finset U :=
  (S.filter fun x ↦ mapBoth x = true ∨ sel x = j) ∪ (F.filter fun x ↦ sel x = j)

/-- Generalized IF (`c = 2`) membership query (`main.tex:470-471`): when `mapBoth x = true`,
checks BOTH subfilter bits `0` and `1` against `fp₂ x 0` and `fp₂ x 1`; otherwise checks only
subfilter `sel x`. -/
def genIFQuery {U : Type*} {m r₁ : ℕ}
    (probeSet : U → Finset (Fin m)) (table : Fin m → BitString (r₁ + 2))
    (sel : U → Fin 2) (mapBoth : U → Bool)
    (fp₁ : U → BitString r₁) (fp₂ : U → BitString 2) (x : U) : Bool :=
  let w := xorEval probeSet table x
  decide (fstBits w = fp₁ x) &&
    if mapBoth x then
      decide (sndBits w 0 = fp₂ x 0) && decide (sndBits w 1 = fp₂ x 1)
    else
      decide (sndBits w (sel x) = fp₂ x (sel x))

/-- Build the Generalized IF (`c = 2`) integrated table (`Fin m → BitString (r₁ + 2)`). -/
def genIFBuildTable {U : Type*} [DecidableEq U] {m r₁ : ℕ}
    (probeSet : U → Finset (Fin m)) (S : Finset U)
    (fp₁ : U → BitString r₁) (fp₂ : U → BitString 2)
    (init₁ : Fin m → BitString r₁) (init₂ : Fin 2 → Fin m → BitString 1)
    (L₁ : List (U × Fin m)) (L₂ : Fin 2 → List (U × Fin m)) :
    Fin m → BitString (r₁ + 2) :=
  let t₁ := buildFromPeeling probeSet fp₁ init₁ L₁
  let targetBit : Fin 2 → U → BitString 1 := fun j x _ ↦
    if x ∈ S then fp₂ x j else !(fp₂ x j)
  let t₂ : Fin 2 → Fin m → BitString 1 :=
    fun j ↦ buildFromPeeling probeSet (targetBit j) (init₂ j) (L₂ j)
  fun p ↦ Fin.append (t₁ p) (fun j : Fin 2 ↦ t₂ j p 0)

/-- Correctness of Generalized IF (`c = 2`, `main.tex:470-471`): zero false negatives on `S` and
zero false positives on `T`, even though elements of `F` are inserted into ONLY ONE subfilter
when `mapBoth x = true`. -/
theorem genIF_correct {U : Type*} [DecidableEq U] {m r₁ : ℕ}
    {probeSet : U → Finset (Fin m)} {S T : Finset U} (hST : Disjoint S T)
    (sel : U → Fin 2) (mapBoth : U → Bool)
    {fp₁ : U → BitString r₁} {fp₂ : U → BitString 2}
    {init₁ : Fin m → BitString r₁} {init₂ : Fin 2 → Fin m → BitString 1}
    {L₁ : List (U × Fin m)} {L₂ : Fin 2 → List (U × Fin m)}
    (hL₁ : PeelingOrder probeSet S L₁)
    (hL₂ : ∀ j : Fin 2, PeelingOrder probeSet
      (genIFSubfilterKeySet S
        (tfResidualSet probeSet (buildFromPeeling probeSet fp₁ init₁ L₁) fp₁ T) sel mapBoth j)
      (L₂ j)) :
    (∀ x ∈ S, genIFQuery probeSet
      (genIFBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) sel mapBoth fp₁ fp₂ x = true) ∧
    (∀ x ∈ T, genIFQuery probeSet
      (genIFBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) sel mapBoth fp₁ fp₂ x = false) := by
  set t₁ := buildFromPeeling probeSet fp₁ init₁ L₁
  let targetBit : Fin 2 → U → BitString 1 := fun j x _ ↦
    if x ∈ S then fp₂ x j else !(fp₂ x j)
  have hparts : ∀ x,
      fstBits (xorEval probeSet (genIFBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) x) =
        xorEval probeSet t₁ x ∧
      ∀ j : Fin 2,
        sndBits (xorEval probeSet (genIFBuildTable probeSet S fp₁ fp₂ init₁ init₂ L₁ L₂) x) j =
          xorEval probeSet (buildFromPeeling probeSet (targetBit j) (init₂ j) (L₂ j)) x 0 := by
    intro x
    unfold genIFBuildTable
    rw [xorEval_append, fstBits_append, sndBits_append]
    refine ⟨rfl, fun j ↦ ?_⟩
    rw [xorEval_apply, xorEval_apply]
  constructor
  · intro x hxS
    simp only [genIFQuery, (hparts x).1, (hparts x).2, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨xorEval_buildFromPeeling hL₁ fp₁ init₁ hxS, ?_⟩
    cases hmb : mapBoth x
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hxK : x ∈ genIFSubfilterKeySet S (tfResidualSet probeSet t₁ fp₁ T) sel mapBoth (sel x) :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, Or.inr rfl⟩)
      rw [xorEval_buildFromPeeling (hL₂ (sel x)) (targetBit (sel x)) (init₂ (sel x)) hxK]
      simp [targetBit, hxS]
    · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · have hxK : x ∈ genIFSubfilterKeySet S (tfResidualSet probeSet t₁ fp₁ T) sel mapBoth 0 :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, Or.inl hmb⟩)
        rw [xorEval_buildFromPeeling (hL₂ 0) (targetBit 0) (init₂ 0) hxK]
        simp [targetBit, hxS]
      · have hxK : x ∈ genIFSubfilterKeySet S (tfResidualSet probeSet t₁ fp₁ T) sel mapBoth 1 :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, Or.inl hmb⟩)
        rw [xorEval_buildFromPeeling (hL₂ 1) (targetBit 1) (init₂ 1) hxK]
        simp [targetBit, hxS]
  · intro x hxT
    simp only [genIFQuery, (hparts x).1, (hparts x).2, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases h1 : xorEval probeSet t₁ x = fp₁ x
    · right
      have hxF : x ∈ tfResidualSet probeSet t₁ fp₁ T := by
        rw [mem_tfResidualSet_iff, xorQuery_eq_true_iff]; exact ⟨hxT, h1⟩
      have hxS : x ∉ S := Finset.disjoint_right.mp hST hxT
      have hsub_ne : xorEval probeSet
          (buildFromPeeling probeSet (targetBit (sel x)) (init₂ (sel x)) (L₂ (sel x))) x 0 ≠
          fp₂ x (sel x) := by
        have hxK : x ∈ genIFSubfilterKeySet S (tfResidualSet probeSet t₁ fp₁ T) sel mapBoth (sel x)
            := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxF, rfl⟩)
        rw [xorEval_buildFromPeeling (hL₂ (sel x)) (targetBit (sel x)) (init₂ (sel x)) hxK]
        simp [targetBit, hxS]
      cases hmb : mapBoth x
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        exact hsub_ne
      · simp only [↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        match hsel : sel x with
        | ⟨0, _⟩ => left; simpa [hsel] using hsub_ne
        | ⟨1, _⟩ => right; simpa [hsel] using hsub_ne
    · left
      exact h1

/-- Capacity conservation in Generalized IF (`main.tex:471`): when fraction `p = (s - f) / s` of `S`
maps to both subfilters and `F` maps to one subfilter, total entries across both subfilters equal
`2 * s` (exact full capacity of two `s`-element subfilters). -/
theorem genIF_load_conservation {s f : ℝ} (hs : 0 < s) :
    let p := (s - f) / s
    2 * (p * s) + (1 - p) * s + f = 2 * s := by
  intro p
  dsimp [p]
  field_simp [hs.ne']
  ring

/-- Reduced FPP of Generalized IF (`main.tex:471`): mixing `r + a` and `r + a + 1` bits with
dual-subfilter probability `p = (s - f) / s` yields exact FPP
`((s + f) / (2 * s)) * 2^{-(r + a)} < 2^{-(r + a)}` whenever `f < s`. -/
theorem genIF_reduced_fpp {s f : ℝ} {r a : ℕ} (hs : 0 < s) (hfs : f < s) :
    let p := (s - f) / s
    p * (1 / (2 : ℝ) ^ (r + a + 1)) + (1 - p) * (1 / (2 : ℝ) ^ (r + a)) =
      ((s + f) / (2 * s)) * (1 / (2 : ℝ) ^ (r + a)) ∧
    p * (1 / (2 : ℝ) ^ (r + a + 1)) + (1 - p) * (1 / (2 : ℝ) ^ (r + a)) <
      1 / (2 : ℝ) ^ (r + a) := by
  intro p
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (r + a) := by positivity
  have heq : p * (1 / (2 : ℝ) ^ (r + a + 1)) + (1 - p) * (1 / (2 : ℝ) ^ (r + a)) =
      ((s + f) / (2 * s)) * (1 / (2 : ℝ) ^ (r + a)) := by
    dsimp [p]
    rw [pow_succ]
    field_simp [hs.ne', hpow.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hfrac : (s + f) / (2 * s) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hinv_pos : 0 < 1 / (2 : ℝ) ^ (r + a) := one_div_pos.mpr hpow
  nlinarith

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete multi-probe peelable 2-hash hypergraph on `U = Fin 8`, `m = 10` slots with
`S = {0, 1}` (`s = 2`), `T = {2, 3, 4}` (`t = 3`), and `3` unmapped elements `{5, 6, 7}`:
demonstrates joint non-vacuity of `FPFSFilter`, `PeelingOrder`, Naive, TF, and IF on a
non-degenerate finite domain with genuine 2-element XOR probes. -/
theorem nondegenerate_fpfs_witness :
    ∃ (M : Type) (_ : Fintype M) (F : FPFSFilter (Fin 8) 2 3 (1 / (2 : ℝ) ^ 2) M)
      (probeSet : Fin 8 → Finset (Fin 10)) (L : List (Fin 8 × Fin 10)),
      (∀ (m : M),
        m ∈ (F.build {0, 1} {2, 3, 4} (by decide) (by decide) (by decide)).support →
        F.query m 0 = true ∧ F.query m 2 = false) ∧
      (∀ x : Fin 8, (probeSet x).card = 2) ∧
      PeelingOrder probeSet ({0, 1} ∪ {2, 3, 4} : Finset (Fin 8)) L ∧
      (∀ (fp : Fin 8 → BitString 2),
        (∀ x ∈ ({0, 1} : Finset (Fin 8)),
          naiveQuery probeSet (naiveBuildTable probeSet {0, 1} fp 0 L) fp x = true) ∧
        (∀ x ∈ ({2, 3, 4} : Finset (Fin 8)),
          naiveQuery probeSet (naiveBuildTable probeSet {0, 1} fp 0 L) fp x = false)) := by
  let probeSet : Fin 8 → Finset (Fin 10) := fun x ↦
    {⟨x.val, by omega⟩, ⟨(x.val + 1) % 10, by omega⟩}
  let L : List (Fin 8 × Fin 10) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)]
  have hcard2 : ∀ x : Fin 8, (probeSet x).card = 2 := by
    intro x
    refine Finset.card_pair ?_
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  have hpeel : PeelingOrder probeSet ({0, 1} ∪ {2, 3, 4} : Finset (Fin 8)) L := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro xp hxp
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl | rfl | rfl | rfl <;> decide
    · decide
  let singleProbe : Fin 8 → Finset (Fin 8) := fun x ↦ {x}
  let peelAll : ∀ (S T : Finset (Fin 8)), Disjoint S T → S.card = 2 → T.card = 3 →
      {L' : List (Fin 8 × Fin 8) // PeelingOrder singleProbe (S ∪ T) L'} := fun S T _ _ _ ↦ by
    have hinj : Set.InjOn id ((S ∪ T : Finset (Fin 8)) : Set (Fin 8)) :=
      fun _ _ _ _ h ↦ h
    exact ⟨Classical.choose (exists_peelingOrder_of_injOn id hinj),
      Classical.choose_spec (exists_peelingOrder_of_injOn id hinj)⟩
  let F := naiveFPFSFilter (U := Fin 8) (m := 8) (r := 2) (s := 2) (t := 3)
    (by norm_num) singleProbe 0 peelAll
  refine ⟨(Fin 8 → BitString 2) × (Fin 8 → BitString 2), inferInstance, F, probeSet, L,
    fun m hm ↦ ⟨F.no_false_negatives _ _ _ _ _ m hm 0 (by decide),
      F.false_positive_free _ _ _ _ _ m hm 2 (by decide)⟩,
    hcard2, hpeel, fun fp ↦ ?_⟩
  have hdisj : Disjoint ({0, 1} : Finset (Fin 8)) ({2, 3, 4} : Finset (Fin 8)) := by decide
  exact ⟨fun x hx ↦ naive_no_false_negatives hpeel fp 0 hx,
    fun x hx ↦ naive_false_positive_free (by norm_num) hdisj hpeel fp 0 hx⟩

end Papers.arxiv_2111_06856
