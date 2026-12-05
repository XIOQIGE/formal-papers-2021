module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.LieOperatorDefs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Word Combinatorics `X_{b, s}` and Taylor Expansion of `Ŝ_b` and `Φ_k`

Formalization of Step 1 (§2.2) and the Taylor-series / operator-evaluation parts of Step 2 (§2.3)
of D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset intervalIntegral

/-! ### 1. Word Sets `X_{b, s}` and Commutator Identities -/

/-- Set of `k`-element subsets of `Fin s`, encoding positions of `adHam (μ^{b_j})` in words of
length `s` filled otherwise with `adHam H₂`. -/
def wordIndexSet (k s : ℕ) : Finset (Finset (Fin s)) :=
  Finset.powersetCard k Finset.univ

/-- Membership characterization for `wordIndexSet`. -/
@[simp, grind =]
theorem mem_wordIndexSet_iff {k s : ℕ} {ι : Finset (Fin s)} :
    ι ∈ wordIndexSet k s ↔ ι.card = k := by
  simp [wordIndexSet]

/-- General word operator inserting `L 0, …, L (k - 1)` at the ordered positions of `ι` and `H`
at all complementary positions in `Fin s` (returning `0` when `ι.card ≠ k`). -/
noncomputable def wordOpGen {k s : ℕ}
    (H : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (L : Fin k → Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (ι : Finset (Fin s)) : Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  if ι.card = k then
    (List.ofFn fun p : Fin s ↦
      if p ∈ ι then
        if hk : (ι.filter (· < p)).card < k then
          L ⟨(ι.filter (· < p)).card, hk⟩
        else 0
      else H).prod
  else 0

/-- Definitional equation for `wordOpGen`. -/
theorem wordOpGen_def {k s : ℕ}
    (H : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (L : Fin k → Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (ι : Finset (Fin s)) :
    wordOpGen H L ι =
      if ι.card = k then
        (List.ofFn fun p : Fin s ↦
          if p ∈ ι then
            if hk : (ι.filter (· < p)).card < k then
              L ⟨(ι.filter (· < p)).card, hk⟩
            else 0
          else H).prod
      else 0 := by rfl

/-- Ordered word operator `χ ∈ X_{b, s}` placing `adHam (μ^{b_j})` at positions `ι` and
`adHam H₂` at all remaining positions of `Fin s`. -/
noncomputable def wordOp {k s : ℕ} (b : Fin k → ℕ × ℕ) (ι : Finset (Fin s)) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  wordOpGen (adHam H2) (fun j ↦ adHam (mu (b j))) ι

/-- Definitional equation for `wordOp`. -/
theorem wordOp_def {k s : ℕ} (b : Fin k → ℕ × ℕ) (ι : Finset (Fin s)) :
    wordOp b ι = wordOpGen (adHam H2) (fun j ↦ adHam (mu (b j))) ι := by rfl

/-- Empty-subset word operator `wordOp b ∅` (for `k = 0`) equals `(adHam H₂) ^ s`. -/
@[simp]
theorem wordOp_empty {s : ℕ} (b : Fin 0 → ℕ × ℕ) :
    wordOp b (∅ : Finset (Fin s)) = (adHam H2) ^ s := by
  rw [wordOp_def, wordOpGen_def]
  simp

/-- Commutator-moving identity `adHam H₂ * (h^[s] L) = (h^[s] L) * adHam H₂ + h^[s + 1] L`. -/
theorem adHam_H2_mul_iterate_adH2Comm
    (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) (s : ℕ) :
    adHam H2 * (adH2Comm^[s] L) = (adH2Comm^[s] L) * adHam H2 + adH2Comm^[s + 1] L := by
  rw [Function.iterate_succ_apply', adH2Comm_def]
  abel

private lemma adH2Comm_smul (c : ℂ) (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    adH2Comm (c • L) = c • adH2Comm L := by
  rw [adH2Comm_def, adH2Comm_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Eigenrelation `h^[s] (adHam (μ^β)) = λ_β^s • adHam (μ^β)` for the commutator action. -/
theorem iterate_adH2Comm_adHam_mu (β : ℕ × ℕ) (s : ℕ) :
    adH2Comm^[s] (adHam (mu β)) = (eigenvalue β ^ s) • adHam (mu β) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, adH2Comm_smul, adH2Comm_def,
      comm_adHam_H2_adHam_mu, smul_smul, pow_succ', mul_comm]

private lemma pow_adHam_H2_mul_eq_sum
    (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) (p : ℕ) :
    (adHam H2) ^ p * L =
      ∑ a ∈ Finset.range (p + 1),
        (Nat.choose p a : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p - a)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep :
        (∑ a ∈ Finset.range (p + 1),
          adHam H2 * ((Nat.choose p a : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p - a)))) =
        (∑ a ∈ Finset.range (p + 1),
          (Nat.choose p a : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p + 1 - a))) +
        (∑ a ∈ Finset.range (p + 1),
          (Nat.choose p a : ℂ) • (adH2Comm^[a + 1] L * (adHam H2) ^ (p - a))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [mul_smul_comm, ← mul_assoc, adHam_H2_mul_iterate_adH2Comm, add_mul,
        mul_assoc, ← pow_succ', show p - a + 1 = p + 1 - a by lia, smul_add]
    rw [hstep]
    have hshift :
        (∑ a ∈ Finset.range (p + 1),
          (Nat.choose p a : ℂ) • (adH2Comm^[a + 1] L * (adHam H2) ^ (p - a))) =
        ∑ a ∈ Finset.Ico 1 (p + 2),
          (Nat.choose p (a - 1) : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p + 1 - a)) := by
      refine Finset.sum_bij (fun a _ ↦ a + 1)
        (fun a ha ↦ Finset.mem_Ico.mpr ⟨by lia, by have := Finset.mem_range.mp ha; lia⟩)
        (fun _ _ _ _ h ↦ by lia)
        (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hb; lia),
          by have := Finset.mem_Ico.mp hb; lia⟩)
        (fun a _ ↦ by simp)
    rw [hshift]
    have hr0 : Finset.range (p + 2) = insert 0 (Finset.Ico 1 (p + 2)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    have hr1 : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia
    have hIco : Finset.Ico 1 (p + 2) = insert (p + 1) (Finset.Ico 1 (p + 1)) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [hr0, Finset.sum_insert (by simp), hr1, Finset.sum_insert (by simp),
      hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, show p + 1 - 1 = p by lia]
    have hmid :
        (∑ a ∈ Finset.Ico 1 (p + 1),
          (Nat.choose p a : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p + 1 - a))) +
        (∑ a ∈ Finset.Ico 1 (p + 1),
          (Nat.choose p (a - 1) : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p + 1 - a))) =
        ∑ a ∈ Finset.Ico 1 (p + 1),
          (Nat.choose (p + 1) a : ℂ) • (adH2Comm^[a] L * (adHam H2) ^ (p + 1 - a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by lia⟩
      rw [← add_smul, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    rw [← hmid]
    abel

private lemma hockey_stick_choose (M m : ℕ) :
    ∑ b ∈ Finset.range (m + 1), Nat.choose (M + b) M = Nat.choose (M + m + 1) (M + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show M + (m + 1) = M + m + 1 by lia,
      show M + m + 1 + 1 = (M + m + 1) + 1 by lia, add_comm, ← Nat.choose_succ_succ']

private lemma list_ofFn_take_drop {α : Type*} {s : ℕ} (f : Fin s → α) (r : ℕ) (hr : r < s) :
    List.ofFn f =
      (List.ofFn fun p : Fin r ↦ f ⟨p.1, by lia⟩) ++
        [f ⟨r, hr⟩] ++
        (List.ofFn fun q : Fin (s - 1 - r) ↦ f ⟨r + 1 + q.1, by lia⟩) := by
  refine List.ext_getElem ?_ ?_
  · simp; lia
  · intro i hi1 _
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_append, List.length_append, List.length_ofFn, List.length_singleton,
      List.getElem_ofFn, List.getElem_singleton]
    split_ifs with h1 h2
    · rfl
    · have hir : i = r := by lia
      subst hir; rfl
    · congr 1; ext; lia

private lemma wordOpGen_split_max {k s : ℕ}
    (H : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (L : Fin (k + 1) → Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    {ι : Finset (Fin s)} (hι : ι.card = k + 1) (r : ℕ) (hrs : r < s)
    (hr_mem : (⟨r, hrs⟩ : Fin s) ∈ ι)
    (hr_max : ∀ q ∈ ι, q ≤ (⟨r, hrs⟩ : Fin s)) :
    let ι' : Finset (Fin r) := Finset.univ.filter fun p : Fin r ↦ ⟨p.1, by lia⟩ ∈ ι
    wordOpGen H L ι =
      wordOpGen H (Fin.init L) ι' * L (Fin.last k) * H ^ (s - 1 - r) := by
  intro ι'
  let rFin : Fin s := ⟨r, hrs⟩
  have hι'_card : ι'.card = k := by
    have hbij : ι'.card = (ι.erase rFin).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, by lia⟩)
        (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
      · have hp' : ⟨p.1, by lia⟩ ∈ ι := (Finset.mem_filter.mp hp).2
        refine Finset.mem_erase.mpr ⟨Fin.ne_of_lt (by simp [rFin, Fin.lt_def]), hp'⟩
      · obtain ⟨hqne, hqι⟩ := Finset.mem_erase.mp hq
        have hqle : q ≤ rFin := hr_max q hqι
        have hqlt : q.1 < r := lt_of_le_of_ne hqle (Fin.val_ne_of_ne hqne)
        exact ⟨⟨q.1, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqι⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem hr_mem, hι, Nat.add_sub_cancel]
  rw [wordOpGen_def, ite_eq_left_iff.mpr (fun h ↦ absurd hι h)]
  rw [list_ofFn_take_drop _ r hrs, List.prod_append, List.prod_append, List.prod_singleton]
  have hmid :
      (if rFin ∈ ι then
        if hk : (ι.filter (· < rFin)).card < k + 1 then
          L ⟨(ι.filter (· < rFin)).card, hk⟩
        else 0
      else H) = L (Fin.last k) := by
    have hfilt : ι.filter (· < rFin) = ι.erase rFin := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqr⟩
        exact ⟨Fin.ne_of_lt hqr, hq⟩
      · rintro ⟨hqne, hq⟩
        exact ⟨hq, lt_of_le_of_ne (hr_max q hq) hqne⟩
    have hcard : (ι.filter (· < rFin)).card = k := by
      rw [hfilt, Finset.card_erase_of_mem hr_mem, hι, Nat.add_sub_cancel]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_mem h)]
    have hk : (ι.filter (· < rFin)).card < k + 1 := by lia
    split_ifs
    congr 1; ext; exact hcard
  have htail :
      (List.ofFn fun q : Fin (s - 1 - r) ↦
        if ⟨r + 1 + q.1, by lia⟩ ∈ ι then
          if hk : (ι.filter (· < ⟨r + 1 + q.1, by lia⟩)).card < k + 1 then
            L ⟨(ι.filter (· < ⟨r + 1 + q.1, by lia⟩)).card, hk⟩
          else 0
        else H).prod = H ^ (s - 1 - r) := by
    have hfn : (fun q : Fin (s - 1 - r) ↦
        if ⟨r + 1 + q.1, by lia⟩ ∈ ι then
          if hk : (ι.filter (· < ⟨r + 1 + q.1, by lia⟩)).card < k + 1 then
            L ⟨(ι.filter (· < ⟨r + 1 + q.1, by lia⟩)).card, hk⟩
          else 0
        else H) = fun _ ↦ H := by
      funext q
      have hnot : (⟨r + 1 + q.1, by lia⟩ : Fin s) ∉ ι := by
        intro hmem
        have hle := hr_max _ hmem
        change r + 1 + q.1 ≤ r at hle
        lia
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    rw [hfn, List.ofFn_const, List.prod_replicate]
  have hhead :
      (List.ofFn fun p : Fin r ↦
        if ⟨p.1, by lia⟩ ∈ ι then
          if hk : (ι.filter (· < ⟨p.1, by lia⟩)).card < k + 1 then
            L ⟨(ι.filter (· < ⟨p.1, by lia⟩)).card, hk⟩
          else 0
        else H).prod = wordOpGen H (Fin.init L) ι' := by
    rw [wordOpGen_def, ite_eq_left_iff.mpr (fun h ↦ absurd hι'_card h)]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    set p : Fin r := ⟨i, hi1⟩
    have hpmem : (⟨p.1, by lia⟩ : Fin s) ∈ ι ↔ p ∈ ι' := by simp [ι']
    by_cases hp : p ∈ ι'
    · have hp' : (⟨p.1, by lia⟩ : Fin s) ∈ ι := hpmem.mpr hp
      have hcard_eq : (ι.filter (· < ⟨p.1, by lia⟩)).card = (ι'.filter (· < p)).card := by
        refine Finset.card_bij (fun q _ ↦ ⟨q.1, by
          have := (Finset.mem_filter.mp ‹_›).2
          change q.1 < p.1 at this
          lia⟩) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
        · obtain ⟨hqι, hqp⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqι⟩, hqp⟩
        · obtain ⟨hqι', hqp⟩ := Finset.mem_filter.mp hq
          exact ⟨⟨q.1, by lia⟩, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hqι').2, hqp⟩, rfl⟩
      have hlt_k : (ι'.filter (· < p)).card < k := by
        rw [← hι'_card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ by
            have hmem_f : p ∈ ι'.filter (· < p) := by rw [heq]; exact hp
            exact lt_irrefl p (Finset.mem_filter.mp hmem_f).2⟩)
      have hlt_k1 : (ι.filter (· < ⟨p.1, by lia⟩)).card < k + 1 := by
        rw [hcard_eq]; lia
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      split_ifs with h1
      · simp only [Fin.init]
        exact congrArg L (Fin.ext hcard_eq)
      · exact absurd hlt_k1 h1
    · have hp' : (⟨p.1, by lia⟩ : Fin s) ∉ ι := fun h ↦ hp (hpmem.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  rw [hhead, hmid, htail]

private def liftEmb (r s : ℕ) (hrs : r ≤ s) : Fin r ↪ Fin s :=
  ⟨fun p ↦ ⟨p.1, by lia⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private lemma liftEmb_ne {r s : ℕ} (hrs : r < s) (p : Fin r) :
    liftEmb r s hrs.le p ≠ ⟨r, hrs⟩ := by
  intro h
  have hv : (liftEmb r s hrs.le p).1 = r := congrArg Fin.val h
  change p.1 = r at hv
  have hp : p.1 < r := p.2
  lia

private def insertLiftEmb (r s : ℕ) (hrs : r < s) : Finset (Fin r) ↪ Finset (Fin s) :=
  ⟨fun ι' ↦ insert ⟨r, hrs⟩ (ι'.map (liftEmb r s hrs.le)),
    fun ι₁ ι₂ h ↦ by
      ext p
      have hmem := Finset.ext_iff.mp h (liftEmb r s hrs.le p)
      have hpne := liftEmb_ne hrs p
      simpa [Finset.mem_insert, hpne, Finset.mem_map] using hmem⟩

private lemma max'_insertLiftEmb {r s : ℕ} (hrs : r < s) (ι' : Finset (Fin r)) :
    (insertLiftEmb r s hrs ι').max' (Finset.insert_nonempty _ _) = ⟨r, hrs⟩ := by
  refine le_antisymm (Finset.max'_le _ _ _ fun q hq ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  simp only [insertLiftEmb, Function.Embedding.coeFn_mk, Finset.mem_insert,
    Finset.mem_map, liftEmb] at hq
  rcases hq with rfl | ⟨p, _, rfl⟩
  · exact le_rfl
  · exact le_of_lt p.2

private lemma sum_wordIndexSet_succ {k s : ℕ}
    (H : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (L : Fin (k + 1) → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    ∑ ι ∈ wordIndexSet (k + 1) s, wordOpGen H L ι =
      ∑ r ∈ Finset.Icc k (s - 1),
        (if r < s then
          (∑ ι' ∈ wordIndexSet k r, wordOpGen H (Fin.init L) ι') *
            L (Fin.last k) * H ^ (s - 1 - r)
        else 0) := by
  by_cases hks : k + 1 ≤ s
  · have hpart : wordIndexSet (k + 1) s =
        (Finset.Icc k (s - 1)).attach.biUnion fun r ↦
          (wordIndexSet k r.1).map
            (insertLiftEmb r.1 s (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp r.2).2 (by lia))) := by
      ext ι
      simp only [mem_wordIndexSet_iff, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc]
      constructor
      · intro hι
        have hne : ι.Nonempty := Finset.card_pos.mp (by lia)
        let r := ι.max' hne
        have hι'_card : (Finset.univ.filter fun p : Fin r.1 ↦ ⟨p.1, by lia⟩ ∈ ι).card = k := by
          have hbij : (Finset.univ.filter fun p : Fin r.1 ↦ ⟨p.1, by lia⟩ ∈ ι).card =
              (ι.erase r).card := by
            refine Finset.card_bij (fun p _ ↦ ⟨p.1, by lia⟩) (fun p hp ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
            · exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt p.2, (Finset.mem_filter.mp hp).2⟩
            · obtain ⟨hqne, hqι⟩ := Finset.mem_erase.mp hq
              have hqlt : q.1 < r.1 :=
                lt_of_le_of_ne (Finset.le_max' ι q hqι) (Fin.val_ne_of_ne hqne)
              exact ⟨⟨q.1, hqlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqι⟩, rfl⟩
          rw [hbij, Finset.card_erase_of_mem (Finset.max'_mem ι hne), hι, Nat.add_sub_cancel]
        have hr_ge : k ≤ r.1 := by
          rw [← hι'_card]
          exact le_trans (Finset.card_le_univ _) (by simp)
        refine ⟨r.1, ⟨hr_ge, by have := r.2; lia⟩, ?_⟩
        rw [Finset.mem_map]
        refine ⟨Finset.univ.filter fun p : Fin r.1 ↦ ⟨p.1, by lia⟩ ∈ ι,
          mem_wordIndexSet_iff.mpr hι'_card, ?_⟩
        ext q
        simp only [insertLiftEmb, Function.Embedding.coeFn_mk, Finset.mem_insert,
          Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, liftEmb]
        constructor
        · rintro (hq | ⟨p, hp, hpq⟩)
          · have : q = r := Fin.ext hq
            rw [this]
            exact Finset.max'_mem ι hne
          · have : q = ⟨p.1, by lia⟩ := Fin.ext hpq.symm
            rwa [this]
        · intro hq
          by_cases hqr : q = r
          · left; exact congrArg Fin.val hqr
          · right
            have hqlt : q.1 < r.1 :=
              lt_of_le_of_ne (Finset.le_max' ι q hq) (Fin.val_ne_of_ne hqr)
            exact ⟨⟨q.1, hqlt⟩, hq, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, hmem⟩
        rw [Finset.mem_map] at hmem
        obtain ⟨ι', hι', rfl⟩ := hmem
        rw [mem_wordIndexSet_iff] at hι'
        have hrs : r < s := by lia
        have hnot : (⟨r, hrs⟩ : Fin s) ∉ ι'.map (liftEmb r s hrs.le) := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro p _; exact liftEmb_ne hrs p
        change (insert ⟨r, hrs⟩ (ι'.map (liftEmb r s hrs.le))).card = k + 1
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hι']
    rw [hpart, Finset.sum_biUnion]
    · rw [← Finset.sum_attach (Finset.Icc k (s - 1)) fun r ↦
          (if r < s then
            (∑ ι' ∈ wordIndexSet k r, wordOpGen H (Fin.init L) ι') *
              L (Fin.last k) * H ^ (s - 1 - r)
          else 0)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrs : r.1 < s := by have := (Finset.mem_Icc.mp r.2).2; lia
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrs h), Finset.sum_map,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ι' hι' ↦ ?_
      rw [mem_wordIndexSet_iff] at hι'
      let ι : Finset (Fin s) :=
        insertLiftEmb r.1 s (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp r.2).2 (by lia)) ι'
      have hnot : (⟨r.1, hrs⟩ : Fin s) ∉ ι'.map (liftEmb r.1 s hrs.le) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro p _; exact liftEmb_ne hrs p
      have hι_card : ι.card = k + 1 := by
        change (insert ⟨r.1, hrs⟩ (ι'.map (liftEmb r.1 s hrs.le))).card = k + 1
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hι']
      have hr_mem : (⟨r.1, hrs⟩ : Fin s) ∈ ι := Finset.mem_insert_self _ _
      have hr_max : ∀ q ∈ ι, q ≤ (⟨r.1, hrs⟩ : Fin s) := fun q hq ↦
        (max'_insertLiftEmb hrs ι') ▸ Finset.le_max' ι q hq
      have hsplit := wordOpGen_split_max H L hι_card r.1 hrs hr_mem hr_max
      have hsub :
          (Finset.univ.filter fun p : Fin r.1 ↦ ⟨p.1, by lia⟩ ∈ ι) = ι' := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ι, insertLiftEmb,
          Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_map, liftEmb, Fin.ext_iff]
        constructor
        · rintro (hp | ⟨q, hq, hqp⟩)
          · exact absurd hp (ne_of_lt p.2)
          · have : p = q := Fin.ext hqp.symm
            rwa [this]
        · intro hp; right; exact ⟨p, hp, rfl⟩
      rw [hsplit, hsub]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ι h1m h2m
      obtain ⟨ι₁, _, rfl⟩ := Finset.mem_map.mp h1m
      obtain ⟨ι₂, _, h2eq⟩ := Finset.mem_map.mp h2m
      have hr₁s : r₁.1 < s := by have := (Finset.mem_Icc.mp r₁.2).2; lia
      have hr₂s : r₂.1 < s := by have := (Finset.mem_Icc.mp r₂.2).2; lia
      have hmax1 :
          (insertLiftEmb r₁.1 s
              (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp r₁.2).2 (by lia)) ι₁).max'
            (Finset.insert_nonempty _ _) = ⟨r₁.1, hr₁s⟩ :=
        max'_insertLiftEmb hr₁s ι₁
      have hmax2 :
          (insertLiftEmb r₂.1 s
              (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp r₂.2).2 (by lia)) ι₂).max'
            (Finset.insert_nonempty _ _) = ⟨r₂.1, hr₂s⟩ :=
        max'_insertLiftEmb hr₂s ι₂
      have hmax_eq : (⟨r₁.1, hr₁s⟩ : Fin s) = ⟨r₂.1, hr₂s⟩ := by
        rw [← hmax1]; conv_rhs => rw [← hmax2]
        congr 1; exact h2eq.symm
      exact hne (Subtype.ext (Fin.mk.inj hmax_eq))
  · have hemp : wordIndexSet (k + 1) s = ∅ := by
      ext ι
      simp only [mem_wordIndexSet_iff, Finset.notMem_empty, iff_false]
      intro hcard
      have := hcard ▸ Finset.card_le_univ ι
      simp at this; lia
    rw [hemp, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrs : ¬ r < s := by have := (Finset.mem_Icc.mp hr).1; lia
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs)]

private def alphaBox (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j ≤ m

private lemma mem_alphaBox_iff {k m : ℕ} {α : Fin k → ℕ} :
    α ∈ alphaBox k m ↔ ∑ j, α j ≤ m := by
  simp only [alphaBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  lia

private lemma sum_wordOpGen_eq (k s : ℕ) (hks : k ≤ s)
    (L : Fin k → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    ((s.factorial : ℂ)⁻¹) • ∑ ι ∈ wordIndexSet k s, wordOpGen (adHam H2) L ι =
      ∑ α ∈ alphaBox k (s - k),
        (((simplexDenom α : ℂ) * ((s - k - ∑ j, α j).factorial : ℂ))⁻¹) •
          ((List.ofFn fun j ↦ adH2Comm^[α j] (L j)).prod * (adHam H2) ^ (s - k - ∑ j, α j)) := by
  induction k generalizing s with
  | zero =>
    have hset : wordIndexSet 0 s = {∅} := by
      ext ι; simp [mem_wordIndexSet_iff, Finset.card_eq_zero]
    have hbox : alphaBox 0 (s - 0) = {fun _ ↦ 0} := by
      ext α; simp [mem_alphaBox_iff, Subsingleton.elim α (fun _ ↦ 0)]
    rw [hset, hbox, Finset.sum_singleton, Finset.sum_singleton, wordOpGen_def]
    simp [simplexDenom_zero]
  | succ k ih =>
    rw [sum_wordIndexSet_succ]
    have hs_pos : 1 ≤ s := by lia
    have ih_r : ∀ r ∈ Finset.Icc k (s - 1),
        (∑ ι' ∈ wordIndexSet k r, wordOpGen (adHam H2) (Fin.init L) ι') =
          (r.factorial : ℂ) • ∑ α ∈ alphaBox k (r - k),
            (((simplexDenom α : ℂ) * ((r - k - ∑ j, α j).factorial : ℂ))⁻¹) •
              ((List.ofFn fun j ↦ adH2Comm^[α j] (Fin.init L j)).prod *
                (adHam H2) ^ (r - k - ∑ j, α j)) := by
      intro r hr
      have hkr : k ≤ r := (Finset.mem_Icc.mp hr).1
      have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [← ih r hkr (Fin.init L), smul_smul, mul_inv_cancel₀ hfac, one_smul]
    have hrewrite :
        ∑ r ∈ Finset.Icc k (s - 1),
          (if r < s then
            (∑ ι' ∈ wordIndexSet k r, wordOpGen (adHam H2) (Fin.init L) ι') *
              L (Fin.last k) * (adHam H2) ^ (s - 1 - r)
          else 0) =
        ∑ r ∈ Finset.Icc k (s - 1),
          ∑ α ∈ alphaBox k (r - k),
            ∑ a ∈ Finset.range (r - k - ∑ j, α j + 1),
              ((r.factorial : ℂ) *
                ((simplexDenom α : ℂ) * (a.factorial : ℂ) *
                  ((r - k - ∑ j, α j - a).factorial : ℂ))⁻¹) •
                ((List.ofFn fun j ↦ adH2Comm^[α j] (Fin.init L j)).prod *
                  adH2Comm^[a] (L (Fin.last k)) *
                  (adHam H2) ^ (s - (k + 1) - (∑ j, α j + a))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrs : r < s := by have := (Finset.mem_Icc.mp hr).2; lia
      have hkr : k ≤ r := (Finset.mem_Icc.mp hr).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrs h), ih_r r hr, smul_mul_assoc, smul_mul_assoc,
        Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα_le : ∑ j, α j ≤ r - k := mem_alphaBox_iff.mp hα
      set p := r - k - ∑ j, α j
      rw [smul_mul_assoc, smul_mul_assoc, mul_assoc _ ((adHam H2) ^ p),
        pow_adHam_H2_mul_eq_sum (L (Fin.last k)) p, Finset.mul_sum, Finset.sum_mul,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
      have hpow : (adHam H2) ^ (p - a) * (adHam H2) ^ (s - 1 - r) =
          (adHam H2) ^ (s - (k + 1) - (∑ j, α j + a)) := by
        rw [← pow_add]; congr 1; lia
      have hmul_assoc :
          (List.ofFn fun j ↦ adH2Comm^[α j] (Fin.init L j)).prod *
            (adH2Comm^[a] (L (Fin.last k)) * (adHam H2) ^ (p - a)) *
            (adHam H2) ^ (s - 1 - r) =
          (List.ofFn fun j ↦ adH2Comm^[α j] (Fin.init L j)).prod *
            adH2Comm^[a] (L (Fin.last k)) * (adHam H2) ^ (s - (k + 1) - (∑ j, α j + a)) := by
        simp only [mul_assoc, hpow]
      rw [hmul_assoc]
      congr 1
      have hpf : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have haf : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hpaf : ((p - a).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - a))
      have hcho : (Nat.choose p a : ℂ) =
          (p.factorial : ℂ) / ((a.factorial : ℂ) * ((p - a).factorial : ℂ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hap
        have hcast : ((Nat.choose p a * a.factorial * (p - a).factorial : ℕ) : ℂ) =
            (p.factorial : ℂ) := by exact_mod_cast hnat
        push_cast at hcast
        field_simp [haf, hpaf]
        linear_combination hcast
      rw [hcho]
      field_simp [hpf, haf, hpaf]
    rw [hrewrite]
    have hsf : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    let term : ℕ → (Fin k → ℕ) → ℕ → Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
      fun r α a ↦
        ((r.factorial : ℂ) *
          ((simplexDenom α : ℂ) * (a.factorial : ℂ) *
            ((r - k - ∑ j, α j - a).factorial : ℂ))⁻¹) •
          ((List.ofFn fun j ↦ adH2Comm^[α j] (Fin.init L j)).prod *
            adH2Comm^[a] (L (Fin.last k)) *
            (adHam H2) ^ (s - (k + 1) - (∑ j, α j + a)))
    have hswap :
        (∑ r ∈ Finset.Icc k (s - 1),
          ∑ α ∈ alphaBox k (r - k),
            ∑ a ∈ Finset.range (r - k - ∑ j, α j + 1), term r α a) =
        ∑ β ∈ alphaBox (k + 1) (s - (k + 1)),
          ∑ r ∈ Finset.Icc (k + ∑ j, β j) (s - 1), term r (Fin.init β) (β (Fin.last k)) := by
      have h1 :
          (∑ r ∈ Finset.Icc k (s - 1),
            ∑ α ∈ alphaBox k (r - k),
              ∑ a ∈ Finset.range (r - k - ∑ j, α j + 1), term r α a) =
          ∑ r ∈ Finset.Icc k (s - 1),
            ∑ β ∈ alphaBox (k + 1) (r - k), term r (Fin.init β) (β (Fin.last k)) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2)
          (fun p hmem ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun β hβ ↦ ?_)
          (fun p _ ↦ by simp [Fin.init_snoc, Fin.snoc_last])
        · obtain ⟨hα, ha⟩ := Finset.mem_sigma.mp hmem
          have hαle := mem_alphaBox_iff.mp hα
          have hale := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [mem_alphaBox_iff, Fin.sum_univ_castSucc, Fin.snoc_last]
          simp only [Fin.snoc_castSucc]; lia
        · have heq' : (Fin.snoc p₁.1 p₁.2 : Fin (k + 1) → ℕ) = Fin.snoc p₂.1 p₂.2 := heq
          have hinit : p₁.1 = p₂.1 := by
            funext j
            have := congrFun heq' j.castSucc
            simpa [Fin.snoc_castSucc] using this
          have hlast : p₁.2 = p₂.2 := by
            have := congrFun heq' (Fin.last k)
            simpa [Fin.snoc_last] using this
          exact Sigma.ext hinit (heq_of_eq hlast)
        · refine ⟨⟨Fin.init β, β (Fin.last k)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
          · have hβle := mem_alphaBox_iff.mp hβ
            rw [mem_alphaBox_iff]
            have hsum : ∑ j, Fin.init β j + β (Fin.last k) = ∑ j, β j := by
              rw [Fin.sum_univ_castSucc]; rfl
            lia
          · rw [Finset.mem_range]
            have hβle := mem_alphaBox_iff.mp hβ
            have hsum : ∑ j, Fin.init β j + β (Fin.last k) = ∑ j, β j := by
              rw [Fin.sum_univ_castSucc]; rfl
            lia
          · exact Fin.snoc_init_self β
      rw [h1]
      have h2 :
          (∑ r ∈ Finset.Icc k (s - 1),
            ∑ β ∈ alphaBox (k + 1) (r - k), term r (Fin.init β) (β (Fin.last k))) =
          ∑ r ∈ Finset.Icc k (s - 1),
            ∑ β ∈ alphaBox (k + 1) (s - (k + 1)),
              if k + ∑ j, β j ≤ r then term r (Fin.init β) (β (Fin.last k)) else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrs : r ≤ s - 1 := (Finset.mem_Icc.mp hr).2
        have hkr : k ≤ r := (Finset.mem_Icc.mp hr).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext β
        simp only [Finset.mem_filter, mem_alphaBox_iff]
        constructor <;> intro h <;> lia
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hβle := mem_alphaBox_iff.mp hβ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      lia
    change ((s.factorial : ℂ)⁻¹) •
        (∑ r ∈ Finset.Icc k (s - 1),
          ∑ α ∈ alphaBox k (r - k),
            ∑ a ∈ Finset.range (r - k - ∑ j, α j + 1), term r α a) = _
    rw [hswap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβle : ∑ j, β j ≤ s - (k + 1) := mem_alphaBox_iff.mp hβ
    have hsum_split : ∑ j, Fin.init β j + β (Fin.last k) = ∑ j, β j := by
      rw [Fin.sum_univ_castSucc]; rfl
    set M : ℕ := k + ∑ j, β j
    set m : ℕ := s - (k + 1) - ∑ j, β j
    have hMs : M + m + 1 = s := by lia
    have hop :
        (List.ofFn fun j ↦ adH2Comm^[Fin.init β j] (Fin.init L j)).prod *
          adH2Comm^[β (Fin.last k)] (L (Fin.last k)) =
        (List.ofFn fun j : Fin (k + 1) ↦ adH2Comm^[β j] (L j)).prod := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      rfl
    have hsum_r :
        ∑ r ∈ Finset.Icc M (s - 1), term r (Fin.init β) (β (Fin.last k)) =
          (∑ b ∈ Finset.range (m + 1),
            (((M + b).factorial : ℂ) * ((b.factorial : ℂ)⁻¹) *
              ((simplexDenom (Fin.init β) : ℂ) * ((β (Fin.last k)).factorial : ℂ))⁻¹)) •
            ((List.ofFn fun j : Fin (k + 1) ↦ adH2Comm^[β j] (L j)).prod *
              (adHam H2) ^ m) := by
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun r _ ↦ r - M)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; lia))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; lia)
        (fun b hb ↦ ⟨M + b, Finset.mem_Icc.mpr ⟨by lia, by
          have := Finset.mem_range.mp hb; lia⟩, by lia⟩)
        (fun r hr ↦ ?_)
      have hMr : M ≤ r := (Finset.mem_Icc.mp hr).1
      have hrsub : r - M = r - k - ∑ j, Fin.init β j - β (Fin.last k) := by lia
      have hsum_m : s - (k + 1) - (∑ j, Fin.init β j + β (Fin.last k)) = m := by lia
      dsimp only [term]
      rw [← hsum_m, hop, ← hrsub, show M + (r - M) = r by lia]
      congr 1
      have h1 : (simplexDenom (Fin.init β) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (simplexDenom_pos _).ne'
      have h2 : ((β (Fin.last k)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (((r - M).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2, h3]
    rw [hsum_r, smul_smul]
    congr 1
    have hcoeff_sum :
        (∑ b ∈ Finset.range (m + 1),
          ((M + b).factorial : ℂ) * ((b.factorial : ℂ)⁻¹) *
            ((simplexDenom (Fin.init β) : ℂ) * ((β (Fin.last k)).factorial : ℂ))⁻¹) =
        ((M.factorial : ℂ) * (Nat.choose (M + m + 1) (M + 1) : ℂ)) *
          ((simplexDenom (Fin.init β) : ℂ) * ((β (Fin.last k)).factorial : ℂ))⁻¹ := by
      rw [← Finset.sum_mul]
      congr 1
      have hcho_term : ∀ b ∈ Finset.range (m + 1),
          ((M + b).factorial : ℂ) * ((b.factorial : ℂ)⁻¹) =
            (M.factorial : ℂ) * (Nat.choose (M + b) M : ℂ) := fun b _ ↦ by
        have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right M b)
        have hcast : ((Nat.choose (M + b) M * M.factorial * b.factorial : ℕ) : ℂ) =
            ((M + b).factorial : ℂ) := by
          simpa [Nat.add_sub_cancel_left] using congrArg (Nat.cast : ℕ → ℂ) hnat
        have hbf : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
        push_cast at hcast
        field_simp [hbf]
        linear_combination hcast.symm
      rw [Finset.sum_congr rfl hcho_term, ← Finset.mul_sum]
      congr 1
      exact_mod_cast hockey_stick_choose M m
    rw [hcoeff_sum]
    have hs_cho : ((M.factorial : ℂ) * (Nat.choose (M + m + 1) (M + 1) : ℂ)) =
        (s.factorial : ℂ) / (((M + 1 : ℕ) : ℂ) * (m.factorial : ℂ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show M + 1 ≤ M + m + 1 by lia)
      have hsub : M + m + 1 - (M + 1) = m := by lia
      rw [hsub, Nat.factorial_succ] at hnat
      have hnat' : Nat.choose (M + m + 1) (M + 1) * ((M + 1) * M.factorial) * m.factorial =
          s.factorial := by
        simpa [hMs] using hnat
      have hcast : ((Nat.choose (M + m + 1) (M + 1) : ℂ) *
          (((M + 1 : ℕ) : ℂ) * (M.factorial : ℂ)) * (m.factorial : ℂ)) = (s.factorial : ℂ) := by
        exact_mod_cast hnat'
      have hM1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hM1, hmf]
      linear_combination hcast
    have hdenom : simplexDenom β =
        simplexDenom (Fin.init β) * ((β (Fin.last k)).factorial * (M + 1)) := by
      have hsn := simplexDenom_snoc (Fin.init β) (β (Fin.last k))
      rw [Fin.snoc_init_self] at hsn
      rw [hsn]
      congr 2; lia
    have h1 : (simplexDenom (Fin.init β) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (simplexDenom_pos _).ne'
    have h2 : ((β (Fin.last k)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hM1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hs_cho, hdenom]
    push_cast
    field_simp [hsf, h1, h2, hM1, hmf]

private lemma adHam_H2_pow_apply_mu (γ : ℕ × ℕ) (m : ℕ) :
    ((adHam H2) ^ m) (mu γ) = (eigenvalue γ ^ m) • mu γ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      adHam_H2_apply_mu, smul_smul, mul_comm, pow_succ']

private lemma adHamMuProd_apply_mu_eigenvalue_mul {k : ℕ} (b : Fin k → ℕ × ℕ) (γ : ℕ × ℕ) :
    ∃ c : ℂ, ∃ δ : ℕ × ℕ,
      adHamMuProd b (mu γ) = c • mu δ ∧
        (c = 0 ∨
          (δ.1 : ℤ) - (δ.2 : ℤ) =
            ((γ.1 : ℤ) - (γ.2 : ℤ)) + ∑ j : Fin k, (((b j).1 : ℤ) - ((b j).2 : ℤ))) := by
  induction k with
  | zero =>
    refine ⟨1, γ, ?_, Or.inr (by simp)⟩
    rw [adHamMuProd_zero, one_smul]
    rfl
  | succ k ih =>
    obtain ⟨c, δ, hrec, hc⟩ := ih (fun j ↦ b j.succ)
    rw [adHamMuProd_succ, mul_apply_eq_comp, hrec, map_smul, adHam_apply,
      poissonBracket_mu, smul_smul]
    refine ⟨c * (Complex.I * (((b 0).2 : ℂ) * (δ.1 : ℂ) - ((b 0).1 : ℂ) * (δ.2 : ℂ))),
      ((b 0).1 + δ.1 - 1, (b 0).2 + δ.2 - 1), rfl, ?_⟩
    rcases hc with rfl | hdiff
    · left; simp
    · by_cases h1 : 1 ≤ (b 0).1 + δ.1
      · by_cases h2 : 1 ≤ (b 0).2 + δ.2
        · right; rw [Fin.sum_univ_succ]; dsimp only; lia
        · left; have h01 : (b 0).2 = 0 ∧ δ.2 = 0 := ⟨by lia, by lia⟩
          rw [h01.1, h01.2]; simp
      · left; have h01 : (b 0).1 = 0 ∧ δ.1 = 0 := ⟨by lia, by lia⟩
        rw [h01.1, h01.2]; simp

/-- Base case `k = 0` (`Ŝ_∅ = 1`): on every monomial `μ^γ`, the series
`∑' s, (1 / s!) (adHam H₂)^s (μ^γ)` sums coefficientwise to `μ^γ`. -/
theorem hasSum_wordOp_mu_zero (b : Fin 0 → ℕ × ℕ) (γ : ℕ × ℕ) (d : Fin 2 →₀ ℕ) :
    HasSum
      (fun s : ℕ ↦
        ((s.factorial : ℂ)⁻¹) * ∑ ι ∈ wordIndexSet 0 s, MvPowerSeries.coeff d (wordOp b ι (mu γ)))
      (MvPowerSeries.coeff d (mu γ)) := by
  have hexp_one : Complex.exp (eigenvalue γ) = 1 := by
    rw [eigenvalue_apply]
    let m : ℤ := (γ.1 : ℤ) - (γ.2 : ℤ)
    have hm : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((γ.1 : ℂ) - (γ.2 : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [m]; push_cast; ring
    rw [hm, Complex.exp_int_mul_two_pi_mul_I]
  have hhas : HasSum (fun s : ℕ ↦ ((s.factorial : ℂ)⁻¹) * (eigenvalue γ ^ s)) 1 := by
    rw [← hexp_one, Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (eigenvalue γ)
  have hfn :
      (fun s : ℕ ↦
        ((s.factorial : ℂ)⁻¹) * ∑ ι ∈ wordIndexSet 0 s, MvPowerSeries.coeff d (wordOp b ι (mu γ))) =
      fun s : ℕ ↦ (((s.factorial : ℂ)⁻¹) * (eigenvalue γ ^ s)) * MvPowerSeries.coeff d (mu γ) := by
    funext s
    have hset : wordIndexSet 0 s = {∅} := by
      ext ι; simp [mem_wordIndexSet_iff, Finset.card_eq_zero]
    rw [hset, Finset.sum_singleton, wordOp_empty, adHam_H2_pow_apply_mu, MvPowerSeries.coeff_smul]
    simp [mul_assoc]
  rw [hfn]
  simpa using hhas.mul_right (MvPowerSeries.coeff d (mu γ))

private lemma summable_norm_simplex_bound (k : ℕ) :
    ∀ (ξ : Fin k → ℂ) (R : ℝ), 0 ≤ R →
      Summable fun α : Fin k → ℕ ↦
        (∏ j : Fin k, ‖ξ j‖ ^ α j) * R ^ (∑ j : Fin k, α j) / (simplexDenom α : ℝ) := by
  induction k with
  | zero =>
    intro ξ R _
    have hfn :
        (fun α : Fin 0 → ℕ ↦
          (∏ j : Fin 0, ‖ξ j‖ ^ α j) * R ^ (∑ j : Fin 0, α j) / (simplexDenom α : ℝ)) =
        fun _ ↦ 1 := by
      ext α; simp [simplexDenom_zero]
    rw [hfn]
    exact (hasSum_fintype fun _ : Fin 0 → ℕ ↦ (1 : ℝ)).summable
  | succ k ih =>
    intro ξ R hR
    have ihk := ih (Fin.init ξ) R hR
    have hm : Summable fun m : ℕ ↦ (‖ξ (Fin.last k)‖ * R) ^ m / (m.factorial : ℝ) := by
      simpa using Real.summable_pow_div_factorial (‖ξ (Fin.last k)‖ * R)
    have hprod := ihk.mul_of_nonneg hm
      (fun α ↦ div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (pow_nonneg hR _)) (Nat.cast_nonneg _))
      (fun m ↦ div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg _) hR) _) (Nat.cast_nonneg _))
    have hinj : Function.Injective fun α : Fin (k + 1) → ℕ ↦ (Fin.init α, α (Fin.last k)) := by
      intro α₁ α₂ h
      have h1 : Fin.init α₁ = Fin.init α₂ := congrArg Prod.fst h
      have h2 : α₁ (Fin.last k) = α₂ (Fin.last k) := congrArg Prod.snd h
      rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, h1, h2]
    have heq : Summable ((fun p : (Fin k → ℕ) × ℕ ↦
        ((∏ j : Fin k, ‖Fin.init ξ j‖ ^ p.1 j) * R ^ (∑ j : Fin k, p.1 j) /
          (simplexDenom p.1 : ℝ)) *
          ((‖ξ (Fin.last k)‖ * R) ^ p.2 / (p.2.factorial : ℝ))) ∘
        fun α : Fin (k + 1) → ℕ ↦ (Fin.init α, α (Fin.last k))) :=
      hprod.comp_injective hinj
    refine heq.of_nonneg_of_le
      (fun α ↦ div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (pow_nonneg hR _)) (Nat.cast_nonneg _))
      fun α ↦ ?_
    dsimp only [Function.comp_def]
    have hden :
        (simplexDenom (Fin.init α) : ℝ) * ((α (Fin.last k)).factorial : ℝ) ≤
          (simplexDenom α : ℝ) := by
      have hsn := simplexDenom_snoc (Fin.init α) (α (Fin.last k))
      rw [Fin.snoc_init_self] at hsn
      have hnat : simplexDenom (Fin.init α) * (α (Fin.last k)).factorial ≤ simplexDenom α := by
        rw [hsn, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact_mod_cast hnat
    have hnum :
        (∏ j : Fin (k + 1), ‖ξ j‖ ^ α j) * R ^ (∑ j : Fin (k + 1), α j) =
          ((∏ j : Fin k, ‖Fin.init ξ j‖ ^ Fin.init α j) * R ^ (∑ j : Fin k, Fin.init α j)) *
            (‖ξ (Fin.last k)‖ * R) ^ α (Fin.last k) := by
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, pow_add, mul_pow]
      have hinit : ∀ j : Fin k, Fin.init ξ j = ξ j.castSucc := fun _ ↦ rfl
      have hinit2 : ∀ j : Fin k, Fin.init α j = α j.castSucc := fun _ ↦ rfl
      simp_rw [hinit, hinit2]
      ring
    rw [hnum, div_mul_div_comm]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (pow_nonneg hR _)) (pow_nonneg (mul_nonneg (norm_nonneg _) hR) _))
      (mul_pos (Nat.cast_pos.mpr (simplexDenom_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      hden

private lemma summable_phiIterAux_term (k : ℕ) (ξ : Fin k → ℂ) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun α : Fin k → ℕ ↦
      ‖((∏ j : Fin k, ξ j ^ α j) * (R : ℂ) ^ (∑ j : Fin k, α j + k)) /
        (simplexDenom α : ℂ)‖ := by
  have hb := (summable_norm_simplex_bound k ξ R hR).mul_left (R ^ k)
  refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_
  simp only [norm_div, norm_mul, norm_prod, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, Complex.norm_natCast]
  rw [pow_add]
  have heq :
      (∏ j : Fin k, ‖ξ j‖ ^ α j) * (R ^ (∑ j : Fin k, α j) * R ^ k) / (simplexDenom α : ℝ) =
        R ^ k * ((∏ j : Fin k, ‖ξ j‖ ^ α j) * R ^ (∑ j : Fin k, α j) / (simplexDenom α : ℝ)) := by
    ring
  exact le_of_eq heq

private lemma hasSum_phiIterAux :
    ∀ (k : ℕ) (ξ : Fin k → ℂ) (u : ℝ),
      HasSum
        (fun α : Fin k → ℕ ↦
          ((∏ j : Fin k, ξ j ^ α j) * (u : ℂ) ^ (∑ j : Fin k, α j + k)) / (simplexDenom α : ℂ))
        (phiIterAux k ξ u)
  | 0, ξ, u => by
    have hfn :
        (fun α : Fin 0 → ℕ ↦
          ((∏ j : Fin 0, ξ j ^ α j) * (u : ℂ) ^ (∑ j : Fin 0, α j + 0)) /
            (simplexDenom α : ℂ)) = fun _ ↦ 1 := by
      ext α; simp [simplexDenom_zero]
    rw [hfn, phiIterAux_zero]
    exact hasSum_unique _
  | k + 1, ξ, u => by
    let R : ℝ := max (|u|) 1
    have hR : 0 ≤ R := by positivity
    let f : (Fin k → ℕ) × ℕ → C(ℝ, ℂ) := fun p ↦
      ⟨fun t : ℝ ↦
        ((∏ j : Fin k, Fin.init ξ j ^ p.1 j) * (t : ℂ) ^ (∑ j : Fin k, p.1 j + k) /
          (simplexDenom p.1 : ℂ)) *
          (((t : ℂ) * ξ (Fin.last k)) ^ p.2 / (p.2.factorial : ℂ)),
        by fun_prop⟩
    have hf_norm :
        Summable fun p : (Fin k → ℕ) × ℕ ↦
          ‖(f p).restrict (⟨Set.uIcc 0 u, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
      have hs1 := summable_phiIterAux_term k (Fin.init ξ) R hR
      have hs2 : Summable fun m : ℕ ↦ (R * ‖ξ (Fin.last k)‖) ^ m / (m.factorial : ℝ) := by
        simpa using Real.summable_pow_div_factorial (R * ‖ξ (Fin.last k)‖)
      have hprod := hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _)
        (fun m ↦ div_nonneg (pow_nonneg (mul_nonneg hR (norm_nonneg _)) _) (Nat.cast_nonneg _))
      refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (div_nonneg
        (pow_nonneg (mul_nonneg hR (norm_nonneg _)) _) (Nat.cast_nonneg _)))]
      intro t
      have htR : |t.1| ≤ R := by
        have ht : t.1 ∈ Set.uIcc 0 u := t.2
        rw [Set.mem_uIcc] at ht
        refine le_trans (abs_le.mpr ?_) (le_max_left _ _)
        rcases ht with ⟨h0, hu⟩ | ⟨hu, h0⟩
        · exact ⟨by linarith [abs_nonneg u], by linarith [le_abs_self u]⟩
        · exact ⟨by linarith [neg_abs_le u], by linarith [abs_nonneg u]⟩
      simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk, norm_mul, norm_div,
        norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
        Complex.norm_natCast]
      have hle1 :
          (∏ j : Fin k, ‖Fin.init ξ j‖ ^ p.1 j) * |t.1| ^ (∑ j : Fin k, p.1 j + k) /
            (simplexDenom p.1 : ℝ) ≤
          (∏ j : Fin k, ‖Fin.init ξ j‖ ^ p.1 j) * R ^ (∑ j : Fin k, p.1 j + k) /
            (simplexDenom p.1 : ℝ) := by
        gcongr
      have hle2 :
          (|t.1| * ‖ξ (Fin.last k)‖) ^ p.2 / (p.2.factorial : ℝ) ≤
            (R * ‖ξ (Fin.last k)‖) ^ p.2 / (p.2.factorial : ℝ) := by
        gcongr
      exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
    have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hf_norm
    have htsum_integrand :
        (fun t : ℝ ↦ ∑' p : (Fin k → ℕ) × ℕ, f p t) =
          fun t : ℝ ↦ Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t := by
      funext t
      have hsA := hasSum_phiIterAux k (Fin.init ξ) t
      have hsB : HasSum (fun m : ℕ ↦ ((t : ℂ) * ξ (Fin.last k)) ^ m / (m.factorial : ℂ))
          (Complex.exp ((t : ℂ) * ξ (Fin.last k))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      have hsAn : Summable fun α : Fin k → ℕ ↦
          ‖((∏ j : Fin k, Fin.init ξ j ^ α j) * (t : ℂ) ^ (∑ j : Fin k, α j + k)) /
            (simplexDenom α : ℂ)‖ := by
        have hbn := summable_phiIterAux_term k (Fin.init ξ) (|t|) (abs_nonneg t)
        refine hbn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
      have hsBn : Summable fun m : ℕ ↦
          ‖((t : ℂ) * ξ (Fin.last k)) ^ m / (m.factorial : ℂ)‖ := by
        simpa [norm_div, norm_pow, Complex.norm_natCast] using
          Real.summable_pow_div_factorial ‖(t : ℂ) * ξ (Fin.last k)‖
      have hmul := (hsA.mul hsB (summable_mul_of_summable_norm hsAn hsBn)).tsum_eq
      rw [mul_comm]
      exact hmul
    rw [phiIterAux_succ]
    simp_rw [← htsum_integrand]
    have hint_val : ∀ p : (Fin k → ℕ) × ℕ,
        (∫ t in (0 : ℝ)..u, f p t) =
          ((∏ j : Fin (k + 1), ξ j ^ (Fin.snoc p.1 p.2) j) *
            (u : ℂ) ^ (∑ j : Fin (k + 1), (Fin.snoc p.1 p.2) j + (k + 1))) /
            (simplexDenom (Fin.snoc p.1 p.2) : ℂ) := fun p ↦ by
      have hfn : (fun t : ℝ ↦ f p t) =
          fun t : ℝ ↦
            (((∏ j : Fin k, Fin.init ξ j ^ p.1 j) * ξ (Fin.last k) ^ p.2) /
              ((simplexDenom p.1 : ℂ) * (p.2.factorial : ℂ))) *
              (t : ℂ) ^ (∑ j : Fin k, p.1 j + k + p.2) := by
        funext t
        simp only [f, ContinuousMap.coe_mk]
        rw [mul_pow, pow_add, pow_add]
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
      have hpow : (∫ t in (0 : ℝ)..u, (t : ℂ) ^ (∑ j : Fin k, p.1 j + k + p.2)) =
          (u : ℂ) ^ (∑ j : Fin k, p.1 j + k + p.2 + 1) /
            ((∑ j : Fin k, p.1 j + k + p.2 + 1 : ℕ) : ℂ) := by
        have hr : (∫ t in (0 : ℝ)..u, (t : ℂ) ^ (∑ j : Fin k, p.1 j + k + p.2)) =
            ∫ t in (0 : ℝ)..u, (((t ^ (∑ j : Fin k, p.1 j + k + p.2) : ℝ) : ℂ)) := by
          simp
        rw [hr, intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero]
        push_cast; rfl
      rw [hpow, simplexDenom_snoc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      have hinit : ∀ j : Fin k, Fin.init ξ j = ξ j.castSucc := fun _ ↦ rfl
      simp_rw [hinit]
      have hpow_eq : ∑ i : Fin k, p.1 i + p.2 + (k + 1) = ∑ j : Fin k, p.1 j + k + p.2 + 1 := by
        lia
      rw [hpow_eq]
      have hnat_eq :
          (∑ i : Fin k, p.1 i + p.2 + k + 1) = ∑ j : Fin k, p.1 j + k + p.2 + 1 := by lia
      rw [hnat_eq, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
      congr 1; ring
    let e : (Fin k → ℕ) × ℕ ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun α ↦ (Fin.init α, α (Fin.last k))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun α ↦ Fin.snoc_init_self α }
    have hint2 : HasSum ((fun α : Fin (k + 1) → ℕ ↦
        ((∏ j : Fin (k + 1), ξ j ^ α j) *
          (u : ℂ) ^ (∑ j : Fin (k + 1), α j + (k + 1))) /
          (simplexDenom α : ℂ)) ∘ e)
        (∫ t in (0 : ℝ)..u, ∑' p : (Fin k → ℕ) × ℕ, f p t) := by
      have hfun : ((fun α : Fin (k + 1) → ℕ ↦
          ((∏ j : Fin (k + 1), ξ j ^ α j) *
            (u : ℂ) ^ (∑ j : Fin (k + 1), α j + (k + 1))) /
            (simplexDenom α : ℂ)) ∘ e) =
          fun p : (Fin k → ℕ) × ℕ ↦ ∫ t in (0 : ℝ)..u, f p t := by
        funext p
        exact (hint_val p).symm
      rw [hfun]
      exact hint
    exact (e.hasSum_iff).mp hint2

/-- Multi-variable Taylor series expansion `(2.4)` of `Φ_k`:
`∑' α : Fin k → ℕ, (∏ j, ξ j ^ α j) / simplexDenom α = PhiFunc ξ`. -/
theorem hasSum_PhiFunc {k : ℕ} (ξ : Fin k → ℂ) :
    HasSum (fun α : Fin k → ℕ ↦ (∏ j : Fin k, ξ j ^ α j) / (simplexDenom α : ℂ))
      (PhiFunc ξ) := by
  simpa [PhiFunc_def] using hasSum_phiIterAux k ξ 1

private lemma adHam_H2_mul_word_eigenvalue {k : ℕ} (b : Fin k → ℕ × ℕ) (γ : ℕ × ℕ)
    (α : Fin k → ℕ) (m : ℕ) :
    ((List.ofFn fun j : Fin k ↦ adH2Comm^[α j] (adHam (mu (b j)))).prod *
        (adHam H2) ^ m) (mu γ) =
      ((∏ j : Fin k, eigenvalue (b j) ^ α j) * eigenvalue γ ^ m) • adHamMuProd b (mu γ) := by
  have hprod :
      (List.ofFn fun j : Fin k ↦ adH2Comm^[α j] (adHam (mu (b j)))).prod =
        (∏ j : Fin k, eigenvalue (b j) ^ α j) • adHamMuProd b := by
    induction k with
    | zero => simp [adHamMuProd_zero]
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, iterate_adH2Comm_adHam_mu, smul_mul_assoc,
        ih (fun j ↦ b j.succ) (fun j ↦ α j.succ), mul_smul_comm, smul_smul,
        Fin.prod_univ_succ, adHamMuProd_succ]
  rw [mul_apply_eq_comp, adHam_H2_pow_apply_mu, map_smul, hprod, LinearMap.smul_apply, smul_smul,
    mul_comm (eigenvalue γ ^ m)]

/-- **Proposition 2.1 (`prop:S_m`, general `k`)**: on every monomial `μ^γ`, the infinite operator
series `(2.4)` of `Ŝ_b` converges coefficientwise to `PhiFunc (fun j ↦ eigenvalue (b j)) •
adHamMuProd b (μ^γ) = phiHatMu b (μ^γ)`. -/
theorem hasSum_wordOp_mu {k : ℕ} (b : Fin k → ℕ × ℕ) (γ : ℕ × ℕ) (d : Fin 2 →₀ ℕ) :
    HasSum
      (fun s : ℕ ↦
        ((s.factorial : ℂ)⁻¹) * ∑ ι ∈ wordIndexSet k s, MvPowerSeries.coeff d (wordOp b ι (mu γ)))
      (MvPowerSeries.coeff d (phiHatMu b (mu γ))) := by
  have hexp_one : Complex.exp (eigenvalue γ) = 1 := by
    rw [eigenvalue_apply]
    let m : ℤ := (γ.1 : ℤ) - (γ.2 : ℤ)
    have hm : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((γ.1 : ℂ) - (γ.2 : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [m]; push_cast; ring
    rw [hm, Complex.exp_int_mul_two_pi_mul_I]
  have hA := hasSum_PhiFunc (fun j : Fin k ↦ eigenvalue (b j))
  have hB : HasSum (fun m : ℕ ↦ (eigenvalue γ ^ m) / (m.factorial : ℂ)) 1 := by
    rw [← hexp_one, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (eigenvalue γ)
  have hAn : Summable fun α : Fin k → ℕ ↦
      ‖(∏ j : Fin k, eigenvalue (b j) ^ α j) / (simplexDenom α : ℂ)‖ := by
    have hs := summable_norm_simplex_bound k (fun j ↦ eigenvalue (b j)) 1 zero_le_one
    simpa [norm_div, norm_prod, norm_pow, Complex.norm_natCast] using hs
  have hBn : Summable fun m : ℕ ↦ ‖(eigenvalue γ ^ m) / (m.factorial : ℂ)‖ := by
    simpa [norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖eigenvalue γ‖
  have hprod :
      HasSum
        (fun p : (Fin k → ℕ) × ℕ ↦
          ((∏ j : Fin k, eigenvalue (b j) ^ p.1 j) / (simplexDenom p.1 : ℂ)) *
            ((eigenvalue γ ^ p.2) / (p.2.factorial : ℂ)))
        (PhiFunc (fun j ↦ eigenvalue (b j)) * 1) :=
    hA.mul hB (summable_mul_of_summable_norm hAn hBn)
  rw [mul_one] at hprod
  have hprod_coeff := hprod.mul_right (MvPowerSeries.coeff d (adHamMuProd b (mu γ)))
  have hfib := hprod_coeff.tsum_fiberwise fun p : (Fin k → ℕ) × ℕ ↦ ∑ j, p.1 j + p.2
  have hterm_n : ∀ n : ℕ,
      (∑' p : (fun p : (Fin k → ℕ) × ℕ ↦ ∑ j, p.1 j + p.2) ⁻¹' {n},
        ((∏ j : Fin k, eigenvalue (b j) ^ p.1.1 j) / (simplexDenom p.1.1 : ℂ)) *
          ((eigenvalue γ ^ p.1.2) / (p.1.2.factorial : ℂ)) *
          MvPowerSeries.coeff d (adHamMuProd b (mu γ))) =
      (((k + n).factorial : ℂ)⁻¹) *
        ∑ ι ∈ wordIndexSet k (k + n), MvPowerSeries.coeff d (wordOp b ι (mu γ)) := fun n ↦ by
    let G : Finset ((Fin k → ℕ) × ℕ) :=
      (alphaBox k n ×ˢ Finset.range (n + 1)).filter fun p ↦ ∑ j, p.1 j + p.2 = n
    have htsum_fin :
        (∑' p : (fun p : (Fin k → ℕ) × ℕ ↦ ∑ j, p.1 j + p.2) ⁻¹' {n},
          ((∏ j : Fin k, eigenvalue (b j) ^ p.1.1 j) / (simplexDenom p.1.1 : ℂ)) *
            ((eigenvalue γ ^ p.1.2) / (p.1.2.factorial : ℂ)) *
            MvPowerSeries.coeff d (adHamMuProd b (mu γ))) =
        ∑ α ∈ alphaBox k n,
          ((∏ j : Fin k, eigenvalue (b j) ^ α j) / (simplexDenom α : ℂ)) *
            ((eigenvalue γ ^ (n - ∑ j, α j)) / ((n - ∑ j, α j).factorial : ℂ)) *
            MvPowerSeries.coeff d (adHamMuProd b (mu γ)) := by
      have hpre : ((fun p : (Fin k → ℕ) × ℕ ↦ ∑ j, p.1 j + p.2) ⁻¹' {n}) = (G : Set _) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, G, Finset.mem_filter,
          Finset.mem_product, mem_alphaBox_iff, Finset.mem_range]
        exact ⟨fun hp ↦ ⟨⟨by lia, by lia⟩, hp⟩, fun hp ↦ hp.2⟩
      let g : (Fin k → ℕ) × ℕ → ℂ := fun p ↦
        ((∏ j : Fin k, eigenvalue (b j) ^ p.1 j) / (simplexDenom p.1 : ℂ)) *
          ((eigenvalue γ ^ p.2) / (p.2.factorial : ℂ)) *
          MvPowerSeries.coeff d (adHamMuProd b (mu γ))
      change (∑' p : (fun p : (Fin k → ℕ) × ℕ ↦ ∑ j, p.1 j + p.2) ⁻¹' {n}, g p.1) = _
      rw [_root_.tsum_subtype _ g, hpre,
        tsum_eq_sum (s := G) fun x hx ↦ Set.indicator_of_notMem hx g]
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun p hp ↦ ?_)
      · have hp1 := (Finset.mem_filter.mp hp₁).2
        have hp2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by rw [heq] at hp1; lia)
      · have hα_le := mem_alphaBox_iff.mp hα
        refine ⟨(α, n - ∑ j, α j), ?_, rfl⟩
        simp only [G, Finset.mem_filter, Finset.mem_product, mem_alphaBox_iff, Finset.mem_range]
        exact ⟨⟨hα_le, by lia⟩, by lia⟩
      · have hp' : ∑ j, p.1 j + p.2 = n := (Finset.mem_filter.mp hp).2
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hp)]
        dsimp only [g]
        rw [show p.2 = n - ∑ j, p.1 j by lia]
    rw [htsum_fin]
    have hword := sum_wordOpGen_eq k (k + n) (Nat.le_add_right k n) (fun j ↦ adHam (mu (b j)))
    have happ := congrArg (fun T : Module.End ℂ (MvPowerSeries (Fin 2) ℂ) ↦
        MvPowerSeries.coeff d (T (mu γ))) hword
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_sum, MvPowerSeries.coeff_smul,
      Nat.add_sub_cancel_left] at happ
    have heq_word :
        ∑ ι ∈ wordIndexSet k (k + n), MvPowerSeries.coeff d (wordOp b ι (mu γ)) =
          ∑ ι ∈ wordIndexSet k (k + n),
            MvPowerSeries.coeff d (wordOpGen (adHam H2) (fun j ↦ adHam (mu (b j))) ι (mu γ)) := by
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [wordOp_def]
    rw [heq_word, happ]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [adHam_H2_mul_word_eigenvalue b γ α (n - ∑ j, α j), MvPowerSeries.coeff_smul]
    ring
  have hfib' :
      HasSum
        (fun n : ℕ ↦
          (((k + n).factorial : ℂ)⁻¹) *
            ∑ ι ∈ wordIndexSet k (k + n), MvPowerSeries.coeff d (wordOp b ι (mu γ)))
        (MvPowerSeries.coeff d (phiHatMu b (mu γ))) := by
    rw [phiHatMu_apply, MvPowerSeries.coeff_smul]
    convert hfib using 1
    funext n
    exact (hterm_n n).symm
  have hzero_lt : ∀ s < k,
      ((s.factorial : ℂ)⁻¹) * ∑ ι ∈ wordIndexSet k s, MvPowerSeries.coeff d (wordOp b ι (mu γ)) =
        0 := fun s hs ↦ by
    have hemp : wordIndexSet k s = ∅ := by
      ext ι
      simp only [mem_wordIndexSet_iff, Finset.notMem_empty, iff_false]
      intro hc
      have hle := Finset.card_le_univ ι
      rw [hc, Fintype.card_fin] at hle
      lia
    rw [hemp, Finset.sum_empty, mul_zero]
  rw [← hasSum_nat_add_iff' k]
  rw [Finset.sum_eq_zero fun s hs ↦ hzero_lt s (Finset.mem_range.mp hs), sub_zero]
  convert hfib' using 1
  funext n
  rw [add_comm]


end Papers.arxiv_2112_15063
