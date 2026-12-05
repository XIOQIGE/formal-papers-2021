module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.PTASRounding
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 2): Principal Configuration Enumeration and Scaling

Formalizes Lemma 2 (`lem:number-configs`, `main.tex:246`), Definition 4 (`def:scaling`,
`main.tex:257`), and Lemma 3 (`lem:scaled-representation`, `main.tex:264`) for `arXiv:2112.10199`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma 2 (`lem:number-configs`, `main.tex:246`): Enumerating Principal Configurations -/

/-- Enumerate all count vectors `c : Fin k → ℕ` with `c i ≤ bound i` coordinate-wise, with
explicit step counting. -/
def enumBoundedVecs : (k : ℕ) → (Fin k → ℕ) → StepM (List (Fin k → ℕ))
  | 0, _ => StepM.tick 1 [Fin.elim0]
  | k + 1, bound =>
    let sub := enumBoundedVecs k (fun i => bound i.succ)
    let vals := List.range (bound 0 + 1)
    let res := vals.flatMap fun v => sub.val.map fun f => Fin.cons v f
    ⟨res, sub.steps + res.length + vals.length + 1⟩

/-- Membership characterization for `enumBoundedVecs`. -/
theorem mem_enumBoundedVecs_iff :
    ∀ {k : ℕ} (bound : Fin k → ℕ) (f : Fin k → ℕ),
      f ∈ (enumBoundedVecs k bound).val ↔ ∀ i : Fin k, f i ≤ bound i
  | 0, _, f => by
    simp only [enumBoundedVecs, StepM.tick_val, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | k + 1, bound, f => by
    simp only [enumBoundedVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, hv, g, hg, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simp; omega
      · intro j; simpa using (mem_enumBoundedVecs_iff _ g).mp hg j
    · intro hf
      refine ⟨f 0, Nat.lt_succ_of_le (hf 0), Fin.tail f,
        (mem_enumBoundedVecs_iff _ _).mpr (fun j => hf j.succ), Fin.cons_self_tail f⟩

/-- `enumBoundedVecs` produces no duplicates. -/
theorem nodup_enumBoundedVecs :
    ∀ (k : ℕ) (bound : Fin k → ℕ), (enumBoundedVecs k bound).val.Nodup
  | 0, _ => by simp [enumBoundedVecs]
  | k + 1, bound => by
    simp only [enumBoundedVecs]
    refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · exact (nodup_enumBoundedVecs k _).map fun g₁ g₂ h => by
        funext j
        have := congrFun h j.succ
        simpa using this
    · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
      intro x hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨g₁, _, rfl⟩ := hx₁
      obtain ⟨g₂, _, heq⟩ := hx₂
      have h0 := congrFun heq 0
      simp only [Fin.cons_zero, List.getElem_range] at h0
      omega

/-- Exact length of `enumBoundedVecs`. -/
theorem length_enumBoundedVecs :
    ∀ (k : ℕ) (bound : Fin k → ℕ),
      (enumBoundedVecs k bound).val.length = ∏ i : Fin k, (bound i + 1)
  | 0, _ => by simp [enumBoundedVecs]
  | k + 1, bound => by
    simp only [enumBoundedVecs, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
    rw [length_enumBoundedVecs k, Fin.prod_univ_succ]

/-- Step bound for `enumBoundedVecs`: when every `bound i ≤ m`, the step count is at most
`4 * (k + 1) * (m + 1) ^ k`. -/
theorem steps_enumBoundedVecs_le (m : ℕ) :
    ∀ (k : ℕ) (bound : Fin k → ℕ), (∀ i, bound i ≤ m) →
      (enumBoundedVecs k bound).steps ≤ 4 * (k + 1) * (m + 1) ^ k
  | 0, _, _ => by simp [enumBoundedVecs]
  | k + 1, bound, hb => by
    have ih := steps_enumBoundedVecs_le m k (fun i => bound i.succ) (fun i => hb i.succ)
    have hlen : (enumBoundedVecs (k + 1) bound).val.length ≤ (m + 1) ^ (k + 1) := by
      rw [length_enumBoundedVecs]
      calc ∏ i : Fin (k + 1), (bound i + 1)
          ≤ ∏ _ : Fin (k + 1), (m + 1) :=
            Finset.prod_le_prod fun i _ => Nat.add_le_add_right (hb i) 1
        _ = (m + 1) ^ (k + 1) := by simp
    have hb0 : bound 0 + 1 ≤ m + 1 := Nat.add_le_add_right (hb 0) 1
    have hpow : (m + 1) ^ k ≤ (m + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ k)
    have h1 : m + 1 ≤ (m + 1) ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_pos k)
    have hpos : 1 ≤ (m + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
    have hmul_le : 4 * (k + 1) * (m + 1) ^ k ≤ 4 * (k + 1) * (m + 1) ^ (k + 1) :=
      Nat.mul_le_mul_left _ hpow
    have hmul_expand : 4 * (k + 1 + 1) * (m + 1) ^ (k + 1) =
        4 * (k + 1) * (m + 1) ^ (k + 1) + 4 * (m + 1) ^ (k + 1) := by ring
    unfold enumBoundedVecs at hlen ⊢
    simp only [List.length_range] at hlen ⊢
    omega

/-- Discrete intermediate value lemma for small goods: if every `j ∈ S` satisfies
`0 ≤ roundVal (2^s) (u j) ≤ δ * 2^t`, then for any `0 ≤ c ≤ ⌈Vr(S) / (δ * 2^t)⌉₊` there exists a
subset `S' ⊆ S` with `⌈Vr(S') / (δ * 2^t)⌉₊ = c`. -/
private theorem exists_subset_ceil_eq {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) (t : ℤ) (S : Finset (Fin m))
    (hsmall : ∀ j ∈ S, u j ≤ ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t)
    (c : ℕ)
    (hc : c ≤ ⌈setRoundedVal (2 ^ s) u S / (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t)⌉₊) :
    ∃ S' ⊆ S, ⌈setRoundedVal (2 ^ s) u S' / (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t)⌉₊ = c := by
  classical
  set dw := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hdw : 0 < dw := by positivity
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [setRoundedVal_empty, zero_div, Nat.ceil_zero, nonpos_iff_eq_zero] at hc
    exact ⟨∅, Finset.Subset.rfl, by simp [hc]⟩
  | @insert a S ha ih =>
    have hstep : ⌈setRoundedVal (2 ^ s) u (insert a S) / dw⌉₊ ≤
        ⌈setRoundedVal (2 ^ s) u S / dw⌉₊ + 1 := by
      have ha_le : roundVal (2 ^ s) (u a) ≤ dw :=
        roundVal_le_delta_zpow hs (hu a) (hsmall a (Finset.mem_insert_self a S))
      have hsum : setRoundedVal (2 ^ s) u (insert a S) / dw ≤
          setRoundedVal (2 ^ s) u S / dw + 1 := by
        rw [setRoundedVal_insert _ _ ha, add_div]
        linarith [(div_le_one hdw).mpr ha_le]
      exact Nat.ceil_le.mpr (hsum.trans (by
        push_cast; linarith [Nat.le_ceil (setRoundedVal (2 ^ s) u S / dw)]))
    by_cases hle : c ≤ ⌈setRoundedVal (2 ^ s) u S / dw⌉₊
    · obtain ⟨S', hS'sub, hS'eq⟩ := ih c (fun j hj => hsmall j (Finset.mem_insert_of_mem hj)) hle
      exact ⟨S', hS'sub.trans (Finset.subset_insert a S), hS'eq⟩
    · have hceq : c = ⌈setRoundedVal (2 ^ s) u (insert a S) / dw⌉₊ := by omega
      exact ⟨insert a S, Finset.Subset.rfl, hceq.symm⟩

/-- Upper bound `m' 0 ≤ m` for the small-good count of `upperConfigAt (2^s) u t A`. -/
theorem upperConfigAt_zero_le_card {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) (t : ℤ) (A : Finset (Fin m)) :
    (upperConfigAt (2 ^ s) u t A).counts ⟨0, Nat.succ_pos _⟩ ≤ A.card := by
  rw [upperConfigAt_counts_zero]
  set dw := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t
  have hdw : 0 < dw := by positivity
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ hdw]
  calc setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A)
      ≤ ∑ _j ∈ smallGoods (2 ^ s) u t A, dw := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact roundVal_le_delta_zpow hs (hu j) (mem_smallGoods_iff.mp hj).2
    _ = ((smallGoods (2 ^ s) u t A).card : ℝ) * dw := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) * dw := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hdw.le
        exact Finset.card_le_card (smallGoods_subset _ _ _ _)

/-- Upper bound `m' idx ≤ A.card` for every coordinate `idx` of `upperConfigAt (2^s) u t A`. -/
theorem upperConfigAt_counts_le_card {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) (t : ℤ) (A : Finset (Fin m)) (idx : Fin (configDim (2 ^ s))) :
    (upperConfigAt (2 ^ s) u t A).counts idx ≤ A.card := by
  by_cases h0 : idx.val = 0
  · have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
    rw [hidx]
    exact upperConfigAt_zero_le_card hs hu t A
  · rw [upperConfigAt_counts_pos _ _ _ _ (Nat.pos_of_ne_zero h0)]
    exact Finset.card_le_card (bucketGoods_subset _ _ _ _ _)

/-- Scale-`t` goods subset `M(2^t) = {j : Fin m | u j ≤ 2^t}`. -/
@[expose] noncomputable def goodsLeScale {m : ℕ} (u : Fin m → ℝ) (t : ℤ) : Finset (Fin m) :=
  let _ := Classical.decPred fun j : Fin m => u j ≤ (2 : ℝ) ^ t
  Finset.univ.filter fun j => u j ≤ (2 : ℝ) ^ t

/-- Membership characterization for `goodsLeScale`. -/
@[simp] theorem mem_goodsLeScale_iff {m : ℕ} {u : Fin m → ℝ} {t : ℤ} {j : Fin m} :
    j ∈ goodsLeScale u t ↔ u j ≤ (2 : ℝ) ^ t := by
  unfold goodsLeScale; simp

/-- Half-scale threshold check for principal configurations: there exists an index `idx` with
`2^s + idx > (2^s)^2 / 2` and `counts idx > 0` (`main.tex:250`). -/
def hasLargeCount (s : ℕ) (counts : Fin (configDim (2 ^ s)) → ℕ) : Bool :=
  (List.finRange (configDim (2 ^ s))).any fun idx =>
    decide ((2 ^ s) * (2 ^ s) / 2 < 2 ^ s + idx.val ∧ 0 < counts idx)

/-- **Characterization of principal configurations** (`main.tex:250`):
When `λ = 2^s` (`s ≥ 2`) and `u_j > 0`, a configuration `(w, m)` is a principal configuration iff
either `(w, m) = (0, 0)`, or `w = 2^t` for some good's principal scale `t`, `m ≤ m'` where
`(2^t, m') = upperConfigAt (2^s) u t (goodsLeScale u t)`, and `hasLargeCount s m = true`. -/
theorem isPrincipalConfig_iff {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    (c : Config (2 ^ s)) :
    IsPrincipalConfig (2 ^ s) u c ↔
      (c = ⟨none, fun _ => 0⟩) ∨
      ∃ t : ℤ, c.scale = some t ∧
        (∃ j : Fin m, (2 : ℝ) ^ (t - 1) < u j ∧ u j ≤ (2 : ℝ) ^ t) ∧
        c.countsLe (upperConfigAt (2 ^ s) u t (goodsLeScale u t)) ∧
        hasLargeCount s c.counts = true := by
  classical
  have hs1 : 1 ≤ s := by omega
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  constructor
  · rintro ⟨A, rfl⟩
    by_cases hA : A.Nonempty
    · right
      obtain ⟨t, ht, hbdd, j₀, hj₀, hgt⟩ := principalScale_spec hu hA
      have hpc : principalConfig (2 ^ s) u A = upperConfigAt (2 ^ s) u t A :=
        principalConfig_eq_upperConfigAt _ ht
      rw [hpc]
      refine ⟨t, rfl, ⟨j₀, hgt, hbdd j₀ hj₀⟩, ?_, ?_⟩
      · intro idx
        have hsub : A ⊆ goodsLeScale u t := fun j hj => mem_goodsLeScale_iff.mpr (hbdd j hj)
        by_cases h0 : idx.val = 0
        · have hidx0 : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
          rw [hidx0, upperConfigAt_counts_zero, upperConfigAt_counts_zero]
          apply Nat.ceil_mono
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine setRoundedVal_mono hlam (fun j => (hu j).le) fun j hj => ?_
          exact mem_smallGoods_iff.mpr ⟨hsub (mem_smallGoods_iff.mp hj).1,
            (mem_smallGoods_iff.mp hj).2⟩
        · have hpos := Nat.pos_of_ne_zero h0
          rw [upperConfigAt_counts_pos _ _ _ _ hpos, upperConfigAt_counts_pos _ _ _ _ hpos]
          refine Finset.card_le_card fun j hj => ?_
          exact mem_bucketGoods_iff.mpr ⟨hsub (mem_bucketGoods_iff.mp hj).1,
            (mem_bucketGoods_iff.mp hj).2⟩
      · -- `j₀ ∈ A` has `u j₀ > 2^(t-1) ≥ (2^s)⁻¹ * 2^t`, so `r(u j₀)` lands in `i > (2^s)^2 / 2`.
        have hlo_j0 : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t < u j₀ := by
          have hpow : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (t - 1) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero,
              ← Real.rpow_intCast, ← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le
              (by exact_mod_cast (by omega : -(s : ℤ) + t ≤ t - 1))
          exact lt_of_le_of_lt hpow hgt
        obtain ⟨i, hi_gt, hi_le, hreq⟩ :=
          roundVal_eq_grid_of_bounds hs1 hlo_j0 (hbdd j₀ hj₀)
        have hi_half : 2 ^ s * 2 ^ s / 2 < i := by
          have hhalf_eq : ((2 ^ s * 2 ^ s / 2 : ℕ) : ℝ) *
              ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) = (2 : ℝ) ^ (t - 1) := by
            have heven : 2 ∣ 2 ^ s * 2 ^ s := by
              have : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
              exact dvd_mul_of_dvd_left this _
            have hcast : ((2 ^ s * 2 ^ s / 2 : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) ^ 2 / 2 := by
              rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, sq]; norm_num
            rw [hcast, zpow_sub₀ two_ne_zero, zpow_one]
            field_simp [Nat.cast_ne_zero.mpr hlam.ne']
          have h1 : ((2 ^ s * 2 ^ s / 2 : ℕ) : ℝ) *
              ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) <
              (i : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
            rw [hhalf_eq]
            have h2 : (i : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) =
                roundVal (2 ^ s) (u j₀) := by rw [hreq]; ring
            rw [h2]
            exact lt_of_lt_of_le hgt (le_roundVal hlam (hu j₀).le)
          exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h1 (by positivity))
        have hdim : i - 2 ^ s < configDim (2 ^ s) := by
          rw [lt_configDim_iff]
          have : i ≤ 2 ^ s * 2 ^ s := by simpa [sq] using hi_le
          omega
        let idx : Fin (configDim (2 ^ s)) := ⟨i - 2 ^ s, hdim⟩
        have hidx_val : 2 ^ s + idx.val = i := by simp [idx]; omega
        have hidx_pos : 0 < idx.val := by simp [idx]; omega
        simp only [hasLargeCount, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
        refine ⟨idx, by omega, ?_⟩
        rw [upperConfigAt_counts_pos _ _ _ _ hidx_pos]
        apply Finset.card_pos.mpr
        refine ⟨j₀, mem_bucketGoods_iff.mpr ⟨hj₀, ?_⟩⟩
        rw [hidx_val, hreq]; ring
    · left
      have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [hemp, principalConfig_empty]
  · rintro (rfl | ⟨t, hscale, _, hle, hlarge⟩)
    · exact ⟨∅, (principalConfig_empty (2 ^ s) u).symm⟩
    · -- Construct `A ⊆ goodsLeScale u t` with principal configuration `c`.
      have hsub_small : ∃ S₀ ⊆ smallGoods (2 ^ s) u t (goodsLeScale u t),
          ⌈setRoundedVal (2 ^ s) u S₀ / (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t)⌉₊ =
            c.counts ⟨0, Nat.succ_pos _⟩ := by
        apply exists_subset_ceil_eq hs1 (fun j => (hu j).le) t
        · intro j hj; exact (mem_smallGoods_iff.mp hj).2
        · have h0 := hle ⟨0, Nat.succ_pos _⟩
          rwa [upperConfigAt_counts_zero] at h0
      obtain ⟨S₀, hS₀_sub, hS₀_ceil⟩ := hsub_small
      -- For each `idx > 0`, pick a subset of `bucketGoods` of size `c.counts idx`.
      have hpick : ∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
          ∃ B ⊆ bucketGoods (2 ^ s) u t idx (goodsLeScale u t), B.card = c.counts idx := by
        intro idx hidx
        have hle_i : c.counts idx ≤ (bucketGoods (2 ^ s) u t idx (goodsLeScale u t)).card := by
          have h := hle idx
          rwa [upperConfigAt_counts_pos _ _ _ _ hidx] at h
        exact Finset.exists_subset_card_eq hle_i
      choose B hB_sub hB_card using hpick
      let largeIdx : Finset (Fin (configDim (2 ^ s))) :=
        Finset.univ.filter fun idx => 0 < idx.val
      let A : Finset (Fin m) := S₀ ∪ largeIdx.biUnion fun idx =>
        if h : 0 < idx.val then B idx h else ∅
      have hA_le : ∀ j ∈ A, u j ≤ (2 : ℝ) ^ t := by
        intro j hj
        rcases Finset.mem_union.mp hj with hj0 | hjL
        · exact mem_goodsLeScale_iff.mp (mem_smallGoods_iff.mp (hS₀_sub hj0)).1
        · obtain ⟨idx, hidx, hjB⟩ := Finset.mem_biUnion.mp hjL
          have hpos : 0 < idx.val := (Finset.mem_filter.mp hidx).2
          rw [dite_eq_left hpos] at hjB
          exact mem_goodsLeScale_iff.mp (mem_bucketGoods_iff.mp (hB_sub idx hpos hjB)).1
      have hsmall_disj : ∀ idx (hidx : 0 < idx.val), ∀ j ∈ B idx hidx,
          ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t < u j := by
        intro idx hidx j hj
        have hreq : roundVal (2 ^ s) (u j) =
            ((2 ^ s + idx.val : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) :=
          (mem_bucketGoods_iff.mp (hB_sub idx hidx hj)).2
        by_contra hle_u
        push Not at hle_u
        have hr_le := roundVal_le_delta_zpow hs1 (hu j).le hle_u
        rw [hreq] at hr_le
        have hgrid_pos : (0 : ℝ) < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by positivity
        have hrhs : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t =
            ((2 ^ s : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
          field_simp [Nat.cast_ne_zero.mpr hlam.ne']
        rw [hrhs] at hr_le
        have hlt : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
        linarith [mul_lt_mul_of_pos_right hlt hgrid_pos]
      have hsmall_A : smallGoods (2 ^ s) u t A = S₀ := by
        ext j
        rw [mem_smallGoods_iff]
        simp only [A, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro ⟨hjS₀ | ⟨idx, hidx, hjB⟩, hle_u⟩
          · exact hjS₀
          · have hpos : 0 < idx.val := (Finset.mem_filter.mp hidx).2
            rw [dite_eq_left hpos] at hjB
            exact absurd hle_u (not_le.mpr (hsmall_disj idx hpos j hjB))
        · intro hjS₀
          exact ⟨Or.inl hjS₀, (mem_smallGoods_iff.mp (hS₀_sub hjS₀)).2⟩
      have hbucket_A : ∀ idx (hidx : 0 < idx.val),
          bucketGoods (2 ^ s) u t idx A = B idx hidx := by
        intro idx hidx
        ext j
        rw [mem_bucketGoods_iff]
        simp only [A, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro ⟨hjS₀ | ⟨idx', hidx', hjB'⟩, hreq⟩
          · have hr_le := roundVal_le_delta_zpow hs1 (hu j).le
              (mem_smallGoods_iff.mp (hS₀_sub hjS₀)).2
            rw [hreq] at hr_le
            have hgrid_pos : (0 : ℝ) < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by positivity
            have hrhs : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t =
                ((2 ^ s : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
              field_simp [Nat.cast_ne_zero.mpr hlam.ne']
            rw [hrhs] at hr_le
            have hlt : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
            linarith [mul_lt_mul_of_pos_right hlt hgrid_pos]
          · have hpos' : 0 < idx'.val := (Finset.mem_filter.mp hidx').2
            rw [dite_eq_left hpos'] at hjB'
            have hreq' : roundVal (2 ^ s) (u j) =
                ((2 ^ s + idx'.val : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) :=
              (mem_bucketGoods_iff.mp (hB_sub idx' hpos' hjB')).2
            have hgrid_pos : (0 : ℝ) < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by positivity
            have heq_nat : 2 ^ s + idx.val = 2 ^ s + idx'.val := by
              have := hreq.symm.trans hreq'
              exact Nat.cast_inj.mp (mul_right_cancel₀ hgrid_pos.ne' this)
            have heq_idx : idx' = idx := Fin.ext (by omega)
            subst heq_idx
            exact hjB'
        · intro hjB
          exact ⟨Or.inr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩,
            by rw [dite_eq_left hidx]; exact hjB⟩,
            (mem_bucketGoods_iff.mp (hB_sub idx hidx hjB)).2⟩
      -- Show `A` has a good `> 2^(t-1)` from `hlarge`, so `principalScale u A = some t`.
      simp only [hasLargeCount, List.any_eq_true, List.mem_finRange, true_and,
        decide_eq_true_eq] at hlarge
      obtain ⟨idxL, hidxL_half, hcL_pos⟩ := hlarge
      have hidxL_pos : 0 < idxL.val := by
        have : 2 ^ s < 2 ^ s * 2 ^ s / 2 := by
          have : 4 * 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ hlam_ge4
          omega
        omega
      have hBL_ne : (B idxL hidxL_pos).Nonempty :=
        Finset.card_pos.mp (by rw [hB_card]; exact hcL_pos)
      obtain ⟨jL, hjL⟩ := hBL_ne
      have hjL_A : jL ∈ A := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨idxL, Finset.mem_filter.mpr ⟨Finset.mem_univ idxL, hidxL_pos⟩, ?_⟩)
        rw [dite_eq_left hidxL_pos]; exact hjL
      have hjL_gt : (2 : ℝ) ^ (t - 1) < u jL := by
        by_contra hle_half
        push Not at hle_half
        have hr_le := roundVal_le_zpow_two hs1 (hu jL).le (t - 1) hle_half
        have hreq : roundVal (2 ^ s) (u jL) =
            ((2 ^ s + idxL.val : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) :=
          (mem_bucketGoods_iff.mp (hB_sub idxL hidxL_pos hjL)).2
        rw [hreq] at hr_le
        have hhalf_eq : (2 : ℝ) ^ (t - 1) =
            ((2 ^ s * 2 ^ s / 2 : ℕ) : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
          have heven : 2 ∣ 2 ^ s * 2 ^ s := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          have hcast : ((2 ^ s * 2 ^ s / 2 : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) ^ 2 / 2 := by
            rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, sq]; norm_num
          rw [hcast, zpow_sub₀ two_ne_zero, zpow_one]
          field_simp [Nat.cast_ne_zero.mpr hlam.ne']
        rw [hhalf_eq] at hr_le
        have hgrid_pos : (0 : ℝ) < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by positivity
        have hle_nat := Nat.cast_le.mp (le_of_mul_le_mul_right hr_le hgrid_pos)
        omega
      have hps_A : principalScale u A = some t := by
        obtain ⟨t', ht', hbdd', j', hj', hgt'⟩ := principalScale_spec hu ⟨jL, hjL_A⟩
        have h1 : (2 : ℝ) ^ (t - 1) < (2 : ℝ) ^ t' := lt_of_lt_of_le hjL_gt (hbdd' jL hjL_A)
        have h2 : (2 : ℝ) ^ (t' - 1) < (2 : ℝ) ^ t := lt_of_lt_of_le hgt' (hA_le j' hj')
        rw [← Real.rpow_intCast, ← Real.rpow_intCast,
          Real.rpow_lt_rpow_left_iff one_lt_two] at h1 h2
        have h1' := Int.cast_lt.mp h1
        have h2' := Int.cast_lt.mp h2
        have htt' : t' = t := by omega
        rw [ht', htt']
      refine ⟨A, ?_⟩
      ext
      · rw [hscale, principalConfig_scale, hps_A]
      · rename_i idx
        rw [principalConfig_eq_upperConfigAt _ hps_A]
        by_cases h0 : idx.val = 0
        · have hidx0 : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
          rw [hidx0, upperConfigAt_counts_zero, hsmall_A, hS₀_ceil]
        · have hpos : 0 < idx.val := Nat.pos_of_ne_zero h0
          rw [upperConfigAt_counts_pos _ _ _ _ hpos, hbucket_A idx hpos, hB_card idx hpos]

/-- Step-counted enumeration of all principal configurations for `λ = 2^s` (`lem:number-configs`,
`main.tex:246-253`). -/
noncomputable def enumPrincipalConfigs {m : ℕ} (s : ℕ) (u : Fin m → ℝ) :
    StepM (List (Config (2 ^ s))) :=
  let rawScales : List ℤ := (List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉
  let scales : List ℤ := rawScales.dedup
  let zeroCfg : Config (2 ^ s) := ⟨none, fun _ => 0⟩
  let perScale : StepM (List (Config (2 ^ s))) :=
    StepM.foldlM (fun acc t =>
      let top := upperConfigAt (2 ^ s) u t (goodsLeScale u t)
      let allVecs := enumBoundedVecs (configDim (2 ^ s)) top.counts
      let valid := allVecs.val.filter (hasLargeCount s)
      let cfgs := valid.map fun v => Config.mk (some t) v
      ⟨acc ++ cfgs, allVecs.steps + allVecs.val.length * (configDim (2 ^ s) + 1) + m + 1⟩
    ) [] scales
  ⟨zeroCfg :: perScale.val, perScale.steps + m * m + 1⟩

/-- Every element of `(enumPrincipalConfigs s u).val` is a principal configuration, and vice
versa (`lem:number-configs`). -/
theorem mem_enumPrincipalConfigs_iff {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    (c : Config (2 ^ s)) :
    c ∈ (enumPrincipalConfigs s u).val ↔ IsPrincipalConfig (2 ^ s) u c := by
  have hfold : ∀ (acc : List (Config (2 ^ s))) (ts : List ℤ),
      c ∈ (StepM.foldlM (fun acc t =>
        let top := upperConfigAt (2 ^ s) u t (goodsLeScale u t)
        let allVecs := enumBoundedVecs (configDim (2 ^ s)) top.counts
        let valid := allVecs.val.filter (hasLargeCount s)
        let cfgs := valid.map fun v => Config.mk (some t) v
        ⟨acc ++ cfgs, allVecs.steps + allVecs.val.length * (configDim (2 ^ s) + 1) + m + 1⟩
      ) acc ts).val ↔
        c ∈ acc ∨ ∃ t ∈ ts, c.scale = some t ∧
          c.countsLe (upperConfigAt (2 ^ s) u t (goodsLeScale u t)) ∧
          hasLargeCount s c.counts = true := by
    intro acc ts
    rw [StepM.foldlM_val]
    induction ts generalizing acc with
    | nil => simp
    | cons t rest ih =>
      simp only [List.foldl_cons, ih, List.mem_append, List.mem_map, List.mem_filter,
        mem_enumBoundedVecs_iff, List.mem_cons]
      constructor
      · rintro ((hacc | ⟨v, ⟨hle, hlg⟩, rfl⟩) | ⟨t', ht', hs', hle', hlg'⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨t, Or.inl rfl, rfl, hle, hlg⟩
        · exact Or.inr ⟨t', Or.inr ht', hs', hle', hlg'⟩
      · rintro (hacc | ⟨t', (rfl | ht'), hs', hle', hlg'⟩)
        · exact Or.inl (Or.inl hacc)
        · refine Or.inl (Or.inr ⟨c.counts, ⟨hle', hlg'⟩, ?_⟩)
          cases c; simp only at hs'; subst hs'; rfl
        · exact Or.inr ⟨t', ht', hs', hle', hlg'⟩
  rw [isPrincipalConfig_iff hs hu]
  unfold enumPrincipalConfigs
  simp only [List.mem_cons, hfold, List.not_mem_nil, false_or, List.mem_dedup, List.mem_map,
    List.mem_finRange, true_and]
  have hscale_iff : ∀ t : ℤ,
      (∃ j : Fin m, ⌈Real.logb 2 (u j)⌉ = t) ↔
        ∃ j : Fin m, (2 : ℝ) ^ (t - 1) < u j ∧ u j ≤ (2 : ℝ) ^ t := by
    intro t
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_, ?_⟩
      · conv_rhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' (hu j)]
        rw [← Real.rpow_intCast]
        apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 (u j))]
      · conv_lhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' (hu j)]
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (Int.le_ceil _)
    · rintro ⟨j, hlo, hhi⟩
      refine ⟨j, ?_⟩
      rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' (hu j),
        Real.rpow_lt_rpow_left_iff one_lt_two] at hlo
      rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' (hu j),
        Real.rpow_le_rpow_left_iff one_lt_two] at hhi
      have h1 : (t : ℝ) - 1 < Real.logb 2 (u j) := by push_cast at hlo; exact hlo
      exact Int.ceil_eq_iff.mpr ⟨h1, hhi⟩
  constructor
  · rintro (rfl | ⟨t, ⟨j, hjt⟩, hsc, hle, hlg⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, hsc, (hscale_iff t).mp ⟨j, hjt⟩, hle, hlg⟩
  · rintro (rfl | ⟨t, hsc, hj, hle, hlg⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, (hscale_iff t).mpr hj, hsc, hle, hlg⟩

/-- **Lemma 2** (`lem:number-configs`, `main.tex:246-253`): The number of principal configurations
is at most `(m + 1)^(λ^2)` (in fact `(m + 1)^(λ^2 - λ + 2)`), and `enumPrincipalConfigs` runs in
polynomial time for fixed `λ = 2^s`. -/
theorem length_enumPrincipalConfigs_le {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) :
    (enumPrincipalConfigs s u).val.length ≤ (m + 1) ^ (2 ^ s * 2 ^ s) := by
  have hs1 : 1 ≤ s := by omega
  have hlam_ge4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hfold_len : ∀ (acc : List (Config (2 ^ s))) (ts : List ℤ),
      (StepM.foldlM (fun acc t =>
        let top := upperConfigAt (2 ^ s) u t (goodsLeScale u t)
        let allVecs := enumBoundedVecs (configDim (2 ^ s)) top.counts
        let valid := allVecs.val.filter (hasLargeCount s)
        let cfgs := valid.map fun v => Config.mk (some t) v
        ⟨acc ++ cfgs, allVecs.steps + allVecs.val.length * (configDim (2 ^ s) + 1) + m + 1⟩
      ) acc ts).val.length ≤ acc.length + ts.length * (m + 1) ^ (configDim (2 ^ s)) := by
    intro acc ts
    rw [StepM.foldlM_val]
    induction ts generalizing acc with
    | nil => simp
    | cons t rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (acc ++ ((enumBoundedVecs (configDim (2 ^ s))
        (upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts).val.filter
          (hasLargeCount s)).map fun v => { scale := some t, counts := v })
      have hcfgs : (((enumBoundedVecs (configDim (2 ^ s))
          (upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts).val.filter
            (hasLargeCount s)).map
              fun v => ({ scale := some t, counts := v } : Config (2 ^ s))).length ≤
          (m + 1) ^ (configDim (2 ^ s)) := by
        rw [List.length_map]
        refine (List.length_filter_le _ _).trans ?_
        rw [length_enumBoundedVecs]
        calc ∏ idx : Fin (configDim (2 ^ s)),
              ((upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts idx + 1)
            ≤ ∏ _idx : Fin (configDim (2 ^ s)), (m + 1) := by
              refine Finset.prod_le_prod fun idx _ => Nat.add_le_add_right ?_ 1
              exact (upperConfigAt_counts_le_card hs1 (fun j => (hu j).le) t _ idx).trans
                (by simpa using Finset.card_le_univ (goodsLeScale u t))
          _ = (m + 1) ^ (configDim (2 ^ s)) := by simp
      rw [List.length_append] at h1
      have hmul : (rest.length + 1) * (m + 1) ^ configDim (2 ^ s) =
          rest.length * (m + 1) ^ configDim (2 ^ s) + (m + 1) ^ configDim (2 ^ s) := by ring
      dsimp only at h1 ⊢
      omega
  unfold enumPrincipalConfigs
  simp only [List.length_cons]
  have hts_len : (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup).length ≤ m := by
    calc (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup).length
        ≤ ((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).length :=
          List.Sublist.length_le (List.dedup_sublist _)
      _ = m := by simp
  have h1 := hfold_len [] (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup)
  simp only [List.length_nil, zero_add] at h1
  have hpow_ge : 1 ≤ (m + 1) ^ configDim (2 ^ s) := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hdim_le : configDim (2 ^ s) + 1 ≤ 2 ^ s * 2 ^ s :=
    configDim_add_one_le (by omega)
  calc (StepM.foldlM _ [] _).val.length + 1
      ≤ m * (m + 1) ^ configDim (2 ^ s) + (m + 1) ^ configDim (2 ^ s) := by
        have := Nat.mul_le_mul_right ((m + 1) ^ configDim (2 ^ s)) hts_len
        omega
    _ = (m + 1) ^ (configDim (2 ^ s) + 1) := by rw [pow_succ]; ring
    _ ≤ (m + 1) ^ (2 ^ s * 2 ^ s) := Nat.pow_le_pow_right (Nat.succ_pos m) hdim_le

/-- Step bound for `enumPrincipalConfigs` (`lem:number-configs`, `main.tex:252`). -/
theorem steps_enumPrincipalConfigs_le {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) :
    (enumPrincipalConfigs s u).steps ≤
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) := by
  have hs1 : 1 ≤ s := by omega
  have hlam_ge4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hdim_le : configDim (2 ^ s) ≤ 2 ^ s * 2 ^ s := configDim_le_sq (by omega)
  have hts_len : (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup).length ≤ m :=
    (List.Sublist.length_le (List.dedup_sublist _)).trans (by simp)
  set D := configDim (2 ^ s)
  set P := (m + 1) ^ (2 ^ s * 2 ^ s)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hPD : (m + 1) ^ D ≤ P := Nat.pow_le_pow_right (Nat.succ_pos m) hdim_le
  have hstep_cost : ∀ (acc : List (Config (2 ^ s))) (t : ℤ),
      (let top := upperConfigAt (2 ^ s) u t (goodsLeScale u t)
       let allVecs := enumBoundedVecs D top.counts
       let valid := allVecs.val.filter (hasLargeCount s)
       let cfgs := valid.map fun v => ({ scale := some t, counts := v } : Config (2 ^ s))
       (⟨acc ++ cfgs, allVecs.steps + allVecs.val.length * (D + 1) + m + 1⟩ :
         StepM (List (Config (2 ^ s))))).steps ≤
      (5 * (D + 1) + 1) * P + m + 2 := by
    intro acc t
    dsimp only
    have hb : ∀ idx, (upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts idx ≤ m := fun idx =>
      (upperConfigAt_counts_le_card hs1 (fun j => (hu j).le) t _ idx).trans
        (by simpa using Finset.card_le_univ (goodsLeScale u t))
    have h1 := steps_enumBoundedVecs_le m D _ hb
    have h2 : (enumBoundedVecs D
        (upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts).val.length ≤ (m + 1) ^ D := by
      rw [length_enumBoundedVecs]
      calc ∏ idx : Fin D, ((upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts idx + 1)
          ≤ ∏ _idx : Fin D, (m + 1) :=
            Finset.prod_le_prod fun idx _ => Nat.add_le_add_right (hb idx) 1
        _ = (m + 1) ^ D := by simp
    have h3 : (enumBoundedVecs D
        (upperConfigAt (2 ^ s) u t (goodsLeScale u t)).counts).val.length * (D + 1) ≤
        (D + 1) * P := by
      calc _ ≤ (m + 1) ^ D * (D + 1) := Nat.mul_le_mul_right _ h2
        _ = (D + 1) * (m + 1) ^ D := Nat.mul_comm _ _
        _ ≤ (D + 1) * P := Nat.mul_le_mul_left _ hPD
    have h4 : 4 * (D + 1) * (m + 1) ^ D ≤ 4 * (D + 1) * P := Nat.mul_le_mul_left _ hPD
    have h5 : 4 * (D + 1) * P + (D + 1) * P = 5 * (D + 1) * P := by ring
    have h6 : (5 * (D + 1) + 1) * P = 5 * (D + 1) * P + P := by ring
    omega
  unfold enumPrincipalConfigs
  dsimp only
  have hfold : (StepM.foldlM (fun acc t =>
      let top := upperConfigAt (2 ^ s) u t (goodsLeScale u t)
      let allVecs := enumBoundedVecs D top.counts
      let valid := allVecs.val.filter (hasLargeCount s)
      let cfgs := valid.map fun v => ({ scale := some t, counts := v } : Config (2 ^ s))
      (⟨acc ++ cfgs, allVecs.steps + allVecs.val.length * (D + 1) + m + 1⟩ :
        StepM (List (Config (2 ^ s))))) []
      (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup)).steps ≤
      (((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup).length *
        ((5 * (D + 1) + 1) * P + m + 2 + 1) + 1 :=
    StepM.foldlM_steps_le _ ((5 * (D + 1) + 1) * P + m + 2) hstep_cost [] _
  dsimp only [D] at hfold ⊢
  have hm1 : m ≤ m + 1 := Nat.le_succ m
  have hm2 : m * m ≤ (m + 1) ^ 2 := by nlinarith
  have hP2 : P * (m + 1) ^ 2 = (m + 1) ^ (2 ^ s * 2 ^ s + 2) := by
    simp only [P, pow_add]
  have h1 : (m + 1) ^ 2 ≤ P * (m + 1) ^ 2 := Nat.le_mul_of_pos_left _ hP1
  have h2 : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  have h3 : P * (m + 1) ≤ P * (m + 1) ^ 2 := Nat.mul_le_mul_left P h2
  have h4 : P ≤ P * (m + 1) ^ 2 := Nat.le_mul_of_pos_right P (by positivity)
  have h5 : ((List.finRange m).map fun j => ⌈Real.logb 2 (u j)⌉).dedup.length *
      ((5 * (D + 1) + 1) * P + m + 2 + 1) ≤
      (m + 1) * ((5 * (D + 1) + 1) * P + m + 3) :=
    Nat.mul_le_mul (hts_len.trans hm1) le_rfl
  have h6 : (m + 1) * ((5 * (D + 1) + 1) * P + m + 3) =
      (5 * (D + 1) + 1) * (P * (m + 1)) + (m + 1) * m + 3 * (m + 1) := by ring
  have h7 : (m + 1) * m ≤ (m + 1) ^ 2 := by nlinarith
  have h8 : 5 * (D + 1) + 1 ≤ 5 * (2 ^ s * 2 ^ s + 1) + 1 := by omega
  have h9 : (5 * (D + 1) + 1) * (P * (m + 1)) ≤
      (5 * (2 ^ s * 2 ^ s + 1) + 1) * (P * (m + 1) ^ 2) :=
    Nat.mul_le_mul h8 h3
  rw [← hP2]
  have h10 : (6 * (2 ^ s * 2 ^ s + 1) + 6) * (P * (m + 1) ^ 2) =
      (5 * (2 ^ s * 2 ^ s + 1) + 1) * (P * (m + 1) ^ 2) +
        (2 ^ s * 2 ^ s + 1) * (P * (m + 1) ^ 2) + 5 * (P * (m + 1) ^ 2) := by ring
  have h11 : 1 ≤ 2 ^ s * 2 ^ s + 1 := Nat.succ_pos _
  have h12 : 4 * (P * (m + 1) ^ 2) ≤ (2 ^ s * 2 ^ s + 1) * (P * (m + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

/-! ### Definition 4 (`def:scaling`, `main.tex:257`) & Lemma 3 (`lem:scaled-representation`) -/

/-- **Definition 4** (`def:scaling`, `main.tex:257`): Scaled configuration `s(w, m, w')` with
respect to `w' ≥ w` for `λ = 2^s`. When `w' > w`, large goods of `K` at scale `w` whose values
still exceed `δ w'` map directly to shifted indices at scale `w'`, while the remaining goods of `K`
are summed and rounded to the nearest integer multiple of `δ w'`. -/
noncomputable def scaleConfig (s : ℕ) (c : Config (2 ^ s)) (w' : Option ℤ) : Config (2 ^ s) :=
  match c.scale, w' with
  | none, none => c
  | none, some t' => ⟨some t', fun _ => 0⟩
  | some _, none => ⟨none, fun _ => 0⟩
  | some t, some t' =>
    if hlt : t < t' then
      let d : ℕ := (t' - t).toNat
      let lam : ℕ := 2 ^ s
      let smallSum : ℝ :=
        (c.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t) +
        ∑ idx : Fin (configDim lam),
          if 0 < idx.val ∧ (lam + idx.val) ≤ lam * 2 ^ d then
            (c.counts idx : ℝ) * ((lam + idx.val : ℕ) : ℝ) *
              (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t)
          else 0
      let dw' : ℝ := (lam : ℝ)⁻¹ * (2 : ℝ) ^ t'
      let m0' : ℕ := ⌊smallSum / dw' + (1 / 2 : ℝ)⌋₊
      { scale := some t'
        counts := fun idx =>
          if hidx : idx.val = 0 then m0'
          else
            let iOld : ℕ := (lam + idx.val) * 2 ^ d
            if hbound : iOld ≤ lam * lam then
              c.counts ⟨iOld - lam, by
                have hgt : lam < iOld := by
                  have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
                  have hadd : lam < lam + idx.val := by omega
                  calc lam < lam + idx.val := hadd
                    _ = (lam + idx.val) * 1 := (Nat.mul_one _).symm
                    _ ≤ (lam + idx.val) * 2 ^ d := Nat.mul_le_mul_left _ h2d
                rw [lt_configDim_iff]
                dsimp only [lam] at hbound hgt
                omega⟩
            else 0 }
    else
      c

/-- Scaling at the same scale is the identity. -/
theorem scaleConfig_self (s : ℕ) (c : Config (2 ^ s)) :
    scaleConfig s c c.scale = c := by
  cases h : c.scale with
  | none =>
    unfold scaleConfig; rw [h]
  | some t =>
    unfold scaleConfig; rw [h]; simp

/-- Scaling `c` to a scale `w' ≥ c.scale` yields a configuration with scale `w'`. -/
theorem scaleConfig_scale (s : ℕ) {c : Config (2 ^ s)} {w' : Option ℤ} (hw : c.scale ≤ w') :
    (scaleConfig s c w').scale = w' := by
  cases hsc : c.scale with
  | none =>
    cases w' with
    | none => unfold scaleConfig; rw [hsc]; exact hsc
    | some t' => unfold scaleConfig; rw [hsc]
  | some t =>
    cases w' with
    | none => rw [hsc] at hw; cases hw
    | some t' =>
      rw [hsc, Option.some_le_some] at hw
      unfold scaleConfig; rw [hsc]; dsimp only
      split_ifs with hlt
      · rfl
      · have : t = t' := by omega
        rw [hsc, this]

/-- **Lemma 3** (`lem:scaled-representation`, `main.tex:264`): If `(w, m)` represents `A` and
`w' ≥ w`, then `s(w, m, w')` also represents `A`. -/
theorem represents_scaleConfig {m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    {c : Config (2 ^ s)} {A : Finset (Fin m)} (hrep : Represents (2 ^ s) u c A)
    {w' : Option ℤ} (hw : c.scale ≤ w') :
    Represents (2 ^ s) u (scaleConfig s c w') A := by
  classical
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  cases hsc : c.scale with
  | none =>
    cases w' with
    | none =>
      have hself : scaleConfig s c none = c := by rw [← hsc]; exact scaleConfig_self s c
      rw [hself]; exact hrep
    | some t' =>
      obtain ⟨rfl, _⟩ := (represents_none_iff hsc).mp hrep
      unfold scaleConfig; rw [hsc]
      rw [represents_some_iff rfl]
      refine ⟨fun j hj => absurd hj (Finset.notMem_empty j), fun idx _ => by simp, ?_⟩
      simp only [smallGoods_empty, setRoundedVal_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
      positivity
  | some t =>
    cases w' with
    | none => rw [hsc] at hw; cases hw
    | some t' =>
      rw [hsc, Option.some_le_some] at hw
      rcases hw.eq_or_lt with rfl | hlt
      · have hself : scaleConfig s c (some t) = c := by
          rw [← hsc]; exact scaleConfig_self s c
        rw [hself]; exact hrep
      · -- Strict scaling `t < t'`: `2^t ≤ 2^(t' - 1) = (1/2) * 2^t'`.
        obtain ⟨hbddA, hbucketsA, hsmallA⟩ := (represents_some_iff hsc).mp hrep
        set d : ℕ := (t' - t).toNat
        have hd : t + (d : ℤ) = t' := by omega
        have hd_pos : 1 ≤ d := by omega
        have h2d_ge2 : 2 ≤ 2 ^ d := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
        have h2t'_eq : (2 : ℝ) ^ t' = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ t := by
          rw [← hd, zpow_add₀ two_ne_zero, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
        have hlam_ne : ((2 ^ s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlam.ne'
        unfold scaleConfig
        rw [hsc]
        dsimp only
        rw [dite_eq_left hlt]
        rw [represents_some_iff rfl]
        dsimp only
        set grid_t := ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ t
        set grid_t' := ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ t'
        have hgrid_t_pos : 0 < grid_t := by positivity
        have hgrid_t'_eq : grid_t' = ((2 ^ d : ℕ) : ℝ) * grid_t := by
          simp only [grid_t', grid_t, h2t'_eq]; ring
        refine ⟨?_, ?_, ?_⟩
        · -- (i) `∀ j ∈ A, u j ≤ 2^t'`
          intro j hj
          exact (hbddA j hj).trans (by
            rw [← Real.rpow_intCast, ← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by exact_mod_cast hlt.le))
        · -- (ii) large buckets at scale `t'`
          intro idx hidx
          rw [dite_eq_right hidx.ne']
          set iOld : ℕ := (2 ^ s + idx.val) * 2 ^ d
          split_ifs with hbound
          · have hiOld_gt : 2 ^ s < iOld := by
              have : 2 ^ s < 2 ^ s + idx.val := by omega
              have h2d1 : 1 ≤ 2 ^ d := by omega
              calc 2 ^ s < 2 ^ s + idx.val := this
                _ = (2 ^ s + idx.val) * 1 := (Nat.mul_one _).symm
                _ ≤ (2 ^ s + idx.val) * 2 ^ d := Nat.mul_le_mul_left _ h2d1
            let idxOld : Fin (configDim (2 ^ s)) := ⟨iOld - 2 ^ s, by
              have hiOld_le : iOld ≤ 2 ^ s * 2 ^ s := hbound
              rw [lt_configDim_iff]; omega⟩
            have hidxOld_pos : 0 < idxOld.val := by simp [idxOld]; omega
            rw [hbucketsA idxOld hidxOld_pos]
            congr 1
            ext j
            rw [mem_bucketGoods_iff, mem_bucketGoods_iff]
            have hval_eq : ((2 ^ s + (iOld - 2 ^ s) : ℕ) : ℝ) * grid_t =
                ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t' := by
              have hadd : 2 ^ s + (iOld - 2 ^ s) = iOld := by omega
              rw [hadd, hgrid_t'_eq]
              simp only [iOld, Nat.cast_mul]; ring
            change j ∈ A ∧ roundVal (2 ^ s) (u j) = ((2 ^ s + (iOld - 2 ^ s) : ℕ) : ℝ) * grid_t ↔
              j ∈ A ∧ roundVal (2 ^ s) (u j) = ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t'
            rw [hval_eq]
          · symm
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro j hj
            obtain ⟨hjA, hreq⟩ := mem_bucketGoods_iff.mp hj
            have hr_le : roundVal (2 ^ s) (u j) ≤ (2 : ℝ) ^ t :=
              roundVal_le_zpow_two hs (hu j).le t (hbddA j hjA)
            rw [hreq] at hr_le
            have h2t_grid : (2 : ℝ) ^ t = ((2 ^ s * 2 ^ s : ℕ) : ℝ) * grid_t := by
              simp only [grid_t, Nat.cast_mul]; field_simp [hlam_ne]
            have hlhs : ((2 ^ s + idx.val : ℕ) : ℝ) *
                  (((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ t') =
                ((iOld : ℕ) : ℝ) * grid_t := by
              change ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t' = _
              rw [hgrid_t'_eq]; simp only [iOld, Nat.cast_mul]; ring
            rw [hlhs, h2t_grid] at hr_le
            have hiOld_le := Nat.cast_le.mp (le_of_mul_le_mul_right hr_le hgrid_t_pos)
            exact hbound hiOld_le
        · -- (iii) small goods error `< δ * 2^t'`
          rw [dite_eq_left rfl]
          set dw := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t
          set dw' := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t'
          have hdw_pos : 0 < dw := by positivity
          have hdw'_pos : 0 < dw' := by positivity
          have hdw_le_half : dw ≤ dw' / 2 := by
            have h1 : dw' = ((2 ^ d : ℕ) : ℝ) * dw := by simp only [dw', dw, h2t'_eq]; ring
            rw [h1]
            have h2dR : (2 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast h2d_ge2
            nlinarith
          set S_small : ℝ :=
            (c.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * dw +
            ∑ idx : Fin (configDim (2 ^ s)),
              if 0 < idx.val ∧ 2 ^ s + idx.val ≤ 2 ^ s * 2 ^ d then
                (c.counts idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t
              else 0
          -- Split `A(t')` into `A(t)` and `A(t') \ A(t)`.
          have hsub_small : smallGoods (2 ^ s) u t A ⊆ smallGoods (2 ^ s) u t' A := by
            intro j hj
            obtain ⟨hjA, hle⟩ := mem_smallGoods_iff.mp hj
            refine mem_smallGoods_iff.mpr ⟨hjA, hle.trans ?_⟩
            have : dw ≤ dw' := by linarith
            exact this
          have hsplit : setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t' A) =
              setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) +
              setRoundedVal (2 ^ s) u
                (smallGoods (2 ^ s) u t' A \ smallGoods (2 ^ s) u t A) :=
            (setRoundedVal_add_sdiff _ _ hsub_small).symm
          -- Show `Vr(A(t') \ A(t))` equals the medium-bucket sum in `S_small`.
          have hmed : setRoundedVal (2 ^ s) u
                (smallGoods (2 ^ s) u t' A \ smallGoods (2 ^ s) u t A) =
              ∑ idx : Fin (configDim (2 ^ s)),
                if 0 < idx.val ∧ 2 ^ s + idx.val ≤ 2 ^ s * 2 ^ d then
                  (c.counts idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t
                else 0 := by
            let M := smallGoods (2 ^ s) u t' A \ smallGoods (2 ^ s) u t A
            let medIdx : Finset (Fin (configDim (2 ^ s))) :=
              Finset.univ.filter fun idx => 0 < idx.val ∧ 2 ^ s + idx.val ≤ 2 ^ s * 2 ^ d
            rw [← Finset.sum_filter]
            have hpart : M = medIdx.biUnion fun idx => bucketGoods (2 ^ s) u t idx A := by
              ext j
              simp only [M, Finset.mem_sdiff, Finset.mem_biUnion, medIdx, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hj', hjn⟩
                obtain ⟨hjA, hle'⟩ := mem_smallGoods_iff.mp hj'
                have hgt : dw < u j := by
                  by_contra hle; push Not at hle
                  exact hjn (mem_smallGoods_iff.mpr ⟨hjA, hle⟩)
                obtain ⟨i, hi_gt, hi_le, hreq⟩ := roundVal_eq_grid_of_bounds hs hgt (hbddA j hjA)
                have hi_le_d : i ≤ 2 ^ s * 2 ^ d := by
                  have hr_le := roundVal_le_delta_zpow hs (hu j).le hle'
                  rw [hreq] at hr_le
                  have hdw'_grid : dw' = ((2 ^ s * 2 ^ d : ℕ) : ℝ) * grid_t := by
                    simp only [dw', grid_t, h2t'_eq, Nat.cast_mul]; field_simp [hlam_ne]
                  have hlhs : (i : ℝ) * ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2) * (2 : ℝ) ^ t =
                      (i : ℝ) * grid_t := by
                    simp only [grid_t]; ring
                  rw [hlhs] at hr_le
                  change (i : ℝ) * grid_t ≤ dw' at hr_le
                  rw [hdw'_grid] at hr_le
                  exact Nat.cast_le.mp (le_of_mul_le_mul_right hr_le hgrid_t_pos)
                have hdim : i - 2 ^ s < configDim (2 ^ s) := by
                  rw [lt_configDim_iff]
                  have : i ≤ 2 ^ s * 2 ^ s := by simpa [sq] using hi_le
                  omega
                let idx : Fin (configDim (2 ^ s)) := ⟨i - 2 ^ s, hdim⟩
                refine ⟨idx, ⟨by simp [idx]; omega, by simp [idx]; omega⟩, ?_⟩
                refine mem_bucketGoods_iff.mpr ⟨hjA, ?_⟩
                have hadd : 2 ^ s + idx.val = i := by simp [idx]; omega
                rw [hadd, hreq]; ring
              · rintro ⟨idx, ⟨hpos, hle_d⟩, hjb⟩
                obtain ⟨hjA, hreq⟩ := mem_bucketGoods_iff.mp hjb
                have hgt : dw < u j := by
                  by_contra hle; push Not at hle
                  have hr_le := roundVal_le_delta_zpow hs (hu j).le hle
                  rw [hreq] at hr_le
                  have hdw_grid : dw = ((2 ^ s : ℕ) : ℝ) * grid_t := by
                    simp only [dw, grid_t]; field_simp [hlam_ne]
                  change ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t ≤ dw at hr_le
                  rw [hdw_grid] at hr_le
                  have hlt_n : ((2 ^ s : ℕ) : ℝ) < ((2 ^ s + idx.val : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : 2 ^ s < 2 ^ s + idx.val)
                  linarith [mul_lt_mul_of_pos_right hlt_n hgrid_t_pos]
                have hle' : u j ≤ dw' := by
                  have hr_le : roundVal (2 ^ s) (u j) ≤ dw' := by
                    rw [hreq]
                    have hdw'_grid : dw' = ((2 ^ s * 2 ^ d : ℕ) : ℝ) * grid_t := by
                      simp only [dw', grid_t, h2t'_eq, Nat.cast_mul]; field_simp [hlam_ne]
                    rw [hdw'_grid]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_d) hgrid_t_pos.le
                  exact (le_roundVal hlam (hu j).le).trans hr_le
                exact ⟨mem_smallGoods_iff.mpr ⟨hjA, hle'⟩,
                  fun h => not_le.mpr hgt (mem_smallGoods_iff.mp h).2⟩
            have hdisj : Set.PairwiseDisjoint (medIdx : Set (Fin (configDim (2 ^ s))))
                (fun idx => bucketGoods (2 ^ s) u t idx A) := by
              intro i₁ _ i₂ _ hne
              refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
              have h1 := (mem_bucketGoods_iff.mp hj₁).2
              have h2 := (mem_bucketGoods_iff.mp hj₂).2
              have heq := Nat.cast_inj.mp (mul_right_cancel₀ hgrid_t_pos.ne' (h1.symm.trans h2))
              exact hne (Fin.ext (by omega))
            change setRoundedVal (2 ^ s) u M = _
            rw [hpart, setRoundedVal_biUnion _ _ hdisj]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have hpos : 0 < idx.val := (Finset.mem_filter.mp hidx).2.1
            rw [setRoundedVal_bucketGoods, ← hbucketsA idx hpos]
          have hdiff1 : |setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t' A) - S_small| < dw := by
            rw [hsplit, hmed]
            have hcancel : setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) +
                (∑ idx : Fin (configDim (2 ^ s)),
                  if 0 < idx.val ∧ 2 ^ s + idx.val ≤ 2 ^ s * 2 ^ d then
                    (c.counts idx : ℝ) * ((2 ^ s + idx.val : ℕ) : ℝ) * grid_t
                  else 0) - S_small =
                setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t A) -
                  (c.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * dw := by
              simp only [S_small]; ring
            rw [hcancel]
            exact hsmallA
          have hS_nonneg : 0 ≤ S_small := by
            apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) hdw_pos.le)
            refine Finset.sum_nonneg fun idx _ => ?_
            split_ifs
            · positivity
            · exact le_rfl
          have hdiff2 : |S_small - (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) * dw'| ≤ dw' / 2 := by
            have hnonneg : 0 ≤ S_small / dw' + (1 / 2 : ℝ) := by positivity
            have hfl_le : (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) ≤ S_small / dw' + (1 / 2 : ℝ) :=
              Nat.floor_le hnonneg
            have hfl_gt :
                S_small / dw' + (1 / 2 : ℝ) - 1 < (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) := by
              linarith [Nat.lt_floor_add_one (S_small / dw' + (1 / 2 : ℝ))]
            have h1 := mul_le_mul_of_nonneg_right hfl_le hdw'_pos.le
            have h2 := mul_lt_mul_of_pos_right hfl_gt hdw'_pos
            rw [add_mul, div_mul_cancel₀ _ hdw'_pos.ne'] at h1
            rw [sub_mul, add_mul, div_mul_cancel₀ _ hdw'_pos.ne', one_mul] at h2
            rw [abs_le]
            constructor <;> linarith
          have htri := abs_add_le
            (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t' A) - S_small)
            (S_small - (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) * dw')
          have hadd_eq : (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t' A) - S_small) +
              (S_small - (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) * dw') =
              setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u t' A) -
                (⌊S_small / dw' + (1 / 2 : ℝ)⌋₊ : ℝ) * dw' := by ring
          rw [hadd_eq] at htri
          linarith


end Papers.arxiv_2112_10199
