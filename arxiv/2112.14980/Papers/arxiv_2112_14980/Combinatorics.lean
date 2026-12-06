module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.Geometry

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Roots, Short-Line Peeling, van Kreveld–de Berg Bounds, and Nested-Flat Counting

This module proves the combinatorial foundations used in Bernstine and Mizrahi
(`arXiv:2112.14980v1`), all unconditionally under standard Lean axioms:

## Main definitions

* `intRoot`: exact computable integer `d`-th root `⌊n ^ (1 / d)⌋` for `d ≥ 1`.
* `peelStage`: the iterative short-line peeling sequence `P = P_0 ⊇ P_1 ⊇ … ⊇ P_d` from
  Sections 2.2 and 3.1 (`main.tex:217–220, 283–286`).

## Main results

* `intRoot_pow_le`, `lt_intRoot_succ_pow`, `intRoot_unique`, `intRoot_le_rpow`,
  `rpow_lt_intRoot_succ`, `natLog_le_mul_intRoot_succ`: exact integer and real bounds for
  `intRoot d n`.
* `peelStage_empty_at_dim`: after deleting short axis-parallel lines (`≤ ⌊n ^ (1 / d)⌋` points)
  in all `d` coordinate directions, no points remain (`main.tex:285`).
* `card_hypercubesIn_le`, `exists_pointSet_hypercubesIn_ge`,
  `vanKreveld_deBerg_hypercube_theta`: complete proof of Theorem 2.1 (`main.tex:148–150`,
  van Kreveld and de Berg, 1990) that the maximum number of axis-parallel full-dimensional
  hypercubes determined by `n` points in `ℝ ^ d` is `Θ_d(n ^ (1 + 1 / d))`.
* `nestedFlat_heavy_count_le`, `nestedFlat_pairs_le`: exact `ℕ` counting bounds showing that at
  every stage `k ∈ {1, …, d}` of the nested-flat heavy/light decomposition with thresholds
  `T_k = (intRoot d n + 1) ^ (k - 1)`, every light `(k + 1)`-flat contains at most `intRoot d n`
  heavy `k`-subflats and the total number of `(anchor, heavy subflat)` pairs is at most
  `n * intRoot d n`.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Exact Integer `d`-th Root -/

/-- Binary search helper returning the largest `r ∈ [lo, hi)` with `r ^ d ≤ n`
when `lo ^ d ≤ n < hi ^ d` and `hi - lo ≤ fuel + 1`. -/
@[expose] def intRootAux (d n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if mid ^ d ≤ n then intRootAux d n fuel mid hi
        else intRootAux d n fuel lo mid
      else lo

/-- Exact integer `d`-th root `⌊n ^ (1 / d)⌋` for `d ≥ 1` (and `0` for `d = 0`). -/
@[expose] def intRoot (d n : ℕ) : ℕ :=
  if d = 0 then 0 else intRootAux d n (n + 2) 0 (n + 1)

private theorem intRootAux_spec {d n fuel lo hi : ℕ}
    (hlo : lo ^ d ≤ n) (hhi : n < hi ^ d) (hf : hi - lo ≤ fuel + 1) :
    (intRootAux d n fuel lo hi) ^ d ≤ n ∧ n < (intRootAux d n fuel lo hi + 1) ^ d := by
  induction fuel generalizing lo hi with
  | zero =>
    have hle : hi ≤ lo + 1 := by omega
    have hlt : lo < hi := by
      by_contra h
      have hge : hi ≤ lo := not_lt.mp h
      have hpow : hi ^ d ≤ lo ^ d := Nat.pow_le_pow_left hge d
      omega
    have heq : hi = lo + 1 := by omega
    rw [heq] at hhi
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    unfold intRootAux
    split_ifs with hlt
    · dsimp only
      split_ifs with hmid
      · exact ih hmid hhi (by omega)
      · exact ih hlo (not_le.mp hmid) (by omega)
    · have hgt : lo < hi := by
        by_contra h
        have hge : hi ≤ lo := not_lt.mp h
        have hpow : hi ^ d ≤ lo ^ d := Nat.pow_le_pow_left hge d
        omega
      have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      exact ⟨hlo, hhi⟩

theorem intRoot_pow_le {d n : ℕ} (hd : 1 ≤ d) : (intRoot d n) ^ d ≤ n := by
  have hd0 : d ≠ 0 := by omega
  simp only [intRoot, hd0, ↓reduceIte]
  have hlo : 0 ^ d ≤ n := by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n
  have hhi : n < (n + 1) ^ d := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hd
  exact (intRootAux_spec hlo hhi (by omega)).1

theorem lt_intRoot_succ_pow {d n : ℕ} (hd : 1 ≤ d) : n < (intRoot d n + 1) ^ d := by
  have hd0 : d ≠ 0 := by omega
  simp only [intRoot, hd0, ↓reduceIte]
  have hlo : 0 ^ d ≤ n := by rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n
  have hhi : n < (n + 1) ^ d := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hd
  exact (intRootAux_spec hlo hhi (by omega)).2

theorem intRoot_unique {d n r : ℕ} (hd : 1 ≤ d) (h1 : r ^ d ≤ n) (h2 : n < (r + 1) ^ d) :
    intRoot d n = r := by
  have hr1 := intRoot_pow_le (n := n) hd
  have hr2 := lt_intRoot_succ_pow (n := n) hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : intRoot d n + 1 ≤ r := hlt
    have hpow : (intRoot d n + 1) ^ d ≤ r ^ d := Nat.pow_le_pow_left hle d
    omega
  · have hle : r + 1 ≤ intRoot d n := hgt
    have hpow : (r + 1) ^ d ≤ (intRoot d n) ^ d := Nat.pow_le_pow_left hle d
    omega

theorem intRoot_le_self {d n : ℕ} (hd : 1 ≤ d) : intRoot d n ≤ n := by
  have h := intRoot_pow_le (n := n) hd
  calc intRoot d n = (intRoot d n) ^ 1 := (pow_one _).symm
    _ ≤ (intRoot d n) ^ d := by
      cases hr : intRoot d n with
      | zero => exact Nat.zero_le _
      | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) hd
    _ ≤ n := h

theorem intRoot_one (n : ℕ) : intRoot 1 n = n :=
  intRoot_unique le_rfl (by simp) (by simp)

theorem intRoot_two (n : ℕ) : intRoot 2 n = Nat.sqrt n := by
  apply intRoot_unique (by omega)
  · simpa [sq] using Nat.sqrt_le n
  · simpa [sq] using Nat.lt_succ_sqrt n

theorem intRoot_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) : 1 ≤ intRoot d n := by
  by_contra h
  have h0 : intRoot d n = 0 := by omega
  have hlt := lt_intRoot_succ_pow (n := n) hd
  rw [h0] at hlt
  simp at hlt
  omega

theorem intRoot_le_rpow {d n : ℕ} (hd : 1 ≤ d) :
    (intRoot d n : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpow_nat : ((intRoot d n : ℝ) ^ d) ≤ (n : ℝ) := by
    exact_mod_cast intRoot_pow_le (n := n) hd
  have h1 : ((intRoot d n : ℝ) ^ d) ^ (1 / (d : ℝ)) ≤ (n : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow_nat (by positivity)
  have hsimp : ((intRoot d n : ℝ) ^ d) ^ (1 / (d : ℝ)) = (intRoot d n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hmul : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    rw [hmul, Real.rpow_one]
  linarith

theorem rpow_lt_intRoot_succ {d n : ℕ} (hd : 1 ≤ d) :
    (n : ℝ) ^ (1 / (d : ℝ)) < (intRoot d n + 1 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpow_nat : (n : ℝ) < ((intRoot d n + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast lt_intRoot_succ_pow (n := n) hd
  have h1 : (n : ℝ) ^ (1 / (d : ℝ)) < (((intRoot d n + 1 : ℕ) : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg _) hpow_nat (by positivity)
  have hsimp : (((intRoot d n + 1 : ℕ) : ℝ) ^ d) ^ (1 / (d : ℝ)) = (intRoot d n + 1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hmul : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    rw [hmul, Real.rpow_one]
    push_cast
    rfl
  linarith

theorem mul_intRoot_le_rpow {d n : ℕ} (hd : 1 ≤ d) :
    ((n * intRoot d n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_mul, Nat.cast_zero]
    positivity
  · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Nat.cast_mul, Real.rpow_add hnr, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (intRoot_le_rpow hd) hnr.le

theorem natLog_le_mul_intRoot_succ {d n : ℕ} (hd : 1 ≤ d) :
    Nat.log 2 (n + 1) ≤ d * (intRoot d n + 1) := by
  have hlt := lt_intRoot_succ_pow (n := n) hd
  have hle1 : n + 1 ≤ (intRoot d n + 1) ^ d := by omega
  have hle2 : intRoot d n + 1 ≤ 2 ^ (intRoot d n + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hle3 : (intRoot d n + 1) ^ d ≤ 2 ^ (d * (intRoot d n + 1)) := by
    calc (intRoot d n + 1) ^ d
        ≤ (2 ^ (intRoot d n + 1)) ^ d := Nat.pow_le_pow_left hle2 d
      _ = 2 ^ ((intRoot d n + 1) * d) := (pow_mul 2 _ _).symm
      _ = 2 ^ (d * (intRoot d n + 1)) := by rw [mul_comm]
  have hbound : n + 1 ≤ 2 ^ (d * (intRoot d n + 1)) := hle1.trans hle3
  by_contra hgt
  have hge : d * (intRoot d n + 1) + 1 ≤ Nat.log 2 (n + 1) := by omega
  have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : 2 ^ (d * (intRoot d n + 1) + 1) ≤ 2 ^ Nat.log 2 (n + 1) :=
    Nat.pow_le_pow_right (by omega) hge
  have hlt2 : 2 ^ (d * (intRoot d n + 1)) < 2 ^ (d * (intRoot d n + 1) + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  omega

/-! ### Short-Line Peeling Lemma and Theorem 2.1 (van Kreveld & de Berg) -/

/-- Axis-`k` line passing through `p` inside a finite point set `S ⊆ ℝ ^ d`. -/
noncomputable def axisLine {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (p : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact S.filter (fun q ↦ ∀ i : Fin d, i ≠ k → q i = p i)

/-- Iterative short-line peeling sequence: stage `k + 1` removes from stage `k` all points lying
on an axis-`k` line of cardinality `≤ t` (`main.tex:272, 285`). -/
noncomputable def peelStage {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    ℕ → Finset (EuclideanSpace ℝ (Fin d))
  | 0 => P
  | k + 1 => by
      classical
      exact if hk : k < d then
        (peelStage P t k).filter (fun p ↦ t < (axisLine (peelStage P t k) ⟨k, hk⟩ p).card)
      else peelStage P t k

theorem peelStage_subset {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (t k : ℕ) :
    peelStage P t (k + 1) ⊆ peelStage P t k := by
  classical
  by_cases hk : k < d
  · simp only [peelStage, hk, ↓reduceDIte]
    exact Finset.filter_subset _ _
  · simp only [peelStage, hk, ↓reduceDIte]
    exact Finset.Subset.rfl

theorem peelStage_subset_init {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (t k : ℕ) :
    peelStage P t k ⊆ P := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact (peelStage_subset P t k).trans ih

/-- Every point surviving `k` peeling stages lies in a `k`-dimensional coordinate slice of `P`
containing at least `(t + 1) ^ k` points (`main.tex:285`). -/
theorem peelStage_slice_card_ge {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    ∀ k ≤ d, ∀ p ∈ peelStage P t k,
      (t + 1) ^ k ≤ (P.filter (fun q ↦ ∀ i : Fin d, k ≤ i.val → q i = p i)).card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ p hp
    simp only [pow_zero]
    have hmem : p ∈ P.filter (fun q ↦ ∀ i : Fin d, 0 ≤ i.val → q i = p i) :=
      Finset.mem_filter.mpr ⟨hp, fun _ _ ↦ rfl⟩
    exact Finset.card_pos.mpr ⟨p, hmem⟩
  | succ k ih =>
    intro hkd p hp
    have hk : k < d := by omega
    have hp_filt : p ∈ (peelStage P t k).filter
        (fun q ↦ t < (axisLine (peelStage P t k) ⟨k, hk⟩ q).card) := by
      simpa [peelStage, hk] using hp
    have hL_card : t + 1 ≤ (axisLine (peelStage P t k) ⟨k, hk⟩ p).card :=
      (Finset.mem_filter.mp hp_filt).2
    let L := axisLine (peelStage P t k) ⟨k, hk⟩ p
    let S : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun r ↦ P.filter (fun q ↦ ∀ i : Fin d, k ≤ i.val → q i = r i)
    let T := P.filter (fun q ↦ ∀ i : Fin d, k + 1 ≤ i.val → q i = p i)
    have hsub : L.biUnion S ⊆ T := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨r, hrL, hqr⟩
      have hr_eq := (Finset.mem_filter.mp hrL).2
      have hq_eq := (Finset.mem_filter.mp hqr).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqr).1, fun i hi ↦ ?_⟩
      have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [hq_eq i (by omega), hr_eq i hne]
    have hdisj : (L : Set _).PairwiseDisjoint S := by
      intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint (S r₁) (S r₂)
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 := (Finset.mem_filter.mp hq₁).2 ⟨k, hk⟩ (le_refl _)
      have h2 := (Finset.mem_filter.mp hq₂).2 ⟨k, hk⟩ (le_refl _)
      have hr₁_eq := (Finset.mem_filter.mp hr₁).2
      have hr₂_eq := (Finset.mem_filter.mp hr₂).2
      apply hne
      ext i
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; linarith
      · rw [hr₁_eq i hi, hr₂_eq i hi]
    have hcard_union : (L.biUnion S).card = ∑ r ∈ L, (S r).card :=
      Finset.card_biUnion hdisj
    have hsum_ge : L.card * (t + 1) ^ k ≤ ∑ r ∈ L, (S r).card := by
      have hterm : ∀ r ∈ L, (t + 1) ^ k ≤ (S r).card := fun r hr ↦
        ih (by omega) r (Finset.mem_filter.mp hr).1
      calc L.card * (t + 1) ^ k = ∑ _r ∈ L, (t + 1) ^ k := by simp
        _ ≤ ∑ r ∈ L, (S r).card := Finset.sum_le_sum hterm
    calc (t + 1) ^ (k + 1)
        = (t + 1) * (t + 1) ^ k := by rw [pow_succ']
      _ ≤ L.card * (t + 1) ^ k := Nat.mul_le_mul_right _ hL_card
      _ ≤ (L.biUnion S).card := by rw [hcard_union]; exact hsum_ge
      _ ≤ T.card := Finset.card_le_card hsub

/-- After peeling all `d` coordinate axes with threshold `t = intRoot d P.card`, the remaining set
is empty (`main.tex:285`). -/
theorem peelStage_empty_at_dim {d : ℕ} (hd : 1 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    peelStage P (intRoot d P.card) d = ∅ := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hge := peelStage_slice_card_ge P (intRoot d P.card) d le_rfl p hp
  have hle : (P.filter (fun q ↦ ∀ i : Fin d, d ≤ i.val → q i = p i)).card ≤ P.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hlt := lt_intRoot_succ_pow (n := P.card) hd
  omega

/-- Upper bound of Theorem 2.1 (van Kreveld and de Berg, `main.tex:148–150`): a set of `n` points
in `ℝ ^ d` (`d ≥ 1`) determines at most `d * 2 ^ (d - 1) * n * ⌊n ^ (1 / d)⌋` axis-parallel
full-dimensional hypercubes. -/
theorem card_hypercubesIn_le {d : ℕ} (hd : 1 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (hypercubesIn P).card ≤ d * 2 ^ (d - 1) * P.card * intRoot d P.card := by
  classical
  let t := intRoot d P.card
  -- Every hypercube `S ∈ hypercubesIn P` has a first stage `k < d` where `S ⊆ peelStage P t k`
  -- and some vertex `u ∈ S` is deleted at stage `k` (so `u`'s axis-`k` line in `peelStage P t k`
  -- has size `≤ t`), together with its axis-`k` partner `v ∈ S` on the same short axis-`k` line.
  -- Map each `S ∈ hypercubesIn P` to `(k, u, v, b)` where `k : Fin d`, `u, v ∈ peelStage P t k`
  -- share all coordinates except `k`, `u k < v k`, `axisLine (peelStage P t k) k u` has size `≤ t`,
  -- and `b : Fin d → Bool` with `b k = false` records the direction signs from `u` to the origin.
  let stagePairs (k : Fin d) : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    let Pk := peelStage P t k.val
    let shortPk := Pk.filter (fun u ↦ (axisLine Pk k u).card ≤ t)
    shortPk.biUnion (fun u ↦
      ((axisLine Pk k u).filter (fun v ↦ u k < v k)).image (fun v ↦ (u, v)))
  have hstagePairs_card : ∀ k : Fin d, (stagePairs k).card ≤ P.card * t := by
    intro k
    let Pk := peelStage P t k.val
    let shortPk := Pk.filter (fun u ↦ (axisLine Pk k u).card ≤ t)
    have h1 : (stagePairs k).card ≤
        ∑ u ∈ shortPk,
          (((axisLine Pk k u).filter (fun v ↦ u k < v k)).image (fun v ↦ (u, v))).card :=
      Finset.card_biUnion_le
    have h2 : ∀ u ∈ shortPk,
        (((axisLine Pk k u).filter (fun v ↦ u k < v k)).image (fun v ↦ (u, v))).card ≤ t := by
      intro u hu
      calc (((axisLine Pk k u).filter (fun v ↦ u k < v k)).image (fun v ↦ (u, v))).card
          ≤ ((axisLine Pk k u).filter (fun v ↦ u k < v k)).card := Finset.card_image_le
        _ ≤ (axisLine Pk k u).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ t := (Finset.mem_filter.mp hu).2
    have hshort_le : shortPk.card ≤ P.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans (peelStage_subset_init P t k.val))
    calc (stagePairs k).card
        ≤ ∑ u ∈ shortPk,
            (((axisLine Pk k u).filter (fun v ↦ u k < v k)).image (fun v ↦ (u, v))).card := h1
      _ ≤ ∑ _u ∈ shortPk, t := Finset.sum_le_sum h2
      _ = shortPk.card * t := by simp
      _ ≤ P.card * t := Nat.mul_le_mul_right t hshort_le
  -- Reconstruct a hypercube from `(k, (u, v), s)` where `s : {f : Fin d → Bool // f k = false}`:
  -- origin has coordinate `i`: `u i` if `s i = false`, `u i - (v k - u k)` if `s i = true`,
  -- and side length `δ = v k - u k`.
  let mkCube (k : Fin d) (uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (s : {f : Fin d → Bool // f k = false}) : Finset (EuclideanSpace ℝ (Fin d)) :=
    let δ := uv.2 k - uv.1 k
    let orig : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ if s.1 i then uv.1 i - δ else uv.1 i)
    (unitHypercubeVertices d).image (fun w ↦ δ • w + orig)
  let candidates : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    Finset.univ.biUnion (fun k : Fin d ↦
      (stagePairs k).biUnion (fun uv ↦
        (Finset.univ : Finset {f : Fin d → Bool // f k = false}).image (mkCube k uv)))
  have hsub : hypercubesIn P ⊆ candidates := by
    intro S hS
    rw [mem_hypercubesIn_iff] at hS
    obtain ⟨hSP, ⟨δ, orig, hδ, rfl⟩⟩ := hS
    let cube := (unitHypercubeVertices d).image (fun w ↦ δ • w + orig)
    have hcube_ne : cube.Nonempty := by
      have hne : (unitHypercubeVertices d).Nonempty := by
        rw [← Finset.card_pos, card_unitHypercubeVertices]; positivity
      exact hne.image _
    -- Find the largest `m < d` such that `cube ⊆ peelStage P t m`.
    have hex_not : ∃ m : ℕ, ¬ (cube ⊆ peelStage P t m) := by
      refine ⟨d, fun h ↦ ?_⟩
      rw [peelStage_empty_at_dim hd P, Finset.subset_empty] at h
      exact hcube_ne.ne_empty h
    let m := Nat.find hex_not
    have hm_not : ¬ (cube ⊆ peelStage P t m) := Nat.find_spec hex_not
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      exact hm_not (hm0 ▸ hSP)
    have hm_le : m ≤ d := Nat.find_min' hex_not (by
      intro h
      rw [peelStage_empty_at_dim hd P, Finset.subset_empty] at h
      exact hcube_ne.ne_empty h)
    let k : Fin d := ⟨m - 1, by omega⟩
    have hk_sub : cube ⊆ peelStage P t k.val := by
      have hlt : k.val < m := by dsimp [k]; omega
      exact Classical.not_not.mp (Nat.find_min hex_not hlt)
    have hm_eq : k.val + 1 = m := by dsimp [k]; omega
    -- Pick a vertex `x ∈ cube` that is NOT in `peelStage P t (k + 1)`.
    obtain ⟨x, hx_cube, hx_not⟩ := Finset.not_subset.mp (hm_eq ▸ hm_not)
    have hx_short : (axisLine (peelStage P t k.val) k x).card ≤ t := by
      by_contra hgt
      apply hx_not
      simp only [peelStage, k.isLt, ↓reduceDIte, Finset.mem_filter]
      exact ⟨hk_sub hx_cube, not_le.mp hgt⟩
    -- Extract the Boolean vertex coordinates `bx : Fin d → Bool` of `x`.
    rcases Finset.mem_image.mp hx_cube with ⟨wx, hwx, rfl⟩
    rcases Finset.mem_image.mp hwx with ⟨qwx, hqwx, rfl⟩
    rcases Finset.mem_image.mp hqwx with ⟨bx, _, rfl⟩
    -- Define `u` (with `k`-bit false) and `v` (with `k`-bit true).
    let bu : Fin d → Bool := Function.update bx k false
    let bv : Fin d → Bool := Function.update bx k true
    let mkVert (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
      δ • embedRat (fun i ↦ if b i then (1 : ℚ) else 0) + orig
    have hmkVert_mem : ∀ b : Fin d → Bool, mkVert b ∈ cube := by
      intro b
      refine Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ?_)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    let u := mkVert bu
    let v := mkVert bv
    have hu_mem : u ∈ peelStage P t k.val := hk_sub (hmkVert_mem bu)
    have hv_mem : v ∈ peelStage P t k.val := hk_sub (hmkVert_mem bv)
    have hux_align : ∀ i ≠ k, u i = mkVert bx i := by
      intro i hi
      simp [u, mkVert, bu, Function.update_of_ne hi]
    have hvu_align : ∀ i ≠ k, v i = u i := by
      intro i hi
      simp [u, v, mkVert, bu, bv, Function.update_of_ne hi]
    have hline_eq : axisLine (peelStage P t k.val) k u =
        axisLine (peelStage P t k.val) k (mkVert bx) := by
      ext q
      simp only [axisLine, Finset.mem_filter]
      exact ⟨fun ⟨hq, h⟩ ↦ ⟨hq, fun i hi ↦ (h i hi).trans (hux_align i hi)⟩,
        fun ⟨hq, h⟩ ↦ ⟨hq, fun i hi ↦ (h i hi).trans (hux_align i hi).symm⟩⟩
    have hu_short : (axisLine (peelStage P t k.val) k u).card ≤ t := by
      rw [hline_eq]; exact hx_short
    have huv_lt : u k < v k := by
      have huk : u k = orig k := by simp [u, mkVert, bu]
      have hvk : v k = δ + orig k := by simp [v, mkVert, bv]
      linarith
    have huv_pair : (u, v) ∈ stagePairs k := by
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_mem, hu_short⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv_mem, hvu_align⟩, huv_lt⟩
    let s : {f : Fin d → Bool // f k = false} := ⟨bu, by simp [bu]⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(u, v), huv_pair, ?_⟩
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
    -- Show `mkCube k (u, v) s = cube`.
    have hδ_eq : v k - u k = δ := by
      have huk : u k = orig k := by simp [u, mkVert, bu]
      have hvk : v k = δ + orig k := by simp [v, mkVert, bv]
      linarith
    have horig_eq : WithLp.toLp 2 (fun i ↦ if s.1 i then u i - δ else u i) = orig := by
      ext i
      change (if bu i then u i - δ else u i) = orig i
      cases hbi : bu i
      · simp [u, mkVert, hbi]
      · simp [u, mkVert, hbi]
    simp only [mkCube, hδ_eq, horig_eq]
  -- Count `candidates.card`.
  have hsub_card : ∀ k : Fin d,
      (Finset.univ : Finset {f : Fin d → Bool // f k = false}).card = 2 ^ (d - 1) := by
    intro k
    have heq : {f : Fin d → Bool // f k = false} ≃ ({i : Fin d // i ≠ k} → Bool) := {
      toFun := fun f i ↦ f.1 i.1
      invFun := fun g ↦ ⟨fun i ↦ if hi : i = k then false else g ⟨i, hi⟩, by simp⟩
      left_inv := fun f ↦ by
        ext i
        by_cases hi : i = k
        · subst hi; simp [f.2]
        · simp [hi]
      right_inv := fun g ↦ by
        funext i
        simp [i.2]
    }
    rw [Finset.card_univ, Fintype.card_congr heq, Fintype.card_fun, Fintype.card_bool]
    have hcard_ne : Fintype.card {i : Fin d // i ≠ k} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_ne]
  have hcand_le : candidates.card ≤ d * 2 ^ (d - 1) * P.card * t := by
    calc candidates.card
        ≤ ∑ k : Fin d, ((stagePairs k).biUnion (fun uv ↦
            (Finset.univ : Finset {f : Fin d → Bool // f k = false}).image (mkCube k uv))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : Fin d, ∑ _uv ∈ stagePairs k,
            (Finset.univ : Finset {f : Fin d → Bool // f k = false}).card := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      _ = ∑ k : Fin d, (stagePairs k).card * 2 ^ (d - 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ by simp [hsub_card k]
      _ ≤ ∑ _k : Fin d, (P.card * t) * 2 ^ (d - 1) :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (hstagePairs_card k)
      _ = d * ((P.card * t) * 2 ^ (d - 1)) := by simp
      _ = d * 2 ^ (d - 1) * P.card * t := by ring
  exact (Finset.card_le_card hsub).trans hcand_le

/-- Real-exponent form of the upper bound in Theorem 2.1 (`main.tex:148–150`). -/
theorem card_hypercubesIn_le_rpow {d : ℕ} (hd : 1 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ((hypercubesIn P).card : ℝ) ≤ (d * 2 ^ (d - 1) : ℝ) * (P.card : ℝ) ^ (1 + 1 / (d : ℝ)) := by
  have hnat : ((hypercubesIn P).card : ℝ) ≤
      (d * 2 ^ (d - 1) : ℝ) * ((P.card * intRoot d P.card : ℕ) : ℝ) := by
    have h := card_hypercubesIn_le hd P
    have hcast : ((hypercubesIn P).card : ℝ) ≤
        ((d * 2 ^ (d - 1) * P.card * intRoot d P.card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast ⊢
    linarith
  exact hnat.trans (mul_le_mul_of_nonneg_left (mul_intRoot_le_rpow hd) (by positivity))

/-- Lower bound of Theorem 2.1 (van Kreveld and de Berg, `main.tex:148–150`): for every `d ≥ 1`
and `n ≥ 2 ^ d`, there exists a set `P ⊆ ℝ ^ d` of `n` points determining at least
`(1 / 4 ^ (d + 1)) * n ^ (1 + 1 / d)` axis-parallel full-dimensional hypercubes. -/
theorem exists_pointSet_hypercubesIn_ge {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ^ d ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧
      (1 / (4 : ℝ) ^ (d + 1)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ ((hypercubesIn P).card : ℝ) := by
  classical
  let m := intRoot d n
  have hm2 : 2 ≤ m := by
    have hlt : n < (m + 1) ^ d := lt_intRoot_succ_pow (n := n) hd
    by_contra h
    have hm1 : m ≤ 1 := by omega
    have hpow : (m + 1) ^ d ≤ 2 ^ d := Nat.pow_le_pow_left (by omega) d
    omega
  have hmd_le : m ^ d ≤ n := intRoot_pow_le hd
  let gridPts : Finset (Fin d → ℤ) :=
    (Finset.univ : Finset (Fin d → Fin m)).image (fun f i ↦ (f i : ℤ))
  have hgrid_inj : Function.Injective (fun (f : Fin d → Fin m) (i : Fin d) ↦ (f i : ℤ)) := by
    intro f g h
    funext i
    exact Fin.ext (Int.ofNat.inj (congrFun h i))
  have hgrid_card : gridPts.card = m ^ d := by
    rw [Finset.card_image_of_injective _ hgrid_inj]
    simp
  let padPts : Finset (Fin d → ℤ) :=
    (Finset.range (n - m ^ d)).image (fun k i ↦ if i.val = 0 then ((m + k : ℕ) : ℤ) else 0)
  have hpad_inj : Function.Injective
      (fun (k : ℕ) (i : Fin d) ↦ if i.val = 0 then ((m + k : ℕ) : ℤ) else 0) := by
    intro k₁ k₂ h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [↓reduceIte] at h0
    omega
  have hpad_card : padPts.card = n - m ^ d := by
    rw [Finset.card_image_of_injective _ hpad_inj, Finset.card_range]
  have hdisj : Disjoint gridPts padPts := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨f, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨k, _, hk⟩
    have h0 := congrFun hk ⟨0, by omega⟩
    simp only [↓reduceIte] at h0
    have hlt := (f ⟨0, by omega⟩).isLt
    omega
  let PZ : Finset (Fin d → ℤ) := gridPts ∪ padPts
  let P : Finset (EuclideanSpace ℝ (Fin d)) := embedIntSet PZ
  have hP_card : P.card = n := by
    rw [card_embedIntSet, Finset.card_union_of_disjoint hdisj, hgrid_card, hpad_card]
    omega
  -- Construct distinct hypercubes for every `δ ∈ Ico 1 m` and `a : Fin d → Fin (m - δ)`.
  let cubeOf (p : Σ δ : Finset.Ico 1 m, (Fin d → Fin (m - δ.1))) :
      Finset (EuclideanSpace ℝ (Fin d)) :=
    (unitHypercubeVertices d).image (fun w ↦
      (p.1.1 : ℝ) • w + embedInt (fun i ↦ ((p.2 i).val : ℤ)))
  have hcubeOf_mem : ∀ p, cubeOf p ∈ hypercubesIn P := by
    intro ⟨⟨δ, hδ⟩, a⟩
    rw [mem_hypercubesIn_iff]
    refine ⟨?_, (δ : ℝ), embedInt (fun i ↦ ((a i).val : ℤ)), ?_, rfl⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨qw, hqw, rfl⟩
      rcases Finset.mem_image.mp hqw with ⟨b, _, rfl⟩
      have hδ_lt : δ < m := (Finset.mem_Ico.mp hδ).2
      let coord : Fin d → Fin m := fun i ↦
        ⟨(a i).val + if b i then δ else 0, by
          have ha : (a i).val < m - δ := (a i).isLt
          split_ifs <;> omega⟩
      have hmemZ : (fun i : Fin d ↦ (coord i : ℤ)) ∈ PZ :=
        Finset.mem_union_left padPts (Finset.mem_image_of_mem _ (Finset.mem_univ coord))
      refine Finset.mem_image.mpr ⟨fun i ↦ (coord i : ℤ), hmemZ, ?_⟩
      ext i
      cases hbi : b i <;> simp [coord, hbi, add_comm]
    · exact Nat.cast_pos.mpr (Finset.mem_Ico.mp hδ).1
  have hcubeOf_inj : Function.Injective cubeOf := by
    intro ⟨⟨δ₁, hδ₁⟩, a₁⟩ ⟨⟨δ₂, hδ₂⟩, a₂⟩ heq
    have hcard_u : 2 ≤ (unitHypercubeVertices d).card := by
      rw [card_unitHypercubeVertices]
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    have hδ₁_pos : (0 : ℝ) < (δ₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hδ₁).1
    have hδ₂_pos : (0 : ℝ) < (δ₂ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hδ₂).1
    obtain ⟨hδ_eq_r, ht_eq⟩ := IsScaledCopy.unique_scale_translate hcard_u hδ₁_pos hδ₂_pos heq
    have hδ_eq : δ₁ = δ₂ := Nat.cast_injective hδ_eq_r
    subst hδ_eq
    congr 1
    funext i
    have hi := congrFun (congrArg WithLp.ofLp ht_eq) i
    exact Fin.ext (Int.ofNat.inj (Int.cast_injective hi))
  have hcard_ge_sum : ∑ δ ∈ Finset.Ico 1 m, (m - δ) ^ d ≤ (hypercubesIn P).card := by
    have h1 : (Finset.univ.image cubeOf).card ≤ (hypercubesIn P).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun p _ ↦ hcubeOf_mem p)
    rw [Finset.card_image_of_injective _ hcubeOf_inj, Finset.card_univ, Fintype.card_sigma] at h1
    have hsum : (∑ δ : Finset.Ico 1 m, Fintype.card (Fin d → Fin (m - δ.1))) =
        ∑ δ ∈ Finset.Ico 1 m, (m - δ) ^ d := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Finset.sum_attach (Finset.Ico 1 m) (fun δ ↦ (m - δ) ^ d)
    omega
  -- Bound `∑_{δ=1}^{m-1} (m - δ)^d = ∑_{j=1}^{m-1} j^d ≥ (m / 2) ^ (d + 1)`.
  have hsum_rev : ∑ j ∈ Finset.Ico 1 m, j ^ d = ∑ δ ∈ Finset.Ico 1 m, (m - δ) ^ d := by
    apply Finset.sum_bij (fun j _ ↦ m - j)
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro δ hδ; rw [Finset.mem_Ico] at hδ; exact ⟨m - δ, by rw [Finset.mem_Ico]; omega, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; simp [Nat.sub_sub_self (le_of_lt hj.2)]
  have hhalf_ge : (m / 2) ^ (d + 1) ≤ (hypercubesIn P).card := by
    have hsub_ico : Finset.Ico (m / 2) m ⊆ Finset.Ico 1 m := by
      intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    have hsum_half : (m - m / 2) * (m / 2) ^ d ≤ ∑ j ∈ Finset.Ico (m / 2) m, j ^ d := by
      calc (m - m / 2) * (m / 2) ^ d
          = ∑ _j ∈ Finset.Ico (m / 2) m, (m / 2) ^ d := by simp
        _ ≤ ∑ j ∈ Finset.Ico (m / 2) m, j ^ d :=
            Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_left (Finset.mem_Ico.mp hj).1 d
    have hpow_le : (m / 2) ^ (d + 1) ≤ (m - m / 2) * (m / 2) ^ d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    calc (m / 2) ^ (d + 1)
        ≤ (m - m / 2) * (m / 2) ^ d := hpow_le
      _ ≤ ∑ j ∈ Finset.Ico (m / 2) m, j ^ d := hsum_half
      _ ≤ ∑ j ∈ Finset.Ico 1 m, j ^ d := Finset.sum_le_sum_of_subset hsub_ico
      _ = ∑ δ ∈ Finset.Ico 1 m, (m - δ) ^ d := hsum_rev
      _ ≤ (hypercubesIn P).card := hcard_ge_sum
  -- Bridge `(m / 2) ^ (d + 1)` to `(1 / 4 ^ (d + 1)) * n ^ (1 + 1 / d)`.
  have h4m : m + 1 ≤ 4 * (m / 2) := by omega
  have hrpow_lt : (n : ℝ) ^ (1 / (d : ℝ)) < (m + 1 : ℝ) := rpow_lt_intRoot_succ hd
  have h4_le : (n : ℝ) ^ (1 / (d : ℝ)) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by
    have h4m_r : (m + 1 : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast h4m
    linarith
  have hpow_bound :
      (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ (4 : ℝ) ^ (d + 1) * ((m / 2 : ℕ) : ℝ) ^ (d + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := lt_of_lt_of_le (by positivity) hn
      exact Nat.cast_pos.mpr this
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hrpow_eq : ((n : ℝ) ^ (1 / (d : ℝ))) ^ (d + 1) = (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1
      push_cast
      field_simp [hd_pos.ne']
    rw [← hrpow_eq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4_le (d + 1)
  refine ⟨P, hP_card, ?_⟩
  have hcard_r : ((m / 2 : ℕ) : ℝ) ^ (d + 1) ≤ ((hypercubesIn P).card : ℝ) := by
    exact_mod_cast hhalf_ge
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (d + 1) := by positivity
  rw [one_div, inv_mul_le_iff₀ h4pos]
  linarith [mul_le_mul_of_nonneg_left hcard_r h4pos.le]

/-- **Theorem 2.1 (van Kreveld and de Berg, 1990; `main.tex:148–150`)**: For every dimension
`d ≥ 1`, the maximum possible number of `2 ^ d`-point axis-parallel full-dimensional hypercubes
determined by `n` points in `ℝ ^ d` is `Θ_d(n ^ (1 + 1 / d))`. -/
theorem vanKreveld_deBerg_hypercube_theta {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ P : Finset (EuclideanSpace ℝ (Fin d)),
        ((hypercubesIn P).card : ℝ) ≤ c₂ * (P.card : ℝ) ^ (1 + 1 / (d : ℝ))) ∧
      (∀ n : ℕ, 2 ^ d ≤ n →
        ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
          P.card = n ∧ c₁ * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ ((hypercubesIn P).card : ℝ)) :=
  ⟨1 / (4 : ℝ) ^ (d + 1), (d * 2 ^ (d - 1) : ℝ), by positivity, by positivity,
    fun P ↦ card_hypercubesIn_le_rpow hd P,
    fun _ hn ↦ exists_pointSet_hypercubesIn_ge hd hn⟩

/-! ### Nested-Flat Heavy/Light Combinatorial Counting Lemmas -/

/-- Threshold `T_k = (intRoot d n + 1) ^ (k - 1)` for `k`-flats (`1 ≤ k ≤ d`). -/
@[expose] def flatThresh (d n k : ℕ) : ℕ :=
  (intRoot d n + 1) ^ (k - 1)

theorem flatThresh_eq_pow (d n k : ℕ) : flatThresh d n k = (intRoot d n + 1) ^ (k - 1) := rfl

theorem intRoot_zero_left (n : ℕ) : intRoot 0 n = 0 := rfl

theorem flatThresh_pos (d n k : ℕ) : 0 < flatThresh d n k :=
  Nat.pow_pos (Nat.succ_pos _)

theorem flatThresh_one (d n : ℕ) : flatThresh d n 1 = 1 := by
  simp [flatThresh]

theorem flatThresh_succ (d n k : ℕ) (hk : 1 ≤ k) :
    flatThresh d n (k + 1) = (intRoot d n + 1) * flatThresh d n k := by
  simp only [flatThresh, Nat.add_sub_cancel]
  have heq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [heq, pow_succ']

theorem lt_flatThresh_top {d n : ℕ} (hd : 1 ≤ d) :
    n < flatThresh d n (d + 1) := by
  simpa [flatThresh] using lt_intRoot_succ_pow (n := n) hd

/-- Any light `(k + 1)`-flat of size `< T_{k + 1}` contains at most `r = intRoot d n` disjoint
heavy `k`-subflats of size `≥ T_k`. -/
theorem nestedFlat_heavy_count_le {d n k : ℕ} (hk : 1 ≤ k)
    (sizes : List ℕ) (hsum : sizes.sum < flatThresh d n (k + 1)) :
    (sizes.filter (fun s ↦ decide (flatThresh d n k ≤ s))).length ≤ intRoot d n := by
  let T := flatThresh d n k
  let heavies := sizes.filter (fun s ↦ decide (T ≤ s))
  have hlist_mul : ∀ l : List ℕ, (∀ s ∈ l, T ≤ s) → l.length * T ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hge
      have ha : T ≤ a := hge a (by simp)
      have hl : l.length * T ≤ l.sum := ih fun s hs ↦ hge s (by simp [hs])
      simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]
      omega
  have hmul_le : heavies.length * T ≤ heavies.sum :=
    hlist_mul heavies fun s hs ↦ by simpa [heavies] using (List.mem_filter.mp hs).2
  have hsub_sum : ∀ l : List ℕ, (l.filter (fun s ↦ decide (T ≤ s))).sum ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : T ≤ a <;> simp [h] <;> omega
  have hlt : heavies.length * T < (intRoot d n + 1) * T := by
    rw [← flatThresh_succ d n k hk]
    exact lt_of_le_of_lt (hmul_le.trans (hsub_sum sizes)) hsum
  have hlt' : heavies.length < intRoot d n + 1 := Nat.lt_of_mul_lt_mul_right hlt
  change heavies.length ≤ intRoot d n
  omega

/-- Across any partition of `n` items into `(k + 1)`-flats, the sum over all light `(k + 1)`-flats
`G` of `|G| * (#heavy k-subflats in G)` is at most `n * intRoot d n`. -/
theorem nestedFlat_pairs_le {d n k : ℕ} (hk : 1 ≤ k)
    (groups : List (List ℕ))
    (htotal : (groups.map List.sum).sum ≤ n) :
    (groups.map fun g ↦
      if g.sum < flatThresh d n (k + 1) then
        g.sum * (g.filter (fun s ↦ decide (flatThresh d n k ≤ s))).length
      else 0).sum ≤ n * intRoot d n := by
  have hstep : ∀ l : List (List ℕ),
      (l.map fun g ↦
        if g.sum < flatThresh d n (k + 1) then
          g.sum * (g.filter (fun s ↦ decide (flatThresh d n k ≤ s))).length
        else 0).sum ≤ (l.map List.sum).sum * intRoot d n := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      split_ifs with hlt
      · have hcnt := nestedFlat_heavy_count_le (d := d) (n := n) hk g hlt
        have hmul : g.sum * (g.filter (fun s ↦ decide (flatThresh d n k ≤ s))).length ≤
            g.sum * intRoot d n := Nat.mul_le_mul_left g.sum hcnt
        omega
      · omega
  exact (hstep groups).trans (Nat.mul_le_mul_right _ htotal)

end Papers.arxiv_2112_14980
