module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2104_08905.CyclicSpectral
public import Papers.arxiv_2104_08905.SymmetriesHandovers

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ride Counts, Physical Execution, and Bicycle Mounts in Cyclic Schemes

This module formalizes `Proposition 6.1(i)–(ii)` of Section 6 of *The Biker-Hiker Problem*
(`arXiv:2104.08905`), building on `Papers.arxiv_2104_08905.CyclicSpectral` and
`Papers.arxiv_2104_08905.SymmetriesHandovers`:

1. **Bicycle rides in cyclic schemes (`Proposition 6.1(i)`)**: row ride counts, exact counts of
   `1`-ride (`n - k + gcd(n, k)`) and `2`-ride (`k - gcd(n, k)`) travellers, and total ride count
   `totalRides (cyclicMatrix n k) = n + k - gcd(n, k)` for all `k ≤ n`.
2. **Physical cyclic execution and bicycle mounts (`Proposition 6.1(ii)`)**: general mount
   counter `bikeMounts`, explicit physical execution `cyclicExecution` achieving `optimalTime`,
   repaired mount-count criterion using `(i_m + 1) * k ≡ c_m [MOD n]`, and the `(5, 3)`
   counterexample (`prop6_1_ii_erratum_counterexample`) refuting `k * i_m ≡ c_m [MOD n]`.

## Main declarations

- `rowRides_cyclicMatrix_zero`, `rowRides_cyclicMatrix_self`, `rowRides_cyclicMatrix_of_lt`,
  `card_two_rides_cyclicMatrix`, `card_one_ride_cyclicMatrix`, `totalRides_cyclicMatrix`
- `bikeMounts`, `bikeMounts_def`, `bikeMounts_eq_one_add_card_handovers`, `cyclicExecution`,
  `cyclicExecution_arr`, `cyclicExecution_dep`, `makespan_cyclicExecution`,
  `existsUnique_stageZeroRider_cyclicExecution`, `existsUnique_dismountPost`,
  `nat_ceil_div_eq_real`, `nat_ceil_div_eq_rat`, `bikeMounts_cyclicExecution`,
  `bikeMounts_cyclicExecution_ceil_real`, `bikeMounts_cyclicExecution_ceil_rat`,
  `bikeMounts_cyclicExecution_iff_le`, `prop6_1_ii_erratum_counterexample`

## Source correspondence

- `main.tex`:
  - Proposition 6.1(i) -> `rowRides_cyclicMatrix_zero`, `rowRides_cyclicMatrix_self`,
    `rowRides_cyclicMatrix_of_lt`, `card_two_rides_cyclicMatrix`, `card_one_ride_cyclicMatrix`,
    `totalRides_cyclicMatrix`
  - Proposition 6.1(ii) -> `bikeMounts`, `bikeMounts_eq_one_add_card_handovers`,
    `cyclicExecution`, `makespan_cyclicExecution`,
    `existsUnique_stageZeroRider_cyclicExecution`, `existsUnique_dismountPost`,
    `bikeMounts_cyclicExecution`, `bikeMounts_cyclicExecution_ceil_real`,
    `bikeMounts_cyclicExecution_ceil_rat`, `bikeMounts_cyclicExecution_iff_le`,
    `prop6_1_ii_erratum_counterexample`

## Formalization notes

- Proposition 6.1(ii) (`main.tex` lines 1411–1414, 1425–1427): the printed text defines `c_m`
  via `k * i_m ≡ c_m (mod n)` (`1 ≤ c_m ≤ k`), omitting `+ 1` in `(i_m + 1) * k ≡ c_m`. On
  `cyclicMatrix 5 3`, traveller `1` cycles stage `0` and satisfies `3 * 1 ≡ 3 (mod 5)` with
  `5 % 3 ≤ 3` (predicting `2` mounts), whereas their bicycle is mounted `3 = ⌈5/3⌉ + 1` times
  (`prop6_1_ii_erratum_counterexample`), and for traveller `0`, `3 * 0 ≡ c (mod 5)` has no
  solution in `{1, 2, 3}`.
-/

public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Private modular and counting helpers -/

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cyclicMatrix_eq_one_iff_interval {n k : ℕ} (hk : k < n) (i l : Fin n) :
    cyclicMatrix n k i l = 1 ↔
      if (i.val * k) % n + k ≤ n then
        (i.val * k) % n ≤ l.val ∧ l.val < (i.val * k) % n + k
      else l.val < (i.val * k) % n + k - n ∨ (i.val * k) % n ≤ l.val := by
  rw [cyclicMatrix_eq_one_iff_mod_sub hk.le]
  have hs : (i.val * k) % n < n := Nat.mod_lt _ i.pos
  rw [mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma mul_coprime_fin_inj {v u : ℕ} (hcop : Nat.Coprime v u) :
    Function.Injective (fun r : Fin v ↦ (⟨(r.val * u) % v, Nat.mod_lt _ r.pos⟩ : Fin v)) := by
  intro r₁ r₂ heq
  wlog hle : r₂.val ≤ r₁.val
  · exact (this hcop heq.symm (le_of_not_ge hle)).symm
  have hdvd : v ∣ (r₁.val - r₂.val) * u := by
    rw [Nat.sub_mul]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp (congrArg Fin.val heq).symm
  have hsub0 : r₁.val - r₂.val = 0 := Nat.eq_zero_of_dvd_of_lt
    (hcop.dvd_of_dvd_mul_right hdvd) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₁.isLt)
  exact Fin.ext (by omega)

private noncomputable def gcdCosetEquiv {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) :
    Fin n ≃ Fin (Nat.gcd n k) × Fin (n / Nat.gcd n k) := by
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk0
  set v := n / d
  set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hv_pos : 0 < v := by
    by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, mul_zero] at hn_eq; omega
  have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
  let eSplit : Fin n ≃ Fin d × Fin v :=
    { toFun := fun i ↦ (⟨i.val / v, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩,
        ⟨i.val % v, Nat.mod_lt _ hv_pos⟩)
      invFun := fun p ↦ ⟨p.1.val * v + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
      left_inv := fun i ↦ Fin.ext (Nat.div_add_mod' i.val v)
      right_inv := fun ⟨q, r⟩ ↦ Prod.ext
        (Fin.ext (by
          change (q.val * v + r.val) / v = q.val
          rw [mul_comm q.val v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt r.isLt, add_zero]))
        (Fin.ext (by
          change (q.val * v + r.val) % v = r.val
          rw [mul_comm q.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])) }
  let eMul : Fin v ≃ Fin v := Equiv.ofBijective
    (fun r : Fin v ↦ (⟨(r.val * u) % v, Nat.mod_lt _ hv_pos⟩ : Fin v))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mul_coprime_fin_inj hcop, rfl⟩)
  exact eSplit.trans (Equiv.prodCongr (Equiv.refl _) eMul)

private lemma gcdCosetEquiv_snd {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) (i : Fin n) :
    Nat.gcd n k * (gcdCosetEquiv hn hk0 i).2.val = (i.val * k) % n := by
  set d := Nat.gcd n k; set v := n / d; set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  change d * (((i.val % v) * u) % v) = (i.val * k) % n
  calc d * (((i.val % v) * u) % v)
      = d * ((i.val * u) % v) := by rw [Nat.mod_mul_mod]
    _ = (d * (i.val * u)) % (d * v) := (Nat.mul_mod_mul_left d (i.val * u) v).symm
    _ = (i.val * (d * u)) % (d * v) := by ring_nf
    _ = (i.val * k) % n := by rw [hk_eq, hn_eq]

private lemma card_filter_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun l : Fin n ↦ a ≤ l.val ∧ l.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun l _ ↦ l.val)
    (fun l hl ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hl).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
  have hm' := Finset.mem_Ico.mp hm
  exact ⟨⟨m, lt_of_lt_of_le hm'.2 hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

/-! ### Proposition 6.1(i): Ride counts in `cyclicMatrix n k` -/

/-- When `k = 0`, every traveller has `0` cycle rides in `cyclicMatrix n 0`. -/
theorem rowRides_cyclicMatrix_zero (n : ℕ) (i : Fin n) :
    rowRides (cyclicMatrix n 0) i = 0 := by
  rw [rowRides_def]
  have hf : (Finset.univ.filter fun j : Fin n ↦
      if hj : j.val + 1 < n then
        cyclicMatrix n 0 i j = 0 ∧ cyclicMatrix n 0 i ⟨j.val + 1, hj⟩ = 1
      else False) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hj with hlt
    have : cyclicMatrix n 0 i ⟨j.val + 1, hlt⟩ = 0 := by simp
    omega
  rw [hf, Finset.card_empty, add_zero]
  split_ifs with hn h0
  · have : cyclicMatrix n 0 i ⟨0, hn⟩ = 0 := by simp
    omega
  all_goals rfl

/-- When `0 < n` and `k = n`, every traveller rides every stage continuously (`1` ride). -/
theorem rowRides_cyclicMatrix_self {n : ℕ} (hn : 0 < n) (i : Fin n) :
    rowRides (cyclicMatrix n n) i = 1 := by
  rw [rowRides_def]
  have h1 : ∀ j : Fin n, cyclicMatrix n n i j = 1 := fun j ↦
    (cyclicMatrix_eq_one_iff_mod_sub le_rfl i j).mpr (Nat.mod_lt _ hn)
  have hf : (Finset.univ.filter fun j : Fin n ↦
      if hj : j.val + 1 < n then
        cyclicMatrix n n i j = 0 ∧ cyclicMatrix n n i ⟨j.val + 1, hj⟩ = 1
      else False) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hj with hlt
    have := h1 j; omega
  rw [hf, Finset.card_empty, add_zero, dite_eq_left hn, ite_eq_left (h1 ⟨0, hn⟩)]

private lemma card_filter_cyclic_jumps {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n)
    (hs0 : (i.val * k) % n ≠ 0) :
    (Finset.univ.filter fun j : Fin n ↦
      if hj : j.val + 1 < n then
        cyclicMatrix n k i j = 0 ∧ cyclicMatrix n k i ⟨j.val + 1, hj⟩ = 1
      else False).card = 1 := by
  set s := (i.val * k) % n
  have hs : s < n := Nat.mod_lt _ i.pos
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
  rw [Finset.card_eq_one]; refine ⟨⟨s - 1, by omega⟩, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  split_ifs with hlt
  · rw [(isBinaryMatrix_cyclicMatrix n k).eq_zero_iff_ne_one, ne_eq,
      cyclicMatrix_eq_one_iff_interval hkn, cyclicMatrix_eq_one_iff_interval hkn]
    change (¬ if s + k ≤ n then s ≤ j.val ∧ j.val < s + k else j.val < s + k - n ∨ s ≤ j.val) ∧
      (if s + k ≤ n then s ≤ j.val + 1 ∧ j.val + 1 < s + k
        else j.val + 1 < s + k - n ∨ s ≤ j.val + 1) ↔ j.val = (⟨s - 1, by omega⟩ : Fin n).val
    change _ ↔ j.val = s - 1
    split_ifs <;> omega
  · exact ⟨False.elim, fun hj_eq ↦ by
      change j.val = s - 1 at hj_eq
      exfalso; omega⟩

/-- For `1 ≤ k < n`, traveller `i` has `1` cycle ride in `cyclicMatrix n k` if
`(i * k) % n + k ≤ n`, and `2` cycle rides otherwise. -/
theorem rowRides_cyclicMatrix_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    rowRides (cyclicMatrix n k) i = if (i.val * k) % n + k ≤ n then 1 else 2 := by
  have hn : 0 < n := i.pos
  set s := (i.val * k) % n
  have hs : s < n := Nat.mod_lt _ hn
  rw [rowRides_def, dite_eq_left hn]
  by_cases hwrap : s + k ≤ n
  · rw [ite_eq_left hwrap]
    by_cases hs0 : s = 0
    · have h0 : cyclicMatrix n k i ⟨0, hn⟩ = 1 := by
        rw [cyclicMatrix_eq_one_iff_interval hkn, ite_eq_left hwrap]
        change s ≤ 0 ∧ 0 < s + k; omega
      have hf : (Finset.univ.filter fun j : Fin n ↦
          if hj : j.val + 1 < n then
            cyclicMatrix n k i j = 0 ∧ cyclicMatrix n k i ⟨j.val + 1, hj⟩ = 1
          else False) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        split_ifs at hj with hlt
        have hj1 := (cyclicMatrix_eq_one_iff_interval hkn i ⟨j.val + 1, hlt⟩).mp hj.2
        rw [ite_eq_left hwrap] at hj1
        have hj0 : cyclicMatrix n k i j = 1 := by
          rw [cyclicMatrix_eq_one_iff_interval hkn, ite_eq_left hwrap]
          change s ≤ j.val ∧ j.val < s + k
          change s ≤ j.val + 1 ∧ j.val + 1 < s + k at hj1; omega
        omega
      rw [ite_eq_left h0, hf, Finset.card_empty]
    · have h0 : cyclicMatrix n k i ⟨0, hn⟩ ≠ 1 := by
        rw [ne_eq, cyclicMatrix_eq_one_iff_interval hkn, ite_eq_left hwrap]
        change ¬ (s ≤ 0 ∧ 0 < s + k); omega
      rw [ite_eq_right h0, card_filter_cyclic_jumps hk1 hkn i hs0]
  · rw [ite_eq_right hwrap]
    have h0 : cyclicMatrix n k i ⟨0, hn⟩ = 1 := by
      rw [cyclicMatrix_eq_one_iff_interval hkn, ite_eq_right hwrap]
      change 0 < s + k - n ∨ s ≤ 0; omega
    rw [ite_eq_left h0, card_filter_cyclic_jumps hk1 hkn i (by omega)]

/-- For `1 ≤ k < n`, exactly `k - gcd(n, k)` travellers have `2` cycle rides in
`cyclicMatrix n k`. -/
theorem card_two_rides_cyclicMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 2).card =
      k - Nat.gcd n k := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk1
  set v := n / d; set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hu_pos : 0 < u := by
    by_contra hu0; rw [Nat.eq_zero_of_not_pos hu0, mul_zero] at hk_eq; omega
  have hle : u ≤ v := Nat.le_of_mul_le_mul_left (by rw [hk_eq, hn_eq]; exact hkn.le) hd_pos
  let e := gcdCosetEquiv hn hk1
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 2).card =
      ((Finset.univ : Finset (Fin d × Fin v)).filter fun p ↦ v - u < p.2.val).card := by
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        rowRides_cyclicMatrix_of_lt hk1 hkn] at hi ⊢
      have hgt : ¬ (i.val * k) % n + k ≤ n := by split_ifs at hi <;> omega
      have : d * v < d * ((e i).2.val + u) := by
        rw [mul_add, hn_eq, hk_eq, gcdCosetEquiv_snd hn hk1 i]; exact lt_of_not_ge hgt
      have hlt : v < (e i).2.val + u := (Nat.mul_lt_mul_left hd_pos).mp this
      have hr_lt : (e i).2.val < v := (e i).2.isLt
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        rowRides_cyclicMatrix_of_lt hk1 hkn]
      have hsnd := gcdCosetEquiv_snd hn hk1 (e.symm p)
      rw [e.apply_symm_apply p] at hsnd
      have hp_lt : p.2.val < v := p.2.isLt
      have hlt : d * v < d * (p.2.val + u) := (Nat.mul_lt_mul_left hd_pos).mpr (by omega)
      rw [mul_add, hn_eq, hk_eq, hsnd] at hlt
      rw [ite_eq_right (not_le_of_gt hlt)]
  have hprod : ((Finset.univ : Finset (Fin d × Fin v)).filter fun p ↦ v - u < p.2.val) =
      (Finset.univ : Finset (Fin d)) ×ˢ
        ((Finset.univ : Finset (Fin v)).filter fun r : Fin v ↦ v - u + 1 ≤ r.val ∧ r.val < v) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    have := p.2.isLt
    omega
  rw [hfilt, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_filter_Ico v (v - u + 1) v le_rfl]
  rw [show v - (v - u + 1) = u - 1 by omega, Nat.mul_sub_left_distrib, mul_one, hk_eq]

/-- For `1 ≤ k < n`, exactly `n - k + gcd(n, k)` travellers have `1` cycle ride in
`cyclicMatrix n k`. -/
theorem card_one_ride_cyclicMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 1).card =
      n - k + Nat.gcd n k := by
  have hd : Nat.gcd n k ≤ k := Nat.gcd_le_right n hk1
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 1)
      (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 2) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hunion : (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 1) ∪
      (Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 2) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      rowRides_cyclicMatrix_of_lt hk1 hkn]; split_ifs <;> simp
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin,
    card_two_rides_cyclicMatrix hk1 hkn] at hcard; omega

/-- For every `k ≤ n`, the total number of cycle rides in `cyclicMatrix n k` is
`n + k - gcd(n, k)`. -/
theorem totalRides_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    totalRides (cyclicMatrix n k) = n + k - Nat.gcd n k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [totalRides_def, rowRides_cyclicMatrix_zero]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases eq_or_lt_of_le hk with rfl | hkn
    · simp [totalRides_def, rowRides_cyclicMatrix_self hk1]
    · rw [totalRides_def]
      set S₁ := Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 1
      set S₂ := Finset.univ.filter fun i : Fin n ↦ rowRides (cyclicMatrix n k) i = 2
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i h1 h2; simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, rowRides_cyclicMatrix_of_lt hk1 hkn]; split_ifs <;> simp
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ S₁, rowRides (cyclicMatrix n k) i = S₁.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
          Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ i ∈ S₂, rowRides (cyclicMatrix n k) i = 2 * S₂.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2, card_one_ride_cyclicMatrix hk1 hkn, card_two_rides_cyclicMatrix hk1 hkn]
      have hd : Nat.gcd n k ≤ k := Nat.gcd_le_right n hk1
      omega

/-! ### Proposition 6.1(ii): Physical cyclic execution, bicycle mounts, and counterexample -/

/-- Number of occasions on which bicycle `m : Fin k` is mounted during execution `exec`: stage `0`
if ridden initially, plus every stage `j > 0` whose rider of `m` did not ride `m` on `j - 1`. -/
noncomputable def bikeMounts {n k : ℕ} {vw vc : ℝ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) (m : Fin k) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦
    ∃ (i : Fin n) (h : S i j = true), exec.bike i j h = m ∧
      (0 < j.val →
        ∀ (hp : S i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = true),
          exec.bike i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ hp ≠ m)).card

/-- Definitional unfolding of `bikeMounts`. -/
theorem bikeMounts_def {n k : ℕ} {vw vc : ℝ} {S : Scheme n}
    (exec : SchemeExecution vw vc k S) (m : Fin k) :
    bikeMounts exec m = by
      classical
      exact (Finset.univ.filter fun j : Fin n ↦
        ∃ (i : Fin n) (h : S i j = true), exec.bike i j h = m ∧
          (0 < j.val →
            ∀ (hp : S i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = true),
              exec.bike i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ hp ≠ m)).card :=
  by rfl

private lemma existsUnique_rider_of_isColKUniform {n k : ℕ} {vw vc : ℝ} {S : Scheme n}
    (hCol : IsColKUniform k (incidenceMatrix S)) (exec : SchemeExecution vw vc k S)
    (j : Fin n) (m : Fin k) :
    ∃ (i : Fin n) (h : S i j = true), exec.bike i j h = m := by
  classical
  let A := { i : Fin n // S i j = true }
  have hcard : Fintype.card A = k := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun i : Fin n ↦ S i j = true) =
        Finset.univ.filter fun i : Fin n ↦ incidenceMatrix S i j = 1 := by ext i; simp
    rw [heq, hCol.card_filter_eq j]
  let f : A → Fin k := fun x ↦ exec.bike x.1 j x.2
  have hinj : Function.Injective f := fun x₁ x₂ hx ↦
    Subtype.ext (exec.bike_inj j x₁.1 x₂.1 x₁.2 x₂.2 hx)
  obtain ⟨⟨i, hi⟩, him⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [hcard, Fintype.card_fin]⟩).2 m
  exact ⟨i, hi, him⟩

/-- For any column-`k`-uniform scheme (`0 < n`), `bikeMounts exec m` equals `1` plus the number
of intermediate staging posts `(j, j + 1)` at which bicycle `m` changes rider. -/
theorem bikeMounts_eq_one_add_card_handovers {n k : ℕ} (hn : 0 < n) {vw vc : ℝ} {S : Scheme n}
    (hCol : IsColKUniform k (incidenceMatrix S)) (exec : SchemeExecution vw vc k S)
    (m : Fin k) :
    bikeMounts exec m = by
      classical
      exact 1 + (Finset.univ.filter fun j : Fin n ↦
        ∃ (hj : j.val + 1 < n) (i₁ i₂ : Fin n) (h₁ : S i₁ j = true)
          (h₂ : S i₂ ⟨j.val + 1, hj⟩ = true),
          exec.bike i₁ j h₁ = m ∧ exec.bike i₂ ⟨j.val + 1, hj⟩ h₂ = m ∧ i₁ ≠ i₂).card := by
  classical
  rw [bikeMounts_def]
  have hbike_congr : ∀ {i a b : Fin n} (hab : a = b) (ha : S i a = true) (hb : S i b = true),
      exec.bike i a ha = exec.bike i b hb := by
    rintro i a _ rfl ha hb; rfl
  set F := Finset.univ.filter fun j : Fin n ↦
    ∃ (i : Fin n) (h : S i j = true), exec.bike i j h = m ∧
      (0 < j.val →
        ∀ (hp : S i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = true),
          exec.bike i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ hp ≠ m)
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨i, hi, him⟩ := existsUnique_rider_of_isColKUniform hCol exec ⟨0, hn⟩ m
    exact ⟨i, hi, him, fun h0 _ _ ↦ absurd h0 (lt_irrefl 0)⟩
  rw [← Finset.card_erase_add_one h0_mem, add_comm]; congr 1
  refine Finset.card_bij (fun j _ ↦ ⟨j.val - 1, by omega⟩) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, F] at hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.ext_iff.ne.mp hj.1)
    obtain ⟨i₂, h₂, him₂, hdiff⟩ := hj.2
    let p : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hp_lt : p.val + 1 < n := by dsimp [p]; omega
    obtain ⟨i₁, h₁, him₁⟩ := existsUnique_rider_of_isColKUniform hCol exec p m
    have hne : i₁ ≠ i₂ := fun heq ↦ by
      subst heq
      exact hdiff hpos h₁ him₁
    have hj_eq : (⟨p.val + 1, hp_lt⟩ : Fin n) = j := by ext; simp [p]; omega
    have h₂' : S i₂ ⟨p.val + 1, hp_lt⟩ = true := hj_eq.symm ▸ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp_lt, i₁, i₂, h₁, h₂', him₁, (hbike_congr hj_eq h₂' h₂).trans him₂, hne⟩
  · simp only [Finset.mem_erase, F] at hj₁ hj₂
    have hpos₁ : 0 < j₁.val := Nat.pos_of_ne_zero (Fin.ext_iff.ne.mp hj₁.1)
    have hpos₂ : 0 < j₂.val := Nat.pos_of_ne_zero (Fin.ext_iff.ne.mp hj₂.1)
    have h1 : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val h
    ext; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hj_lt, i₁, i₂, h₁, h₂, him₁, him₂, hne⟩ := hj
    refine ⟨⟨j.val + 1, hj_lt⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, F]
    refine ⟨Fin.ext_iff.ne.mpr (Nat.succ_ne_zero j.val), i₂, h₂, him₂, fun _ hp heq ↦ ?_⟩
    have hpj : (⟨(j.val + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj_lt⟩ : Fin n) = j := by
      ext; simp
    have hp' : S i₂ j = true := hpj ▸ hp
    have heq' : exec.bike i₂ j hp' = m := (hbike_congr hpj.symm hp' hp).trans heq
    exact hne (exec.bike_inj j i₁ i₂ h₁ hp' (him₁.trans heq'.symm))

private lemma cyclicScheme_part01_start {n k : ℕ} (hk : k ≤ n) (j : Fin n)
    (hj : j.val + 1 < n) {i' : Fin n} (h0 : cyclicScheme n k i' j ≠ true)
    (h1 : cyclicScheme n k i' ⟨j.val + 1, hj⟩ = true) :
    k < n ∧ (i'.val * k) % n = j.val + 1 := by
  have hk_lt : k < n := by
    by_contra hge
    have hkn : k = n := le_antisymm hk (not_lt.mp hge); subst hkn
    exact h0 (by
      rw [cyclicScheme_apply, decide_eq_true_eq, ← cyclicMatrix_eq_one_iff]
      exact (cyclicMatrix_eq_one_iff_mod_sub le_rfl i' j).mpr (Nat.mod_lt _ i'.pos))
  simp only [cyclicScheme_apply, ne_eq, decide_eq_true_eq] at h0 h1
  obtain ⟨a, ha_lt, ha_eq⟩ := h1
  have ha0 : a = 0 := by
    by_contra hne; have hap : 1 ≤ a := Nat.pos_of_ne_zero hne
    have hprev : (i'.val * k + (a - 1)) % n = j.val := by
      have hid : i'.val * k + (a - 1) + 1 = i'.val * k + a := by omega
      have hd1 : (i'.val * k + (a - 1)) + 1 ≡ j.val + 1 [MOD n] := by
        change ((i'.val * k + (a - 1)) + 1) % n = (j.val + 1) % n
        rw [hid, ha_eq, Nat.mod_eq_of_lt hj]
      have hd2 := Nat.ModEq.add_right_cancel' 1 hd1
      change (i'.val * k + (a - 1)) % n = j.val % n at hd2
      rwa [Nat.mod_eq_of_lt j.isLt] at hd2
    exact h0 ⟨a - 1, by omega, hprev⟩
  subst ha0; rw [add_zero] at ha_eq; exact ⟨hk_lt, ha_eq⟩

private lemma cyclicMatrix_prev_eq_one_of_part01 {n k : ℕ} (hk : k ≤ n) (j : Fin n)
    (hj : j.val + 1 < n) {i' : Fin n} (h0 : cyclicScheme n k i' j ≠ true)
    (h1 : cyclicScheme n k i' ⟨j.val + 1, hj⟩ = true) :
    cyclicScheme n k ⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩ j = true := by
  obtain ⟨_, ha_eq⟩ := cyclicScheme_part01_start hk j hj h0 h1
  have hk1 : 1 ≤ k := by
    rw [cyclicScheme_apply, decide_eq_true_eq] at h1; obtain ⟨a, ha, _⟩ := h1; omega
  rw [cyclicScheme_apply, decide_eq_true_eq]; refine ⟨k - 1, by omega, ?_⟩
  let i : Fin n := ⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩
  have hi_succ : (i.val + 1) % n = i'.val := by
    dsimp [i]; rw [Nat.mod_add_mod]
    rw [show i'.val + n - 1 + 1 = i'.val + n by have := i'.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i'.isLt]
  have hik : (i.val * k + (k - 1) + 1) % n = j.val + 1 := by
    rw [show i.val * k + (k - 1) + 1 = (i.val + 1) * k by
      rw [add_assoc, Nat.sub_add_cancel hk1, add_mul, one_mul],
      ← Nat.mod_mul_mod, hi_succ, ha_eq]
  have hd2 := Nat.ModEq.add_right_cancel' 1 (by
    change ((i.val * k + (k - 1)) + 1) % n = (j.val + 1) % n
    rw [hik, Nat.mod_eq_of_lt hj] : (i.val * k + (k - 1)) + 1 ≡ j.val + 1 [MOD n])
  change (i.val * k + (k - 1)) % n = j.val % n at hd2
  rwa [Nat.mod_eq_of_lt j.isLt] at hd2

private lemma cyclicMatrix_prev_next_eq_zero {n k : ℕ} (hk : k ≤ n) (j : Fin n)
    (hj : j.val + 1 < n) {i' : Fin n} (h0 : cyclicScheme n k i' j ≠ true)
    (h1 : cyclicScheme n k i' ⟨j.val + 1, hj⟩ = true) :
    cyclicScheme n k ⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩ ⟨j.val + 1, hj⟩ ≠ true := by
  obtain ⟨hk_lt, ha_eq⟩ := cyclicScheme_part01_start hk j hj h0 h1
  simp only [cyclicScheme_apply, ne_eq, decide_eq_true_eq]
  rintro ⟨b, hb_lt, hb_eq⟩
  let i : Fin n := ⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩
  have hi_succ : (i.val + 1) % n = i'.val := by
    dsimp [i]; rw [Nat.mod_add_mod]
    rw [show i'.val + n - 1 + 1 = i'.val + n by have := i'.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i'.isLt]
  have hik : (i.val * k + k) % n = j.val + 1 := by
    rw [show i.val * k + k = (i.val + 1) * k by ring, ← Nat.mod_mul_mod, hi_succ, ha_eq]
  have hbk := Nat.ModEq.add_left_cancel' (i.val * k) (by
    change (i.val * k + b) % n = (i.val * k + k) % n; rw [hb_eq, hik] :
    i.val * k + b ≡ i.val * k + k [MOD n])
  change b % n = k % n at hbk
  rw [Nat.mod_eq_of_lt (lt_trans hb_lt hk_lt), Nat.mod_eq_of_lt hk_lt] at hbk; omega

private def cyclicPrevRider {n k : ℕ} (hk : k ≤ n) (j : Fin n) (hj : j.val + 1 < n)
    (i' : Fin n) (hi' : cyclicScheme n k i' ⟨j.val + 1, hj⟩ = true) :
    { i : Fin n // cyclicScheme n k i j = true } :=
  if h11 : cyclicScheme n k i' j = true then ⟨i', h11⟩
  else ⟨⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩,
    cyclicMatrix_prev_eq_one_of_part01 hk j hj h11 hi'⟩

private lemma cyclicPrevRider_inj {n k : ℕ} (hk : k ≤ n) (j : Fin n) (hj : j.val + 1 < n)
    (i'₁ i'₂ : Fin n) (h₁ : cyclicScheme n k i'₁ ⟨j.val + 1, hj⟩ = true)
    (h₂ : cyclicScheme n k i'₂ ⟨j.val + 1, hj⟩ = true)
    (heq : cyclicPrevRider hk j hj i'₁ h₁ = cyclicPrevRider hk j hj i'₂ h₂) :
    i'₁ = i'₂ := by
  dsimp [cyclicPrevRider] at heq
  split_ifs at heq with ha hb
  · exact congrArg Subtype.val heq
  · have hval : i'₁ = ⟨(i'₂.val + n - 1) % n, Nat.mod_lt _ i'₂.pos⟩ :=
      congrArg Subtype.val heq
    exact absurd (hval ▸ h₁) (cyclicMatrix_prev_next_eq_zero hk j hj hb h₂)
  · have hval : (⟨(i'₁.val + n - 1) % n, Nat.mod_lt _ i'₁.pos⟩ : Fin n) = i'₂ :=
      congrArg Subtype.val heq
    exact absurd (hval ▸ h₂) (cyclicMatrix_prev_next_eq_zero hk j hj ha h₁)
  · have hval : (i'₁.val + n - 1) % n = (i'₂.val + n - 1) % n :=
      congrArg (fun x ↦ x.1.val) heq
    have hadd : ((i'₁.val + n - 1) % n + 1) % n = ((i'₂.val + n - 1) % n + 1) % n := by rw [hval]
    rw [Nat.mod_add_mod, Nat.mod_add_mod,
      show i'₁.val + n - 1 + 1 = i'₁.val + n by have := i'₁.isLt; omega,
      show i'₂.val + n - 1 + 1 = i'₂.val + n by have := i'₂.isLt; omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i'₁.isLt,
      Nat.mod_eq_of_lt i'₂.isLt] at hadd
    exact Fin.ext hadd

private def cyclicBikeStage0 {n k : ℕ} (hk : k ≤ n) :
    ∀ (j : ℕ) (hj : j < n) (i : Fin n), cyclicScheme n k i ⟨j, hj⟩ = true →
      { x : Fin n // cyclicScheme n k x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hj⟩ = true }
  | 0, _hj, i, hi => ⟨i, hi⟩
  | j + 1, hj, i', hi' =>
    let prev := cyclicPrevRider hk ⟨j, Nat.lt_of_succ_lt hj⟩ hj i' hi'
    cyclicBikeStage0 hk j (Nat.lt_of_succ_lt hj) prev.1 prev.2

private lemma cyclicBikeStage0_inj {n k : ℕ} (hk : k ≤ n) :
    ∀ (j : ℕ) (hj : j < n) (i₁ i₂ : Fin n)
      (h₁ : cyclicScheme n k i₁ ⟨j, hj⟩ = true)
      (h₂ : cyclicScheme n k i₂ ⟨j, hj⟩ = true),
      cyclicBikeStage0 hk j hj i₁ h₁ = cyclicBikeStage0 hk j hj i₂ h₂ → i₁ = i₂ := by
  intro j
  induction j with
  | zero => intro _ _ _ _ _ hb; exact congrArg Subtype.val hb
  | succ j ih =>
    intro hj i₁ i₂ h₁ h₂ hb
    dsimp [cyclicBikeStage0] at hb
    exact cyclicPrevRider_inj hk ⟨j, Nat.lt_of_succ_lt hj⟩ hj i₁ i₂ h₁ h₂
      (Subtype.ext (ih (Nat.lt_of_succ_lt hj) _ _ _ _ hb))

private noncomputable def cyclicStage0Equiv {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    { x : Fin n // cyclicScheme n k x ⟨0, hn⟩ = true } ≃ Fin k := by
  classical
  have hK := (isKUniform_cyclicMatrix hk).isColKUniform
  have hcard : Fintype.card { x : Fin n // cyclicScheme n k x ⟨0, hn⟩ = true } = k := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun x : Fin n ↦ cyclicScheme n k x ⟨0, hn⟩ = true) =
        Finset.univ.filter fun x : Fin n ↦ cyclicMatrix n k x ⟨0, hn⟩ = 1 := by ext x; simp
    rw [heq, hK.card_filter_eq ⟨0, hn⟩]
  exact Fintype.equivFinOfCardEq hcard

/-- Explicit optimal physical execution `cyclicExecution` of `cyclicScheme n k` (`k ≤ n`)
with speeds `0 < vw < vc`, passing each bicycle from `i ∈ partSet10` to `(i + 1) mod n ∈ partSet01`
at intermediate staging posts and holding `i ∈ partSet11` on the same bicycle. -/
noncomputable def cyclicExecution (vw vc : ℝ) (n k : ℕ) (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) :
    SchemeExecution vw vc k (cyclicScheme n k) where
  arr := unstalledArrival vw vc (cyclicMatrix n k)
  dep := fun i j ↦ unstalledArrival vw vc (cyclicMatrix n k) i j.castSucc
  bike := fun i j h ↦ cyclicStage0Equiv j.pos hk (cyclicBikeStage0 hk j.val j.isLt i h)
  arr_zero := unstalledArrival_zero vw vc (cyclicMatrix n k)
  arr_le_dep := fun _ _ ↦ le_rfl
  arr_succ := fun i j ↦ by
    rw [unstalledArrival_succ_eq_add vw vc (isBinaryMatrix_cyclicMatrix n k) i j]
    rcases Bool.dichotomy (cyclicScheme n k i j) with h | h
    · have hm : cyclicMatrix n k i j ≠ 1 := by simpa [cyclicScheme_apply] using h
      rw [h, ite_eq_right hm]; simp
    · have hm : cyclicMatrix n k i j = 1 := by simpa [cyclicScheme_apply] using h
      rw [h, ite_eq_left hm]; simp
  bike_inj := fun j i₁ i₂ h₁ h₂ hb ↦
    cyclicBikeStage0_inj hk j.val j.isLt i₁ i₂ h₁ h₂ ((cyclicStage0Equiv j.pos hk).injective hb)
  bike_handover := fun j hj i' h' ↦ by
    let prev := cyclicPrevRider hk j hj i' h'
    refine ⟨prev.1, prev.2, rfl, ?_⟩
    have hcast : (⟨j.val + 1, hj⟩ : Fin n).castSucc = j.succ := by ext; simp
    rw [hcast, unstalledArrival_succ_le_iff hvw hvc]
    by_cases h11 : cyclicScheme n k i' j = true
    · have hp : prev.1 = i' := by dsimp [prev, cyclicPrevRider]; rw [dite_eq_left h11]
      rw [hp]
    · have hi'01 : i' ∈ partSet01 (cyclicMatrix n k) j hj := (mem_partSet01 _ j hj i').mpr
        ⟨by
          rw [cyclicMatrix_eq_zero_iff]
          exact fun hex ↦ h11 (by simpa [cyclicScheme_apply] using hex),
         by simpa [cyclicScheme_apply] using h'⟩
      have hi10 : prev.1 ∈ partSet10 (cyclicMatrix n k) j hj := by
        have hp_eq : prev.1 = ⟨(i'.val + n - 1) % n, Nat.mod_lt _ i'.pos⟩ := by
          dsimp [prev, cyclicPrevRider]; rw [dite_eq_right h11]
        refine (mem_partSet10 _ j hj prev.1).mpr ⟨by simpa [cyclicScheme_apply] using prev.2, ?_⟩
        rw [hp_eq, cyclicMatrix_eq_zero_iff]
        exact fun hex ↦ cyclicMatrix_prev_next_eq_zero hk j hj h11 h'
          (by simpa [cyclicScheme_apply] using hex)
      rw [partialRowSum_cyclicMatrix_of_mem_partSet01 hk hj hi'01,
        partialRowSum_cyclicMatrix_of_mem_partSet10 hk hj hi10]; omega

/-- Arrival times of `cyclicExecution` equal `unstalledArrival`. -/
@[simp]
theorem cyclicExecution_arr (vw vc : ℝ) (n k : ℕ) (hk : k ≤ n) (hvw : 0 < vw) (hvc : vw < vc) :
    (cyclicExecution vw vc n k hk hvw hvc).arr = unstalledArrival vw vc (cyclicMatrix n k) := by
  rfl

/-- Departure times of `cyclicExecution` equal `unstalledArrival` at `j.castSucc`. -/
@[simp]
theorem cyclicExecution_dep (vw vc : ℝ) (n k : ℕ) (hk : k ≤ n) (hvw : 0 < vw) (hvc : vw < vc)
    (i j : Fin n) :
    (cyclicExecution vw vc n k hk hvw hvc).dep i j =
      unstalledArrival vw vc (cyclicMatrix n k) i j.castSucc := by
  rfl

/-- `cyclicExecution` achieves the theoretical minimum makespan `optimalTime n k vw vc`. -/
theorem makespan_cyclicExecution (vw vc : ℝ) (n k : ℕ) [NeZero n] (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) :
    makespan (cyclicExecution vw vc n k hk hvw hvc) = optimalTime n k vw vc :=
  (makespan_eq_optimalTime_iff hvw hvc (cyclicExecution vw vc n k hk hvw hvc)).mpr fun i ↦
    unstalledArrival_last vw vc (isKUniform_cyclicMatrix hk).isRowKUniform i

/-- Every bicycle `m : Fin k` has a unique stage-`0` rider under `cyclicExecution` (`1 ≤ k ≤ n`). -/
theorem existsUnique_stageZeroRider_cyclicExecution (vw vc : ℝ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ n) (hvw : 0 < vw) (hvc : vw < vc) (m : Fin k) :
    ∃! i : Fin n, ∃ h : cyclicScheme n k i ⟨0, lt_of_lt_of_le hk1 hk⟩ = true,
      (cyclicExecution vw vc n k hk hvw hvc).bike i ⟨0, lt_of_lt_of_le hk1 hk⟩ h = m := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hk
  let e := cyclicStage0Equiv hn hk
  let x := e.symm m
  refine ⟨x.1, ⟨x.2, e.apply_symm_apply m⟩, fun y ⟨hy, hby⟩ ↦ ?_⟩
  exact congrArg Subtype.val (e.injective ((hby : e ⟨y, hy⟩ = m).trans (e.apply_symm_apply m).symm))

/-- For `k ≤ n` and any traveller `i` cycling stage `0`, there is a unique `c` with
`1 ≤ c ≤ k` and `(i + 1) * k ≡ c [MOD n]`. -/
theorem existsUnique_dismountPost {n k : ℕ} (hk : k ≤ n) (i : Fin n)
    (h0 : cyclicScheme n k i ⟨0, i.pos⟩ = true) :
    ∃! c : ℕ, 1 ≤ c ∧ c ≤ k ∧ (i.val + 1) * k ≡ c [MOD n] := by
  rw [cyclicScheme_apply, decide_eq_true_eq] at h0
  obtain ⟨a, ha_lt, ha_eq⟩ := h0
  have hid : (i.val + 1) * k = i.val * k + a + (k - a) := by rw [add_mul, one_mul]; omega
  have h1 : (i.val + 1) * k ≡ k - a [MOD n] := by
    change ((i.val + 1) * k) % n = (k - a) % n
    rw [hid, Nat.add_mod, ha_eq, zero_add, Nat.mod_mod]
  refine ⟨k - a, ⟨by omega, Nat.sub_le k a, h1⟩, fun c ⟨hc1, hck, hmod⟩ ↦ ?_⟩
  have hcong : k - a ≡ c [MOD n] := h1.symm.trans hmod
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have ha0 : a = 0 := by
      have : (i.val * k + a) % k = 0 := ha_eq
      rwa [mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt] at this
    have hka : k - a = k := by omega
    have hc_eq : c = k := by
      change (k - a) % k = c % k at hcong; rw [hka, Nat.mod_self] at hcong
      by_contra hne; rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hck hne)] at hcong; omega
    rw [hka, hc_eq]
  · change (k - a) % n = c % n at hcong
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcong; exact hcong.symm

private lemma nat_ceil_div_eq {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {n k : ℕ} (hk1 : 1 ≤ k) :
    Nat.ceil ((n : K) / k) = (n + k - 1) / k := by
  have hkK : (0 : K) < k := by exact_mod_cast hk1
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.div_eq_of_lt (by omega : k - 1 < k)]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set m := (n + k - 1) / k
    have hm_pos : 1 ≤ m := Nat.div_pos (by omega : k ≤ n + k - 1) hk1
    rw [Nat.ceil_eq_iff (by omega : m ≠ 0)]
    have hdiv : m * k + (n + k - 1) % k = n + k - 1 := by
      dsimp [m]; rw [mul_comm, Nat.div_add_mod]
    have hmod : (n + k - 1) % k < k := Nat.mod_lt (n + k - 1) hk1
    have hm1 : (m - 1) * k + k = m * k := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (le_mul_of_one_le_left (Nat.zero_le k) hm_pos)]
    exact ⟨by rw [lt_div_iff₀ hkK]; exact_mod_cast (by omega : (m - 1) * k < n),
      by rw [div_le_iff₀ hkK]; exact_mod_cast (by omega : n ≤ m * k)⟩

/-- Ceiling of `(n : ℝ) / k` equals `(n + k - 1) / k` when `1 ≤ k`. -/
theorem nat_ceil_div_eq_real {n k : ℕ} (hk1 : 1 ≤ k) :
    Nat.ceil ((n : ℝ) / k) = (n + k - 1) / k := nat_ceil_div_eq hk1

/-- Ceiling of `(n : ℚ) / k` equals `(n + k - 1) / k` when `1 ≤ k`. -/
theorem nat_ceil_div_eq_rat {n k : ℕ} (hk1 : 1 ≤ k) :
    Nat.ceil ((n : ℚ) / k) = (n + k - 1) / k := nat_ceil_div_eq hk1

private lemma div_step_of_mod_eq_zero {a k : ℕ} (hk1 : 1 ≤ k) (hdiv : (a + 1) % k = 0) :
    (a + 1) / k = a / k + 1 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have ht0 : t ≠ 0 := by intro ht0; subst ht0; rw [mul_zero] at ht; omega
  have hkt : k ≤ k * t := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero ht0)
  have h1 : (a + 1) / k = t := by rw [ht, Nat.mul_div_right _ hk1]
  have h2 : a = k * (t - 1) + (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
  have h3 : a / k = t - 1 := by
    rw [h2, Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
  omega

private lemma div_step_of_mod_ne_zero {a k : ℕ} (hk1 : 1 ≤ k) (hdiv : (a + 1) % k ≠ 0) :
    (a + 1) / k = a / k := by
  have hm := Nat.mod_lt a hk1
  have hrem : a % k + 1 < k := by
    by_contra hge
    have h1 : a + 1 = k * (a / k + 1) := by
      have := Nat.div_add_mod a k; rw [mul_add, mul_one]; omega
    exact hdiv (by rw [h1, Nat.mul_mod_right])
  have h1 : a + 1 = k * (a / k) + (a % k + 1) := by have := Nat.div_add_mod a k; omega
  rw [h1, Nat.mul_add_div hk1, Nat.div_eq_of_lt hrem, add_zero]

private lemma cyclic_rider_trajectory_spec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (i₀ : Fin n) {c : ℕ} (hc1 : 1 ≤ c) (hck : c ≤ k) (hmod : (i₀.val + 1) * k ≡ c [MOD n]) :
    let rider : ℕ → Fin n := fun j ↦
      if j < c then i₀ else ⟨(i₀.val + 1 + (j - c) / k) % n, Nat.mod_lt _ i₀.pos⟩
    ∀ (j : ℕ) (hj : j < n),
      ∃ h : cyclicScheme n k (rider j) ⟨j, hj⟩ = true,
        (cyclicBikeStage0 (hkn.le) j hj (rider j) h).1 = i₀ := by
  intro rider
  have hc_lt_n : c < n := lt_of_le_of_lt hck hkn
  have hmod_c : ((i₀.val + 1) * k) % n = c := by
    have hm : ((i₀.val + 1) * k) % n = c % n := hmod
    rwa [Nat.mod_eq_of_lt hc_lt_n] at hm
  have ha_eq : (i₀.val * k + (k - c)) % n = 0 := by
    have hid : i₀.val * k + (k - c) + c = (i₀.val + 1) * k := by rw [add_mul, one_mul]; omega
    exact Nat.ModEq.add_right_cancel' c (by
      change (i₀.val * k + (k - c) + c) % n = (0 + c) % n
      rw [hid, zero_add, hmod_c, Nat.mod_eq_of_lt hc_lt_n])
  have hrider_cyc : ∀ j (hj : j < n), cyclicScheme n k (rider j) ⟨j, hj⟩ = true := by
    intro j hj; rw [cyclicScheme_apply, decide_eq_true_eq]
    by_cases hjc : j < c
    · simp only [rider, hjc, ↓reduceIte]
      exact ⟨k - c + j, by omega, by
        rw [← add_assoc, ← Nat.mod_add_mod, ha_eq, zero_add, Nat.mod_eq_of_lt hj]⟩
    · simp only [rider, hjc, ↓reduceIte]; have hge : c ≤ j := not_lt.mp hjc
      refine ⟨(j - c) % k, Nat.mod_lt _ hk1, ?_⟩
      calc (((i₀.val + 1 + (j - c) / k) % n) * k + (j - c) % k) % n
          = ((i₀.val + 1 + (j - c) / k) * k + (j - c) % k) % n := by
            rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
        _ = ((i₀.val + 1) * k + (k * ((j - c) / k) + (j - c) % k)) % n := by
            congr 1; ring
        _ = (((i₀.val + 1) * k) % n + (j - c)) % n := by
            rw [Nat.div_add_mod, ← Nat.mod_add_mod]
        _ = j := by rw [hmod_c, Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt hj]
  intro j hj
  induction j with
  | zero => exact ⟨hrider_cyc 0 hj, by simp [cyclicBikeStage0, rider, show 0 < c from hc1]⟩
  | succ j ih =>
    have hj' : j < n := Nat.lt_of_succ_lt hj
    obtain ⟨hprev_cyc, hprev_eq⟩ := ih hj'
    refine ⟨hrider_cyc (j + 1) hj, ?_⟩
    suffices hstep : (cyclicPrevRider (hkn.le) ⟨j, hj'⟩ hj (rider (j + 1))
        (hrider_cyc (j + 1) hj)).1 = rider j by
      have hcongr : ∀ (p q : { x : Fin n // cyclicScheme n k x ⟨j, hj'⟩ = true }),
          p = q → cyclicBikeStage0 hkn.le j hj' p.1 p.2 =
            cyclicBikeStage0 hkn.le j hj' q.1 q.2 := by
        rintro p _ rfl; rfl
      exact (congrArg Subtype.val
        (hcongr _ ⟨rider j, hprev_cyc⟩ (Subtype.ext hstep))).trans hprev_eq
    by_cases hj1c : j + 1 < c
    · have hr_eq : rider (j + 1) = rider j := by simp [rider, hj1c, (by omega : j < c)]
      have hcyc1 : cyclicScheme n k (rider (j + 1)) ⟨j, hj'⟩ = true := by
        rw [hr_eq]; exact hprev_cyc
      dsimp [cyclicPrevRider]; rw [dite_eq_left hcyc1]; exact hr_eq
    · have hge1 : c ≤ j + 1 := not_lt.mp hj1c
      by_cases hdiv : (j + 1 - c) % k = 0
      · have hnot : ¬ cyclicScheme n k (rider (j + 1)) ⟨j, hj'⟩ = true := by
          intro hc; rw [cyclicScheme_apply, decide_eq_true_eq] at hc
          obtain ⟨d, hd_lt, hd_eq⟩ := hc
          have hstart : ((rider (j + 1)).val * k) % n = j + 1 := by
            simp only [rider, hj1c, ↓reduceIte]
            have hmd : ((j + 1 - c) / k) * k = j + 1 - c := by
              have := Nat.div_add_mod (j + 1 - c) k
              rw [hdiv, add_zero, mul_comm] at this; exact this
            calc (((i₀.val + 1 + (j + 1 - c) / k) % n) * k) % n
                = ((i₀.val + 1 + (j + 1 - c) / k) * k) % n := Nat.mod_mul_mod _ _ _
              _ = ((i₀.val + 1) * k + ((j + 1 - c) / k) * k) % n := by congr 1; ring
              _ = (((i₀.val + 1) * k) % n + (j + 1 - c)) % n := by
                  rw [hmd, ← Nat.mod_add_mod]
              _ = j + 1 := by rw [hmod_c, Nat.add_sub_cancel' hge1, Nat.mod_eq_of_lt hj]
          rw [← Nat.mod_add_mod, hstart] at hd_eq
          have hcon : j + (1 + d) ≡ j + 0 [MOD n] := by
            change (j + (1 + d)) % n = (j + 0) % n
            rw [← add_assoc, hd_eq, add_zero]; exact (Nat.mod_eq_of_lt hj').symm
          have h0 := Nat.ModEq.add_left_cancel' j hcon
          change (1 + d) % n = 0 % n at h0
          rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h0; omega
        dsimp [cyclicPrevRider]; rw [dite_eq_right hnot]
        ext
        change ((rider (j + 1)).val + n - 1) % n = (rider j).val
        have hmod_pred : ∀ y : ℕ, ((y + 1) % n + n - 1) % n = y % n := fun y ↦ by
          have hpos : 1 ≤ n := i₀.pos
          have h1 : (((y + 1) % n + n - 1) + 1) % n = (y + 1) % n := by
            rw [show (y + 1) % n + n - 1 + 1 = (y + 1) % n + n by omega,
              Nat.add_mod_right, Nat.mod_mod]
          have h2 : ((y + 1) % n + n - 1) % n = y % n % n :=
            Nat.ModEq.add_right_cancel' 1 (by
              change (((y + 1) % n + n - 1) + 1) % n = (y % n + 1) % n
              rw [h1, Nat.mod_add_mod])
          rwa [Nat.mod_mod] at h2
        by_cases hjc : j < c
        · have hj1_eq : j + 1 = c := by omega
          have hr1 : (rider (j + 1)).val = (i₀.val + 1) % n := by simp [rider, hj1_eq]
          have hr0 : (rider j).val = i₀.val := by simp [rider, hjc]
          rw [hr1, hr0, hmod_pred i₀.val, Nat.mod_eq_of_lt i₀.isLt]
        · have hdiv_step : (j + 1 - c) / k = (j - c) / k + 1 := by
            have h1 : j + 1 - c = (j - c) + 1 := by omega
            rw [h1]; exact div_step_of_mod_eq_zero hk1 (by rwa [← h1])
          have hr1 : (rider (j + 1)).val = (i₀.val + 1 + (j - c) / k + 1) % n := by
            simp [rider, hj1c, hdiv_step, add_assoc]
          have hr0 : (rider j).val = (i₀.val + 1 + (j - c) / k) % n := by
            simp [rider, hjc]
          rw [hr1, hr0]
          exact hmod_pred (i₀.val + 1 + (j - c) / k)
      · have hjc : ¬ j < c := by
          intro hlt; have hj1_eq : j + 1 = c := by omega
          rw [hj1_eq, Nat.sub_self, Nat.zero_mod] at hdiv; exact hdiv rfl
        have hdiv_eq : (j + 1 - c) / k = (j - c) / k := by
          have h1 : j + 1 - c = (j - c) + 1 := by omega
          rw [h1]; exact div_step_of_mod_ne_zero hk1 (by rwa [← h1])
        have hr_eq : rider (j + 1) = rider j := by simp [rider, hj1c, hjc, hdiv_eq]
        have hcyc1 : cyclicScheme n k (rider (j + 1)) ⟨j, hj'⟩ = true := by
          rw [hr_eq]; exact hprev_cyc
        dsimp [cyclicPrevRider]; rw [dite_eq_left hcyc1]; exact hr_eq

private lemma bikeMounts_arith {n k c_m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hc1 : 1 ≤ c_m) (hck : c_m ≤ k) (hrc_div : n % k = 0 → c_m = k) :
    1 + (n - c_m + k - 1) / k =
      if n % k ≤ c_m then (n + k - 1) / k else (n + k - 1) / k + 1 := by
  set q := n / k; set r := n % k
  have hkq : k * q + r = n := Nat.div_add_mod n k
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hq1 : 1 ≤ q := Nat.div_pos hkn.le hk1
  have hkq_ge : k ≤ k * q := le_mul_of_one_le_right (Nat.zero_le k) hq1
  by_cases hrc : r ≤ c_m
  · rw [ite_eq_left hrc]
    by_cases hr0 : r = 0
    · have hc_eq : c_m = k := hrc_div hr0
      rw [show n - c_m + k - 1 = k * (q - 1) + (k - 1) by
          rw [hc_eq, Nat.mul_sub_left_distrib, mul_one]; omega,
        Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero,
        show n + k - 1 = k * q + (k - 1) by omega,
        Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]; omega
    · rw [show n - c_m + k - 1 = k * q + (r + k - 1 - c_m) by omega,
        Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : r + k - 1 - c_m < k), add_zero,
        show n + k - 1 = k * (q + 1) + (r - 1) by rw [mul_add, mul_one]; omega,
        Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : r - 1 < k), add_zero]; omega
  · rw [ite_eq_right hrc]
    rw [show n - c_m + k - 1 = k * (q + 1) + (r - c_m - 1) by rw [mul_add, mul_one]; omega,
      Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : r - c_m - 1 < k), add_zero,
      show n + k - 1 = k * (q + 1) + (r - 1) by rw [mul_add, mul_one]; omega,
      Nat.mul_add_div hk1, Nat.div_eq_of_lt (by omega : r - 1 < k), add_zero]; omega

/-- **Repaired mount-count formula**: for `1 ≤ k ≤ n` and any bicycle `m : Fin k` whose stage-`0`
rider `i_m` satisfies `(i_m + 1) * k ≡ c_m [MOD n]` with `1 ≤ c_m ≤ k`, the number of times
`m` is mounted in `cyclicExecution` is `(n + k - 1) / k` if `n % k ≤ c_m`, and
`(n + k - 1) / k + 1` otherwise. -/
theorem bikeMounts_cyclicExecution (vw vc : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) (m : Fin k) (i_m : Fin n)
    (h0 : cyclicScheme n k i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ = true)
    (hb : (cyclicExecution vw vc n k hk hvw hvc).bike i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ h0 = m)
    {c_m : ℕ} (hc1 : 1 ≤ c_m) (hck : c_m ≤ k) (hmod : (i_m.val + 1) * k ≡ c_m [MOD n]) :
    bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m =
      if n % k ≤ c_m then (n + k - 1) / k else (n + k - 1) / k + 1 := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hk
  let exec := cyclicExecution vw vc n k hk hvw hvc
  have hCol : IsColKUniform k (incidenceMatrix (cyclicScheme n k)) := by
    rw [incidenceMatrix_cyclicScheme]; exact (isKUniform_cyclicMatrix hk).isColKUniform
  rw [bikeMounts_eq_one_add_card_handovers hn hCol exec m]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have hconst : ∀ (j : ℕ) (hj : j < k) (i : Fin k) (h : cyclicScheme k k i ⟨j, hj⟩ = true),
        (cyclicBikeStage0 hk j hj i h).1 = i := by
      intro j hj; induction j with
      | zero => intro i _; rfl
      | succ j ih =>
        intro i h; have hj' : j < k := Nat.lt_of_succ_lt hj
        have hprev : cyclicScheme k k i ⟨j, hj'⟩ = true := by
          rw [cyclicScheme_apply, decide_eq_true_eq, ← cyclicMatrix_eq_one_iff]
          exact (cyclicMatrix_eq_one_iff_mod_sub le_rfl i ⟨j, hj'⟩).mpr (Nat.mod_lt _ hn)
        have hstep : cyclicPrevRider hk ⟨j, hj'⟩ hj i h = ⟨i, hprev⟩ := by
          dsimp [cyclicPrevRider]; rw [dite_eq_left hprev]
        have hcongr : ∀ (p q : { x : Fin k // cyclicScheme k k x ⟨j, hj'⟩ = true }),
            p = q → cyclicBikeStage0 hk j hj' p.1 p.2 =
              cyclicBikeStage0 hk j hj' q.1 q.2 := by
          rintro p _ rfl; rfl
        exact (congrArg Subtype.val (hcongr _ ⟨i, hprev⟩ hstep)).trans (ih hj' i hprev)
    have hfilter_empty : (Finset.univ.filter fun j : Fin k ↦
        ∃ (hj : j.val + 1 < k) (i₁ i₂ : Fin k) (h₁ : cyclicScheme k k i₁ j = true)
          (h₂ : cyclicScheme k k i₂ ⟨j.val + 1, hj⟩ = true),
          exec.bike i₁ j h₁ = m ∧ exec.bike i₂ ⟨j.val + 1, hj⟩ h₂ = m ∧ i₁ ≠ i₂) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
      obtain ⟨hj_lt, i₁, i₂, h₁, h₂, hm₁, hm₂, hne⟩ := hj_mem
      have h0_all : ∀ x : Fin k, cyclicScheme k k x ⟨0, hn⟩ = true := fun x ↦ by
        rw [cyclicScheme_apply, decide_eq_true_eq, ← cyclicMatrix_eq_one_iff]
        exact (cyclicMatrix_eq_one_iff_mod_sub le_rfl x ⟨0, hn⟩).mpr (Nat.mod_lt _ hn)
      have hb1 := (congrArg (cyclicStage0Equiv hn hk)
        (Subtype.ext (hconst j.val j.isLt i₁ h₁) :
          cyclicBikeStage0 hk j.val j.isLt i₁ h₁ = ⟨i₁, h0_all i₁⟩)).symm.trans hm₁
      have hb2 := (congrArg (cyclicStage0Equiv hn hk)
        (Subtype.ext (hconst (j.val + 1) hj_lt i₂ h₂) :
          cyclicBikeStage0 hk (j.val + 1) hj_lt i₂ h₂ = ⟨i₂, h0_all i₂⟩)).symm.trans hm₂
      exact hne (congrArg Subtype.val ((cyclicStage0Equiv hn hk).injective (hb1.trans hb2.symm)))
    rw [hfilter_empty, Finset.card_empty, add_zero, Nat.mod_self, ite_eq_left (Nat.zero_le _)]
    have : (k + k - 1) / k = 1 := by
      rw [show k + k - 1 = k * 1 + (k - 1) by omega, Nat.mul_add_div hk1,
        Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
    exact this.symm
  · let rider : ℕ → Fin n := fun j ↦
      if j < c_m then i_m else ⟨(i_m.val + 1 + (j - c_m) / k) % n, Nat.mod_lt _ hn⟩
    have htraj := cyclic_rider_trajectory_spec hk1 hkn i_m hc1 hck hmod
    have hrider_bike : ∀ (j : Fin n),
        ∃ h : cyclicScheme n k (rider j.val) j = true, exec.bike (rider j.val) j h = m := by
      intro j; obtain ⟨hcyc, hst⟩ := htraj j.val j.isLt
      exact ⟨hcyc, (congrArg (cyclicStage0Equiv j.pos hkn.le) (Subtype.ext hst :
        cyclicBikeStage0 hkn.le j.val j.isLt (rider j.val) hcyc = ⟨i_m, h0⟩)).trans hb⟩
    have hhand_iff : ∀ j : Fin n,
        (∃ (hj : j.val + 1 < n) (i₁ i₂ : Fin n) (h₁ : cyclicScheme n k i₁ j = true)
          (h₂ : cyclicScheme n k i₂ ⟨j.val + 1, hj⟩ = true),
          exec.bike i₁ j h₁ = m ∧ exec.bike i₂ ⟨j.val + 1, hj⟩ h₂ = m ∧ i₁ ≠ i₂) ↔
        (j.val + 1 < n ∧ c_m ≤ j.val + 1 ∧ (j.val + 1 - c_m) % k = 0) := by
      intro j; constructor
      · rintro ⟨hj, i₁, i₂, h₁, h₂, hm₁, hm₂, hne⟩
        obtain ⟨hr₁, hmr₁⟩ := hrider_bike j; obtain ⟨hr₂, hmr₂⟩ := hrider_bike ⟨j.val + 1, hj⟩
        rw [exec.bike_inj j i₁ (rider j.val) h₁ hr₁ (hm₁.trans hmr₁.symm),
          exec.bike_inj ⟨j.val + 1, hj⟩ i₂ (rider (j.val + 1)) h₂ hr₂ (hm₂.trans hmr₂.symm)] at hne
        refine ⟨hj, ?_, ?_⟩
        · by_contra hlt; exact hne (by simp [rider, not_le.mp hlt, (by omega : j.val < c_m)])
        · by_contra hmod0
          have hge1 : c_m ≤ j.val + 1 := by
            by_contra hlt; exact hne (by simp [rider, not_le.mp hlt, (by omega : j.val < c_m)])
          have hjc : ¬ j.val < c_m := by
            intro hlt; have h1 : j.val + 1 = c_m := by omega
            rw [h1, Nat.sub_self, Nat.zero_mod] at hmod0; exact hmod0 rfl
          have hdiv_eq : (j.val + 1 - c_m) / k = (j.val - c_m) / k := by
            have h1 : j.val + 1 - c_m = (j.val - c_m) + 1 := by omega
            rw [h1]; exact div_step_of_mod_ne_zero hk1 (by rwa [← h1])
          exact hne (by simp [rider, not_lt.mpr hge1, hjc, hdiv_eq])
      · rintro ⟨hj, hge, hmod0⟩
        obtain ⟨hr₁, hmr₁⟩ := hrider_bike j; obtain ⟨hr₂, hmr₂⟩ := hrider_bike ⟨j.val + 1, hj⟩
        refine ⟨hj, rider j.val, rider (j.val + 1), hr₁, hr₂, hmr₁, hmr₂, ?_⟩
        have hn2 : 2 ≤ n := by omega
        by_cases hjc : j.val < c_m
        · have hj1_eq : j.val + 1 = c_m := by omega
          simp only [rider, hjc, hj1_eq, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_div,
            add_zero]
          intro heq
          have hv : i_m.val = (i_m.val + 1) % n := congrArg Fin.val heq
          have hi_lt : i_m.val < n := i_m.isLt
          rw [mod_eq_ite_of_lt_two_mul (by omega)] at hv; split_ifs at hv <;> omega
        · have hdiv_step : (j.val + 1 - c_m) / k = (j.val - c_m) / k + 1 := by
            have h1 : j.val + 1 - c_m = (j.val - c_m) + 1 := by omega
            rw [h1]; exact div_step_of_mod_eq_zero hk1 (by rwa [← h1])
          simp only [rider, hjc, not_lt.mpr hge, ↓reduceIte, hdiv_step]
          intro heq
          have hv : (i_m.val + 1 + (j.val - c_m) / k) % n =
              (i_m.val + 1 + ((j.val - c_m) / k + 1)) % n := congrArg Fin.val heq
          set x := (i_m.val + 1 + (j.val - c_m) / k) % n
          have hx_lt : x < n := Nat.mod_lt _ hn
          have hv' : x = (x + 1) % n := by
            dsimp [x]
            rw [Nat.mod_add_mod, show i_m.val + 1 + (j.val - c_m) / k + 1 =
              i_m.val + 1 + ((j.val - c_m) / k + 1) by ring]
            exact hv
          rw [mod_eq_ite_of_lt_two_mul (by omega)] at hv'; split_ifs at hv' <;> omega
    let mcnt := (n - c_m + k - 1) / k
    have heq_m : (n - c_m - 1) / k + 1 = mcnt := by
      have : n - c_m - 1 + 1 * k = n - c_m + k - 1 := by omega
      dsimp [mcnt]; rw [← this, Nat.add_mul_div_right _ _ hk1]
    have hcard : (Finset.univ.filter fun j : Fin n ↦
        ∃ (hj : j.val + 1 < n) (i₁ i₂ : Fin n) (h₁ : cyclicScheme n k i₁ j = true)
          (h₂ : cyclicScheme n k i₂ ⟨j.val + 1, hj⟩ = true),
          exec.bike i₁ j h₁ = m ∧ exec.bike i₂ ⟨j.val + 1, hj⟩ h₂ = m ∧ i₁ ≠ i₂).card = mcnt := by
      rw [show mcnt = (Finset.range mcnt).card from (Finset.card_range mcnt).symm]
      refine Finset.card_bij (fun j _ ↦ (j.val + 1 - c_m) / k) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun t ht ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhand_iff] at hj
        have hmul_lt : ((j.val + 1 - c_m) / k) * k < n - c_m := by
          have := Nat.div_add_mod (j.val + 1 - c_m) k
          rw [hj.2.2, add_zero, mul_comm] at this; omega
        have hlt_m := (Nat.le_div_iff_mul_le hk1).mpr
          (by omega : ((j.val + 1 - c_m) / k) * k ≤ n - c_m - 1)
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhand_iff] at hj₁ hj₂
        have hd1 := Nat.div_add_mod (j₁.val + 1 - c_m) k
        have hd2 := Nat.div_add_mod (j₂.val + 1 - c_m) k
        rw [hj₁.2.2, add_zero] at hd1; rw [hj₂.2.2, add_zero] at hd2
        rw [h] at hd1; ext; omega
      · simp only [Finset.mem_range] at ht
        have htk : t * k < n - c_m := by
          have := (Nat.le_div_iff_mul_le hk1).mp (by omega : t ≤ (n - c_m - 1) / k); omega
        refine ⟨⟨c_m + t * k - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhand_iff]
          rw [show (c_m + t * k - 1) + 1 = c_m + t * k by omega]
          exact ⟨by omega, Nat.le_add_right c_m (t * k),
            by rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left t k⟩
        · dsimp only
          rw [show (c_m + t * k - 1) + 1 = c_m + t * k by omega, Nat.add_sub_cancel_left,
            Nat.mul_div_left t hk1]
    rw [hcard]
    refine bikeMounts_arith hk1 hkn hc1 hck fun hr0 ↦ ?_
    have hk_dvd_n : k ∣ n := Nat.dvd_of_mod_eq_zero hr0
    have hc_mod : (i_m.val + 1) * k % k = c_m % k := by
      have : (i_m.val + 1) * k % n % k = c_m % n % k := congrArg (· % k) hmod
      rwa [Nat.mod_mod_of_dvd _ hk_dvd_n, Nat.mod_mod_of_dvd _ hk_dvd_n] at this
    rw [Nat.mul_mod_left] at hc_mod
    by_contra hne; rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hck hne)] at hc_mod; omega

/-- Real-ceiling form of the repaired mount-count criterion: bicycle `m` is mounted
`Nat.ceil ((n : ℝ) / k)` times if `n % k ≤ c_m` and `Nat.ceil ((n : ℝ) / k) + 1` otherwise. -/
theorem bikeMounts_cyclicExecution_ceil_real (vw vc : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) (m : Fin k) (i_m : Fin n)
    (h0 : cyclicScheme n k i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ = true)
    (hb : (cyclicExecution vw vc n k hk hvw hvc).bike i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ h0 = m)
    {c_m : ℕ} (hc1 : 1 ≤ c_m) (hck : c_m ≤ k) (hmod : (i_m.val + 1) * k ≡ c_m [MOD n]) :
    bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m =
      if n % k ≤ c_m then Nat.ceil ((n : ℝ) / k) else Nat.ceil ((n : ℝ) / k) + 1 := by
  rw [nat_ceil_div_eq_real hk1]
  exact bikeMounts_cyclicExecution vw vc hk1 hk hvw hvc m i_m h0 hb hc1 hck hmod

/-- Rational-ceiling form of the repaired mount-count criterion: bicycle `m` is mounted
`Nat.ceil ((n : ℚ) / k)` times if `n % k ≤ c_m` and `Nat.ceil ((n : ℚ) / k) + 1` otherwise. -/
theorem bikeMounts_cyclicExecution_ceil_rat (vw vc : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) (m : Fin k) (i_m : Fin n)
    (h0 : cyclicScheme n k i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ = true)
    (hb : (cyclicExecution vw vc n k hk hvw hvc).bike i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ h0 = m)
    {c_m : ℕ} (hc1 : 1 ≤ c_m) (hck : c_m ≤ k) (hmod : (i_m.val + 1) * k ≡ c_m [MOD n]) :
    bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m =
      if n % k ≤ c_m then Nat.ceil ((n : ℚ) / k) else Nat.ceil ((n : ℚ) / k) + 1 := by
  rw [nat_ceil_div_eq_rat hk1]
  exact bikeMounts_cyclicExecution vw vc hk1 hk hvw hvc m i_m h0 hb hc1 hck hmod

/-- Biconditional mount-count characterization for `cyclicExecution`: `bikeMounts` equals
`Nat.ceil ((n : ℝ) / k)` or `Nat.ceil ((n : ℝ) / k) + 1`, with the first holding iff
`n % k ≤ c_m`. -/
theorem bikeMounts_cyclicExecution_iff_le (vw vc : ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hvw : 0 < vw) (hvc : vw < vc) (m : Fin k) (i_m : Fin n)
    (h0 : cyclicScheme n k i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ = true)
    (hb : (cyclicExecution vw vc n k hk hvw hvc).bike i_m ⟨0, lt_of_lt_of_le hk1 hk⟩ h0 = m)
    {c_m : ℕ} (hc1 : 1 ≤ c_m) (hck : c_m ≤ k) (hmod : (i_m.val + 1) * k ≡ c_m [MOD n]) :
    (bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m = Nat.ceil ((n : ℝ) / k) ∨
        bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m = Nat.ceil ((n : ℝ) / k) + 1) ∧
      (bikeMounts (cyclicExecution vw vc n k hk hvw hvc) m = Nat.ceil ((n : ℝ) / k) ↔
        n % k ≤ c_m) := by
  rw [bikeMounts_cyclicExecution_ceil_real vw vc hk1 hk hvw hvc m i_m h0 hb hc1 hck hmod]
  by_cases hrc : n % k ≤ c_m <;> simp [hrc]

/-- Counterexample for `(n, k) = (5, 3)` refuting the unshifted congruence `k * i_m ≡ c_m [MOD n]`:
traveller `1` cycles stage `0` and satisfies `3 * 1 ≡ 3 [MOD 5]` with `1 ≤ 3 ≤ 3` and `5 % 3 ≤ 3`,
yet their bicycle is mounted `3 = ⌈5 / 3⌉ + 1 ≠ ⌈5 / 3⌉` times; moreover, traveller `0` also
cycles stage `0` yet `3 * 0 ≡ c [MOD 5]` has no solution in `[1, 3]`. -/
theorem prop6_1_ii_erratum_counterexample {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) :
    let exec := cyclicExecution vw vc 5 3 (by decide) hvw hvc
    let h1 : cyclicScheme 5 3 1 0 = true := by decide
    let m := exec.bike 1 0 h1
    cyclicMatrix 5 3 1 0 = 1 ∧
      3 * 1 ≡ 3 [MOD 5] ∧ 1 ≤ 3 ∧ 3 ≤ 3 ∧ 5 % 3 ≤ 3 ∧
      bikeMounts exec m = 3 ∧
      Nat.ceil ((5 : ℝ) / 3) = 2 ∧
      bikeMounts exec m ≠ Nat.ceil ((5 : ℝ) / 3) ∧
      cyclicMatrix 5 3 0 0 = 1 ∧
      ¬ ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ 3 * 0 ≡ c [MOD 5] := by
  intro exec h1 m
  have hbm : bikeMounts exec m = 3 := by
    rw [bikeMounts_cyclicExecution vw vc (n := 5) (k := 3) (by omega) (by omega)
      hvw hvc m 1 h1 rfl (c_m := 1) (by omega) (by omega) (by decide)]; decide
  have hceil : Nat.ceil ((5 : ℝ) / 3) = 2 := by
    simpa using nat_ceil_div_eq_real (n := 5) (k := 3) (by omega)
  refine ⟨by decide, by decide, by omega, le_rfl, by decide, hbm, hceil, ?_, by decide, ?_⟩
  · omega
  · rintro ⟨c, hc1, hck, hmod⟩; interval_cases c <;> revert hmod <;> decide

end Papers.arxiv_2104_08905
