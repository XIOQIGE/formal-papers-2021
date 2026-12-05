module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.LowerBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Team Numbering Properties (a), (b), and (c)

This module formalizes the team renumbering of Section 3 (`main.tex:216-236`) for an even number
`n ≥ 10` of teams, given a perfect matching `M` and a Hamiltonian cycle `C`:

* Matching alignment: pairs `(2k, 2k + 1)` (`k = 0, …, n / 2 - 1`) form `M`.
* Property (a) (`main.tex:222`): `∑_{j ≥ n - 6} s(j) ≤ 6 * Δ / n`.
* Property (b) (`main.tex:223`): `t(n - 8) + t(n - 7) ≤ 12 * Δ / (n * (n - 6))`, where
  `t(i) := ∑_{j ≥ n - 6} d_{i, j}`.
* Property (c) (`main.tex:224-225`): the even-indexed teams `2k + 1` (`k = 0, …, n / 2 - 5`,
  i.e., `2, 4, …, n - 8` in 1-indexing) appear in that cyclic order as a sublist of `C`, so their
  cyclic tour cost is at most `realCycleCost d C`.

We also record `sum_pairTargetDist_le_sum_gray_starWeight` (the valid inequality version of
`main.tex:235`, where `main.tex` wrote `=` instead of `≤` by omitting distances internal to the
last six teams) together with `strict_ineq_line235_witness` illustrating strict inequality when
those internal distances are positive.

## Main definitions

* `Papers.arxiv_2108_08444.pairTargetDist`: `t(i) := ∑_{j ≥ n - 6} d i j`.
* `Papers.arxiv_2108_08444.evenSubcycleCost`: cyclic sum of distances along the `n / 2 - 4`
  even-indexed teams in `T₁`.

## Main results

* `Papers.arxiv_2108_08444.exists_good_numbering`: existence of a permutation `σ` satisfying
  matching alignment and properties (a), (b), and (c).
* `Papers.arxiv_2108_08444.sum_pairTargetDist_le_sum_gray_starWeight`: valid `≤` bound
  corresponding to `main.tex:235`.
* `Papers.arxiv_2108_08444.strict_ineq_line235_witness`: concrete `n = 10` example where the
  two sides of `main.tex:235` are strictly unequal.
-/

public section

namespace Papers.arxiv_2108_08444

/-- Sum of distances from team `i` to the six highest-indexed teams `{n - 6, …, n - 1}`
(`t(i) := d_{i, n-5} + ⋯ + d_{i, n}` in 1-indexing, `main.tex:227`). -/
def pairTargetDist {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), d i j

theorem pairTargetDist_eq_sum {n : ℕ} (d : Fin n → Fin n → ℝ) (i : Fin n) :
    pairTargetDist d i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), d i j := by rfl

/-- Cyclic tour length along the `B = n / 2 - 4` even-indexed teams `2k + 1` (`k < B`),
corresponding to `d_{2,4} + d_{4,6} + ⋯ + d_{n-10,n-8} + d_{n-8,2}` (`main.tex:649`). -/
def evenSubcycleCost {n : ℕ} (d : Fin n → Fin n → ℝ) (B : ℕ) (hB : 2 * B ≤ n) : ℝ :=
  ∑ k : Fin B,
    d ⟨2 * k.val + 1, by omega⟩ ⟨2 * ((k.val + 1) % B) + 1, by
      have : (k.val + 1) % B < B := Nat.mod_lt _ (Fin.pos k)
      omega⟩

theorem evenSubcycleCost_eq_sum {n : ℕ} (d : Fin n → Fin n → ℝ) (B : ℕ) (hB : 2 * B ≤ n) :
    evenSubcycleCost d B hB =
      ∑ k : Fin B,
        d ⟨2 * k.val + 1, by omega⟩ ⟨2 * ((k.val + 1) % B) + 1, by
          have : (k.val + 1) % B < B := Nat.mod_lt _ (Fin.pos k)
          omega⟩ := by rfl

/-- Matching weight of `stdMatching heven` equals the sum over pairs `(2k, 2k + 1)`. -/
theorem matchingWeight_stdMatching {n : ℕ} (heven : Even n)
    {d : Fin n → Fin n → ℝ} (hsymm : ∀ u v, d u v = d v u) :
    matchingWeight d (stdMatching heven) =
      ∑ k : Fin (n / 2),
        d ⟨2 * k.val, by obtain ⟨m, hm⟩ := heven; omega⟩
          ⟨2 * k.val + 1, by obtain ⟨m, hm⟩ := heven; omega⟩ := by
  have hm_ex : ∃ m, n = m + m := heven
  obtain ⟨m, hm⟩ := hm_ex
  rw [matchingWeight_eq_half_sum]
  have hpart : ∑ i : Fin n, d i ((stdMatching heven).val i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0),
        d i ((stdMatching heven).val i)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬(i.val % 2 = 0)),
        d i ((stdMatching heven).val i)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val % 2 = 0) _).symm
  have hev : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0),
      d i ((stdMatching heven).val i) =
      ∑ k : Fin (n / 2), d ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun k _ => ⟨2 * k.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ _ k₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro k _
      have hstd : (stdMatching heven).val ⟨2 * k.val, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ := by
        apply Fin.ext
        rw [stdMatching_val_apply heven]
        simp
      rw [hstd]
  have hodd : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬(i.val % 2 = 0)),
      d i ((stdMatching heven).val i) =
      ∑ k : Fin (n / 2), d ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun k _ => ⟨2 * k.val + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro k₁ _ k₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro k _
      have hstd : (stdMatching heven).val ⟨2 * k.val + 1, by omega⟩ = ⟨2 * k.val, by omega⟩ := by
        apply Fin.ext
        rw [stdMatching_val_apply heven]
        simp
      rw [hstd, hsymm]
  rw [hpart, hev, hodd]
  ring

/-- Valid inequality version of `main.tex:235`: the sum of `t(i)` over the first `n - 6` teams
is at most the sum of `s(j)` over the last six teams (strictly smaller whenever the last six teams
have positive mutual distances). -/
theorem sum_pairTargetDist_le_sum_gray_starWeight {n : ℕ}
    {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 6), pairTargetDist d i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), starWeight d j := by
  simp_rw [pairTargetDist_eq_sum, starWeight_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  calc
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 6), d i j
      = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 6), d j i :=
        Finset.sum_congr rfl fun i _ => hsymm i j
    _ ≤ ∑ i ∈ Finset.univ.erase j, d j i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnonneg j i)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ i⟩

/-- Concrete witness on `n = 10` (unit metric `d(u, v) = 1` for `u ≠ v`) showing that the two
sides of `main.tex:235` are strictly unequal (`24 < 54`). -/
theorem strict_ineq_line235_witness :
    let d : Fin 10 → Fin 10 → ℝ := fun u v => if u = v then 0 else 1
    (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 10 - 6), pairTargetDist d i) <
      ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val), starWeight d j := by
  intro d
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 10 - 6), pairTargetDist d i) =
      24 := by
    have ht : ∀ i ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 10 - 6),
        pairTargetDist d i = 6 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [pairTargetDist_eq_sum]
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val), d i j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : i ≠ j := fun h => by subst h; omega
          simp [d, hne]
      rw [hcongr, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val)).card = 6 := by decide
      rw [hcard]; norm_num
    rw [Finset.sum_congr rfl ht, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun i : Fin 10 => i.val < 10 - 6)).card = 4 := by decide
    rw [hcard]; norm_num
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val), starWeight d j) =
      54 := by
    simp only [starWeight_eq_sum, d]
    have hs : ∀ j : Fin 10, ∑ i ∈ Finset.univ.erase j, (if j = i then (0 : ℝ) else 1) = 9 := by
      intro j
      have hcongr : ∑ i ∈ Finset.univ.erase j, (if j = i then (0 : ℝ) else 1) =
          ∑ _i ∈ Finset.univ.erase j, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
          simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hs]
    rw [Finset.sum_const]
    have hcard : (Finset.univ.filter (fun j : Fin 10 => 10 - 6 ≤ j.val)).card = 6 := by decide
    rw [hcard]
    norm_num
  linarith

/-! ### Helper: converting a permutation of `List.finRange n` into `Equiv.Perm (Fin n)` -/

private noncomputable def permOfList {n : ℕ} (L : List (Fin n))
    (hperm : L.Perm (List.finRange n)) : Equiv.Perm (Fin n) :=
  have hlen : L.length = n := by simpa using hperm.length_eq
  have hnd : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  Equiv.ofBijective (fun i : Fin n => L.get (i.cast hlen.symm))
    (Finite.injective_iff_bijective.mp fun i j hij => by
      have hcast := (List.nodup_iff_injective_get.mp hnd) hij
      exact Fin.ext (by simpa using congrArg Fin.val hcast))

private theorem permOfList_apply {n : ℕ} (L : List (Fin n))
    (hperm : L.Perm (List.finRange n)) (i : Fin n) :
    permOfList L hperm i = L[i.val]'(by simp [hperm.length_eq]) := rfl

/-! ### Helper: `evenSubcycleCost` equals `realCycleCost` of the even-team list -/

private theorem realCycleCost_evenList_eq {n : ℕ} (d : Fin n → Fin n → ℝ)
    (B : ℕ) (hB1 : 2 ≤ B) (hB : 2 * B ≤ n) :
    realCycleCost d ((List.finRange B).map fun k : Fin B => (⟨2 * k.val + 1, by omega⟩ : Fin n)) =
      evenSubcycleCost d B hB := by
  rw [realCycleCost_eq_sum_zipWith, evenSubcycleCost_eq_sum]
  set f : Fin B → Fin n := fun k => ⟨2 * k.val + 1, by omega⟩
  have hrot : ((List.finRange B).map f).rotate 1 =
      (List.finRange B).map fun k : Fin B => f ⟨(k.val + 1) % B, Nat.mod_lt _ (Fin.pos k)⟩ := by
    rw [← List.map_rotate]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_rotate, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_rotate, List.length_finRange, List.getElem_finRange]
    congr 1
  rw [hrot, List.zipWith_map]
  have hzip : List.zipWith
      (fun a b => stepDist d (f a) (f ⟨(b.val + 1) % B, Nat.mod_lt _ (Fin.pos b)⟩))
      (List.finRange B) (List.finRange B) =
      (List.finRange B).map fun k : Fin B =>
        d (f k) (f ⟨(k.val + 1) % B, Nat.mod_lt _ (Fin.pos k)⟩) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_finRange] at hi2
    simp only [List.getElem_zipWith, List.getElem_finRange, List.getElem_map]
    have hne : f ⟨i, hi2⟩ ≠ f ⟨(i + 1) % B, Nat.mod_lt _ (by omega)⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [f] at hv
      have hmod : (i + 1) % B ≠ i := by
        by_cases hlast : i + 1 < B
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have : i + 1 = B := by omega
          rw [this, Nat.mod_self]; omega
      omega
    exact stepDist_of_ne d hne
  rw [hzip]
  rw [← List.sum_toFinset _ (List.nodup_finRange B)]
  have hto : (List.finRange B).toFinset = Finset.univ := by ext x; simp
  rw [hto]

/-! ### Main numbering theorem (`main.tex:216-236`) -/

/-- **Existence of a good team numbering (`main.tex:216-236`)**: for any even `n ≥ 12`,
nonnegative symmetric triangle-inequality distance matrix `d`, perfect matching `M`, and
Hamiltonian cycle `C`, there exists a permutation `σ : Equiv.Perm (Fin n)` such that the
relabeled distance matrix `d' u v := d (σ u) (σ v)` satisfies:
1. `M` is aligned with the standard consecutive-pair matching `stdMatching heven`,
2. Property (a): `∑_{j ≥ n - 6} s'(j) ≤ 6 * Δ / n`,
3. Property (b): `t'(n - 8) + t'(n - 7) ≤ 12 * Δ / (n * (n - 6))`,
4. Property (c): `evenSubcycleCost d' (n / 2 - 4) _ ≤ realCycleCost d C`. -/
theorem exists_good_numbering {n : ℕ} (heven : Even n) (hn : 12 ≤ n)
    {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v)
    (hsymm : ∀ u v, d u v = d v u) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (M : TauCeti.PerfectMatching (Fin n))
    (C : List (Fin n)) (hC : C.Perm (List.finRange n)) :
    ∃ σ : Equiv.Perm (Fin n),
      let d' : Fin n → Fin n → ℝ := fun u v => d (σ u) (σ v)
      TauCeti.PerfectMatching.congr σ.symm M = stdMatching heven ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val), starWeight d' j) ≤
        6 * totalStarWeight d' / (n : ℝ) ∧
      pairTargetDist d' ⟨n - 8, by omega⟩ + pairTargetDist d' ⟨n - 7, by omega⟩ ≤
        12 * totalStarWeight d' / ((n : ℝ) * ((n : ℝ) - 6)) ∧
      evenSubcycleCost d' (n / 2 - 4) (by obtain ⟨k, hk⟩ := heven; omega) ≤
        realCycleCost d C := by
  classical
  have hK_ex : ∃ K, n = K + K := heven
  obtain ⟨K, hK⟩ := hK_ex
  have hK5 : 5 ≤ K := by omega
  have hnhalf : n / 2 = K := by omega
  -- Step 1: Enumerate the K pairs of M using the canonical smaller endpoint x < M x.
  let smallList : List (Fin n) := (List.finRange n).filter fun x => decide (x.val < (M.val x).val)
  have hsmall_nd : smallList.Nodup := (List.nodup_finRange n).filter _
  have hsmall_mem : ∀ x : Fin n, x ∈ smallList ↔ x.val < (M.val x).val := fun x => by
    simp [smallList]
  have hsmall_disj : ∀ x ∈ smallList, M.val x ∉ smallList := fun x hx hm => by
    rw [hsmall_mem] at hx hm
    rw [M.prop.apply_apply] at hm
    omega
  have hsmall_len : smallList.length = K := by
    have hcard : smallList.toFinset.card = K := by
      have hdisj : Disjoint smallList.toFinset (smallList.toFinset.image M.val) := by
        rw [Finset.disjoint_left]
        intro x hx hmx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmx
        exact hsmall_disj y (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)
      have hunion : smallList.toFinset ∪ smallList.toFinset.image M.val = Finset.univ := by
        ext x
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image, Finset.mem_univ,
          iff_true]
        by_cases h : x.val < (M.val x).val
        · exact Or.inl ((hsmall_mem x).mpr h)
        · refine Or.inr ⟨M.val x, (hsmall_mem _).mpr ?_, M.prop.apply_apply x⟩
          have hne : x.val ≠ (M.val x).val := fun heq => M.prop.apply_ne x (Fin.ext heq).symm
          rw [M.prop.apply_apply]
          omega
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ M.val.injective] at hsum
      omega
    rw [← List.toFinset_card_of_nodup hsmall_nd]
    exact hcard
  -- Index the K pairs as P : Fin K → Fin n (smaller endpoint), with partner M.val (P p).
  let P : Fin K → Fin n := fun p => smallList[p.val]'(by omega)
  have hP_inj : Function.Injective P := fun p₁ p₂ h => by
    exact Fin.ext ((hsmall_nd.getElem_inj_iff (i := p₁.val) (j := p₂.val)).mp h)
  have hP_mem : ∀ p : Fin K, P p ∈ smallList := fun p => List.getElem_mem _
  have hP_disj : ∀ p q : Fin K, P p ≠ M.val (P q) := fun p q h =>
    hsmall_disj (P q) (hP_mem q) (h ▸ hP_mem p)
  have hP_cover : ∀ x : Fin n, (∃ p : Fin K, x = P p) ∨ (∃ p : Fin K, x = M.val (P p)) := by
    intro x
    by_cases h : x.val < (M.val x).val
    · obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((hsmall_mem x).mpr h)
      exact Or.inl ⟨⟨i, by omega⟩, hix.symm⟩
    · have hne : x.val ≠ (M.val x).val := fun heq => M.prop.apply_ne x (Fin.ext heq).symm
      have hlt : (M.val x).val < (M.val (M.val x)).val := by rw [M.prop.apply_apply]; omega
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((hsmall_mem (M.val x)).mpr hlt)
      refine Or.inr ⟨⟨i, by omega⟩, ?_⟩
      change x = M.val smallList[i]
      rw [hix, M.prop.apply_apply]
  -- Pair sum identity: ∑_{p : Fin K} (f (P p) + f (M.val (P p))) = ∑_{x : Fin n} f x.
  have hpairSum : ∀ (f : Fin n → ℝ),
      ∑ p : Fin K, (f (P p) + f (M.val (P p))) = ∑ x : Fin n, f x := by
    intro f
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p : Fin K, f (P p) = ∑ x ∈ Finset.univ.image P, f x :=
      (Finset.sum_image (fun a _ b _ h => hP_inj h)).symm
    have h2 : ∑ p : Fin K, f (M.val (P p)) = ∑ x ∈ Finset.univ.image (fun p => M.val (P p)), f x :=
      (Finset.sum_image (fun a _ b _ h => hP_inj (M.val.injective h))).symm
    have hdisj : Disjoint (Finset.univ.image P) (Finset.univ.image (fun p => M.val (P p))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hx2
      exact hP_disj p q hq.symm
    have hunion : Finset.univ.image P ∪ Finset.univ.image (fun p => M.val (P p)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      rcases hP_cover x with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, rfl⟩
    rw [h1, h2, ← Finset.sum_union hdisj, hunion]
  -- Step 2: Pick 3 pairs p₁, p₂, p₃ with smallest starWeight sums (Property (a)).
  let pairW : Fin K → ℝ := fun p => starWeight d (P p) + starWeight d (M.val (P p))
  have hsumW : ∑ p : Fin K, pairW p = totalStarWeight d := by
    rw [totalStarWeight_eq_sum]
    exact hpairSum (starWeight d)
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p₁, -, hp₁⟩ := Finset.exists_min_image Finset.univ pairW Finset.univ_nonempty
  have hne1 : (Finset.univ.erase p₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨p₂, hp₂_mem, hp₂⟩ := Finset.exists_min_image (Finset.univ.erase p₁) pairW hne1
  have hp₂_ne₁ : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂_mem).1
  have hne2 : ((Finset.univ.erase p₁).erase p₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp₂_mem,
      Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p₃, hp₃_mem, hp₃⟩ :=
    Finset.exists_min_image ((Finset.univ.erase p₁).erase p₂) pairW hne2
  have hp₃_ne₂ : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃_mem).1
  have hp₃_ne₁ : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_mem).2).1
  let R : Finset (Fin K) := ((Finset.univ.erase p₁).erase p₂).erase p₃
  have hR_card : R.card = K - 3 := by
    simp only [R, Finset.card_erase_of_mem hp₃_mem, Finset.card_erase_of_mem hp₂_mem,
      Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Fintype.card_fin]
    omega
  have hA_sum : pairW p₁ + pairW p₂ + pairW p₃ ≤ 6 * totalStarWeight d / (n : ℝ) := by
    have hleR : ∀ q ∈ R, pairW p₁ + pairW p₂ + pairW p₃ ≤ 3 * pairW q := by
      intro q hq
      have hq3 : q ∈ (Finset.univ.erase p₁).erase p₂ := (Finset.mem_erase.mp hq).2
      have hq2 : q ∈ Finset.univ.erase p₁ := (Finset.mem_erase.mp hq3).2
      have h1 := hp₁ q (Finset.mem_univ q)
      have h2 := hp₂ q hq2
      have h3 := hp₃ q hq3
      linarith
    have hsumR := Finset.sum_le_sum hleR
    rw [Finset.sum_const, hR_card, nsmul_eq_mul, ← Finset.mul_sum] at hsumR
    have hcompl : (∑ p : Fin K, pairW p) =
        (∑ q ∈ R, pairW q) + (pairW p₁ + pairW p₂ + pairW p₃) := by
      have hsplit1 : ∑ p : Fin K, pairW p =
          (∑ q ∈ Finset.univ.erase p₁, pairW q) + pairW p₁ :=
        (Finset.sum_erase_add Finset.univ pairW (Finset.mem_univ p₁)).symm
      have hsplit2 : ∑ q ∈ Finset.univ.erase p₁, pairW q =
          (∑ q ∈ (Finset.univ.erase p₁).erase p₂, pairW q) + pairW p₂ :=
        (Finset.sum_erase_add _ pairW hp₂_mem).symm
      have hsplit3 : ∑ q ∈ (Finset.univ.erase p₁).erase p₂, pairW q =
          (∑ q ∈ R, pairW q) + pairW p₃ :=
        (Finset.sum_erase_add _ pairW hp₃_mem).symm
      linarith
    have hK_mul : (K : ℝ) * (pairW p₁ + pairW p₂ + pairW p₃) ≤ 3 * totalStarWeight d := by
      have hcast : ((K - 3 : ℕ) : ℝ) = (K : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ K)]; norm_num
      rw [hcast] at hsumR
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_eq : (n : ℝ) = 2 * (K : ℝ) := by exact_mod_cast (by omega : n = 2 * K)
    rw [le_div_iff₀ hn_pos, hn_eq]
    linarith
  -- Step 3: Pick p₀ ∈ R minimizing distance to the 6 teams of {p₁, p₂, p₃} (Property (b)).
  let G6 : Finset (Fin n) := {P p₁, M.val (P p₁), P p₂, M.val (P p₂), P p₃, M.val (P p₃)}
  let tPair : Fin K → ℝ := fun q => (∑ g ∈ G6, d (P q) g) + (∑ g ∈ G6, d (M.val (P q)) g)
  have hR_ne : R.Nonempty := by rw [← Finset.card_pos, hR_card]; omega
  obtain ⟨p₀, hp₀_mem, hp₀⟩ := Finset.exists_min_image R tPair hR_ne
  have hp₀_ne₃ : p₀ ≠ p₃ := (Finset.mem_erase.mp hp₀_mem).1
  have hp₀_ne₂ : p₀ ≠ p₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₀_mem).2).1
  have hp₀_ne₁ : p₀ ≠ p₁ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₀_mem).2).2).1
  have hG6_sum : ∑ g ∈ G6, starWeight d g = pairW p₁ + pairW p₂ + pairW p₃ := by
    have h6_1 : P p₁ ∉ ({M.val (P p₁), P p₂, M.val (P p₂), P p₃, M.val (P p₃)} :
        Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hP_disj p₁ p₁, fun h => hp₂_ne₁ (hP_inj h).symm, hP_disj p₁ p₂,
        fun h => hp₃_ne₁ (hP_inj h).symm, hP_disj p₁ p₃⟩
    have h6_2 : M.val (P p₁) ∉ ({P p₂, M.val (P p₂), P p₃, M.val (P p₃)} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hP_disj p₂ p₁).symm, fun h => hp₂_ne₁ (hP_inj (M.val.injective h)).symm,
        (hP_disj p₃ p₁).symm, fun h => hp₃_ne₁ (hP_inj (M.val.injective h)).symm⟩
    have h6_3 : P p₂ ∉ ({M.val (P p₂), P p₃, M.val (P p₃)} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hP_disj p₂ p₂, fun h => hp₃_ne₂ (hP_inj h).symm, hP_disj p₂ p₃⟩
    have h6_4 : M.val (P p₂) ∉ ({P p₃, M.val (P p₃)} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hP_disj p₃ p₂).symm, fun h => hp₃_ne₂ (hP_inj (M.val.injective h)).symm⟩
    have h6_5 : P p₃ ∉ ({M.val (P p₃)} : Finset (Fin n)) := by
      simp [hP_disj p₃ p₃]
    simp only [G6, Finset.sum_insert h6_1, Finset.sum_insert h6_2, Finset.sum_insert h6_3,
      Finset.sum_insert h6_4, Finset.sum_insert h6_5, Finset.sum_singleton, pairW]
    ring
  have htPair_bound : tPair p₀ ≤ 12 * totalStarWeight d / ((n : ℝ) * ((n : ℝ) - 6)) := by
    have hsumR_le : ∑ q ∈ R, tPair q ≤ ∑ g ∈ G6, starWeight d g := by
      simp only [tPair]
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := R)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => ?_
      rw [starWeight_eq_sum]
      have hdisjR : Disjoint (R.image P) (R.image (fun q => M.val (P q))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hx2
        exact hP_disj a b hb.symm
      have hsub : R.image P ∪ R.image (fun q => M.val (P q)) ⊆ Finset.univ.erase g := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro hgx
        subst hgx
        simp only [G6, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx1
          have hqne3 : q ≠ p₃ := (Finset.mem_erase.mp hq).1
          have hqne2 : q ≠ p₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          have hqne1 : q ≠ p₁ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
          rcases hg with h | h | h | h | h | h
          · exact hqne1 (hP_inj h)
          · exact hP_disj q p₁ h
          · exact hqne2 (hP_inj h)
          · exact hP_disj q p₂ h
          · exact hqne3 (hP_inj h)
          · exact hP_disj q p₃ h
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx2
          have hqne3 : q ≠ p₃ := (Finset.mem_erase.mp hq).1
          have hqne2 : q ≠ p₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
          have hqne1 : q ≠ p₁ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2).1
          rcases hg with h | h | h | h | h | h
          · exact (hP_disj p₁ q) h.symm
          · exact hqne1 (hP_inj (M.val.injective h))
          · exact (hP_disj p₂ q) h.symm
          · exact hqne2 (hP_inj (M.val.injective h))
          · exact (hP_disj p₃ q) h.symm
          · exact hqne3 (hP_inj (M.val.injective h))
      have hlhs : (∑ q ∈ R, d (P q) g) + (∑ q ∈ R, d (M.val (P q)) g) =
          ∑ x ∈ R.image P ∪ R.image (fun q => M.val (P q)), d g x := by
        rw [Finset.sum_union hdisjR,
          Finset.sum_image (fun a _ b _ h => hP_inj h),
          Finset.sum_image (fun a _ b _ h => hP_inj (M.val.injective h))]
        congr 1 <;> exact Finset.sum_congr rfl fun q _ => hsymm _ _
      rw [hlhs]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnonneg g x
    have hminR : ((K - 3 : ℕ) : ℝ) * tPair p₀ ≤ ∑ q ∈ R, tPair q := by
      have := Finset.sum_le_sum (s := R) fun q hq => hp₀ q hq
      simpa [Finset.sum_const, hR_card, nsmul_eq_mul] using this
    have hle6 : ((K - 3 : ℕ) : ℝ) * tPair p₀ ≤ 6 * totalStarWeight d / (n : ℝ) :=
      hminR.trans (hsumR_le.trans (hG6_sum ▸ hA_sum))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn6_pos : (0 : ℝ) < (n : ℝ) - 6 := by
      have : (6 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 6 < n)
      linarith
    have hK3_eq : (2 : ℝ) * ((K - 3 : ℕ) : ℝ) = (n : ℝ) - 6 := by
      have hsub : ((K - 3 : ℕ) : ℝ) = (K : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ K)]; norm_num
      have hn_eq : (n : ℝ) = 2 * (K : ℝ) := by exact_mod_cast (by omega : n = 2 * K)
      linarith
    have hprod_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 6) := mul_pos hn_pos hn6_pos
    rw [le_div_iff₀ hprod_pos]
    have hmul := (le_div_iff₀ hn_pos).mp hle6
    have hlhs : tPair p₀ * ((n : ℝ) * ((n : ℝ) - 6)) =
        2 * (((K - 3 : ℕ) : ℝ) * tPair p₀ * (n : ℝ)) := by
      rw [← hK3_eq]; ring
    linarith
  -- Step 4: Order the remaining B = K - 4 pairs by filtering C to their second endpoints M (P q).
  let Q : Finset (Fin K) := R.erase p₀
  have hQ_card : Q.card = K - 4 := by
    rw [Finset.card_erase_of_mem hp₀_mem, hR_card]; omega
  let E : Finset (Fin n) := Q.image fun q => M.val (P q)
  have hE_card : E.card = K - 4 := by
    rw [Finset.card_image_of_injective _ (fun a b h => hP_inj (M.val.injective h)), hQ_card]
  let L : List (Fin n) := C.filter fun x => decide (x ∈ E)
  have hL_sub : L.Sublist C := List.filter_sublist
  have hL_nd : L.Nodup := hL_sub.nodup (hC.nodup_iff.mpr (List.nodup_finRange n))
  have hL_mem : ∀ x : Fin n, x ∈ L ↔ x ∈ E := fun x => by
    simp [L, hC.mem_iff.mpr (List.mem_finRange x)]
  have hL_len : L.length = K - 4 := by
    have hto : L.toFinset = E := by ext x; simp [hL_mem]
    rw [← List.toFinset_card_of_nodup hL_nd, hto, hE_card]
  let B := n / 2 - 4
  have hB_eq : B = K - 4 := by omega
  have hL_lenB : L.length = B := by omega
  let tail8 : List (Fin n) :=
    [P p₀, M.val (P p₀), P p₁, M.val (P p₁), P p₂, M.val (P p₂), P p₃, M.val (P p₃)]
  let orderList : List (Fin n) := L.flatMap (fun e => [M.val e, e]) ++ tail8
  have horder_len : orderList.length = n := by
    have hflat : ∀ l : List (Fin n), (l.flatMap fun e => [M.val e, e]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]; omega
    simp only [orderList, List.length_append, hflat, hL_len, tail8, List.length_cons,
      List.length_nil]
    omega
  have hflat_mem : ∀ x : Fin n, x ∈ L.flatMap (fun e => [M.val e, e]) ↔
      ∃ q ∈ Q, x = P q ∨ x = M.val (P q) := by
    intro x
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, hL_mem, E,
      Finset.mem_image]
    constructor
    · rintro ⟨e, ⟨q, hq, rfl⟩, rfl | rfl⟩
      · exact ⟨q, hq, Or.inl (M.prop.apply_apply (P q))⟩
      · exact ⟨q, hq, Or.inr rfl⟩
    · rintro ⟨q, hq, rfl | rfl⟩
      · exact ⟨M.val (P q), ⟨q, hq, rfl⟩, Or.inl (M.prop.apply_apply (P q)).symm⟩
      · exact ⟨M.val (P q), ⟨q, hq, rfl⟩, Or.inr rfl⟩
  have horder_mem : ∀ x : Fin n, x ∈ orderList := by
    intro x
    simp only [orderList, List.mem_append, hflat_mem, tail8, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases hP_cover x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases h1 : p = p₁
      · subst h1; right; simp
      · by_cases h2 : p = p₂
        · subst h2; right; simp
        · by_cases h3 : p = p₃
          · subst h3; right; simp
          · by_cases h0 : p = p₀
            · subst h0; right; simp
            · left; refine ⟨p, ?_, Or.inl rfl⟩
              simp [Q, R, h0, h1, h2, h3]
    · by_cases h1 : p = p₁
      · subst h1; right; simp
      · by_cases h2 : p = p₂
        · subst h2; right; simp
        · by_cases h3 : p = p₃
          · subst h3; right; simp
          · by_cases h0 : p = p₀
            · subst h0; right; simp
            · left; refine ⟨p, ?_, Or.inr rfl⟩
              simp [Q, R, h0, h1, h2, h3]
  have horder_perm : orderList.Perm (List.finRange n) := by
    have hnd : orderList.Nodup := by
      have hto : orderList.toFinset = Finset.univ := by ext x; simp [horder_mem x]
      have hdedup_to : orderList.dedup.toFinset = orderList.toFinset := by ext x; simp
      have hlen_dedup : orderList.dedup.length = orderList.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup orderList), hdedup_to, hto,
          Finset.card_univ, Fintype.card_fin, horder_len]
      have heq : orderList.dedup = orderList :=
        (List.dedup_sublist orderList).eq_of_length hlen_dedup
      rw [← heq]
      exact List.nodup_dedup orderList
    exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => horder_mem x⟩
  let σ : Equiv.Perm (Fin n) := permOfList orderList horder_perm
  have hσ_get : ∀ (idx : ℕ) (hidx : idx < n),
      σ ⟨idx, hidx⟩ = orderList[idx]'(by omega) := fun idx hidx => rfl
  have hflat_get_even : ∀ (k : ℕ) (hk : k < B),
      (L.flatMap fun e => [M.val e, e])[2 * k]'(by
        have hfl : (L.flatMap fun e => [M.val e, e]).length = 2 * L.length := by
          clear horder_len hflat_mem horder_mem horder_perm σ hσ_get
          induction L with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        omega) = M.val (L[k]'(by omega)) := by
    intro k hk
    have hgen : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length)
        (h2 : 2 * k < (l.flatMap fun e => [M.val e, e]).length),
        (l.flatMap fun e => [M.val e, e])[2 * k]'h2 = M.val (l[k]'hk) := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a l ih =>
        intro k hk h2
        cases k with
        | zero => simp
        | succ k =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.getElem_cons_succ]
          exact ih k (by simpa using hk) _
    exact hgen L k (by omega) _
  have hflat_get_odd : ∀ (k : ℕ) (hk : k < B),
      (L.flatMap fun e => [M.val e, e])[2 * k + 1]'(by
        have hfl : (L.flatMap fun e => [M.val e, e]).length = 2 * L.length := by
          clear horder_len hflat_mem horder_mem horder_perm σ hσ_get hflat_get_even
          induction L with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        omega) = L[k]'(by omega) := by
    intro k hk
    have hgen : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length)
        (h2 : 2 * k + 1 < (l.flatMap fun e => [M.val e, e]).length),
        (l.flatMap fun e => [M.val e, e])[2 * k + 1]'h2 = l[k]'hk := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a l ih =>
        intro k hk h2
        cases k with
        | zero => simp
        | succ k =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append,
            show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, List.getElem_cons_succ]
          exact ih k (by simpa using hk) _
    exact hgen L k (by omega) _
  have hfl_len : (L.flatMap fun e => [M.val e, e]).length = 2 * B := by
    have hgen : ∀ l : List (Fin n), (l.flatMap fun e => [M.val e, e]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [hgen, hL_lenB]
  have hσ_even : ∀ (k : ℕ) (hk : k < B), σ ⟨2 * k, by omega⟩ = M.val (L[k]'(by omega)) := by
    intro k hk
    rw [hσ_get]
    have hlt : 2 * k < (L.flatMap fun e => [M.val e, e]).length := by rw [hfl_len]; omega
    simp only [orderList, List.getElem_append_left hlt]
    exact hflat_get_even k hk
  have hσ_odd : ∀ (k : ℕ) (hk : k < B), σ ⟨2 * k + 1, by omega⟩ = L[k]'(by omega) := by
    intro k hk
    rw [hσ_get]
    have hlt : 2 * k + 1 < (L.flatMap fun e => [M.val e, e]).length := by rw [hfl_len]; omega
    simp only [orderList, List.getElem_append_left hlt]
    exact hflat_get_odd k hk
  have hσ_tail : ∀ (j : ℕ) (hj : j < 8),
      σ ⟨2 * B + j, by omega⟩ = tail8[j]'(by simp [tail8]; omega) := by
    intro j hj
    rw [hσ_get]
    have hge : (L.flatMap fun e => [M.val e, e]).length ≤ 2 * B + j := by rw [hfl_len]; omega
    simp only [orderList, List.getElem_append_right hge]
    congr 1
    rw [hfl_len]; omega
  have h2B : 2 * B = n - 8 := by omega
  -- Verify all four conclusions!
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · -- (1) Matching alignment: M.congr σ.symm = stdMatching heven.
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp only [TauCeti.PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm]
    apply σ.injective
    simp only [Equiv.apply_symm_apply]
    have h2 : i.val < 2 * B ∨ 2 * B ≤ i.val := lt_or_ge i.val (2 * B)
    rcases h2 with hlt | hge
    · by_cases hmod : i.val % 2 = 0
      · have hi : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        have hstd : (stdMatching heven).val i = ⟨2 * (i.val / 2) + 1, by omega⟩ := by
          apply Fin.ext
          rw [stdMatching_val_apply heven i]
          simp only [hmod, ↓reduceIte]
          omega
        rw [hstd, show σ i = σ ⟨2 * (i.val / 2), by omega⟩ from congrArg σ hi,
          hσ_even (i.val / 2) (by omega), hσ_odd (i.val / 2) (by omega)]
        exact M.prop.apply_apply _
      · have hi : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hstd : (stdMatching heven).val i = ⟨2 * (i.val / 2), by omega⟩ := by
          apply Fin.ext
          rw [stdMatching_val_apply heven i]
          simp only [hmod, ↓reduceIte]
          omega
        rw [hstd, show σ i = σ ⟨2 * (i.val / 2) + 1, by omega⟩ from congrArg σ hi,
          hσ_odd (i.val / 2) (by omega), hσ_even (i.val / 2) (by omega)]
    · have hj : i.val - 2 * B < 8 := by omega
      have hi : i = ⟨2 * B + (i.val - 2 * B), by omega⟩ := Fin.ext (by dsimp; omega)
      set j := i.val - 2 * B
      have hstd_eq : ∀ (a : ℕ) (ha : a < 8),
          M.val (σ ⟨2 * B + a, by omega⟩) =
            σ ((stdMatching heven).val ⟨2 * B + a, by omega⟩) := by
        intro a ha
        have hcase : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hst : (stdMatching heven).val ⟨2 * B + 0, by omega⟩ = ⟨2 * B + 1, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; simp)
          rw [hst, hσ_tail 0 (by omega), hσ_tail 1 (by omega)]; rfl
        · have hst : (stdMatching heven).val ⟨2 * B + 1, by omega⟩ = ⟨2 * B + 0, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 1 (by omega), hσ_tail 0 (by omega)]; exact M.prop.apply_apply _
        · have hst : (stdMatching heven).val ⟨2 * B + 2, by omega⟩ = ⟨2 * B + 3, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 2 (by omega), hσ_tail 3 (by omega)]; rfl
        · have hst : (stdMatching heven).val ⟨2 * B + 3, by omega⟩ = ⟨2 * B + 2, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 3 (by omega), hσ_tail 2 (by omega)]; exact M.prop.apply_apply _
        · have hst : (stdMatching heven).val ⟨2 * B + 4, by omega⟩ = ⟨2 * B + 5, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 4 (by omega), hσ_tail 5 (by omega)]; rfl
        · have hst : (stdMatching heven).val ⟨2 * B + 5, by omega⟩ = ⟨2 * B + 4, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 5 (by omega), hσ_tail 4 (by omega)]; exact M.prop.apply_apply _
        · have hst : (stdMatching heven).val ⟨2 * B + 6, by omega⟩ = ⟨2 * B + 7, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 6 (by omega), hσ_tail 7 (by omega)]; rfl
        · have hst : (stdMatching heven).val ⟨2 * B + 7, by omega⟩ = ⟨2 * B + 6, by omega⟩ :=
            Fin.ext (by rw [stdMatching_val_apply heven]; dsimp; split_ifs <;> omega)
          rw [hst, hσ_tail 7 (by omega), hσ_tail 6 (by omega)]; exact M.prop.apply_apply _
      rw [hi]
      exact hstd_eq j hj
  · -- (2) Property (a): ∑_{j ≥ n - 6} s'(j) ≤ 6 * Δ / n.
    rw [totalStarWeight_relabel]
    have hfilt : (Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val)).image σ = G6 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G6,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have ha : j.val = 2 * B + 2 ∨ j.val = 2 * B + 3 ∨ j.val = 2 * B + 4 ∨
            j.val = 2 * B + 5 ∨ j.val = 2 * B + 6 ∨ j.val = 2 * B + 7 := by omega
        rcases ha with h | h | h | h | h | h
        · rw [show j = ⟨2 * B + 2, by omega⟩ from Fin.ext h, hσ_tail 2 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 3, by omega⟩ from Fin.ext h, hσ_tail 3 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 4, by omega⟩ from Fin.ext h, hσ_tail 4 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 5, by omega⟩ from Fin.ext h, hσ_tail 5 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 6, by omega⟩ from Fin.ext h, hσ_tail 6 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 7, by omega⟩ from Fin.ext h, hσ_tail 7 (by omega)]; simp [tail8]
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨2 * B + 2, by omega⟩, by dsimp; omega, by rw [hσ_tail 2 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 3, by omega⟩, by dsimp; omega, by rw [hσ_tail 3 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 4, by omega⟩, by dsimp; omega, by rw [hσ_tail 4 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 5, by omega⟩, by dsimp; omega, by rw [hσ_tail 5 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 6, by omega⟩, by dsimp; omega, by rw [hσ_tail 6 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 7, by omega⟩, by dsimp; omega, by rw [hσ_tail 7 (by omega)]; rfl⟩
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val),
        starWeight (fun u v => d (σ u) (σ v)) j = ∑ g ∈ G6, starWeight d g := by
      simp_rw [starWeight_relabel]
      rw [← Finset.sum_image (fun a _ b _ h => σ.injective h), hfilt]
    rw [hsum_eq, hG6_sum]
    exact hA_sum
  · -- (3) Property (b): t'(n - 8) + t'(n - 7) ≤ 12 * Δ / (n * (n - 6)).
    rw [totalStarWeight_relabel]
    have hfilt : (Finset.univ.filter (fun j : Fin n => n - 6 ≤ j.val)).image σ = G6 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G6,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have ha : j.val = 2 * B + 2 ∨ j.val = 2 * B + 3 ∨ j.val = 2 * B + 4 ∨
            j.val = 2 * B + 5 ∨ j.val = 2 * B + 6 ∨ j.val = 2 * B + 7 := by omega
        rcases ha with h | h | h | h | h | h
        · rw [show j = ⟨2 * B + 2, by omega⟩ from Fin.ext h, hσ_tail 2 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 3, by omega⟩ from Fin.ext h, hσ_tail 3 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 4, by omega⟩ from Fin.ext h, hσ_tail 4 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 5, by omega⟩ from Fin.ext h, hσ_tail 5 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 6, by omega⟩ from Fin.ext h, hσ_tail 6 (by omega)]; simp [tail8]
        · rw [show j = ⟨2 * B + 7, by omega⟩ from Fin.ext h, hσ_tail 7 (by omega)]; simp [tail8]
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨2 * B + 2, by omega⟩, by dsimp; omega, by rw [hσ_tail 2 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 3, by omega⟩, by dsimp; omega, by rw [hσ_tail 3 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 4, by omega⟩, by dsimp; omega, by rw [hσ_tail 4 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 5, by omega⟩, by dsimp; omega, by rw [hσ_tail 5 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 6, by omega⟩, by dsimp; omega, by rw [hσ_tail 6 (by omega)]; rfl⟩
        · exact ⟨⟨2 * B + 7, by omega⟩, by dsimp; omega, by rw [hσ_tail 7 (by omega)]; rfl⟩
    have hn8 : σ ⟨n - 8, by omega⟩ = P p₀ := by
      have : (⟨n - 8, by omega⟩ : Fin n) = ⟨2 * B + 0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this, hσ_tail 0 (by omega)]; rfl
    have hn7 : σ ⟨n - 7, by omega⟩ = M.val (P p₀) := by
      have : (⟨n - 7, by omega⟩ : Fin n) = ⟨2 * B + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this, hσ_tail 1 (by omega)]; rfl
    simp only [pairTargetDist_eq_sum]
    rw [hn8, hn7,
      ← Finset.sum_image (f := fun g => d (P p₀) g) (fun a _ b _ h => σ.injective h),
      ← Finset.sum_image (f := fun g => d (M.val (P p₀)) g) (fun a _ b _ h => σ.injective h),
      hfilt]
    exact htPair_bound
  · -- (4) Property (c): evenSubcycleCost d' B _ ≤ realCycleCost d C.
    have hB2 : 2 ≤ B := by omega
    rw [← realCycleCost_evenList_eq (fun u v => d (σ u) (σ v)) B hB2 (by omega)]
    rw [← realCycleCost_map d σ]
    have hmap_eq : ((List.finRange B).map fun k : Fin B =>
        (⟨2 * k.val + 1, by omega⟩ : Fin n)).map σ = L := by
      rw [List.map_map]
      refine List.ext_getElem (by simp [hL_lenB]) fun i hi1 hi2 => ?_
      simp only [List.length_map, List.length_finRange] at hi1
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
      exact hσ_odd i hi1
    rw [hmap_eq]
    exact realCycleCost_le_of_sublist hnonneg htri hL_sub

end Papers.arxiv_2108_08444
