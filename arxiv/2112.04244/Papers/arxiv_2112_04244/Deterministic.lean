module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.MultiDimFFT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Algorithms for $k$-Subset Sum

Formalizes Bellman's dynamic programming algorithm (Algorithm 1, `main.tex` L250–271) and
the deterministic FFT-based algorithms of Section 3.1 (`subsec:koiliaris`, Algorithms 2–3,
Lemma `lem:disjointness` at L301–304, Theorem at L311–313) of Antonopoulos, Pagourtzis,
Petsalakis, and Vasilakis, *Faster Algorithms for $k$-Subset Sum and Variations*
(`arXiv:2112.04244`, `main.tex`).

## Main definitions

* `bellmanStep`, `bellmanTable`, `bellmanDecide`, `bellman2Decide`: general `k`-dimensional
  and `2`-dimensional Bellman dynamic programming (`main.tex` Algorithm 1, L250–271).
* `disjointSCList`, `disjointSC`: recursive divide-and-conquer `DisjointSC` in
  `FreeM (ArithQuery ℂ)` (`main.tex` Algorithm 2, L331–344).
* `koiliarisB`, `disjointSS`, `disjointSSPoly`: congruence-class modular FFT algorithm
  `DisjointSS` (`main.tex` Algorithm 3, L346–362).

## Main results

* `mem_bellmanTable_iff`, `bellmanDecide_iff`, `bellmanSteps_le`: exact correctness and
  `O(n t^k)` transition bound for Bellman DP.
* `eval_disjointSC`, `countQueries_disjointSC_le`: exact correctness and arithmetic query
  complexity of `DisjointSC`.
* `lemma_disjointness` (`main.tex` L301–304): monomial membership in the returned polynomial
  iff disjoint subsets sum to the target tuple.
* `theorem_deterministic_kss` (`main.tex` L311–313): deterministic `k`-Subset Sum in
  `Õ(n^{k/(k+1)} t^k)` arithmetic operations.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery

/-! ### Algorithm 1: Bellman dynamic programming (`main.tex` L250–271) -/

/-- One transition step of Bellman's `k`-dimensional DP incorporating element `z` with cap `t`. -/
def bellmanStep (k t : ℕ) (S : Finset (Fin k → ℕ)) (z : ℕ) : Finset (Fin k → ℕ) :=
  S ∪ (S.biUnion fun v ↦
    (Finset.univ.image fun i : Fin k ↦ v + Pi.single i z).filter fun w ↦ ∀ j, w j ≤ t)

/-- Iterative `k`-dimensional Bellman DP table over a list of elements (`main.tex` Algorithm 1). -/
def bellmanTable (k t : ℕ) : List ℕ → Finset (Fin k → ℕ)
  | [] => {0}
  | z :: zs => bellmanStep k t (bellmanTable k t zs) z

/-- Bellman's decision procedure for `k`-Subset Sum (Algorithm 1 generalized to `k`). -/
noncomputable def bellmanDecide (k : ℕ) (Z : Finset ℕ) (targets : Fin k → ℕ) (t : ℕ) : Bool :=
  decide (targets ∈ bellmanTable k t (Z.sort (· ≤ ·)))

/-- Specialized `k = 2` Bellman decision procedure (`main.tex` Algorithm 1, L250–271). -/
noncomputable def bellman2Decide (Z : Finset ℕ) (t₁ t₂ : ℕ) : Bool :=
  bellmanDecide 2 Z ![t₁, t₂] (max t₁ t₂)

/-- Exact step count of transitions evaluated by `bellmanTable` on a list of length `n`
with coordinate cap `t`. -/
def bellmanSteps (k t : ℕ) : List ℕ → ℕ
  | [] => 1
  | _ :: zs => bellmanSteps k t zs + (k + 1) * (bellmanTable k t zs).card

/-- Every entry of `bellmanTable k t l` lies in `cube k t`. -/
theorem bellmanTable_subset_cube (k t : ℕ) (l : List ℕ) :
    bellmanTable k t l ⊆ cube k t := by
  induction l with
  | nil =>
    intro v hv
    simp only [bellmanTable, mem_singleton] at hv
    subst hv
    exact zero_mem_box _
  | cons z zs ih =>
    intro v hv
    simp only [bellmanTable, bellmanStep, mem_union, mem_biUnion, mem_filter] at hv
    rcases hv with h | ⟨_, _, _, hle⟩
    · exact ih h
    · exact mem_cube.mpr hle

/-- Exact correctness of `bellmanTable` for duplicate-free lists. -/
theorem mem_bellmanTable_iff (k t : ℕ) :
    ∀ {l : List ℕ}, l.Nodup →
      ∀ v : Fin k → ℕ, v ∈ bellmanTable k t l ↔ HasKSubsetSum k l.toFinset v ∧ ∀ i, v i ≤ t
  | [], _, v => by
    simp only [bellmanTable, mem_singleton, List.toFinset_nil]
    constructor
    · rintro rfl
      exact ⟨hasKSubsetSum_zero k ∅, fun _ ↦ Nat.zero_le t⟩
    · rintro ⟨hK, _⟩
      obtain ⟨Y, hsub, _, hsum⟩ := hasKSubsetSum_iff.mp hK
      ext i
      have hYi : Y i = ∅ := Finset.subset_empty.mp (hsub i)
      rw [← hsum i, hYi, sum_empty, Pi.zero_apply]
  | z :: zs, hnd, v => by
    classical
    obtain ⟨hz_notin, hnd_zs⟩ := List.nodup_cons.mp hnd
    have hdisj_z : Disjoint ({z} : Finset ℕ) zs.toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]
      exact hz_notin
    have hto : (z :: zs).toFinset = {z} ∪ zs.toFinset := by
      ext x; simp only [List.mem_toFinset, List.mem_cons, mem_union, mem_singleton]
    have ih := mem_bellmanTable_iff k t hnd_zs
    simp only [bellmanTable, bellmanStep, mem_union, mem_biUnion, mem_filter, mem_image,
      mem_univ, true_and, hto]
    constructor
    · rintro (hv_old | ⟨u, hu, ⟨i₀, rfl⟩, hle⟩)
      · obtain ⟨hsub, hle⟩ := (ih v).mp hv_old
        exact ⟨hsub.mono subset_union_right, hle⟩
      · obtain ⟨hsub, _⟩ := (ih u).mp hu
        have hz_sing : HasKSubsetSum k {z} (Pi.single i₀ z) :=
          hasKSubsetSum_of_mem_setLift (single_mem_setLift (mem_singleton_self z) i₀)
        have hcomb := hz_sing.of_disjoint_union hdisj_z hsub
        rw [add_comm] at hcomb
        exact ⟨hcomb, hle⟩
    · rintro ⟨hks, hle⟩
      obtain ⟨sZ, sRest, hZ, hRest, hsum⟩ := hks.split_disjoint_union hdisj_z
      have hRest_le : ∀ i, sRest i ≤ t := fun i ↦ by
        have h1 := congr_fun hsum i
        have h2 := hle i
        simp only [Pi.add_apply] at h1
        omega
      have hsRest_mem : sRest ∈ bellmanTable k t zs := (ih sRest).mpr ⟨hRest, hRest_le⟩
      obtain ⟨Y, hYsub, hYdisj, hYsum⟩ := hasKSubsetSum_iff.mp hZ
      by_cases hall : ∀ i, Y i = ∅
      · left
        have hsZ0 : sZ = 0 := by ext i; rw [← hYsum i, hall i]; simp
        have hv_eq : v = sRest := by rw [← hsum, hsZ0, zero_add]
        rwa [hv_eq]
      · right
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hYi₀ : Y i₀ = {z} := by
          rcases Finset.subset_singleton_iff.mp (hYsub i₀) with h | h
          · exact absurd h hi₀.ne_empty
          · exact h
        have hother : ∀ i ≠ i₀, Y i = ∅ := by
          intro i hi
          rcases Finset.subset_singleton_iff.mp (hYsub i) with h | h
          · exact h
          · exfalso
            have hdj : Disjoint (Y i) (Y i₀) := hYdisj hi
            rw [h, hYi₀] at hdj
            exact Finset.disjoint_left.mp hdj (mem_singleton_self z) (mem_singleton_self z)
        have hsZ_eq : sZ = Pi.single i₀ z := by
          ext i
          rw [← hYsum i, Pi.single_apply]
          by_cases hi : i = i₀
          · subst hi; simp [hYi₀]
          · simp [hi, hother i hi]
        refine ⟨sRest, hsRest_mem, ⟨i₀, ?_⟩, hle⟩
        rw [← hsum, hsZ_eq, add_comm]

/-- `bellmanDecide` decides `HasKSubsetSum` exactly whenever all targets are `≤ t`. -/
theorem bellmanDecide_iff {k : ℕ} {Z : Finset ℕ} {targets : Fin k → ℕ} {t : ℕ}
    (ht : ∀ i, targets i ≤ t) :
    bellmanDecide k Z targets t = true ↔ HasKSubsetSum k Z targets := by
  classical
  simp only [bellmanDecide, decide_eq_true_eq]
  rw [mem_bellmanTable_iff k t (Z.sort_nodup (· ≤ ·))]
  have hto : (Z.sort (· ≤ ·)).toFinset = Z := by
    ext x; simp only [List.mem_toFinset, Finset.mem_sort]
  rw [hto]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩

/-- `bellman2Decide` decides 2-Subset Sum exactly (`main.tex` Algorithm 1). -/
theorem bellman2Decide_iff {Z : Finset ℕ} {t₁ t₂ : ℕ} :
    bellman2Decide Z t₁ t₂ = true ↔ HasKSubsetSum 2 Z ![t₁, t₂] := by
  refine bellmanDecide_iff fun i ↦ ?_
  fin_cases i
  · exact le_max_left t₁ t₂
  · exact le_max_right t₁ t₂

/-- `bellmanSteps` is `O(n t^k)`: at most `1 + (k + 1) * n * (t + 1) ^ k`. -/
theorem bellmanSteps_le (k t : ℕ) (l : List ℕ) :
    bellmanSteps k t l ≤ 1 + (k + 1) * l.length * (t + 1) ^ k := by
  induction l with
  | nil => simp only [bellmanSteps, List.length_nil, mul_zero, zero_mul, add_zero, le_refl]
  | cons z zs ih =>
    simp only [bellmanSteps, List.length_cons]
    have hcard : (bellmanTable k t zs).card ≤ (t + 1) ^ k := by
      calc (bellmanTable k t zs).card ≤ (cube k t).card :=
            Finset.card_le_card (bellmanTable_subset_cube k t zs)
        _ = (t + 1) ^ k := card_cube k t
    have hmul : (k + 1) * (bellmanTable k t zs).card ≤ (k + 1) * (t + 1) ^ k :=
      Nat.mul_le_mul_left (k + 1) hcard
    have hring : 1 + (k + 1) * (zs.length + 1) * (t + 1) ^ k =
        (1 + (k + 1) * zs.length * (t + 1) ^ k) + (k + 1) * (t + 1) ^ k := by ring
    omega

/-! ### Shared arithmetic and `2k`-dimensional FFT helpers -/

/-- Helper: `a ^ k + b ^ k ≤ (a + b) ^ k` for `1 ≤ k`. -/
theorem pow_add_pow_le_add_pow (a b : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp only [zero_add, pow_one, le_refl]
    · have ih' := ih (by omega)
      calc a ^ (k + 2) + b ^ (k + 2)
          = a * a ^ (k + 1) + b * b ^ (k + 1) := by ring
        _ ≤ (a + b) * a ^ (k + 1) + (a + b) * b ^ (k + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right a b))
              (Nat.mul_le_mul_right _ (Nat.le_add_left b a))
        _ = (a + b) * (a ^ (k + 1) + b ^ (k + 1)) := by ring
        _ ≤ (a + b) * (a + b) ^ (k + 1) := Nat.mul_le_mul_left _ ih'
        _ = (a + b) ^ (k + 2) := by ring

/-- Helper: `∑ i ∈ s, f i ^ k ≤ (∑ i ∈ s, f i) ^ k` for `1 ≤ k`. -/
theorem sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ s, f i ^ k ≤ (∑ i ∈ s, f i) ^ k := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, zero_pow (by omega : k ≠ 0), le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih (f a ^ k)).trans (pow_add_pow_le_add_pow _ _ hk)

/-- Partition of `Z'` by `x % b` has cardinalities summing to `Z'.card`. -/
theorem sum_card_mod_classes (Z' : Finset ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card = Z'.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨x % b, Nat.mod_lt x hb, hx, rfl⟩⟩
  · intro i _ j _ hij
    change Disjoint (Z'.filter fun x ↦ x % b = i) (Z'.filter fun x ↦ x % b = j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [mem_filter] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)

/-- `Nat.clog 2 n ≤ Real.log n / Real.log 2 + 1` for `1 ≤ n`. -/
theorem natClog_two_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    rcases eq_or_ne n 1 with rfl | hne
    · simp
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hlt.le
  have h2 : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast h1
  linarith [natLog_two_le_real_log hn]

/-- Query bound for a `2k`-dimensional `mdFftSumset` with box `(t, ..., t, m, ..., m)`. -/
theorem countQueries_mdFftSumset_pair_le {k : ℕ} (hk : 1 ≤ k) (t m : ℕ)
    (S T : Finset (Fin (2 * k) → ℕ)) :
    (mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m)) S T).countQueries honest ≤
      9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (m + 1) ^ k *
        (Nat.log 2 (t + 1) + Nat.log 2 (m + 1) + 4) := by
  have hd : 1 ≤ 2 * k := by omega
  have hbase := countQueries_mdFftSumset_le hd
    (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m)) S T
  let e : Fin (2 * k) ≃ Fin (k + k) := finCongr (by omega)
  have hf : ∀ i : Fin k,
      packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) (e.symm (Fin.castAdd k i)) = t :=
    fun i ↦ by
      have hidx : e.symm (Fin.castAdd k i) = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hidx]
      exact congr_fun (unpackFst_packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m)) i
  have hs : ∀ i : Fin k,
      packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) (e.symm (Fin.natAdd k i)) = m :=
    fun i ↦ by
      have hidx : e.symm (Fin.natAdd k i) = ⟨k + i.val, by omega⟩ := Fin.ext rfl
      rw [hidx]
      exact congr_fun (unpackSnd_packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m)) i
  have hprod : ∏ j : Fin (2 * k),
      (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) j + 1) =
      (t + 1) ^ k * (m + 1) ^ k := by
    rw [Fintype.prod_equiv e _
      (fun j : Fin (k + k) ↦ packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) (e.symm j) + 1)
      (fun j ↦ by simp only [Equiv.symm_apply_apply])]
    rw [Fin.prod_univ_add]
    congr 1
    · simp_rw [hf]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp_rw [hs]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ j : Fin (2 * k),
      (Nat.log 2 (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) j + 1) + 2) =
      k * (Nat.log 2 (t + 1) + Nat.log 2 (m + 1) + 4) := by
    rw [Fintype.sum_equiv e _
      (fun j : Fin (k + k) ↦
        Nat.log 2 (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m) (e.symm j) + 1) + 2)
      (fun j ↦ by simp only [Equiv.symm_apply_apply])]
    rw [Fin.sum_univ_add]
    simp_rw [hf, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  calc (mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ m)) S T).countQueries honest
      ≤ 9 * 4 ^ (2 * k) * ((t + 1) ^ k * (m + 1) ^ k) *
          (k * (Nat.log 2 (t + 1) + Nat.log 2 (m + 1) + 4)) := by
        simpa only [hprod, hsum] using hbase
    _ = 9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (m + 1) ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (m + 1) + 4) := by ring

/-! ### Algorithm 2: `DisjointSC` (`main.tex` L331–344) -/

/-- Recursive divide-and-conquer `DisjointSC(l, t)` in `FreeM (ArithQuery ℂ)`:
computes all `2k`-tuples `(s₁, ..., s_k, c₁, ..., c_k)` of disjoint subset sums `≤ t` and
their cardinalities from `l` using `2k`-dimensional FFT (`main.tex` Algorithm 2, L331–344). -/
noncomputable def disjointSCList (k t : ℕ) :
    (l : List ℕ) → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | [] => pure {0}
  | [s] => pure ((singletonLiftCard k s).filter fun v ↦ ∀ i, unpackFst v i ≤ t)
  | a :: b :: rest =>
    let l := a :: b :: rest
    let m := l.length / 2
    have h1 : (l.take m).length < l.length := by
      simp only [List.length_take, l, m, List.length_cons]; omega
    have h2 : (l.drop m).length < l.length := by
      simp only [List.length_drop, l, m, List.length_cons]; omega
    do
      let left ← disjointSCList k t (l.take m)
      let right ← disjointSCList k t (l.drop m)
      mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ l.length)) left right
termination_by l => l.length

/-- `DisjointSC(S, t)` on a finite set `S` (`main.tex` Algorithm 2, L331–344). -/
noncomputable def disjointSC (k : ℕ) (S : Finset ℕ) (t : ℕ) :
    FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) :=
  disjointSCList k t (S.sort (· ≤ ·))

/-- Exact specification of `disjointSCList` on any duplicate-free list. -/
theorem eval_disjointSCList (k t : ℕ) (l : List ℕ) (hnd : l.Nodup) :
    ∀ v : Fin (2 * k) → ℕ,
      v ∈ (disjointSCList k t l).eval honest ↔
        HasKSubsetSumCard k l.toFinset (unpackFst v) (unpackSnd v) ∧ ∀ i, unpackFst v i ≤ t := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] =>
      intro v
      simp only [disjointSCList, FreeM.eval_pure, mem_singleton, List.toFinset_nil]
      constructor
      · rintro rfl
        exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k ∅,
          fun _ ↦ Nat.zero_le t⟩
      · rintro ⟨hK, _⟩
        obtain ⟨Y, hsub, _, hsum, hcard⟩ := hasKSubsetSumCard_iff.mp hK
        rw [← packPair_unpack v]
        have hs : unpackFst v = 0 := by
          ext i; rw [← hsum i, Finset.subset_empty.mp (hsub i), sum_empty, Pi.zero_apply]
        have hc : unpackSnd v = 0 := by
          ext i; rw [← hcard i, Finset.subset_empty.mp (hsub i), card_empty, Pi.zero_apply]
        rw [hs, hc, packPair_zero]
    | [s] =>
      intro v
      simp only [disjointSCList, FreeM.eval_pure, mem_filter, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      rw [mem_singletonLiftCard_iff]
    | a :: b :: rest =>
      classical
      set l := a :: b :: rest
      set m := l.length / 2
      have hlen1 : (l.take m).length < n := by
        subst hn; simp only [List.length_take, l, m, List.length_cons]; omega
      have hlen2 : (l.drop m).length < n := by
        subst hn; simp only [List.length_drop, l, m, List.length_cons]; omega
      have hsplit : l.take m ++ l.drop m = l := List.take_append_drop m l
      have hnd_app : (l.take m ++ l.drop m).Nodup := by rwa [hsplit]
      have hnd1 : (l.take m).Nodup := (List.nodup_append.mp hnd_app).1
      have hnd2 : (l.drop m).Nodup := (List.nodup_append.mp hnd_app).2.1
      have hdisj_list := (List.nodup_append.mp hnd_app).2.2
      have hdisj : Disjoint (l.take m).toFinset (l.drop m).toFinset := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hdisj_list x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
      have hunion : l.toFinset = (l.take m).toFinset ∪ (l.drop m).toFinset := by
        conv_lhs => rw [← hsplit]
        exact List.toFinset_append
      have ih1 := ih (l.take m).length hlen1 (l.take m) hnd1 rfl
      have ih2 := ih (l.drop m).length hlen2 (l.drop m) hnd2 rfl
      intro v
      rw [disjointSCList]
      simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset]
      have hzero1 : (0 : Fin (2 * k) → ℕ) ∈ (disjointSCList k t (l.take m)).eval honest :=
        (ih1 0).mpr ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using
          hasKSubsetSumCard_zero k _, fun _ ↦ Nat.zero_le t⟩
      have hzero2 : (0 : Fin (2 * k) → ℕ) ∈ (disjointSCList k t (l.drop m)).eval honest :=
        (ih2 0).mpr ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using
          hasKSubsetSumCard_zero k _, fun _ ↦ Nat.zero_le t⟩
      rw [insert_eq_of_mem hzero1, insert_eq_of_mem hzero2]
      constructor
      · rintro ⟨⟨x, hx, y, hy, rfl⟩, hle⟩
        obtain ⟨hxK, _⟩ := (ih1 x).mp hx
        obtain ⟨hyK, _⟩ := (ih2 y).mp hy
        have hcomb := hxK.of_disjoint_union hdisj hyK
        rw [← hunion] at hcomb
        have hle_pack : ∀ i, packPair (unpackFst (x + y)) (unpackSnd (x + y)) i ≤
            packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ l.length) i := fun i ↦ by
          rw [packPair_unpack]; exact hle i
        exact ⟨hcomb, (packPair_le_iff.mp hle_pack).1⟩
      · rintro ⟨hK, hle⟩
        rw [hunion] at hK
        obtain ⟨s₁, c₁, s₂, c₂, hK₁, hK₂, hs, hc⟩ := hK.split_disjoint_union hdisj
        have hs₁_le : ∀ i, s₁ i ≤ t := fun i ↦ by
          have h1 := congr_fun hs i; have h2 := hle i; simp only [Pi.add_apply] at h1; omega
        have hs₂_le : ∀ i, s₂ i ≤ t := fun i ↦ by
          have h1 := congr_fun hs i; have h2 := hle i; simp only [Pi.add_apply] at h1; omega
        have hx_mem : packPair s₁ c₁ ∈ (disjointSCList k t (l.take m)).eval honest :=
          (ih1 (packPair s₁ c₁)).mpr (by simpa only [unpackFst_packPair, unpackSnd_packPair] using
            ⟨hK₁, hs₁_le⟩)
        have hy_mem : packPair s₂ c₂ ∈ (disjointSCList k t (l.drop m)).eval honest :=
          (ih2 (packPair s₂ c₂)).mpr (by simpa only [unpackFst_packPair, unpackSnd_packPair] using
            ⟨hK₂, hs₂_le⟩)
        have hsum_v : packPair s₁ c₁ + packPair s₂ c₂ = v := by
          rw [packPair_add, hs, hc, packPair_unpack]
        refine ⟨⟨packPair s₁ c₁, hx_mem, packPair s₂ c₂, hy_mem, hsum_v⟩, ?_⟩
        rw [← packPair_unpack v, packPair_le_iff]
        refine ⟨hle, fun i ↦ ?_⟩
        obtain ⟨Y, hYsub, _, _, hYcard⟩ := hasKSubsetSumCard_iff.mp hK
        rw [← hYcard i]
        have hcard_le : (Y i).card ≤ l.toFinset.card :=
          Finset.card_le_card (hunion ▸ hYsub i)
        exact hcard_le.trans (List.toFinset_card_le l)

/-- Exact correctness of `disjointSC k S t` (`main.tex` Algorithm 2, L331–344). -/
theorem eval_disjointSC (k : ℕ) (S : Finset ℕ) (t : ℕ) (v : Fin (2 * k) → ℕ) :
    v ∈ (disjointSC k S t).eval honest ↔
      HasKSubsetSumCard k S (unpackFst v) (unpackSnd v) ∧ ∀ i, unpackFst v i ≤ t := by
  have hto : (S.sort (· ≤ ·)).toFinset = S := by
    ext x; simp only [List.mem_toFinset, Finset.mem_sort]
  simpa only [disjointSC, hto] using eval_disjointSCList k t (S.sort (· ≤ ·)) (S.sort_nodup _) v

/-- Helper: `Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m` for `2 ≤ m`. -/
private theorem clog_two_half_ceil_lt {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  have hc_pos : 1 ≤ Nat.clog 2 m := by
    have hlt : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two (by omega)
    omega
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
  have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
    conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
  have hhalf : (m + 1) / 2 ≤ 2 ^ (Nat.clog 2 m - 1) := by omega
  have hclog : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 m - 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hhalf
  omega

/-- Arithmetic query complexity of `disjointSCList`. -/
theorem countQueries_disjointSCList_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (l : List ℕ) :
    (disjointSCList k t l).countQueries honest ≤
      9 * k * 4 ^ (2 * k) * 2 ^ k * (t + 1) ^ k * l.length ^ k *
        (Nat.log 2 (t + 1) + Nat.log 2 (l.length + 1) + 4) * Nat.clog 2 l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] =>
      simp only [disjointSCList, FreeM.countQueries_pure, Nat.zero_le]
    | [_] =>
      simp only [disjointSCList, FreeM.countQueries_pure, Nat.zero_le]
    | a :: b :: rest =>
      set l := a :: b :: rest
      set m := l.length / 2
      have hlen_ge : 2 ≤ l.length := by simp only [l, List.length_cons]; omega
      have h1len : (l.take m).length = m := by
        simp only [List.length_take, m]; omega
      have h2len : (l.drop m).length = l.length - m := List.length_drop
      have hlen1_lt : (l.take m).length < n := by subst hn; omega
      have hlen2_lt : (l.drop m).length < n := by subst hn; omega
      have hsum_len : (l.take m).length + (l.drop m).length = l.length := by omega
      have h1le : (l.take m).length ≤ (l.length + 1) / 2 := by omega
      have h2le : (l.drop m).length ≤ (l.length + 1) / 2 := by omega
      have hclog1 : Nat.clog 2 (l.take m).length + 1 ≤ Nat.clog 2 l.length :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 h1le) 1).trans (clog_two_half_ceil_lt hlen_ge)
      have hclog2 : Nat.clog 2 (l.drop m).length + 1 ≤ Nat.clog 2 l.length :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 h2le) 1).trans (clog_two_half_ceil_lt hlen_ge)
      have ih1 := ih (l.take m).length hlen1_lt (l.take m) rfl
      have ih2 := ih (l.drop m).length hlen2_lt (l.drop m) rfl
      set C := 9 * k * 4 ^ (2 * k) * 2 ^ k * (t + 1) ^ k
      set L := Nat.log 2 (t + 1) + Nat.log 2 (l.length + 1) + 4
      have hL1 : Nat.log 2 (t + 1) + Nat.log 2 ((l.take m).length + 1) + 4 ≤ L := by
        have := Nat.log_mono_right (b := 2) (by omega : (l.take m).length + 1 ≤ l.length + 1)
        omega
      have hL2 : Nat.log 2 (t + 1) + Nat.log 2 ((l.drop m).length + 1) + 4 ≤ L := by
        have := Nat.log_mono_right (b := 2) (by omega : (l.drop m).length + 1 ≤ l.length + 1)
        omega
      have hq1 : (disjointSCList k t (l.take m)).countQueries honest ≤
          C * (l.take m).length ^ k * L * (Nat.clog 2 l.length - 1) := by
        refine ih1.trans ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1) (by omega)
      have hq2 : (disjointSCList k t (l.drop m)).countQueries honest ≤
          C * (l.drop m).length ^ k * L * (Nat.clog 2 l.length - 1) := by
        refine ih2.trans ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hL2) (by omega)
      have hpow_sum : (l.take m).length ^ k + (l.drop m).length ^ k ≤ l.length ^ k := by
        rw [← hsum_len]
        exact pow_add_pow_le_add_pow _ _ hk
      have hlp1 : (l.length + 1) ^ k ≤ 2 ^ k * l.length ^ k := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) k
      have hcomb : (mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ l.length))
          ((disjointSCList k t (l.take m)).eval honest)
          ((disjointSCList k t (l.drop m)).eval honest)).countQueries honest ≤
          C * l.length ^ k * L := by
        refine (countQueries_mdFftSumset_pair_le hk t l.length _ _).trans ?_
        calc 9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (l.length + 1) ^ k * L
            ≤ 9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (2 ^ k * l.length ^ k) * L :=
              Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hlp1)
          _ = C * l.length ^ k * L := by simp only [C]; ring
      rw [disjointSCList]
      simp only [FreeM.countQueries_bind]
      have hclog_pos : 1 ≤ Nat.clog 2 l.length := by omega
      have hfinal : (disjointSCList k t (l.take m)).countQueries honest +
            ((disjointSCList k t (l.drop m)).countQueries honest +
              (mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ l.length))
                ((disjointSCList k t (l.take m)).eval honest)
                ((disjointSCList k t (l.drop m)).eval honest)).countQueries honest) ≤
          C * l.length ^ k * L * Nat.clog 2 l.length := by
        calc (disjointSCList k t (l.take m)).countQueries honest +
              ((disjointSCList k t (l.drop m)).countQueries honest +
                (mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ l.length))
                  ((disjointSCList k t (l.take m)).eval honest)
                  ((disjointSCList k t (l.drop m)).eval honest)).countQueries honest)
            ≤ C * (l.take m).length ^ k * L * (Nat.clog 2 l.length - 1) +
                (C * (l.drop m).length ^ k * L * (Nat.clog 2 l.length - 1) +
                  C * l.length ^ k * L) := by omega
          _ = C * ((l.take m).length ^ k + (l.drop m).length ^ k) * L * (Nat.clog 2 l.length - 1) +
                C * l.length ^ k * L := by ring
          _ ≤ C * l.length ^ k * L * (Nat.clog 2 l.length - 1) + C * l.length ^ k * L := by
                gcongr
          _ = C * l.length ^ k * L * ((Nat.clog 2 l.length - 1) + 1) := by ring
          _ = C * l.length ^ k * L * Nat.clog 2 l.length := by rw [Nat.sub_add_cancel hclog_pos]
      simpa only [hn, C, L, l, m] using hfinal

/-- Arithmetic query complexity of `disjointSC k S t` (`main.tex` L297). -/
theorem countQueries_disjointSC_le {k : ℕ} (hk : 1 ≤ k) (S : Finset ℕ) (t : ℕ) :
    (disjointSC k S t).countQueries honest ≤
      9 * k * 4 ^ (2 * k) * 2 ^ k * (t + 1) ^ k * S.card ^ k *
        (Nat.log 2 (t + 1) + Nat.log 2 (S.card + 1) + 4) * Nat.clog 2 S.card := by
  simpa only [disjointSC, Finset.length_sort] using
    countQueries_disjointSCList_le hk t (S.sort (· ≤ ·))

/-! ### Algorithm 3: `DisjointSS` (`main.tex` L346–362, Lemma L301, Theorem L311) -/

/-- Modulus parameter `b = max 1 ⌊(n^k * clog₂ n)^{1/(k+1)}⌋` for `DisjointSS`
(`main.tex` L353). -/
noncomputable def koiliarisB (k n : ℕ) : ℕ :=
  max 1 (Nat.floor (((n : ℝ) ^ k * (Nat.clog 2 n : ℝ)) ^ ((1 : ℝ) / (k + 1))))

/-- `1 ≤ koiliarisB k n`. -/
theorem one_le_koiliarisB (k n : ℕ) : 1 ≤ koiliarisB k n := le_max_left _ _

/-- For `1 ≤ n` and `1 ≤ k`, `koiliarisB k n ≤ n`. -/
theorem koiliarisB_le_self {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : koiliarisB k n ≤ n := by
  rw [koiliarisB, max_le_iff]
  refine ⟨hn, Nat.floor_le_of_le ?_⟩
  have hclog : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hbase : (n : ℝ) ^ k * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    rw [pow_succ]; gcongr
  calc ((n : ℝ) ^ k * (Nat.clog 2 n : ℝ)) ^ ((1 : ℝ) / (k + 1))
      ≤ ((n : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (k + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ = (n : ℝ) ^ (1 : ℝ) := by
        congr 1
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        exact mul_one_div_cancel hne
    _ = (n : ℝ) := Real.rpow_one _

/-- Recursive fold combining congruence classes `0, ..., m - 1` mod `b` in
`FreeM (ArithQuery ℂ)`. -/
noncomputable def disjointSSLoop (k : ℕ) (Z' : Finset ℕ) (t b : ℕ) :
    ℕ → FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ))
  | 0 => pure {0}
  | l + 1 => do
    let acc ← disjointSSLoop k Z' t b l
    let Sl := Z'.filter fun x ↦ x % b = l
    let Ql := Sl.image (· / b)
    let RQ ← disjointSC k Ql (t / b)
    let Rl := RQ.image fun v i ↦ unpackFst v i * b + unpackSnd v i * l
    mdFftSumset (fun _ : Fin k ↦ t) acc Rl

/-- **Algorithm 3 (`DisjointSS`, `main.tex` L346–362)**: deterministic `k`-Subset Sum via
congruence classes mod `b` and multidimensional FFT. -/
noncomputable def disjointSS (k : ℕ) (Z : Finset ℕ) (t : ℕ) :
    FreeM (ArithQuery ℂ) (Finset (Fin k → ℕ)) :=
  let Z' := Z.filter (· ≤ t)
  let b := koiliarisB k Z'.card
  disjointSSLoop k Z' t b b

/-- The multivariate polynomial returned by Algorithm 3 (`main.tex` Lemma `lem:disjointness`,
L301–304). -/
noncomputable def disjointSSPoly (k : ℕ) (Z : Finset ℕ) (t : ℕ) : MvPolynomial (Fin k) ℕ :=
  setToMvPoly ((disjointSS k Z t).eval honest)

/-- Reconstruction bijection between quotient-class disjoint sums and residue-class sums. -/
private theorem hasKSubsetSum_modClass_iff {k t b l : ℕ} (hb : 1 ≤ b) {Sl : Finset ℕ}
    (hmod : ∀ x ∈ Sl, x % b = l) (s : Fin k → ℕ) (hs : ∀ i, s i ≤ t) :
    HasKSubsetSum k Sl s ↔
      ∃ v : Fin (2 * k) → ℕ,
        HasKSubsetSumCard k (Sl.image (· / b)) (unpackFst v) (unpackSnd v) ∧
        (∀ i, unpackFst v i ≤ t / b) ∧
        (fun i ↦ unpackFst v i * b + unpackSnd v i * l) = s := by
  classical
  have hinj : Set.InjOn (· / b) (Sl : Set ℕ) := by
    intro x hx y hy hdiv
    have hxm := hmod x (Finset.mem_coe.mp hx)
    have hym := hmod y (Finset.mem_coe.mp hy)
    have h1 := Nat.div_add_mod x b
    have h2 := Nat.div_add_mod y b
    have hq : x / b = y / b := hdiv
    rw [← h1, ← h2, hxm, hym, hq]
  constructor
  · intro hK
    obtain ⟨Y, hYsub, hYdisj, hYsum⟩ := hasKSubsetSum_iff.mp hK
    let q : Fin k → ℕ := fun i ↦ ((Y i).image (· / b)).sum id
    let c : Fin k → ℕ := fun i ↦ ((Y i).image (· / b)).card
    have hsum_eq : ∀ i, q i * b + c i * l = s i := by
      intro i
      have hcard_eq : c i = (Y i).card :=
        Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hYsub i))
      have hq_eq : q i = (Y i).sum (· / b) := by
        simpa only [q, Function.comp_def, id_eq] using
          Finset.sum_image (f := id) (g := (· / b)) (hinj.mono (by exact_mod_cast hYsub i))
      rw [hq_eq, hcard_eq, Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_add_distrib, ← hYsum i]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxmod := hmod x (hYsub i hx)
      have hdm := Nat.div_add_mod x b
      dsimp only [id_eq]
      rw [mul_comm (x / b) b, ← hxmod, hdm]
    refine ⟨packPair q c, ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [unpackFst_packPair, unpackSnd_packPair, hasKSubsetSumCard_iff]
      refine ⟨fun i ↦ (Y i).image (· / b), fun i ↦ Finset.image_subset_image (hYsub i), ?_,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      intro i j hij
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu1
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hu2
      have hxeq : x = y := hinj (hYsub i hx) (hYsub j hy) hxy.symm
      exact Finset.disjoint_left.mp (hYdisj hij) hx (hxeq ▸ hy)
    · simp only [unpackFst_packPair]
      have hle : q i * b ≤ t := by have := hsum_eq i; have := hs i; omega
      exact (Nat.le_div_iff_mul_le hb).mpr hle
    · simp only [unpackFst_packPair, unpackSnd_packPair]
      exact hsum_eq i
  · rintro ⟨v, hvK, _, hv_eq⟩
    obtain ⟨W, hWsub, hWdisj, hWsum, hWcard⟩ := hasKSubsetSumCard_iff.mp hvK
    let Y : Fin k → Finset ℕ := fun i ↦ Sl.filter fun x ↦ x / b ∈ W i
    have hYimg : ∀ i, (Y i).image (· / b) = W i := by
      intro i
      ext u
      simp only [mem_image, Y, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxu⟩, rfl⟩; exact hxu
      · intro hu
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hWsub i hu)
        exact ⟨x, ⟨hx, hu⟩, rfl⟩
    rw [hasKSubsetSum_iff]
    refine ⟨Y, fun i ↦ filter_subset _ _, ?_, fun i ↦ ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [mem_filter] at hxi hxj
      exact Finset.disjoint_left.mp (hWdisj hij) hxi.2 hxj.2
    · have hcard_eq : (Y i).card = unpackSnd v i := by
        rw [← hWcard i, ← hYimg i]
        exact (Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast filter_subset _ _))).symm
      have hq_eq : (Y i).sum (· / b) = unpackFst v i := by
        rw [← hWsum i, ← hYimg i]
        simpa only [Function.comp_def, id_eq] using
          (Finset.sum_image (f := id) (g := (· / b))
            (hinj.mono (by exact_mod_cast filter_subset _ _))).symm
      have hsum_eq : (Y i).sum id = (Y i).sum (· / b) * b + (Y i).card * l := by
        rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxmod := hmod x (filter_subset _ _ hx)
        have hdm := Nat.div_add_mod x b
        dsimp only [id_eq]
        rw [mul_comm (x / b) b, ← hxmod, hdm]
      rw [hsum_eq, hq_eq, hcard_eq]
      exact congr_fun hv_eq i

/-- Invariant of `disjointSSLoop`. -/
private theorem eval_disjointSSLoop (k : ℕ) (Z' : Finset ℕ) (t b : ℕ) (hb : 1 ≤ b) :
    ∀ m : ℕ, ∀ s : Fin k → ℕ,
      s ∈ (disjointSSLoop k Z' t b m).eval honest ↔
        HasKSubsetSum k (Z'.filter fun x ↦ x % b < m) s ∧ ∀ i, s i ≤ t
  | 0, s => by
    simp only [disjointSSLoop, FreeM.eval_pure, mem_singleton, Nat.not_lt_zero, filter_false]
    constructor
    · rintro rfl; exact ⟨hasKSubsetSum_zero k ∅, fun _ ↦ Nat.zero_le t⟩
    · rintro ⟨hK, _⟩
      obtain ⟨Y, hsub, _, hsum⟩ := hasKSubsetSum_iff.mp hK
      ext i; rw [← hsum i, Finset.subset_empty.mp (hsub i), sum_empty, Pi.zero_apply]
  | m + 1, s => by
    classical
    have ih := eval_disjointSSLoop k Z' t b hb m
    let prev := Z'.filter fun x ↦ x % b < m
    let curr := Z'.filter fun x ↦ x % b = m
    have hdisj : Disjoint prev curr := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_filter] at hx1 hx2
      omega
    have hunion : (Z'.filter fun x ↦ x % b < m + 1) = prev ∪ curr := by
      ext x
      simp only [prev, curr, mem_filter, mem_union]
      constructor
      · intro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, hlt⟩ | ⟨hx, heq⟩)
        · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        · exact ⟨hx, by omega⟩
    rw [disjointSSLoop]
    simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset]
    have hzero_acc : (0 : Fin k → ℕ) ∈ (disjointSSLoop k Z' t b m).eval honest :=
      (ih 0).mpr ⟨hasKSubsetSum_zero k prev, fun _ ↦ Nat.zero_le t⟩
    have hzero_R : (0 : Fin k → ℕ) ∈ ((disjointSC k (curr.image (· / b)) (t / b)).eval honest).image
        (fun v i ↦ unpackFst v i * b + unpackSnd v i * m) := by
      refine mem_image.mpr ⟨0, (eval_disjointSC k _ (t / b) 0).mpr ?_, ?_⟩
      · exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _,
          fun _ ↦ Nat.zero_le _⟩
      · ext i; simp only [unpackFst_zero, unpackSnd_zero, Pi.zero_apply, zero_mul, add_zero]
    rw [insert_eq_of_mem hzero_acc, insert_eq_of_mem hzero_R, hunion]
    constructor
    · rintro ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, hle⟩
      obtain ⟨hK₁, _⟩ := (ih s₁).mp hs₁
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hs₂
      obtain ⟨hvK, hvle⟩ := (eval_disjointSC k _ (t / b) v).mp hv
      have hs₂_le : ∀ i, unpackFst v i * b + unpackSnd v i * m ≤ t := fun i ↦ by
        have := hle i; simp only [Pi.add_apply] at this; omega
      have hK₂ : HasKSubsetSum k curr (fun i ↦ unpackFst v i * b + unpackSnd v i * m) :=
        (hasKSubsetSum_modClass_iff hb (fun x hx ↦ (mem_filter.mp hx).2) _ hs₂_le).mpr
          ⟨v, hvK, hvle, rfl⟩
      exact ⟨hK₁.of_disjoint_union hdisj hK₂, hle⟩
    · rintro ⟨hK, hle⟩
      obtain ⟨s₁, s₂, hK₁, hK₂, rfl⟩ := hK.split_disjoint_union hdisj
      have hs₁_le : ∀ i, s₁ i ≤ t := fun i ↦ by
        have := hle i; simp only [Pi.add_apply] at this; omega
      have hs₂_le : ∀ i, s₂ i ≤ t := fun i ↦ by
        have := hle i; simp only [Pi.add_apply] at this; omega
      obtain ⟨v, hvK, hvle, hveq⟩ :=
        (hasKSubsetSum_modClass_iff hb (fun x hx ↦ (mem_filter.mp hx).2) s₂ hs₂_le).mp hK₂
      refine ⟨⟨s₁, (ih s₁).mpr ⟨hK₁, hs₁_le⟩, s₂, ?_, rfl⟩, hle⟩
      exact mem_image.mpr ⟨v, (eval_disjointSC k _ (t / b) v).mpr ⟨hvK, hvle⟩, hveq⟩

/-- Exact correctness of Algorithm 3 (`DisjointSS`). -/
theorem mem_eval_disjointSS_iff (k : ℕ) (Z : Finset ℕ) (t : ℕ) (s : Fin k → ℕ) :
    s ∈ (disjointSS k Z t).eval honest ↔ HasKSubsetSum k Z s ∧ ∀ i, s i ≤ t := by
  let Z' := Z.filter (· ≤ t)
  let b := koiliarisB k Z'.card
  have hb : 1 ≤ b := one_le_koiliarisB k Z'.card
  have hfilt : (Z'.filter fun x ↦ x % b < b) = Z' := by
    ext x; simp only [mem_filter, and_iff_left_iff_imp]
    intro _; exact Nat.mod_lt x hb
  have hloop := eval_disjointSSLoop k Z' t b hb b s
  rw [hfilt] at hloop
  change s ∈ (disjointSSLoop k Z' t b b).eval honest ↔ _
  rw [hloop]
  exact ⟨fun ⟨h, hle⟩ ↦ ⟨(hasKSubsetSum_filter_le_iff hle).mp h, hle⟩,
    fun ⟨h, hle⟩ ↦ ⟨(hasKSubsetSum_filter_le_iff hle).mpr h, hle⟩⟩

/-- **Lemma `lem:disjointness` (`main.tex` L301–304)**: there is a term
`x_1^{t'_1} ... x_k^{t'_k}` in the polynomial returned by Algorithm 3 (`DisjointSS`) if and
only if there exist `k` disjoint subsets `Z_1, ..., Z_k ⊆ Z` with `Σ(Z_i) = t'_i` (for
`t'_i ≤ t`). -/
theorem lemma_disjointness (k : ℕ) (Z : Finset ℕ) (t : ℕ) (targets : Fin k → ℕ)
    (ht : ∀ i, targets i ≤ t) :
    (disjointSSPoly k Z t).coeff (Finsupp.equivFunOnFinite.symm targets) ≠ 0 ↔
      HasKSubsetSum k Z targets := by
  rw [disjointSSPoly, coeff_setToMvPoly]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
    mem_eval_disjointSS_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩

/-- Exact query count bound for `disjointSSLoop`. -/
private theorem countQueries_disjointSSLoop_le {k : ℕ} (hk : 1 ≤ k) (Z' : Finset ℕ) (t b : ℕ)
    (m : ℕ) :
    (disjointSSLoop k Z' t b m).countQueries honest ≤
      ∑ l ∈ Finset.range m,
        (9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
            ((Z'.filter fun x ↦ x % b = l).card) ^ k *
            (Nat.log 2 (t / b + 1) + Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) + 4) *
            Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card +
          9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by
  induction m with
  | zero =>
    simp only [disjointSSLoop, FreeM.countQueries_pure, Finset.range_zero, Finset.sum_empty,
      le_refl]
  | succ m ih =>
    rw [disjointSSLoop, Finset.sum_range_succ]
    simp only [FreeM.countQueries_bind]
    set Sl := Z'.filter fun x ↦ x % b = m
    set Ql := Sl.image (· / b)
    have hQcard : Ql.card ≤ Sl.card := Finset.card_image_le
    have hsc := countQueries_disjointSC_le hk Ql (t / b)
    have hsc' : (disjointSC k Ql (t / b)).countQueries honest ≤
        9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * Sl.card ^ k *
          (Nat.log 2 (t / b + 1) + Nat.log 2 (Sl.card + 1) + 4) * Nat.clog 2 Sl.card := by
      refine hsc.trans ?_
      gcongr
    have hfft := countQueries_mdFftSumset_uniform_le hk t
      ((disjointSSLoop k Z' t b m).eval honest)
      (((disjointSC k Ql (t / b)).eval honest).image
        (fun v i ↦ unpackFst v i * b + unpackSnd v i * m))
    omega

/-- Helper: `(Nat.log 2 (t + 1) : ℝ) + 2 ≤ (2 / Real.log 2 + 6) * (Real.log t + 1)` for `1 ≤ t`. -/
theorem natLog_succ_add_two_le {t : ℕ} (ht : 1 ≤ t) :
    (Nat.log 2 (t + 1) : ℝ) + 2 ≤ (2 / Real.log 2 + 6) * (Real.log (t : ℝ) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 := natLog_two_le_real_log (by omega : 1 ≤ t + 1)
  have h2 : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (t : ℝ) := by
    calc Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (2 * (t : ℝ)) :=
          Real.log_le_log (by positivity) (by push_cast; linarith)
      _ = Real.log 2 + Real.log (t : ℝ) := Real.log_mul (by norm_num) (by linarith)
  have h3 : (Nat.log 2 (t + 1) : ℝ) ≤ 1 + Real.log (t : ℝ) / Real.log 2 := by
    have : Real.log ((t + 1 : ℕ) : ℝ) / Real.log 2 ≤ 1 + Real.log (t : ℝ) / Real.log 2 := by
      rw [div_le_iff₀ hlog2]
      have : (1 + Real.log (t : ℝ) / Real.log 2) * Real.log 2 =
          Real.log 2 + Real.log (t : ℝ) := by field_simp
      linarith
    linarith
  have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
  have h4 : Real.log (t : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (t : ℝ) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hlog2.le
  nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hlog2]

/-- **Deterministic $k$-Subset Sum Theorem (`main.tex` L311–313)**:
Given a set `Z ⊆ ℕ` of `n ≥ 1` positive integers and targets `t₁, ..., t_k` with
`∀ i, targets i ≤ t` (`1 ≤ t`), Algorithm 3 (`disjointSS`) decides $k$-Subset Sum exactly
in `Õ(n^{k/(k+1)} t^k)` arithmetic operations. -/
theorem theorem_deterministic_kss {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (targets : Fin k → ℕ) (t : ℕ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, targets i ≤ t) →
        (targets ∈ (disjointSS k Z t).eval honest ↔ HasKSubsetSum k Z targets) ∧
        ((disjointSS k Z t).countQueries honest : ℝ) ≤
          C * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Klog : ℝ := 2 / Real.log 2 + 6
  set C₀ : ℝ := (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k +
      9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog) * (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1))
  refine ⟨C₀, by positivity, fun Z targets t hpos hZcard ht htargets ↦ ?_⟩
  refine ⟨by rw [mem_eval_disjointSS_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htargets⟩⟩, ?_⟩
  set Z' := Z.filter (· ≤ t)
  set n' := Z'.card
  set b := koiliarisB k n'
  have hb1 : 1 ≤ b := one_le_koiliarisB k n'
  have hn'le_n : n' ≤ Z.card := Finset.card_filter_le _ _
  have hn'le_t : n' ≤ t := by
    have hsub : Z' ⊆ Finset.Icc 1 t := fun z hz ↦ by
      rw [mem_filter] at hz; rw [Finset.mem_Icc]; exact ⟨hpos z hz.1, hz.2⟩
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlogt : (Nat.log 2 (t + 1) : ℝ) + 2 ≤ Klog * (Real.log (t : ℝ) + 1) :=
    natLog_succ_add_two_le ht
  have hlogt_nonneg : 0 ≤ Real.log (t : ℝ) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast ht)]
  have hbase := countQueries_disjointSSLoop_le hk Z' t b b
  change ((disjointSSLoop k Z' t b b).countQueries honest : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos n' with hn'0 | hn'pos
  · have hZ'empty : Z' = ∅ := Finset.card_eq_zero.mp hn'0
    have hexp_ne : ((1 : ℝ) / ((k : ℝ) + 1)) ≠ 0 := by positivity
    have hb_eq : b = 1 := by
      simp only [b, hn'0, koiliarisB, Nat.cast_zero, zero_pow (by omega : k ≠ 0), zero_mul,
        Real.zero_rpow hexp_ne, Nat.floor_zero, max_eq_left (Nat.zero_le 1)]
    have hq0 : (disjointSSLoop k Z' t b b).countQueries honest ≤
        9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2) := by
      refine hbase.trans ?_
      rw [hb_eq, Finset.sum_range_one]
      simp only [hZ'empty, filter_empty, card_empty, zero_pow (by omega : k ≠ 0),
        mul_zero, zero_mul, zero_add, le_refl]
    have hqR : ((disjointSSLoop k Z' t b b).countQueries honest : ℝ) ≤
        9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2) := by
      exact_mod_cast hq0
    have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) :=
      Real.one_le_rpow (by exact_mod_cast hZcard) (by positivity)
    have hL1 : (1 : ℝ) ≤ (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) :=
      Real.one_le_rpow (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Z.card by
        exact_mod_cast hZcard)]) (by positivity)
    have hC1 : (1 : ℝ) ≤ (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) :=
      Real.one_le_rpow (by linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2]) (by positivity)
    have hpart : 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog ≤ C₀ := by
      have hA : 0 ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k := by positivity
      have hB : 0 ≤ 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog := by positivity
      simp only [C₀]
      nlinarith
    calc ((disjointSSLoop k Z' t b b).countQueries honest : ℝ)
        ≤ 9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2) := hqR
      _ ≤ (9 * (k : ℝ) * 4 ^ k * (2 ^ k * (t : ℝ) ^ k)) * (Klog * (Real.log (t : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htp1 (by positivity)) hlogt
            (by positivity) (by positivity)
      _ = (9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog) * 1 * (t : ℝ) ^ k *
            (1 * (Real.log (t : ℝ) + 1)) := by ring
      _ ≤ C₀ * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1)) := by
          gcongr
  · have hb_le_n' : b ≤ n' := koiliarisB_le_self hk hn'pos
    have hb_le_t : b ≤ t := hb_le_n'.trans hn'le_t
    have hsum_mod : ∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k ≤ n' ^ k := by
      calc ∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k
          ≤ (∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card) ^ k :=
            sum_pow_le_pow_sum _ _ hk
        _ = n' ^ k := by rw [sum_card_mod_classes Z' hb1]
    have hloop_nat : (disjointSSLoop k Z' t b b).countQueries honest ≤
        9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * n' ^ k *
          (2 * Nat.log 2 (t + 1) + 4) * Nat.clog 2 n' +
        b * (9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)) := by
      refine hbase.trans ?_
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ l ∈ Finset.range b,
              9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                (Z'.filter fun x ↦ x % b = l).card ^ k *
                (Nat.log 2 (t / b + 1) +
                  Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) + 4) *
                Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card
            ≤ ∑ l ∈ Finset.range b,
                9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                  (Z'.filter fun x ↦ x % b = l).card ^ k *
                  (2 * Nat.log 2 (t + 1) + 4) * Nat.clog 2 n' := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hcl : (Z'.filter fun x ↦ x % b = l).card ≤ n' := Finset.card_filter_le _ _
              have hlog1 : Nat.log 2 (t / b + 1) ≤ Nat.log 2 (t + 1) :=
                Nat.log_mono_right (Nat.add_le_add_right (Nat.div_le_self t b) 1)
              have hlog2' : Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) ≤
                  Nat.log 2 (t + 1) :=
                Nat.log_mono_right (Nat.add_le_add_right (hcl.trans hn'le_t) 1)
              have hclog : Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card ≤ Nat.clog 2 n' :=
                Nat.clog_mono_right 2 hcl
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hclog
          _ = 9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                (∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k) *
                (2 * Nat.log 2 (t + 1) + 4) * Nat.clog 2 n' := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          _ ≤ 9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * n' ^ k *
                (2 * Nat.log 2 (t + 1) + 4) * Nat.clog 2 n' := by gcongr
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl]
    have hloopR : ((disjointSSLoop k Z' t b b).countQueries honest : ℝ) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
          (2 * (Nat.log 2 (t + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ) +
        (b : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2)) := by
      exact_mod_cast hloop_nat
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have htb_pow : (((t / b : ℕ) : ℝ) + 1) ^ k ≤ 2 ^ k * ((t : ℝ) ^ k / (b : ℝ) ^ k) := by
      rw [← div_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hdiv : ((t / b : ℕ) : ℝ) ≤ (t : ℝ) / (b : ℝ) := Nat.cast_div_le
      have h1 : (1 : ℝ) ≤ (t : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hb_le_t)
      linarith
    set X : ℝ := ((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ)) ^ ((1 : ℝ) / (k + 1))
    have hX_nonneg : 0 ≤ X := by positivity
    have hX_pow : X ^ (k + 1) = (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) := by
      simp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [h1, Real.rpow_one]
    have hX_le_2b : X ≤ 2 * (b : ℝ) := by
      have hlt : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
      have hfl : (Nat.floor X : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_right 1 (Nat.floor X)
      have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    have hb_le_max : (b : ℝ) ≤ max 1 X := by
      simp only [b, koiliarisB]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le_max_left 1 (Nat.floor_le hX_nonneg)
    have hterm1_bal : (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (b : ℝ) ^ k ≤ 2 ^ k * max 1 X := by
      rw [← hX_pow, pow_succ, mul_div_right_comm]
      have hXdiv : X ^ k / (b : ℝ) ^ k ≤ 2 ^ k := by
        rw [div_le_iff₀ (pow_pos hb_pos k)]
        calc X ^ k ≤ (2 * (b : ℝ)) ^ k := pow_le_pow_left₀ hX_nonneg hX_le_2b k
          _ = 2 ^ k * (b : ℝ) ^ k := mul_pow 2 (b : ℝ) k
      calc X ^ k / (b : ℝ) ^ k * X ≤ 2 ^ k * X := mul_le_mul_of_nonneg_right hXdiv hX_nonneg
        _ ≤ 2 ^ k * max 1 X := mul_le_mul_of_nonneg_left (le_max_right 1 X) (by positivity)
    have hmaxX : max 1 X ≤
        (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) *
          (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) := by
      have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZcard
      have hlogZ0 : 0 ≤ Real.log (Z.card : ℝ) := Real.log_nonneg hZ1
      have h1le : (1 : ℝ) ≤
          (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) *
            (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) := by
        have ha : (1 : ℝ) ≤ (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) :=
          Real.one_le_rpow (by linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2])
            (by positivity)
        have hb' : (1 : ℝ) ≤ (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) :=
          Real.one_le_rpow hZ1 (by positivity)
        have hc : (1 : ℝ) ≤ (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) :=
          Real.one_le_rpow (by linarith) (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb') hc
      refine max_le h1le ?_
      have hclog_le : (Nat.clog 2 n' : ℝ) ≤
          (1 / Real.log 2 + 1) * (Real.log (Z.card : ℝ) + 1) := by
        have h1 := natClog_two_le_real_log hn'pos
        have h2 : Real.log (n' : ℝ) ≤ Real.log (Z.card : ℝ) :=
          Real.log_le_log (by exact_mod_cast hn'pos) (by exact_mod_cast hn'le_n)
        have h3 : Real.log (n' : ℝ) / Real.log 2 ≤
            (1 / Real.log 2) * Real.log (Z.card : ℝ) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right h2 hlog2.le
        nlinarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2]
      have hn'_pow : (n' : ℝ) ^ k ≤ (Z.card : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'le_n) k
      have hprod_le : (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) ≤
          (Z.card : ℝ) ^ k * ((1 / Real.log 2 + 1) * (Real.log (Z.card : ℝ) + 1)) :=
        mul_le_mul hn'_pow hclog_le (by positivity) (by positivity)
      calc X ≤ ((Z.card : ℝ) ^ k *
              ((1 / Real.log 2 + 1) * (Real.log (Z.card : ℝ) + 1))) ^ ((1 : ℝ) / (k + 1)) :=
            Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
        _ = ((Z.card : ℝ) ^ k) ^ ((1 : ℝ) / (k + 1)) *
              ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
                (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) *
              (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have hexp : (k : ℝ) * (1 / ((k : ℝ) + 1)) = (k : ℝ) / (k + 1) := by ring
            rw [hexp]
            ring
    have h1_bound :
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
          (2 * (Nat.log 2 (t + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k * max 1 X * (t : ℝ) ^ k *
          (Real.log (t : ℝ) + 1) := by
      have h2log : 2 * (Nat.log 2 (t + 1) : ℝ) + 4 ≤ 2 * Klog * (Real.log (t : ℝ) + 1) := by
        linarith
      calc 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
            (2 * (Nat.log 2 (t + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ)
          ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (2 ^ k * ((t : ℝ) ^ k / (b : ℝ) ^ k)) *
              (n' : ℝ) ^ k * (2 * Klog * (Real.log (t : ℝ) + 1)) * (Nat.clog 2 n' : ℝ) := by
            gcongr
        _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog) *
              ((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (b : ℝ) ^ k) * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) := by ring
        _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog) *
              (2 ^ k * max 1 X) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by gcongr
        _ = 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k * max 1 X *
              (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by ring
    have h2_bound :
        (b : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2)) ≤
        9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog * max 1 X * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by
      calc (b : ℝ) * (9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2))
          ≤ max 1 X * (9 * (k : ℝ) * 4 ^ k * (2 ^ k * (t : ℝ) ^ k) *
              (Klog * (Real.log (t : ℝ) + 1))) := by gcongr
        _ = 9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog * max 1 X * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) := by ring
    calc ((disjointSSLoop k Z' t b b).countQueries honest : ℝ)
        ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k +
            9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog) * max 1 X * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) := by linarith
      _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * 2 * Klog * 2 ^ k +
            9 * (k : ℝ) * 4 ^ k * 2 ^ k * Klog) *
            ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) *
              (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) * (t : ℝ) ^ k *
              (Real.log (t : ℝ) + 1) := by gcongr
      _ = C₀ * (Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1)) := by
          simp only [C₀]; ring

end Papers.arxiv_2112_04244
