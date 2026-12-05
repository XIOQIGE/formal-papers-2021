module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Even-Weight Multiple Zeta Block Evaluations at Weights Four and Six

This module bridges `MultipleZeta.multipleZeta` on constant weight blocks $\{s\}^m$ to the
strictly increasing positive-integer multiple sum formulation used in `Papers.arxiv_2102_00821`,
establishes the general positive-weight finite product generating polynomial for
`MultipleZeta.multipleHarmonic`, proves a general Tannery convergence theorem for blocks $\{s\}^m$
($s \ge 2$), and derives the classical Borwein–Bradley–Broadhurst closed-form evaluations for
$\zeta(\{4\}^m)$ and $\zeta(\{6\}^m)$ unconditionally from Euler's complex sine product formula.

## Main declarations

- `multipleZeta_replicate_eq_tsum_strictMono`: equivalence between
  `multipleZeta (List.replicate m s)` and the series over strictly increasing positive $m$-tuples
  $1 \le N_0 < \cdots < N_{m-1}$.
- `sum_neg_one_pow_mul_multipleHarmonic_replicate_pos`: finite generating polynomial identity for
  `multipleHarmonic n (List.replicate m (SignedIndex.pos s))` for any $s \in \mathbb{N}_+$.
- `hasSum_neg_one_pow_mul_multipleZeta_replicate_of_tendsto_prod`: Tannery passage to the limit
  for generating series of $\zeta(\{s\}^m)$ ($s \ge 2$).
- `multipleZeta_replicate_four`, `multipleZeta_replicate_four_sqrt`: closed-form evaluations
  $\zeta(\{4\}^m) = \frac{2 \cdot 2^{2m} \pi^{4m}}{(4m + 2)!}
  = \frac{2 (\sqrt{2}\,\pi)^{4m}}{(4m + 2)!}$.
- `multipleZeta_replicate_six`: closed-form evaluation
  $\zeta(\{6\}^m) = \frac{6 (2\pi)^{6m}}{(6m + 3)!}$.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 5.3 (`lines 1435–1505`):

- ``: `multipleZeta_replicate_eq_tsum_strictMono`,
  `multipleZeta_replicate_four`, `multipleZeta_replicate_four_sqrt`.
- ``: `multipleZeta_replicate_eq_tsum_strictMono`,
  `multipleZeta_replicate_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00821

open Filter Finset MultipleZeta
open scoped Nat Topology

/-! ### Strict-monotone multiple sum bridge -/

/-- Equivalence between `MultipleZeta.multipleZeta` on a constant block $\{s\}^m$ and the
infinite series over strictly increasing positive tuples $1 \le N_0 < \cdots < N_{m-1}$. -/
theorem multipleZeta_replicate_eq_tsum_strictMono (m s : ℕ) :
    multipleZeta (List.replicate m s) =
      ∑' N : {N : Fin m → ℕ // StrictMono N ∧ ∀ i, 1 ≤ N i},
        ∏ i : Fin m, 1 / ((N.1 i : ℝ) ^ s) := by
  rw [multipleZeta_def]
  have hlen : (List.replicate m s).length = m := List.length_replicate
  let e : {N : Fin m → ℕ // StrictMono N ∧ ∀ i, 1 ≤ N i} ≃
      {n : Fin (List.replicate m s).length → ℕ // StrictAnti n} :=
    { toFun := fun N ↦
        ⟨fun i ↦ N.1 (i.cast hlen).rev - 1, fun i j hij ↦ by
          dsimp only
          have hcast : i.cast hlen < j.cast hlen := Fin.lt_def.mpr hij
          have hlt := N.2.1 (Fin.rev_lt_rev.mpr hcast)
          have hge := N.2.2 (j.cast hlen).rev
          omega⟩
      invFun := fun n ↦
        ⟨fun i ↦ n.1 (i.rev.cast hlen.symm) + 1,
          fun i j hij ↦ by
            dsimp only
            have hcast : j.rev.cast hlen.symm < i.rev.cast hlen.symm :=
              Fin.lt_def.mpr (Fin.rev_lt_rev.mpr hij)
            exact Nat.add_lt_add_right (n.2 hcast) 1,
          fun _ ↦ Nat.le_add_left 1 _⟩
      left_inv := fun N ↦ Subtype.ext (funext fun i ↦ by
        have hcast : ((i.rev.cast hlen.symm).cast hlen).rev = i := by simp
        change N.1 ((i.rev.cast hlen.symm).cast hlen).rev - 1 + 1 = N.1 i
        rw [hcast]
        exact Nat.sub_add_cancel (N.2.2 i))
      right_inv := fun n ↦ Subtype.ext (funext fun i ↦ by
        have hcast : (i.cast hlen).rev.rev.cast hlen.symm = i := by simp
        change n.1 ((i.cast hlen).rev.rev.cast hlen.symm) + 1 - 1 = n.1 i
        rw [Nat.add_sub_cancel, hcast]) }
  rw [← e.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  let p : Fin (List.replicate m s).length ≃ Fin m :=
    { toFun := fun i ↦ (i.cast hlen).rev
      invFun := fun i ↦ i.rev.cast hlen.symm
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  rw [← p.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : ((e N).1 i : ℝ) + 1 = (N.1 (p i) : ℝ) := by
    change ((N.1 (p i) - 1 : ℕ) : ℝ) + 1 = (N.1 (p i) : ℝ)
    exact_mod_cast Nat.sub_add_cancel (N.2.2 (p i))
  simp only [hsub, Fin.getElem_fin, List.getElem_replicate]

/-! ### General block product identity and Tannery convergence -/

private lemma multipleHarmonic_succ_replicate_pos (s : ℕ+) (n m : ℕ) :
    multipleHarmonic (n + 1) (List.replicate (m + 1) (SignedIndex.pos s)) =
      multipleHarmonic n (List.replicate (m + 1) (SignedIndex.pos s)) +
        (1 / ((n + 1 : ℕ) : ℝ) ^ s.val) *
          multipleHarmonic n (List.replicate m (SignedIndex.pos s)) := by
  set x : SignedIndex := SignedIndex.pos s
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  dsimp only [List.replicate_succ, List.length_cons]
  let e : ({k : Fin ((List.replicate m x).length + 1) → Fin n // StrictAnti k} ⊕
      {k : Fin (List.replicate m x).length → Fin n // StrictAnti k}) ≃
      {k : Fin ((List.replicate m x).length + 1) → Fin (n + 1) // StrictAnti k} :=
    { toFun := fun u ↦ match u with
        | Sum.inl k =>
          ⟨fun i ↦ Fin.castSucc (k.1 i),
            fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (k.2 hij)⟩
        | Sum.inr k =>
          ⟨Fin.cons (Fin.last n) (fun i ↦ Fin.castSucc (k.1 i)), by
            intro i₁ i₂
            refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact (lt_irrefl _ hij).elim
            · rw [Fin.cons_zero, Fin.cons_succ]
              exact Fin.castSucc_lt_last (k.1 i₂')
            · exact (not_lt_of_gt (Fin.succ_pos i₁') hij).elim
            · rw [Fin.cons_succ, Fin.cons_succ]
              exact Fin.castSucc_lt_castSucc_iff.mpr (k.2 (Fin.succ_lt_succ_iff.mp hij))⟩
      invFun := fun k ↦
        if h : (k.1 0 : ℕ) < n then
          Sum.inl ⟨fun i ↦ ⟨(k.1 i : ℕ), lt_of_le_of_lt (k.2.antitone (Fin.zero_le i)) h⟩,
            fun _ _ hij ↦ k.2 hij⟩
        else
          Sum.inr ⟨fun i ↦ ⟨(k.1 i.succ : ℕ),
              lt_of_lt_of_le (k.2 (Fin.succ_pos i)) (Nat.lt_succ_iff.mp (k.1 0).2)⟩,
            fun _ _ hij ↦ k.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
      left_inv := fun u ↦ by
        rcases u with k | k
        · have h : (k.1 0 : ℕ) < n := (k.1 0).2
          simp [h]
        · simp
      right_inv := fun k ↦ by
        by_cases h : (k.1 0 : ℕ) < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have h0 : k.1 0 = Fin.last n := by
            have hle : (k.1 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (k.1 0).2
            exact Fin.ext (by rw [Fin.val_last]; omega)
          refine Subtype.ext (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact h0.symm }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [e, x]

/-- Finite polynomial generating identity for strict multiple harmonic sums on blocks of an
arbitrary positive integer weight $s \in \mathbb{N}_+$:
$\sum_{m=0}^n (-1)^m H_n(\{s\}^m)\,q^{sm}
  = \prod_{k=0}^{n-1} \left(1 - \frac{q^s}{(k + 1)^s}\right).$ -/
theorem sum_neg_one_pow_mul_multipleHarmonic_replicate_pos (s : ℕ+) (n : ℕ) (q : ℝ) :
    (∑ m ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m (SignedIndex.pos s))) *
        q ^ (s.val * m)) =
      ∏ k ∈ Finset.range n, (1 - q ^ s.val / ((k + 1 : ℕ) : ℝ) ^ s.val) := by
  set x : SignedIndex := SignedIndex.pos s
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [List.replicate_zero, multipleHarmonic_nil, mul_zero, pow_zero, mul_one]
    have hsum_step :
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic (n + 1) (List.replicate (m + 1) x)) *
            q ^ (s.val * (m + 1))) =
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic n (List.replicate (m + 1) x)) *
            q ^ (s.val * (m + 1))) -
        (q ^ s.val / ((n + 1 : ℕ) : ℝ) ^ s.val) *
          ∑ m ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x)) * q ^ (s.val * m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [multipleHarmonic_succ_replicate_pos s n m]
      have hexp : s.val * (m + 1) = s.val * m + s.val := by ring
      rw [hexp, pow_add, pow_succ (-1 : ℝ)]
      ring
    rw [hsum_step]
    have hvanish : multipleHarmonic n (List.replicate (n + 1) x) = 0 :=
      multipleHarmonic_of_lt_length (by simp)
    have htrim :
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic n (List.replicate (m + 1) x)) *
            q ^ (s.val * (m + 1))) + 1 =
        ∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x)) * q ^ (s.val * m) := by
      rw [Finset.sum_range_succ, hvanish, mul_zero, zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ' _ n]
      simp [add_comm]
    linarith

private lemma multipleHarmonic_replicate_pos_bounds {s : ℕ+} (hs : 2 ≤ s.val) (n m : ℕ) :
    0 ≤ multipleHarmonic n (List.replicate m (SignedIndex.pos s)) ∧
      multipleHarmonic n (List.replicate m (SignedIndex.pos s)) ≤
        multipleZetaStar (List.replicate m 2) := by
  set x : SignedIndex := SignedIndex.pos s
  have hnonneg : 0 ≤ multipleHarmonic n (List.replicate m x) := by
    rw [multipleHarmonic_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      simp only [Fin.getElem_fin, List.getElem_replicate, x, SignedIndex.pos_sgn]
      positivity
  have hone : ∀ c ∈ List.replicate m 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hhead : ∀ hne : List.replicate m 2 ≠ [], 2 ≤ (List.replicate m 2).head hne := by
    cases m with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simp
  refine ⟨hnonneg, le_trans ?_ (unsignedHarmonicStar_le_multipleZetaStar hone hhead n)⟩
  rw [multipleHarmonic_def, unsignedHarmonicStar_def]
  have hlen : (List.replicate m x).length = (List.replicate m 2).length := by simp
  let emb : {k : Fin (List.replicate m x).length → Fin n // StrictAnti k} ↪
      {k : Fin (List.replicate m 2).length → Fin n // Antitone k} :=
    ⟨fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2.antitone hij⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ by
        simpa using congrFun (Subtype.mk.inj h) (i.cast hlen))⟩
  have hle_prod :
      (∑ k : {k : Fin (List.replicate m x).length → Fin n // StrictAnti k},
        ∏ i : Fin (List.replicate m x).length,
          (List.replicate m x)[i].sgn ^ ((k.1 i : ℕ) + 1) /
            (((k.1 i : ℕ) + 1 : ℝ) ^ (List.replicate m x)[i].abs)) ≤
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin (List.replicate m 2).length,
          1 / (((k.1 i : ℕ) + 1 : ℝ) ^ (List.replicate m 2)[i]) := by
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← (finCongr hlen).prod_comp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by
      simp only [Fin.getElem_fin, List.getElem_replicate, x, SignedIndex.pos_sgn]
      positivity) fun i _ ↦ ?_
    change (List.replicate m x)[i].sgn ^ ((k.1 i : ℕ) + 1) /
        (((k.1 i : ℕ) + 1 : ℝ) ^ (List.replicate m x)[i].abs) ≤
      1 / (((k.1 i : ℕ) + 1 : ℝ) ^ (List.replicate m 2)[(finCongr hlen) i])
    simp only [Fin.getElem_fin, List.getElem_replicate, x, SignedIndex.pos_sgn, one_pow,
      SignedIndex.pos_abs]
    have hbase : (1 : ℝ) ≤ ((k.1 i : ℕ) + 1 : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (k.1 i : ℕ)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hs)
  exact hle_prod.trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma tendsto_multipleHarmonic_replicate_pos {s : ℕ+} (hs : 2 ≤ s.val) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ multipleHarmonic n (List.replicate m (SignedIndex.pos s)))
      atTop (𝓝 (multipleZeta (List.replicate m s.val))) := by
  set x : SignedIndex := SignedIndex.pos s
  have hhead : ∀ hne : List.replicate m x ≠ [], 2 ≤ ((List.replicate m x).head hne).abs := by
    cases m with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simp [x, hs]
  have hmap_pos : List.replicate m x = (List.replicate m s).map SignedIndex.pos := by simp [x]
  have hmap_val : (List.replicate m s).map PNat.val = List.replicate m s.val := by simp
  have hhead_pnat : ∀ hne : List.replicate m s ≠ [], 2 ≤ ((List.replicate m s).head hne : ℕ) := by
    cases m with
    | zero => intro hne; exact (hne rfl).elim
    | succ _ => intro _; simpa using hs
  have heq_zeta : (∑' k, eulerSumTerm (List.replicate m x) k) =
      multipleZeta (List.replicate m s.val) := by
    rw [← eulerSum_eq_tsum hhead, hmap_pos, eulerSum_map_pos_eq_multipleZeta hhead_pnat, hmap_val]
  rw [← heq_zeta]
  exact tendsto_multipleHarmonic hhead

/-- Tannery passage to the limit for alternating generating series of $\zeta(\{s\}^m)$ when
$s \ge 2$ and $0 < q < 1$: if the finite Euler product $\prod_{k=0}^{n-1} (1 - q^s/(k+1)^s)$
converges to $g$, then $\sum_{m=0}^\infty (-1)^m \zeta(\{s\}^m)\,q^{sm} = g$. -/
theorem hasSum_neg_one_pow_mul_multipleZeta_replicate_of_tendsto_prod
    {s : ℕ+} (hs : 2 ≤ s.val) {q g : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hprod : Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - q ^ s.val / ((k + 1 : ℕ) : ℝ) ^ s.val))
      atTop (𝓝 g)) :
    HasSum
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m s.val)) * q ^ (s.val * m))
      g := by
  set x : SignedIndex := SignedIndex.pos s
  have hdom_sum : Summable (fun m : ℕ ↦ multipleZetaStar (List.replicate m 2) * q ^ (2 * m)) :=
    (hasSum_multipleZetaStar_replicate_two_real_sin hq0 hq1).summable
  have hpow_le : ∀ m : ℕ, q ^ (s.val * m) ≤ q ^ (2 * m) := fun m ↦
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.mul_le_mul_right m hs)
  have htannery : Tendsto
      (fun n : ℕ ↦ ∑' m : ℕ,
        ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x)) * q ^ (s.val * m))
      atTop
      (𝓝 (∑' m : ℕ,
        ((-1 : ℝ) ^ m * multipleZeta (List.replicate m s.val)) * q ^ (s.val * m))) := by
    refine tendsto_tsum_of_dominated_convergence hdom_sum
      (fun m ↦ (((tendsto_multipleHarmonic_replicate_pos hs m).const_mul
        ((-1 : ℝ) ^ m)).mul_const (q ^ (s.val * m)))) ?_
    filter_upwards with n m
    have hbd := multipleHarmonic_replicate_pos_bounds hs n m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hbd.1, abs_of_pos (pow_pos hq0 (s.val * m))]
    exact mul_le_mul hbd.2 (hpow_le m) (by positivity) (le_trans hbd.1 hbd.2)
  have htsum_fin : ∀ n : ℕ,
      (∑' m : ℕ, ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x)) * q ^ (s.val * m)) =
        ∏ k ∈ Finset.range n, (1 - q ^ s.val / ((k + 1 : ℕ) : ℝ) ^ s.val) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact sum_neg_one_pow_mul_multipleHarmonic_replicate_pos s n q
    · intro m hm
      have hgt : n < m := Nat.lt_of_not_ge fun hle ↦ hm (Finset.mem_range.mpr (by omega))
      simp [multipleHarmonic_of_lt_length (by simpa using hgt : n < (List.replicate m x).length)]
  simp_rw [htsum_fin] at htannery
  have hval := tendsto_nhds_unique htannery hprod
  have hsum_zeta : Summable
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m s.val)) * q ^ (s.val * m)) := by
    refine hdom_sum.of_norm_bounded fun m ↦ ?_
    have hnonneg_zeta : 0 ≤ multipleZeta (List.replicate m s.val) :=
      ge_of_tendsto' (tendsto_multipleHarmonic_replicate_pos hs m) fun n ↦
        (multipleHarmonic_replicate_pos_bounds hs n m).1
    have hle_zeta :
        multipleZeta (List.replicate m s.val) ≤ multipleZetaStar (List.replicate m 2) :=
      le_of_tendsto' (tendsto_multipleHarmonic_replicate_pos hs m) fun n ↦
        (multipleHarmonic_replicate_pos_bounds hs n m).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hnonneg_zeta, abs_of_pos (pow_pos hq0 (s.val * m))]
    exact mul_le_mul hle_zeta (hpow_le m) (by positivity) (le_trans hnonneg_zeta hle_zeta)
  exact hval ▸ hsum_zeta.hasSum

private lemma eq_of_hasSum_mul_pow_even {k : ℕ} (hk : 1 ≤ k) {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ a m * q ^ ((2 * k) * m)) (g q))
    (hb : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ b m * q ^ ((2 * k) * m)) (g q))
    (m : ℕ) : a m = b m := by
  let g' : ℝ → ℝ := fun r ↦ g (r ^ ((k : ℝ)⁻¹))
  have hlift : ∀ (c : ℕ → ℝ),
      (∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ c m * q ^ ((2 * k) * m)) (g q)) →
      ∀ {r : ℝ}, 0 < r → r < 1 → HasSum (fun m : ℕ ↦ c m * r ^ (2 * m)) (g' r) := by
    intro c hc r hr0 hr1
    set q : ℝ := r ^ ((k : ℝ)⁻¹)
    have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 _
    have hq1 : q < 1 := Real.rpow_lt_one hr0.le hr1 (inv_pos.mpr (by exact_mod_cast hk))
    have hqk : q ^ k = r := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        inv_mul_cancel₀ (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one]
    refine (hc hq0 hq1).congr_fun fun n ↦ ?_
    rw [show (2 * k) * n = k * (2 * n) from by ring, pow_mul q k (2 * n), hqk]
  exact eq_of_hasSum_mul_pow_two_mul (hlift a ha) (hlift b hb) m

/-! ### Closed-form evaluation for blocks of fours -/

private lemma two_mul_I_mul_sin_mul_sinh (x : ℂ) :
    2 * Complex.I * Complex.sin x * Complex.sinh x =
      Complex.cosh ((1 + Complex.I) * x) - Complex.cosh ((1 - Complex.I) * x) := by
  rw [Complex.sin, Complex.sinh, Complex.cosh, Complex.cosh]
  have h1 : -((1 + Complex.I) * x) = -x + -(Complex.I * x) := by ring
  have h2 : (1 + Complex.I) * x = x + Complex.I * x := by ring
  have h4 : -((1 - Complex.I) * x) = -x + Complex.I * x := by ring
  have h3 : (1 - Complex.I) * x = x + -(Complex.I * x) := by ring
  have hneg2 : -x * Complex.I = -(Complex.I * x) := by ring
  have hpos : x * Complex.I = Complex.I * x := by ring
  rw [h1, h4, h2, h3, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    hneg2, hpos]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  rw [Complex.I_sq]
  ring

private lemma tendsto_prod_four {q : ℝ} (hq0 : 0 < q) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - q ^ 4 / ((k + 1 : ℕ) : ℝ) ^ 4))
      atTop (𝓝 (Real.sin (Real.pi * q) * Real.sinh (Real.pi * q) / (Real.pi * q) ^ 2)) := by
  have hpiq_ne : (Real.pi : ℂ) * (q : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hq0.ne')
  have hden_ne : Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hpiq_ne)
  have hmul := ((Complex.tendsto_euler_sin_prod (q : ℂ)).mul
    (Complex.tendsto_euler_sin_prod (Complex.I * (q : ℂ)))).div_const
      (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2)
  have hc_lim :
      Complex.sin (Real.pi * (q : ℂ)) * Complex.sin (Real.pi * (Complex.I * (q : ℂ))) /
          (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2) =
        ((Real.sin (Real.pi * q) * Real.sinh (Real.pi * q) / (Real.pi * q) ^ 2 : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (Complex.I * (q : ℂ)) = ((Real.pi : ℂ) * (q : ℂ)) * Complex.I
      from by ring, Complex.sin_mul_I]
    have hmul_I :
        Complex.sin ((Real.pi : ℂ) * (q : ℂ)) * (Complex.sinh ((Real.pi : ℂ) * (q : ℂ)) *
            Complex.I) / (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2) =
          Complex.sin ((Real.pi : ℂ) * (q : ℂ)) * Complex.sinh ((Real.pi : ℂ) * (q : ℂ)) /
            ((Real.pi : ℂ) * (q : ℂ)) ^ 2 := by
      field_simp [Complex.I_ne_zero, hpiq_ne]
    rw [hmul_I]; push_cast; rfl
  rw [hc_lim] at hmul
  have hre := (Complex.continuous_re.tendsto _).comp hmul
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  let P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)
  have hfactor : P (q : ℂ) * P (Complex.I * (q : ℂ)) =
      ∏ j ∈ Finset.range n, (1 - (q : ℂ) ^ 4 / ((j + 1 : ℕ) : ℂ) ^ 4) := by
    dsimp only [P]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [mul_pow, Complex.I_sq]; push_cast; field_simp [hj]; ring
  have hprod_eq :
      ((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
          ((Real.pi : ℂ) * (Complex.I * (q : ℂ)) * P (Complex.I * (q : ℂ))) /
          (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2) =
      ((∏ k ∈ Finset.range n, (1 - q ^ 4 / ((k + 1 : ℕ) : ℝ) ^ 4) : ℝ) : ℂ) := by
    rw [show ((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
          ((Real.pi : ℂ) * (Complex.I * (q : ℂ)) * P (Complex.I * (q : ℂ))) =
        (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2) * (P (q : ℂ) * P (Complex.I * (q : ℂ)))
      from by ring, mul_div_cancel_left₀ _ hden_ne, hfactor]
    push_cast; rfl
  change Complex.re (((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
      ((Real.pi : ℂ) * (Complex.I * (q : ℂ)) * P (Complex.I * (q : ℂ))) /
      (Complex.I * ((Real.pi : ℂ) * (q : ℂ)) ^ 2)) = _
  rw [hprod_eq, Complex.ofReal_re]

private lemma hasSum_sin_sinh_div_sq {q : ℝ} (hq0 : 0 < q) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (2 * (2 : ℝ) ^ (2 * m) * Real.pi ^ (4 * m) /
          ((4 * m + 2).factorial : ℝ))) * q ^ (4 * m))
      (Real.sin (Real.pi * q) * Real.sinh (Real.pi * q) / (Real.pi * q) ^ 2) := by
  set x : ℂ := ((Real.pi * q : ℝ) : ℂ)
  have hx_ne : x ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hq0.ne')
  have hdiff := (Complex.hasSum_cosh ((1 + Complex.I) * x)).sub
    (Complex.hasSum_cosh ((1 - Complex.I) * x))
  rw [← two_mul_I_mul_sin_mul_sinh] at hdiff
  have hdiv := hdiff.div_const (2 * Complex.I * x ^ 2)
  have hval : 2 * Complex.I * Complex.sin x * Complex.sinh x / (2 * Complex.I * x ^ 2) =
      ((Real.sin (Real.pi * q) * Real.sinh (Real.pi * q) / (Real.pi * q) ^ 2 : ℝ) : ℂ) := by
    have hsimp : 2 * Complex.I * Complex.sin x * Complex.sinh x / (2 * Complex.I * x ^ 2) =
        Complex.sin x * Complex.sinh x / x ^ 2 := by
      field_simp [Complex.I_ne_zero, hx_ne]
    rw [hsimp]
    dsimp only [x]
    push_cast
    rfl
  rw [hval] at hdiv
  let f : ℕ → ℂ := fun k ↦
    (((1 + Complex.I) * x) ^ (2 * k) / ((2 * k)! : ℂ) -
      ((1 - Complex.I) * x) ^ (2 * k) / ((2 * k)! : ℂ)) / (2 * Complex.I * x ^ 2)
  have h1p : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  have h1m : (1 - Complex.I) ^ 2 = -(2 * Complex.I) := by ring_nf; rw [Complex.I_sq]; ring
  have heven : ∀ k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1), f k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 2 * m := ⟨k / 2, by
      have : k % 2 ≠ 1 := fun h1 ↦ hk ⟨k / 2, show 2 * (k / 2) + 1 = k by omega⟩
      omega⟩
    dsimp only [f]
    rw [mul_pow, mul_pow, pow_mul (1 + Complex.I), pow_mul (1 - Complex.I), h1p, h1m,
      (even_two_mul m).neg_pow, sub_self, zero_div]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by dsimp only at h; omega
  have hod_re := Complex.hasSum_re ((hinj.hasSum_iff heven).mpr hdiv)
  rw [Complex.ofReal_re] at hod_re
  refine hod_re.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply]
  have hterm : f (2 * m + 1) =
      ((((-1 : ℝ) ^ m * (2 * (2 : ℝ) ^ (2 * m) * Real.pi ^ (4 * m) /
        ((4 * m + 2).factorial : ℝ))) * q ^ (4 * m) : ℝ) : ℂ) := by
    dsimp only [f]
    have h2m1 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
    have hpow_I : Complex.I ^ (2 * m + 1) = (-1 : ℂ) ^ m * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    have hsub : ((1 + Complex.I) ^ (2 * (2 * m + 1)) - (1 - Complex.I) ^ (2 * (2 * m + 1))) =
        (2 * Complex.I) * (2 * (-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m)) := by
      rw [pow_mul (1 + Complex.I), pow_mul (1 - Complex.I), h1p, h1m,
        neg_pow (2 * Complex.I) (2 * m + 1), pow_succ (-1 : ℂ), (even_two_mul m).neg_pow,
        one_pow, one_mul, mul_pow, hpow_I]
      ring
    have hxpow : x ^ (2 * (2 * m + 1)) = x ^ 2 * x ^ (4 * m) := by
      rw [h2m1, add_comm, pow_add]
    have hfact_ne : ((4 * m + 2).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcomb :
        (((1 + Complex.I) * x) ^ (2 * (2 * m + 1)) / ((2 * (2 * m + 1))! : ℂ) -
          ((1 - Complex.I) * x) ^ (2 * (2 * m + 1)) / ((2 * (2 * m + 1))! : ℂ)) /
          (2 * Complex.I * x ^ 2) =
        ((-1 : ℂ) ^ m * (2 * (2 : ℂ) ^ (2 * m) * x ^ (4 * m) /
          ((4 * m + 2).factorial : ℂ))) := by
      rw [mul_pow, mul_pow, ← sub_div, ← sub_mul, hsub, hxpow, h2m1]
      field_simp [Complex.I_ne_zero, hx_ne, hfact_ne]
    rw [hcomb]
    dsimp only [x]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

/-- Closed-form evaluation of the multiple zeta value on a block of fours $\{4\}^m$ for all
$m \in \mathbb{N}$:
$\zeta(\{4\}^m) = \frac{2 \cdot 2^{2m} \pi^{4m}}{(4m + 2)!}.$ -/
theorem multipleZeta_replicate_four (m : ℕ) :
    multipleZeta (List.replicate m 4) =
      2 * (2 : ℝ) ^ (2 * m) * Real.pi ^ (4 * m) / ((4 * m + 2).factorial : ℝ) := by
  have heq := eq_of_hasSum_mul_pow_even (k := 2) (by decide)
    (a := fun n ↦ (-1 : ℝ) ^ n * multipleZeta (List.replicate n 4))
    (b := fun n ↦ (-1 : ℝ) ^ n * (2 * (2 : ℝ) ^ (2 * n) * Real.pi ^ (4 * n) /
      ((4 * n + 2).factorial : ℝ)))
    (g := fun q ↦ Real.sin (Real.pi * q) * Real.sinh (Real.pi * q) / (Real.pi * q) ^ 2)
    (fun {q} hq0 hq1 ↦
      hasSum_neg_one_pow_mul_multipleZeta_replicate_of_tendsto_prod
        (s := ⟨4, by decide⟩) (by decide) hq0 hq1 (tendsto_prod_four hq0))
    (fun {q} hq0 _ ↦ hasSum_sin_sinh_div_sq hq0) m
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) heq

/-- Square-root-two form of the closed-form evaluation of $\zeta(\{4\}^m)$ for all
$m \in \mathbb{N}$:
$\zeta(\{4\}^m) = \frac{2(\sqrt{2}\,\pi)^{4m}}{(4m + 2)!}.$ -/
theorem multipleZeta_replicate_four_sqrt (m : ℕ) :
    multipleZeta (List.replicate m 4) =
      2 * (Real.sqrt 2 * Real.pi) ^ (4 * m) / ((4 * m + 2).factorial : ℝ) := by
  rw [multipleZeta_replicate_four, mul_pow,
    show (4 * m : ℕ) = 2 * (2 * m) from by ring, pow_mul (Real.sqrt 2),
    Real.sq_sqrt (by norm_num), show 2 * (2 * m) = 4 * m from by ring]
  ring

/-! ### Closed-form evaluation for blocks of sixes -/

private noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  apply Complex.ext
  · simp [omega3, sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [omega3, sq]
    ring

private lemma one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]; ring

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  calc
    omega3 ^ 3 = (omega3 - 1) * (1 + omega3 + omega3 ^ 2) + 1 := by ring
    _ = 1 := by rw [one_add_omega3_add_sq, mul_zero, zero_add]

private lemma neg_four_mul_sin_prod (x : ℂ) :
    -4 * Complex.sin x * Complex.sin (omega3 * x) * Complex.sin (omega3 ^ 2 * x) =
      Complex.sin (2 * x) + Complex.sin (2 * omega3 * x) +
        Complex.sin (2 * omega3 ^ 2 * x) := by
  have hsin : ∀ z : ℂ, 2 * Complex.I * Complex.sin z =
      Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z)) := by
    intro z; rw [Complex.sin]
    rw [show -z * Complex.I = -(Complex.I * z) from by ring,
      show z * Complex.I = Complex.I * z from by ring]
    field_simp [(by norm_num : (2 : ℂ) ≠ 0)]; rw [Complex.I_sq]; ring
  set a : ℂ := Complex.I * x
  set b : ℂ := Complex.I * (omega3 * x)
  set c : ℂ := Complex.I * (omega3 ^ 2 * x)
  have habc : a + b + c = 0 := by
    dsimp only [a, b, c]
    rw [show Complex.I * x + Complex.I * (omega3 * x) + Complex.I * (omega3 ^ 2 * x) =
        (1 + omega3 + omega3 ^ 2) * (Complex.I * x) from by ring,
      one_add_omega3_add_sq, zero_mul]
  have hexp_pm : ∀ u v w : ℂ, u + v + w = 0 →
      Complex.exp u * Complex.exp (-v) * Complex.exp (-w) = Complex.exp (2 * u) ∧
        Complex.exp (-u) * Complex.exp v * Complex.exp w = Complex.exp (-(2 * u)) := by
    intro u v w huvw
    constructor <;> rw [← Complex.exp_add, ← Complex.exp_add]
    · exact congrArg Complex.exp (by linear_combination -huvw)
    · exact congrArg Complex.exp (by linear_combination huvw)
  have h1 : Complex.exp a * Complex.exp b * Complex.exp c = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, habc, Complex.exp_zero]
  have h2 : Complex.exp (-a) * Complex.exp (-b) * Complex.exp (-c) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, show -a + -b + -c = -(a + b + c) from by ring,
      habc, neg_zero, Complex.exp_zero]
  have ha := hexp_pm a b c habc
  have hb := hexp_pm b c a (by linear_combination habc)
  have hc := hexp_pm c a b (by linear_combination habc)
  have hmul_lhs : (2 * Complex.I) *
      (-4 * Complex.sin x * Complex.sin (omega3 * x) * Complex.sin (omega3 ^ 2 * x)) =
      (2 * Complex.I * Complex.sin x) * (2 * Complex.I * Complex.sin (omega3 * x)) *
        (2 * Complex.I * Complex.sin (omega3 ^ 2 * x)) := by
    rw [show (2 * Complex.I * Complex.sin x) * (2 * Complex.I * Complex.sin (omega3 * x)) *
        (2 * Complex.I * Complex.sin (omega3 ^ 2 * x)) =
      8 * (Complex.I ^ 2 * Complex.I) * Complex.sin x * Complex.sin (omega3 * x) *
        Complex.sin (omega3 ^ 2 * x) from by ring, Complex.I_sq]
    ring
  have hmul_rhs : (2 * Complex.I) *
      (Complex.sin (2 * x) + Complex.sin (2 * omega3 * x) + Complex.sin (2 * omega3 ^ 2 * x)) =
      (2 * Complex.I * Complex.sin (2 * x)) + (2 * Complex.I * Complex.sin (2 * omega3 * x)) +
        (2 * Complex.I * Complex.sin (2 * omega3 ^ 2 * x)) := by ring
  refine mul_left_cancel₀ (a := 2 * Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
  rw [hmul_lhs, hmul_rhs, hsin x, hsin (omega3 * x), hsin (omega3 ^ 2 * x),
    hsin (2 * x), hsin (2 * omega3 * x), hsin (2 * omega3 ^ 2 * x),
    show Complex.I * (2 * x) = 2 * a from by dsimp only [a]; ring,
    show Complex.I * (2 * omega3 * x) = 2 * b from by dsimp only [b]; ring,
    show Complex.I * (2 * omega3 ^ 2 * x) = 2 * c from by dsimp only [c]; ring]
  change (Complex.exp a - Complex.exp (-a)) * (Complex.exp b - Complex.exp (-b)) *
      (Complex.exp c - Complex.exp (-c)) =
    (Complex.exp (2 * a) - Complex.exp (-(2 * a))) +
      (Complex.exp (2 * b) - Complex.exp (-(2 * b))) +
      (Complex.exp (2 * c) - Complex.exp (-(2 * c)))
  linear_combination h1 - h2 - ha.2 + ha.1 - hb.2 + hb.1 - hc.2 + hc.1

private lemma omega3_root_sum (n : ℕ) :
    1 + omega3 ^ (2 * n + 1) + (omega3 ^ 2) ^ (2 * n + 1) =
      if n % 3 = 1 then 3 else 0 := by
  have hpow3 : ∀ k : ℕ, omega3 ^ (3 * k) = 1 := fun k ↦ by rw [pow_mul, omega3_cube, one_pow]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · have hn : n = 3 * (n / 3) := by omega
    rw [hn, show 2 * (3 * (n / 3)) + 1 = 3 * (2 * (n / 3)) + 1 from by ring, pow_add, hpow3,
      one_mul, pow_one, ← pow_mul,
      show 2 * (3 * (2 * (n / 3)) + 1) = 3 * (4 * (n / 3)) + 2 from by ring, pow_add, hpow3,
      one_mul, one_add_omega3_add_sq]
    split_ifs <;> [omega; rfl]
  · have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn, show 2 * (3 * (n / 3) + 1) + 1 = 3 * (2 * (n / 3) + 1) from by ring, hpow3,
      ← pow_mul, show 2 * (3 * (2 * (n / 3) + 1)) = 3 * (4 * (n / 3) + 2) from by ring, hpow3]
    split_ifs <;> [norm_num; omega]
  · have hn : n = 3 * (n / 3) + 2 := by omega
    rw [hn, show 2 * (3 * (n / 3) + 2) + 1 = 3 * (2 * (n / 3) + 1) + 2 from by ring, pow_add,
      hpow3, one_mul, ← pow_mul,
      show 2 * (3 * (2 * (n / 3) + 1) + 2) = 3 * (4 * (n / 3) + 3) + 1 from by ring, pow_add,
      hpow3, one_mul, pow_one]
    split_ifs <;> [omega; linear_combination one_add_omega3_add_sq]

private lemma tendsto_prod_six {q : ℝ} (hq0 : 0 < q) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - q ^ 6 / ((k + 1 : ℕ) : ℝ) ^ 6))
      atTop
      (𝓝 (Complex.re
        (Complex.sin (Real.pi * q) * Complex.sin (Real.pi * (omega3 * q)) *
          Complex.sin (Real.pi * (omega3 ^ 2 * q)) / ((Real.pi : ℂ) * q) ^ 3))) := by
  have hpiq_ne : (Real.pi : ℂ) * (q : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hq0.ne')
  have hden_ne : ((Real.pi : ℂ) * (q : ℂ)) ^ 3 ≠ 0 := pow_ne_zero 3 hpiq_ne
  have hmul := (((Complex.tendsto_euler_sin_prod (q : ℂ)).mul
    (Complex.tendsto_euler_sin_prod (omega3 * (q : ℂ)))).mul
      (Complex.tendsto_euler_sin_prod (omega3 ^ 2 * (q : ℂ)))).div_const
        (((Real.pi : ℂ) * (q : ℂ)) ^ 3)
  have hpoly : ∀ t : ℂ,
      (1 - t) * (1 - omega3 ^ 2 * t) * (1 - omega3 ^ 4 * t) = 1 - t ^ 3 := by
    intro t
    have hw4 : omega3 ^ 4 = omega3 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, omega3_cube, one_mul, pow_one]
    have hw6 : omega3 ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, omega3_cube, one_pow]
    calc (1 - t) * (1 - omega3 ^ 2 * t) * (1 - omega3 ^ 4 * t)
      _ = 1 - (1 + omega3 ^ 2 + omega3 ^ 4) * t +
            (omega3 ^ 2 + omega3 ^ 4 + omega3 ^ 6) * t ^ 2 - omega3 ^ 6 * t ^ 3 := by ring
      _ = 1 - t ^ 3 := by
            rw [hw4, hw6, show 1 + omega3 ^ 2 + omega3 = 1 + omega3 + omega3 ^ 2 from by ring,
              show omega3 ^ 2 + omega3 + 1 = 1 + omega3 + omega3 ^ 2 from by ring,
              one_add_omega3_add_sq]
            ring
  refine ((Complex.continuous_re.tendsto _).comp hmul).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  let P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)
  have hfactor : P (q : ℂ) * P (omega3 * (q : ℂ)) * P (omega3 ^ 2 * (q : ℂ)) =
      ∏ j ∈ Finset.range n, (1 - (q : ℂ) ^ 6 / ((j + 1 : ℕ) : ℂ) ^ 6) := by
    dsimp only [P]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [show (omega3 * (q : ℂ)) ^ 2 / ((j : ℂ) + 1) ^ 2 =
          omega3 ^ 2 * ((q : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2) from by ring,
      show (omega3 ^ 2 * (q : ℂ)) ^ 2 / ((j : ℂ) + 1) ^ 2 =
          omega3 ^ 4 * ((q : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2) from by ring,
      hpoly]
    push_cast
    field_simp [hj]
  have hprod_eq :
      ((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
          ((Real.pi : ℂ) * (omega3 * (q : ℂ)) * P (omega3 * (q : ℂ))) *
          ((Real.pi : ℂ) * (omega3 ^ 2 * (q : ℂ)) * P (omega3 ^ 2 * (q : ℂ))) /
          ((Real.pi : ℂ) * (q : ℂ)) ^ 3 =
      ((∏ k ∈ Finset.range n, (1 - q ^ 6 / ((k + 1 : ℕ) : ℝ) ^ 6) : ℝ) : ℂ) := by
    rw [show ((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
          ((Real.pi : ℂ) * (omega3 * (q : ℂ)) * P (omega3 * (q : ℂ))) *
          ((Real.pi : ℂ) * (omega3 ^ 2 * (q : ℂ)) * P (omega3 ^ 2 * (q : ℂ))) =
        (omega3 ^ 3 * ((Real.pi : ℂ) * (q : ℂ)) ^ 3) *
          (P (q : ℂ) * P (omega3 * (q : ℂ)) * P (omega3 ^ 2 * (q : ℂ))) from by ring,
      omega3_cube, one_mul, mul_div_cancel_left₀ _ hden_ne, hfactor]
    push_cast; rfl
  change Complex.re (((Real.pi : ℂ) * (q : ℂ) * P (q : ℂ)) *
      ((Real.pi : ℂ) * (omega3 * (q : ℂ)) * P (omega3 * (q : ℂ))) *
      ((Real.pi : ℂ) * (omega3 ^ 2 * (q : ℂ)) * P (omega3 ^ 2 * (q : ℂ))) /
      ((Real.pi : ℂ) * (q : ℂ)) ^ 3) = _
  rw [hprod_eq, Complex.ofReal_re]

private lemma hasSum_sin_prod_six {q : ℝ} (hq0 : 0 < q) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3).factorial : ℝ))) *
          q ^ (6 * m))
      (Complex.re
        (Complex.sin (Real.pi * q) * Complex.sin (Real.pi * (omega3 * q)) *
          Complex.sin (Real.pi * (omega3 ^ 2 * q)) / ((Real.pi : ℂ) * q) ^ 3)) := by
  set x : ℂ := ((Real.pi * q : ℝ) : ℂ)
  have hx_cast : x = (Real.pi : ℂ) * (q : ℂ) := by dsimp only [x]; push_cast; rfl
  have hx_ne : x ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hq0.ne')
  have hsum := ((Complex.hasSum_sin (2 * x)).add
    (Complex.hasSum_sin (2 * omega3 * x))).add (Complex.hasSum_sin (2 * omega3 ^ 2 * x))
  rw [← neg_four_mul_sin_prod x] at hsum
  have hdiv := hsum.div_const (-4 * x ^ 3)
  have hlhs_eq :
      (-4 * Complex.sin x * Complex.sin (omega3 * x) * Complex.sin (omega3 ^ 2 * x)) /
          (-4 * x ^ 3) =
        Complex.sin (Real.pi * q) * Complex.sin (Real.pi * (omega3 * q)) *
          Complex.sin (Real.pi * (omega3 ^ 2 * q)) / ((Real.pi : ℂ) * q) ^ 3 := by
    rw [show (Real.pi : ℂ) * (omega3 * (q : ℂ)) = omega3 * x from by rw [hx_cast]; ring,
      show (Real.pi : ℂ) * (omega3 ^ 2 * (q : ℂ)) = omega3 ^ 2 * x from by rw [hx_cast]; ring,
      ← hx_cast]
    field_simp [hx_ne]
  rw [hlhs_eq] at hdiv
  let f : ℕ → ℂ := fun n ↦
    ((-1 : ℂ) ^ n * (2 * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) +
      (-1 : ℂ) ^ n * (2 * omega3 * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ) +
      (-1 : ℂ) ^ n * (2 * omega3 ^ 2 * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) /
      (-4 * x ^ 3)
  have hf_eq : ∀ n : ℕ, f n =
      ((-1 : ℂ) ^ n * (1 + omega3 ^ (2 * n + 1) + (omega3 ^ 2) ^ (2 * n + 1)) *
        (2 * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) / (-4 * x ^ 3) := fun n ↦ by
    dsimp only [f]; congr 1
    rw [show (2 * omega3 * x) = omega3 * (2 * x) from by ring,
      show (2 * omega3 ^ 2 * x) = omega3 ^ 2 * (2 * x) from by ring,
      mul_pow omega3, mul_pow (omega3 ^ 2)]
    ring
  have hmod : ∀ n ∉ Set.range (fun m : ℕ ↦ 3 * m + 1), f n = 0 := by
    intro n hn
    have hrem : n % 3 ≠ 1 := fun h1 ↦ hn ⟨n / 3, show 3 * (n / 3) + 1 = n by omega⟩
    have hzero : (if n % 3 = 1 then (3 : ℂ) else 0) = 0 := by
      split_ifs with h <;> [exact (hrem h).elim; rfl]
    rw [hf_eq n, omega3_root_sum n, hzero, mul_zero, zero_mul, zero_div, zero_div]
  have hinj : Function.Injective (fun m : ℕ ↦ 3 * m + 1) := fun a b h ↦ by dsimp only at h; omega
  refine (Complex.hasSum_re ((hinj.hasSum_iff hmod).mpr hdiv)).congr_fun fun m ↦ ?_
  have hterm : f (3 * m + 1) =
      ((((-1 : ℝ) ^ m * (6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3).factorial : ℝ))) *
        q ^ (6 * m) : ℝ) : ℂ) := by
    have hthree : (if (3 * m + 1) % 3 = 1 then (3 : ℂ) else 0) = 3 := by
      split_ifs <;> [rfl; omega]
    have hpow_neg : (-1 : ℂ) ^ (3 * m + 1) = -(-1 : ℂ) ^ m := by
      rw [show (3 * m + 1 : ℕ) = 2 * m + m + 1 from by ring, pow_succ, pow_add,
        (even_two_mul m).neg_pow, one_pow, one_mul]
      ring
    have hxpow : (2 * x) ^ (6 * m + 3) = 8 * x ^ 3 * (2 * x) ^ (6 * m) := by
      rw [add_comm (6 * m) 3, pow_add]; ring
    have hfact_ne : ((6 * m + 3).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hf_eq (3 * m + 1), omega3_root_sum (3 * m + 1), hthree,
      show 2 * (3 * m + 1) + 1 = 6 * m + 3 from by ring, hpow_neg, hxpow]
    have hcomb :
        (-(-1 : ℂ) ^ m * 3 * (8 * x ^ 3 * (2 * x) ^ (6 * m)) /
            ((6 * m + 3).factorial : ℂ)) / (-4 * x ^ 3) =
          (-1 : ℂ) ^ m * (6 * (2 * x) ^ (6 * m) / ((6 * m + 3).factorial : ℂ)) := by
      field_simp [hx_ne, hfact_ne]; ring
    rw [hcomb, hx_cast]; push_cast; ring
  dsimp only [Function.comp_apply]
  rw [hterm, Complex.ofReal_re]

/-- Closed-form evaluation of the multiple zeta value on a block of sixes $\{6\}^m$ for all
$m \in \mathbb{N}$:
$\zeta(\{6\}^m) = \frac{6 (2\pi)^{6m}}{(6m + 3)!}.$ -/
theorem multipleZeta_replicate_six (m : ℕ) :
    multipleZeta (List.replicate m 6) =
      6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3).factorial : ℝ) := by
  have heq := eq_of_hasSum_mul_pow_even (k := 3) (by decide)
    (a := fun n ↦ (-1 : ℝ) ^ n * multipleZeta (List.replicate n 6))
    (b := fun n ↦ (-1 : ℝ) ^ n * (6 * (2 * Real.pi) ^ (6 * n) / ((6 * n + 3).factorial : ℝ)))
    (g := fun q ↦ Complex.re
      (Complex.sin (Real.pi * q) * Complex.sin (Real.pi * (omega3 * q)) *
        Complex.sin (Real.pi * (omega3 ^ 2 * q)) / ((Real.pi : ℂ) * q) ^ 3))
    (fun {q} hq0 hq1 ↦
      hasSum_neg_one_pow_mul_multipleZeta_replicate_of_tendsto_prod
        (s := ⟨6, by decide⟩) (by decide) hq0 hq1 (tendsto_prod_six hq0))
    (fun {q} hq0 _ ↦ hasSum_sin_prod_six hq0) m
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) heq

end Papers.arxiv_2102_00821
